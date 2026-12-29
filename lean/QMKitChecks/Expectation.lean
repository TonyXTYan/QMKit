import QMKitChecks.Plain

/-!
# The two loops of `density.expect` in `js/qmkit.js`

For a state vector (the branch with n > 1), the code forms conj(φᵢ)φⱼ,
multiplies by Bᵢⱼ and adds to the running total. For a density matrix
it multiplies ρᵢⱼ by Bⱼᵢ. Neither branch divides by the trace.

Each complex operation may leave an additive residual. These are the
differences from doing that one operation exactly on its *computed*
operands. In particular the last residual at each pair of indices can
depend on the total so far. No independence or floating-point model is
assumed. The counts exclude argument checks, indexing and conjugation.
-/

noncomputable section
namespace QMKitChecks.Expectation

open Finset Matrix
open scoped ComplexConjugate

variable {n : ℕ}

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A value with its numbers of complex multiplications and additions. -/
abbrev Work := ℂ × ℕ × ℕ

def input (z : ℂ) : Work := (z, 0, 0)

def multiply (x : ℂ) (y : Work) (r : ℂ) : Work :=
  (x * y.1 + r, y.2.1 + 1, y.2.2)

def accumulate (total term : Work) (t : ℂ) : Work :=
  total + term + (t, 0, 1)

/-- The inner loop continues with the total left by the preceding row. -/
def loop (term : Fin n → Fin n → Work) (t : Square n) : Work :=
  (List.finRange n).foldl (fun total i =>
    (List.finRange n).foldl (fun z j => accumulate z (term i j) (t i j)) total) 0

def state (φ : Fin n → ℂ) (B r s t : Square n) : Work :=
  loop (fun i j => multiply (B i j) (multiply (conj (φ i)) (input (φ j)) (r i j)) (s i j)) t

def matrix (ρ B s t : Square n) : Work :=
  loop (fun i j => multiply (ρ i j) (input (B j i)) (s i j)) t

private theorem fold_add (f : Fin n → Work) (z : Work) :
    (List.finRange n).foldl (fun x i => x + f i) z = z + ∑ i, f i := by
  suffices ∀ (l : List (Fin n)) (a : Work),
      l.foldl (fun x i => x + f i) a = a + (l.map f).sum by
    simpa only [← List.ofFn_eq_map, List.sum_ofFn] using this (List.finRange n) z
  intro l
  induction l with
  | nil => simp
  | cons i l ih => intro a; rw [List.foldl_cons, ih]; simp [add_assoc]

private theorem loop_eq (term : Fin n → Fin n → Work) (t : Square n) :
    loop term t = ∑ i, ∑ j, (term i j + (t i j, 0, 1)) := by
  simp only [loop, accumulate, add_assoc, fold_add, zero_add]

/-- Two complex products and one addition for each pair, including the
first addition to zero. Residuals do not change the work. -/
theorem state_cost (φ : Fin n → ℂ) (B r s t : Square n) :
    (state φ B r s t).2 = (2 * n ^ 2, n ^ 2) := by
  apply Prod.ext <;> simp [state, loop_eq, Prod.snd_sum, multiply, input] <;> ring

theorem matrix_cost (ρ B s t : Square n) :
    (matrix ρ B s t).2 = (n ^ 2, n ^ 2) := by
  apply Prod.ext <;> simp [matrix, loop_eq, Prod.snd_sum, multiply, input] <;> ring

private theorem state_sum (φ : Fin n → ℂ) (B r s t : Square n) :
    (state φ B r s t).1 =
      ∑ i, ∑ j, (B i j * (conj (φ i) * φ j + r i j) + s i j + t i j) := by
  simp [state, loop_eq, Prod.fst_sum, multiply, input]

private theorem matrix_sum (ρ B s t : Square n) :
    (matrix ρ B s t).1 = ∑ i, ∑ j, (ρ i j * B j i + s i j + t i j) := by
  simp [matrix, loop_eq, Prod.fst_sum, multiply, input]

/-- The quadratic form written in the same row order as the code. -/
theorem quadratic (ψ : Fin n → ℂ) (A : Square n) :
    Plain.expectState ψ A = ∑ i, ∑ j, A i j * (conj (ψ i) * ψ j) := by
  simp only [Plain.expectState, mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem state_exact (ψ : Fin n → ℂ) (A : Square n) :
    (state ψ A 0 0 0).1 = Plain.expectState ψ A := by
  simp [state_sum, quadratic]

theorem matrix_exact (ρ A : Square n) :
    (matrix ρ A 0 0).1 = (ρ * A).trace := by
  rw [← Plain.expect_trace]
  simp [matrix_sum, Plain.expect]

/-! ### Error from the data and the arithmetic -/

private theorem sum_error {f g : Fin n → Fin n → ℂ} {b : Fin n → Fin n → ℝ}
    (h : ∀ i j, ‖f i j - g i j‖ ≤ b i j) :
    ‖(∑ i, ∑ j, f i j) - ∑ i, ∑ j, g i j‖ ≤ ∑ i, ∑ j, b i j := by
  simp only [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => h i j))

private theorem product_error (x y a b s t : ℂ) :
    ‖x * y + s + t - a * b‖ ≤ ‖x‖ * ‖y - b‖ + ‖x - a‖ * ‖b‖ + ‖s‖ + ‖t‖ := by
  rw [show x * y + s + t - a * b = x * (y - b) + (x - a) * b + s + t by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  simpa only [norm_mul] using norm_add_le (x * (y - b)) ((x - a) * b)

private theorem true_norm {x y : ℂ} {d : ℝ} (h : ‖x - y‖ ≤ d) : ‖y‖ ≤ ‖x‖ + d := by
  have h' := norm_le_norm_sub_add y x
  rw [norm_sub_rev, add_comm] at h'
  exact h'.trans (add_le_add le_rfl h)

private theorem pair_error {x y a b : ℂ} {d e : ℝ} (r : ℂ)
    (hx : ‖x - a‖ ≤ d) (hy : ‖y - b‖ ≤ e) :
    ‖conj x * y + r - conj a * b‖ ≤ ‖x‖ * e + d * (‖y‖ + e) + ‖r‖ := by
  have h := product_error (conj x) y (conj a) b r 0
  simp only [norm_zero, add_zero, ← map_sub, Complex.norm_conj] at h
  apply h.trans
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    (mul_le_mul hx (true_norm hy) (norm_nonneg _) ((norm_nonneg _).trans hx))) le_rfl

/-- Error of the state loop, using only the supplied amplitudes φ and
coefficients B on the right, with error bounds d and e for their entries.
The first product residual r is multiplied by B. The second product and
accumulation residuals s and t enter once each. -/
theorem state_error {φ ψ : Fin n → ℂ} {B A : Square n} (r s t : Square n)
    {d : Fin n → ℝ} {e : Fin n → Fin n → ℝ}
    (hφ : ∀ i, ‖φ i - ψ i‖ ≤ d i) (hB : ∀ i j, ‖B i j - A i j‖ ≤ e i j) :
    ‖(state φ B r s t).1 - Plain.expectState ψ A‖ ≤ ∑ i, ∑ j,
      (‖B i j‖ * (‖φ i‖ * d j + d i * (‖φ j‖ + d j) + ‖r i j‖) +
       e i j * ((‖φ i‖ + d i) * (‖φ j‖ + d j)) + ‖s i j‖ + ‖t i j‖) := by
  rw [state_sum, quadratic]
  apply sum_error
  intro i j
  refine (product_error _ _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) le_rfl)
  · exact mul_le_mul_of_nonneg_left (pair_error _ (hφ i) (hφ j)) (norm_nonneg _)
  · apply mul_le_mul (hB i j) _ (norm_nonneg _) ((norm_nonneg _).trans (hB i j))
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (true_norm (hφ i)) (true_norm (hφ j)) (norm_nonneg _)
      ((norm_nonneg _).trans (true_norm (hφ i)))

/-- The density matrix branch pairs entry (i,j) of ρ with (j,i) of B. -/
theorem matrix_error {ρ σ B A : Square n} (s t : Square n)
    {d e : Fin n → Fin n → ℝ}
    (hρ : ∀ i j, ‖ρ i j - σ i j‖ ≤ d i j) (hB : ∀ i j, ‖B i j - A i j‖ ≤ e i j) :
    ‖(matrix ρ B s t).1 - (σ * A).trace‖ ≤ ∑ i, ∑ j,
      (‖ρ i j‖ * e j i + d i j * (‖B j i‖ + e j i) + ‖s i j‖ + ‖t i j‖) := by
  rw [matrix_sum, ← Plain.expect_trace, Plain.expect]
  apply sum_error
  intro i j
  refine (product_error _ _ _ _ _ _).trans (add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl) le_rfl)
  · exact mul_le_mul_of_nonneg_left (hB j i) (norm_nonneg _)
  · exact mul_le_mul (hρ i j) (true_norm (hB j i)) (norm_nonneg _) ((norm_nonneg _).trans (hρ i j))

/-- A shorter bound when only the largest entry and the largest errors
are known. P and D use the supplied amplitudes and their error bounds.
No normalisation is required. -/
theorem state_bound {φ ψ : Fin n → ℂ} {B A r s t : Square n}
    {d : Fin n → ℝ} {M E R S T : ℝ}
    (hφ : ∀ i, ‖φ i - ψ i‖ ≤ d i) (hM : ∀ i j, ‖B i j‖ ≤ M)
    (hE : ∀ i j, ‖B i j - A i j‖ ≤ E) (hR : ∀ i j, ‖r i j‖ ≤ R)
    (hS : ∀ i j, ‖s i j‖ ≤ S) (hT : ∀ i j, ‖t i j‖ ≤ T) :
    let P := ∑ i, ‖φ i‖
    let D := ∑ i, d i
    ‖(state φ B r s t).1 - Plain.expectState ψ A‖ ≤
      M * (2 * P * D + D ^ 2) + E * (P + D) ^ 2 + (n : ℝ) ^ 2 * (M * R + S + T) := by
  intro P D
  refine (state_error r s t (e := fun _ _ => E) hφ hE).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, (M * (‖φ i‖ * d j + d i * (‖φ j‖ + d j) + R) +
        E * ((‖φ i‖ + d i) * (‖φ j‖ + d j)) + S + T) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hi := (norm_nonneg _).trans (hφ i)
      have hj := (norm_nonneg _).trans (hφ j)
      refine add_le_add (add_le_add (add_le_add ?_ le_rfl) (hS i j)) (hT i j)
      exact mul_le_mul (hM i j) (add_le_add le_rfl (hR i j)) (by positivity)
        ((norm_nonneg _).trans (hM i j))
    _ = _ := by
      dsimp only [P, D]
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end QMKitChecks.Expectation
