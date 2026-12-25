/-
How `lindblad.steady` counts the steady states by a determinant, and why it can work with real numbers.
-/
import QMKitChecks.Steady
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counting steady states

* `big_rows` : `G ⊗ 1 + 1 ⊗ Ḡ + ΣJ ⊗ J̄` is the generator, on matrices written out row by row.
* `readBack_asReal`, `turn_solves` : `Re ρ + Im ρ` holds all of a Hermitian `ρ`, and the code's real equations are those of `Steady.lean`.
* `det_real` : the determinants of the real matrix are those of the generator.
* `zeros_eq` : the zeros among the rates are as many as the independent steady matrices.
* `count_steady` : `count` is that number, but for `(x/|λ|)²/10` for each other rate `λ`, with `x = 0.05ε`.
-/

namespace QMKitChecks.Steady

open NormedSpace Filter Topology Set

section Rates

/-! ### Counting -/

/-- What the logarithm of a determinant gets from one rate `lam`. -/
noncomputable def part (lam : ℂ) (x : ℝ) : ℝ := Real.log ‖(x : ℂ) - lam‖

/-- `(10(q - r) - (p - q))/(9 ln 10)` of the code's `count`, for three values that are each a tenth of the one before. -/
noncomputable def combine (f : ℝ → ℝ) (x : ℝ) : ℝ := (10 * (f (x / 10) - f (x / 100)) - (f x - f (x / 10))) / (9 * Real.log 10)

/-- A steady state counts 1, whatever `x`. -/
lemma combine_zero {x : ℝ} (hx : 0 < x) : combine (part 0) x = 1 := by
  have h : ∀ y : ℝ, 0 < y → part 0 y = Real.log y := fun y hy => by simp [part, abs_of_pos hy]
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  rw [combine, h x hx, h _ (by positivity), h _ (by positivity), Real.log_div hx.ne' (by norm_num), Real.log_div hx.ne' (by norm_num),
    show (100 : ℝ) = 10 * 10 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  field_simp; ring

/-- What fades counts next to nothing, if its rate is more than twice `x`: at most `(x/|λ|)²/10`. What is straight in `x` drops out. -/
lemma combine_small {x : ℝ} (hx : 0 < x) {lam : ℂ} (h0 : lam.re ≤ 0) (h : 2 * x ≤ ‖lam‖) : |combine (part lam) x| ≤ (x / ‖lam‖) ^ 2 / 10 := by
  have hl : 0 < ‖lam‖ := by linarith
  set y := x / ‖lam‖ with hy
  set a := -lam.re / ‖lam‖ with ha
  have hy0 : 0 < y := div_pos hx hl
  have hy1 : y ≤ 1 / 2 := by rw [hy, div_le_iff₀ hl]; linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hl.le
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hl]; exact (neg_le_abs _).trans (Complex.abs_re_le_norm lam)
  have e : ∀ s : ℝ, 0 < s → part lam (s * x) = Real.log ‖lam‖ + Real.log (1 + (2 * a * (s * y) + (s * y) ^ 2)) / 2 := by
    intro s hs
    have h1 : ‖((s * x : ℝ) : ℂ) - lam‖ ^ 2 = ‖lam‖ ^ 2 * (1 + (2 * a * (s * y) + (s * y) ^ 2)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
      have : (((s * x : ℝ) : ℂ) * (starRingEnd ℂ) lam).re = s * x * lam.re := by simp
      rw [this, ha, hy]; field_simp; ring
    have h2 : 0 < 1 + (2 * a * (s * y) + (s * y) ^ 2) := by positivity
    have h3 : 2 * part lam (s * x) = 2 * Real.log ‖lam‖ + Real.log (1 + (2 * a * (s * y) + (s * y) ^ 2)) := by
      have h4 : 2 * Real.log ‖((s * x : ℝ) : ℂ) - lam‖ = Real.log (‖((s * x : ℝ) : ℂ) - lam‖ ^ 2) := by rw [Real.log_pow]; norm_num
      rw [part, h4, h1, Real.log_mul (by positivity) h2.ne', Real.log_pow]; norm_num
    linarith
  have up : ∀ u : ℝ, 0 ≤ u → Real.log (1 + u) ≤ u := fun u hu => by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)]
  have low : ∀ u : ℝ, 0 ≤ u → u - u ^ 2 / 2 ≤ Real.log (1 + u) := fun u hu => by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg hu)
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_nonneg hu 3]
  have e1 := e 1 one_pos
  have e2 := e (1 / 10) (by norm_num)
  have e3 := e (1 / 100) (by norm_num)
  rw [one_mul, one_mul] at e1
  rw [one_div_mul_eq_div] at e2 e3
  have h10 : 2 < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  set u1 := 2 * a * y + y ^ 2 with hu1
  set u2 := 2 * a * (1 / 10 * y) + (1 / 10 * y) ^ 2 with hu2
  set u3 := 2 * a * (1 / 100 * y) + (1 / 100 * y) ^ 2 with hu3
  have ay : 0 ≤ a * y := by positivity
  have ay' : a * y ≤ y := mul_le_of_le_one_left hy0.le ha1
  have yy : y ^ 2 ≤ y / 2 := by nlinarith
  have b1 : 0 ≤ u1 ∧ u1 ≤ 2.5 * y := ⟨by positivity, by rw [hu1]; linarith⟩
  have b2 : 0 ≤ u2 ∧ u2 ≤ 0.205 * y := ⟨by positivity, by rw [hu2]; nlinarith⟩
  have b3 : 0 ≤ u3 ∧ u3 ≤ 0.021 * y := ⟨by positivity, by rw [hu3]; nlinarith⟩
  have s1 : u1 ^ 2 ≤ 6.25 * y ^ 2 := (pow_le_pow_left₀ b1.1 b1.2 2).trans (by rw [mul_pow]; norm_num)
  have s2 : u2 ^ 2 ≤ 0.043 * y ^ 2 := (pow_le_pow_left₀ b2.1 b2.2 2).trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg y))
  have s3 : u3 ^ 2 ≤ 0.001 * y ^ 2 := (pow_le_pow_left₀ b3.1 b3.2 2).trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg y))
  have line : 11 * u2 - 10 * u3 - u1 = -0.891 * y ^ 2 := by rw [hu1, hu2, hu3]; ring
  clear_value u1 u2 u3
  have n1 : 11 * Real.log (1 + u2) - 10 * Real.log (1 + u3) - Real.log (1 + u1) ≤ 2.3 * y ^ 2 := by
    have := up u2 b2.1; have := low u3 b3.1; have := low u1 b1.1
    linarith [sq_nonneg y]
  have n2 : -(2.3 * y ^ 2) ≤ 11 * Real.log (1 + u2) - 10 * Real.log (1 + u3) - Real.log (1 + u1) := by
    have := low u2 b2.1; have := up u3 b3.1; have := up u1 b1.1
    linarith [sq_nonneg y]
  have hN : combine (part lam) x = (11 * Real.log (1 + u2) - 10 * Real.log (1 + u3) - Real.log (1 + u1)) / (18 * Real.log 10) := by
    rw [combine, e1, e2, e3]; field_simp; ring
  rw [hN, abs_div, abs_of_pos (show (0 : ℝ) < 18 * Real.log 10 by linarith), div_le_iff₀ (by linarith), abs_le]
  have h18 : 2.3 * y ^ 2 ≤ y ^ 2 / 10 * (18 * Real.log 10) := by nlinarith [mul_le_mul_of_nonneg_left h10.le (sq_nonneg y)]
  constructor <;> linarith

/-- The logarithm of a determinant is a sum over the rates, and so is what `count` makes of it. -/
lemma combine_sum (m : Multiset ℂ) (x : ℝ) : combine (fun e => (m.map fun lam => part lam e).sum) x = (m.map fun lam => combine (part lam) x).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [combine]
  | cons lam m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [← ih]; simp only [combine]; ring

/-- `ln |det(e - A)|` as the code takes it, by the rates of `A`. -/
lemma log_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {e : ℝ} (h : ∀ lam ∈ A.charpoly.roots, (e : ℂ) ≠ lam) :
    Real.log ‖((e : ℂ) • (1 : Matrix n n ℂ) - A).det‖ = (A.charpoly.roots.map fun lam => part lam e).sum := by
  have h1 : ((e : ℂ) • (1 : Matrix n n ℂ) - A).det = (A.charpoly.roots.map fun lam => (e : ℂ) - lam).prod := by
    have h2 := (IsAlgClosed.splits A.charpoly).eval_eq_prod_roots_of_monic A.charpoly_monic (e : ℂ)
    rw [Matrix.eval_charpoly] at h2
    rw [← h2, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  rw [h1]
  generalize A.charpoly.roots = m at h
  induction m using Multiset.induction_on with
  | empty => simp
  | cons lam m ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, norm_mul]
    have h3 : (e : ℂ) - lam ≠ 0 := sub_ne_zero.2 (h lam (Multiset.mem_cons_self _ _))
    have h4 : (m.map fun lam => (e : ℂ) - lam).prod ≠ 0 := by
      intro h0
      obtain ⟨mu, hmu, h5⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h0)
      exact h mu (Multiset.mem_cons_of_mem hmu) (sub_eq_zero.1 h5)
    rw [Real.log_mul (norm_ne_zero_iff.2 h3) (norm_ne_zero_iff.2 h4), ih fun mu hmu => h mu (Multiset.mem_cons_of_mem hmu)]
    rfl

/-- **`count` counts the zeros among the rates**: it is off by at most `(x/|λ|)²/10` for each other, with `x` the largest of the three `ε`. That holds for every
`A` whose rates do not grow. -/
theorem count_tells {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) {x : ℝ} (hx : 0 < x) (h0 : ∀ lam ∈ A.charpoly.roots, lam.re ≤ 0)
    (h1 : ∀ lam ∈ A.charpoly.roots, lam ≠ 0 → 2 * x ≤ ‖lam‖) :
    |combine (fun e => Real.log ‖((e : ℂ) • (1 : Matrix n n ℂ) - A).det‖) x - A.charpoly.roots.count 0|
      ≤ ((A.charpoly.roots.filter fun lam => lam ≠ 0).map fun lam => (x / ‖lam‖) ^ 2 / 10).sum := by
  have ne : ∀ e : ℝ, 0 < e → ∀ lam ∈ A.charpoly.roots, (e : ℂ) ≠ lam := fun e he lam hl h => by
    have := h0 lam hl
    rw [← h, Complex.ofReal_re] at this; linarith
  have e1 : combine (fun e => Real.log ‖((e : ℂ) • (1 : Matrix n n ℂ) - A).det‖) x = (A.charpoly.roots.map fun lam => combine (part lam) x).sum := by
    rw [← combine_sum]
    simp only [combine]
    rw [log_det A (ne x hx), log_det A (ne _ (show 0 < x / 10 by positivity)), log_det A (ne _ (show 0 < x / 100 by positivity))]
  rw [e1]
  generalize A.charpoly.roots = m at h0 h1
  induction m using Multiset.induction_on with
  | empty => simp
  | cons lam m ih =>
    have ih := ih (fun mu h => h0 mu (Multiset.mem_cons_of_mem h)) fun mu h => h1 mu (Multiset.mem_cons_of_mem h)
    by_cases hl : lam = 0
    · subst hl
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons_self, combine_zero hx]
      rw [Multiset.filter_cons_of_neg (p := fun lam : ℂ => lam ≠ 0) _ (by simp)]
      push_cast
      convert ih using 2; ring
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [Multiset.count_cons_of_ne (Ne.symm hl), Multiset.filter_cons_of_pos (p := fun lam : ℂ => lam ≠ 0) _ hl, Multiset.map_cons, Multiset.sum_cons, add_sub_assoc]
      exact (abs_add_le _ _).trans (add_le_add (combine_small hx (h0 lam (Multiset.mem_cons_self _ _)) (h1 lam (Multiset.mem_cons_self _ _) hl)) ih)

end Rates

/-! ### The matrix of the code -/

section Real
open Matrix Master
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] matrixReal matrixRat matrixComplete

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ)

/-- `L` in `steady`: `G ⊗ 1 + 1 ⊗ Ḡ + ΣJ ⊗ J̄`, on matrices written out row by row. -/
noncomputable def big : Matrix (ι × ι) (ι × ι) ℂ := fun a b =>
  genG H J hbar a.1 b.1 * (if a.2 = b.2 then 1 else 0) + (if a.1 = b.1 then 1 else 0) * conj (genG H J hbar a.2 b.2) + (J.map fun L => L a.1 b.1 * conj (L a.2 b.2)).sum

/-- A matrix row by row, `ρ.ravel()`. -/
def rows (ρ : Matrix ι ι ℂ) (a : ι × ι) : ℂ := ρ a.1 a.2

/-- It is the generator. -/
theorem big_rows (ρ : Matrix ι ι ℂ) : big H J hbar *ᵥ rows ρ = rows (gen H J hbar ρ) := by
  funext a
  rw [rows, gen_apply, Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  have e : ((J.map fun L => L * ρ * Lᴴ).sum) a.1 a.2 = ∑ b : ι × ι, (J.map fun L => L a.1 b.1 * conj (L a.2 b.2)).sum * ρ b.1 b.2 := by
    induction J with
    | nil => simp
    | cons L J ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      rw [ih]
      refine congrArg (· + _) ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [conjTranspose_apply, Complex.star_def]; ring
  rw [e]
  simp only [mulVec, dotProduct, big, rows, add_mul, Finset.sum_add_distrib]
  refine congrArg (· + _) (congrArg₂ (· + ·) ?_ ?_)
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [conjTranspose_apply, mul_comm]

/-- To swap the two numbers of every place, `flip`. -/
def swapM : Matrix (ι × ι) (ι × ι) ℂ := (1 : Matrix (ι × ι) (ι × ι) ℂ).submatrix id Prod.swap

lemma mul_swap (X : Matrix (ι × ι) (ι × ι) ℂ) (a b : ι × ι) : (X * (swapM : Matrix (ι × ι) (ι × ι) ℂ)) a b = X a b.swap := by
  simp only [Matrix.mul_apply, swapM, submatrix_apply, id, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma swap_mul (X : Matrix (ι × ι) (ι × ι) ℂ) (a b : ι × ι) : ((swapM : Matrix (ι × ι) (ι × ι) ℂ) * X) a b = X a.swap b := by
  have : ∀ c : ι × ι, (a = c.swap) = (c = a.swap) := fun c => propext ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
  simp only [Matrix.mul_apply, swapM, submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul, zero_mul, this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma swap_swap : (swapM : Matrix (ι × ι) (ι × ι) ℂ) * swapM = 1 := by
  ext a b; rw [mul_swap, swapM, submatrix_apply, id, Prod.swap_swap]

/-- The generator keeps what is Hermitian so: that is what this says of its matrix. -/
lemma conj_big : (big H J hbar).map conj = swapM * big H J hbar * swapM := by
  ext a b
  rw [mul_swap, swap_mul, map_apply]
  simp only [big, map_add, map_mul, Complex.conj_conj, Prod.fst_swap, Prod.snd_swap]
  have e : conj ((J.map fun L => L a.1 b.1 * conj (L a.2 b.2)).sum) = (J.map fun L => L a.2 b.2 * conj (L a.1 b.1)).sum := by
    induction J with
    | nil => simp
    | cons L J ih => simp only [List.map_cons, List.sum_cons, map_add, map_mul, Complex.conj_conj, ih]; ring
  rw [e]
  by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2]; ring

/-- `up` in the code, `(L + L[:, flip] + i(L - L[:, flip]))/2`. -/
noncomputable def upM : Matrix (ι × ι) (ι × ι) ℂ := fun a b =>
  (big H J hbar a b + big H J hbar a b.swap + Complex.I * (big H J hbar a b - big H J hbar a b.swap)) / 2

/-- What the code works with instead of `L`: `up.real + up.imag`. -/
noncomputable def realM : Matrix (ι × ι) (ι × ι) ℝ := fun a b => (upM H J hbar a b).re + (upM H J hbar a b).im

/-- `ρ` to real numbers, `Re ρ + Im ρ`, as a map on all matrices. -/
noncomputable def there : Matrix (ι × ι) (ι × ι) ℂ := ((1 - Complex.I) / 2) • 1 + ((1 + Complex.I) / 2) • swapM

/-- And back. -/
noncomputable def home : Matrix (ι × ι) (ι × ι) ℂ := ((1 + Complex.I) / 2) • 1 + ((1 - Complex.I) / 2) • swapM

lemma there_home : (there : Matrix (ι × ι) (ι × ι) ℂ) * home = 1 := by
  simp only [there, home, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul, swap_swap]
  have e1 : (1 - Complex.I) / 2 * ((1 + Complex.I) / 2) = 1 / 2 := by linear_combination (-1 / 4 : ℂ) * Complex.I_sq
  have e2 : (1 + Complex.I) / 2 * ((1 - Complex.I) / 2) = 1 / 2 := by linear_combination (-1 / 4 : ℂ) * Complex.I_sq
  have e3 : (1 - Complex.I) / 2 * ((1 - Complex.I) / 2) = -Complex.I / 2 := by linear_combination (1 / 4 : ℂ) * Complex.I_sq
  have e4 : (1 + Complex.I) / 2 * ((1 + Complex.I) / 2) = Complex.I / 2 := by linear_combination (1 / 4 : ℂ) * Complex.I_sq
  rw [e1, e2, e3, e4]; module

/-- **The real matrix is the generator in other coordinates**, `T L T⁻¹`. -/
theorem realM_eq : (realM H J hbar).map Complex.ofRealHom = there * big H J hbar * home := by
  have hu : upM H J hbar = big H J hbar * home := by
    ext a b
    simp only [home, mul_add, mul_smul_comm, mul_one, Matrix.add_apply, Matrix.smul_apply, mul_swap, upM, smul_eq_mul]; ring
  have hc : (upM H J hbar).map conj = swapM * big H J hbar * home := by
    have h1 : (home : Matrix (ι × ι) (ι × ι) ℂ).map conj = swapM * home := by
      ext a b
      rw [swap_mul, map_apply]
      simp only [home, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, swapM, submatrix_apply, id, Matrix.one_apply]
      have e1 : (a.swap = b) = (a = b.swap) := propext ⟨fun h => by rw [← h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
      have e2 : (a.swap = b.swap) = (a = b) := propext Prod.swap_injective.eq_iff
      simp only [e1, e2]
      split_ifs <;> simp [Complex.conj_ofNat] <;> ring
    rw [hu, Matrix.map_mul, conj_big, h1, mul_assoc, ← mul_assoc swapM swapM, swap_swap, one_mul]
  have hr : (realM H J hbar).map Complex.ofRealHom = ((1 - Complex.I) / 2) • upM H J hbar + ((1 + Complex.I) / 2) • (upM H J hbar).map conj := by
    ext a b
    simp only [realM, map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
    generalize upM H J hbar a b = z
    apply Complex.ext <;> simp <;> ring
  rw [hr, hc, hu, there, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, smul_mul_assoc, smul_mul_assoc]

/-- **So its determinants are those of the generator**, and `count` may use it. -/
theorem det_real (e : ℝ) : ((e • (1 : Matrix (ι × ι) (ι × ι) ℝ) - realM H J hbar).det : ℂ) = ((e : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) - big H J hbar).det := by
  have h1 : ((e • (1 : Matrix (ι × ι) (ι × ι) ℝ) - realM H J hbar).det : ℂ) = ((e • (1 : Matrix (ι × ι) (ι × ι) ℝ) - realM H J hbar).map Complex.ofRealHom).det :=
    RingHom.map_det Complex.ofRealHom _
  have h2 : (e • (1 : Matrix (ι × ι) (ι × ι) ℝ) - realM H J hbar).map Complex.ofRealHom = there * ((e : ℂ) • 1 - big H J hbar) * home := by
    rw [Matrix.map_sub _ (map_sub Complex.ofRealHom), realM_eq, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, there_home]
    congr 1
    ext a b
    simp only [map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.ofRealHom_eq_coe]
    split_ifs <;> simp
  rw [h1, h2, det_mul, det_mul, mul_right_comm, ← det_mul, there_home, det_one, one_mul]

/-- `Re ρ + Im ρ`, written out row by row: what the code starts from and iterates. -/
def asReal (ρ : Matrix ι ι ℂ) (a : ι × ι) : ℝ := (ρ a.1 a.2).re + (ρ a.1 a.2).im

/-- How the code reads `ρ` off it at the end: `(x + xᵀ)/2 + i(x - xᵀ)/2`. -/
noncomputable def readBack (x : ι × ι → ℝ) : Matrix ι ι ℂ := fun i j => ((x (i, j) + x (j, i) : ℝ) : ℂ) / 2 + Complex.I * ((x (i, j) - x (j, i) : ℝ) : ℂ) / 2

omit [Fintype ι] [DecidableEq ι] in
/-- Nothing of a Hermitian matrix is lost on the way. -/
theorem readBack_asReal {ρ : Matrix ι ι ℂ} (h : ρ.IsHermitian) : readBack (asReal ρ) = ρ := by
  ext i j
  have h1 : ρ j i = conj (ρ i j) := (h.apply j i).symm
  simp only [readBack, asReal, h1]
  apply Complex.ext <;> simp; ring

lemma asReal_there {ρ : Matrix ι ι ℂ} (h : ρ.IsHermitian) : (fun a => (asReal ρ a : ℂ)) = there *ᵥ rows ρ := by
  funext a
  have h1 : ρ a.2 a.1 = conj (ρ a.1 a.2) := (h.apply a.2 a.1).symm
  have h2 : (swapM *ᵥ rows ρ) a = ρ a.2 a.1 := by
    simp only [mulVec, dotProduct, swapM, submatrix_apply, id, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    have : ∀ c : ι × ι, (a = c.swap) = (c = a.swap) := fun c => propext ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl
  rw [there, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, h2, h1, smul_eq_mul, smul_eq_mul, rows, asReal]
  apply Complex.ext <;> simp <;> ring

/-- **A turn of the code's iteration**: its linear equations over the real numbers have the mean over a long time as their solution. The code's `back @ x` is
`1/ε` of it, which the division by the trace takes out. -/
theorem turn_solves [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) {ε : ℝ} (hε : 0 < ε) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (ε • (1 : Matrix (ι × ι) (ι × ι) ℝ) - realM H J hbar) *ᵥ asReal (mean (gen H J hbar) ε ρ) = ε • asReal ρ := by
  obtain ⟨M, hM⟩ := bounded h J hbar
  set m := mean (gen H J hbar) ε ρ with hm
  have hs := mean_solves hM hε ρ
  have hmh := (mean_state h J hbar hε hρ).1.1
  have back : (home : Matrix (ι × ι) (ι × ι) ℂ) * there = 1 := mul_eq_one_comm.1 there_home
  have e1 : (realM H J hbar).map Complex.ofRealHom *ᵥ (fun a => (asReal m a : ℂ)) = there *ᵥ rows (gen H J hbar m) := by
    rw [asReal_there hmh, realM_eq, mulVec_mulVec, mul_assoc, back, mul_one, ← mulVec_mulVec, big_rows]
  have e2 : rows (gen H J hbar m) = (ε : ℂ) • rows m - (ε : ℂ) • rows ρ := by
    have : gen H J hbar m = (ε : ℂ) • m - (ε : ℂ) • ρ := by rw [← hs]; abel
    rw [this]; rfl
  rw [e2, mulVec_sub, mulVec_smul, mulVec_smul, ← asReal_there hmh, ← asReal_there hρ.1] at e1
  funext a
  have e3 := congrFun e1 a
  have e4 : ((realM H J hbar).map Complex.ofRealHom *ᵥ (fun a => (asReal m a : ℂ))) a = (((realM H J hbar) *ᵥ asReal m) a : ℝ) := by
    simp [mulVec, dotProduct]
  rw [e4] at e3
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e3
  have e5 : ((realM H J hbar) *ᵥ asReal m) a = ε * asReal m a - ε * asReal ρ a := by exact_mod_cast e3
  rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, e5, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring

/-! ### What the count says -/

/-- Rates do not grow, because the state does not. -/
lemma rate_le [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) (lam : ℂ) (hl : lam ∈ (big H J hbar).charpoly.roots) : lam.re ≤ 0 := by
  obtain ⟨M, hM⟩ := bounded h J hbar
  have h1 : Module.End.HasEigenvalue (toLin' (big H J hbar)) lam := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin']
    exact Polynomial.isRoot_of_mem_roots hl
  obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
  let ρ : Matrix ι ι ℂ := fun i j => v (i, j)
  have hv1 : v = rows ρ := rfl
  have e1 : gen H J hbar ρ = lam • ρ := by
    have h2 := hv.apply_eq_smul
    rw [toLin'_apply, hv1, big_rows] at h2
    ext i j
    exact congrFun h2 (i, j)
  have hne : ρ ≠ 0 := fun h0 => hv.2 (by rw [hv1, h0]; rfl)
  exact rate_nonpos hM e1 hne

/-- The zeros among the rates are as many as the steady matrices that are independent of each other. -/
theorem zeros_eq [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) :
    (big H J hbar).charpoly.roots.count 0 = Module.finrank ℂ (LinearMap.ker (gen H J hbar : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) := by
  obtain ⟨M, hM⟩ := bounded h J hbar
  set φ := toLin' (big H J hbar) with hφ
  let r : Matrix ι ι ℂ ≃ₗ[ℂ] (ι × ι → ℂ) :=
    { toFun := rows, invFun := fun v i j => v (i, j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hr : ∀ ρ, φ (r ρ) = r (gen H J hbar ρ) := fun ρ => big_rows H J hbar ρ
  -- what a power of it makes 0 it makes 0 itself
  have once : ∀ v, φ (φ v) = 0 → φ v = 0 := by
    intro v hv
    obtain ⟨ρ, rfl⟩ := r.surjective v
    rw [hr, hr, map_eq_zero_iff r r.injective] at hv
    rw [hr, map_eq_zero_iff r r.injective]
    exact no_drift hM hv
  have all : ∀ k v, (φ ^ k) v = 0 → φ v = 0 := by
    intro k
    induction k with
    | zero => intro v hv; rw [show v = 0 from hv, map_zero]
    | succ k ih =>
      intro v hv
      rw [pow_succ, mul_apply_eq_comp] at hv
      exact once v (ih _ hv)
  have hk : Module.End.maxGenEigenspace φ 0 = LinearMap.ker φ := by
    ext v
    rw [Module.End.mem_maxGenEigenspace, LinearMap.mem_ker, zero_smul, sub_zero]
    exact ⟨fun ⟨k, hk⟩ => all k v hk, fun h => ⟨1, by rwa [pow_one]⟩⟩
  have h1 := LinearMap.finrank_maxGenEigenspace_zero_eq φ
  rw [hk, charpoly_toLin'] at h1
  rw [Polynomial.count_roots, Polynomial.rootMultiplicity_eq_natTrailingDegree', ← h1]
  refine (LinearEquiv.finrank_eq (r.ofSubmodules _ _ ?_)).symm
  ext v
  rw [Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · rintro ⟨ρ, h2, rfl⟩
    change φ (r ρ) = 0
    rw [hr, show gen H J hbar ρ = 0 from h2, map_zero]
  · intro h2
    refine ⟨r.symm v, ?_, r.apply_symm_apply v⟩
    change gen H J hbar (r.symm v) = 0
    apply r.injective
    rw [← hr, r.apply_symm_apply, h2, map_zero]

/-- **`count` of the code**: with `x = 0.05 ε`, it is the number of independent steady matrices, off by at most `(x/|λ|)²/10` for each other rate `λ`. A rate of
`ε` or more is off by `2.5·10⁻⁴` at most, so that on up to 60 states one steady state gives less than the 1.9 that the code asks for. -/
theorem count_steady [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) {x : ℝ} (hx : 0 < x) (h1 : ∀ lam ∈ (big H J hbar).charpoly.roots, lam ≠ 0 → 2 * x ≤ ‖lam‖) :
    |combine (fun e => Real.log |(e • (1 : Matrix (ι × ι) (ι × ι) ℝ) - realM H J hbar).det|) x
        - Module.finrank ℂ (LinearMap.ker (gen H J hbar : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ))|
      ≤ (((big H J hbar).charpoly.roots.filter fun lam => lam ≠ 0).map fun lam => (x / ‖lam‖) ^ 2 / 10).sum := by
  have h2 := count_tells (big H J hbar) hx (rate_le J hbar h) h1
  rw [zeros_eq J hbar h] at h2
  have e : ∀ e : ℝ, |(e • (1 : Matrix (ι × ι) (ι × ι) ℝ) - realM H J hbar).det| = ‖((e : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) - big H J hbar).det‖ := fun e => by
    rw [← det_real, Complex.norm_real, Real.norm_eq_abs]
  simp only [e]
  exact h2

end Real

end QMKitChecks.Steady
