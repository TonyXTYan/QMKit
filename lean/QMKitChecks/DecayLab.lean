/-
How a density matrix fades in the labs, one diagonal at a time: `demos/parts/decay.js`.
-/
import QMKitChecks.Master
import QMKitChecks.SpinTurn

/-!
# Diagonals that fade by themselves

Each jump in `Decay` takes the level `i` to `i + step` and has a size for each level. The code never writes down the master equation. It writes down one small
matrix `M` for each diagonal of `ρ`, in `bands`, and takes `e^{tM}` of it. This file shows that this is the master equation, whatever the jumps are.

* `bands_eq` : **`M` is the master equation on its diagonal**: what `d/dt ρ` has at `(i + k, i)` is the sum over `c` of `M[i, c]` times `ρ[c + k, c]`, and no
  other diagonal comes in. A jump that stays on its level, which the code writes as one square, is in that.
* `after_eq` : so `e^{tM}` on each diagonal gives the diagonals of `e^{t𝓛}ρ`. `after_state` : what comes out is a density matrix, and the half above the
  diagonal is the conjugate of the one below, as the code fills it in.
* `phase_only` : with nothing but jumps that stay on their level each element falls as `e^{-t(a - b)²/2}`, which the code uses without its contour.
* `average_rate` : what a jump does to the mean of any `f(i)`: its rate from the level `i` is `size(i)²`, and it changes `f(i)` to `f(i + step)`.
* `falling_sq`, `falling_power`, `quanta_rate` : `falling(n, k)` is what `aᵏ` does to the number state `n`. The mean number of quanta falls at the rate that the
  lab's names for its rates promise, warmth included.
* `fall_eq`, `rise_eq`, `qubit_jumps` : the jumps of `n` qubits are `J₊`, `J₋` and `J_z`, and `turns` is the same about all three axes.
* `trace_eq`, `purity_eq` : `trace` and `purity` are `Tr ρ` and `Tr ρ²`.

Not here: the contour integral with its 24 points, by which the code works out `e^{tM}v` where a jump leaves its level, the elimination in it, and that the code
takes a diagonal whose elements are all below `10⁻¹²` for 0. Tests hold these against closed forms and a general solver.
-/

namespace QMKitChecks.DecayLab

open NormedSpace Matrix Finset
open Master (gen genG loss)
open scoped Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] matrixReal matrixRat matrixComplete

/-! ### Jumps up and down a ladder -/

/-- `{ step, size }`: how many levels up a jump goes, down if negative, and how strong it is from each level. -/
structure Jump where
  step : ℤ
  size : ℕ → ℝ

/-- `size` after the constructor of `Decay`: 0 where the jump would leave the `n` levels. -/
def Jump.cut (n : ℕ) (J : Jump) (i : ℕ) : ℝ := if 0 ≤ (i : ℤ) + J.step ∧ (i : ℤ) + J.step < n then J.size i else 0

/-- Its operator, `Σᵢ size(i)|i + step⟩⟨i|` on `n` levels. -/
def Jump.op (n : ℕ) (J : Jump) : Matrix (Fin n) (Fin n) ℂ := of fun x i => if (x : ℤ) = i + J.step then (J.size i : ℂ) else 0

/-- What the loop of `bands(k)` writes for one jump, at the row `i` and for what comes from the row `c`: the loss on the diagonal, and the gain `step` rows
further down. -/
noncomputable def Jump.band (n : ℕ) (J : Jump) (k i c : ℕ) : ℝ :=
  (if i = c then -(if J.step ≠ 0 then (J.cut n (i + k) * J.cut n (i + k) + J.cut n i * J.cut n i) / 2 else (J.cut n (i + k) - J.cut n i) ^ 2 / 2) else 0)
    + if J.step ≠ 0 ∧ (i : ℤ) = c + J.step then J.cut n (c + k) * J.cut n c else 0

/-- `bands(k)`: all jumps together. -/
noncomputable def bands (n : ℕ) (Js : List Jump) (k i c : ℕ) : ℝ := (Js.map fun J => J.band n k i c).sum

variable {n : ℕ}

/-- The size of a jump squared is the rate at which it empties its level. -/
theorem loss_op (J : Jump) : (J.op n)ᴴ * J.op n = diagonal fun i : Fin n => ((J.cut n i ^ 2 : ℝ) : ℂ) := by
  ext a b
  rw [Matrix.mul_apply, diagonal_apply]
  simp only [conjTranspose_apply, Jump.op, of_apply, apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal]
  by_cases h : 0 ≤ (a : ℤ) + J.step ∧ (a : ℤ) + J.step < n
  · set x : Fin n := ⟨((a : ℤ) + J.step).toNat, by omega⟩ with hx
    have hxa : ((x : ℕ) : ℤ) = a + J.step := by rw [hx]; exact Int.toNat_of_nonneg h.1
    rw [sum_eq_single x]
    · rw [ite_eq_left hxa]
      by_cases hab : a = b
      · subst hab; rw [ite_eq_left hxa, ite_eq_left rfl, Jump.cut, ite_eq_left h]; push_cast; ring
      · have hab' : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
        rw [ite_eq_right (by omega), ite_eq_right hab, mul_zero]
    · intro y _ hy
      have hy' : (y : ℕ) ≠ x := fun e => hy (Fin.ext e)
      rw [ite_eq_right (by omega), zero_mul]
    · exact fun h => absurd (mem_univ x) h
  · rw [sum_eq_zero fun x _ => by rw [ite_eq_right (by omega), zero_mul]]
    by_cases hab : a = b
    · subst hab; simp [Jump.cut, h]
    · rw [ite_eq_right hab]

/-- What comes in at `(i + k, i)` by one jump, as a sum over the elements of the same diagonal. -/
theorem gain_op (J : Jump) (ρ : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (x i : Fin n) (hx : (x : ℕ) = i + k) :
    (J.op n * ρ * (J.op n)ᴴ) x i = ∑ c : Fin n, ∑ y : Fin n, if (y : ℕ) = c + k ∧ (i : ℤ) = c + J.step then ((J.cut n y * J.cut n c : ℝ) : ℂ) * ρ y c else 0 := by
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  simp only [conjTranspose_apply, Jump.op, of_apply]
  by_cases hc : (i : ℤ) = c + J.step
  · by_cases hy : (y : ℕ) = c + k
    · have h1 : (x : ℤ) = y + J.step := by omega
      have := x.isLt; have := i.isLt
      rw [ite_eq_left h1, ite_eq_left hc, ite_eq_left ⟨hy, hc⟩, Jump.cut, Jump.cut, ite_eq_left (by omega), ite_eq_left (by omega), Complex.star_def,
          Complex.conj_ofReal]
      push_cast; ring
    · have h1 : ¬(x : ℤ) = y + J.step := by omega
      have h2 : ¬((y : ℕ) = c + k ∧ (i : ℤ) = c + J.step) := fun h => hy h.1
      rw [ite_eq_right h1, ite_eq_right h2]; ring
  · have h2 : ¬((y : ℕ) = c + k ∧ (i : ℤ) = c + J.step) := fun h => hc h.2
    rw [ite_eq_right hc, ite_eq_right h2, star_zero, mul_zero]

/-- The part of the master equation that one jump makes. -/
noncomputable def part (L ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L))

/-- The master equation with these jumps and no Hamiltonian, one jump after the other. -/
theorem gen_parts (Ls : List (Matrix (Fin n) (Fin n) ℂ)) (ρ : Matrix (Fin n) (Fin n) ℂ) : gen 0 Ls 1 ρ = (Ls.map fun L => part L ρ).sum := by
  have star_half : (genG 0 Ls 1)ᴴ = genG 0 Ls 1 := by
    simp only [genG, smul_zero, zero_sub, conjTranspose_neg, conjTranspose_smul, Master.star_loss]
    simp
  rw [Master.gen_apply, star_half]
  simp only [genG, smul_zero, zero_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
  induction Ls with
  | nil => simp [loss]
  | cons L Ls ih =>
    have star_half : (genG 0 Ls 1)ᴴ = genG 0 Ls 1 := by
      simp only [genG, smul_zero, zero_sub, conjTranspose_neg, conjTranspose_smul, Master.star_loss]
      simp
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih star_half, part, show loss (L :: Ls) = Lᴴ * L + loss Ls by simp [loss], add_mul, mul_add]
    simp only [smul_add]
    abel

/-- **`bands` is the master equation, one diagonal at a time.** What `dρ/dt` has at `(i + k, i)` comes from the same diagonal alone, by the numbers that
`bands(k)` holds. -/
theorem bands_eq (Js : List Jump) (ρ : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) (x i : Fin n) (hx : (x : ℕ) = i + k) :
    gen 0 (Js.map (Jump.op n)) 1 ρ x i = ∑ c : Fin n, ∑ y : Fin n, if (y : ℕ) = c + k then (bands n Js k i c : ℂ) * ρ y c else 0 := by
  rw [gen_parts, List.map_map]
  have one : ∀ J : Jump, part (J.op n) ρ x i = ∑ c : Fin n, ∑ y : Fin n, if (y : ℕ) = c + k then (J.band n k i c : ℂ) * ρ y c else 0 := by
    intro J
    have own : ∀ v : ℂ, v * ρ x i = ∑ c : Fin n, ∑ y : Fin n, if (y : ℕ) = c + k then (if (i : ℕ) = c then v else 0) * ρ y c else 0 := fun v => by
      rw [sum_eq_single i, sum_eq_single x]
      · rw [ite_eq_left hx, ite_eq_left rfl]
      · intro y _ hy
        have : (y : ℕ) ≠ x := fun e => hy (Fin.ext e)
        rw [ite_eq_right (by omega)]
      · exact fun h => absurd (mem_univ x) h
      · intro c _ hc
        have : (i : ℕ) ≠ c := fun e => hc (Fin.ext e.symm)
        exact sum_eq_zero fun y _ => by rw [ite_eq_right this, zero_mul, ite_self]
      · exact fun h => absurd (mem_univ i) h
    have e : part (J.op n) ρ x i = (J.op n * ρ * (J.op n)ᴴ) x i + (-((J.cut n (i + k) ^ 2 + J.cut n i ^ 2) / 2 : ℝ) : ℂ) * ρ x i := by
      rw [part, loss_op, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, hx, smul_eq_mul]
      push_cast; ring
    rw [e, gain_op J ρ k x i hx, own, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : (y : ℕ) = c + k
    · simp only [hy, true_and, ite_true, Jump.band]
      by_cases hs : J.step = 0
      · by_cases hi : (i : ℕ) = c
        · simp [hs, hi]; ring
        · simp [hs, hi]
      · by_cases hi : (i : ℕ) = c <;> by_cases hc : (i : ℤ) = c + J.step <;> simp [hs, hi, hc] <;> (left; ring)
    · simp [hy]
  induction Js with
  | nil => simp [bands]
  | cons J Js ih =>
    rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih, Function.comp_apply, one, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    split_ifs
    · rw [← add_mul, bands, bands, List.map_cons, List.sum_cons]; push_cast; ring
    · simp

/-! ### The state after a time -/

/-- The elements `ρ[i + k, i]`, and zeros where the diagonal has ended. -/
noncomputable def line (k : ℕ) (ρ : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℂ := if h : (i : ℕ) + k < n then ρ ⟨i + k, h⟩ i else 0

/-- `bands(k)` as a square matrix, filled up with zeros. -/
noncomputable def square (n : ℕ) (Js : List Jump) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i c => if (i : ℕ) + k < n ∧ (c : ℕ) + k < n then (bands n Js k i c : ℂ) else 0

theorem line_gen (Js : List Jump) (k : ℕ) (ρ : Matrix (Fin n) (Fin n) ℂ) : line k (gen 0 (Js.map (Jump.op n)) 1 ρ) = square n Js k *ᵥ line k ρ := by
  funext i
  rw [line, mulVec, dotProduct]
  split_ifs with h
  · rw [bands_eq Js ρ k ⟨i + k, h⟩ i rfl]
    refine sum_congr rfl fun c _ => ?_
    rw [square, of_apply, line]
    split_ifs with hc hc' hc'
    · rw [sum_eq_single ⟨c + k, hc'⟩, ite_eq_left rfl]
      · intro y _ hy
        have : (y : ℕ) ≠ c + k := fun e => hy (Fin.ext e)
        rw [ite_eq_right this]
      · exact fun h => absurd (mem_univ _) h
    · exact absurd hc.2 hc'
    · exact absurd ⟨h, hc'⟩ hc
    · rw [mul_zero]
      refine sum_eq_zero fun y _ => ?_
      have := y.isLt
      rw [ite_eq_right (by omega)]
  · refine (sum_eq_zero fun c _ => ?_).symm
    have : ¬((i : ℕ) + k < n ∧ (c : ℕ) + k < n) := fun h' => h h'.1
    rw [square, of_apply, ite_eq_right this, zero_mul]

/-- What carries one motion into another carries their exponentials. -/
theorem carry {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (T : V →L[ℂ] W) (D : V →L[ℂ] V) (A : W →L[ℂ] W) (h : ∀ x, T (D x) = A (T x)) (c : ℂ) (x : V) : T (exp (c • D) x) = exp (c • A) (T x) := by
  refine ((Series.hasSum_term D c x).mapL T).unique ?_
  convert Series.hasSum_term A c (T x) using 1
  funext k
  exact Series.term_map (T : V →ₗ[ℂ] W) h c x k

/-- `line k` as a map that limits go through. -/
noncomputable def lineL (k : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ρ => WithLp.toLp 2 (line k ρ)
      map_add' := fun ρ σ => by ext i; simp only [line, PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c ρ => by ext i; simp only [line, PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

/-- **`e^{tM}` on each diagonal is the whole master equation**: the diagonal `k` of `e^{t𝓛}ρ` is `e^{tM}` times the diagonal `k` of `ρ`, with `M` from `bands(k)`. -/
theorem after_eq (Js : List Jump) (k : ℕ) (t : ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    line k (exp ((t : ℂ) • gen 0 (Js.map (Jump.op n)) 1) ρ) = exp ((t : ℂ) • square n Js k) *ᵥ line k ρ := by
  have h := carry (lineL k) (gen 0 (Js.map (Jump.op n)) 1) (Series.asMap (square n Js k))
    (fun ρ => congrArg (WithLp.toLp 2) (line_gen Js k ρ)) t ρ
  rw [Series.exp_asMap] at h
  exact congrArg WithLp.ofLp h

/-- **What comes out is a density matrix** if one went in, with the same trace. And it is Hermitian, so its other half is the conjugate that the code writes
there. -/
theorem after_state [NeZero n] (Js : List Jump) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.PosSemidef) :
    let σ := exp ((t : ℂ) • gen 0 (Js.map (Jump.op n)) 1) ρ
    σ.PosSemidef ∧ σ.trace = ρ.trace ∧ ∀ i j, σ i j = star (σ j i) := by
  have : Nonempty (Fin n) := ⟨0⟩
  have h := Master.exp_state isHermitian_zero (Js.map (Jump.op n)) 1 ht hρ
  exact ⟨h.1, h.2, fun i j => (h.1.1.apply i j).symm⟩

/-- **With nothing but jumps that stay on their level** each element fades by itself, at half the square of the difference of the two sizes. -/
theorem phase_only (Js : List Jump) (h : ∀ J ∈ Js, J.step = 0) (t : ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} {i : Fin n} (hi : (i : ℕ) + k < n) :
    exp ((t : ℂ) • gen 0 (Js.map (Jump.op n)) 1) ρ ⟨i + k, hi⟩ i = Complex.exp (t * bands n Js k i i) * ρ ⟨i + k, hi⟩ i ∧
      bands n Js k i i = -(Js.map fun J => (J.size (i + k) - J.size i) ^ 2 / 2).sum := by
  constructor
  · have e : (t : ℂ) • square n Js k = diagonal fun i : Fin n => (t : ℂ) * if (i : ℕ) + k < n then (bands n Js k i i : ℂ) else 0 := by
      ext a b
      rw [Matrix.smul_apply, square, of_apply, diagonal_apply, smul_eq_mul]
      by_cases hab : a = b
      · subst hab; simp
      · have : bands n Js k a b = 0 := by
          refine List.sum_eq_zero fun v hv => ?_
          obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 hv
          have : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
          simp [Jump.band, h J hJ, this]
        simp [hab, this]
    have m := congrFun (after_eq Js k t ρ) i
    rw [e, exp_diagonal, mulVec_diagonal] at m
    simp only [line, hi, dite_true] at m
    rw [m, Pi.coe_exp, Complex.exp_eq_exp_ℂ]
    simp only [hi, ite_true]
  · rw [bands]
    induction Js with
    | nil => simp
    | cons J Js ih =>
      rw [List.map_cons, List.sum_cons, ih fun J hJ => h J (List.mem_cons_of_mem _ hJ), List.map_cons, List.sum_cons]
      have h0 := h J List.mem_cons_self
      have := i.isLt
      have c1 : J.cut n (i + k) = J.size (i + k) := by rw [Jump.cut, h0, ite_eq_left (by omega)]
      have c2 : J.cut n i = J.size i := by rw [Jump.cut, h0, ite_eq_left (by omega)]
      simp [Jump.band, h0, c1, c2]; ring

/-! ### What the jumps do to a mean -/

/-- `trace` of the code, from the real parts on the diagonal, for a matrix whose diagonal is real. -/
theorem trace_eq (ρ : Matrix (Fin n) (Fin n) ℂ) (h : ρ.IsHermitian) : ((∑ i, (ρ i i).re : ℝ) : ℂ) = ρ.trace := by
  rw [Matrix.trace, Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => Complex.conj_eq_iff_re.1 (h.apply i i)

/-- `purity` of the code, the sum of all squares, is `Tr ρ²`. -/
theorem purity_eq (ρ : Matrix (Fin n) (Fin n) ℂ) (h : ρ.IsHermitian) : ((∑ i, ∑ j, ((ρ i j).re * (ρ i j).re + (ρ i j).im * (ρ i j).im) : ℝ) : ℂ) =
    (ρ * ρ).trace := by
  rw [Matrix.trace, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← h.apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_apply]

/-- `average`: `Σ f(i) ρ[i, i]`. -/
noncomputable def average (f : ℕ → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i : Fin n, (f i : ℂ) * ρ i i

/-- **What each jump does to a mean**: from the level `i` it goes at the rate `size(i)²` and changes `f(i)` into `f(i + step)`. With `f = 1` nothing changes, so
the trace stays. -/
theorem average_rate (Js : List Jump) (f : ℕ → ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    average f (gen 0 (Js.map (Jump.op n)) 1 ρ) = ∑ i : Fin n, (((Js.map fun J => J.cut n i ^ 2 * (f ((i : ℤ) + J.step).toNat - f i)).sum : ℝ) : ℂ) * ρ i i := by
  have one : ∀ J : Jump, average f (part (J.op n) ρ) = ∑ i : Fin n, ((J.cut n i ^ 2 * (f ((i : ℤ) + J.step).toNat - f i) : ℝ) : ℂ) * ρ i i := by
    intro J
    have e : ∀ x : Fin n, part (J.op n) ρ x x = (J.op n * ρ * (J.op n)ᴴ) x x - ((J.cut n x ^ 2 : ℝ) : ℂ) * ρ x x := fun x => by
      rw [part, loss_op, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
      ring
    have g : ∀ x : Fin n, (J.op n * ρ * (J.op n)ᴴ) x x = ∑ c : Fin n, if (x : ℤ) = c + J.step then ((J.cut n c ^ 2 : ℝ) : ℂ) * ρ c c else 0 := fun x => by
      rw [gain_op J ρ 0 x x rfl]
      refine sum_congr rfl fun c _ => ?_
      rw [sum_eq_single c]
      · simp only [Nat.add_zero, true_and]; push_cast; simp only [sq]
      · intro y _ hy
        have h : ¬((y : ℕ) = c + 0 ∧ (x : ℤ) = c + J.step) := fun h => hy (Fin.ext h.1)
        rw [ite_eq_right h]
      · exact fun h => absurd (mem_univ c) h
    simp only [average, e, g, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : 0 ≤ (c : ℤ) + J.step ∧ (c : ℤ) + J.step < n
    · rw [sum_eq_single ⟨((c : ℤ) + J.step).toNat, by omega⟩]
      · have : (((⟨((c : ℤ) + J.step).toNat, by omega⟩ : Fin n) : ℕ) : ℤ) = c + J.step := Int.toNat_of_nonneg h.1
        rw [ite_eq_left this]; push_cast; ring
      · intro x _ hx
        have : ¬(x : ℤ) = c + J.step := fun e => hx (Fin.ext (by simp only; omega))
        rw [ite_eq_right this, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    · rw [sum_eq_zero fun x _ => by
        have := x.isLt
        have h' : ¬(x : ℤ) = c + J.step := fun e => h (by omega)
        rw [ite_eq_right h', mul_zero]]
      simp [Jump.cut, h]
  rw [gen_parts, List.map_map]
  induction Js with
  | nil => simp [average]
  | cons J Js ih =>
    have add : ∀ A B : Matrix (Fin n) (Fin n) ℂ, average f (A + B) = average f A + average f B := fun A B => by
      simp only [average, Matrix.add_apply, mul_add, sum_add_distrib]
    rw [List.map_cons, List.sum_cons, add, ih, Function.comp_apply, one, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [List.map_cons, List.sum_cons]; push_cast; ring

/-! ### An oscillator -/

/-- `falling(n, k)`: the root of `n(n - 1)…`, `k` factors, by the loop of the code. -/
noncomputable def falling (n k : ℕ) : ℝ := √(∏ i ∈ range k, max ((n : ℝ) - i) 0)

/-- Its square is `n(n - 1)…(n - k + 1)`, and 0 where there are fewer than `k` quanta. -/
theorem falling_sq (n k : ℕ) : falling n k ^ 2 = n.descFactorial k := by
  rw [falling, Real.sq_sqrt (prod_nonneg fun i _ => le_max_right _ _), Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine prod_congr rfl fun i _ => ?_
  rcases le_total i n with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.2 (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (sub_nonpos.2 (by exact_mod_cast h)), Nat.cast_zero]

/-- **It is what `aᵏ` does**: the jump by `k` levels down with the size `falling(n, k)` is the `k`-th power of the one by one level with the size `√n`. -/
theorem falling_power (N k : ℕ) : Jump.op N ⟨-k, fun i => falling i k⟩ = Jump.op N ⟨-1, fun i => √i⟩ ^ k := by
  induction k with
  | zero =>
    ext x i
    rw [pow_zero, Matrix.one_apply]
    simp [Jump.op, falling, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, ← ih]
    ext x i
    rw [Matrix.mul_apply]
    simp only [Jump.op, of_apply]
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · have h1 : ¬(x : ℤ) = i + -((k + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [ite_eq_right h1, sum_eq_zero fun y _ => by
        have : ¬(y : ℤ) = i + -1 := by omega
        rw [ite_eq_right this, mul_zero]]
    · have hi := i.isLt
      rw [sum_eq_single ⟨i - 1, by omega⟩]
      · have h1 : (((⟨i - 1, by omega⟩ : Fin N) : ℕ) : ℤ) = i + -1 := by push_cast [Nat.cast_sub h0]; ring
        rw [ite_eq_left h1]
        by_cases hx : (x : ℤ) = i + -((k + 1 : ℕ) : ℤ)
        · have h2 : (x : ℤ) = (((⟨i - 1, by omega⟩ : Fin N) : ℕ) : ℤ) + -(k : ℤ) := by rw [h1, hx]; push_cast; ring
          rw [ite_eq_left hx, ite_eq_left h2, ← Complex.ofReal_mul, falling, falling, ← Real.sqrt_mul (prod_nonneg fun i _ => le_max_right _ _), prod_range_succ']
          have e : ∀ j ∈ range k, max (((i : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ)) 0 = max (((i - 1 : ℕ) : ℝ) - j) 0 := fun j _ => by
            rw [Nat.cast_sub h0]; push_cast; congr 1; ring
          rw [prod_congr rfl e]
          simp
        · have h2 : ¬(x : ℤ) = (((⟨i - 1, by omega⟩ : Fin N) : ℕ) : ℤ) + -(k : ℤ) := by rw [h1]; push_cast at hx; omega
          rw [ite_eq_right hx, ite_eq_right h2, zero_mul]
      · intro y _ hy
        have : ¬(y : ℤ) = i + -1 := fun e => hy (Fin.ext (by simp only; omega))
        rw [ite_eq_right this, mul_zero]
      · exact fun h => absurd (mem_univ _) h

/-- `oscillatorJumps`, in its order. -/
noncomputable def oscillatorJumps (one warmth two three phase : ℝ) : List Jump :=
  [⟨-1, fun n => √(one * (1 + warmth)) * falling n 1⟩, ⟨1, fun n => √(one * warmth * (n + 1))⟩, ⟨-2, fun n => √two * falling n 2⟩,
    ⟨-3, fun n => √three * falling n 3⟩, ⟨0, fun n => √phase * n⟩]

/-- **The rates mean what their names say.** From the number state `i` the mean number of quanta changes at the rate `-one (1 + warmth) i` for quanta lost,
`+one warmth (i + 1)` for those that the surroundings give, but not beyond the last level, `-2 two i(i - 1)` for pairs and `-3 three i(i - 1)(i - 2)` for
threes. Noise in the phase takes nothing. -/
theorem quanta_rate {one warmth two three phase : ℝ} (h1 : 0 ≤ one) (hw : 0 ≤ warmth) (h2 : 0 ≤ two) (h3 : 0 ≤ three) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    average (fun i => i) (gen 0 ((oscillatorJumps one warmth two three phase).map (Jump.op n)) 1 ρ)
      = ∑ i : Fin n, ((-(one * (1 + warmth) * i) + (if (i : ℕ) + 1 < n then one * warmth * (i + 1) else 0) - 2 * (two * (i * (i - 1)))
        - 3 * (three * (i * (i - 1) * (i - 2))) : ℝ) : ℂ) * ρ i i := by
  rw [average_rate]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  have hi := i.isLt
  have d1 : ((i : ℕ).descFactorial 1 : ℝ) = i := by simp
  have d2 : ((i : ℕ).descFactorial 2 : ℝ) = i * (i - 1) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · simp [h]
    · rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.cast_mul, Nat.cast_sub h]; push_cast; ring
  have d3 : ((i : ℕ).descFactorial 3 : ℝ) = i * (i - 1) * (i - 2) := by
    rcases Nat.lt_or_ge (i : ℕ) 2 with h | h
    · interval_cases (i : ℕ) <;> simp [Nat.descFactorial]
    · rw [Nat.descFactorial_succ, Nat.cast_mul, d2, Nat.cast_sub h]; push_cast; ring
  have down : ∀ (k : ℕ) (r : ℝ), 0 ≤ r → (Jump.cut n ⟨-k, fun m => √r * falling m k⟩ i) ^ 2 * (((((i : ℕ) : ℤ) + -(k : ℤ)).toNat : ℝ) - i)
      = -(k * (r * (i : ℕ).descFactorial k)) := by
    intro k r hr
    rw [Jump.cut]
    split_ifs with h
    · have : ((((i : ℕ) : ℤ) + -(k : ℤ)).toNat : ℝ) = i - k := by
        have h4 : ((((i : ℕ) : ℤ) + -(k : ℤ)).toNat : ℤ) = i - k := by rw [Int.toNat_of_nonneg h.1]; ring
        exact_mod_cast h4
      rw [this, mul_pow, Real.sq_sqrt hr, falling_sq]; ring
    · have : (i : ℕ) < k := by simp only at h; omega
      rw [Nat.descFactorial_eq_zero_iff_lt.2 this]; simp
  have u1 := down 1 (one * (1 + warmth)) (by positivity)
  have u2 := down 2 two h2
  have u3 := down 3 three h3
  rw [d1] at u1
  rw [d2] at u2
  rw [d3] at u3
  have up : (Jump.cut n ⟨1, fun m => √(one * warmth * (m + 1))⟩ i) ^ 2 * (((((i : ℕ) : ℤ) + 1).toNat : ℝ) - i) =
      if (i : ℕ) + 1 < n then one * warmth * (i + 1) else 0 := by
    have e : ((((i : ℕ) : ℤ) + 1).toNat : ℝ) = i + 1 := by
      have : (((i : ℕ) : ℤ) + 1).toNat = i + 1 := by omega
      rw [this]; push_cast; ring
    rw [Jump.cut, e]
    by_cases h : (i : ℕ) + 1 < n
    · rw [ite_eq_left (by simp only; omega), ite_eq_left h, Real.sq_sqrt (by positivity)]; ring
    · rw [ite_eq_right (by simp only; omega), ite_eq_right h]; ring
  rw [Complex.ofReal_inj]
  simp only [oscillatorJumps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show ((-1 : ℤ)) = -((1 : ℕ) : ℤ) by norm_num, show ((-2 : ℤ)) = -((2 : ℕ) : ℤ) by norm_num, show ((-3 : ℤ)) = -((3 : ℕ) : ℤ) by norm_num, u1, u2, u3, up]
  simp; ring

/-! ### Qubits that all feel the same -/

section qubits
variable (m : ℕ)

/-- `J₊`, which takes a qubit from 1 to 0, so the level `k` to `k - 1`. -/
noncomputable def raise : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Spin.Jx m + Complex.I • Spin.Jy m

/-- `J₋`. -/
noncomputable def sink : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Spin.Jx m - Complex.I • Spin.Jy m

theorem raise_eq : raise m = Spin.cplx ((2 : ℝ) • Spin.up m) := by
  rw [raise, Spin.Jx, Spin.Jy, smul_smul, Complex.I_mul_I]
  ext a b; simp; ring

theorem sink_eq : sink m = Spin.cplx ((2 : ℝ) • Spin.down m) := by
  rw [sink, Spin.Jx, Spin.Jy, smul_smul, Complex.I_mul_I]
  ext a b; simp; ring

/-- The jump down one level with the size `r · fall(k)` is `r J₊`. -/
theorem fall_eq (r : ℝ) : Jump.op (m + 1) ⟨-1, fun k => r * √(k * (m - k + 1))⟩ = (r : ℂ) • raise m := by
  rw [raise_eq]
  ext a b
  simp only [Jump.op, of_apply, Matrix.smul_apply, map_apply, Spin.up, smul_eq_mul]
  by_cases h : (b : ℕ) = a + 1
  · have h' : (a : ℤ) = b + -1 := by omega
    rw [ite_eq_left h', ite_eq_left h, Spin.beside, h]
    push_cast
    rw [show (m : ℝ) - (a + 1) + 1 = m - a by ring]; ring
  · have h' : ¬(a : ℤ) = b + -1 := by omega
    rw [ite_eq_right h', ite_eq_right h]; simp

/-- The jump up one level with the size `r · rise(k)` is `r J₋`. -/
theorem rise_eq (r : ℝ) : Jump.op (m + 1) ⟨1, fun k => r * √((k + 1) * (m - k))⟩ = (r : ℂ) • sink m := by
  rw [sink_eq]
  ext a b
  simp only [Jump.op, of_apply, Matrix.smul_apply, map_apply, Spin.down, smul_eq_mul]
  by_cases h : (a : ℕ) = b + 1
  · have h' : (a : ℤ) = b + 1 := by omega
    rw [ite_eq_left h', ite_eq_left h, Spin.beside]
    push_cast; ring
  · have h' : ¬(a : ℤ) = b + 1 := by omega
    rw [ite_eq_right h', ite_eq_right h]; simp

theorem level_eq (r : ℝ) : Jump.op (m + 1) ⟨0, fun k => r * ((m : ℝ) / 2 - k)⟩ = (r : ℂ) • Spin.Jz m := by
  ext a b
  simp only [Jump.op, of_apply, Matrix.smul_apply, Spin.Jz, map_apply, Spin.level, smul_eq_mul, diagonal_apply]
  by_cases h : a = b
  · subst h; simp
  · have h' : ¬(a : ℤ) = b + 0 := fun e => h (Fin.ext (by omega))
    rw [ite_eq_right h', ite_eq_right h]; simp

/-- `qubitJumps(m, …)`, in its order. -/
noncomputable def qubitJumps (phase relax warmth turns : ℝ) : List Jump :=
  [⟨0, fun k => √(phase + turns) * ((m : ℝ) / 2 - k)⟩, ⟨-1, fun k => √(relax * (1 + warmth) + turns / 2) * √(k * (m - k + 1))⟩,
    ⟨1, fun k => √(relax * warmth + turns / 2) * √((k + 1) * (m - k))⟩]

theorem part_smul {n : ℕ} (r : ℝ) (hr : 0 ≤ r) (L ρ : Matrix (Fin n) (Fin n) ℂ) : part (((√r : ℝ) : ℂ) • L) ρ = (r : ℂ) • part L ρ := by
  have e : ((√r : ℝ) : ℂ) * ((√r : ℝ) : ℂ) = r := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  simp only [part, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul, e, smul_sub, smul_add]
  congr 2 <;> rw [mul_comm]

/-- Up and down together do half as much as both flat axes together would. -/
theorem flat_axes (ρ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : part (raise m) ρ + part (sink m) ρ = (2 : ℂ) • (part (Spin.Jx m) ρ + part (Spin.Jy m) ρ) := by
  obtain ⟨hx, hy, -⟩ := Spin.hermitian m
  have r : (raise m)ᴴ = sink m := by
    rw [raise, sink, conjTranspose_add, conjTranspose_smul, hx.eq, hy.eq, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have s : (sink m)ᴴ = raise m := by rw [← r, conjTranspose_conjTranspose]
  rw [part, part, part, part, r, s, hx.eq, hy.eq, raise, sink]
  generalize Spin.Jx m = x
  generalize Spin.Jy m = y
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  simp only [smul_smul, mul_assoc, Complex.I_mul_I]
  module

/-- **The jumps of `m` qubits**: noise in the phase is `J_z`, relaxing `J₊` at the rate `1 + warmth` and `J₋` at the rate `warmth`, and `turns` is `J_x`, `J_y`
and `J_z` at one rate, so it prefers no axis. -/
theorem qubit_jumps {phase relax warmth turns : ℝ} (hp : 0 ≤ phase) (hr : 0 ≤ relax) (hw : 0 ≤ warmth) (ht : 0 ≤ turns) (ρ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    gen 0 ((qubitJumps m phase relax warmth turns).map (Jump.op (m + 1))) 1 ρ
      = (phase : ℂ) • part (Spin.Jz m) ρ + ((relax * (1 + warmth) : ℝ) : ℂ) • part (raise m) ρ + ((relax * warmth : ℝ) : ℂ) • part (sink m) ρ
        + (turns : ℂ) • (part (Spin.Jx m) ρ + part (Spin.Jy m) ρ + part (Spin.Jz m) ρ) := by
  rw [gen_parts]
  simp only [qubitJumps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [level_eq, fall_eq, rise_eq, part_smul _ (by positivity), part_smul _ (by positivity), part_smul _ (by positivity)]
  have h := flat_axes m ρ
  have h' : part (Spin.Jx m) ρ + part (Spin.Jy m) ρ = (1 / 2 : ℂ) • (part (raise m) ρ + part (sink m) ρ) := by rw [h, smul_smul]; norm_num
  rw [h']
  push_cast
  module

end qubits

end QMKitChecks.DecayLab
