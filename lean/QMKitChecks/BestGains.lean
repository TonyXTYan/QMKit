/-
The gains of `steadyGains` in `js/fluid.js` are the best: no gains do better in the long run, and the best filter gets to them from every start.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import QMKitChecks.Camera

/-!
# The best gains for a loop with a camera

`P` holds the variances of what a filter has wrong about a wave just before a look: of the place, of place and rate together, and of the rate. A look at the place
has
the noise `N`, the filter puts the place right by `K` and the rate by `L` of what the look shows it to be off, the light kicks the rate by `J` in the mean square,
and the
wave swings on. `after K L P` are the variances just before the next look, for any gains at all.

* `square` : other gains than `gains P` add the square of how far off they are, so that at each look those are the best (`best_le`).
* `best_first` : a filter that takes the best gains at each look is never behind one with any other gains, the same for all looks or not, from the same start.
* `gains_settle` : from every start the best filter gets to the variances `wrong` of `Camera.lean`, and its gains to those of `steadyGains`.
* `steady_best` : so in the long run no filter of this kind has less wrong than the one with the gains of `steadyGains`, in the place, in the rate or in any mixture
of both.
* `steady_least` : a filter with gains that stay the same, and whose variances stand still, has variances no smaller than `wrong`.

That the noise of a look and the kicks have nothing to do with each other or with what was wrong before is what `after` stands for. The blur, `trust` and `memory`,
with which `cool` may leave these gains, are not in it.
-/

namespace QMKitChecks.BestGains

open Matrix Camera Filter Topology

/-- The mean square of the mixture `v` of place and rate. -/
def spread (P : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : ℝ := v ⬝ᵥ P *ᵥ v

/-- In no mixture of place and rate is `P` larger than `Q`. -/
def Below (P Q : Matrix (Fin 2) (Fin 2) ℝ) : Prop := ∀ v, spread P v ≤ spread Q v

/-- From one look to the next, with any gains. -/
noncomputable def after (ω c s N J K L : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  swing ω c s * (left K L * P * (left K L)ᵀ + N • !![K * K, K * L; L * K, L * L] + !![0, 0; 0, J]) * (swing ω c s)ᵀ

/-- The Kalman filter's gains for the variances `P`. -/
noncomputable def gains (N : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × ℝ := (P 0 0 / (P 0 0 + N), P 1 0 / (P 0 0 + N))

noncomputable def best (ω c s N J : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := after ω c s N J (gains N P).1 (gains N P).2 P

/-- What a look and a swing do to an error, for the best gains at `P`. -/
noncomputable def carries (ω c s N : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := swing ω c s * left (gains N P).1 (gains N P).2

variable {ω c s N J : ℝ}

/-- What variances are: symmetric and never negative. -/
structure Var (P : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  symm : Pᵀ = P
  nonneg : ∀ v, 0 ≤ spread P v

private lemma left_T (K L : ℝ) : (left K L)ᵀ = !![1 - K, -L; 0, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [left]

private lemma left_mul (K L : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    left K L * P = !![(1 - K) * P 0 0, (1 - K) * P 0 1; P 1 0 - L * P 0 0, P 1 1 - L * P 0 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [left, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma squash (K L K' L' : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    left K L * P * (left K' L')ᵀ = !![(1 - K) * P 0 0 * (1 - K'), (1 - K) * (P 0 1 - L' * P 0 0);
      (P 1 0 - L * P 0 0) * (1 - K'), P 1 1 - L * P 0 1 - L' * (P 1 0 - L * P 0 0)] := by
  rw [left_mul, left_T]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma spread_eq (P : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : spread P v = P 0 0 * v 0 ^ 2 + (P 0 1 + P 1 0) * (v 0 * v 1) + P 1 1 * v 1 ^ 2 := by
  simp [spread, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma Var.off {P : Matrix (Fin 2) (Fin 2) ℝ} (h : Var P) : P 0 1 = P 1 0 := by
  have := congrFun (congrFun h.symm 1) 0
  simpa using this

lemma Var.place {P : Matrix (Fin 2) (Fin 2) ℝ} (h : Var P) : 0 ≤ P 0 0 := by
  have := h.nonneg ![1, 0]; simpa [spread_eq] using this

lemma spread_add (P Q : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : spread (P + Q) v = spread P v + spread Q v := by simp [spread_eq]; ring

/-- Carrying a matrix along by `M` asks for its spread in the mixture `Mᵀv`. -/
lemma spread_carry (M P : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : spread (M * P * Mᵀ) v = spread P (Mᵀ *ᵥ v) := by
  rw [spread, spread, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

private lemma after_split (K L : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) :
    after ω c s N J K L P = (swing ω c s * left K L) * P * (swing ω c s * left K L)ᵀ
      + swing ω c s * (N • !![K * K, K * L; L * K, L * L] + !![0, 0; 0, J]) * (swing ω c s)ᵀ := by
  rw [after, transpose_mul]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]

lemma after_symm {K L : ℝ} {P : Matrix (Fin 2) (Fin 2) ℝ} (h : Pᵀ = P) : (after ω c s N J K L P)ᵀ = after ω c s N J K L P := by
  have e1 : (!![K * K, K * L; L * K, L * L] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![K * K, K * L; L * K, L * L] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  have e2 : (!![0, 0; 0, J] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![0, 0; 0, J] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  simp only [after, transpose_mul, transpose_add, transpose_smul, transpose_transpose, h, e1, e2, Matrix.mul_assoc]

lemma after_var {K L : ℝ} (hN : 0 ≤ N) (hJ : 0 ≤ J) {P : Matrix (Fin 2) (Fin 2) ℝ} (h : Var P) : Var (after ω c s N J K L P) := by
  refine ⟨after_symm h.symm, fun v => ?_⟩
  rw [after_split, spread_add, spread_carry, spread_carry, spread_add]
  have h1 := h.nonneg ((swing ω c s * left K L)ᵀ *ᵥ v)
  set u := (swing ω c s)ᵀ *ᵥ v
  have h2 : spread (N • !![K * K, K * L; L * K, L * L]) u = N * (K * u 0 + L * u 1) ^ 2 := by simp [spread_eq]; ring
  have h3 : spread !![0, 0; 0, J] u = J * u 1 ^ 2 := by simp [spread_eq]
  rw [h2, h3]; positivity

/-- More wrong before a look is more wrong after it, for the same gains. -/
lemma after_mono (K L : ℝ) {P Q : Matrix (Fin 2) (Fin 2) ℝ} (h : Below P Q) : Below (after ω c s N J K L P) (after ω c s N J K L Q) := by
  intro v
  simp only [after_split, spread_add, spread_carry]
  linarith [h ((swing ω c s * left K L)ᵀ *ᵥ v)]

/-- **Completing the square**: what other gains `K` and `L` leave wrong is what the best ones do, and `P₀₀ + N` times the square of the difference of the gains
besides. -/
theorem square (hN : 0 < N) (K L : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ} (h : Var P) (v : Fin 2 → ℝ) :
    spread (after ω c s N J K L P) v = spread (best ω c s N J P) v
      + (P 0 0 + N) * ((K - (gains N P).1) * ((swing ω c s)ᵀ *ᵥ v) 0 + (L - (gains N P).2) * ((swing ω c s)ᵀ *ᵥ v) 1) ^ 2 := by
  have hp : P 0 0 + N ≠ 0 := (add_pos_of_nonneg_of_pos h.place hN).ne'
  simp only [best, after, spread_carry, squash]
  set u := (swing ω c s)ᵀ *ᵥ v
  have h1 := h.off
  simp [spread_eq, gains, h1]
  field_simp
  ring

theorem best_le (hN : 0 < N) (K L : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ} (h : Var P) : Below (best ω c s N J P) (after ω c s N J K L P) := by
  intro v
  rw [square hN K L h v]
  have := add_pos_of_nonneg_of_pos h.place hN
  nlinarith [mul_nonneg this.le (sq_nonneg ((K - (gains N P).1) * ((swing ω c s)ᵀ *ᵥ v) 0 + (L - (gains N P).2) * ((swing ω c s)ᵀ *ᵥ v) 1))]

lemma best_mono (hN : 0 < N) {P Q : Matrix (Fin 2) (Fin 2) ℝ} (hP : Var P) (h : Below P Q) : Below (best ω c s N J P) (best ω c s N J Q) :=
  fun v => (best_le hN _ _ hP v).trans (after_mono _ _ h v)

/-- The variances of a filter with the gains `g j` at look `j`, and of the one with the best gains at each look. -/
noncomputable def course (ω c s N J : ℝ) (g : ℕ → ℝ × ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => P
  | j + 1 => after ω c s N J (g j).1 (g j).2 (course ω c s N J g P j)
noncomputable def bestCourse (ω c s N J : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => P
  | j + 1 => best ω c s N J (bestCourse ω c s N J P j)

lemma bestCourse_var (hN : 0 ≤ N) (hJ : 0 ≤ J) {P : Matrix (Fin 2) (Fin 2) ℝ} (h : Var P) (j : ℕ) : Var (bestCourse ω c s N J P j) := by
  induction j with
  | zero => exact h
  | succ j ih => exact after_var hN hJ ih

/-- **The best gains at each look are the best for all looks to come**: from the same start, a filter with any gains is never ahead. -/
theorem best_first (hN : 0 < N) (hJ : 0 ≤ J) (g : ℕ → ℝ × ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ} (h : Var P) (j : ℕ) :
    Below (bestCourse ω c s N J P j) (course ω c s N J g P j) := by
  induction j with
  | zero => exact fun v => le_rfl
  | succ j ih => exact fun v => (best_le hN _ _ (bestCourse_var hN.le hJ h j) v).trans (after_mono _ _ ih v)

/-! ### It settles -/

/-- With the best gains the two forms of the next variances are the same: this one, and that of `Steady`. -/
lemma best_short (hN : 0 < N) {P : Matrix (Fin 2) (Fin 2) ℝ} (h : Var P) :
    best ω c s N J P = swing ω c s * (left (gains N P).1 (gains N P).2 * P + !![0, 0; 0, J]) * (swing ω c s)ᵀ := by
  have hp : P 0 0 + N ≠ 0 := (add_pos_of_nonneg_of_pos h.place hN).ne'
  rw [best, after, squash, left_mul]
  congr 2
  have h1 := h.off
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gains, h1] <;> field_simp <;> ring

/-- The difference of two filters with the best gains is carried along by both. -/
lemma best_sub (hN : 0 < N) {P R : Matrix (Fin 2) (Fin 2) ℝ} (hP : Var P) (hR : Var R) :
    best ω c s N J R - best ω c s N J P = carries ω c s N P * (R - P) * (carries ω c s N R)ᵀ := by
  have hp : P 0 0 + N ≠ 0 := (add_pos_of_nonneg_of_pos hP.place hN).ne'
  have hr : R 0 0 + N ≠ 0 := (add_pos_of_nonneg_of_pos hR.place hN).ne'
  have key : left (gains N R).1 (gains N R).2 * R - left (gains N P).1 (gains N P).2 * P
      = left (gains N P).1 (gains N P).2 * (R - P) * (left (gains N R).1 (gains N R).2)ᵀ := by
    have h1 := hP.off
    have h2 := hR.off
    rw [squash, left_mul, left_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gains, h1, h2] <;> field_simp <;> ring
  rw [best_short hN hR, best_short hN hP, ← Matrix.sub_mul, ← Matrix.mul_sub, add_sub_add_right_eq_sub, key, carries, carries, transpose_mul]
  simp only [Matrix.mul_assoc]

/-- What an error has become after `j` looks, whose variances were those of the best filter. -/
noncomputable def carried (ω c s N J : ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | j + 1 => carries ω c s N (bestCourse ω c s N J R j) * carried ω c s N J R j

lemma course_sub (hN : 0 < N) (hJ : 0 ≤ J) {P R : Matrix (Fin 2) (Fin 2) ℝ} (hP : Var P) (hfix : best ω c s N J P = P) (hR : Var R) (j : ℕ) :
    bestCourse ω c s N J R j - P = carries ω c s N P ^ j * (R - P) * (carried ω c s N J R j)ᵀ := by
  induction j with
  | zero => simp [bestCourse, carried]
  | succ j ih =>
    have h1 := best_sub (ω := ω) (c := c) (s := s) (J := J) hN hP (bestCourse_var (ω := ω) (c := c) (s := s) hN.le hJ hR j)
    rw [hfix, ih] at h1
    rw [bestCourse, h1, carried, transpose_mul, pow_succ']
    simp only [Matrix.mul_assoc]

/-- The spread of the best filter is at least what the first one has become. -/
lemma carried_le (hN : 0 ≤ N) (hJ : 0 ≤ J) (R : Matrix (Fin 2) (Fin 2) ℝ) (j : ℕ) (v : Fin 2 → ℝ) :
    spread R ((carried ω c s N J R j)ᵀ *ᵥ v) ≤ spread (bestCourse ω c s N J R j) v := by
  induction j generalizing v with
  | zero => simp [bestCourse, carried]
  | succ j ih =>
    rw [bestCourse, best, after_split, spread_add, spread_carry, spread_carry, spread_add, carried, transpose_mul, ← mulVec_mulVec]
    refine (ih _).trans ?_
    set K := (gains N (bestCourse ω c s N J R j)).1
    set L := (gains N (bestCourse ω c s N J R j)).2
    set u := (swing ω c s)ᵀ *ᵥ v
    have h2 : spread (N • !![K * K, K * L; L * K, L * L]) u = N * (K * u 0 + L * u 1) ^ 2 := by simp [spread_eq]; ring
    have h3 : spread !![0, 0; 0, J] u = J * u 1 ^ 2 := by simp [spread_eq]
    rw [h2, h3]
    have : 0 ≤ N * (K * u 0 + L * u 1) ^ 2 + J * u 1 ^ 2 := by positivity
    change _ ≤ spread _ ((carries ω c s N (bestCourse ω c s N J R j))ᵀ *ᵥ v) + _
    linarith

/-- A matrix with two eigenvalues that are not real, of the size `√det < 1`, has powers that die out: it shrinks a positive form by `det` each time. -/
lemma powers_die {M : Matrix (Fin 2) (Fin 2) ℝ} (hd : M.det < 1) (hd0 : 0 < M.det) (ht : M.trace ^ 2 < 4 * M.det) (i k : Fin 2) :
    Tendsto (fun j => (M ^ j) i k) atTop (𝓝 0) := by
  set a := M 0 0; set b := M 0 1; set e := M 1 0; set d := M 1 1
  have hdet : M.det = a * d - b * e := det_fin_two M
  have htr : M.trace = a + d := trace_fin_two M
  rw [hdet, htr] at ht
  -- the form e·x² + (d − a)·xy − b·y², times the sign of e
  have hbe : b * e < 0 := by nlinarith [sq_nonneg (a - d)]
  have he : e ≠ 0 := fun h => by rw [h] at hbe; simp at hbe
  let W : (Fin 2 → ℝ) → ℝ := fun v => e * (e * v 0 ^ 2 + (d - a) * (v 0 * v 1) - b * v 1 ^ 2)
  have hstep : ∀ v, W (M *ᵥ v) = M.det * W v := fun v => by
    simp only [W, mulVec, dotProduct, Fin.sum_univ_two]
    change e * (e * (a * v 0 + b * v 1) ^ 2 + (d - a) * ((a * v 0 + b * v 1) * (e * v 0 + d * v 1)) - b * (e * v 0 + d * v 1) ^ 2) = _
    rw [hdet]; ring
  set g := -(4 * (b * e)) - (d - a) ^ 2 with hg
  have hg0 : 0 < g := by rw [hg]; nlinarith
  have hpow : ∀ (j : ℕ) v, W (M ^ j *ᵥ v) = M.det ^ j * W v := fun j v => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', ← mulVec_mulVec, hstep, ih, pow_succ']; ring
  have hW : ∀ v, g * v 1 ^ 2 ≤ 4 * W v ∧ g * (e * v 0) ^ 2 ≤ -(4 * (b * e)) * W v := fun v => by
    constructor
    · have : 4 * W v = (2 * e * v 0 + (d - a) * v 1) ^ 2 + g * v 1 ^ 2 := by simp only [W, hg]; ring
      rw [this]; nlinarith [sq_nonneg (2 * e * v 0 + (d - a) * v 1)]
    · have : 4 * (-(b * e) * W v) = (2 * (b * e) * v 1 - (d - a) * (e * v 0)) ^ 2 + g * (e * v 0) ^ 2 := by simp only [W, hg]; ring
      nlinarith [sq_nonneg (2 * (b * e) * v 1 - (d - a) * (e * v 0))]
  have hz : Tendsto (fun j : ℕ => M.det ^ j) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hd0.le hd
  -- the column `k` of the power is the power on a unit vector
  set v : Fin 2 → ℝ := Pi.single k 1 with hv
  have hcol : ∀ j, (M ^ j) i k = (M ^ j *ᵥ v) i := fun j => by rw [hv, mulVec_single_one]; rfl
  have sqz : ∀ f : ℕ → ℝ, (∃ C, ∀ j, f j ^ 2 ≤ C * M.det ^ j) → Tendsto f atTop (𝓝 0) := by
    rintro f ⟨C, hC⟩
    have h1 : Tendsto (fun j => f j ^ 2) atTop (𝓝 0) := squeeze_zero (fun j => sq_nonneg _) hC (by simpa using hz.const_mul C)
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2
  simp only [hcol]
  refine sqz _ ?_
  fin_cases i
  · refine ⟨-(4 * (b * e)) * W v / (g * e ^ 2), fun j => ?_⟩
    have h1 := (hW (M ^ j *ᵥ v)).2
    rw [hpow] at h1
    have he2 : 0 < e ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    change (M ^ j *ᵥ v) 0 ^ 2 * _ ≤ _
    nlinarith
  · refine ⟨4 * W v / g, fun j => ?_⟩
    have h1 := (hW (M ^ j *ᵥ v)).1
    rw [hpow] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hg0]
    change (M ^ j *ᵥ v) 1 ^ 2 * _ ≤ _
    nlinarith

/-- With gains that stay the same, what lies between two sets of variances is carried along by the same matrix. -/
lemma same_sub (K L : ℝ) {P : Matrix (Fin 2) (Fin 2) ℝ} (hfix : after ω c s N J K L P = P) (R : Matrix (Fin 2) (Fin 2) ℝ) (j : ℕ) :
    course ω c s N J (fun _ => (K, L)) R j - P = (swing ω c s * left K L) ^ j * (R - P) * ((swing ω c s * left K L) ^ j)ᵀ := by
  induction j with
  | zero => simp [course]
  | succ j ih =>
    have h1 : course ω c s N J (fun _ => (K, L)) R (j + 1) - P
        = (swing ω c s * left K L) * (course ω c s N J (fun _ => (K, L)) R j - P) * (swing ω c s * left K L)ᵀ := by
      conv_lhs => rw [course, ← hfix]
      rw [after_split, after_split, add_sub_add_right_eq_sub, ← Matrix.sub_mul, ← Matrix.mul_sub]
    generalize swing ω c s * left K L = M at *
    rw [h1, ih, pow_succ', transpose_mul]
    simp only [Matrix.mul_assoc]

private lemma triple_tendsto {A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} (D : Matrix (Fin 2) (Fin 2) ℝ) (hA : ∀ i k, Tendsto (fun j => A j i k) atTop (𝓝 0))
    {C : ℝ} (hB : ∀ j i k, |B j i k| ≤ C) (i k : Fin 2) : Tendsto (fun j => (A j * D * B j) i k) atTop (𝓝 0) := by
  have h : ∀ a b : Fin 2, Tendsto (fun j => A j i a * D a b * B j b k) atTop (𝓝 0) := fun a b => by
    have h1 : Tendsto (fun j => |A j i a| * (|D a b| * C)) atTop (𝓝 0) := by simpa using (hA i a).abs.mul_const (|D a b| * C)
    refine squeeze_zero_norm (fun j => ?_) h1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_assoc]
    gcongr
    exact hB j b k
  have e : ∀ j, (A j * D * B j) i k = A j i 0 * D 0 0 * B j 0 k + A j i 1 * D 1 0 * B j 0 k + (A j i 0 * D 0 1 * B j 1 k + A j i 1 * D 1 1 * B j 1 k) := fun j => by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  simp only [e]
  simpa using ((h 0 0).add (h 1 0)).add ((h 0 1).add (h 1 1))

/-- What the settled filter is, in the words used here. -/
structure Settled (ω c s N J : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  var : Var P
  fixed : best ω c s N J P = P
  dies : ∀ i k, Tendsto (fun j => (carries ω c s N P ^ j) i k) atTop (𝓝 0)

/-- A start that leaves no mixture of place and rate without doubt. -/
def Doubtful (R : Matrix (Fin 2) (Fin 2) ℝ) : Prop := ∃ l, 0 < l ∧ ∀ v, l * (v 0 ^ 2 + v 1 ^ 2) ≤ spread R v

private lemma settle_from_doubt (hN : 0 < N) (hJ : 0 ≤ J) {P R : Matrix (Fin 2) (Fin 2) ℝ} (hP : Settled ω c s N J P) (hR : Var R) (hl : Doubtful R) (i k : Fin 2) :
    Tendsto (fun j => bestCourse ω c s N J R j i k) atTop (𝓝 (P i k)) := by
  -- the gains of the settled filter hold the variances down
  have same : ∀ i k, Tendsto (fun j => (course ω c s N J (fun _ => gains N P) R j) i k) atTop (𝓝 (P i k)) := fun i k => by
    have hfix : after ω c s N J (gains N P).1 (gains N P).2 P = P := hP.fixed
    have hB : ∃ C, ∀ j i k, |((carries ω c s N P ^ j)ᵀ) i k| ≤ C := by
      have h1 : ∀ i k, ∃ C, ∀ j, |(carries ω c s N P ^ j) i k| ≤ C := fun i k => by
        obtain ⟨C, hC⟩ := (hP.dies i k).abs.bddAbove_range
        exact ⟨C, fun j => hC ⟨j, rfl⟩⟩
      choose C hC using h1
      refine ⟨|C 0 0| + |C 0 1| + (|C 1 0| + |C 1 1|), fun j i k => ?_⟩
      have h2 : ∀ a b, |C a b| ≤ |C 0 0| + |C 0 1| + (|C 1 0| + |C 1 1|) := fun a b => by
        have := abs_nonneg (C 0 0); have := abs_nonneg (C 0 1); have := abs_nonneg (C 1 0); have := abs_nonneg (C 1 1)
        fin_cases a <;> fin_cases b <;> simp <;> linarith
      exact (hC k i j).trans ((le_abs_self _).trans (h2 k i))
    obtain ⟨C, hC⟩ := hB
    have h1 := (triple_tendsto (R - P) hP.dies hC i k).add_const (P i k)
    rw [zero_add] at h1
    refine h1.congr fun j => ?_
    have h2 := congrFun (congrFun (same_sub _ _ hfix R j) i) k
    rw [Matrix.sub_apply] at h2
    change ((swing ω c s * left (gains N P).1 (gains N P).2) ^ j * (R - P) * ((swing ω c s * left (gains N P).1 (gains N P).2) ^ j)ᵀ) i k + _ = _
    rw [← h2, sub_add_cancel]
  obtain ⟨l, hl0, hl⟩ := hl
  have hB : ∀ i k, ∃ C, ∀ j, |((carried ω c s N J R j)ᵀ) i k| ≤ C := fun i k => by
    set v : Fin 2 → ℝ := Pi.single k 1 with hv
    have h1 : Tendsto (fun j => spread (course ω c s N J (fun _ => gains N P) R j) v) atTop (𝓝 (spread P v)) := by
      simp only [spread_eq]
      exact (((same 0 0).mul_const _).add (((same 0 1).add (same 1 0)).mul_const _)).add ((same 1 1).mul_const _)
    obtain ⟨C, hC⟩ := h1.bddAbove_range
    refine ⟨√(C / l), fun j => Real.abs_le_sqrt ?_⟩
    have h2 := (hl ((carried ω c s N J R j)ᵀ *ᵥ v)).trans ((carried_le hN.le hJ R j v).trans ((best_first hN hJ _ hR j v).trans (hC ⟨j, rfl⟩)))
    have h3 : ((carried ω c s N J R j)ᵀ *ᵥ v) i = ((carried ω c s N J R j)ᵀ) i k := by rw [hv, mulVec_single_one]; rfl
    rw [← h3, le_div_iff₀ hl0]
    have h4 : ((carried ω c s N J R j)ᵀ *ᵥ v) i ^ 2 ≤ ((carried ω c s N J R j)ᵀ *ᵥ v) 0 ^ 2 + ((carried ω c s N J R j)ᵀ *ᵥ v) 1 ^ 2 := by
      fin_cases i <;> simp <;> positivity
    nlinarith
  choose C hC using hB
  have h2 : ∀ a b, C a b ≤ |C 0 0| + |C 0 1| + (|C 1 0| + |C 1 1|) := fun a b => by
    have := abs_nonneg (C 0 0); have := abs_nonneg (C 0 1); have := abs_nonneg (C 1 0); have := abs_nonneg (C 1 1)
    have := le_abs_self (C 0 0); have := le_abs_self (C 0 1); have := le_abs_self (C 1 0); have := le_abs_self (C 1 1)
    fin_cases a <;> fin_cases b <;> simp <;> linarith
  have h1 := (triple_tendsto (R - P) hP.dies (fun j i k => (hC i k j).trans (h2 i k)) i k).add_const (P i k)
  rw [zero_add] at h1
  refine h1.congr fun j => ?_
  rw [← course_sub hN hJ hP.var hP.fixed hR j, Matrix.sub_apply, sub_add_cancel]

/-- A positive form in two variables is at least its determinant over its trace, times the square of the length. -/
private lemma form_ge {a b d : ℝ} (ha : 0 < a) (hD : 0 < a * d - b ^ 2) (x y : ℝ) :
    (a * d - b ^ 2) / (a + d) * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * (x * y) + d * y ^ 2 := by
  have hd : 0 < d := by nlinarith [sq_nonneg b]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a * x + b * y), sq_nonneg (b * x + d * y)]

/-- After two looks nothing is without doubt, whatever was known at the start: the kicks see to that. -/
private lemma doubtful (hω : ω ≠ 0) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hN : 0 < N) (hJ : 0 < J) {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : Var R) :
    0 < best ω c s N J R 0 0 ∧ (0 < R 0 0 → Doubtful (best ω c s N J R)) := by
  set K := (gains N R).1 with hK
  set L := (gains N R).2
  have key : ∀ v, N * (K * (c * v 0 - ω * s * v 1) + L * (s / ω * v 0 + c * v 1)) ^ 2 + J * (s / ω * v 0 + c * v 1) ^ 2 ≤ spread (best ω c s N J R) v := fun v => by
    rw [best, after_split, spread_add, spread_carry, spread_carry, spread_add]
    have h1 := hR.nonneg ((swing ω c s * left K L)ᵀ *ᵥ v)
    have hu : (swing ω c s)ᵀ *ᵥ v = ![c * v 0 - ω * s * v 1, s / ω * v 0 + c * v 1] := by
      ext i; fin_cases i <;> simp [swing, mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hu]
    have h2 : ∀ p q, spread (N • !![K * K, K * L; L * K, L * L]) ![p, q] = N * (K * p + L * q) ^ 2 := fun p q => by simp [spread_eq]; ring
    have h3 : ∀ p q, spread !![0, 0; 0, J] ![p, q] = J * q ^ 2 := fun p q => by simp [spread_eq]
    rw [h2, h3]
    linarith
  constructor
  · have h1 := key ![1, 0]
    have h2 : spread (best ω c s N J R) ![1, 0] = best ω c s N J R 0 0 := by simp [spread_eq]
    rw [h2] at h1
    refine lt_of_lt_of_le ?_ h1
    have : (0 : ℝ) < J * (s / ω) ^ 2 := by positivity
    simp only [cons_val_zero, cons_val_one, mul_one, mul_zero, add_zero, sub_zero]
    have h3 : 0 ≤ N * (K * c + L * (s / ω)) ^ 2 := by positivity
    linarith
  · intro h0
    have hK0 : 0 < K := by simp only [hK, gains]; positivity
    -- first in the mixtures of the swing, then in those before it
    have h1 : 0 < N * K ^ 2 * (N * L ^ 2 + J) - (N * K * L) ^ 2 := by
      have : N * K ^ 2 * (N * L ^ 2 + J) - (N * K * L) ^ 2 = N * K ^ 2 * J := by ring
      rw [this]; positivity
    have f1 := form_ge (a := N * K ^ 2) (b := N * K * L) (d := N * L ^ 2 + J) (by positivity) h1
    set l₁ := (N * K ^ 2 * (N * L ^ 2 + J) - (N * K * L) ^ 2) / (N * K ^ 2 + (N * L ^ 2 + J)) with hl₁
    have hl₁0 : 0 < l₁ := div_pos h1 (by positivity)
    have hdet : (c ^ 2 + (s / ω) ^ 2) * ((ω * s) ^ 2 + c ^ 2) - (c * (s / ω) - c * (ω * s)) ^ 2 = 1 := by
      field_simp
      linear_combination (ω ^ 2 * (c ^ 2 + s ^ 2 + 1)) * hcs
    have ha : 0 < c ^ 2 + (s / ω) ^ 2 := by positivity
    have f2 := form_ge (a := c ^ 2 + (s / ω) ^ 2) (b := c * (s / ω) - c * (ω * s)) (d := (ω * s) ^ 2 + c ^ 2) ha (by rw [hdet]; exact one_pos)
    rw [hdet] at f2
    refine ⟨l₁ * (1 / (c ^ 2 + (s / ω) ^ 2 + ((ω * s) ^ 2 + c ^ 2))), by positivity, fun v => ?_⟩
    have g1 := f1 (c * v 0 - ω * s * v 1) (s / ω * v 0 + c * v 1)
    have g2 := mul_le_mul_of_nonneg_left (f2 (v 0) (v 1)) hl₁0.le
    have e : (c * v 0 - ω * s * v 1) ^ 2 + (s / ω * v 0 + c * v 1) ^ 2
        = (c ^ 2 + (s / ω) ^ 2) * v 0 ^ 2 + 2 * (c * (s / ω) - c * (ω * s)) * (v 0 * v 1) + ((ω * s) ^ 2 + c ^ 2) * v 1 ^ 2 := by ring
    rw [← e] at g2
    calc _ = l₁ * (1 / (c ^ 2 + (s / ω) ^ 2 + ((ω * s) ^ 2 + c ^ 2)) * (v 0 ^ 2 + v 1 ^ 2)) := by ring
      _ ≤ _ := g2.trans (g1.trans ((le_of_eq (by ring)).trans (key v)))

private lemma bestCourse_shift (R : Matrix (Fin 2) (Fin 2) ℝ) (j : ℕ) : bestCourse ω c s N J (best ω c s N J R) j = bestCourse ω c s N J R (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [bestCourse, ih]; rfl

/-- From any start, certainty included, the best filter gets to a settled one, if there is one. -/
theorem settles (hω : ω ≠ 0) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hN : 0 < N) (hJ : 0 < J) {P R : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : Settled ω c s N J P) (hR : Var R) (i k : Fin 2) : Tendsto (fun j => bestCourse ω c s N J R j i k) atTop (𝓝 (P i k)) := by
  have h1 : Var (best ω c s N J R) := after_var hN.le hJ.le hR
  have h2 : Var (best ω c s N J (best ω c s N J R)) := after_var hN.le hJ.le h1
  have h := settle_from_doubt hN hJ.le hP h2 ((doubtful hω hs hcs hN hJ h1).2 (doubtful hω hs hcs hN hJ hR).1) i k
  simp only [bestCourse_shift] at h
  exact (tendsto_add_atTop_iff_nat 2).1 h

/-! ### The gains of the code -/

/-- `steadyGains` gives a settled filter. -/
theorem steady_settled (hω : 0 < ω) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hN : 0 < N) (hJ : 0 < J) :
    let m := strength ω s J N
    Settled ω c s N J (wrong ω c s N (shrink m c s)) ∧ gains N (wrong ω c s N (shrink m c s)) = (gainPlace m c s, gainRate ω m c s) := by
  intro m
  have hm : 0 < m := by simp only [m, strength]; positivity
  have hS := steadyGains_rest hω hs hcs hN hJ
  simp only at hS
  change Steady ω c s N J (gainPlace m c s) (gainRate ω m c s) (wrong ω c s N (shrink m c s)) at hS
  obtain ⟨h0, h1, -, -⟩ := shrink_spec (c := c) (s := s) hm
  set ρ := shrink m c s with hρ
  set P := wrong ω c s N ρ with hPdef
  have hsym : P 0 1 = P 1 0 := by simp [hPdef, wrong]
  obtain ⟨p0, p1, pd⟩ := hS.sound
  have hpN : P 0 0 + N ≠ 0 := by positivity
  have hV : Var P := by
    refine ⟨?_, fun v => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hsym]
    · rw [spread_eq, hsym]
      rw [hsym] at pd
      have := form_ge (a := P 0 0) (b := P 1 0) (d := P 1 1) p0 (by rw [sq]; exact pd) (v 0) (v 1)
      have h3 : 0 ≤ (P 0 0 * P 1 1 - P 1 0 ^ 2) / (P 0 0 + P 1 1) * (v 0 ^ 2 + v 1 ^ 2) := by
        have : 0 < P 0 0 * P 1 1 - P 1 0 ^ 2 := by rw [sq]; exact pd
        positivity
      linarith
  have hg : gains N P = (gainPlace m c s, gainRate ω m c s) := by
    exact Prod.ext ((div_eq_iff hpN).2 hS.place.symm) ((div_eq_iff hpN).2 hS.rate.symm)
  refine ⟨⟨hV, ?_, ?_⟩, hg⟩
  · rw [best_short hN hV, hg]; exact hS.stays
  · have hK : gainPlace m c s = 1 - ρ ^ 2 := by unfold gainPlace; ring
    have hL := gainRate_eq (ω := ω) (c := c) hs hm
    rw [← hρ] at hL
    have hw := hω.ne'
    have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have hd : (carries ω c s N P).det = ρ ^ 2 := by
      rw [carries, hg, det_mul, left, swing, det_fin_two_of, det_fin_two_of]
      simp only [hK]
      field_simp
      linear_combination ρ ^ 2 * hcs
    have ht : (carries ω c s N P).trace = 4 * c * ρ ^ 2 / (1 + ρ ^ 2) := by
      rw [carries, hg, Matrix.trace_fin_two]
      simp [left, swing, Matrix.mul_apply, Fin.sum_univ_two, hK, hL]
      field_simp
      ring
    refine fun i k => powers_die (by rw [hd]; nlinarith) (by rw [hd]; positivity) ?_ i k
    rw [ht, hd, div_pow, div_lt_iff₀ (by positivity)]
    have h2 : 0 < (1 - ρ ^ 2) ^ 2 := by have : 0 < 1 - ρ ^ 2 := by nlinarith
                                        positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (pow_pos h0 4).le, mul_pos (pow_pos h0 2) h2]

/-- **The best filter gets to the gains of `steadyGains`**, from every start: its variances tend to `wrong`, and its gains to the two that the code uses from the
first look on. -/
theorem gains_settle (hω : 0 < ω) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hN : 0 < N) (hJ : 0 < J) {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : Var R) :
    let m := strength ω s J N
    (∀ i k, Tendsto (fun j => bestCourse ω c s N J R j i k) atTop (𝓝 (wrong ω c s N (shrink m c s) i k))) ∧
      Tendsto (fun j => gains N (bestCourse ω c s N J R j)) atTop (𝓝 (gainPlace m c s, gainRate ω m c s)) := by
  intro m
  obtain ⟨hS, hg⟩ := steady_settled hω hs hcs hN hJ
  have h := settles hω.ne' hs hcs hN hJ hS hR
  refine ⟨h, ?_⟩
  rw [← hg]
  have hp : wrong ω c s N (shrink (strength ω s J N) c s) 0 0 + N ≠ 0 := (add_pos_of_nonneg_of_pos hS.var.place hN).ne'
  exact ((h 0 0).div ((h 0 0).add_const N) hp).prodMk_nhds ((h 1 0).div ((h 0 0).add_const N) hp)

/-- **No gains do better in the long run**, the same at all looks or not, from any start and in any mixture `v` of place and rate: from some look on the mean square
of
what is wrong is above that of the filter with the gains of `steadyGains`, or below it by less than any `ε`. -/
theorem steady_best (hω : 0 < ω) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hN : 0 < N) (hJ : 0 < J) {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : Var R)
    (g : ℕ → ℝ × ℝ) (v : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, spread (wrong ω c s N (shrink (strength ω s J N) c s)) v - ε < spread (course ω c s N J g R j) v := by
  have h := (gains_settle hω hs hcs hN hJ hR).1
  have h1 : Tendsto (fun j => spread (bestCourse ω c s N J R j) v) atTop (𝓝 (spread (wrong ω c s N (shrink (strength ω s J N) c s)) v)) := by
    simp only [spread_eq]
    exact (((h 0 0).mul_const _).add (((h 0 1).add (h 1 0)).mul_const _)).add ((h 1 1).mul_const _)
  filter_upwards [h1.eventually (lt_mem_nhds (sub_lt_self _ hε))] with j hj
  exact hj.trans_le (best_first hN hJ.le g hR j v)

/-- **Any other fixed gains**: if the variances of such a filter stand still at `Q`, they are no smaller than those of `steadyGains`, in no mixture of place and
rate. -/
theorem steady_least (hω : 0 < ω) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hN : 0 < N) (hJ : 0 < J) {K L : ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Var Q)
    (h : after ω c s N J K L Q = Q) : Below (wrong ω c s N (shrink (strength ω s J N) c s)) Q := by
  intro v
  have hc : ∀ j, course ω c s N J (fun _ => (K, L)) Q j = Q := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [course, ih]; exact h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, hj⟩ := (steady_best hω hs hcs hN hJ hQ (fun _ => (K, L)) v hε).exists
  rw [hc] at hj
  linarith

end QMKitChecks.BestGains
