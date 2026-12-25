/-
The power series by which QMKit takes `e^{tA}` on a state, with the rule that ends it: what is left out, and how the errors of the parts add up.
-/
import QMKitChecks.StepError
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The power series of `lindblad`, `levels`, `hubbard`, `spin` and `bragg`

All of them take `e^{cA}v` as `v + cAv + (cA)²v/2 + …`, each term from the one before. They cut a long way in parts, take the middle of the levels out and put it back as a
phase, and add terms until two in a row are below `1e-17` of what is there. Here is what that rule gives.

* `left_out` : what is missing after the `k`-th term `T` is at most `‖T‖(e^z - 1)/(k + 1)`, with `z` the norm of the exponent. No term needs to be small for that.
* `ends` : the loop comes to an end, for any generator and any start.
* `series_sum`, `series_largest` : the error of one part by the rule of `levels` and `hubbard`, and by that of `lindblad`. `series_share` : the same at a share of the step,
  as `trajectory` asks for it.
* `series59_error`, `seriesAhead_error` : the same for the rules of `spin` and of `bragg`.
* `parts_error` : the errors of the parts add up, and no faster.
* `norm_le_rowsum` : the largest row sum is a bound for the norm of a Hermitian matrix. `shift_back` : the shift is exact.
* `byParts_error`, `turnLevels_error` : `levels._turn` in all is `e^{-iO}ψ` to about `N√n · 10⁻¹⁶` of the state's length, for `n` levels and `N` parts.

`SeriesUse.lean` has `hubbard` and `spin`, `Master.lean` has `lindblad` and `Bragg.lean` has `bragg`. Rounding is not modelled. It is of the same size or larger.
-/

namespace QMKitChecks.Series

open NormedSpace Finset Filter Topology
open scoped Nat

/-! ### The loop -/

section Loop
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- The `k`-th term as the loop makes it: `A` on the one before, times `c/k`. In `_series` and `_along` of `lindblad`, `A` is the generator and `c = t/steps`; in
`levels._turn` it is `O` and `c = -i/parts`; in `Chain.evolve` the matrix of the chain and `c = -i(until - now)/(ħ parts)`; in `spin.evolve`, `c = -i dt`. -/
noncomputable def term (A : E →ₗ[ℂ] E) (c : ℂ) (v : E) : ℕ → E
  | 0 => v
  | k + 1 => (c / (k + 1)) • A (term A c v k)

/-- The sum up to the `k`-th term. -/
noncomputable def total (A : E →ₗ[ℂ] E) (c : ℂ) (v : E) : ℕ → E
  | 0 => v
  | k + 1 => total A c v k + term A c v (k + 1)

open Classical in
/-- How many of the last terms counted as small, one after the other: the code's `small`. `rule k` says that the `k`-th term is. -/
noncomputable def small (rule : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if rule (k + 1) then small rule k + 1 else 0

/-- `term` in one formula. -/
lemma term_eq (A : E →ₗ[ℂ] E) (c : ℂ) (v : E) (k : ℕ) : term A c v k = (c ^ k / k !) • (A ^ k) v := by
  induction k with
  | zero => simp [term]
  | succ k ih =>
    rw [term, ih, map_smul, smul_smul, pow_succ' A, mul_apply_eq_comp]
    congr 1
    have h1 : ((k ! : ℕ) : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h2 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

lemma total_eq (A : E →ₗ[ℂ] E) (c : ℂ) (v : E) (k : ℕ) : total A c v k = ∑ j ∈ range (k + 1), term A c v j := by
  induction k with
  | zero => simp [total, term]
  | succ k ih => rw [total, ih, ← Finset.sum_range_succ]

/-- What carries `A` over to `B` carries the terms over. -/
lemma term_map (T : E →ₗ[ℂ] F) {A : E →ₗ[ℂ] E} {B : F →ₗ[ℂ] F} (h : ∀ x, T (A x) = B (T x)) (c : ℂ) (v : E) (k : ℕ) :
    T (term A c v k) = term B c (T v) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [term, term, map_smul, h, ih]

lemma total_map (T : E →ₗ[ℂ] F) {A : E →ₗ[ℂ] E} {B : F →ₗ[ℂ] F} (h : ∀ x, T (A x) = B (T x)) (c : ℂ) (v : E) (k : ℕ) :
    T (total A c v k) = total B c (T v) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [total, total, map_add, ih, term_map T h]

/-- If the rule holds from some place on, the loop ends. -/
lemma small_ends (rule : ℕ → Prop) (h : ∀ᶠ k in atTop, rule k) : ∃ k, 2 ≤ small rule k := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 h
  exact ⟨K + 2, by simp only [small, ite_eq_left (hK (K + 1) (by omega)), ite_eq_left (hK (K + 1 + 1) (by omega))]; omega⟩

/-- Where it ends, the last term and the one before were small, and there were two at least. -/
lemma small_two (rule : ℕ → Prop) {k : ℕ} (h : 2 ≤ small rule k) : 2 ≤ k ∧ rule k ∧ rule (k - 1) := by
  match k with
  | 0 => simp [small] at h
  | 1 => simp only [small] at h; split_ifs at h <;> omega
  | k + 2 =>
    simp only [small] at h
    split_ifs at h with h1 h2
    · exact ⟨by omega, h1, h2⟩
    · omega
    · omega

end Loop

/-! ### What is left out -/

section Tail
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `j` terms further on, a term is smaller by `z^j k!/(k + j)!` at least. -/
lemma norm_term_add (A : E →L[ℂ] E) {c : ℂ} {z : ℝ} (hz : ‖c‖ * ‖A‖ ≤ z) (v : E) (k j : ℕ) :
    ‖term (A : E →ₗ[ℂ] E) c v (k + j)‖ ≤ z ^ j * k ! / (k + j)! * ‖term (A : E →ₗ[ℂ] E) c v k‖ := by
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have hk : ((k ! : ℕ) : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  induction j with
  | zero => simp [hk]
  | succ j ih =>
    have hc : ‖c / ((k + j : ℕ) + 1 : ℂ)‖ = ‖c‖ / ((k + j : ℕ) + 1) := by
      rw [norm_div]; congr 1
      exact_mod_cast Complex.norm_natCast (k + j + 1)
    rw [← add_assoc, term, norm_smul, hc]
    calc _ ≤ ‖c‖ / ((k + j : ℕ) + 1) * (‖A‖ * (z ^ j * k ! / (k + j)! * ‖term (A : E →ₗ[ℂ] E) c v k‖)) := by
          gcongr; exact (A.le_opNorm _).trans (by gcongr)
      _ = (‖c‖ * ‖A‖) * (z ^ j * k ! / ((k + j)! * ((k + j : ℕ) + 1)) * ‖term (A : E →ₗ[ℂ] E) c v k‖) := by field_simp
      _ ≤ z * (z ^ j * k ! / ((k + j)! * ((k + j : ℕ) + 1)) * ‖term (A : E →ₗ[ℂ] E) c v k‖) := by gcongr
      _ = _ := by rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

/-- `(k + 1) k! j! ≤ (k + j)!` for `j ≥ 1`. -/
lemma factorials (k j : ℕ) : (k + 1) * k ! * (j + 1)! ≤ (k + (j + 1))! := by
  induction j with
  | zero => simp [Nat.factorial_succ]
  | succ j ih =>
    rw [Nat.factorial_succ (j + 1), ← add_assoc, Nat.factorial_succ (k + (j + 1))]
    calc _ = (j + 1 + 1) * ((k + 1) * k ! * (j + 1)!) := by ring
      _ ≤ (k + (j + 1) + 1) * (k + (j + 1))! := Nat.mul_le_mul (by omega) ih

variable [CompleteSpace E]

/-- All the terms make the exponential. -/
lemma hasSum_term (A : E →L[ℂ] E) (c : ℂ) (v : E) : HasSum (term (A : E →ₗ[ℂ] E) c v) (exp (c • A) v) := by
  have h := (ContinuousLinearMap.apply ℂ E v).hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (c • A))
  refine h.congr_fun fun k => ?_
  rw [term_eq]
  simp only [ContinuousLinearMap.apply_apply, smul_pow, smul_smul, smul_apply]
  rw [show (A ^ k) v = ((A : E →ₗ[ℂ] E) ^ k) v from ?_]
  · congr 1; ring
  · rw [← ContinuousLinearMap.toLinearMap_pow]; rfl

/-- **What is left out**: when the loop stops at the `k`-th term, what would still come is no larger than that term times `(e^z - 1)/(k + 1)`, with `z` the norm of
the exponent. No term further back is asked for, nor that `k` be larger than `z`. -/
theorem left_out (A : E →L[ℂ] E) {c : ℂ} {z : ℝ} (hz : ‖c‖ * ‖A‖ ≤ z) (v : E) (k : ℕ) :
    ‖exp (c • A) v - total (A : E →ₗ[ℂ] E) c v k‖ ≤ (Real.exp z - 1) / (k + 1) * ‖term (A : E →ₗ[ℂ] E) c v k‖ := by
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have h1 := (hasSum_nat_add_iff' (k + 1)).2 (hasSum_term A c v)
  rw [← total_eq] at h1
  have h2 : HasSum (fun j : ℕ => z ^ (j + 1) / (j + 1)!) (Real.exp z - 1) := by
    have := (hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := ℝ) z)
    simpa [← Real.exp_eq_exp_ℝ, div_eq_inv_mul] using this
  rw [← h1.tsum_eq]
  refine tsum_of_norm_bounded ((h2.div_const ((k : ℝ) + 1)).mul_right _) fun j => ?_
  rw [show j + (k + 1) = k + (j + 1) by ring]
  refine (norm_term_add A hz v k (j + 1)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have f : ((k : ℝ) + 1) * k ! * (j + 1)! ≤ (k + (j + 1))! := by exact_mod_cast factorials k j
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left f (pow_nonneg hz0 (j + 1))]

/-- The same at a share `s` of the way, as the runs of `trajectory` ask for it: `at(s) = Σ sʲ T_j` with the terms of the whole step. -/
theorem left_out_share (A : E →L[ℂ] E) {c : ℂ} {z : ℝ} (hz : ‖c‖ * ‖A‖ ≤ z) (v : E) (k : ℕ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ‖exp (((s : ℂ) * c) • A) v - ∑ j ∈ range (k + 1), (s : ℂ) ^ j • term (A : E →ₗ[ℂ] E) c v j‖
      ≤ (Real.exp z - 1) / (k + 1) * ‖term (A : E →ₗ[ℂ] E) c v k‖ := by
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have e : ∀ j, term (A : E →ₗ[ℂ] E) (s * c) v j = (s : ℂ) ^ j • term (A : E →ₗ[ℂ] E) c v j := fun j => by
    rw [term_eq, term_eq, smul_smul, mul_pow]; congr 1; ring
  have hs : ‖(s : ℂ)‖ = s := by simp [abs_of_nonneg h0]
  have h := left_out A (c := s * c) (z := z) (by
    rw [norm_mul, hs, mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) h1).trans hz) v k
  rw [total_eq] at h
  simp only [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith [Real.add_one_le_exp z]) (by positivity)))
  rw [norm_smul, norm_pow, hs]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h0 h1)

omit [CompleteSpace E] in
/-- No sum on the way is longer than `e^z` times the start. -/
lemma norm_total_le (A : E →L[ℂ] E) {c : ℂ} {z : ℝ} (hz : ‖c‖ * ‖A‖ ≤ z) (v : E) (k : ℕ) : ‖total (A : E →ₗ[ℂ] E) c v k‖ ≤ Real.exp z * ‖v‖ := by
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  rw [total_eq]
  calc _ ≤ ∑ j ∈ range (k + 1), z ^ j / j ! * ‖v‖ := norm_sum_le_of_le _ fun j _ => by simpa [term] using norm_term_add A hz v 0 j
    _ = (∑ j ∈ range (k + 1), z ^ j / j !) * ‖v‖ := by rw [Finset.sum_mul]
    _ ≤ _ := by gcongr; exact Real.sum_le_exp_of_nonneg hz0 _

/-! ### The rule that ends it -/

/-- The largest that any sum was so far, `size` in `lindblad._series`: 0 before the first term. -/
noncomputable def largest (p : E → ℝ) (S : ℕ → E) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (largest p S k) (p (S (k + 1)))

/-- The number of terms when the loop ends: two in a row were at most `ε = 1e-17` of `big`, in the measure `p`, which is the largest entry. In `levels._turn` and
`Chain.evolve`, `big` is that of the sum so far, in `_series` the largest that any sum has had. -/
noncomputable def stop (p : E → ℝ) (big : ℕ → ℝ) (ε : ℝ) (A : E →ₗ[ℂ] E) (c : ℂ) (v : E) : ℕ := sInf {k | 2 ≤ small (fun k => p (term A c v k) ≤ ε * big k) k}

/-- What the whole loop gives. -/
noncomputable def series (p : E → ℝ) (big : ℕ → ℝ) (ε : ℝ) (A : E →ₗ[ℂ] E) (c : ℂ) (v : E) : E := total A c v (stop p big ε A c v)

section Rule
variable {p : E → ℝ} {C ε z : ℝ} (hp : ∀ x, p x ≤ ‖x‖) (hC : 0 < C) (hpC : ∀ x, ‖x‖ ≤ C * p x) (hε : 0 < ε)
include hp hC hpC hε

/-- **The loop ends**, for every start and every generator: the terms fall to 0 and the sum does not. `p` is a measure of size that lies below the norm and not
under a `C`-th of it: the largest entry of `n` has `C = √n`. -/
theorem ends (A : E →L[ℂ] E) (c : ℂ) (v : E) {big : ℕ → ℝ} (hb : ∀ k, 1 ≤ k → p (total (A : E →ₗ[ℂ] E) c v k) ≤ big k) :
    ∀ᶠ k in atTop, p (term (A : E →ₗ[ℂ] E) c v k) ≤ ε * big k := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hs := hasSum_term A c v
  have low : ∀ k, 1 ≤ k → ‖total (A : E →ₗ[ℂ] E) c v k‖ / C ≤ big k := fun k hk => by
    rw [div_le_iff₀ hC]; exact (hpC _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hb k hk) hC.le)
  by_cases hv : v = 0
  · refine eventually_atTop.2 ⟨1, fun k hk => ?_⟩
    have : term (A : E →ₗ[ℂ] E) c v k = 0 := by rw [term_eq, hv, map_zero, smul_zero]
    rw [this]
    exact ((hp 0).trans (by simp)).trans (mul_nonneg hε.le (le_trans (by positivity) (low k hk)))
  · have hne : exp (c • A) v ≠ 0 := fun h => hv (by
      have h1 : exp (-(c • A)) * exp (c • A) = 1 := by
        rw [← exp_add_of_commute ((Commute.refl (c • A)).neg_left), neg_add_cancel, exp_zero]
      have h2 := congrArg (fun T : E →L[ℂ] E => T v) h1
      simpa [h] using h2.symm)
    have h1 : Tendsto (fun k => ‖term (A : E →ₗ[ℂ] E) c v k‖) atTop (𝓝 0) := by
      simpa using hs.summable.tendsto_atTop_zero.norm
    have h2 : Tendsto (fun k => ε * (‖total (A : E →ₗ[ℂ] E) c v k‖ / C)) atTop (𝓝 (ε * (‖exp (c • A) v‖ / C))) := by
      refine (Tendsto.div_const (Tendsto.norm ?_) C).const_mul ε
      have := hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
      exact this.congr fun k => by rw [total_eq]; rfl
    have pos : 0 < ε * (‖exp (c • A) v‖ / C) := mul_pos hε (div_pos (norm_pos_iff.2 hne) hC)
    filter_upwards [h1.eventually_lt h2 pos, eventually_ge_atTop 1] with k hk h1k
    exact (hp _).trans (hk.le.trans (mul_le_mul_of_nonneg_left (low k h1k) hε.le))

variable (A : E →L[ℂ] E) {c : ℂ} (hz : ‖c‖ * ‖A‖ ≤ z) (v : E)
include hz

/-- What the loop gives when it has ended, for any `big`: it stopped at a `k ≥ 2`, and what is missing is at most `C ε (e^z - 1)/3` of `big k`. -/
lemma series_off {big : ℕ → ℝ} (hb : ∀ k, 1 ≤ k → p (total (A : E →ₗ[ℂ] E) c v k) ≤ big k) :
    ∃ k, 2 ≤ k ∧ series p big ε (A : E →ₗ[ℂ] E) c v = total (A : E →ₗ[ℂ] E) c v k
      ∧ ‖exp (c • A) v - total (A : E →ₗ[ℂ] E) c v k‖ ≤ C * ε * ((Real.exp z - 1) / 3) * big k := by
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  obtain ⟨h2, h3, -⟩ := small_two _ (Nat.sInf_mem (s := {k | 2 ≤ small (fun k => p (term (A : E →ₗ[ℂ] E) c v k) ≤ ε * big k) k})
    (small_ends _ (ends hp hC hpC hε A c v hb)))
  refine ⟨_, h2, rfl, (left_out A hz v _).trans ?_⟩
  set k := sInf {k | 2 ≤ small (fun k => p (term (A : E →ₗ[ℂ] E) c v k) ≤ ε * big k) k}
  have hk : (3 : ℝ) ≤ (k : ℕ) + 1 := by exact_mod_cast Nat.succ_le_succ h2
  have he : 0 ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
  calc _ ≤ (Real.exp z - 1) / 3 * (C * (ε * big k)) := by
        refine mul_le_mul (div_le_div_of_nonneg_left he (by norm_num) hk) ?_ (norm_nonneg _) (by positivity)
        exact (hpC _).trans (mul_le_mul_of_nonneg_left h3 hC.le)
    _ = _ := by ring

/-- **The rule of `levels._turn` and `Chain.evolve`**: with `q = C ε (e^z - 1)/3`, one series is off by at most `q/(1 - q)` of what it should give. For `z = 3` and
`ε = 1e-17`, `q` is 6.4e-17 `C`. -/
theorem series_sum (hq : C * ε * ((Real.exp z - 1) / 3) < 1) :
    ‖series p (fun k => p (total (A : E →ₗ[ℂ] E) c v k)) ε (A : E →ₗ[ℂ] E) c v - exp (c • A) v‖
      ≤ C * ε * ((Real.exp z - 1) / 3) / (1 - C * ε * ((Real.exp z - 1) / 3)) * ‖exp (c • A) v‖ := by
  obtain ⟨k, -, e, h⟩ := series_off hp hC hpC hε A hz v (big := fun k => p (total (A : E →ₗ[ℂ] E) c v k)) fun _ _ => le_rfl
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have he : 0 ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
  rw [e, norm_sub_rev]
  set q := C * ε * ((Real.exp z - 1) / 3)
  have hq0 : 0 ≤ q := by positivity
  set S := total (A : E →ₗ[ℂ] E) c v k
  have h1 : ‖exp (c • A) v - S‖ ≤ q * ‖S‖ := h.trans (mul_le_mul_of_nonneg_left (hp _) hq0)
  have h2 : ‖S‖ ≤ ‖exp (c • A) v‖ + ‖exp (c • A) v - S‖ := by
    calc ‖S‖ = ‖exp (c • A) v - (exp (c • A) v - S)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hq0]

/-- **The rule of `lindblad._series`**, which compares with the largest sum so far: off by at most `C ε e^z (e^z - 1)/3` of the start. -/
theorem series_largest :
    ‖series p (largest p (total (A : E →ₗ[ℂ] E) c v)) ε (A : E →ₗ[ℂ] E) c v - exp (c • A) v‖
      ≤ C * ε * ((Real.exp z - 1) / 3) * Real.exp z * ‖v‖ := by
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have he : 0 ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
  obtain ⟨k, -, e, h⟩ := series_off hp hC hpC hε A hz v (big := largest p (total (A : E →ₗ[ℂ] E) c v)) fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact le_max_right _ _
  have top : ∀ j, largest p (total (A : E →ₗ[ℂ] E) c v) j ≤ Real.exp z * ‖v‖ := by
    intro j
    induction j with
    | zero => simp only [largest]; positivity
    | succ j ih => exact max_le ih ((hp _).trans (norm_total_le A hz v _))
  rw [e, norm_sub_rev]
  refine h.trans (le_trans (mul_le_mul_of_nonneg_left (top k) (by positivity)) (le_of_eq (by ring)))

/-- **The same terms at a share `s` of the way**, `at(s) = Σ sʲ T_j` in `trajectory`: with the rule of `_series` they are as good there as at the end. -/
theorem series_share {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    let k := stop p (largest p (total (A : E →ₗ[ℂ] E) c v)) ε (A : E →ₗ[ℂ] E) c v
    ‖∑ j ∈ range (k + 1), (s : ℂ) ^ j • term (A : E →ₗ[ℂ] E) c v j - exp (((s : ℂ) * c) • A) v‖ ≤ C * ε * ((Real.exp z - 1) / 3) * Real.exp z * ‖v‖ := by
  intro k
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  have he : 0 ≤ Real.exp z - 1 := by linarith [Real.add_one_le_exp z]
  have hb : ∀ k, 1 ≤ k → p (total (A : E →ₗ[ℂ] E) c v k) ≤ largest p (total (A : E →ₗ[ℂ] E) c v) k := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact le_max_right _ _
  obtain ⟨h2, h3, -⟩ := small_two _ (Nat.sInf_mem (s := {k | 2 ≤ small (fun k => p (term (A : E →ₗ[ℂ] E) c v k) ≤ ε * largest p (total (A : E →ₗ[ℂ] E) c v) k) k})
    (small_ends _ (ends hp hC hpC hε A c v hb)))
  have top : ∀ j, largest p (total (A : E →ₗ[ℂ] E) c v) j ≤ Real.exp z * ‖v‖ := by
    intro j
    induction j with
    | zero => simp only [largest]; positivity
    | succ j ih => exact max_le ih ((hp _).trans (norm_total_le A hz v _))
  have hk : (3 : ℝ) ≤ (k : ℕ) + 1 := by exact_mod_cast Nat.succ_le_succ h2
  rw [norm_sub_rev]
  refine (left_out_share A hz v k h0 h1).trans ?_
  calc _ ≤ (Real.exp z - 1) / 3 * (C * (ε * (Real.exp z * ‖v‖))) := by
        refine mul_le_mul (div_le_div_of_nonneg_left he (by norm_num) hk) ?_ (norm_nonneg _) (by positivity)
        refine (hpC _).trans (mul_le_mul_of_nonneg_left (h3.trans ?_) hC.le)
        exact mul_le_mul_of_nonneg_left (top k) hε.le
    _ = _ := by ring

end Rule

end Tail

/-! ### Many parts -/

/-- **The errors of the parts add up**: if each part is off by at most `q` of its start, and the exact motion lengthens nothing, then after `N` parts the state
is off by at most `(1 + q)^N - 1` of the first. -/
theorem parts_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : E →L[ℂ] E} {S : E → E} {q : ℝ} (hq : 0 ≤ q) (hU : ‖U‖ ≤ 1)
    (h : ∀ u, ‖S u - U u‖ ≤ q * ‖u‖) (N : ℕ) (v : E) : ‖S^[N] v - (U ^ N) v‖ ≤ ((1 + q) ^ N - 1) * ‖v‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hUN : ‖(U ^ N) v‖ ≤ ‖v‖ := by
      calc _ ≤ ‖U ^ N‖ * ‖v‖ := (U ^ N).le_opNorm v
        _ ≤ 1 * ‖v‖ := by
          gcongr
          clear ih
          induction N with
          | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
          | succ N ih => rw [pow_succ]; exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (U ^ N), norm_nonneg U])
        _ = ‖v‖ := one_mul _
    rw [Function.iterate_succ_apply', pow_succ' U]
    set a := S^[N] v
    set b := (U ^ N) v
    have ha : ‖a‖ ≤ (1 + q) ^ N * ‖v‖ := by
      calc ‖a‖ = ‖(a - b) + b‖ := by congr 1; abel
        _ ≤ ((1 + q) ^ N - 1) * ‖v‖ + ‖v‖ := (norm_add_le _ _).trans (add_le_add ih hUN)
        _ = _ := by ring
    calc ‖S a - (U * U ^ N) v‖ = ‖(S a - U a) + U (a - b)‖ := by
          congr 1; rw [map_sub]; change S a - U b = _; abel
      _ ≤ q * ((1 + q) ^ N * ‖v‖) + 1 * (((1 + q) ^ N - 1) * ‖v‖) := by
          refine (norm_add_le _ _).trans (add_le_add ((h a).trans (by gcongr)) ((U.le_opNorm _).trans ?_))
          exact mul_le_mul hU ih (norm_nonneg _) zero_le_one
      _ = _ := by rw [pow_succ]; ring

/-! ### Other rules -/

section Others
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Classical in
/-- A part in `spin.evolve`: it ends at the first term that is at most `1e-17` of the length that the part started with, and at the 59th in any case. -/
noncomputable def series59 (A : E →ₗ[ℂ] E) (c : ℂ) (v : E) : E :=
  if ∃ k, 1 ≤ k ∧ ‖term A c v k‖ ≤ 1e-17 * ‖v‖ then total A c v (min 59 (sInf {k | 1 ≤ k ∧ ‖term A c v k‖ ≤ 1e-17 * ‖v‖})) else total A c v 59

/-- With an exponent of at most 2, the 25th term at the latest is that small: the limit of 59 is never reached. A part is off by at most `3.2e-17` of its start. -/
theorem series59_error [CompleteSpace E] (A : E →L[ℂ] E) {c : ℂ} (hz : ‖c‖ * ‖A‖ ≤ 2) (v : E) :
    ∃ k ≤ 25, series59 (A : E →ₗ[ℂ] E) c v = total (A : E →ₗ[ℂ] E) c v k ∧
      ‖series59 (A : E →ₗ[ℂ] E) c v - exp (c • A) v‖ ≤ 3.2e-17 * ‖v‖ := by
  have h : 25 ∈ {k | 1 ≤ k ∧ ‖term (A : E →ₗ[ℂ] E) c v k‖ ≤ 1e-17 * ‖v‖} := by
    refine ⟨by norm_num, ?_⟩
    have := norm_term_add A hz v 0 25
    simp only [zero_add, term] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    norm_num [Nat.factorial]
  have h25 := Nat.sInf_le h
  obtain ⟨h1, h2⟩ := Nat.sInf_mem ⟨25, h⟩
  have e : series59 (A : E →ₗ[ℂ] E) c v = total (A : E →ₗ[ℂ] E) c v (sInf {k | 1 ≤ k ∧ ‖term (A : E →ₗ[ℂ] E) c v k‖ ≤ 1e-17 * ‖v‖}) := by
    rw [series59, ite_eq_left ⟨25, h⟩, min_eq_right (h25.trans (by norm_num))]
  refine ⟨_, h25, e, ?_⟩
  rw [e, norm_sub_rev]
  refine (left_out A hz v _).trans ?_
  have he : Real.exp 2 ≤ 7.39 := by
    have := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have he0 : 0 ≤ Real.exp 2 - 1 := by linarith [Real.add_one_le_exp 2]
  have hk : (2 : ℝ) ≤ (sInf {k | 1 ≤ k ∧ ‖term (A : E →ₗ[ℂ] E) c v k‖ ≤ 1e-17 * ‖v‖} : ℕ) + 1 := by exact_mod_cast Nat.succ_le_succ h1
  calc _ ≤ (Real.exp 2 - 1) / 2 * (1e-17 * ‖v‖) := mul_le_mul (div_le_div_of_nonneg_left he0 (by norm_num) hk) h2 (norm_nonneg _) (by positivity)
    _ ≤ 3.195 * (1e-17 * ‖v‖) := by gcongr; linarith
    _ ≤ _ := by nlinarith [norm_nonneg v]

/-- The inner loop of `bragg._carry`: it knows beforehand that `A` lengthens nothing, and ends before the first term with `|θ|^j/j! < 1e-16`. -/
noncomputable def seriesAhead (A : E →ₗ[ℂ] E) (θ : ℝ) (c : ℂ) (v : E) : E :=
  total A c v (sInf {j | 1 ≤ j ∧ |θ| ^ j / j ! < 1e-16} - 1)

/-- It ends, and is off by at most `1e-16 (1 + (e^|θ| - 1)/2)` of the start. -/
theorem seriesAhead_error [CompleteSpace E] (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) {c : ℂ} {θ : ℝ} (hc : ‖c‖ = |θ|) (v : E) :
    ‖seriesAhead (A : E →ₗ[ℂ] E) θ c v - exp (c • A) v‖ ≤ 1e-16 * (1 + (Real.exp |θ| - 1) / 2) * ‖v‖ := by
  have h : ∃ j, 1 ≤ j ∧ |θ| ^ j / j ! < 1e-16 := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop |θ|).eventually_lt_const (show (0 : ℝ) < 1e-16 by norm_num)
    obtain ⟨j, h1, h2⟩ := (this.and (eventually_ge_atTop 1)).exists
    exact ⟨j, h2, h1⟩
  have hz : ‖c‖ * ‖A‖ ≤ |θ| := by rw [hc]; exact mul_le_of_le_one_right (abs_nonneg _) hA
  rw [seriesAhead]
  obtain ⟨h1, h2⟩ := Nat.sInf_mem (s := {j | 1 ≤ j ∧ |θ| ^ j / j ! < 1e-16}) h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h1
  rw [hk, Nat.add_sub_cancel]
  rw [hk] at h2
  have h3 := left_out A hz v (k + 1)
  have h4 : ‖term (A : E →ₗ[ℂ] E) c v (k + 1)‖ ≤ 1e-16 * ‖v‖ := by
    have := norm_term_add A hz v 0 (k + 1)
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
  have he : 0 ≤ Real.exp |θ| - 1 := by linarith [Real.add_one_le_exp |θ|, abs_nonneg θ]
  have h5 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have e2 : total (A : E →ₗ[ℂ] E) c v k - exp (c • A) v
      = -(term (A : E →ₗ[ℂ] E) c v (k + 1)) - (exp (c • A) v - total (A : E →ₗ[ℂ] E) c v (k + 1)) := by rw [total]; abel
  rw [e2]
  calc _ ≤ ‖term (A : E →ₗ[ℂ] E) c v (k + 1)‖ + (Real.exp |θ| - 1) / 2 * ‖term (A : E →ₗ[ℂ] E) c v (k + 1)‖ := by
        refine (norm_sub_le _ _).trans (add_le_add (norm_neg _).le (h3.trans ?_))
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left he (by norm_num) h5) (norm_nonneg _)
    _ = (1 + (Real.exp |θ| - 1) / 2) * ‖term (A : E →ₗ[ℂ] E) c v (k + 1)‖ := by ring
    _ ≤ (1 + (Real.exp |θ| - 1) / 2) * (1e-16 * ‖v‖) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end Others

/-! ### On the states of a system: Hermitian matrices -/

section Matrices
open Matrix WithLp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The largest sum of sizes along a row, `np.abs(O).sum(axis=1).max()`. -/
noncomputable def rowsum (O : Matrix ι ι ℂ) : ℝ := ⨆ i, ∑ j, ‖O i j‖

omit [DecidableEq ι] in
lemma rowsum_nonneg (O : Matrix ι ι ℂ) : 0 ≤ rowsum O := Real.iSup_nonneg fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [DecidableEq ι] in
lemma le_rowsum (O : Matrix ι ι ℂ) (i : ι) : ∑ j, ‖O i j‖ ≤ rowsum O := le_ciSup (Set.finite_range fun i => ∑ j, ‖O i j‖).bddAbove i

/-- No eigenvalue is larger than that. -/
private lemma radius_le (O : Matrix ι ι ℂ) : (spectralRadius ℂ O).toReal ≤ rowsum O := by
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _
  rcases isEmpty_or_nonempty ι with _ | _
  · have : O = 0 := Subsingleton.elim _ _
    rw [this]
    refine le_trans (le_of_eq ?_) (rowsum_nonneg _)
    simp
  · have : NormOneClass (Matrix ι ι ℂ) := Matrix.linfty_opNormOneClass
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜 := ℂ) O)
    refine h.trans ?_
    rw [ENNReal.coe_toReal, coe_nnNorm, Matrix.linfty_opNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i => ∑ j, ‖O i j‖₊
    rw [hi]; push_cast
    exact le_rowsum O i

open scoped Matrix.Norms.L2Operator

/-- **The bound that the code uses is one**: a Hermitian matrix lengthens no state by more than its largest row sum. -/
theorem norm_le_rowsum {O : Matrix ι ι ℂ} (h : O.IsHermitian) : ‖O‖ ≤ rowsum O := by
  have : CompleteSpace (Matrix ι ι ℂ) := matrixComplete
  rw [← IsSelfAdjoint.toReal_spectralRadius_complex_eq_norm (a := O) h]
  exact radius_le O

attribute [local instance] matrixReal matrixRat matrixComplete

omit [DecidableEq ι] in
lemma len_nonneg (ψ : ι → ℂ) : 0 ≤ len ψ := Real.sqrt_nonneg _

/-- A matrix as what it does to states with their Euclidean length. -/
noncomputable abbrev asMap (M : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := toEuclideanCLM (n := ι) (𝕜 := ℂ) M

lemma exp_asMap (M : Matrix ι ι ℂ) (c : ℂ) (ψ : ι → ℂ) : exp (c • asMap M) (toLp 2 ψ) = toLp 2 (exp (c • M) *ᵥ ψ) := by
  let _ : NormedAlgebra ℚ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : Continuous (toEuclideanCLM (n := ι) (𝕜 := ℂ)) :=
    (AddMonoidHomClass.isometry_of_norm (toEuclideanCLM (n := ι) (𝕜 := ℂ)) fun M => l2_opNorm_toEuclideanCLM M).continuous
  have e := map_exp (toEuclideanCLM (n := ι) (𝕜 := ℂ)) h (c • M)
  rw [map_smul] at e
  rw [← e]; rfl

/-- The loop does the same to a state whichever way its size is measured outside of the rule. -/
lemma series_toLp (M : Matrix ι ι ℂ) (c : ℂ) (ε : ℝ) (ψ : ι → ℂ) :
    toLp 2 (series (fun x => ‖x‖) (fun k => ‖total M.mulVecLin c ψ k‖) ε M.mulVecLin c ψ)
      = series (fun x : EuclideanSpace ℂ ι => ‖ofLp x‖) (fun k => ‖ofLp (total (asMap M : EuclideanSpace ℂ ι →ₗ[ℂ] _) c (toLp 2 ψ) k)‖) ε
          (asMap M : EuclideanSpace ℂ ι →ₗ[ℂ] _) c (toLp 2 ψ) := by
  let T : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ι := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap
  have hT : ∀ x, T (M.mulVecLin x) = (asMap M : EuclideanSpace ℂ ι →ₗ[ℂ] _) (T x) := fun x => rfl
  have h1 : ∀ k, term (asMap M : EuclideanSpace ℂ ι →ₗ[ℂ] _) c (toLp 2 ψ) k = toLp 2 (term M.mulVecLin c ψ k) := fun k => (term_map T hT c ψ k).symm
  have h2 : ∀ k, total (asMap M : EuclideanSpace ℂ ι →ₗ[ℂ] _) c (toLp 2 ψ) k = toLp 2 (total M.mulVecLin c ψ k) := fun k => (total_map T hT c ψ k).symm
  simp only [series, stop, h1, h2]

omit [DecidableEq ι] in
/-- The largest entry is no longer than the state, and the state no longer than `√n` times that. -/
lemma len_largest (ψ : ι → ℂ) : ‖ψ‖ ≤ ‖toLp 2 ψ‖ ∧ ‖toLp 2 ψ‖ ≤ √(Fintype.card ι) * ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq]
  constructor
  · refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖ψ i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  · rw [← Real.sqrt_sq (norm_nonneg ψ), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc _ ≤ ∑ _i : ι, ‖ψ‖ ^ 2 := Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm ψ i) 2
      _ = _ := by simp

/-- One part in `levels._turn` and in `Chain.evolve`. -/
noncomputable def onePart (O : Matrix ι ι ℂ) (c : ℂ) (ψ : ι → ℂ) : ι → ℂ :=
  series (fun x => ‖x‖) (fun k => ‖total O.mulVecLin c ψ k‖) 1e-17 O.mulVecLin c ψ

/-- **`levels._turn` and `Chain.evolve`**: the middle `m` of the diagonal is taken out, the way is cut in `N` parts, and `m` comes back as a phase. `_turn` has
`t = 1` and `N = max(1, ⌈rowsum(O - m)/3⌉)`; the chain has its levels for the diagonal, `t = (until - now)/ħ` and `N = ⌈rowsum(H - m)|t|/3⌉`. -/
noncomputable def byParts (H : Matrix ι ι ℂ) (m t : ℝ) (N : ℕ) (ψ : ι → ℂ) : ι → ℂ :=
  Complex.exp (-(Complex.I * (m * t))) • (onePart (H - (m : ℂ) • 1) (-(Complex.I * t) / N))^[N] ψ

omit [Fintype ι] in
lemma hermitian_shift {H : Matrix ι ι ℂ} (h : H.IsHermitian) (m : ℝ) : (H - (m : ℂ) • 1).IsHermitian := by
  have : ((m : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by simp [IsHermitian, conjTranspose_smul]
  exact h.sub this

/-- **To take out a number and put it back as a phase is exact**, whatever number. -/
theorem shift_back (H : Matrix ι ι ℂ) (m t : ℝ) :
    exp ((-(Complex.I * t)) • H) = Complex.exp (-(Complex.I * (m * t))) • exp ((-(Complex.I * t)) • (H - (m : ℂ) • 1)) := by
  have e : (-(Complex.I * t)) • H = (-(Complex.I * t)) • (H - (m : ℂ) • 1) + algebraMap ℂ (Matrix ι ι ℂ) (-(Complex.I * (m * t))) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, show -(Complex.I * (t : ℂ)) * m = -(Complex.I * (m * t)) by ring, sub_add_cancel]
  rw [e, NormedSpace.exp_add_of_commute (Algebra.commutes _ _).symm, ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, ← Algebra.commutes, ← Algebra.smul_def]

/-- `e^{-iHt}` lengthens nothing. -/
lemma norm_turn_le {H : Matrix ι ι ℂ} (h : H.IsHermitian) (t : ℝ) : ‖exp ((-(Complex.I * t)) • H)‖ ≤ 1 := by
  have hs : star ((-(Complex.I * t)) • H) = -((-(Complex.I * t)) • H) := by
    rw [star_smul, star_eq_conjTranspose, h.eq, ← neg_smul]; congr 1; simp
  simpa using Strang.contractive_of_skewAdjoint hs 1 zero_le_one

lemma exp_three : Real.exp 3 < 20.0856 := by
  have := Real.exp_one_lt_d9
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
  have h := Real.exp_pos 1
  nlinarith [mul_pos h h]

/-- The parts put together, for any way `S` to do one of them that is off by at most `q` of its start. -/
lemma whole_way {H : Matrix ι ι ℂ} (h : H.IsHermitian) (m t : ℝ) {N : ℕ} {q : ℝ} (hq : 0 ≤ q) {S : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι}
    (hpow : exp ((-(Complex.I * t) / N) • (H - (m : ℂ) • 1)) ^ N = exp ((-(Complex.I * t)) • (H - (m : ℂ) • 1)))
    (one : ∀ u, ‖S u - exp ((-(Complex.I * t) / N) • asMap (H - (m : ℂ) • 1)) u‖ ≤ q * ‖u‖) (ψ : ι → ℂ) :
    ‖Complex.exp (-(Complex.I * (m * t))) • S^[N] (toLp 2 ψ) - toLp 2 (exp ((-(Complex.I * t)) • H) *ᵥ ψ)‖ ≤ ((1 + q) ^ N - 1) * ‖toLp 2 ψ‖ := by
  set K := H - (m : ℂ) • 1 with hK
  have hKh : K.IsHermitian := hermitian_shift h m
  set c : ℂ := -(Complex.I * t) / N
  have hc : exp (c • K) = exp ((-(Complex.I * ((t / N : ℝ) : ℂ))) • K) := by congr 2; push_cast; ring
  have hU : ‖exp (c • asMap K)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [show x = toLp 2 (ofLp x) from rfl, exp_asMap, ← len_eq_norm, ← len_eq_norm, hc]
    exact (len_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (norm_turn_le hKh _) (len_nonneg _))
  have all := parts_error hq hU one N (toLp 2 ψ)
  have ex : ∀ k, (exp (c • asMap K) ^ k) (toLp 2 ψ) = toLp 2 ((exp (c • K) ^ k) *ᵥ ψ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec, ← exp_asMap, ← ih]; rfl
  rw [ex, hpow] at all
  rw [shift_back H m t, smul_mulVec, toLp_smul, ← smul_sub, norm_smul]
  have : ‖Complex.exp (-(Complex.I * (m * t)))‖ = 1 := by
    rw [show -(Complex.I * ((m : ℂ) * t)) = ((-(m * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [this, one_mul]
  exact all

/-- `N` steps of the `N`-th part are the whole step. -/
lemma pow_part (K : Matrix ι ι ℂ) (t : ℝ) {N : ℕ} (h0 : N ≠ 0) : exp ((-(Complex.I * t) / N) • K) ^ N = exp ((-(Complex.I * t)) • K) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast h0
  rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_div_cancel₀ _ hN0]

/-- The exponent of a part is no longer than the code means it to be. -/
lemma norm_part {K : Matrix ι ι ℂ} (h : K.IsHermitian) (t : ℝ) {N : ℕ} (h0 : N ≠ 0) {r : ℝ} (hN : rowsum K * |t| ≤ r * N) :
    ‖(-(Complex.I * t) / N : ℂ)‖ * ‖asMap K‖ ≤ r := by
  have hc1 : ‖(-(Complex.I * t) / N : ℂ)‖ = |t| / N := by simp
  rw [hc1, l2_opNorm_toEuclideanCLM, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h0), mul_comm]
  exact (mul_le_mul_of_nonneg_right (norm_le_rowsum h) (abs_nonneg t)).trans hN

/-- **`e^{-iHt}` as `levels._turn` and `Chain.evolve` compute it**, for any Hermitian `H` on `n` states: off by at most `(1 + 10⁻¹⁶√n)^N - 1` of the state's
length, that is about `N√n · 10⁻¹⁶`, in exact arithmetic. That the loops end is part of it. -/
theorem byParts_error {H : Matrix ι ι ℂ} (h : H.IsHermitian) (m t : ℝ) {N : ℕ} (hN : rowsum (H - (m : ℂ) • 1) * |t| ≤ 3 * N) (hn : √(Fintype.card ι) ≤ 1e15) (ψ : ι → ℂ) :
    len (byParts H m t N ψ - exp ((-(Complex.I * t)) • H) *ᵥ ψ) ≤ ((1 + 1e-16 * √(Fintype.card ι)) ^ N - 1) * len ψ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [len, sumSq]
  have hC : 0 < √(Fintype.card ι) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  set K := H - (m : ℂ) • 1 with hK
  have hKh : K.IsHermitian := hermitian_shift h m
  set c : ℂ := -(Complex.I * t) / N
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · -- nothing to do
    have hz : rowsum K * |t| = 0 := le_antisymm (by simpa [h0] using hN) (mul_nonneg (rowsum_nonneg _) (abs_nonneg _))
    have hKt : (-(Complex.I * t)) • K = 0 := by
      rcases mul_eq_zero.1 hz with h1 | h1
      · rw [norm_le_zero_iff.1 ((norm_le_rowsum hKh).trans h1.le), smul_zero]
      · rw [abs_eq_zero.1 h1]; simp
    rw [byParts, shift_back H m t, ← hK, hKt, exp_zero, h0, smul_mulVec, one_mulVec]
    simp [len, sumSq]
  -- one part
  have one : ∀ u : EuclideanSpace ℂ ι, ‖toLp 2 (onePart K c (ofLp u)) - exp (c • asMap K) u‖ ≤ 1e-16 * √(Fintype.card ι) * ‖u‖ := by
    intro u
    have hz : ‖c‖ * ‖asMap K‖ ≤ 3 := norm_part hKh t h0.ne' hN
    have hq : √(Fintype.card ι) * 1e-17 * ((Real.exp 3 - 1) / 3) ≤ √(Fintype.card ι) * 6.37e-17 := by
      rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ hC.le; linarith [exp_three]
    have hq1 : √(Fintype.card ι) * 6.37e-17 ≤ 0.0637 := by linarith
    have := series_sum (p := fun x : EuclideanSpace ℂ ι => ‖ofLp x‖) (C := √(Fintype.card ι)) (ε := 1e-17) (z := 3)
      (fun x => (len_largest (ofLp x)).1) hC (fun x => (len_largest (ofLp x)).2) (by norm_num) (asMap K) hz u (by linarith)
    have e := series_toLp K c 1e-17 (ofLp u)
    rw [toLp_ofLp] at e
    rw [onePart, e]
    refine this.trans ?_
    have hU : ‖exp (c • asMap K) u‖ ≤ ‖u‖ := by
      have hc : exp (c • K) = exp ((-(Complex.I * ((t / N : ℝ) : ℂ))) • K) := by congr 2; push_cast; ring
      rw [show u = toLp 2 (ofLp u) from rfl, exp_asMap, ← len_eq_norm, ← len_eq_norm, hc]
      exact (len_mulVec_le _ _).trans (mul_le_of_le_one_left (len_nonneg _) (norm_turn_le hKh _))
    refine mul_le_mul ?_ hU (norm_nonneg _) (by positivity)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hC]
  have all := whole_way h m t (N := N) (by positivity) (pow_part K t h0.ne') one ψ
  have it : ∀ k, (fun u : EuclideanSpace ℂ ι => toLp 2 (onePart K c (ofLp u)))^[k] (toLp 2 ψ) = toLp 2 ((onePart K c)^[k] ψ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  rw [it, ← toLp_smul, ← toLp_sub, ← len_eq_norm, ← len_eq_norm] at all
  exact all

/-- The code's number of parts is enough: `⌈size/reach⌉`, or 1 if that is 0. -/
lemma parts_enough {a r : ℝ} (hr : 0 < r) : a ≤ r * ⌈a / r⌉₊ ∧ a ≤ r * (max 1 ⌈a / r⌉₊ : ℕ) := by
  have h := (div_le_iff₀' hr).1 (Nat.le_ceil (a / r))
  exact ⟨h, h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast le_max_right _ _) hr.le)⟩

/-- `levels._turn` with the number of parts and the middle as the code takes them. -/
noncomputable def turnLevels (O : Matrix ι ι ℂ) (ψ : ι → ℂ) : ι → ℂ :=
  let m := ((⨆ i, (O i i).re) + ⨅ i, (O i i).re) / 2
  byParts O m 1 (max 1 ⌈rowsum (O - (m : ℂ) • 1) / 3⌉₊) ψ

/-- **`levels._turn` is `e^{-iO}ψ`** to `(1 + 10⁻¹⁶√n)^N - 1` of its length, in `N` parts. -/
theorem turnLevels_error {O : Matrix ι ι ℂ} (h : O.IsHermitian) (hn : √(Fintype.card ι) ≤ 1e15) (ψ : ι → ℂ) :
    ∃ N : ℕ, len (turnLevels O ψ - exp ((-Complex.I) • O) *ᵥ ψ) ≤ ((1 + 1e-16 * √(Fintype.card ι)) ^ N - 1) * len ψ
      ∧ N = max 1 ⌈rowsum (O - ((((⨆ i, (O i i).re) + ⨅ i, (O i i).re) / 2 : ℝ) : ℂ) • 1) / 3⌉₊ := by
  refine ⟨_, ?_, rfl⟩
  have := byParts_error h (((⨆ i, (O i i).re) + ⨅ i, (O i i).re) / 2) 1 (by rw [abs_one, mul_one]; exact (parts_enough (by norm_num)).2) hn ψ
  rwa [Complex.ofReal_one, mul_one] at this

end Matrices

end QMKitChecks.Series
