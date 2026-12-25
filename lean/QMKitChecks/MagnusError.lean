/-
How far a step of `levels.evolve` is from the motion: `fine` by the seventh power of the step, and `rough` by the fifth.
-/
import QMKitChecks.MagnusOrder

/-!
# The order of a step

* `near` : two curves that obey nearly the same equation stay near each other.
* `fine_order` : the exponential of `fine` is the motion over the step but for `d⁷`.
* `rough_order`, `fine_rough` : that of `rough` but for `d⁵`, and so much do the two differ.

These are statements for short steps: some constant and some length there are, and no numbers for them are given.
-/

namespace QMKitChecks.Magnus

section Motion
open Filter Topology Asymptotics NormedSpace
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {A : ℝ → 𝔸} {a0 a1 a2 a3 a4 a5 : 𝔸} (hA : Smooth A a0 a1 a2 a3 a4 a5)
include hA

/-! ### The motion itself -/

omit hA in
/-- A polynomial that solves the equation of the motion up to the fifth power, term by term, solves it to within the sixth. -/
lemma residual (hA : Smooth A a0 a1 a2 a3 a4 a5) {p0 p1 p2 p3 p4 p5 p6 : 𝔸} (e1 : (1 : ℝ) • p1 = (a0 * p0 + p0 * a0))
    (e2 : (2 : ℝ) • p2 = (a0 * p1 + p1 * a0) + (a1 * p0 - p0 * a1)) (e3 : (3 : ℝ) • p3 = (a0 * p2 + p2 * a0) + (a1 * p1 - p1 * a1) + (a2 * p0 + p0 * a2))
    (e4 : (4 : ℝ) • p4 = (a0 * p3 + p3 * a0) + (a1 * p2 - p2 * a1) + (a2 * p1 + p1 * a2) + (a3 * p0 - p0 * a3))
    (e5 : (5 : ℝ) • p5 = (a0 * p4 + p4 * a0) + (a1 * p3 - p3 * a1) + (a2 * p2 + p2 * a2) + (a3 * p1 - p1 * a3) + (a4 * p0 + p0 * a4))
    (e6 : (6 : ℝ) • p6 = (a0 * p5 + p5 * a0) + (a1 * p4 - p4 * a1) + (a2 * p3 + p3 * a2) + (a3 * p2 - p2 * a3) + (a4 * p1 + p1 * a4) + (a5 * p0 - p0 * a5)) :
    Same 6 (fun d => A d * (p0 + d • p1 + d ^ 2 • p2 + d ^ 3 • p3 + d ^ 4 • p4 + d ^ 5 • p5 + d ^ 6 • p6)
        + (p0 + d • p1 + d ^ 2 • p2 + d ^ 3 • p3 + d ^ 4 • p4 + d ^ 5 • p5 + d ^ 6 • p6) * A (-d))
      fun d => (1 : ℝ) • p1 + d • ((2 : ℝ) • p2) + d ^ 2 • ((3 : ℝ) • p3) + d ^ 3 • ((4 : ℝ) • p4) + d ^ 4 • ((5 : ℝ) • p5) + d ^ 5 • ((6 : ℝ) • p6) := by
  have one : ∀ f : ℝ → 𝔸, Continuous f → f =O[𝓝 0] fun d : ℝ => d ^ 0 := fun f hf => by simpa using hf.continuousAt.isBigO_one ℝ
  have cp : Continuous fun d : ℝ => p0 + d • p1 + d ^ 2 • p2 + d ^ 3 • p3 + d ^ 4 • p4 + d ^ 5 • p5 + d ^ 6 • p6 := by fun_prop
  have h1 := hA.rest
  have h2 := hA.at_node (-1)
  simp only [neg_mul, one_mul] at h2
  have m1 := h1.mul (Same.refl 6 _) (one A hA.cont) (one _ cp) (n := 6) (by norm_num) (by norm_num)
  have m2 := (Same.refl 6 _).mul h2 (one _ cp) (one _ (by fun_prop)) (n := 6) (by norm_num) (by norm_num)
  have cR : Continuous fun d : ℝ => d ^ 0 • (a0 * p6 + p6 * a0) + d ^ 0 • (a1 * p5 - p5 * a1) + d ^ 1 • (a1 * p6 - p6 * a1) + d ^ 0 • (a2 * p4 + p4 * a2)
      + d ^ 1 • (a2 * p5 + p5 * a2) + d ^ 2 • (a2 * p6 + p6 * a2) + d ^ 0 • (a3 * p3 - p3 * a3) + d ^ 1 • (a3 * p4 - p4 * a3)
      + d ^ 2 • (a3 * p5 - p5 * a3) + d ^ 3 • (a3 * p6 - p6 * a3) + d ^ 0 • (a4 * p2 + p2 * a4) + d ^ 1 • (a4 * p3 + p3 * a4)
      + d ^ 2 • (a4 * p4 + p4 * a4) + d ^ 3 • (a4 * p5 + p5 * a4) + d ^ 4 • (a4 * p6 + p6 * a4) + d ^ 0 • (a5 * p1 - p1 * a5)
      + d ^ 1 • (a5 * p2 - p2 * a5) + d ^ 2 • (a5 * p3 - p3 * a5) + d ^ 3 • (a5 * p4 - p4 * a5) + d ^ 4 • (a5 * p5 - p5 * a5)
      + d ^ 5 • (a5 * p6 - p6 * a5) := by fun_prop
  have hR : (fun d : ℝ => d ^ 6 • (d ^ 0 • (a0 * p6 + p6 * a0) + d ^ 0 • (a1 * p5 - p5 * a1) + d ^ 1 • (a1 * p6 - p6 * a1) + d ^ 0 • (a2 * p4 + p4 * a2)
      + d ^ 1 • (a2 * p5 + p5 * a2) + d ^ 2 • (a2 * p6 + p6 * a2) + d ^ 0 • (a3 * p3 - p3 * a3) + d ^ 1 • (a3 * p4 - p4 * a3)
      + d ^ 2 • (a3 * p5 - p5 * a3) + d ^ 3 • (a3 * p6 - p6 * a3) + d ^ 0 • (a4 * p2 + p2 * a4) + d ^ 1 • (a4 * p3 + p3 * a4)
      + d ^ 2 • (a4 * p4 + p4 * a4) + d ^ 3 • (a4 * p5 + p5 * a4) + d ^ 4 • (a4 * p6 + p6 * a4) + d ^ 0 • (a5 * p1 - p1 * a5)
      + d ^ 1 • (a5 * p2 - p2 * a5) + d ^ 2 • (a5 * p3 - p3 * a5) + d ^ 3 • (a5 * p4 - p4 * a5) + d ^ 4 • (a5 * p5 - p5 * a5)
      + d ^ 5 • (a5 * p6 - p6 * a5))) =O[𝓝 0] fun d : ℝ => d ^ 6 := by
    have := (isBigO_refl (fun d : ℝ => d ^ 6) (𝓝 0)).smul (one _ cR)
    simpa using this
  refine (m1.add m2).trans (Same.of_eq (fun d => ?_) hR)
  rw [e1, e2, e3, e4, e5, e6]
  words

omit hA in
/-- **Two motions with nearly the same equation stay near each other**: `w' = A(h)w + wA(-h)` is the equation of the motion from `-h` to `h`, and a curve that
starts with it and solves it to within `h⁶` is off by `h⁷` at most. -/
lemma near [CompleteSpace 𝔸] (hc : Continuous A) {w u u' : ℝ → 𝔸} (hw : ∀ h, HasDerivAt w (A h * w h + w h * A (-h)) h) (hu : ∀ h, HasDerivAt u (u' h) h)
    (h0 : u 0 = w 0) (hr : Same 6 (fun h => A h * u h + u h * A (-h)) u') : (fun h => u h - w h) =O[𝓝[≥] 0] fun h : ℝ => h ^ 7 := by
  obtain ⟨C, hC⟩ := hr.bound
  have hK : ∀ᶠ h in 𝓝 (0 : ℝ), ‖A h‖ ≤ ‖A 0‖ + 1 := by
    have := (hc.norm.tendsto 0).eventually_lt_const (show ‖A 0‖ < ‖A 0‖ + 1 by linarith)
    filter_upwards [this] with h hh using hh.le
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hC.and hK)
  set K := ‖A 0‖ + 1 with hKd
  have hK1 : 1 ≤ K := by have := norm_nonneg (A 0); linarith
  set C' := max C 0 with hC'
  have hC0 : 0 ≤ C' := le_max_right _ _
  refine IsBigO.of_bound (C' * Real.exp (2 * K * δ)) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with h1 (h1p : 0 ≤ h1) h1b
  have h1d : h1 < δ := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at h1b; exact (le_abs_self _).trans_lt h1b
  have inside : ∀ x, 0 ≤ x → x ≤ h1 → ‖A x * u x + u x * A (-x) - u' x‖ ≤ C' * h1 ^ 6 ∧ ‖A x‖ ≤ K ∧ ‖A (-x)‖ ≤ K := by
    intro x hx hx1
    have d1 : dist x 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx]; linarith
    have d2 : dist (-x) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hx]; linarith
    refine ⟨(hball d1).1.trans ?_, (hball d1).2, (hball d2).2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc _ ≤ C' * x ^ 6 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ _ := by gcongr
  have hD : ∀ x, HasDerivAt (fun h => u h - w h) (u' x - (A x * w x + w x * A (-x))) x := fun x => (hu x).sub (hw x)
  have g := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun h => u h - w h) (f' := fun x => u' x - (A x * w x + w x * A (-x))) (δ := 0) (K := 2 * K)
    (ε := C' * h1 ^ 6) (a := 0) (b := h1) (fun x _ => (hD x).continuousAt.continuousWithinAt) (fun x _ => (hD x).hasDerivWithinAt) (by simp [h0]) (by
      intro x hx
      obtain ⟨b1, b2, b3⟩ := inside x hx.1 hx.2.le
      have e : u' x - (A x * w x + w x * A (-x)) = A x * (u x - w x) + (u x - w x) * A (-x) - (A x * u x + u x * A (-x) - u' x) := by noncomm_ring
      rw [e]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) b1)
      calc _ ≤ K * ‖u x - w x‖ + ‖u x - w x‖ * K := add_le_add ((norm_mul_le _ _).trans (by gcongr)) ((norm_mul_le _ _).trans (by gcongr))
        _ = _ := by ring) h1 ⟨h1p, le_rfl⟩
  refine g.trans ?_
  have hK2 : 0 < 2 * K := by linarith
  rw [gronwallBound_of_K_ne_0 hK2.ne', sub_zero, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [zero_mul, zero_add]
  have b1 : Real.exp (2 * K * h1) - 1 ≤ 2 * K * h1 * Real.exp (2 * K * δ) := by
    have h2 := Real.add_one_le_exp (-(2 * K * h1))
    have h3 : Real.exp (2 * K * h1) * Real.exp (-(2 * K * h1)) = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (2 * K * h1) ≤ Real.exp (2 * K * δ) := Real.exp_le_exp.2 (by gcongr)
    have h5 : 0 ≤ 2 * K * h1 := by positivity
    nlinarith [Real.exp_pos (2 * K * h1), mul_le_mul_of_nonneg_left h4 h5]
  calc _ ≤ C' * h1 ^ 6 / (2 * K) * (2 * K * h1 * Real.exp (2 * K * δ)) := by gcongr
    _ = _ := by field_simp

/-- The Taylor sum of the exponential of the code solves the equation of the motion to within the sixth power. -/
lemma taylor_curve : ∃ u u' : ℝ → 𝔸, (∀ h, HasDerivAt u (u' h) h) ∧ u 0 = 1 ∧ Same 6 (fun h => A h * u h + u h * A (-h)) u' ∧ ∀ d : ℝ, u (d / 2)
    = 1 + d ^ 1 • a0 + d ^ 2 • ((1 / 2 : ℝ) • (a0 * a0)) + d ^ 3 • q3 a0 a1 a2 + d ^ 4 • q4 a0 a1 a2 + d ^ 5 • q5 a0 a1 a2 a3 a4 + d ^ 6 • q6 a0 a1 a2 a3 a4 := by
  obtain ⟨p2, h2⟩ : ∃ p, p = (4 : ℝ) • ((1 / 2 : ℝ) • (a0 * a0)) := ⟨_, rfl⟩
  obtain ⟨p3, h3⟩ : ∃ p, p = (8 : ℝ) • q3 a0 a1 a2 := ⟨_, rfl⟩
  obtain ⟨p4, h4⟩ : ∃ p, p = (16 : ℝ) • q4 a0 a1 a2 := ⟨_, rfl⟩
  obtain ⟨p5, h5⟩ : ∃ p, p = (32 : ℝ) • q5 a0 a1 a2 a3 a4 := ⟨_, rfl⟩
  obtain ⟨p6, h6⟩ : ∃ p, p = (64 : ℝ) • q6 a0 a1 a2 a3 a4 := ⟨_, rfl⟩
  have c3 := k3 a0 a1 a2
  have c4 := k4 a0 a1 a2
  have c5 := k5 a0 a1 a2 a3 a4
  have c6 := k6 a0 a1 a2 a3 a4
  have hr := residual (p0 := 1) (p1 := (2 : ℝ) • a0) (p2 := p2) (p3 := p3) (p4 := p4) (p5 := p5) (p6 := p6) hA
    (by rw [mul_one, one_mul]; module) (by rw [h2]; simp only [mul_one, one_mul]; words)
    (by rw [h3, smul_comm, c3, h2]; simp only [mul_one, one_mul]; words) (by rw [h4, smul_comm, c4, h3, h2]; simp only [mul_one, one_mul]; words)
    (by rw [h5, smul_comm, c5, h4, h3, h2]; simp only [mul_one, one_mul]; words) (by rw [h6, smul_comm, c6, h5, h4, h3, h2]; simp only [mul_one, one_mul]; words)
  refine ⟨_, _, fun h => ?_, ?_, hr, fun d => ?_⟩
  · have mono : ∀ (k : ℕ) (X : 𝔸), HasDerivAt (fun d : ℝ => d ^ (k + 1) • X) ((((k + 1 : ℕ) : ℝ) * h ^ k) • X) h := fun k X => (hasDerivAt_pow (k + 1) h).smul_const X
    have h1 := ((((((hasDerivAt_const h (1 : 𝔸)).add ((hasDerivAt_id h).smul_const ((2 : ℝ) • a0))).add (mono 1 p2)).add (mono 2 p3)).add (mono 3 p4)).add (mono 4 p5)).add (mono 5 p6)
    refine h1.congr_deriv ?_
    push_cast; module
  · simp
  · rw [h2, h3, h4, h5, h6]; module

omit hA [NormedAlgebra ℝ 𝔸] in
/-- From half a step to a whole one. -/
lemma half_step {f : ℝ → 𝔸} (h : f =O[𝓝[≥] 0] fun d : ℝ => d ^ 7) : (fun d => f (d / 2)) =O[𝓝[≥] 0] fun d : ℝ => d ^ 7 := by
  have half : Tendsto (fun d : ℝ => d / 2) (𝓝[≥] 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun d : ℝ => d / 2) (𝓝 0) (𝓝 (0 / 2)) := (continuous_id.div_const 2).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 ≤ d) using (show (0 : ℝ) ≤ d / 2 by positivity)
  refine (h.comp_tendsto half).trans ?_
  have : ((fun h : ℝ => h ^ 7) ∘ fun d : ℝ => d / 2) = fun d => (1 / 128) * d ^ 7 := by funext d; simp only [Function.comp_apply]; ring
  rw [this]; exact (isBigO_refl _ _).const_mul_left _

omit hA [NormedAlgebra ℝ 𝔸] in
lemma close {n : ℕ} {f g k : ℝ → 𝔸} (h1 : Same n f g) (h2 : (fun d => g d - k d) =O[𝓝[≥] 0] fun d : ℝ => d ^ n) :
    (fun d => f d - k d) =O[𝓝[≥] 0] fun d : ℝ => d ^ n := by
  have := (IsBigO.mono h1 nhdsWithin_le_nhds).add h2
  simpa using this

/-- **The step of the code is off by the seventh power of its length**, for any generator with six derivatives. `w` is the exact motion over the step `d = 2h`
whose middle is at the time 0: from `-h` to `h`. -/
theorem fine_order [CompleteSpace 𝔸] {w : ℝ → 𝔸} (h0 : w 0 = 1) (hw : ∀ h, HasDerivAt w (A h * w h + w h * A (-h)) h) :
    (fun d => exp (fineX (sa A d) (sb A d) (sc A d)) - w (d / 2)) =O[𝓝[≥] 0] fun d : ℝ => d ^ 7 := by
  have hT := exp_same hA.fine_eq
  obtain ⟨u, u', hu, u0, hr, hd⟩ := taylor_curve hA
  have main := near hA.cont hw hu (by rw [u0, h0]) hr
  have m2 := half_step main
  have e : (fun d : ℝ => 1 + d ^ 1 • a0 + d ^ 2 • ((1 / 2 : ℝ) • (a0 * a0)) + d ^ 3 • q3 a0 a1 a2 + d ^ 4 • q4 a0 a1 a2 + d ^ 5 • q5 a0 a1 a2 a3 a4
      + d ^ 6 • q6 a0 a1 a2 a3 a4) = fun d => u (d / 2) := funext fun d => (hd d).symm
  have hT' : Same 7 (fun d => exp (fineX (sa A d) (sb A d) (sc A d))) fun d => u (d / 2) := by rw [← e]; exact hT
  exact close hT' m2

/-- **`fine` and `rough` differ by the fifth power of the step**, which is what the code goes by when it changes the step. -/
theorem fine_rough : Same 5 (fun d => fineX (sa A d) (sb A d) (sc A d)) fun d => roughX (sa A d) (sb A d) (sc A d) := by
  refine (hA.fine_eq.less (by norm_num)).trans (Same.trans ?_ hA.rough_eq.symm)
  exact Same.of_eq (fun d => rfl) (mono_small le_rfl _)

/-- **The rougher step is off by the fifth power.** -/
theorem rough_order [CompleteSpace 𝔸] {w : ℝ → 𝔸} (h0 : w 0 = 1) (hw : ∀ h, HasDerivAt w (A h * w h + w h * A (-h)) h) :
    (fun d => exp (roughX (sa A d) (sb A d) (sc A d)) - w (d / 2)) =O[𝓝[≥] 0] fun d : ℝ => d ^ 5 := by
  have h1 := fine_rough hA
  have o1 : (fun d => fineX (sa A d) (sb A d) (sc A d)) =O[𝓝 0] fun d : ℝ => d ^ 1 :=
    hA.fine_eq.size (((mono_small le_rfl _).add (mono_small (by norm_num) _)).add (mono_small (by norm_num) _)) (by norm_num)
  have o2 : (fun d => roughX (sa A d) (sb A d) (sc A d)) =O[𝓝 0] fun d : ℝ => d ^ 1 := hA.rough_eq.size ((mono_small le_rfl _).add (mono_small (by norm_num) _)) (by norm_num)
  have zero : ∀ {f : ℝ → 𝔸}, f =O[𝓝 0] (fun d : ℝ => d ^ 1) → Tendsto f (𝓝 0) (𝓝 0) := fun hf => hf.trans_tendsto (by simpa using (continuous_pow 1).tendsto (0 : ℝ))
  have h2 := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)).isBigO_sub.comp_tendsto ((zero o2).prodMk_nhds (zero o1))
  have h3 : (fun d => exp (roughX (sa A d) (sb A d) (sc A d)) - exp (fineX (sa A d) (sb A d) (sc A d))) =O[𝓝 0] fun d : ℝ => d ^ 5 := h2.trans h1.symm
  have h4 := (h3.mono nhdsWithin_le_nhds).add ((fine_order hA h0 hw).trans ((small_pow (by norm_num : 5 ≤ 7)).mono nhdsWithin_le_nhds))
  simpa using h4

end Motion

end QMKitChecks.Magnus
