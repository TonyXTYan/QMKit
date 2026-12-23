/-
What QMKit's path-integral demo leaves out by stopping its kinks at a finite reach.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The path integral with one kink, cut off

A free particle goes from `a` to `b` in time `t₁ + t₂` with one kink at `y`. Each path adds
`arrow a y b = √(m/2πħt₁ · m/2πħt₂) e^{i S/ħ - iπ/2}` (`Kinked.arrow` in `paths`).

* `norm_integral_le` : an oscillating tail `∫ e^{-βu²}` beyond `x` is at most `1/(|β|x)`, by one
  integration by parts, whether or not it decays.
* `fresnel` : `∫₀ˣ e^{icu²} du` is within `1/(cx)` of `½ √(π/c) e^{iπ/4}`.
* `kinks_error` : kinks up to `R` either side of the straight path add up to the exact propagator
  with a relative error of at most `(2/π) · zone/R`, `zone = √(2πħ t₁t₂/(m(t₁+t₂)))`.

The true size of the error for large `R` is half of that, `zone/(πR)`. The sum in the demo is also a
midpoint rule; the step of that rule is not covered here.
-/

namespace QMKitChecks.Paths

open Complex Set MeasureTheory Filter Topology intervalIntegral
open scoped Real

/-- The integrand `e^{-βu²}`. -/
noncomputable def osc (β : ℂ) (u : ℝ) : ℂ := cexp (-β * (u : ℂ) ^ 2)

lemma continuous_osc (β : ℂ) : Continuous (osc β) := by
  unfold osc; fun_prop

lemma norm_osc_le {β : ℂ} (hβ : 0 ≤ β.re) (u : ℝ) : ‖osc β u‖ ≤ 1 := by
  rw [osc, norm_cexp_neg_mul_sq]
  apply Real.exp_le_one_iff.mpr
  nlinarith [sq_nonneg u]

/-- **Oscillation makes the tail small.** -/
theorem norm_integral_le {β : ℂ} (hβ0 : β ≠ 0) (hβ : 0 ≤ β.re) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) : ‖∫ u in x..y, osc β u‖ ≤ 1 / (‖β‖ * x) := by
  have hb : 0 < ‖β‖ := norm_pos_iff.mpr hβ0
  -- the boundary term of the integration by parts
  let G : ℝ → ℂ := fun u => -osc β u / (2 * β * u)
  have hG : ∀ u : ℝ, 0 < u → HasDerivAt G (osc β u + osc β u / (2 * β * (u : ℂ) ^ 2)) u := by
    intro u hu
    have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have h1 : HasDerivAt (fun z : ℂ => -cexp (-β * z ^ 2) / (2 * β * z))
        (osc β u + osc β u / (2 * β * (u : ℂ) ^ 2)) (u : ℂ) := by
      have e1 : HasDerivAt (fun z : ℂ => -β * z ^ 2) (-β * (2 * u)) (u : ℂ) := by
        simpa using (hasDerivAt_pow 2 (u : ℂ)).const_mul (-β)
      have e2 : HasDerivAt (fun z : ℂ => 2 * β * z) (2 * β) (u : ℂ) := by
        simpa using (hasDerivAt_id (u : ℂ)).const_mul (2 * β)
      convert e1.cexp.neg.div e2 (by simp [hβ0, hu']) using 1
      simp only [osc, Pi.neg_apply]
      field_simp
      ring
    exact h1.comp_ofReal
  let f : ℝ → ℂ := fun v => (∫ u in x..v, osc β u) - (G v - G x)
  have hf : ∀ v ∈ Icc x y, HasDerivAt f (-(osc β v / (2 * β * (v : ℂ) ^ 2))) v := by
    intro v hv
    have h1 : HasDerivAt (fun v => ∫ u in x..v, osc β u) (osc β v) v :=
      integral_hasDerivAt_right ((continuous_osc β).intervalIntegrable _ _)
        (continuous_osc β).stronglyMeasurable.stronglyMeasurableAtFilter
        (continuous_osc β).continuousAt
    convert h1.sub ((hG v (hx.trans_le hv.1)).sub_const (G x)) using 1
    ring
  let B : ℝ → ℝ := fun v => (1 / x - 1 / v) / (2 * ‖β‖)
  have hB : ∀ v ∈ Icc x y, HasDerivAt B (1 / (2 * ‖β‖ * v ^ 2)) v := by
    intro v hv
    have hv0 : v ≠ 0 := (hx.trans_le hv.1).ne'
    have h := ((hasDerivAt_inv hv0).const_sub (1 / x)).div_const (2 * ‖β‖)
    simp only [← one_div] at h
    convert h using 1
    field_simp
  have key : ‖f y‖ ≤ B y := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := x) (b := y)
      (fun v hv => (hf v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hf v (Ico_subset_Icc_self hv)).hasDerivWithinAt) (by simp [f, B])
      (fun v hv => (hB v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hB v (Ico_subset_Icc_self hv)).hasDerivWithinAt) ?_ ⟨hxy, le_rfl⟩
    intro v hv
    have hv0 : 0 < v := hx.trans_le hv.1
    rw [norm_neg, norm_div]
    have : ‖2 * β * (v : ℂ) ^ 2‖ = 2 * ‖β‖ * v ^ 2 := by
      simp [abs_of_pos hv0]
    rw [this]
    gcongr
    exact norm_osc_le hβ v
  have hGn : ∀ u : ℝ, 0 < u → ‖G u‖ ≤ 1 / (2 * ‖β‖ * u) := by
    intro u hu
    simp only [G]
    rw [norm_div, norm_neg]
    have : ‖2 * β * (u : ℂ)‖ = 2 * ‖β‖ * u := by simp [abs_of_pos hu]
    rw [this]
    gcongr
    exact norm_osc_le hβ u
  have hy : 0 < y := hx.trans_le hxy
  have hsplit : (∫ u in x..y, osc β u) = f y + (G y - G x) := by simp only [f]; ring
  calc ‖∫ u in x..y, osc β u‖ ≤ ‖f y‖ + (‖G y‖ + ‖G x‖) := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ B y + (1 / (2 * ‖β‖ * y) + 1 / (2 * ‖β‖ * x)) := by
        gcongr
        · exact hGn y hy
        · exact hGn x hx
    _ = 1 / (‖β‖ * x) := by
        simp only [B]
        field_simp
        ring

/-- Cut a decaying Gaussian integral off at `x`: the same bound, on the whole tail. -/
lemma norm_gaussian_sub_le {β : ℂ} (hβ : 0 < β.re) {x : ℝ} (hx : 0 < x) :
    ‖(∫ u in (0 : ℝ)..x, osc β u) - (π / β) ^ (1 / 2 : ℂ) / 2‖ ≤ 1 / (‖β‖ * x) := by
  have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ
  have hint : IntegrableOn (osc β) (Ioi 0) := (integrable_cexp_neg_mul_sq hβ).integrableOn
  have hlim := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint tendsto_id
  have hval : ∫ u in Ioi (0 : ℝ), osc β u = (π / β) ^ (1 / 2 : ℂ) / 2 :=
    integral_gaussian_complex_Ioi hβ
  rw [hval] at hlim
  have h2 : Tendsto (fun y : ℝ => ‖(∫ u in (0 : ℝ)..x, osc β u) - ∫ u in (0 : ℝ)..y, osc β u‖) atTop
      (𝓝 ‖(∫ u in (0 : ℝ)..x, osc β u) - (π / β) ^ (1 / 2 : ℂ) / 2‖) :=
    (tendsto_const_nhds.sub hlim).norm
  refine le_of_tendsto h2 ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  have hi : ∀ p q : ℝ, IntervalIntegrable (osc β) volume p q := fun p q =>
    (continuous_osc β).intervalIntegrable p q
  rw [integral_interval_sub_left (hi _ _) (hi _ _), integral_symm, norm_neg]
  exact norm_integral_le hβ0 hβ.le hx hy

lemma pi_div_eq {c : ℝ} (hc : 0 < c) : (π / (-(c * I)) : ℂ) = ((π / c : ℝ) : ℂ) * I := by
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  push_cast
  field_simp
  rw [I_sq]

lemma continuousAt_root {c : ℝ} (hc : 0 < c) :
    ContinuousAt (fun β : ℂ => (π / β : ℂ) ^ (1 / 2 : ℂ) / 2) (-(c * I)) := by
  have hne : (-(c * I) : ℂ) ≠ 0 := by simp [hc.ne']
  have hslit : (π / (-(c * I)) : ℂ) ∈ slitPlane := by
    rw [pi_div_eq hc]
    right
    simp [hc.ne', Real.pi_ne_zero]
  have h1 : ContinuousAt (fun β : ℂ => (π / β : ℂ)) (-(c * I)) :=
    continuousAt_const.div continuousAt_id hne
  exact (h1.cpow continuousAt_const hslit).div_const 2

/-- **The Fresnel integral and its tail**, `c > 0`:
`|∫₀ˣ e^{icu²} du - ½ (π/(-ic))^{1/2}| ≤ 1/(cx)`. -/
theorem fresnel {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    ‖(∫ u in (0 : ℝ)..x, osc (-(c * I)) u) - (π / (-(c * I))) ^ (1 / 2 : ℂ) / 2‖ ≤ 1 / (c * x) := by
  have hne : (-(c * I) : ℂ) ≠ 0 := by simp [hc.ne']
  have hn : ‖(-(c * I) : ℂ)‖ = c := by simp [abs_of_pos hc]
  have hi : Continuous fun β : ℂ => ∫ u in (0 : ℝ)..x, osc β u := by
    apply continuous_parametric_intervalIntegral_of_continuous'
    simp only [osc, Function.uncurry_def]
    fun_prop
  -- come to the oscillating integral from decaying ones
  have hβ : Tendsto (fun ε : ℝ => (ε : ℂ) - c * I) (𝓝[>] 0) (𝓝 (-(c * I))) := by
    have h : Continuous fun ε : ℝ => (ε : ℂ) - c * I := by fun_prop
    have := h.tendsto 0
    rw [ofReal_zero, zero_sub] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hL := ((hi.continuousAt.sub (continuousAt_root hc)).norm.tendsto).comp hβ
  have hR : Tendsto (fun β : ℂ => 1 / (‖β‖ * x)) (𝓝 (-(c * I))) (𝓝 (1 / (c * x))) := by
    have h1 : ContinuousAt (fun β : ℂ => 1 / (‖β‖ * x)) (-(c * I)) :=
      continuousAt_const.div (continuous_norm.continuousAt.mul continuousAt_const)
        (mul_ne_zero (norm_ne_zero_iff.mpr hne) hx.ne')
    have := h1.tendsto
    rwa [hn] at this
  refine le_of_tendsto_of_tendsto hL (hR.comp hβ) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact norm_gaussian_sub_le (by simpa using hε) hx

/-- The limit in the form the propagator needs. -/
lemma root_eq {c : ℝ} (hc : 0 < c) :
    (π / (-(c * I)) : ℂ) ^ (1 / 2 : ℂ) = (√(π / c) : ℝ) * cexp (π / 4 * I) := by
  have hp : 0 < π / c := div_pos Real.pi_pos hc
  have hne : (((π / c : ℝ) : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hp.ne') I_ne_zero
  have hs : (√(π / c) : ℝ) = Real.exp (Real.log (π / c) / 2) := by
    rw [Real.exp_half, Real.exp_log hp]
  rw [pi_div_eq hc, cpow_def_of_ne_zero hne, log_ofReal_mul hp I_ne_zero, log_I, hs, ofReal_exp, ← exp_add]
  congr 1
  push_cast
  ring

/-! ## The propagator -/

section Propagator

variable (m ħ t₁ t₂ : ℝ)

/-- `Free.kernel`: the exact propagator over a time `t`. -/
noncomputable def kernel (t a b : ℝ) : ℂ :=
  (√(m / (2 * π * ħ * t)) : ℝ) * cexp (((m * (b - a) ^ 2 / (2 * t) / ħ - π / 4 : ℝ) : ℂ) * I)

/-- `Kinked.arrow`: what the path with its kink at `y` adds. -/
noncomputable def arrow (a y b : ℝ) : ℂ :=
  (√(m / (2 * π * ħ * t₁) * (m / (2 * π * ħ * t₂))) : ℝ) *
    cexp ((((m * (y - a) ^ 2 / (2 * t₁) + m * (b - y) ^ 2 / (2 * t₂)) / ħ - π / 2 : ℝ) : ℂ) * I)

/-- `Kinked.straight`: where the straight path is at time `t₁`. -/
noncomputable def straight (a b : ℝ) : ℝ := (a * t₂ + b * t₁) / (t₁ + t₂)

/-- `Kinked.zone`. -/
noncomputable def zone : ℝ := √(2 * π * ħ / (m * (t₁ + t₂) / (t₁ * t₂)))

/-- **Kinks up to `R` either side add up to the exact propagator, up to `(2/π) zone/R`** of its
size. -/
theorem kinks_error {m ħ t₁ t₂ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (h₁ : 0 < t₁) (h₂ : 0 < t₂)
    (a b : ℝ) {R : ℝ} (hR : 0 < R) :
    ‖(∫ y in (straight t₁ t₂ a b - R)..(straight t₁ t₂ a b + R), arrow m ħ t₁ t₂ a y b)
        - kernel m ħ (t₁ + t₂) a b‖
      ≤ 2 / π * (zone m ħ t₁ t₂ / R) * ‖kernel m ħ (t₁ + t₂) a b‖ := by
  set K := kernel m ħ (t₁ + t₂) a b with hK
  set z := zone m ħ t₁ t₂ with hz
  set s := straight t₁ t₂ a b with hs
  have hpi := Real.pi_pos
  have hT : 0 < t₁ + t₂ := by positivity
  have hq : 0 < 2 * π * ħ / (m * (t₁ + t₂) / (t₁ * t₂)) := by positivity
  have hz0 : 0 < z := Real.sqrt_pos.mpr hq
  have hz2 : z ^ 2 = 2 * π * ħ / (m * (t₁ + t₂) / (t₁ * t₂)) := Real.sq_sqrt hq.le
  set c := π / z ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hc' : c = m * (t₁ + t₂) / (2 * ħ * (t₁ * t₂)) := by
    rw [hc, hz2]; field_simp
  -- every arrow is the propagator times a Fresnel integrand
  have harrow : ∀ y, arrow m ħ t₁ t₂ a y b
      = K * ((1 / z : ℝ) * cexp (-(π / 4) * I)) * osc (-(c * I)) (y - s) := by
    intro y
    have hsize : √(m / (2 * π * ħ * t₁) * (m / (2 * π * ħ * t₂)))
        = √(m / (2 * π * ħ * (t₁ + t₂))) * (1 / z) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / z), ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [div_pow, one_pow, hz2]
      field_simp
    have hturn : ((m * (y - a) ^ 2 / (2 * t₁) + m * (b - y) ^ 2 / (2 * t₂)) / ħ - π / 2 : ℝ)
        = (m * (b - a) ^ 2 / (2 * (t₁ + t₂)) / ħ - π / 4) + -(π / 4) + c * (y - s) ^ 2 := by
      rw [hc', hs, straight]
      field_simp
      ring
    rw [arrow, hK, kernel, osc, hsize, hturn]
    push_cast
    rw [show (((m * (b - a) ^ 2 / (2 * (t₁ + t₂)) / ħ - π / 4) + -(π / 4) + c * (y - s) ^ 2) * I : ℂ)
        = (m * (b - a) ^ 2 / (2 * (t₁ + t₂)) / ħ - π / 4) * I + -(π / 4) * I
          + -(-(c * I)) * (y - s) ^ 2 by ring, exp_add, exp_add]
    ring
  have hi : ∀ p q : ℝ, IntervalIntegrable (osc (-(c * I))) volume p q := fun p q =>
    (continuous_osc _).intervalIntegrable p q
  have heven : (∫ u in (-R)..R, osc (-(c * I)) u) = 2 * ∫ u in (0 : ℝ)..R, osc (-(c * I)) u := by
    have h1 : (∫ u in (-R)..0, osc (-(c * I)) u) = ∫ u in (0 : ℝ)..R, osc (-(c * I)) u := by
      have h := integral_comp_neg (a := 0) (b := R) (osc (-(c * I)))
      rw [neg_zero] at h
      rw [← h]
      refine integral_congr fun u _ => ?_
      simp [osc]
    rw [← integral_add_adjacent_intervals (hi (-R) 0) (hi 0 R), h1]
    ring
  have hsum : (∫ y in (s - R)..(s + R), arrow m ħ t₁ t₂ a y b)
      = K * ((1 / z : ℝ) * cexp (-(π / 4) * I)) * (2 * ∫ u in (0 : ℝ)..R, osc (-(c * I)) u) := by
    simp_rw [harrow]
    rw [intervalIntegral.integral_const_mul, integral_comp_sub_right (fun u => osc (-(c * I)) u) s, ← heven]
    congr 2 <;> ring
  have hroot : √(π / c) = z := by
    rw [hc, div_div_cancel₀ hpi.ne', Real.sqrt_sq hz0.le]
  have hf := fresnel hc0 hR
  rw [root_eq hc0, hroot] at hf
  set J := ∫ u in (0 : ℝ)..R, osc (-(c * I)) u with hJ
  have hz' : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have hu : cexp (-(π / 4) * I) * cexp (π / 4 * I) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  have hdiff : K * ((1 / z : ℝ) * cexp (-(π / 4) * I)) * (2 * J) - K
      = K * ((2 / z : ℝ) * cexp (-(π / 4) * I)) * (J - (z : ℝ) * cexp (π / 4 * I) / 2) := by
    have hzz : 1 / (z : ℂ) * z = 1 := one_div_mul_cancel hz'
    push_cast
    linear_combination K * hu + K * cexp (-(π / 4) * I) * cexp (π / 4 * I) * hzz
  have hn : ‖cexp (-(π / 4) * I)‖ = 1 := by
    rw [show (-(π / 4) * I : ℂ) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  rw [hsum, hdiff, norm_mul, norm_mul, norm_mul, hn, norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖K‖ * (2 / z * 1) * ‖J - (z : ℝ) * cexp (π / 4 * I) / 2‖
      ≤ ‖K‖ * (2 / z * 1) * (1 / (c * R)) := by gcongr
    _ = 2 / π * (z / R) * ‖K‖ := by
        rw [hc]; field_simp

end Propagator

end QMKitChecks.Paths
