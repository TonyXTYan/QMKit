/-
Two uniform random numbers made into normal ones: `normal` in `demos/parts/table.js` and the same in the ghost images of `demos/parts/sim.js`.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Box and Muller's normal numbers

* `pair_normal` : from two numbers `u` and `v` that are spread evenly between 0 and 1, `√(-2 ln(1 - u)) cos 2πv` and the same with the sine are **two
  independent standard normal numbers**. `GhostRun` uses both.
* `one_normal` : so the first alone is a standard normal number, which is what `normal` of the table gives.

`1 - u` and not `u` stands in the logarithm, because `random()` can be 0 and never is 1.
-/

open MeasureTheory ProbabilityTheory Real Set

namespace QMKitChecks.Normal

/-- What the code makes of two uniform numbers. -/
noncomputable def draw (p : ℝ × ℝ) : ℝ × ℝ := (√(-2 * log (1 - p.1)) * cos (2 * π * p.2), √(-2 * log (1 - p.1)) * sin (2 * π * p.2))

theorem measurable_draw : Measurable draw := by unfold draw; fun_prop

/-- One whole turn of the angle, as the angle of `polarCoord` runs, from the number `v`. -/
theorem round_once (F : ℝ × ℝ → ENNReal) (r : ℝ) : ∫⁻ v in Ioo (0 : ℝ) 1, F (r * cos (2 * π * v), r * sin (2 * π * v))
    = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (1 / (2 * π)) * F (-(r * cos θ), -(r * sin θ)) := by
  have hp := pi_pos
  have im : (fun θ => (θ + π) / (2 * π)) '' Ioo (-π) π = Ioo (0 : ℝ) 1 := by
    ext v
    simp only [mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      exact ⟨div_pos (by linarith) (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨2 * π * v - π, ⟨by nlinarith, by nlinarith⟩, by field_simp; ring⟩
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun _ => 1 / (2 * π)) measurableSet_Ioo]
  · refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    rw [abs_of_pos (by positivity), show 2 * π * ((θ + π) / (2 * π)) = θ + π by field_simp, cos_add_pi, sin_add_pi]
    simp only [mul_neg]
  · intro θ _
    exact (((hasDerivAt_id θ).add_const π).div_const (2 * π)).hasDerivWithinAt
  · intro a _ b _ h
    have : 2 * π ≠ 0 := by positivity
    simp only at h
    rw [div_left_inj₀ this] at h; linarith

/-- The length `r = √(-2 ln(1 - u))` has the density `r e^{-r²/2}`. -/
theorem lengths (G : ℝ → ENNReal) : ∫⁻ u in Ioo (0 : ℝ) 1, G (√(-2 * log (1 - u))) = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * exp (-(r ^ 2 / 2))) * G r := by
  have im : (fun r : ℝ => 1 - exp (-(r ^ 2 / 2))) '' Ioi 0 = Ioo (0 : ℝ) 1 := by
    ext u
    simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have : exp (-(r ^ 2 / 2)) < 1 := by rw [exp_lt_one_iff]; have := sq_pos_of_pos hr; linarith
      exact ⟨by linarith, by linarith [exp_pos (-(r ^ 2 / 2))]⟩
    · rintro ⟨h1, h2⟩
      have hl : log (1 - u) < 0 := log_neg (by linarith) (by linarith)
      refine ⟨√(-2 * log (1 - u)), sqrt_pos.2 (by linarith), ?_⟩
      rw [sq_sqrt (by linarith), show -(-2 * log (1 - u) / 2) = log (1 - u) by ring, exp_log (by linarith)]; ring
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun r => r * exp (-(r ^ 2 / 2))) measurableSet_Ioi]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    rw [abs_of_pos (by positivity), sub_sub_cancel, log_exp, show -2 * -(r ^ 2 / 2) = r ^ 2 by ring, sqrt_sq hr.le]
  · intro r _
    have h : HasDerivAt (fun r : ℝ => 1 - exp (-(r ^ 2 / 2))) (-(exp (-(r ^ 2 / 2)) * -(2 * r / 2))) r := by
      have := (((hasDerivAt_pow 2 r).div_const 2).neg.exp).const_sub 1
      simpa using this
    exact (h.congr_deriv (by ring)).hasDerivWithinAt
  · intro a ha b hb h
    have ha : 0 < a := ha
    have hb : 0 < b := hb
    have h' : exp (-(a ^ 2 / 2)) = exp (-(b ^ 2 / 2)) := by simp only at h; linarith
    have := exp_injective h'
    exact (sq_eq_sq₀ ha.le hb.le).1 (by linarith)

/-- The density of two independent standard normal numbers goes by the distance from the middle alone. -/
theorem density_polar (r θ : ℝ) : gaussianPDF 0 1 (r * cos θ) * gaussianPDF 0 1 (r * sin θ) = ENNReal.ofReal (1 / (2 * π) * exp (-(r ^ 2 / 2))) := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal, gaussianPDFReal]
  congr 1
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_mul_mul_comm, ← exp_add, ← mul_inv, mul_self_sqrt (by positivity), one_div]
  congr 2
  nlinarith [sin_sq_add_cos_sq θ]

/-- **Two independent standard normal numbers** come out, if the two that go in are spread evenly between 0 and 1. -/
theorem pair_normal : Measure.map draw (volume.restrict (Ico 0 1 ×ˢ Ico 0 1)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hF' : Measurable fun p : ℝ × ℝ => F (-p.1, -p.2) := hF.comp (measurable_fst.neg.prodMk measurable_snd.neg)
  have dens : Measurable fun p : ℝ × ℝ => gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 := by
    exact ((measurable_gaussianPDF 0 1).comp measurable_fst).mul ((measurable_gaussianPDF 0 1).comp measurable_snd)
  -- the numbers that go in
  have left : ∫⁻ q, F q ∂Measure.map draw (volume.restrict (Ico 0 1 ×ˢ Ico 0 1))
      = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (r * exp (-(r ^ 2 / 2))) * (ENNReal.ofReal (1 / (2 * π)) * F (-(r * cos θ), -(r * sin θ))) := by
    rw [lintegral_map hF measurable_draw, Measure.volume_eq_prod, ← Measure.prod_restrict, ← restrict_Ioo_eq_restrict_Ico,
        lintegral_prod (fun p => F (draw p)) (hF.comp measurable_draw).aemeasurable]
    have h1 : ∀ u : ℝ, ∫⁻ v in Ioo (0 : ℝ) 1, F (draw (u, v)) = (fun r => ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (1 / (2 * π)) * F (-(r * cos θ), -(r * sin θ)))
        (√(-2 * log (1 - u))) :=
      fun u => round_once F (√(-2 * log (1 - u)))
    simp only [h1]
    rw [lengths fun r => ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (1 / (2 * π)) * F (-(r * cos θ), -(r * sin θ))]
    refine lintegral_congr fun r => ?_
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  -- and the two normal ones
  have right : ∫⁻ q, F q ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = ∫⁻ p : ℝ × ℝ, gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 * F (-p.1, -p.2) := by
    have g : gaussianReal 0 1 = volume.withDensity (gaussianPDF 0 1) := gaussianReal_of_var_ne_zero 0 (v := 1) one_ne_zero
    have even : ∀ x : ℝ, gaussianPDF 0 1 (-x) = gaussianPDF 0 1 x := fun x => by simp [gaussianPDF, gaussianPDFReal]
    rw [g, prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1), lintegral_withDensity_eq_lintegral_mul _ dens hF, ← Measure.volume_eq_prod]
    rw [← lintegral_neg_eq_self (μ := (volume : Measure (ℝ × ℝ))) (f := _)]
    refine lintegral_congr fun p => ?_
    change gaussianPDF 0 1 (-p.1) * gaussianPDF 0 1 (-p.2) * F (-p.1, -p.2) = _
    rw [even, even]
  rw [left, right, ← lintegral_comp_polarCoord_symm, show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from rfl, Measure.volume_eq_prod,
      ← Measure.prod_restrict, lintegral_prod]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    refine lintegral_congr fun θ => ?_
    simp only [polarCoord_symm_apply, smul_eq_mul]
    rw [density_polar, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le]
    congr 2; ring
  · refine Measurable.aemeasurable ?_
    simp only [smul_eq_mul]
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul ((dens.mul hF').comp continuous_polarCoord_symm.measurable)

/-- **`normal(random)` is a standard normal number.** -/
theorem one_normal : Measure.map (fun p : ℝ × ℝ => √(-2 * log (1 - p.1)) * cos (2 * π * p.2)) (volume.restrict (Ico 0 1 ×ˢ Ico 0 1)) = gaussianReal 0 1 := by
  have h := congrArg (Measure.map Prod.fst) pair_normal
  rw [Measure.map_map measurable_fst measurable_draw, Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

end QMKitChecks.Normal
