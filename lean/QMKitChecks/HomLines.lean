/-
Photons with other lines than a Gaussian: `LINES` in `demos/hong-ou-mandel.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# How much of a late photon is in the other

Two equal photons, one of them later by `τ`, make a dip as deep as the square of their overlap. The lab has it for a flat line of light and for the line of an atom that
decays, both as wide at half their height as a Gaussian with the spread `σ`: `W = 2√(2 ln 2)·σ`.

* `half_height` : that is the full width of the Gaussian at half its height.
* `square_right` : for a flat line of the width `W` the overlap squared is `(sin(Wτ/2)/(Wτ/2))²`.
* `decay_right` : for a photon that starts at once and fades at the rate `W` it is `e^{−W|τ|}`.
* `decay_line` : the light of such a photon has a line that is down to half its height at `W/2` on either side.
-/

namespace QMKitChecks.HomLines

open Real MeasureTheory Set

/-- `FWHM`. -/
noncomputable def fwhm : ℝ := 2 * √(2 * log 2)

/-- `LINES.square` and `LINES.decay`. -/
noncomputable def square (x : ℝ) : ℝ := if x = 0 then 1 else (sin (fwhm * x / 2) / (fwhm * x / 2)) ^ 2
@[inherit_doc square] noncomputable def decay (x : ℝ) : ℝ := exp (-fwhm * |x|)

theorem fwhm_pos : 0 < fwhm := by rw [fwhm]; have := log_pos one_lt_two; positivity

/-- **A Gaussian is at half its height there**: `e^{−(W/2σ)²/2} = 1/2`. -/
theorem half_height : exp (-(fwhm / 2) ^ 2 / 2) = 1 / 2 := by
  have h : 0 ≤ 2 * log 2 := by have := log_pos one_lt_two; positivity
  rw [fwhm, show 2 * √(2 * log 2) / 2 = √(2 * log 2) by ring, sq_sqrt h, show -(2 * log 2) / 2 = -log 2 by ring, exp_neg, exp_log (by norm_num)]
  norm_num

/-- **A flat line**: its amplitudes are `1/√W` between `−W/2` and `W/2`, and a delay turns each by `e^{iωτ}`. -/
theorem square_right {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) :
    ‖∫ ω in (-(fwhm * σ / 2))..(fwhm * σ / 2), ((1 / √(fwhm * σ) : ℝ) : ℂ) * (((1 / √(fwhm * σ) : ℝ) : ℂ) * Complex.exp (ω * τ * Complex.I))‖ ^ 2 = square (σ * τ) := by
  have hW : 0 < fwhm * σ := mul_pos fwhm_pos hσ
  set W := fwhm * σ with hWdef
  have hs : ((1 / √W : ℝ) : ℂ) * ((1 / √W : ℝ) : ℂ) = ((1 / W : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]; congr 1; rw [div_mul_div_comm, mul_self_sqrt hW.le, one_mul]
  have e : (fun ω : ℝ => ((1 / √W : ℝ) : ℂ) * (((1 / √W : ℝ) : ℂ) * Complex.exp (ω * τ * Complex.I))) = fun ω : ℝ => ((1 / W : ℝ) : ℂ) * Complex.exp (τ * Complex.I * ω) := by
    funext ω; rw [← mul_assoc, hs]; congr 2; ring
  rw [e, intervalIntegral.integral_const_mul]
  by_cases hτ : τ = 0
  · subst hτ
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const, mul_zero, square, ite_true]
    rw [show W / 2 - -(W / 2) = W by ring, Complex.real_smul, mul_one, ← Complex.ofReal_mul, one_div_mul_cancel hW.ne']; simp
  · have hc : (τ : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hτ) Complex.I_ne_zero
    have h2 : ∫ ω in (-(W / 2))..(W / 2), Complex.exp (τ * Complex.I * ω) = ((2 * sin (W * τ / 2) / τ : ℝ) : ℂ) := by
      rw [integral_exp_mul_complex hc]
      have a : (τ : ℂ) * Complex.I * ((W / 2 : ℝ) : ℂ) = ((W * τ / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have b : (τ : ℂ) * Complex.I * ((-(W / 2) : ℝ) : ℂ) = ((-(W * τ / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have ht : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
      rw [a, b, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
      rw [div_eq_iff hc]; push_cast; field_simp; ring
    rw [h2, ← Complex.ofReal_mul, Complex.norm_real, norm_eq_abs, sq_abs, square, ite_eq_right (mul_ne_zero hσ.ne' hτ),
      show fwhm * (σ * τ) / 2 = W * τ / 2 by rw [hWdef]; ring]
    congr 1; field_simp

/-- A photon that starts at 0 and fades: `√W·e^{−Wt/2}`. -/
noncomputable def fading (W t : ℝ) : ℝ := if 0 ≤ t then √W * exp (-(W / 2) * t) else 0

theorem fading_overlap {W : ℝ} (hW : 0 < W) {τ : ℝ} (hτ : 0 ≤ τ) : ∫ t, fading W t * fading W (t - τ) = exp (-(W / 2) * τ) := by
  have e : (fun t => fading W t * fading W (t - τ)) = (Ici τ).indicator fun t => W * exp (W / 2 * τ) * exp (-W * t) := by
    funext t
    by_cases h : τ ≤ t
    · rw [indicator_of_mem (mem_Ici.2 h), fading, fading, ite_eq_left (hτ.trans h), ite_eq_left (sub_nonneg.2 h)]
      rw [show √W * exp (-(W / 2) * t) * (√W * exp (-(W / 2) * (t - τ))) = √W * √W * (exp (-(W / 2) * t) * exp (-(W / 2) * (t - τ))) by ring, mul_self_sqrt hW.le,
        ← exp_add, mul_assoc, ← exp_add]
      congr 2; ring
    · rw [indicator_of_notMem (by simpa using h), fading, fading, ite_eq_right (by linarith : ¬0 ≤ t - τ), mul_zero]
  rw [e, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (by linarith) τ]
  have : exp (W / 2 * τ) * exp (-W * τ) = exp (-(W / 2) * τ) := by rw [← exp_add]; congr 1; ring
  rw [← this]; field_simp

/-- **A photon that fades**: its overlap with one that is `τ` later or earlier, squared. At `τ = 0` it says that the photon has norm 1. -/
theorem decay_right {σ : ℝ} (hσ : 0 < σ) (τ : ℝ) : (∫ t, fading (fwhm * σ) t * fading (fwhm * σ) (t - τ)) ^ 2 = decay (σ * τ) := by
  have hW : 0 < fwhm * σ := mul_pos fwhm_pos hσ
  have sq (a : ℝ) : exp (-(fwhm * σ / 2) * a) ^ 2 = exp (-fwhm * (σ * a)) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [decay, abs_mul, abs_of_pos hσ]
  rcases le_total 0 τ with h | h
  · rw [fading_overlap hW h, abs_of_nonneg h, sq]
  · have : ∫ t, fading (fwhm * σ) t * fading (fwhm * σ) (t - τ) = ∫ t, fading (fwhm * σ) t * fading (fwhm * σ) (t - -τ) := by
      rw [← integral_sub_right_eq_self (fun t => fading (fwhm * σ) t * fading (fwhm * σ) (t - τ)) (-τ)]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [sub_neg_eq_add, add_sub_cancel_right]; ring
    rw [this, fading_overlap hW (by linarith), abs_of_nonpos h, sq]

/-- **Its line**: the light at the distance `ω` from the middle, `|∫ ψ(t) e^{iωt} dt|²`, is `W/(W²/4 + ω²)`, and at `ω = ±W/2` half of what it is in the middle. So it is `W` wide at
half its height. -/
theorem decay_line {W : ℝ} (hW : 0 < W) : (∀ ω : ℝ, ‖∫ t in Ioi (0 : ℝ), ((√W : ℝ) : ℂ) * Complex.exp ((-(W / 2) + ω * Complex.I) * t)‖ ^ 2 = W / (W ^ 2 / 4 + ω ^ 2)) ∧
    W / (W ^ 2 / 4 + (W / 2) ^ 2) = W / (W ^ 2 / 4 + 0 ^ 2) / 2 := by
  constructor
  · intro ω
    have hre : (-(W / 2) + ω * Complex.I : ℂ).re < 0 := by simp; linarith
    have hz : (-(W / 2) + ω * Complex.I : ℂ) ≠ 0 := fun h => by rw [h] at hre; simp at hre
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hre]
    have n1 : ‖(-(W / 2) + ω * Complex.I : ℂ)‖ ^ 2 = W ^ 2 / 4 + ω ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [norm_mul, norm_div, norm_neg, norm_one, Complex.norm_real, norm_eq_abs, mul_pow, sq_abs, sq_sqrt hW.le, div_pow, n1, one_pow]; ring
  · field_simp; ring

end QMKitChecks.HomLines
