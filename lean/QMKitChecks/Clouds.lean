/-
The squeezed ion of `demos/parts/clock-schemes.js`: from Schrödinger's equation in the trap to what is left of the clock's fringe.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QMKitChecks.Clock

/-!
# The clouds of a squeezed ion

One ion sits squeezed in one trap. Its upper level is heavier by `E/c²`, so the cloud that belongs to it turns a little slower in the trap. `ion` of the lab
takes the overlap of the two clouds from its paper, as `(cosh² 2r · sin² x + cos² x)^(−1/4)`. Here it follows from the wave itself, with `ħ = m = ω = 1` and
`s = e^{2r}`:

* `cloud_moves` : `cloud`, a Gaussian whose width and phase turn with the time, solves `i ∂ψ/∂t = −½ ∂²ψ/∂y² + ½ y² ψ`. At the time 0 it is the ground state
  squeezed by `e^{−r}`.
* `cloud_whole` : it holds the whole chance 1 at all times.
* `clouds_overlap` : **the overlap of the cloud that has turned by one angle with the same that has turned by another is the lab's formula**, with `x` the
  difference of the two angles.
* `slower` : a level that is heavier by the share `ε` turns by `ε/2` less for each radian, up to `ε²`. This is the 2 in `turns = hertz * quantum / 2`.
* `ion_angle` : so the lab's `x = 2π · turns · t` is the angle between its two clouds after `t` seconds.

To the first order in `ε`, the heavier level also wants a cloud that is narrower by the share `ε/4`. That does not grow with the time and is some `10⁻¹⁰`
here, and the lab leaves it out, as does this file. A phase that both levels share is left out too: it moves the fringe and does not weaken it.
-/

namespace QMKitChecks.Clock

open Complex MeasureTheory
open scoped ComplexConjugate

/-- `cos t + i s sin t`, whose size is how wide the cloud is, in widths of the one at the start. -/
noncomputable def wide (r t : ℝ) : ℂ := Real.cos t + I * Real.exp (2 * r) * Real.sin t

/-- The complex steepness `a` of the Gaussian: `s` at the start, and `1/s` a quarter turn on. -/
noncomputable def steep (r t : ℝ) : ℂ := (Real.exp (2 * r) * Real.cos t + I * Real.sin t) / wide r t

/-- The factor in front, `(s/π)^{1/4} e^{−(i/2) ∫ a}`. -/
noncomputable def front (r t : ℝ) : ℂ := ((Real.exp (2 * r) / Real.pi) ^ (1 / 4 : ℝ) : ℝ) * cexp (-(I / 2) * ∫ u in (0 : ℝ)..t, steep r u)

/-- The wave of the ion, squeezed by `r`, when it has turned in the trap by the angle `t`. -/
noncomputable def cloud (r t y : ℝ) : ℂ := front r t * cexp (-(steep r t * y ^ 2 / 2))

/-- Its slope along `y`. -/
noncomputable def cloudSlope (r t y : ℝ) : ℂ := -(steep r t * y) * cloud r t y

/-- And how it bends. -/
noncomputable def cloudBend (r t y : ℝ) : ℂ := ((steep r t * y) ^ 2 - steep r t) * cloud r t y

theorem cloud_start (r y : ℝ) : cloud r 0 y = ((Real.exp (2 * r) / Real.pi) ^ (1 / 4 : ℝ) * Real.exp (-(Real.exp (2 * r) * y ^ 2 / 2)) : ℝ) := by
  simp [cloud, front, steep, wide]

theorem wide_ne (r t : ℝ) : wide r t ≠ 0 := fun h => by
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp only [wide, add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_re, zero_im] at h1 h2
  have hs := Real.exp_pos (2 * r)
  have h3 : Real.sin t = 0 := by
    have : Real.exp (2 * r) * Real.sin t = 0 := by linarith
    simpa [hs.ne'] using this
  have := Real.sin_sq_add_cos_sq t
  rw [h3] at this
  nlinarith

theorem hasDerivAt_wide (r t : ℝ) : HasDerivAt (wide r) (I * (Real.exp (2 * r) * Real.cos t + I * Real.sin t)) t := by
  have h := (Real.hasDerivAt_cos t).ofReal_comp.add ((Real.hasDerivAt_sin t).ofReal_comp.const_mul (I * Real.exp (2 * r)))
  refine h.congr_deriv ?_
  push_cast
  linear_combination (-(Complex.sin t)) * I_mul_I

theorem hasDerivAt_steep (r t : ℝ) : HasDerivAt (steep r) (I * (1 - steep r t ^ 2)) t := by
  have h1 := ((Real.hasDerivAt_cos t).ofReal_comp.const_mul (Real.exp (2 * r) : ℂ)).add ((Real.hasDerivAt_sin t).ofReal_comp.const_mul I)
  have h := h1.div (hasDerivAt_wide r t) (wide_ne r t)
  refine h.congr_deriv ?_
  have hw := wide_ne r t
  have e : (Real.exp (2 * r) : ℂ) * ((-Real.sin t : ℝ) : ℂ) + I * (Real.cos t : ℂ) = I * wide r t := by
    rw [wide]; push_cast; linear_combination (-(cexp (2 * r) * Complex.sin t)) * I_mul_I
  rw [e, steep]
  simp only [Pi.add_apply]
  field_simp

theorem continuous_steep (r : ℝ) : Continuous (steep r) := continuous_iff_continuousAt.2 fun t => (hasDerivAt_steep r t).continuousAt

theorem hasDerivAt_front (r t : ℝ) : HasDerivAt (front r) (-(I / 2) * steep r t * front r t) t := by
  have h := (intervalIntegral.integral_hasDerivAt_right ((continuous_steep r).intervalIntegrable 0 t)
    ((continuous_steep r).stronglyMeasurableAtFilter _ _) (continuous_steep r).continuousAt).const_mul (-(I / 2))
  refine (h.cexp.const_mul (((Real.exp (2 * r) / Real.pi) ^ (1 / 4 : ℝ) : ℝ) : ℂ)).congr_deriv ?_
  rw [front]; ring

/-- `cloudSlope` is `∂ψ/∂y`. -/
theorem hasDerivAt_cloud_y (r t y : ℝ) : HasDerivAt (cloud r t) (cloudSlope r t y) y := by
  have h : HasDerivAt (fun z : ℂ => cexp (-(steep r t * z ^ 2 / 2))) (-(steep r t * y) * cexp (-(steep r t * y ^ 2 / 2))) (y : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ => -(steep r t * z ^ 2 / 2)) (-(steep r t * y)) (y : ℂ) :=
      HasDerivAt.congr_deriv ((((hasDerivAt_id (y : ℂ)).pow 2).const_mul (steep r t)).div_const 2).neg (by simp; ring)
    exact h1.cexp.congr_deriv (by ring)
  refine (h.comp_ofReal.const_mul (front r t)).congr_deriv ?_
  rw [cloudSlope, cloud]; ring

/-- `cloudBend` is `∂²ψ/∂y²`. -/
theorem hasDerivAt_cloudSlope_y (r t y : ℝ) : HasDerivAt (cloudSlope r t) (cloudBend r t y) y := by
  have h1 : HasDerivAt (fun x : ℝ => -(steep r t * (x : ℂ))) (-(steep r t)) y := by
    simpa using ((hasDerivAt_id (y : ℂ)).const_mul (steep r t)).neg.comp_ofReal
  refine (h1.mul (hasDerivAt_cloud_y r t y)).congr_deriv ?_
  rw [cloudBend, cloudSlope]; ring

/-- **The cloud solves Schrödinger's equation in the trap**, `i ∂ψ/∂t = −½ ∂²ψ/∂y² + ½ y² ψ`. -/
theorem cloud_moves (r t y : ℝ) : HasDerivAt (fun u => cloud r u y) (-I * (-(1 / 2) * cloudBend r t y + 1 / 2 * y ^ 2 * cloud r t y)) t := by
  have h1 : HasDerivAt (fun u => cexp (-(steep r u * (y : ℂ) ^ 2 / 2))) (-(I * (1 - steep r t ^ 2) * y ^ 2 / 2) * cexp (-(steep r t * y ^ 2 / 2))) t := by
    have h2 : HasDerivAt (fun u => -(steep r u * (y : ℂ) ^ 2 / 2)) (-(I * (1 - steep r t ^ 2) * y ^ 2 / 2)) t :=
      (((hasDerivAt_steep r t).mul_const ((y : ℂ) ^ 2)).div_const 2).neg
    exact h2.cexp.congr_deriv (by ring)
  refine ((hasDerivAt_front r t).mul h1).congr_deriv ?_
  rw [cloudBend, cloud]
  ring

/-! ### Two clouds -/

/-- The square of the factor in front goes down as the cloud gets wide. -/
theorem front_sq (r t : ℝ) : front r t ^ 2 * wide r t = ((Real.exp (2 * r) / Real.pi) ^ (1 / 2 : ℝ) : ℝ) := by
  have h : ∀ u, HasDerivAt (fun u => front r u ^ 2 * wide r u) 0 u := fun u => by
    refine (((hasDerivAt_front r u).pow 2).mul (hasDerivAt_wide r u)).congr_deriv ?_
    have hw := wide_ne r u
    have e : steep r u * wide r u = Real.exp (2 * r) * Real.cos u + I * Real.sin u := by rw [steep, div_mul_cancel₀ _ hw]
    rw [← e]
    simp only [Pi.pow_apply]
    ring
  have h0 := is_const_of_deriv_eq_zero (fun u => (h u).differentiableAt) (fun u => (h u).deriv) t 0
  rw [h0]
  have : front r 0 = ((Real.exp (2 * r) / Real.pi) ^ (1 / 4 : ℝ) : ℝ) := by simp [front]
  rw [this, show wide r 0 = 1 by simp [wide], mul_one, ← ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem norm_front (r t : ℝ) : ‖front r t‖ ^ 4 * ‖wide r t‖ ^ 2 = Real.exp (2 * r) / Real.pi := by
  have h := congrArg (‖·‖ ^ 2) (front_sq r t)
  simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs, sq_abs, mul_pow] at h
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by have := Real.pi_pos; positivity)] at h
  rw [← h]; ring

theorem steep_re (r t : ℝ) : 0 < (steep r t).re := by
  have hw : 0 < normSq (wide r t) := normSq_pos.2 (wide_ne r t)
  have hs := Real.exp_pos (2 * r)
  have : (steep r t).re = Real.exp (2 * r) / normSq (wide r t) := by
    rw [steep, div_re, ← add_div]
    congr 1
    simp only [wide, add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    linear_combination Real.exp (2 * r) * Real.sin_sq_add_cos_sq t
  rw [this]; positivity

/-- The two steepnesses together, in which only the difference of the two angles is left. -/
theorem steep_add (r t u : ℝ) : (conj (steep r t) + steep r u) * (conj (wide r t) * wide r u)
    = 2 * Real.exp (2 * r) * (Real.cos (u - t) + I * Real.cosh (2 * r) * Real.sin (u - t)) := by
  have h1 := wide_ne r u
  have h2 : conj (wide r t) ≠ 0 := (map_ne_zero _).2 (wide_ne r t)
  have e : conj (steep r t) = (Real.exp (2 * r) * Real.cos t - I * Real.sin t) / conj (wide r t) := by
    rw [steep, map_div₀]; simp only [map_add, map_mul, conj_ofReal, conj_I]; ring
  have ew : conj (wide r t) = Real.cos t - I * Real.exp (2 * r) * Real.sin t := by
    simp only [wide, map_add, map_mul, conj_ofReal, conj_I]; ring
  have hc : (2 : ℂ) * Real.exp (2 * r) * Real.cosh (2 * r) = Real.exp (2 * r) ^ 2 + 1 := by
    have : 2 * Real.exp (2 * r) * Real.cosh (2 * r) = Real.exp (2 * r) ^ 2 + 1 := by
      have h := Real.exp_add (2 * r) (-(2 * r))
      rw [add_neg_cancel, Real.exp_zero] at h
      rw [Real.cosh_eq]; linear_combination -h
    exact_mod_cast this
  have e1 : (conj (steep r t) + steep r u) * (conj (wide r t) * wide r u)
      = (Real.exp (2 * r) * Real.cos t - I * Real.sin t) * wide r u + (Real.exp (2 * r) * Real.cos u + I * Real.sin u) * conj (wide r t) := by
    rw [e, steep]; field_simp
  rw [e1, ew, wide, Real.cos_sub, Real.sin_sub]
  push_cast at hc ⊢
  linear_combination (-2 * cexp (2 * r) * Complex.sin t * Complex.sin u) * I_mul_I - I * (Complex.sin u * Complex.cos t - Complex.cos u * Complex.sin t) * hc

/-- The product of two clouds is one Gaussian. -/
theorem cloud_mul (r t u y : ℝ) : conj (cloud r t y) * cloud r u y = conj (front r t) * front r u * cexp (-((conj (steep r t) + steep r u) / 2) * y ^ 2) := by
  rw [cloud, cloud, map_mul, ← exp_conj]
  simp only [map_neg, map_div₀, map_mul, map_pow, conj_ofReal, map_ofNat]
  rw [show conj (front r t) * cexp (-(conj (steep r t) * y ^ 2 / 2)) * (front r u * cexp (-(steep r u * y ^ 2 / 2)))
    = conj (front r t) * front r u * (cexp (-(conj (steep r t) * y ^ 2 / 2)) * cexp (-(steep r u * y ^ 2 / 2))) by ring, ← Complex.exp_add]
  congr 2; ring

/-- **What two clouds have in common**: one that has turned in the trap by the angle `t` and one that has turned by `u` overlap by the lab's formula with `x =
u − t`. The lab's two levels start with the same cloud, and theirs is the angle by which one has turned more than the other. -/
theorem clouds_overlap (r t u : ℝ) : ‖∫ y, conj (cloud r t y) * cloud r u y‖ = spread r (u - t) ^ (-(1 / 4) : ℝ) := by
  simp only [cloud_mul]
  have hb : 0 < ((conj (steep r t) + steep r u) / 2).re := by
    have h1 := steep_re r t
    have h2 := steep_re r u
    have : ((conj (steep r t) + steep r u) / 2).re = ((steep r t).re + (steep r u).re) / 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re, add_re, conj_re]
    rw [this]; linarith
  rw [integral_const_mul, integral_gaussian_complex hb]
  set A := conj (steep r t) + steep r u with hA
  have hs := Real.exp_pos (2 * r)
  have hpi := Real.pi_pos
  -- the square of its size
  have key : ‖conj (front r t) * front r u * (Real.pi / (A / 2)) ^ (1 / 2 : ℂ)‖ ^ 4 = (spread r (u - t))⁻¹ := by
    have e1 : ((Real.pi / (A / 2)) ^ (1 / 2 : ℂ)) ^ 2 = Real.pi / (A / 2) := by
      rw [← cpow_nat_mul]; norm_num
    have n1 := norm_front r t
    have n2 := norm_front r u
    have n3 : ‖A‖ ^ 2 * (‖wide r t‖ ^ 2 * ‖wide r u‖ ^ 2) = (2 * Real.exp (2 * r)) ^ 2 * spread r (u - t) := by
      have := congrArg (‖·‖ ^ 2) (steep_add r t u)
      rw [← hA, norm_mul, norm_mul, norm_conj, norm_mul] at this
      have e3 : ‖(Real.cos (u - t) + I * Real.cosh (2 * r) * Real.sin (u - t) : ℂ)‖ ^ 2 = spread r (u - t) := by
        rw [← normSq_eq_norm_sq, normSq_apply, spread]
        simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
        ring
      rw [mul_pow, mul_pow, mul_pow, e3] at this
      rw [this]
      congr 2
      rw [← ofReal_ofNat, ← ofReal_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    have n4 : ‖(Real.pi / (A / 2)) ^ (1 / 2 : ℂ)‖ ^ 4 = (Real.pi * 2) ^ 2 / ‖A‖ ^ 2 := by
      have := congrArg (‖·‖ ^ 2) e1
      simp only [norm_pow, norm_div, norm_real, Real.norm_of_nonneg hpi.le] at this
      rw [show ‖(2 : ℂ)‖ = 2 by norm_num] at this
      calc _ = (‖(Real.pi / (A / 2)) ^ (1 / 2 : ℂ)‖ ^ 2) ^ 2 := by ring
        _ = _ := by rw [this]; field_simp
    have hA0 : 0 < ‖A‖ := norm_pos_iff.2 fun h => by rw [h] at hb; simp at hb
    have hwt : 0 < ‖wide r t‖ := norm_pos_iff.2 (wide_ne r t)
    have hwu : 0 < ‖wide r u‖ := norm_pos_iff.2 (wide_ne r u)
    have hsp : 0 < spread r (u - t) := by linarith [spread_ge_one r (u - t)]
    rw [norm_mul, norm_mul, norm_conj, mul_pow, mul_pow, n4]
    have m1 : ‖front r t‖ ^ 4 = Real.exp (2 * r) / Real.pi / ‖wide r t‖ ^ 2 := by rw [← n1]; field_simp
    have m2 : ‖front r u‖ ^ 4 = Real.exp (2 * r) / Real.pi / ‖wide r u‖ ^ 2 := by rw [← n2]; field_simp
    have m3 : spread r (u - t) = ‖A‖ ^ 2 * (‖wide r t‖ ^ 2 * ‖wide r u‖ ^ 2) / (2 * Real.exp (2 * r)) ^ 2 := by rw [n3]; field_simp
    rw [m1, m2, m3]
    field_simp
  have hn := norm_nonneg (conj (front r t) * front r u * (Real.pi / (A / 2)) ^ (1 / 2 : ℂ))
  have : ((‖conj (front r t) * front r u * (Real.pi / (A / 2)) ^ (1 / 2 : ℂ)‖ ^ 4) ^ (1 / 4 : ℝ) : ℝ)
      = ‖conj (front r t) * front r u * (Real.pi / (A / 2)) ^ (1 / 2 : ℂ)‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn]; norm_num
  rw [← this, key, Real.inv_rpow (by linarith [spread_ge_one r (u - t)]), ← Real.rpow_neg (by linarith [spread_ge_one r (u - t)])]

/-- The cloud holds the whole chance at all times. -/
theorem cloud_whole (r t : ℝ) : ∫ y, normSq (cloud r t y) = 1 := by
  have h := clouds_overlap r t t
  have e : ∀ y, conj (cloud r t y) * cloud r t y = ((normSq (cloud r t y) : ℝ) : ℂ) := fun y => by rw [mul_comm, mul_conj]
  simp only [e, sub_self] at h
  have hr : ∫ y, ((normSq (cloud r t y) : ℝ) : ℂ) = ((∫ y, normSq (cloud r t y) : ℝ) : ℂ) := integral_ofReal
  rw [hr, norm_real, Real.norm_of_nonneg (integral_nonneg fun y => normSq_nonneg _)] at h
  rw [h]; simp [spread]

/-! ### How far apart the two clouds are -/

/-- A spring holds a mass that is heavier by the share `ε` with a frequency lower by `1/√(1 + ε)`. That is slower by `ε/2`, up to `ε²`. -/
theorem slower {ε : ℝ} (h : 0 ≤ ε) : |(1 - 1 / √(1 + ε)) - ε / 2| ≤ 3 / 8 * ε ^ 2 := by
  have h1 : 1 ≤ √(1 + ε) := Real.one_le_sqrt.2 (by linarith)
  have h2 : √(1 + ε) ^ 2 = 1 + ε := Real.sq_sqrt (by linarith)
  set q := √(1 + ε) with hq
  have e : ε = q ^ 2 - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hi : 1 / q * q = 1 := by field_simp
  rw [abs_le]
  constructor
  · rw [← sub_nonneg]
    have : 1 - 1 / q - ε / 2 - -(3 / 8 * ε ^ 2) = (q - 1) ^ 3 * (3 * q ^ 2 + 9 * q + 8) / (8 * q) := by rw [e]; field_simp; ring
    rw [this]; have := sub_nonneg.2 h1; positivity
  · have : 1 - 1 / q - ε / 2 = -((q - 1) ^ 2 * (q + 2) / (2 * q)) := by rw [e]; field_simp; ring
    rw [this]
    have h3 : 0 ≤ (q - 1) ^ 2 * (q + 2) / (2 * q) := by positivity
    nlinarith [sq_nonneg ε]

/-- **The lab's `x`.** With the clock's frequency `f`, the trap's `ν`, both in turns a second, and the ion's mass `M`, the upper level is heavier by the share
`ε = h f / (M c²)`. Then `2π · turns · t` with `turns = f · (h ν / (M c²)) / 2` is `ε/2` of the angle `2π ν t` by which the ion turns in the trap, and by
`slower` that is how far one cloud is behind the other. -/
theorem ion_angle (h f ν M c t : ℝ) : 2 * Real.pi * (f * (h * ν / (M * c ^ 2)) / 2) * t = h * f / (M * c ^ 2) / 2 * (2 * Real.pi * ν * t) := by
  ring

end QMKitChecks.Clock
