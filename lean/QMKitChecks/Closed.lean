/-
Three closed forms and one sum: the free packet and its transform, the box and its Fourier series, and superpositions of energy states.
-/
import QMKitChecks.Oscillator
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The packet, the box and superpositions

The formulas of `python/qmkit/packets.py`, `fourier.py` and `superpose.py`, and what they are supposed to be.

* `packet_transform` : `phi` of `free_gaussian` is the transform of `psi` at every time and for every start `x0`.
* `packet_density` : `density` is a Gaussian round `mean_x` with the width `sigma`, for every `x0`.
* `box_phi` : `phi` of `box` is the transform of `psi`, exactly at `k = 0` and for `|ka| ≥ 10⁻⁶`, and to within `10⁻²⁶ √(a/π)` in between, where the code uses a
series.
* `box_series` : `series_coeff` is the coefficient of `e^{2πinx/L}/√L` in the series on `[-L/2, L/2]`.
* `map_eq` : `psi_map` and `psi` of a superposition agree.
* `mean_energy`, `delta_energy`, `mean_x` : for a basis of orthonormal states they are the mean of `iħ ∂ₜ`, its spread, and the mean of `x`, at any time.
* `oscillator_basis` : the states of `wells.harmonic` are such a basis.
* `beat` : with two levels the density comes back after `beat_period`.

That `psi` of the packet solves the free equation is a theorem of physlib (see `docs/proofs.md`), for `x0 = 0`.
-/

open Real MeasureTheory

namespace QMKitChecks.Closed

/-- The transform to `k` of the library: `(2π)^(-1/2) ∫ ψ(x) e^{-ikx} dx`. -/
noncomputable def transform (ψ : ℝ → ℂ) (k : ℝ) : ℂ := (1 / √(2 * π) : ℝ) * ∫ x : ℝ, ψ x * Complex.exp (-Complex.I * k * x)

/-! ### The free packet -/

section packet
variable (s0 x0 k0 m hb : ℝ)

/-- `s2` in `FreeGaussian.psi`. -/
noncomputable def s2 (t : ℝ) : ℂ := s0 * s0 + Complex.I * hb * t / (2 * m)

/-- `FreeGaussian.psi`. The root of `s2` is the principal one. -/
noncomputable def packet (t x : ℝ) : ℂ := ((2 * π) ^ (-(1 / 4) : ℝ) * √s0 : ℝ) / s2 s0 m hb t ^ (1 / 2 : ℂ)
  * Complex.exp (Complex.I * k0 * (x - x0) - Complex.I * hb * k0 * k0 * t / (2 * m) - (x - x0 - hb * k0 / m * t) ^ 2 / (4 * s2 s0 m hb t))

/-- `FreeGaussian.phi`. -/
noncomputable def packetPhi (t k : ℝ) : ℂ := ((2 * s0 * s0 / π) ^ (1 / 4 : ℝ) : ℝ) * Complex.exp (-s0 * s0 * (k - k0) ^ 2 - Complex.I * k * x0 - Complex.I * hb * k * k * t / (2 * m))

/-- `FreeGaussian.sigma`. -/
noncomputable def sigma (t : ℝ) : ℝ := s0 * √(1 + hb * t / (2 * m * s0 ^ 2) * (hb * t / (2 * m * s0 ^ 2)))

/-- `FreeGaussian.mean_x`. -/
noncomputable def meanX (t : ℝ) : ℝ := x0 + hb * k0 * t / m

variable {s0 x0 k0 m hb}

lemma s2_re (t : ℝ) : (s2 s0 m hb t).re = s0 * s0 := by
  have : s2 s0 m hb t = ((s0 * s0 : ℝ) : ℂ) + ((hb * t / (2 * m) : ℝ) : ℂ) * Complex.I := by rw [s2]; push_cast; ring
  rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]

lemma s2_im (t : ℝ) : (s2 s0 m hb t).im = hb * t / (2 * m) := by
  have : s2 s0 m hb t = ((s0 * s0 : ℝ) : ℂ) + ((hb * t / (2 * m) : ℝ) : ℂ) * Complex.I := by rw [s2]; push_cast; ring
  rw [this, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]

lemma s2_ne (hs : 0 < s0) (t : ℝ) : s2 s0 m hb t ≠ 0 := fun h => by
  have := s2_re (s0 := s0) (m := m) (hb := hb) t
  rw [h] at this; simp only [Complex.zero_re] at this; nlinarith

/-- **`phi` is the transform of `psi`**, at every time and wherever the packet starts. -/
theorem packet_transform (hs : 0 < s0) (hm : 0 < m) (t k : ℝ) : transform (packet s0 x0 k0 m hb t) k = packetPhi s0 x0 k0 m hb t k := by
  have hz := s2_ne (m := m) (hb := hb) hs t
  have hre := s2_re (s0 := s0) (m := m) (hb := hb) t
  have hdef : s2 s0 m hb t = s0 * s0 + Complex.I * hb * t / (2 * m) := rfl
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set z := s2 s0 m hb t with hzd
  have hb' : (-1 / (4 * z)).re < 0 := by
    rw [neg_div, Complex.neg_re, neg_lt_zero, one_div, Complex.inv_re]
    have : (4 * z).re = 4 * (s0 * s0) := by rw [← hre]; simp
    rw [this]
    exact div_pos (by positivity) (Complex.normSq_pos.2 (by simp [hz]))
  set X : ℂ := x0 + hb * k0 / m * t with hX
  have e (x : ℝ) : packet s0 x0 k0 m hb t x * Complex.exp (-Complex.I * k * x) = ((2 * π) ^ (-(1 / 4) : ℝ) * √s0 : ℝ) / z ^ (1 / 2 : ℂ)
      * Complex.exp (-1 / (4 * z) * x ^ 2 + (Complex.I * (k0 - k) + X / (2 * z)) * x + (-Complex.I * k0 * x0 - Complex.I * hb * k0 * k0 * t / (2 * m) - X ^ 2 / (4 * z))) := by
    rw [packet, mul_assoc, ← Complex.exp_add, ← hzd]
    congr 2
    rw [hX]; field_simp; ring
  simp_rw [transform, e]
  rw [integral_const_mul, integral_cexp_quadratic hb']
  have h1 : (π / -(-1 / (4 * z)) : ℂ) ^ (1 / 2 : ℂ) = (√(4 * π) : ℝ) * z ^ (1 / 2 : ℂ) := by
    have : (π / -(-1 / (4 * z)) : ℂ) = ((4 * π : ℝ) : ℂ) * z := by push_cast; field_simp
    rw [this, Complex.mul_cpow (by
      rw [Complex.arg_ofReal_of_nonneg (by positivity), zero_add]; exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩), sqrt_eq_rpow,
          Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  have h2 : 1 / √(2 * π) * ((2 * π) ^ (-(1 / 4) : ℝ) * √s0) * √(4 * π) = (2 * s0 * s0 / π) ^ (1 / 4 : ℝ) := by
    have h4 : √(4 * π) = √2 * √(2 * π) := by rw [← sqrt_mul (by norm_num)]; ring_nf
    have hp : √(2 * π) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
    have h5 : √2 = (4 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [sqrt_eq_rpow, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
    have h6 : √s0 = (s0 * s0) ^ (1 / 4 : ℝ) := by
      rw [sqrt_eq_rpow, ← sq, ← rpow_natCast, ← rpow_mul hs.le]; norm_num
    rw [h4, h5, h6, rpow_neg (by positivity : 0 ≤ 2 * π), ← inv_rpow (by positivity : 0 ≤ 2 * π)]
    rw [show 1 / √(2 * π) * ((2 * π)⁻¹ ^ (1 / 4 : ℝ) * (s0 * s0) ^ (1 / 4 : ℝ)) * (4 ^ (1 / 4 : ℝ) * √(2 * π))
      = (2 * π)⁻¹ ^ (1 / 4 : ℝ) * (s0 * s0) ^ (1 / 4 : ℝ) * 4 ^ (1 / 4 : ℝ) by
        generalize (2 * π)⁻¹ ^ (1 / 4 : ℝ) = A; generalize (s0 * s0) ^ (1 / 4 : ℝ) = B; field_simp]
    rw [← mul_rpow (inv_nonneg.2 (by positivity)) (mul_self_nonneg s0), ← mul_rpow (mul_nonneg (inv_nonneg.2 (by positivity)) (mul_self_nonneg s0)) (by norm_num)]
    congr 1; field_simp; ring
  have hz2 : z ^ (1 / 2 : ℂ) ≠ 0 := by rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  have h3 : -Complex.I * k0 * x0 - Complex.I * hb * k0 * k0 * t / (2 * m) - X ^ 2 / (4 * z) - (Complex.I * (k0 - k) + X / (2 * z)) ^ 2 / (4 * (-1 / (4 * z)))
      = -s0 * s0 * (k - k0) ^ 2 - Complex.I * k * x0 - Complex.I * hb * k * k * t / (2 * m) := by
    have : -Complex.I * k0 * x0 - Complex.I * hb * k0 * k0 * t / (2 * m) - X ^ 2 / (4 * z) - (Complex.I * (k0 - k) + X / (2 * z)) ^ 2 / (4 * (-1 / (4 * z)))
        = -Complex.I * k0 * x0 - Complex.I * hb * k0 * k0 * t / (2 * m) + z * (Complex.I ^ 2 * (k0 - k) ^ 2) + Complex.I * (k0 - k) * X := by field_simp; ring
    rw [this, Complex.I_sq, hX, hdef]
    field_simp; ring
  rw [h1, h3, packetPhi, ← h2]
  push_cast
  field_simp

/-- **`density` is a Gaussian round `mean_x` with the spread `sigma`**, at every time and wherever the packet starts. -/
theorem packet_density (hs : 0 < s0) (hm : 0 < m) (t x : ℝ) : ‖packet s0 x0 k0 m hb t x‖ ^ 2
    = 1 / (√(2 * π) * sigma s0 m hb t) * exp (-(x - meanX x0 k0 m hb t) ^ 2 / (2 * sigma s0 m hb t ^ 2)) := by
  have hz := s2_ne (m := m) (hb := hb) hs t
  have hre := s2_re (s0 := s0) (m := m) (hb := hb) t
  have him := s2_im (s0 := s0) (m := m) (hb := hb) t
  have hτ : 0 < 1 + hb * t / (2 * m * s0 ^ 2) * (hb * t / (2 * m * s0 ^ 2)) := by linarith [mul_self_nonneg (hb * t / (2 * m * s0 ^ 2))]
  have hσ : 0 < sigma s0 m hb t := mul_pos hs (sqrt_pos.2 hτ)
  have hn : ‖s2 s0 m hb t‖ = s0 * sigma s0 m hb t := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, sigma, mul_pow, mul_pow, sq_sqrt hτ.le]
    field_simp
  have hx : (x : ℂ) - x0 - hb * k0 / m * t = ((x - meanX x0 k0 m hb t : ℝ) : ℂ) := by rw [meanX]; push_cast; ring
  rw [packet, norm_mul, norm_div, Complex.norm_exp, Complex.norm_cpow_of_ne_zero hz, hx, hn, mul_pow, div_pow]
  have e1 : (Complex.I * k0 * (x - x0) - Complex.I * hb * k0 * k0 * t / (2 * m) - ((x - meanX x0 k0 m hb t : ℝ) : ℂ) ^ 2 / (4 * s2 s0 m hb t)).re
      = -(x - meanX x0 k0 m hb t) ^ 2 / (4 * sigma s0 m hb t ^ 2) := by
    have a1 : (Complex.I * k0 * (x - x0) - Complex.I * hb * k0 * k0 * t / (2 * m) : ℂ) = ((k0 * (x - x0) - hb * k0 * k0 * t / (2 * m) : ℝ)
        : ℂ) * Complex.I := by push_cast; ring
    have a2 : (((x - meanX x0 k0 m hb t : ℝ) : ℂ) ^ 2 / (4 * s2 s0 m hb t)) = (((x - meanX x0 k0 m hb t) ^ 2 / 4 : ℝ) : ℂ) * (s2 s0 m hb t)⁻¹ := by
      push_cast; field_simp
    rw [a1, a2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_re, Complex.inv_re, hre, Complex.normSq_eq_norm_sq, hn]
    field_simp; ring
  rw [e1, ← exp_nat_mul]
  have e2 : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have e3 : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [e2, e3, mul_zero, exp_zero, div_one, Complex.norm_real, norm_of_nonneg (by positivity), mul_pow, sq_sqrt hs.le, ← rpow_natCast, ← rpow_mul (by positivity),
    ← sqrt_eq_rpow, sq_sqrt (by positivity)]
  have e4 : (2 * π) ^ (-(1 / 4) * ((2 : ℕ) : ℝ) : ℝ) = 1 / √(2 * π) := by
    rw [show (-(1 / 4) * ((2 : ℕ) : ℝ) : ℝ) = -(1 / 2) by norm_num, rpow_neg (by positivity), ← sqrt_eq_rpow, one_div]
  rw [e4]
  congr 1
  · field_simp
  · congr 1; push_cast; field_simp; ring

end packet

/-! ### The box -/

/-- `Box.psi`. -/
noncomputable def box (a x : ℝ) : ℝ := if |x| < a then 1 / √(2 * a) else 0

/-- `Box.phi`, with the series that the code uses for a small `ka`. -/
noncomputable def boxPhi (a k : ℝ) : ℝ := √(a / π) * if |k * a| < 1e-6 then 1 - k * a * (k * a) / 6 else sin (k * a) / (k * a)

/-- `Box.series_coeff`. -/
noncomputable def seriesCoeff (a : ℝ) (n : ℤ) (L : ℝ) : ℝ := √(2 * π / L) * boxPhi a (2 * π * n / L)

lemma box_cut (a : ℝ) (f : ℝ → ℂ) {b : ℝ} (ha : 0 < a) (h : a ≤ b) : ∫ x in -b..b, (box a x : ℂ) * f x = (1 / √(2 * a) : ℝ) * ∫ x in -a..a, f x := by
  have e : (fun x => (box a x : ℂ) * f x) = Set.indicator (Set.Ioo (-a) a) fun x => ((1 / √(2 * a) : ℝ) : ℂ) * f x := by
    funext x
    by_cases hx : |x| < a
    · rw [Set.indicator_of_mem (by exact abs_lt.1 hx), box, ite_eq_left hx]
    · rw [Set.indicator_of_notMem (by intro h; exact hx (abs_lt.2 h)), box, ite_eq_right hx]; simp
  rw [e, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.2 (show Set.Ioo (-a) a ⊆ Set.Ioc (-b) b from fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩), integral_const_mul,
        intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

lemma box_whole (a : ℝ) (f : ℝ → ℂ) (ha : 0 < a) : ∫ x, (box a x : ℂ) * f x = (1 / √(2 * a) : ℝ) * ∫ x in -a..a, f x := by
  have e : (fun x => (box a x : ℂ) * f x) = Set.indicator (Set.Ioo (-a) a) fun x => ((1 / √(2 * a) : ℝ) : ℂ) * f x := by
    funext x
    by_cases hx : |x| < a
    · rw [Set.indicator_of_mem (by exact abs_lt.1 hx), box, ite_eq_left hx]
    · rw [Set.indicator_of_notMem (by intro h; exact hx (abs_lt.2 h)), box, ite_eq_right hx]; simp
  rw [e, integral_indicator measurableSet_Ioo, integral_const_mul, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

lemma wave_sum (a k : ℝ) : ∫ x in -a..a, Complex.exp (-Complex.I * k * x) = ((2 * a * if k * a = 0 then 1 else sin (k * a) / (k * a) : ℝ) : ℂ) := by
  by_cases hk : k = 0
  · subst hk; simp; ring
  by_cases ha : a = 0
  · subst ha; simp
  rw [ite_eq_right (mul_ne_zero hk ha), integral_exp_mul_complex (by simp [hk])]
  have hc : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hc' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  push_cast
  rw [Complex.sin, show -Complex.I * (k : ℂ) * a = -(k * a) * Complex.I by ring, show -Complex.I * (k : ℂ) * -a = k * a * Complex.I by ring]
  generalize Complex.exp (-(k * a) * Complex.I) = p
  generalize Complex.exp (k * a * Complex.I) = q
  field_simp
  linear_combination (q - p) * Complex.I_sq

lemma box_exact {a : ℝ} (ha : 0 < a) (k : ℝ) : transform (fun x => box a x) k = ((√(a / π) * if k * a = 0 then 1 else sin (k * a) / (k * a) : ℝ) : ℂ) := by
  rw [transform, box_whole a _ ha, wave_sum, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have h : 1 / √(2 * π) * (1 / √(2 * a) * (2 * a)) = √(a / π) := by
    have h2 : 1 / √(2 * a) * (2 * a) = √(2 * a) := by
      have := mul_self_sqrt (by positivity : 0 ≤ 2 * a)
      have hp : √(2 * a) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
      field_simp; linarith
    rw [h2, one_div, ← sqrt_inv, ← sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [← h]; ring

/-- **`phi` is the transform of the box.** For `|ka| ≥ 10⁻⁶` and at `k = 0` it is exact. Below, the two terms of the series are off by less than `(ka)⁴/100`, as a
share of `√(a/π)`. -/
theorem box_phi {a : ℝ} (ha : 0 < a) (k : ℝ) : ‖(boxPhi a k : ℂ) - transform (fun x => box a x) k‖ ≤ √(a / π) * 1e-26
    ∧ (1e-6 ≤ |k * a| ∨ k = 0 → (boxPhi a k : ℂ) = transform (fun x => box a x) k) := by
  rw [box_exact ha, ← Complex.ofReal_sub, Complex.norm_real, boxPhi, ← mul_sub, norm_mul, norm_of_nonneg (sqrt_nonneg _)]
  have hz0 : k = 0 → k * a = 0 := fun h => by rw [h, zero_mul]
  generalize k * a = z at *
  have key : |z| < 1e-6 → z ≠ 0 → |1 - z * z / 6 - sin z / z| ≤ 1e-26 := fun h h0 => by
    have hb := sin_bound (h.le.trans (by norm_num))
    have hp : 0 < |z| := abs_pos.2 h0
    rw [show 1 - z * z / 6 - sin z / z = -(sin z - (z - z ^ 3 / 6)) / z by field_simp; ring, abs_div, abs_neg, div_le_iff₀ hp]
    refine hb.trans ?_
    have : |z| ^ 4 ≤ 1e-6 ^ 4 := pow_le_pow_left₀ hp.le h.le 4
    rw [pow_succ]
    nlinarith
  refine ⟨?_, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    rw [norm_eq_abs]
    by_cases h0 : z = 0
    · subst h0; norm_num
    · rw [ite_eq_right h0]
      split_ifs with h
      · exact key h h0
      · rw [sub_self, abs_zero]; norm_num
  · intro h
    congr 2
    rcases h with h | h
    · have h0 : z ≠ 0 := fun h0 => by rw [h0, abs_zero] at h; norm_num at h
      rw [ite_eq_right h.not_gt, ite_eq_right h0]
    · rw [hz0 h]; norm_num

/-- **`series_coeff` is the coefficient of the series**: the integral over one period `L`, which covers the box, of the box times `e^{-2πinx/L}/√L`. It is `√(2π/L)`
times the transform at
`2πn/L`, and as exact as `phi` there. -/
theorem box_series {a L : ℝ} (ha : 0 < a) (hL : 2 * a ≤ L) (n : ℤ) :
    ‖(seriesCoeff a n L : ℂ) - ∫ x in -(L / 2)..L / 2, (box a x : ℂ) * ((1 / √L : ℝ) * Complex.exp (-Complex.I * (2 * π * n / L : ℝ) * x))‖ ≤ √(2 * a / L) * 1e-26
    ∧ (1e-6 ≤ |2 * π * n / L * a| ∨ n = 0 →
      (seriesCoeff a n L : ℂ) = ∫ x in -(L / 2)..L / 2, (box a x : ℂ) * ((1 / √L : ℝ) * Complex.exp (-Complex.I * (2 * π * n / L : ℝ) * x))) := by
  have hL0 : 0 < L := by linarith
  have e : ∫ x in -(L / 2)..L / 2, (box a x : ℂ) * ((1 / √L : ℝ) * Complex.exp (-Complex.I * (2 * π * n / L : ℝ) * x))
      = (√(2 * π / L) : ℝ) * transform (fun x => box a x) (2 * π * n / L) := by
    rw [box_cut a _ ha (by linarith), transform, box_whole a _ ha, intervalIntegral.integral_const_mul]
    have : 1 / √L = √(2 * π / L) * (1 / √(2 * π)) := by
      rw [sqrt_div (by positivity)]
      have : √(2 * π) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
      field_simp
    rw [this]; push_cast; ring
  obtain ⟨h1, h2⟩ := box_phi ha (2 * π * n / L)
  rw [e, seriesCoeff]
  push_cast
  constructor
  · rw [← mul_sub, norm_mul, Complex.norm_real, norm_of_nonneg (sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left h1 (sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← sqrt_mul (by positivity)]
    congr 2; field_simp
  · intro h
    rw [← h2 (h.imp_right fun h => by rw [h]; simp)]

/-! ### Superpositions -/

section super
variable {N : ℕ} (φ : Fin N → ℝ → ℝ) (E : Fin N → ℝ) (hb : ℝ)

/-- The coefficients that `Superposition` keeps, divided by the root of the sum of their squares. -/
noncomputable def normalised (c : Fin N → ℂ) (i : Fin N) : ℂ := c i / (√(∑ j, ‖c j‖ ^ 2) : ℝ)

/-- `Superposition.psi`: the terms whose coefficient is 0 are left out. -/
noncomputable def psi (c : Fin N → ℂ) (t x : ℝ) : ℂ := ∑ i, if c i ≠ 0 then c i * φ i x * Complex.exp (-Complex.I * E i * t / hb) else 0

/-- One entry of `Superposition.psi_map`: a row of phases and coefficients times a column of states, both only for the coefficients that are not 0. -/
noncomputable def psiMap (c : Fin N → ℂ) (t x : ℝ) : ℂ := ∑ i ∈ Finset.univ.filter fun i => c i ≠ 0, (Complex.exp (-Complex.I * (t * E i) / hb) * c i) * φ i x

/-- `Superposition.mean_energy`. -/
noncomputable def meanEnergy (c : Fin N → ℂ) : ℝ := ∑ i, ‖c i‖ ^ 2 * E i

/-- `Superposition.delta_energy`. -/
noncomputable def deltaEnergy (c : Fin N → ℂ) : ℝ := √(max (∑ i, ‖c i‖ ^ 2 * (E i - meanEnergy E c) ^ 2) 0)

/-- `Superposition.mean_x`, with `X` for the `x_matrix` of the basis. -/
noncomputable def meanPlace (X : Fin N → Fin N → ℝ) (c : Fin N → ℂ) (t : ℝ) : ℝ :=
  (∑ i, ∑ j, if c i ≠ 0 ∧ c j ≠ 0 then (starRingEnd ℂ) (c i) * c j * X i j * Complex.exp (Complex.I * (E i - E j) * t / hb) else 0).re

/-- `Superposition.beat_period`. -/
noncomputable def beatPeriod (i j : Fin N) : ℝ := 2 * π * hb / |E i - E j|

variable {φ E hb}

/-- **`psi_map` is `psi`** at each pair of a time and a place. -/
theorem map_eq (c : Fin N → ℂ) (t x : ℝ) : psiMap φ E hb c t x = psi φ E hb c t x := by
  rw [psiMap, psi, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [show -Complex.I * (t * E i) / hb = -Complex.I * E i * t / hb by ring]; ring
  · rfl

/-- With `normalize=True` the chances add up to 1, as long as one coefficient is not 0. -/
theorem normalised_sum {c : Fin N → ℂ} (h : ∃ i, c i ≠ 0) : ∑ i, ‖normalised c i‖ ^ 2 = 1 := by
  obtain ⟨i, hi⟩ := h
  have hp : 0 < ∑ j, ‖c j‖ ^ 2 := Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ i, by positivity⟩
  simp only [normalised, norm_div, div_pow, Complex.norm_real, norm_of_nonneg (sqrt_nonneg _), sq_sqrt hp.le]
  rw [← Finset.sum_div, div_self hp.ne']

/-- A coefficient with its phase. -/
noncomputable def turned (E : Fin N → ℝ) (hb : ℝ) (c : Fin N → ℂ) (t : ℝ) (i : Fin N) : ℂ := c i * Complex.exp (-Complex.I * E i * t / hb)

lemma psi_eq (c : Fin N → ℂ) (t x : ℝ) : psi φ E hb c t x = ∑ i, turned E hb c t i * φ i x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : c i = 0
  · simp [h, turned]
  · rw [ite_eq_left h, turned]; ring

lemma phase_norm (E t hb : ℝ) : ‖Complex.exp (-Complex.I * E * t / hb)‖ = 1 := by
  rw [show -Complex.I * (E : ℂ) * t / hb = ((-(E * t / hb) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma turned_norm (c : Fin N → ℂ) (t : ℝ) (i : Fin N) : ‖turned E hb c t i‖ = ‖c i‖ := by rw [turned, norm_mul, phase_norm, mul_one]

/-- The integral of `w` between two sums over the basis, from its matrix elements. -/
lemma sums {w : ℝ → ℝ} {M : Fin N → Fin N → ℝ} (hi : ∀ i j, Integrable fun x => φ i x * w x * φ j x) (hM : ∀ i j, ∫ x, φ i x * w x * φ j x = M i j)
    (a b : Fin N → ℂ) :
    ∫ x, (starRingEnd ℂ) (∑ i, a i * φ i x) * w x * ∑ j, b j * φ j x = ∑ i, ∑ j, (starRingEnd ℂ) (a i) * b j * M i j := by
  have e (x : ℝ) : (starRingEnd ℂ) (∑ i, a i * φ i x) * w x * ∑ j, b j * φ j x = ∑ i, ∑ j, (starRingEnd ℂ) (a i) * b j * ((φ i x * w x * φ j x : ℝ) : ℂ) := by
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal]; push_cast; ring
  have hi' (i j : Fin N) : Integrable fun x => (starRingEnd ℂ) (a i) * b j * ((φ i x * w x * φ j x : ℝ) : ℂ) := (hi i j).ofReal.const_mul _
  have hs (i : Fin N) : Integrable fun x => ∑ j, (starRingEnd ℂ) (a i) * b j * ((φ i x * w x * φ j x : ℝ) : ℂ) := integrable_finsetSum _ fun j _ => hi' i j
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_finsetSum _ fun i _ => hs i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi' i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, ← hM, integral_complex_ofReal]

/-- What makes a basis good for the sums below: every state is normalised, any two are orthogonal, and the products can be integrated. -/
structure Orthonormal (φ : Fin N → ℝ → ℝ) : Prop where
  /-- The products can be integrated. -/
  int : ∀ i j, Integrable fun x => φ i x * φ j x
  /-- Normalised and orthogonal. -/
  one : ∀ i j, ∫ x, φ i x * φ j x = if i = j then 1 else 0

lemma Orthonormal.sums (h : Orthonormal φ) (a b : Fin N → ℂ) : ∫ x, (starRingEnd ℂ) (∑ i, a i * φ i x) * ∑ j, b j * φ j x = ∑ i, (starRingEnd ℂ) (a i) * b i := by
  have := Closed.sums (φ := φ) (w := fun _ => 1) (M := fun i j => if i = j then 1 else 0) (by simpa using h.int) (by simpa using h.one) a b
  simpa [apply_ite Complex.ofReal, mul_ite] using this

/-- `iħ` times the change of `psi` in time: what the Hamiltonian makes of the wave. -/
noncomputable def pushed (φ : Fin N → ℝ → ℝ) (E : Fin N → ℝ) (hb : ℝ) (c : Fin N → ℂ) (t x : ℝ) : ℂ := ∑ i, E i * turned E hb c t i * φ i x

/-- `pushed` is that: `iħ ∂ₜψ`. -/
theorem psi_moves (hh : hb ≠ 0) (c : Fin N → ℂ) (t x : ℝ) : HasDerivAt (fun t => psi φ E hb c t x) (pushed φ E hb c t x / (Complex.I * hb)) t := by
  have hc : (hb : ℂ) ≠ 0 := by exact_mod_cast hh
  simp_rw [psi_eq]
  have (i : Fin N) : HasDerivAt (fun t : ℝ => turned E hb c t i * φ i x) (E i * turned E hb c t i * φ i x / (Complex.I * hb)) t := by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    refine ((((h0.const_mul (-Complex.I * E i)).div_const (hb : ℂ)).cexp.const_mul (c i)).mul_const (φ i x : ℂ)).congr_deriv ?_
    rw [turned]
    generalize Complex.exp (-Complex.I * E i * t / hb) = p
    field_simp
    linear_combination -(E i * φ i x * c i * p) * Complex.I_sq
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => this i
  rwa [← Finset.sum_div] at h

/-- The chances stay what they are: `∫ |ψ|² dx` is their sum at any time. -/
theorem total (h : Orthonormal φ) (c : Fin N → ℂ) (t : ℝ) : ∫ x, (starRingEnd ℂ) (psi φ E hb c t x) * psi φ E hb c t x = (∑ i, ‖c i‖ ^ 2 : ℝ) := by
  simp_rw [psi_eq]
  rw [h.sums]; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul', turned_norm]

/-- **`mean_energy` is the mean of the energy**, `∫ ψ* iħ∂ₜψ dx`, at any time. -/
theorem mean_energy (h : Orthonormal φ) (c : Fin N → ℂ) (t : ℝ) : ∫ x, (starRingEnd ℂ) (psi φ E hb c t x) * pushed φ E hb c t x = meanEnergy E c := by
  simp_rw [psi_eq, pushed]
  rw [h.sums, meanEnergy]; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [← turned_norm (E := E) (hb := hb) c t i, ← Complex.conj_mul']; ring

/-- **`delta_energy` is the spread of the energy**: its square is `∫ |iħ∂ₜψ|² dx` less the square of the mean, at any time, for coefficients whose squares add up to
1. -/
theorem delta_energy (h : Orthonormal φ) {c : Fin N → ℂ} (h1 : ∑ i, ‖c i‖ ^ 2 = 1) (t : ℝ) :
    ∫ x, (starRingEnd ℂ) (pushed φ E hb c t x) * pushed φ E hb c t x = (deltaEnergy E c ^ 2 + meanEnergy E c ^ 2 : ℝ) := by
  simp_rw [pushed]
  rw [h.sums, deltaEnergy, max_eq_left (Finset.sum_nonneg fun i _ => by positivity), sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  have e : ∑ i, ‖c i‖ ^ 2 * (E i - meanEnergy E c) ^ 2 + meanEnergy E c ^ 2 = ∑ i, ‖c i‖ ^ 2 * E i ^ 2 := by
    have : ∀ i, ‖c i‖ ^ 2 * (E i - meanEnergy E c) ^ 2 = ‖c i‖ ^ 2 * E i ^ 2 - 2 * meanEnergy E c * (‖c i‖ ^ 2 * E i) + meanEnergy E c ^ 2 * ‖c i‖ ^ 2 := fun i => by ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, show ∑ i, ‖c i‖ ^ 2 * E i = meanEnergy E c from rfl]
    ring
  rw [e]; push_cast
  exact Finset.sum_congr rfl fun i _ => by rw [← turned_norm (E := E) (hb := hb) c t i, ← Complex.conj_mul', map_mul, Complex.conj_ofReal]; ring

/-- **`mean_x` is the mean of `x`** at any time, if `x_matrix` holds the matrix elements of the basis. -/
theorem mean_x {X : Fin N → Fin N → ℝ} (hi : ∀ i j, Integrable fun x => φ i x * x * φ j x) (hX : ∀ i j, ∫ x, φ i x * x * φ j x = X i j) (c : Fin N → ℂ) (t : ℝ) :
    ∫ x, (starRingEnd ℂ) (psi φ E hb c t x) * x * psi φ E hb c t x = meanPlace E hb X c t := by
  have hs (i j : Fin N) : X i j = X j i := by rw [← hX, ← hX]; congr 1 with x; ring
  simp_rw [psi_eq]
  rw [sums (w := fun x => x) hi hX, meanPlace]
  have e (i j : Fin N) : (if c i ≠ 0 ∧ c j ≠ 0 then (starRingEnd ℂ) (c i) * c j * X i j * Complex.exp (Complex.I * (E i - E j) * t / hb) else 0)
      = (starRingEnd ℂ) (turned E hb c t i) * turned E hb c t j * X i j := by
    have h : (starRingEnd ℂ) (Complex.exp (-Complex.I * E i * t / hb)) * Complex.exp (-Complex.I * E j * t / hb) = Complex.exp (Complex.I * (E i - E j) * t / hb)
        := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    split_ifs with hc
    · rw [turned, turned, map_mul, ← h]; ring
    · rw [not_and_or, not_not, not_not] at hc
      rcases hc with hc | hc <;> simp [turned, hc]
  simp_rw [e]
  symm
  rw [← Complex.conj_eq_iff_re, map_sum]
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal, hs j i]; ring

/-- **Two levels beat with `beat_period`**: if only `i` and `j` have a share, the density is the same after that time. -/
theorem beat (hh : hb ≠ 0) {i j : Fin N} (hE : E i ≠ E j) {c : Fin N → ℂ} (hc : ∀ k, k ≠ i → k ≠ j → c k = 0) (t x : ℝ) :
    ‖psi φ E hb c (t + beatPeriod E hb i j) x‖ ^ 2 = ‖psi φ E hb c t x‖ ^ 2 := by
  have hij : i ≠ j := fun h => hE (by rw [h])
  have hhc : (hb : ℂ) ≠ 0 := by exact_mod_cast hh
  have two (t : ℝ) : psi φ E hb c t x = turned E hb c t i * φ i x + turned E hb c t j * φ j x := by
    rw [psi_eq, ← Finset.sum_subset (Finset.subset_univ {i, j}), Finset.sum_pair hij]
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [turned, hc k hk.1 hk.2]
  have shift (k : Fin N) (T : ℝ) : turned E hb c (t + T) k = Complex.exp (-Complex.I * E k * T / hb) * turned E hb c t k := by
    rw [turned, turned, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  have same : Complex.exp (-Complex.I * E j * beatPeriod E hb i j / hb) = Complex.exp (-Complex.I * E i * beatPeriod E hb i j / hb) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    have hd : ((E i : ℂ) - E j) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hE
    rcases (sub_ne_zero.2 hE).lt_or_gt with h | h
    · refine ⟨-1, ?_⟩
      rw [beatPeriod, abs_of_neg h]
      have hd' : -((E i : ℂ) - E j) ≠ 0 := neg_ne_zero.2 hd
      push_cast; field_simp; ring
    · refine ⟨1, ?_⟩
      rw [beatPeriod, abs_of_pos h]
      push_cast; field_simp; ring
  rw [two, two, shift, shift, same]
  generalize hp : Complex.exp (-Complex.I * E i * beatPeriod E hb i j / hb) = p
  have h1 : ‖p‖ = 1 := by rw [← hp, phase_norm]
  rw [show p * turned E hb c t i * φ i x + p * turned E hb c t j * φ j x = p * (turned E hb c t i * φ i x + turned E hb c t j * φ j x) by ring, norm_mul, h1,
      one_mul]

/-- The states of `wells.harmonic` are such a basis, by the theorems of `Oscillator.lean`, so all of the above holds for them. -/
theorem oscillator_basis {x0 : ℝ} (h0 : 0 < x0) (N : ℕ) : Orthonormal (N := N) (fun i => Oscillator.psi x0 i)
    ∧ (∀ i j : Fin N, Integrable fun x => Oscillator.psi x0 i x * x * Oscillator.psi x0 j x)
    ∧ ∀ i j : Fin N, ∫ x, Oscillator.psi x0 i x * x * Oscillator.psi x0 j x = Oscillator.xMatrix x0 i j :=
  ⟨⟨fun i j => Oscillator.overlap_integrable h0 i j, fun i j => by rw [Oscillator.overlap h0]; simp [Fin.ext_iff]⟩,
    fun i j => Oscillator.position_integrable h0 i j, fun i j => Oscillator.position h0 i j⟩

end super

end QMKitChecks.Closed
