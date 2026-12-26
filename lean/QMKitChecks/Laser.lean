/-
The laser lab, `demos/parts/laser.js`: the facet of a chip with a mirror outside as one mirror, how the modes follow it, a beam that comes back turned, the grating, where the light in a
pumped crystal settles, two mirrors that keep a beam between them, what rings after switching on, and the two amplifiers.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A laser made of parts

**Chip and mirror.** `front r z = (r + z)/(1 + r z)` is a facet with the amplitude `r` and light `z = r_x e^{iθ}` that comes back to it from outside.

* `front_sq`, `front_lt_one`, `front_best`, `front_alone` : its reflectivity, that it stays below 1, the most it can be, and that without anything outside it is the facet.
* `leaves_all` : what is not reflected is what gets out, so the code's `passes` is 1 for an outside that loses nothing.
* `front_slope` : `D = z (1 − r²)/((r + z)(1 + r z))` of `compound` is `d ln front / d ln z`.
* `phase_slope` : the phase of a round trip grows `grows` times as fast with the frequency as in the chip alone.
* `follows` : so the light follows the chip's own modes by only `1/grows` of what they move.
* `share_front` : how the light divides between the two ends.
* `starts_at` : `starts` is the current at which the gain is as large as what lasing takes.

**What comes back.** `tilted_right` : a Gaussian beam that is turned by `α` has `exp(−(π w α/λ)²)` of itself in the old beam. `littrow_right`, `grating_turns`, `grating_width`: the grating.

**A pumped crystal.** `evenly_right`, `shared_dark`; `net_falls` : the gain falls as the light grows, wherever there is any, also in a crystal that takes some of its own light.
`settles_once` : so above threshold there is exactly one strength of the light at which gain and loss are equal, and it is where the halving of the code goes. `threshold_right` : `needs` is that threshold.

**Two mirrors.** `round_trip`, `stable_iff` : a beam stays if `0 < g₁g₂ < 1`. `beam_returns` : the beam of `cavityMode` comes back as it was. `axis_right`, `axis_only` : `wander`.

**Switched on.** `rests`, `rings` : the light rests at `r − 1`, and small swings about it have the frequency and the damping of `swings`. `starts_to_grow` : from darkness it grows only if `r > 1`.

**Amplifiers.** `taper_below`, `taper_more`; `gain_by_mean` : the gain of a fibre depends only on the mean share of excited ions; `fibre_once` : the balance of photons has exactly one solution.
-/

namespace QMKitChecks.Laser

open Complex Set MeasureTheory
open scoped Real Interval

/-! ## A facet with a mirror outside -/

/-- A facet of the amplitude `r`, with light that comes back from outside with `z` for every 1 that got there. -/
noncomputable def front (r : ℝ) (z : ℂ) : ℂ := (r + z) / (1 + r * z)

theorem size_sum (r : ℝ) (z : ℂ) : normSq (r + z) = r ^ 2 + 2 * r * z.re + normSq z := by
  simp only [normSq_apply, add_re, add_im, ofReal_re, ofReal_im]; ring

theorem size_den (r : ℝ) (z : ℂ) : normSq (1 + r * z) = 1 + 2 * r * z.re + r ^ 2 * normSq z := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, one_re, one_im, ofReal_re, ofReal_im]; ring

/-- What is lost on the way, before it is divided by the size of `1 + r z`. -/
theorem size_gap (r : ℝ) (z : ℂ) : normSq (1 + r * z) - normSq (r + z) = (1 - r ^ 2) * (1 - normSq z) := by
  rw [size_sum, size_den]; ring

theorem front_sq (r : ℝ) (z : ℂ) :
    normSq (front r z) = (r ^ 2 + 2 * r * z.re + normSq z) / (1 + 2 * r * z.re + r ^ 2 * normSq z) := by
  rw [front, normSq_div, size_sum, size_den]

theorem front_alone (r : ℝ) : front r 0 = r := by simp [front]

theorem den_pos {r : ℝ} {z : ℂ} (h0 : 0 ≤ r) (h1 : r < 1) (hz : normSq z ≤ 1) : 0 < normSq (1 + r * z) := by
  rw [normSq_pos]
  intro h
  have h2 : normSq (r * z) = 1 := by
    rw [show (r * z : ℂ) = -1 by linear_combination h]; simp
  rw [normSq_mul, normSq_ofReal] at h2
  nlinarith [normSq_nonneg z]

theorem front_lt_one {r : ℝ} {z : ℂ} (h0 : 0 ≤ r) (h1 : r < 1) (hz : normSq z < 1) : normSq (front r z) < 1 := by
  rw [front, normSq_div, div_lt_one (den_pos h0 h1 hz.le)]
  have := size_gap r z
  nlinarith [mul_pos (show 0 < 1 - r ^ 2 by nlinarith) (sub_pos.2 hz)]

/-- The best phase is the one at which both are in step. The curve "what lasing takes" of the lab is drawn with this value. -/
theorem front_best {r : ℝ} {z : ℂ} (h0 : 0 ≤ r) (h1 : r < 1) (hz : ‖z‖ < 1) :
    ‖front r z‖ ≤ (r + ‖z‖) / (1 + r * ‖z‖) ∧ front r (‖z‖ : ℂ) = ((r + ‖z‖) / (1 + r * ‖z‖) : ℝ) := by
  refine ⟨?_, by simp [front]⟩
  have n := norm_nonneg z
  have hs : normSq z = ‖z‖ ^ 2 := normSq_eq_norm_sq z
  have hd := den_pos h0 h1 (by rw [hs]; nlinarith : normSq z ≤ 1)
  apply le_of_sq_le_sq _ (by positivity)
  rw [← normSq_eq_norm_sq, front, normSq_div, div_pow, div_le_div_iff₀ hd (by positivity), size_sum, size_den, hs]
  have hre : z.re ≤ ‖z‖ := re_le_norm z
  have key : 0 ≤ (1 - r ^ 2) * (1 - ‖z‖ ^ 2) * (2 * r * (‖z‖ - z.re)) := by
    have : 0 ≤ 1 - r ^ 2 := by nlinarith
    have : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith
    have : 0 ≤ ‖z‖ - z.re := by linarith
    positivity
  nlinarith [key]

/-- What gets out if the outside sends `|z|²` back and lets the rest go: all that the facet does not reflect. -/
theorem leaves_all {r : ℝ} {z : ℂ} (h0 : 0 ≤ r) (h1 : r < 1) (hz : normSq z ≤ 1) :
    (1 - r ^ 2) * (1 - normSq z) / normSq (1 + r * z) = 1 - normSq (front r z) := by
  have hd := (den_pos h0 h1 hz).ne'
  rw [front, normSq_div, eq_sub_iff_add_eq, ← add_div, ← size_gap, div_eq_one_iff_eq hd]; ring

/-- `D` of `compound`. -/
noncomputable def pull (r : ℝ) (z : ℂ) : ℂ := z * (1 - r ^ 2) / ((r + z) * (1 + r * z))

theorem front_slope {r : ℝ} {z : ℝ → ℂ} {l : ℂ} {t : ℝ} (hz : HasDerivAt z (z t * l) t) (hd : 1 + r * z t ≠ 0) (hn : (r : ℂ) + z t ≠ 0) :
    HasDerivAt (fun s => front r (z s)) (front r (z t) * (pull r (z t) * l)) t := by
  have h : HasDerivAt (fun s => (r + z s) / (1 + r * z s)) _ t := (hz.const_add (r : ℂ)).div ((hz.const_mul (r : ℂ)).const_add 1) hd
  refine h.congr_deriv ?_
  rw [front, pull]
  field_simp
  ring

/-- The phase of a round trip through the chip and the outside, as a function of the frequency `ν`: `w` is the time that light takes to and fro in the chip, `home` one of the chip's own modes, and `α` Henry's factor.
The code writes `−α (g − g₀) L` for the last part, which is `α ln|front|` but for a constant. -/
noncomputable def phase (r w home α c : ℝ) (z : ℝ → ℂ) (ν : ℝ) : ℝ :=
  2 * π * (ν - home) * w + (log (front r (z ν))).im + α * (log (front r (z ν))).re + c

/-- `T` is the time to and fro outside, and `s = d ln r_x/dν`. The bracket is `grows` in the code, with `re` and `im` the two parts of `D`. -/
theorem phase_slope {r w home α c T s ν : ℝ} {z : ℝ → ℂ} (hw : w ≠ 0) (hz : HasDerivAt z (z ν * (s + 2 * π * T * I)) ν) (hd : 1 + r * z ν ≠ 0)
    (hf : front r (z ν) ∈ slitPlane) :
    HasDerivAt (phase r w home α c z)
      (2 * π * w * (1 + (T * ((pull r (z ν)).re - α * (pull r (z ν)).im) + s / (2 * π) * ((pull r (z ν)).im + α * (pull r (z ν)).re)) / w)) ν := by
  have hn : (r : ℂ) + z ν ≠ 0 := by
    intro h; rw [front, h, zero_div] at hf; exact slitPlane_ne_zero hf rfl
  have hne := slitPlane_ne_zero hf
  have hl : HasDerivAt (fun t => log (front r (z t))) (pull r (z ν) * (s + 2 * π * T * I)) ν := by
    convert (front_slope hz hd hn).clog_real hf using 1
    field_simp
  have hre : HasDerivAt (fun t => (log (front r (z t))).re) (pull r (z ν) * (s + 2 * π * T * I)).re ν := by
    exact reCLM.hasFDerivAt.comp_hasDerivAt ν hl
  have him : HasDerivAt (fun t => (log (front r (z t))).im) (pull r (z ν) * (s + 2 * π * T * I)).im ν := by
    exact imCLM.hasFDerivAt.comp_hasDerivAt ν hl
  have h0 : HasDerivAt (fun t : ℝ => 2 * π * (t - home) * w) (2 * π * w) ν := by
    exact ((((hasDerivAt_id ν).sub_const home).const_mul (2 * π)).mul_const w).congr_deriv (by ring)
  have h := ((h0.add him).add (hre.const_mul α)).add_const c
  refine h.congr_deriv ?_
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  field_simp
  ring

/-- If the chip's own mode moves from `h` on, the light keeps the phase `0` by moving `1/F` as far, where `F = 1 + p/2πw` and `p` is the slope of everything else in the phase. -/
theorem follows {w p v h c : ℝ} {ν rest : ℝ → ℝ} (hw : w ≠ 0) (hν : HasDerivAt ν v h) (hr : HasDerivAt rest p (ν h))
    (keep : ∀ x, 2 * π * (ν x - x) * w + rest (ν x) = c) (hF : 1 + p / (2 * π * w) ≠ 0) : v = 1 / (1 + p / (2 * π * w)) := by
  have h1 : HasDerivAt (fun x => 2 * π * (ν x - x) * w + rest (ν x)) (2 * π * (v - 1) * w + p * v) h :=
    (((hν.sub (hasDerivAt_id h)).const_mul (2 * π)).mul_const w).add (hr.comp h hν)
  have h2 : 2 * π * (v - 1) * w + p * v = 0 := by
    rw [show (fun x => 2 * π * (ν x - x) * w + rest (ν x)) = fun _ => c from funext keep] at h1
    exact h1.unique (hasDerivAt_const h c)
  rw [eq_div_iff hF]
  have := Real.pi_ne_zero
  field_simp
  linear_combination h2

/-- Light that comes to the front as `A` is reflected there as `ρ² A`, grows by `G` on its way to the back, whose amplitude is `l`, and by `G` again. It keeps its strength if `G = 1/(l ρ)`.
Then the front lets out this share of all that leaves. -/
theorem share_front {A G l ρ : ℝ} (hA : 0 < A) (hG : 0 < G) (hl : 0 < l) (l1 : l < 1) (hρ : 0 < ρ) (ρ1 : ρ < 1) (keep : A * ρ ^ 2 * G * l ^ 2 * G = A) :
    G = 1 / (l * ρ) ∧ (1 - ρ ^ 2) * A / ((1 - ρ ^ 2) * A + (1 - l ^ 2) * (A * ρ ^ 2 * G)) = (1 - ρ ^ 2) * l / ((1 - ρ ^ 2) * l + (1 - l ^ 2) * ρ) := by
  have h1 : (G * (l * ρ)) ^ 2 = 1 ^ 2 := by
    apply mul_left_cancel₀ hA.ne'; linear_combination keep
  have h2 : G * (l * ρ) = 1 := by rwa [sq_eq_sq₀ (by positivity) one_pos.le] at h1
  have h3 : G = 1 / (l * ρ) := by rw [eq_div_iff (by positivity)]; exact h2
  refine ⟨h3, ?_⟩
  have a : 0 < 1 - ρ ^ 2 := by nlinarith
  have b : 0 < 1 - l ^ 2 := by nlinarith
  rw [h3, div_eq_div_iff (by positivity) (by positivity)]
  field_simp

theorem starts_at {clear g need I : ℝ} (hc : 0 < clear) (hg : 0 < g) (hI : 0 < I) : need < g * Real.log (I / clear) ↔ clear * Real.exp (need / g) < I := by
  rw [mul_comm g, ← div_lt_iff₀ hg, Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ hc, mul_comm]

/-! ## A beam that comes back turned, and a grating -/

/-- The overlap of the Gaussian beam `exp(−x²/w²)` with itself turned by `α`, which has the phase `2π α x/λ` on it. -/
theorem tilted_right {w lam : ℝ} (α : ℝ) (hw : 0 < w) (hl : 0 < lam) :
    ‖(∫ x : ℝ, cexp (I * ((2 * π * α / lam : ℝ) : ℂ) * x) * cexp (-((2 / w ^ 2 : ℝ) : ℂ) * x ^ 2)) / ∫ x : ℝ, cexp (I * ((0 : ℝ) : ℂ) * x) * cexp (-((2 / w ^ 2 : ℝ) : ℂ) * x ^ 2)‖ ^ 2
      = Real.exp (-(π * w * α / lam) ^ 2) := by
  have hb : 0 < ((2 / w ^ 2 : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
  rw [fourierIntegral_gaussian hb, fourierIntegral_gaussian hb]
  have h0 : ((π : ℂ) / ((2 / w ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    have h1 : (π : ℂ) / ((2 / w ^ 2 : ℝ) : ℂ) ≠ 0 := div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) (ofReal_ne_zero.2 (by positivity))
    exact fun h => h1 ((cpow_eq_zero_iff _ _).1 h).1
  have e : -(((2 * π * α / lam : ℝ) : ℂ) ^ 2) / (4 * ((2 / w ^ 2 : ℝ) : ℂ)) - -(((0 : ℝ) : ℂ) ^ 2) / (4 * ((2 / w ^ 2 : ℝ) : ℂ)) = ((-((2 * π * α / lam) ^ 2) / (4 * (2 / w ^ 2)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [mul_div_mul_left _ _ h0, ← Complex.exp_sub, e, Complex.norm_exp, ofReal_re, ← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp
  ring

theorem littrow_right {lam N : ℝ} (h0 : 0 ≤ lam * N) (h : lam * N ≤ 2) : 2 * Real.sin (Real.arcsin (lam * N / 2)) = lam * N := by
  rw [Real.sin_arcsin (by linarith) (by linarith)]; ring

/-- The grating sends light off at the angle whose sine is `λN − sin θ`. With the grating at Littrow's angle for `λ` that is `θ`, and it turns by `N/cos θ` with the wavelength. -/
theorem grating_turns {lam N : ℝ} (h0 : 0 ≤ lam * N) (h : lam * N < 2) :
    HasDerivAt (fun l => Real.arcsin (l * N - lam * N / 2)) (N / Real.cos (Real.arcsin (lam * N / 2))) lam := by
  have h1 : lam * N - lam * N / 2 = lam * N / 2 := by ring
  have h3 : HasDerivAt (fun l => l * N - lam * N / 2) N lam := (((hasDerivAt_id lam).mul_const N).sub_const (lam * N / 2)).congr_deriv (one_mul N)
  have h4 : HasDerivAt Real.arcsin (1 / √(1 - (lam * N / 2) ^ 2)) (lam * N - lam * N / 2) := by
    rw [h1]; exact Real.hasDerivAt_arcsin (by linarith) (by linarith)
  have h2 := HasDerivAt.comp lam h4 h3
  refine h2.congr_deriv ?_
  rw [Real.cos_arcsin]; ring

/-- Off by `gratingWidth`, the light comes back turned by so much that `1/e` of it finds its way. -/
theorem grating_width {lam N w θ : ℝ} (hl : 0 < lam) (hN : 0 < N) (hw : 0 < w) (hc : 0 < Real.cos θ) :
    Real.exp (-(π * w * (N / Real.cos θ * (lam * Real.cos θ / (π * w * N))) / lam) ^ 2) = Real.exp (-1) := by
  congr 1
  have := Real.pi_pos
  field_simp

/-! ## Light in a pumped crystal -/

/-- `∫₀¹ (B uᵃ − A)/(1 + S u) du`: the gain of a crystal for light `S` times as strong as saturates it. With `A = 0` and `B = a` it is `shared`, and with `B = 0` and `A = −1` it is `evenly`. -/
noncomputable def net (a B A S : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, (B * u ^ a - A) / (1 + S * u)

theorem evenly_right {S : ℝ} (hS : 0 < S) : ∫ u in (0 : ℝ)..1, 1 / (1 + S * u) = Real.log (1 + S) / S := by
  have h := intervalIntegral.integral_comp_add_mul (fun x : ℝ => x⁻¹) hS.ne' 1 (a := 0) (b := 1)
  simp only [one_div]
  rw [h, mul_zero, add_zero, mul_one, integral_inv_of_pos one_pos (by linarith), div_one, smul_eq_mul]
  ring

theorem shared_dark {a : ℝ} (ha : 0 < a) : ∫ u in (0 : ℝ)..1, a * u ^ a / (1 + 0 * u) = a / (a + 1) := by
  simp only [zero_mul, add_zero, div_one, intervalIntegral.integral_const_mul]
  rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith)]; ring

theorem net_whole {a S : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (B A : ℝ) : ContinuousOn (fun u : ℝ => (B * u ^ a - A) / (1 + S * u)) (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  have h1 : Continuous fun u : ℝ => B * u ^ a - A := (continuous_const.mul (Real.continuous_rpow_const ha.le)).sub continuous_const
  have h2 : Continuous fun u : ℝ => 1 + S * u := by fun_prop
  exact h1.continuousOn.div h2.continuousOn fun u hu => by have := mul_nonneg hS hu.1; positivity

/-- The gain is what the pump gives less what the crystal takes. -/
theorem net_parts {a S : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (G A : ℝ) :
    net a (G * a) A S = G * (∫ u in (0 : ℝ)..1, a * u ^ a / (1 + S * u)) - A * ∫ u in (0 : ℝ)..1, 1 / (1 + S * u) := by
  have h1 : IntervalIntegrable (fun u : ℝ => a * u ^ a / (1 + S * u)) volume 0 1 := by
    simpa using (net_whole ha hS a 0).intervalIntegrable
  have h2 : IntervalIntegrable (fun u : ℝ => 1 / (1 + S * u)) volume 0 1 := by
    simpa using (net_whole ha hS 0 (-1)).intervalIntegrable
  rw [net, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (h1.const_mul G) (h2.const_mul A)]
  congr 1; ext u; ring

/-- Where there is gain, more light leaves less of it. The crystal takes light where the pump is weak, and strong light bleaches that too, but it takes more from the middle. -/
theorem net_falls {a B A S T : ℝ} (ha : 0 < a) (hB : 0 < B) (hA : 0 ≤ A) (hS : 0 ≤ S) (hST : S < T) (h : 0 < net a B A S) : net a B A T < net a B A S := by
  have hT : 0 ≤ T := hS.trans hST.le
  rcases hA.eq_or_lt with rfl | hA
  · apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (by simpa [uIcc_of_le] using net_whole ha hT B 0) (by simpa [uIcc_of_le] using net_whole ha hS B 0)
    · intro u hu
      have := hu.1
      have : 0 ≤ u ^ a := Real.rpow_nonneg hu.1.le a
      have : S * u ≤ T * u := by nlinarith
      have : 0 ≤ S * u := by positivity
      rw [sub_zero]; gcongr
    · refine ⟨1, by simp, ?_⟩
      simp only [Real.one_rpow, mul_one, sub_zero]
      exact div_lt_div_of_pos_left hB (by linarith) (by linarith)
  · -- Below `v` the crystal takes light, above it gives.
    set v := (A / B) ^ (1 / a) with hv
    have v0 : 0 < v := by positivity
    have hva : B * v ^ a = A := by
      rw [hv, ← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one]; field_simp
    set q := (1 + S * v) / (1 + T * v) with hq
    have dv : 0 < 1 + T * v := by positivity
    have q1 : q < 1 := by rw [hq, div_lt_one dv]; nlinarith
    have le : net a B A T ≤ q * net a B A S := by
      rw [net, net, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on zero_le_one (net_whole ha hT B A).intervalIntegrable ((net_whole ha hS B A).intervalIntegrable.const_mul q)
      intro u hu
      have u0 := hu.1
      have ds : 0 < 1 + S * u := by positivity
      have dt : 0 < 1 + T * u := by positivity
      have id : q * ((B * u ^ a - A) / (1 + S * u)) - (B * u ^ a - A) / (1 + T * u) = (B * u ^ a - A) * (u - v) * (T - S) / ((1 + T * v) * (1 + S * u) * (1 + T * u)) := by
        rw [hq]; field_simp; ring
      have sg : 0 ≤ (B * u ^ a - A) * (u - v) := by
        rcases le_total u v with huv | huv
        · apply mul_nonneg_of_nonpos_of_nonpos _ (by linarith)
          have := Real.rpow_le_rpow u0 huv ha.le
          nlinarith
        · apply mul_nonneg _ (by linarith)
          have := Real.rpow_le_rpow v0.le huv ha.le
          nlinarith
      have : 0 ≤ q * ((B * u ^ a - A) / (1 + S * u)) - (B * u ^ a - A) / (1 + T * u) := by
        rw [id]; have : 0 < T - S := by linarith
        positivity
      linarith
    nlinarith

theorem net_continuous {a : ℝ} (ha : 0 < a) (B A : ℝ) : ContinuousOn (net a B A) (Ici 0) := by
  have h : Continuous fun S : ℝ => ∫ u in (0 : ℝ)..1, (B * |u| ^ a - A) / (1 + |S| * |u|) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have h1 : Continuous fun y : ℝ × ℝ => B * |y.2| ^ a - A := (continuous_const.mul (Continuous.rpow_const (by fun_prop) fun _ => Or.inr ha.le)).sub continuous_const
    have h2 : Continuous fun y : ℝ × ℝ => 1 + |y.1| * |y.2| := by fun_prop
    exact h1.div h2 fun y => by positivity
  apply h.continuousOn.congr
  intro S hS
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  simp only [abs_of_nonneg hu.1, abs_of_nonneg (show (0 : ℝ) ≤ S from hS)]

theorem net_small {a B A S : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hA : 0 ≤ A) (hS : 0 < S) : net a B A S ≤ B / a / S := by
  have hi : IntervalIntegrable (fun u : ℝ => B / S * u ^ (a - 1)) volume 0 1 := (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have h : net a B A S ≤ ∫ u in (0 : ℝ)..1, B / S * u ^ (a - 1) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (net_whole ha hS.le B A).intervalIntegrable hi
    intro u hu
    have u0 := hu.1
    have : 0 < u ^ a := Real.rpow_pos_of_pos u0 a
    rw [Real.rpow_sub_one u0.ne', div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hA (mul_pos hS u0).le, mul_nonneg hB this.le]
  apply h.trans_eq
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow, Real.zero_rpow ha.ne']
  field_simp; ring

/-- Above threshold exactly one `S` makes gain and loss equal. Weaker light has more gain than loss, and stronger light less, so halving finds it. -/
theorem settles_once {a B A loss : ℝ} (ha : 0 < a) (hB : 0 < B) (hA : 0 ≤ A) (hl : 0 < loss) (h : loss < net a B A 0) :
    ∃ S > 0, net a B A S = loss ∧ (∀ T, 0 ≤ T → T < S → loss < net a B A T) ∧ ∀ T, S < T → net a B A T < loss := by
  set M := B / a / loss + 1 with hM
  have M0 : 0 < M := by positivity
  have hMl : net a B A M ≤ loss := by
    apply (net_small ha hB.le hA M0).trans
    rw [div_le_iff₀ M0, hM, mul_add, mul_div_cancel₀ _ hl.ne']; linarith
  obtain ⟨S, hS, e⟩ := intermediate_value_Icc' M0.le ((net_continuous ha B A).mono Icc_subset_Ici_self) ⟨hMl, h.le⟩
  have S0 : 0 < S := lt_of_le_of_ne hS.1 (by rintro rfl; linarith)
  refine ⟨S, S0, e, fun T hT hTS => ?_, fun T hT => ?_⟩
  · by_contra hn
    push Not at hn
    -- the gain cannot come up again: from 0 to `T` there is a first strength with the gain `loss`
    obtain ⟨R, hR, eR⟩ := intermediate_value_Icc' hT ((net_continuous ha B A).mono Icc_subset_Ici_self) ⟨hn, h.le⟩
    have := net_falls ha hB hA hR.1 (hR.2.trans_lt hTS) (by rw [eR]; exact hl)
    linarith
  · have := net_falls ha hB hA S0.le hT (by rw [e]; exact hl)
    linarith

/-- `needs` of `crystalLaser`. `P` is the pump, `k` the share of it that is of use times the cross section and the life of the excited atoms, `hp` the energy of a pump photon, `w` and `p` the radii of beam and pump,
`c` the loss of a round trip, `f` how much of the line's gain there is at this frequency, and `t` what the crystal takes in one pass. -/
theorem threshold_right {P k hp w p c f t : ℝ} (hk : 0 < k) (hh : 0 < hp) (hw : 0 < w) (hp0 : 0 < p) (hf : 0 < f) :
    c < 2 * (f * net ((w / p) ^ 2) (k * P * 2 / (hp * π * w ^ 2) * (w / p) ^ 2) t 0) ↔ (c / 2 / f + t) * hp * π * (p ^ 2 + w ^ 2) / (2 * k) < P := by
  have ha : 0 < (w / p) ^ 2 := by positivity
  rw [net_parts ha le_rfl, shared_dark ha]
  have h1 : ∫ u in (0 : ℝ)..1, 1 / (1 + 0 * u) = 1 := by simp
  have h2 : k * P * 2 / (hp * π * w ^ 2) * ((w / p) ^ 2 / ((w / p) ^ 2 + 1)) = 2 * k * P / (hp * π * (p ^ 2 + w ^ 2)) := by
    have := Real.pi_pos
    field_simp; ring
  have hh2 : 0 < hp * π * (p ^ 2 + w ^ 2) := by have := Real.pi_pos; positivity
  rw [h1, h2, mul_one, div_lt_iff₀ (by positivity), ← mul_assoc, ← div_lt_iff₀' (by positivity), lt_sub_iff_add_lt, lt_div_iff₀ hh2,
    show c / (2 * f) = c / 2 / f by rw [div_div], show (c / 2 / f + t) * hp * π * (p ^ 2 + w ^ 2) = (c / 2 / f + t) * (hp * π * (p ^ 2 + w ^ 2)) by ring, mul_comm P]

/-! ## Two mirrors -/

/-- A length `l` that a ray goes, acting on its height and its angle. -/
def free (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, l; 0, 1]
/-- A mirror of the radius `R`. -/
noncomputable def bounce (R : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -2 / R, 1]

/-- Once to and fro from any place `x` between the mirrors: half the trace is `2 g₁ g₂ − 1`, and the determinant is 1. -/
theorem round_trip {L R₁ R₂ : ℝ} (x : ℝ) (h1 : R₁ ≠ 0) (h2 : R₂ ≠ 0) :
    (free x * bounce R₁ * free L * bounce R₂ * free (L - x)).trace / 2 = 2 * ((1 - L / R₁) * (1 - L / R₂)) - 1 ∧ (free x * bounce R₁ * free L * bounce R₂ * free (L - x)).det = 1 := by
  constructor
  · simp [free, bounce, Matrix.trace_fin_two]
    field_simp; ring
  · simp only [Matrix.det_mul]
    simp [free, bounce, Matrix.det_fin_two_of]

theorem stable_iff (g : ℝ) : |2 * g - 1| < 1 ↔ 0 < g ∧ g < 1 := by
  rw [abs_lt]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

/-- With `1/q = (D − A)/2B − i √(1 − m²)/|B|`, `m = (A + D)/2`, a beam comes back as it was. Its radius `w` is in the last part, which is `λ/πw²`: that is the formula of `cavityMode`. -/
theorem beam_returns {A B C D : ℝ} {k : ℂ} (hB : B ≠ 0) (hdet : A * D - B * C = 1) (hm : |(A + D) / 2| < 1)
    (hk : k = ((D - A) / (2 * B) : ℝ) - (√(1 - ((A + D) / 2) ^ 2) / |B| : ℝ) * I) :
    k ≠ 0 ∧ A + B * k ≠ 0 ∧ (C + D * k) / (A + B * k) = k := by
  set s := √(1 - ((A + D) / 2) ^ 2) with hs
  have m2 : ((A + D) / 2) ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  have s0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have s2 : s ^ 2 = 1 - ((A + D) / 2) ^ 2 := Real.sq_sqrt (by linarith)
  have b0 : 0 < |B| := abs_pos.2 hB
  have kim : k.im = -(s / |B|) := by
    rw [hk, sub_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_im, I_re]; ring
  have kne : k.im ≠ 0 := by rw [kim]; exact neg_ne_zero.2 (by positivity)
  have hk0 : k ≠ 0 := by rintro rfl; simp at kne
  have hd : (A : ℂ) + B * k ≠ 0 := by
    intro h
    have := congrArg im h
    simp at this
    exact this.elim hB kne
  refine ⟨hk0, hd, ?_⟩
  rw [div_eq_iff hd]
  -- `B k² + (A − D) k − C = 0`
  have q : (B : ℂ) ^ 2 * k ^ 2 + B * (A - D) * k - B * C = 0 := by
    have e : (B : ℂ) * k = ((D - A) / 2 : ℝ) - (B * (s / |B|) : ℝ) * I := by
      rw [hk]; push_cast
      have : (B : ℂ) ≠ 0 := by exact_mod_cast hB
      field_simp
    have t2 : (B * (s / |B|)) ^ 2 = 1 - ((A + D) / 2) ^ 2 := by
      rw [mul_pow, div_pow, sq_abs, ← s2]; field_simp
    have t2c : ((B * (s / |B|) : ℝ) : ℂ) ^ 2 = 1 - ((A + D) / 2) ^ 2 := by exact_mod_cast t2
    have dc : (A : ℂ) * D - B * C = 1 := by exact_mod_cast hdet
    have : (B : ℂ) ^ 2 * k ^ 2 + B * (A - D) * k - B * C = (B * k) ^ 2 + (A - D) * (B * k) - B * C := by ring
    rw [this, e]
    push_cast at t2c ⊢
    linear_combination (-1 : ℂ) * t2c + dc + (B * (s / |B|) : ℂ) ^ 2 * I_sq
  have : (B : ℂ) * (C + D * k - k * (A + B * k)) = 0 := by linear_combination -q
  have hb : (B : ℂ) ≠ 0 := by exact_mod_cast hB
  linear_combination (mul_eq_zero.1 this).resolve_left hb

/-- `wander`: mirrors turned by `t₁` and `t₂`, whose centres of curvature are then `R₁t₁` and `R₂t₂` beside the axis. The light that hits both of them straight on runs from `x₁` on the first to `x₂` on the second,
so that its slope is `t₁ − x₁/R₁` as seen from the first and `t₂ − x₂/R₂` from the second. -/
theorem axis_right {L R₁ R₂ t₁ t₂ : ℝ} (hL : L ≠ 0) (hg : 1 - (1 - L / R₁) * (1 - L / R₂) ≠ 0) :
    let k := L / (1 - (1 - L / R₁) * (1 - L / R₂))
    let x₁ := k * ((1 - L / R₂) * t₁ + t₂)
    let x₂ := k * (t₁ + (1 - L / R₁) * t₂)
    (x₂ - x₁) / L = t₁ - x₁ / R₁ ∧ (x₁ - x₂) / L = t₂ - x₂ / R₂ := by
  intro k x₁ x₂
  have hk : k * (1 - (1 - L / R₁) * (1 - L / R₂)) = L := div_mul_cancel₀ _ hg
  constructor <;> rw [div_eq_iff hL]
  · simp only [x₁, x₂]; linear_combination t₁ * hk
  · simp only [x₁, x₂]; linear_combination t₂ * hk

/-- And no other line does. -/
theorem axis_only {L R₁ R₂ t₁ t₂ x₁ x₂ : ℝ} (hL : L ≠ 0) (hg : 1 - (1 - L / R₁) * (1 - L / R₂) ≠ 0) (h1 : (x₂ - x₁) / L = t₁ - x₁ / R₁) (h2 : (x₁ - x₂) / L = t₂ - x₂ / R₂) :
    x₁ = L / (1 - (1 - L / R₁) * (1 - L / R₂)) * ((1 - L / R₂) * t₁ + t₂) ∧ x₂ = L / (1 - (1 - L / R₁) * (1 - L / R₂)) * (t₁ + (1 - L / R₁) * t₂) := by
  rw [div_eq_iff hL] at h1 h2
  constructor <;> rw [div_mul_eq_mul_div, eq_div_iff hg]
  · linear_combination (1 - L / R₂) * h1 + h2
  · linear_combination h1 + (1 - L / R₁) * h2

/-! ## Just after switching on -/

/-- `switchOn` without the light by chance: how the excitation `x` changes, where `1 + k(x − 1)` is the gain against that at threshold, … -/
noncomputable def atoms (r τ k x s : ℝ) : ℝ := (r - x - (1 + k * (x - 1)) * s) / τ
/-- … and how the light `s` does. `τ'` is the life of a photon. -/
noncomputable def light (k τ' x s : ℝ) : ℝ := s * k * (x - 1) / τ'

/-- Above threshold the only state at rest with light has the excitation of the threshold and the light `r − 1`. -/
theorem rests {r τ τ' k x s : ℝ} (hτ : τ ≠ 0) (hτ' : τ' ≠ 0) (hk : k ≠ 0) (hs : s ≠ 0) : atoms r τ k x s = 0 ∧ light k τ' x s = 0 ↔ x = 1 ∧ s = r - 1 := by
  simp only [atoms, light, div_eq_zero_iff, hτ, hτ', or_false, mul_eq_zero, hk, hs, false_or]
  constructor
  · rintro ⟨h1, h2⟩
    have : x = 1 := by linarith
    subst this
    exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩; constructor <;> ring

/-- The four slopes at that state. -/
theorem slopes (r τ τ' k : ℝ) :
    HasDerivAt (fun x => atoms r τ k x (r - 1)) (-(1 + k * (r - 1)) / τ) 1 ∧ HasDerivAt (fun s => atoms r τ k 1 s) (-1 / τ) (r - 1) ∧
      HasDerivAt (fun x => light k τ' x (r - 1)) (k * (r - 1) / τ') 1 ∧ HasDerivAt (fun s => light k τ' 1 s) 0 (r - 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((((hasDerivAt_id (1 : ℝ)).const_sub r).sub (((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul k).const_add 1).mul_const (r - 1))).div_const τ).congr_deriv (by ring)
  · exact ((((hasDerivAt_id (r - 1)).const_mul (1 + k * (1 - 1))).const_sub (r - 1)).div_const τ).congr_deriv (by ring)
  · exact ((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul ((r - 1) * k)).div_const τ').congr_deriv (by ring)
  · exact ((((hasDerivAt_id (r - 1)).mul_const k).mul_const (1 - 1)).div_const τ').congr_deriv (by ring)

/-- The matrix of these slopes has the eigenvalues `−γ ± iω` with `γ = (1 + k(r − 1))/2τ` and `ω² = k(r − 1)/ττ' − γ²`. Where that is negative it is `±√` instead, and nothing rings. -/
theorem rings {r τ τ' k : ℝ} (hτ : τ ≠ 0) (hτ' : τ' ≠ 0) (μ : ℂ) :
    Matrix.det !![μ - (-(1 + k * (r - 1)) / τ : ℝ), -((-1 / τ : ℝ) : ℂ); -((k * (r - 1) / τ' : ℝ) : ℂ), μ] = 0 ↔ (μ + ((1 + k * (r - 1)) / (2 * τ) : ℝ)) ^ 2 = -((k * (r - 1) / (τ * τ') - ((1 + k * (r - 1)) / (2 * τ)) ^ 2 : ℝ) : ℂ) := by
  have h1 : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  have h2 : (τ' : ℂ) ≠ 0 := by exact_mod_cast hτ'
  rw [Matrix.det_fin_two_of, ← sub_eq_zero (b := -_)]
  have : (μ - ((-(1 + k * (r - 1)) / τ : ℝ) : ℂ)) * μ - -((-1 / τ : ℝ) : ℂ) * -((k * (r - 1) / τ' : ℝ) : ℂ)
      = (μ + (((1 + k * (r - 1)) / (2 * τ) : ℝ) : ℂ)) ^ 2 - -((k * (r - 1) / (τ * τ') - ((1 + k * (r - 1)) / (2 * τ)) ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  rw [this]

/-- In the dark the excitation goes to `r`, and there light grows only above threshold. -/
theorem starts_to_grow {r τ' k s : ℝ} (hτ' : 0 < τ') (hk : 0 < k) (hs : 0 < s) : 0 < light k τ' r s ↔ 1 < r := by
  rw [light, div_pos_iff_of_pos_right hτ', mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-! ## Amplifiers -/

/-- `tapered`: the output for a seed `P`, where `b` is what the chip can give and `c` the seed that gets half of it. -/
noncomputable def taper (b c P : ℝ) : ℝ := b * P / (P + c)

theorem taper_below {b c P : ℝ} (hb : 0 < b) (hc : 0 < c) (hP : 0 ≤ P) : 0 ≤ taper b c P ∧ taper b c P < b := by
  constructor
  · rw [taper]; positivity
  · rw [taper, div_lt_iff₀ (by linarith)]; nlinarith

theorem taper_more {b c P P' : ℝ} (hb : 0 < b) (hc : 0 < c) (hP : 0 ≤ P) (h : P < P') : taper b c P < taper b c P' := by
  rw [taper, taper, div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hb hc]

/-- Light in a fibre in which the share `x z` of the ions is excited at the place `z`. Over the whole length its gain depends only on the mean of `x`: `m` is `Γρ`, and `a` and `e` are the cross sections. -/
theorem gain_by_mean {P x : ℝ → ℝ} {m a e L : ℝ} (hL : L ≠ 0) (hx : Continuous x) (hP : ∀ z, 0 < P z) (h : ∀ z, HasDerivAt P (m * ((a + e) * x z - a) * P z) z) :
    P L = P 0 * Real.exp (m * L * ((a + e) * ((∫ z in (0 : ℝ)..L, x z) / L) - a)) := by
  have hl : ∀ z ∈ uIcc 0 L, HasDerivAt (fun y => Real.log (P y)) (m * ((a + e) * x z - a)) z := fun z _ => by
    convert (h z).log (hP z).ne' using 1; have := (hP z).ne'; field_simp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hl ((by fun_prop : Continuous fun z => m * ((a + e) * x z - a)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((hx.const_mul _).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
  rw [← Real.exp_log (hP L), ← Real.exp_log (hP 0), ← Real.exp_add]
  congr 1
  field_simp at hi ⊢
  linarith

/-- `∫₀¹ e^{tu} dt`, which is `(e^u − 1)/u`: how much of the light that is born all along a fibre is there at its end. -/
noncomputable def grown (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (t * u)

theorem grown_eq {u : ℝ} (hu : u ≠ 0) : grown u = (Real.exp u - 1) / u := by
  rw [grown, intervalIntegral.integral_comp_mul_right (fun x => Real.exp x) hu, zero_mul, one_mul, integral_exp, Real.exp_zero, smul_eq_mul]; ring

theorem grown_pos (u : ℝ) : 0 < grown u :=
  intervalIntegral.intervalIntegral_pos_of_pos ((by fun_prop : Continuous fun t : ℝ => Real.exp (t * u)).intervalIntegrable _ _) (fun _ => Real.exp_pos _) zero_lt_one

theorem grown_mono : Monotone grown := fun u v h => by
  apply intervalIntegral.integral_mono_on zero_le_one ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
  intro t ht
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h ht.1)

theorem grown_continuous : Continuous grown :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

/-- `load`: the logarithm of the gain, for the mean share `x`. -/
def load (n a e x : ℝ) : ℝ := n * ((a + e) * x - a)

/-- `left`: photons a second that go into the fibre as pump (`p`) and seed (`s`), less those that come out, less those that the ions give by chance: along the fibre, `b i` of them in the wavelength `i`, and to the sides, `d`.
The code's `b` is the width of the band times its cross section times `Γρ L`, twice, for the two directions. -/
noncomputable def balance {ι : Type*} [Fintype ι] (p s d np ap ep ns as es : ℝ) (b n a e : ι → ℝ) (x : ℝ) : ℝ :=
  p * (1 - Real.exp (load np ap ep x)) + s * (1 - Real.exp (load ns as es x)) - ∑ i, b i * x * grown (load (n i) (a i) (e i) x) - d * x

theorem load_mono {n a e : ℝ} (hn : 0 ≤ n) (ha : 0 ≤ a) (he : 0 ≤ e) : Monotone (load n a e) := fun x y h => by
  have := mul_le_mul_of_nonneg_left h (add_nonneg ha he)
  exact mul_le_mul_of_nonneg_left (by linarith) hn

/-- The balance falls as `x` grows, is positive with no ion excited and negative with all of them. So exactly one share of excited ions gives as many photons as come in, and halving finds it. -/
theorem fibre_once {ι : Type*} [Fintype ι] {p s d np ap ep ns as es : ℝ} {b n a e : ι → ℝ} (hp : 0 < p) (hs : 0 ≤ s) (hd : 0 < d) (hnp : 0 < np) (hap : 0 < ap) (hep : 0 ≤ ep) (hns : 0 ≤ ns) (has : 0 ≤ as) (hes : 0 ≤ es)
    (hb : ∀ i, 0 ≤ b i) (hn : ∀ i, 0 ≤ n i) (ha : ∀ i, 0 ≤ a i) (he : ∀ i, 0 ≤ e i) :
    StrictAntiOn (balance p s d np ap ep ns as es b n a e) (Icc 0 1) ∧ ∃! x, x ∈ Ioo (0 : ℝ) 1 ∧ balance p s d np ap ep ns as es b n a e x = 0 := by
  have anti : StrictAntiOn (balance p s d np ap ep ns as es b n a e) (Icc 0 1) := by
    intro x hx y _ h
    have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (load_mono hnp.le hap.le hep h.le)) hp.le
    have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (load_mono hns has hes h.le)) hs
    have h3 : ∑ i, b i * x * grown (load (n i) (a i) (e i) x) ≤ ∑ i, b i * y * grown (load (n i) (a i) (e i) y) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (mul_le_mul_of_nonneg_left h.le (hb i)) (grown_mono (load_mono (hn i) (ha i) (he i) h.le)) (grown_pos _).le (mul_nonneg (hb i) (hx.1.trans h.le))
    have h4 := mul_lt_mul_of_pos_left h hd
    simp only [balance]
    linarith
  have cont : Continuous (balance p s d np ap ep ns as es b n a e) := by
    have l : ∀ n a e : ℝ, Continuous (load n a e) := fun n a e => by unfold load; fun_prop
    have g : ∀ i, Continuous fun x => grown (load (n i) (a i) (e i) x) := fun i => grown_continuous.comp (l _ _ _)
    have l1 := l np ap ep
    have l2 := l ns as es
    unfold balance
    fun_prop
  have at0 : 0 < balance p s d np ap ep ns as es b n a e 0 := by
    have h1 : Real.exp (load np ap ep 0) < 1 := Real.exp_lt_one_iff.2 (by rw [load]; nlinarith [mul_pos hnp hap])
    have h2 : Real.exp (load ns as es 0) ≤ 1 := Real.exp_le_one_iff.2 (by rw [load]; nlinarith [mul_nonneg hns has])
    simp only [balance, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero]
    nlinarith [mul_pos hp (sub_pos.2 h1), mul_nonneg hs (sub_nonneg.2 h2)]
  have at1 : balance p s d np ap ep ns as es b n a e 1 < 0 := by
    have h1 : 1 ≤ Real.exp (load np ap ep 1) := Real.one_le_exp (by rw [load]; nlinarith [mul_nonneg hnp.le hep, mul_nonneg hns hes])
    have h2 : 1 ≤ Real.exp (load ns as es 1) := Real.one_le_exp (by rw [load]; nlinarith [mul_nonneg hnp.le hep, mul_nonneg hns hes])
    have h3 : 0 ≤ ∑ i, b i * 1 * grown (load (n i) (a i) (e i) 1) := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hb i) zero_le_one) (grown_pos _).le
    simp only [balance]
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 h1), mul_nonneg hs (sub_nonneg.2 h2)]
  refine ⟨anti, ?_⟩
  obtain ⟨x, hx, e0⟩ := intermediate_value_Icc' zero_le_one cont.continuousOn ⟨at1.le, at0.le⟩
  have x0 : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; linarith)
  have x1 : x < 1 := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
  exact ⟨x, ⟨⟨x0, x1⟩, e0⟩, fun y hy => anti.injOn (Ioo_subset_Icc_self hy.1) hx (hy.2.trans e0.symm)⟩

end QMKitChecks.Laser
