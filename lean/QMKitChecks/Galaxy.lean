/-
How fast stars orbit in a galaxy: the formulas of `demos/parts/galaxy.js`, for Newton's gravity and for four others.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Orbits in a galaxy

An orbit is a circle here, `G` the constant of gravity, and `M` a mass inside a distance.

* `orbit` : a star on a circle of the radius `r` obeys Newton's law exactly if `v² = r g`, with `g` the pull inwards. `orbit_newton` : for `g = GM/r²` that is `v² = GM/r`.
* `mean_newton`, `mean_yukawa` : the potential of a thin shell, from the average over its points. With Newton's gravity it is that of a point outside and level inside, so an orbit feels
  only the mass within it. With a massive graviton it is a point's times `sinh (s/λ)/(s/λ)` outside, and not level inside. `shell_out`, `shell_in` : the `v²` that follow, which `faded` adds up.
* `flat_iff` : the curve is flat exactly if the density falls as `1/r²`.
* `cusp_deriv`, `cusp_mass` : `cusp` is the mass of the usual halo. `cusp_pos`, `cusp_lt_log`, `halo_falls` : it grows without end, but more slowly than `r`, so this curve falls in the end.
* `lump_deriv` : `lump` is the mass of the wave's core.
* `warm_rests`, `warm_flat` : a halo with one warmth in which pressure holds against the pull, and the one that is `1/r²` has `v² = 2σ²` everywhere.
* `fading_le`, `fading_near`, `faded_le` : a graviton with a mass never makes an orbit faster, whatever the masses, and by how little it slows one whose `λ` is long.
* `boost_le`, `scalar_speed` : a scalar field makes orbits faster by the factor `√(1 + α)` at most, which is `√(4/3)` for `f(R)`.
* `tower`, `rolled_right`, `rolled_near` : one more dimension rolled up to a circle, from the sum over its waves, and by how little it changes an orbit that is larger.
* `mond_ge`, `mond_le`, `mond_floor`, `mond_roof`, `deep` : the curve of MOND lies between Newton's and the flat one that has `v⁴ = GMa₀`: `√(GMa₀) ≤ v² ≤ GM/r + √(GMa₀)`.

That a disc may be taken as if its mass were in shells is not proved: tests hold it against the exact disc. What the halos of nature look like is no theorem but a fit.
-/

namespace QMKitChecks.Galaxy

open Real Filter Topology MeasureTheory intervalIntegral

/-! ### Circles -/

/-- A star on a circle at the angular speed `w`: its place along either axis is `r cos (w t + a)`. -/
theorem circle_accel (r w a t : ℝ) : deriv (deriv fun t ↦ r * cos (w * t + a)) t = -(w ^ 2) * (r * cos (w * t + a)) := by
  have h (t : ℝ) : HasDerivAt (fun t ↦ w * t + a) w t := by simpa using ((hasDerivAt_id t).const_mul w).add_const a
  have h1 : (deriv fun t ↦ r * cos (w * t + a)) = fun t ↦ -(r * w) * sin (w * t + a) := by
    funext t
    rw [((h t).cos.const_mul r).deriv]
    ring
  rw [h1, ((h t).sin.const_mul (-(r * w))).deriv]
  ring

/-- **The speed of an orbit.** With `v = r w`, the star obeys Newton's law with a pull of the size `g` towards the middle exactly if `v² = r g`. -/
theorem orbit {r : ℝ} (hr : 0 < r) (w g : ℝ) :
    (∀ a t, deriv (deriv fun t ↦ r * cos (w * t + a)) t = -(g / r) * (r * cos (w * t + a))) ↔ (r * w) ^ 2 = r * g := by
  simp only [circle_accel]
  constructor
  · intro h
    have := h 0 0
    simp only [mul_zero, add_zero, cos_zero, mul_one] at this
    field_simp at this
    nlinarith
  · intro h a t
    have : w ^ 2 = g / r := by field_simp; nlinarith
    rw [this]

theorem orbit_newton {r : ℝ} (hr : 0 < r) (G M : ℝ) : r * (G * M / r ^ 2) = G * M / r := by field_simp

/-! ### Shells -/

/-- How far a point of a shell of the radius `s` is from a place at `r`, with `u` the cosine of the angle between them. -/
noncomputable def apart (r s u : ℝ) : ℝ := √(r ^ 2 + s ^ 2 - 2 * r * s * u)

lemma apart_sq_pos {r s u : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) (hu : u ∈ Set.uIcc (-1 : ℝ) 1) : 0 < r ^ 2 + s ^ 2 - 2 * r * s * u := by
  rw [Set.uIcc_of_le (by norm_num)] at hu
  have : 0 < (r - s) ^ 2 := by positivity
  nlinarith [mul_pos hr hs, hu.2]

lemma apart_deriv {r s u : ℝ} (h : 0 < r ^ 2 + s ^ 2 - 2 * r * s * u) : HasDerivAt (apart r s) (-(r * s) / apart r s u) u := by
  have h1 : HasDerivAt (fun u ↦ r ^ 2 + s ^ 2 - 2 * r * s * u) (-(2 * r * s)) u := by
    simpa using ((hasDerivAt_id u).const_mul (2 * r * s)).const_sub (r ^ 2 + s ^ 2)
  exact (h1.sqrt h.ne').congr_deriv (by unfold apart; field_simp)

lemma apart_one (r s : ℝ) : apart r s 1 = |r - s| := by
  rw [apart, ← sqrt_sq_eq_abs]
  ring_nf

lemma apart_neg_one {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : apart r s (-1) = r + s := by
  rw [apart, show r ^ 2 + s ^ 2 - 2 * r * s * (-1) = (r + s) ^ 2 by ring, sqrt_sq (by positivity)]

lemma apart_cont {r s : ℝ} : Continuous (apart r s) := by unfold apart; fun_prop

/-- **Newton's shell.** The mean of `1/d` over a shell is `1/r` outside and `1/s` inside, where nothing pulls because it is the same everywhere. -/
theorem mean_newton {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    (1 / 2) * ∫ u in (-1 : ℝ)..1, 1 / apart r s u = 1 / max r s := by
  have key : ∫ u in (-1 : ℝ)..1, 1 / apart r s u = -(apart r s 1) / (r * s) - -(apart r s (-1)) / (r * s) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun u ↦ -(apart r s u) / (r * s)) (fun u hu ↦ ?_) ?_
    · have hp := apart_sq_pos hr hs hrs hu
      have hd : apart r s u ≠ 0 := (sqrt_pos.2 hp).ne'
      convert ((apart_deriv hp).neg.div_const (r * s)) using 1
      field_simp
    · refine ContinuousOn.intervalIntegrable fun u hu ↦ (continuousAt_const.div apart_cont.continuousAt ?_).continuousWithinAt
      exact (sqrt_pos.2 (apart_sq_pos hr hs hrs hu)).ne'
  rw [key, apart_one, apart_neg_one hr hs]
  rcases lt_or_gt_of_ne hrs with h | h
  · rw [abs_of_neg (by linarith), max_eq_right h.le]; field_simp; ring
  · rw [abs_of_pos (by linarith), max_eq_left h.le]; field_simp; ring

/-- **The same for a graviton with a mass**, `m = 1/λ`: the mean of `e^(-m d)/d` over a shell. -/
theorem mean_yukawa {r s m : ℝ} (hr : 0 < r) (hs : 0 < s) (hm : 0 < m) (hrs : r ≠ s) :
    (1 / 2) * ∫ u in (-1 : ℝ)..1, exp (-m * apart r s u) / apart r s u =
      exp (-m * max r s) / max r s * (sinh (m * min r s) / (m * min r s)) := by
  have key : ∫ u in (-1 : ℝ)..1, exp (-m * apart r s u) / apart r s u =
      exp (-m * apart r s 1) / (m * r * s) - exp (-m * apart r s (-1)) / (m * r * s) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun u ↦ exp (-m * apart r s u) / (m * r * s)) (fun u hu ↦ ?_) ?_
    · have hp := apart_sq_pos hr hs hrs hu
      have hd : apart r s u ≠ 0 := (sqrt_pos.2 hp).ne'
      convert (((apart_deriv hp).const_mul (-m)).exp.div_const (m * r * s)) using 1
      field_simp
    · refine ContinuousOn.intervalIntegrable fun u hu ↦ ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.div (by have := apart_cont (r := r) (s := s); fun_prop) apart_cont.continuousAt ?_
      exact (sqrt_pos.2 (apart_sq_pos hr hs hrs hu)).ne'
  rw [key, apart_one, apart_neg_one hr hs, sinh_eq]
  rcases lt_or_gt_of_ne hrs with h | h
  · rw [abs_of_neg (by linarith), max_eq_right h.le, min_eq_left h.le,
      show -m * -(r - s) = -m * s + m * r by ring, show -m * (r + s) = -m * s + -(m * r) by ring, exp_add, exp_add]
    field_simp
  · rw [abs_of_pos (by linarith), max_eq_left h.le, min_eq_right h.le,
      show -m * (r - s) = -m * r + m * s by ring, show -m * (r + s) = -m * r + -(m * s) by ring, exp_add, exp_add]
    field_simp

/-- `fading(x)`: what a graviton with a mass leaves of the pull of a point at `x = r/λ`. -/
noncomputable def fading (x : ℝ) : ℝ := (1 + x) * exp (-x)

/-- A shell further in than the orbit: `v² = r dΦ/dr` for `Φ = -G M e^(-m r)/r · sinh (m s)/(m s)`, whose factor `c` does not depend on `r`. -/
theorem shell_out {r : ℝ} (hr : 0 < r) (G M m c : ℝ) :
    r * deriv (fun r ↦ -(G * M * (exp (-m * r) / r * c))) r = G / r * (fading (m * r) * (M * c)) := by
  have h : HasDerivAt (fun r ↦ exp (-m * r) / r) ((exp (-m * r) * -m * r - exp (-m * r) * 1) / r ^ 2) r := by
    have h1 : HasDerivAt (fun r ↦ -m * r) (-m) r := by simpa using (hasDerivAt_id r).const_mul (-m)
    exact h1.exp.div (hasDerivAt_id r) hr.ne'
  rw [((h.mul_const c).const_mul (G * M)).fun_neg.deriv, fading, show -(m * r) = -m * r by ring]
  field_simp
  ring

/-- A shell further out. It pulls outwards, by `lean = x cosh x - sinh x`. -/
theorem shell_in {r m : ℝ} (hr : 0 < r) (hm : 0 < m) (G M c : ℝ) :
    r * deriv (fun r ↦ -(G * M * (c * (sinh (m * r) / (m * r))))) r = -(G / r * ((m * r * cosh (m * r) - sinh (m * r)) * (M * c / m))) := by
  have h0 : HasDerivAt (fun r ↦ m * r) m r := by simpa using (hasDerivAt_id r).const_mul m
  have h : HasDerivAt (fun r ↦ sinh (m * r) / (m * r)) ((cosh (m * r) * m * (m * r) - sinh (m * r) * m) / (m * r) ^ 2) r :=
    h0.sinh.div h0 (by positivity)
  rw [((h.const_mul c).const_mul (G * M)).fun_neg.deriv]
  field_simp

/-! ### What makes a curve flat -/

/-- The mass inside `r` for a density: its derivative is `4πr²ρ`. The curve is flat at the speed `v` exactly if the density is `v²/(4πGr²)`. -/
theorem flat_iff {G v : ℝ} (hG : 0 < G) {M ρ : ℝ → ℝ} (hM : ∀ r, 0 < r → HasDerivAt M (4 * π * r ^ 2 * ρ r) r) (h0 : Tendsto M (𝓝[>] 0) (𝓝 0)) :
    (∀ r, 0 < r → G * M r / r = v ^ 2) ↔ ∀ r, 0 < r → ρ r = v ^ 2 / (4 * π * G * r ^ 2) := by
  constructor
  · intro h r hr
    have hd : HasDerivAt M (v ^ 2 / G) r := by
      have h1 : HasDerivAt (fun r ↦ v ^ 2 / G * r) (v ^ 2 / G) r := by simpa using (hasDerivAt_id r).const_mul (v ^ 2 / G)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hr] with s hs
      have := h s hs
      field_simp at this ⊢
      linarith
    have := (hM r hr).unique hd
    field_simp at this ⊢
    linarith
  · intro h r hr
    -- `M - v² r/G` has no slope on `(0, ∞)`, and it starts at 0.
    have hd (s : ℝ) (hs : 0 < s) : HasDerivAt (fun r ↦ M r - v ^ 2 / G * r) 0 s := by
      have h1 : HasDerivAt (fun r ↦ v ^ 2 / G * r) (v ^ 2 / G) s := by simpa using (hasDerivAt_id s).const_mul (v ^ 2 / G)
      convert (hM s hs).sub h1 using 1
      rw [h s hs]
      field_simp
      ring
    have hc (s : ℝ) (hs : 0 < s) : M s - v ^ 2 / G * s = M r - v ^ 2 / G * r := by
      refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun r ↦ M r - v ^ 2 / G * r)
        (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ ?_) hs hr
      rw [fderivWithin_of_isOpen isOpen_Ioi hx]
      ext
      simp [(hd x hx).deriv]
    have hl : Tendsto (fun s ↦ M s - v ^ 2 / G * s) (𝓝[>] 0) (𝓝 (0 - v ^ 2 / G * 0)) :=
      h0.sub ((tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds)
    have hk : Tendsto (fun s ↦ M s - v ^ 2 / G * s) (𝓝[>] 0) (𝓝 (M r - v ^ 2 / G * r)) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (hc s hs).symm)
    have := tendsto_nhds_unique hk hl
    field_simp at this ⊢
    linarith

/-! ### The usual halo -/

/-- `cusp(x)`. -/
noncomputable def cusp (x : ℝ) : ℝ := log (1 + x) - x / (1 + x)

theorem cusp_deriv {x : ℝ} (hx : 0 ≤ x) : HasDerivAt cusp (x / (1 + x) ^ 2) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 x := by simpa using (hasDerivAt_id x).const_add 1
  have hp : (1 + x) ≠ 0 := by positivity
  exact ((h1.log hp).sub ((hasDerivAt_id' x).div h1 hp)).congr_deriv (by field_simp; ring)

/-- **The mass of the usual halo**: `4π ∫ ρ s² ds` up to `r`, for `ρ = ρ_s/(x (1 + x)²)` with `x = s/r_s`. -/
theorem cusp_mass {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (ρ : ℝ) :
    ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * (ρ / (s / a * (1 + s / a) ^ 2)) = 4 * π * ρ * a ^ 3 * cusp (r / a) := by
  have hd (s : ℝ) (hs : s ∈ Set.uIcc 0 r) : HasDerivAt (fun s ↦ 4 * π * ρ * a ^ 3 * cusp (s / a)) (4 * π * ρ * a * (s / (1 + s / a) ^ 2)) s := by
    rw [Set.uIcc_of_le hr] at hs
    have h1 : HasDerivAt (fun s ↦ s / a) (1 / a) s := (hasDerivAt_id' s).div_const a
    have h2 : HasDerivAt (fun s ↦ cusp (s / a)) (s / a / (1 + s / a) ^ 2 * (1 / a)) s :=
      HasDerivAt.comp (h₂ := cusp) s (cusp_deriv (x := s / a) (div_nonneg hs.1 ha.le)) h1
    refine (h2.const_mul (4 * π * ρ * a ^ 3)).congr_deriv ?_
    generalize (1 + s / a) ^ 2 = w
    field_simp
  have hc : ContinuousOn (fun s ↦ 4 * π * ρ * a * (s / (1 + s / a) ^ 2)) (Set.uIcc 0 r) := by
    rw [Set.uIcc_of_le hr]
    have h0 (s : ℝ) (hs : s ∈ Set.Icc 0 r) : (1 + s / a) ^ 2 ≠ 0 := by
      have : 0 ≤ s / a := div_nonneg hs.1 ha.le
      have : 0 < 1 + s / a := by linarith
      exact (pow_pos this 2).ne'
    fun_prop (disch := assumption)
  have he : ∫ s in (0 : ℝ)..r, 4 * π * s ^ 2 * (ρ / (s / a * (1 + s / a) ^ 2)) = ∫ s in (0 : ℝ)..r, 4 * π * ρ * a * (s / (1 + s / a) ^ 2) := by
    refine integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hr] at hs
    rcases hs.1.eq_or_lt with h | h
    · simp [← h]
    · have : 0 < 1 + s / a := by positivity
      field_simp
  rw [he, integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp [cusp]

theorem cusp_pos {x : ℝ} (hx : 0 < x) : 0 < cusp x := by
  have h := log_lt_sub_one_of_pos (x := 1 / (1 + x)) (by positivity) (by rw [Ne, div_eq_one_iff_eq (by positivity)]; linarith)
  rw [one_div, log_inv] at h
  have h2 : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp; ring
  rw [cusp]
  linarith

theorem cusp_lt_log {x : ℝ} (hx : 0 < x) : cusp x < log (1 + x) := by
  have : 0 < x / (1 + x) := by positivity
  rw [cusp]
  linarith

/-- So the halo's own curve, `v² = 4πGρ_s r_s² cusp x/x`, falls to 0 in the end, though its mass has no limit. -/
theorem halo_falls : Tendsto (fun x ↦ cusp x / x) atTop (𝓝 0) ∧ Tendsto cusp atTop atTop := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 + x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have hl : Tendsto (fun x : ℝ ↦ log (1 + x) / x) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ ↦ log (1 + x) / (1 + x)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp h1
    have h3 : Tendsto (fun x : ℝ ↦ (1 + x) / x) atTop (𝓝 1) := by
      have : Tendsto (fun x : ℝ ↦ x⁻¹ + 1) atTop (𝓝 (0 + 1)) := tendsto_inv_atTop_zero.add tendsto_const_nhds
      rw [zero_add] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      field_simp
    have := h2.mul h3
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    field_simp
  constructor
  · refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [eventually_gt_atTop 0] with x hx using (div_pos (cusp_pos hx) hx).le
    · filter_upwards [eventually_gt_atTop 0] with x hx using div_le_div_of_nonneg_right (cusp_lt_log hx).le hx.le
  · have : Tendsto (fun x : ℝ ↦ log (1 + x) + -1) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_log_atTop.comp h1)
    refine tendsto_atTop_mono' _ ?_ this
    filter_upwards [eventually_gt_atTop 0] with x hx
    have : x / (1 + x) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    simp only [cusp]
    linarith

/-! ### A wave as wide as a galaxy's middle -/

/-- `∫ du/(1 + u²)ⁿ⁺¹` as `lump` works it out, each from the one before. -/
noncomputable def part : ℕ → ℝ → ℝ
  | 0, u => arctan u
  | n + 1, u => u * (1 / (1 + u ^ 2)) ^ (n + 1) / (2 * (n + 1)) + (2 * n + 1) / (2 * (n + 1)) * part n u

theorem part_deriv (n : ℕ) (u : ℝ) : HasDerivAt (part n) ((1 / (1 + u ^ 2)) ^ (n + 1)) u := by
  have hp : (1 + u ^ 2) ≠ 0 := by positivity
  induction n with
  | zero =>
    have h : part 0 = arctan := by funext x; rfl
    rw [h]
    simpa using hasDerivAt_arctan u
  | succ n ih =>
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * u) u := by simpa using (hasDerivAt_pow 2 u).const_add 1
    have h2 : HasDerivAt (fun u : ℝ ↦ 1 / (1 + u ^ 2)) (-(2 * u) / (1 + u ^ 2) ^ 2) u := by simpa using h1.fun_inv hp
    have h3 := (((hasDerivAt_id u).mul (h2.pow (n + 1))).div_const (2 * ((n : ℝ) + 1))).add (ih.const_mul ((2 * (n : ℝ) + 1) / (2 * (n + 1))))
    refine HasDerivAt.congr_deriv (f := part (n + 1)) (h3.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)) ?_
    · simp [part]
    · simp only [id, Nat.add_sub_cancel, one_mul, Nat.cast_add, Nat.cast_one, Pi.pow_apply]
      have hd : 2 * ((n : ℝ) + 1) ≠ 0 := by positivity
      have hq : (1 + u ^ 2) * (1 / (1 + u ^ 2)) = 1 := by field_simp
      have he : -(2 * u) / (1 + u ^ 2) ^ 2 = -(2 * u) * (1 / (1 + u ^ 2)) ^ 2 := by field_simp
      rw [he]
      generalize 1 / (1 + u ^ 2) = q at hq
      rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hd]
      linear_combination (-(2 * ((n : ℝ) + 1)) * q ^ (n + 1)) * hq

/-- **`lump`** is the mass inside `u` of `1/(1 + u²)⁸`, over 4π. -/
theorem lump_deriv (u : ℝ) : HasDerivAt (fun u ↦ part 6 u - part 7 u) (u ^ 2 * (1 / (1 + u ^ 2)) ^ 8) u := by
  have hp : (1 + u ^ 2) ≠ 0 := by positivity
  have hq : (1 + u ^ 2) * (1 / (1 + u ^ 2)) = 1 := by field_simp
  refine ((part_deriv 6 u).sub (part_deriv 7 u)).congr_deriv ?_
  generalize 1 / (1 + u ^ 2) = q at hq
  linear_combination (-q ^ 7) * hq

theorem lump_mass (u : ℝ) : ∫ x in (0 : ℝ)..u, x ^ 2 * (1 / (1 + x ^ 2)) ^ 8 = part 6 u - part 7 u := by
  have h0 : ∀ n, part n 0 = 0 := by intro n; induction n with | zero => simp [part] | succ n ih => simp [part, ih]
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ lump_deriv x), h0, h0, sub_zero, sub_zero]
  refine Continuous.intervalIntegrable ?_ _ _
  have : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x ↦ by positivity
  fun_prop (disch := assumption)

/-! ### Dark matter with one warmth -/

/-- **Pressure against the pull.** With `h' = -g/σ²`, the density `ρ₀ e^h` has the pressure `ρσ²` whose slope holds the weight `ρ g`. -/
theorem warm_rests {h g : ℝ → ℝ} {σ r : ℝ} (hσ : σ ≠ 0) (hh : HasDerivAt h (-(g r) / σ ^ 2) r) (ρ : ℝ) :
    HasDerivAt (fun r ↦ ρ * exp (h r) * σ ^ 2) (-(ρ * exp (h r) * g r)) r := by
  convert (hh.exp.const_mul ρ).mul_const (σ ^ 2) using 1
  field_simp

/-- The one with `ρ = σ²/(2πGr²)`: the mass inside is `2σ²r/G`, it rests, and every orbit in it has `v² = 2σ²`. -/
theorem warm_flat {G σ r : ℝ} (hG : 0 < G) (hσ : σ ≠ 0) (hr : 0 < r) :
    HasDerivAt (fun r ↦ 2 * σ ^ 2 * r / G) (4 * π * r ^ 2 * (σ ^ 2 / (2 * π * G * r ^ 2))) r ∧
    HasDerivAt (fun r ↦ -2 * log r) (-(G * (2 * σ ^ 2 * r / G) / r ^ 2) / σ ^ 2) r ∧ G * (2 * σ ^ 2 * r / G) / r = 2 * σ ^ 2 := by
  refine ⟨?_, ?_, by field_simp⟩
  · exact (((hasDerivAt_id' r).const_mul (2 * σ ^ 2)).div_const G).congr_deriv (by field_simp; ring)
  · convert (hasDerivAt_log hr.ne').const_mul (-2) using 1
    field_simp

/-! ### A graviton with a mass -/

theorem fading_pos {x : ℝ} (hx : 0 ≤ x) : 0 < fading x := by unfold fading; positivity

/-- It only ever takes away. -/
theorem fading_le (x : ℝ) : fading x ≤ 1 := by
  have h := add_one_le_exp x
  rw [fading, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos x)]
  linarith

/-- And for a `λ` far longer than the orbit it takes away next to nothing: no more than `x²/2` of the pull, with `x = r/λ`. -/
theorem fading_near {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ fading x := by
  -- The two agree at 0, and the slope of the difference, `x (1 - e^(-x))`, is nowhere below 0.
  have hd (t : ℝ) : HasDerivAt (fun t ↦ fading t - (1 - t ^ 2 / 2)) (t * (1 - exp (-t))) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ exp (-t)) (exp (-t) * -1) t := (hasDerivAt_neg t).exp
    have h3 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2) (-(2 * t / 2)) t := by simpa using ((hasDerivAt_pow 2 t).div_const 2).const_sub 1
    exact ((h1.mul h2).sub h3).congr_deriv (by ring)
  have hm : MonotoneOn (fun t ↦ fading t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have : exp (-t) ≤ 1 := exp_le_one_iff.2 (by linarith [Set.mem_Ioi.1 ht])
    exact mul_nonneg (le_of_lt ht) (by linarith)
  have := hm Set.self_mem_Ici hx hx
  simp only [fading, add_zero, neg_zero, exp_zero, mul_one] at this ⊢
  norm_num at this
  linarith

/-- `sinh y/y` grows with `y`. -/
lemma sinhc_mono {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) : sinh y / y ≤ sinh x / x := by
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t ↦ sinh t / t) ((cosh t * t - sinh t * 1) / t ^ 2) t := (hasDerivAt_sinh t).div (hasDerivAt_id t) ht.ne'
  have hm : MonotoneOn (fun t ↦ sinh t / t) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    have ht : 0 < t := interior_subset ht
    rw [(hd t ht).deriv]
    exact div_nonneg (by linarith [lean_nonneg ht.le]) (by positivity)
  exact hm hy (hy.trans_le hyx) hyx
where
  /-- `lean = x cosh x - sinh x` is nowhere below 0. -/
  lean_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * cosh x - sinh x := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ t * cosh t - sinh t) (t * sinh t) t := by
      exact (((hasDerivAt_id' t).mul (hasDerivAt_cosh t)).sub (hasDerivAt_sinh t)).congr_deriv (by ring)
    have hm : MonotoneOn (fun t ↦ t * cosh t - sinh t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Ici] at ht
      rw [(hd t).deriv]
      exact mul_nonneg (le_of_lt ht) (sinh_nonneg_iff.2 (le_of_lt ht))
    simpa using hm Set.self_mem_Ici hx hx

/-- A shell within the orbit pulls no harder than Newton's. -/
theorem shell_le {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) : fading x * (sinh y / y) ≤ 1 := by
  have hx := hy.trans_le hyx
  refine (mul_le_mul_of_nonneg_left (sinhc_mono hy hyx) (fading_pos hx.le).le).trans ?_
  -- `(1 + x) e^(-x) sinh x ≤ x` is `1 - x ≤ (1 + x) e^(-2x)`.
  have hd (t : ℝ) : HasDerivAt (fun t ↦ (1 + t) * exp (-(2 * t)) - (1 - t)) (1 - (1 + 2 * t) * exp (-(2 * t))) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ exp (-(2 * t))) (exp (-(2 * t)) * -(2 * 1)) t := ((hasDerivAt_id t).const_mul 2).neg.exp
    have h3 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    convert (h1.mul h2).sub h3 using 1
    ring
  have hm : MonotoneOn (fun t ↦ (1 + t) * exp (-(2 * t)) - (1 - t)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hd t).deriv]
    have := fading_le (2 * t)
    rw [fading] at this
    linarith
  have h := hm Set.self_mem_Ici hx.le hx.le
  norm_num at h
  have he : exp (-x) * sinh x = (1 - exp (-(2 * x))) / 2 := by
    rw [sinh_eq, show -(2 * x) = -x + -x by ring, exp_add]
    have : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    linear_combination this / 2
  rw [fading, mul_div_assoc', div_le_one hx, mul_assoc, he]
  linarith

/-- **A graviton with a mass never makes an orbit faster.** For any shells within the orbit (`y ≤ x`) and any beyond it (`z`), what `faded` adds up is no more than Newton's `GM/r`. -/
theorem faded_le {ι κ : Type*} (S : Finset ι) (T : Finset κ) {x G r : ℝ} (hG : 0 < G) (hr : 0 < r) (hx : 0 ≤ x) (M y : ι → ℝ) (N z : κ → ℝ)
    (hM : ∀ i ∈ S, 0 ≤ M i) (hy : ∀ i ∈ S, 0 < y i ∧ y i ≤ x) (hN : ∀ j ∈ T, 0 ≤ N j) (hz : ∀ j ∈ T, 0 < z j) :
    G / r * (fading x * ∑ i ∈ S, M i * (sinh (y i) / y i) - (x * cosh x - sinh x) * ∑ j ∈ T, N j * (exp (-(z j)) / z j)) ≤ G * (∑ i ∈ S, M i) / r := by
  have h1 : fading x * ∑ i ∈ S, M i * (sinh (y i) / y i) ≤ ∑ i ∈ S, M i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have := mul_le_mul_of_nonneg_left (shell_le (hy i hi).1 (hy i hi).2) (hM i hi)
    linarith
  have h2 : 0 ≤ (x * cosh x - sinh x) * ∑ j ∈ T, N j * (exp (-(z j)) / z j) :=
    mul_nonneg (sinhc_mono.lean_nonneg hx) (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hN j hj) (div_nonneg (exp_pos _).le (hz j hj).le))
  calc _ ≤ G / r * ∑ i ∈ S, M i := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

/-! ### A scalar field -/

/-- `boost`, for the mass `m` inside the hidden part and `M` inside the orbit: Newton's pull, and `α` times that of the mass between the two. -/
theorem boost_eq {G M r : ℝ} (hM : M ≠ 0) (α m : ℝ) : G * M / r * (1 + α * (1 - m / M)) = G * M / r + α * (G * (M - m) / r) := by field_simp

theorem boost_le {α m M : ℝ} (hα : 0 ≤ α) (hm : 0 ≤ m) (hM : 0 < M) (hmM : m ≤ M) : 1 ≤ 1 + α * (1 - m / M) ∧ 1 + α * (1 - m / M) ≤ 1 + α := by
  have h1 : 0 ≤ m / M := by positivity
  have h2 : m / M ≤ 1 := (div_le_one hM).2 hmM
  constructor <;> nlinarith

/-- So no orbit is more than `√(1 + α)` times as fast as with Newton's gravity. -/
theorem scalar_speed {α m M s : ℝ} (hα : 0 ≤ α) (hm : 0 ≤ m) (hM : 0 < M) (hmM : m ≤ M) (hs : 0 ≤ s) : √(s * (1 + α * (1 - m / M))) ≤ √(1 + α) * √s := by
  rw [← sqrt_mul (by positivity), mul_comm (1 + α)]
  exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (boost_le hα hm hM hmM).2 hs)

/-! ### One more dimension -/

/-- **The tower.** Each wave around the circle carries gravity as a graviton with a mass, twice for each number of nodes. Together they make `coth (x/2)` of a point's potential. -/
theorem tower {x : ℝ} (hx : 0 < x) : HasSum (fun n : ℕ ↦ 2 * exp (-((n + 1 : ℕ) * x))) (cosh (x / 2) / sinh (x / 2) - 1) := by
  have hq : exp (-x) < 1 := exp_lt_one_iff.2 (by linarith)
  have h := ((hasSum_geometric_of_lt_one (exp_pos (-x)).le hq).mul_left (exp (-x))).mul_left 2
  have hs : (0 : ℝ) < sinh (x / 2) := sinh_pos_iff.2 (by linarith)
  convert h using 1
  · funext n
    rw [← exp_nat_mul, ← exp_add]
    push_cast
    ring_nf
  · have h1 : (1 - exp (-x)) ≠ 0 := by linarith
    have he : exp (-x) = exp (-(x / 2)) * exp (-(x / 2)) := by rw [← exp_add]; ring_nf
    have hi : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add]; simp
    rw [div_sub_one hs.ne', div_eq_iff hs.ne', cosh_eq, sinh_eq, ← sub_eq_zero]
    field_simp
    rw [he]
    linear_combination (-2 * exp (-(x / 2))) * hi

/-- `rolled(x)`, for `x = r/R` with the radius `R` of the circle. -/
noncomputable def rolled (x : ℝ) : ℝ := cosh (x / 2) / sinh (x / 2) + x / 2 / sinh (x / 2) ^ 2

theorem rolled_right {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (G M : ℝ) :
    r * deriv (fun r ↦ -(G * M * (cosh (r / R / 2) / sinh (r / R / 2) / r))) r = G * M / r * rolled (r / R) := by
  have h0 : HasDerivAt (fun r ↦ r / R / 2) (1 / R / 2) r := ((hasDerivAt_id r).div_const R).div_const 2
  have hs : sinh (r / R / 2) ≠ 0 := (sinh_pos_iff.2 (by positivity)).ne'
  have h := (h0.cosh.fun_div h0.sinh hs).fun_div (hasDerivAt_id' r) hr.ne'
  rw [(h.const_mul (G * M)).fun_neg.deriv, rolled]
  have hc := cosh_sq (r / R / 2)
  field_simp
  rw [div_div] at hc
  linear_combination (G * M * r) * hc

/-- For an orbit larger than the circle, `1 ≤ x`, it is Newton's to within `(4 + 6x) e^(-x)`. With `x` above `10²⁴`, as in a galaxy, there is nothing left to see. -/
theorem rolled_near {x : ℝ} (hx : 1 ≤ x) : 1 ≤ rolled x ∧ rolled x ≤ 1 + (4 + 6 * x) * exp (-x) := by
  have hs : 0 < sinh (x / 2) := sinh_pos_iff.2 (by linarith)
  have hcs : sinh (x / 2) < cosh (x / 2) := sinh_lt_cosh _
  set q := exp (-x) with hq
  have hq0 : 0 < q := exp_pos _
  have hq1 : q ≤ 2 / 5 := by
    have h1 : q ≤ exp (-1) := exp_le_exp.2 (by linarith)
    have h2 : exp (-1) ≤ 2 / 5 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
      have := quadratic_le_exp_of_nonneg (x := 1) (by norm_num)
      norm_num at this ⊢
      linarith
    linarith
  -- Everything in `q`: `coth (x/2) = (1 + q)/(1 - q)` and `1/sinh² (x/2) = 4q/(1 - q)²`.
  have hi : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add]; simp
  have he : q = exp (-(x / 2)) * exp (-(x / 2)) := by rw [hq, ← exp_add]; ring_nf
  have hp := exp_pos (x / 2)
  have hsq : sinh (x / 2) = exp (x / 2) * (1 - q) / 2 := by rw [sinh_eq, he]; linear_combination (exp (-(x / 2)) / 2) * hi
  have hcq : cosh (x / 2) = exp (x / 2) * (1 + q) / 2 := by rw [cosh_eq, he]; linear_combination (-exp (-(x / 2)) / 2) * hi
  have hpp : exp (x / 2) ^ 2 * q = 1 := by rw [he]; linear_combination (exp (x / 2) * exp (-(x / 2)) + 1) * hi
  have h1q : 0 < 1 - q := by linarith
  have hform : rolled x = (1 + q) / (1 - q) + 2 * x * q / (1 - q) ^ 2 := by
    rw [rolled, hcq, hsq]
    field_simp
    linear_combination (-2 * x) * hpp
  rw [hform]
  constructor
  · have : 1 ≤ (1 + q) / (1 - q) := by rw [le_div_iff₀ h1q]; linarith
    have : 0 ≤ 2 * x * q / (1 - q) ^ 2 := by positivity
    linarith
  · have h2 : (1 + q) / (1 - q) ≤ 1 + 4 * q := by rw [div_le_iff₀ h1q]; nlinarith
    have h3 : 2 * x * q / (1 - q) ^ 2 ≤ 6 * x * q := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 / 3 ≤ (1 - q) ^ 2 := by nlinarith
      have : 0 ≤ x * q := by positivity
      nlinarith
    linarith

/-! ### MOND -/

/-- `mond(g, a₀)`. -/
noncomputable def mond (g a : ℝ) : ℝ := g / (1 - exp (-√(g / a)))

lemma mond_den {g a : ℝ} (hg : 0 < g) (ha : 0 < a) : 0 < 1 - exp (-√(g / a)) := by
  have : 0 < √(g / a) := sqrt_pos.2 (by positivity)
  have := exp_lt_one_iff.2 (show -√(g / a) < 0 by linarith)
  linarith

/-- Never below Newton's pull, nor below `√(g a₀)`. -/
theorem mond_ge {g a : ℝ} (hg : 0 < g) (ha : 0 < a) : g ≤ mond g a ∧ √(g * a) ≤ mond g a := by
  have hd := mond_den hg ha
  set s := √(g / a) with hs
  have hss : g = a * s ^ 2 := by rw [hs, sq_sqrt (by positivity)]; field_simp
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  constructor
  · rw [mond, le_div_iff₀ hd]
    nlinarith [exp_pos (-s)]
  · have h1 : √(g * a) = a * s := by rw [hss, show a * s ^ 2 * a = (a * s) ^ 2 by ring, sqrt_sq (by positivity)]
    rw [mond, le_div_iff₀ hd, h1]
    have := add_one_le_exp (-s)
    have h2 : 1 - exp (-s) ≤ s := by linarith
    calc a * s * (1 - exp (-s)) ≤ a * s * s := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = g := by rw [hss]; ring

/-- And never above the two together. -/
theorem mond_le {g a : ℝ} (hg : 0 < g) (ha : 0 < a) : mond g a ≤ g + √(g * a) := by
  have hd := mond_den hg ha
  set s := √(g / a) with hs
  have hss : g = a * s ^ 2 := by rw [hs, sq_sqrt (by positivity)]; field_simp
  have hs0 : 0 < s := sqrt_pos.2 (by positivity)
  have h1 : √(g * a) = a * s := by rw [hss, show a * s ^ 2 * a = (a * s) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [mond, div_le_iff₀ hd, h1]
  have h := fading_le s
  rw [fading] at h
  have : 0 ≤ a * s * (1 - (1 + s) * exp (-s)) := mul_nonneg (by positivity) (by linarith)
  rw [hss]
  nlinarith

/-- **No orbit around a mass is slower than the flat speed**, however far out: `v² = r g ≥ √(GMa₀)`. -/
theorem mond_floor {G M r a : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) (ha : 0 < a) : √(G * M * a) ≤ r * mond (G * M / r ^ 2) a := by
  have h := (mond_ge (g := G * M / r ^ 2) (a := a) (by positivity) ha).2
  have : √(G * M / r ^ 2 * a) = √(G * M * a) / r := by
    rw [show G * M / r ^ 2 * a = G * M * a / r ^ 2 by ring, sqrt_div (by positivity), sqrt_sq hr.le]
  rw [this, div_le_iff₀ hr] at h
  linarith

theorem mond_roof {G M r a : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) (ha : 0 < a) : r * mond (G * M / r ^ 2) a ≤ G * M / r + √(G * M * a) := by
  have h := mul_le_mul_of_nonneg_left (mond_le (g := G * M / r ^ 2) (a := a) (by positivity) ha) hr.le
  have : √(G * M / r ^ 2 * a) = √(G * M * a) / r := by
    rw [show G * M / r ^ 2 * a = G * M * a / r ^ 2 by ring, sqrt_div (by positivity), sqrt_sq hr.le]
  rw [this] at h
  convert h using 1
  field_simp

/-- **MOND far out**: `v² → √(GMa₀)`, so `v⁴ = GMa₀`, the same speed at every distance and the fourth power of it in step with the mass. -/
theorem deep {G M a : ℝ} (hG : 0 < G) (hM : 0 < M) (ha : 0 < a) :
    Tendsto (fun r ↦ (r * mond (G * M / r ^ 2) a) ^ 2) atTop (𝓝 (G * M * a)) := by
  have h1 : Tendsto (fun r ↦ G * M / r + √(G * M * a)) atTop (𝓝 (0 + √(G * M * a))) := (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  rw [zero_add] at h1
  have h2 : Tendsto (fun r ↦ r * mond (G * M / r ^ 2) a) atTop (𝓝 √(G * M * a)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with r hr using mond_floor hG hM hr ha
    · filter_upwards [eventually_gt_atTop 0] with r hr using mond_roof hG hM hr ha
  have := h2.pow 2
  rwa [sq_sqrt (by positivity)] at this

end QMKitChecks.Galaxy
