/-
Light through filters and wave plates in a row: `filter`, `plate`, `stages`, `ladder` and `chance` in `demos/parts/polarisers.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Filters and wave plates

The lab keeps the light as four numbers, its Stokes vector: the power, and what there is of it along 0°, along 45° and in the circle. Here the field has two complex
parts, `x` along the horizontal and `y` along the vertical. A filter takes the part along its axis and leaves the part across it, and a plate holds the part along
its slow axis back. Angles are in radians.

* `filter_right`, `plate_right` : **what the code does to the four numbers is what a filter and a plate do to the field**, also a filter that is not perfect.
* `filter_mix`, `plate_mix` : both are linear, so the same holds for any mixture of fields, and `plain_mix` says that unpolarised light is one.
* `malus`, `filter_axis` : a perfect filter lets cos² of the angle through, and what comes out is polarised along its axis, whatever went in.
* `row_eq` : behind perfect filters at any angles there is half the power times the product of these cos².
* `crossed`, `three`, `eighth` : none, `sin²(2θ)/8` and an eighth.
* `ladder_least`, `ladder_limit` : `N` equal steps from 0° to 90° keep at least `1 - π²/4N` of what the first filter leaves, and in the limit all of it.
* `half_wave`, `quarter_wave`, `round_half` : a half-wave plate mirrors the direction at its fast axis, a quarter-wave plate at 45° makes the light go round, and of
  that every filter lets half through.
* `plate_back`, `plate_across` : a plate can be undone, also by another one like it that is turned by 90°.
* `split_whole`, `split_linear`, `split_steer` : a polarising beam splitter at the end loses nothing, shares the light by cos² and sin², and can stay where it is while a half-wave plate turns the light.
* `chance_unit`, `photons` : what the lab takes for a photon's chance at each piece is one, and the product of these chances is the share of the bright beam.
* `no_sieve` : if filters only sorted the light by what it brings along, a third one could not open two that are crossed.
-/

namespace QMKitChecks.Polarisers

open Real Finset

/-- The state of the light, `[s0, s1, s2, s3]`. -/
@[ext] structure Light where
  s0 : ℝ
  s1 : ℝ
  s2 : ℝ
  s3 : ℝ

/-- Two states mixed with weights. -/
def mix (a b : ℝ) (s t : Light) : Light := ⟨a * s.s0 + b * t.s0, a * s.s1 + b * t.s1, a * s.s2 + b * t.s2, a * s.s3 + b * t.s3⟩
/-- A state with its power changed. -/
def times (a : ℝ) (s : Light) : Light := ⟨a * s.s0, a * s.s1, a * s.s2, a * s.s3⟩

/-- `light("plain")` and `light("linear", θ)`. -/
def plain : Light := ⟨1, 0, 0, 0⟩
noncomputable def linear (θ : ℝ) : Light := ⟨1, cos (2 * θ), sin (2 * θ), 0⟩

/-- `filter`, line by line. -/
noncomputable def filter (s : Light) (θ passes leaks : ℝ) : Light :=
  let along := s.s1 * cos (2 * θ) + s.s2 * sin (2 * θ)
  let across := s.s2 * cos (2 * θ) - s.s1 * sin (2 * θ)
  let both := √(passes * leaks)
  let a := ((passes - leaks) * s.s0 + (passes + leaks) * along) / 2
  ⟨((passes + leaks) * s.s0 + (passes - leaks) * along) / 2, a * cos (2 * θ) - both * across * sin (2 * θ), a * sin (2 * θ) + both * across * cos (2 * θ), both * s.s3⟩

/-- `plate`, line by line. -/
noncomputable def plate (s : Light) (θ delay : ℝ) : Light :=
  let along := s.s1 * cos (2 * θ) + s.s2 * sin (2 * θ)
  let across := s.s2 * cos (2 * θ) - s.s1 * sin (2 * θ)
  let b := across * cos delay - s.s3 * sin delay
  ⟨s.s0, along * cos (2 * θ) - b * sin (2 * θ), along * sin (2 * θ) + b * cos (2 * θ), across * sin delay + s.s3 * cos delay⟩

/-- A perfect filter. -/
noncomputable def pass (s : Light) (θ : ℝ) : Light := filter s θ 1 0

/-! ### The field -/

/-- The four numbers of a field `a + bi` along the horizontal and `u + vi` along the vertical. The last is above 0 if the vertical part is behind, for a field
`Re(J exp(i(kx − ωt)))`, and then it goes anticlockwise for someone who faces the light. -/
def stokes (x y : ℂ) : Light :=
  ⟨Complex.normSq x + Complex.normSq y, Complex.normSq x - Complex.normSq y, 2 * (star x * y).re, 2 * (star x * y).im⟩

/-- What gets through a filter: the parts along and across its axis, each made smaller by a real factor. -/
def filterField (c s p l : ℝ) (x y : ℂ) : ℂ × ℂ :=
  let along := x * c + y * s
  let across := y * c - x * s
  (p * along * c - l * across * s, p * along * s + l * across * c)

/-- What a plate does: the part across the fast axis gains a phase `z`. -/
def plateField (c s : ℝ) (z : ℂ) (x y : ℂ) : ℂ × ℂ :=
  let along := x * c + y * s
  let across := y * c - x * s
  (along * c - z * across * s, along * s + z * across * c)

/-- **The four numbers behind a filter are those of the field behind it**, for a filter that lets the share `passes` of the power through along its axis and `leaks` across it. -/
theorem filter_right (x y : ℂ) (θ : ℝ) {passes leaks : ℝ} (hp : 0 ≤ passes) (hl : 0 ≤ leaks) :
    stokes (filterField (cos θ) (sin θ) (√passes) (√leaks) x y).1 (filterField (cos θ) (sin θ) (√passes) (√leaks) x y).2 = filter (stokes x y) θ passes leaks := by
  obtain ⟨a, b⟩ := x
  obtain ⟨u, v⟩ := y
  have h := cos_sq_add_sin_sq θ
  have ep : √passes ^ 2 = passes := sq_sqrt hp
  have el : √leaks ^ 2 = leaks := sq_sqrt hl
  simp only [filter, sqrt_mul hp, cos_two_mul', sin_two_mul]
  generalize √passes = p at *
  generalize √leaks = l at *
  generalize cos θ = c at *
  generalize sin θ = s at *
  subst ep el
  ext <;> simp [stokes, filterField, Complex.normSq_apply]
  · linear_combination ((2*a^2*c^2*p^2 + 2*a^2*l^2*s^2 + a^2*l^2 + a^2*p^2 - 4*a*c*l^2*s*u + 4*a*c*p^2*s*u + 2*b^2*c^2*p^2 + 2*b^2*l^2*s^2 + b^2*l^2 + b^2*p^2 - 4*b*c*l^2*s*v + 4*b*c*p^2*s*v + 2*c^2*l^2*u^2 + 2*c^2*l^2*v^2 + l^2*u^2 + l^2*v^2 + 2*p^2*s^2*u^2 + 2*p^2*s^2*v^2 + p^2*u^2 + p^2*v^2)/2) * h
  · linear_combination (-(-c + s)*(c + s)*(-l + p)*(l + p)*(a^2 + b^2 + u^2 + v^2)/2) * h
  · linear_combination (c*s*(-l + p)*(l + p)*(a^2 + b^2 + u^2 + v^2)) * h
  · linear_combination (-2*l*p*(-a*v + b*u)*(c^2 + s^2 + 1)) * h

/-- **The same for a wave plate**, whose slow axis comes out later by `delay`. -/
theorem plate_right (x y : ℂ) (θ delay : ℝ) :
    stokes (plateField (cos θ) (sin θ) ⟨cos delay, sin delay⟩ x y).1 (plateField (cos θ) (sin θ) ⟨cos delay, sin delay⟩ x y).2 = plate (stokes x y) θ delay := by
  obtain ⟨a, b⟩ := x
  obtain ⟨u, v⟩ := y
  have h := cos_sq_add_sin_sq θ
  have k := cos_sq_add_sin_sq delay
  simp only [plate, cos_two_mul', sin_two_mul]
  generalize cos θ = c at *
  generalize sin θ = s at *
  generalize cos delay = cd at *
  generalize sin delay = sd at *
  ext <;> simp [stokes, plateField, Complex.normSq_apply]
  · linear_combination (a^2*c^2 + a^2*cd^2*s^2 + a^2*s^2*sd^2 + a^2 - 2*a*c*cd^2*s*u - 2*a*c*s*sd^2*u + 2*a*c*s*u + b^2*c^2 + b^2*cd^2*s^2 + b^2*s^2*sd^2 + b^2 - 2*b*c*cd^2*s*v - 2*b*c*s*sd^2*v + 2*b*c*s*v + c^2*cd^2*u^2 + c^2*cd^2*v^2 + c^2*sd^2*u^2 + c^2*sd^2*v^2 + cd^2*u^2 + cd^2*v^2 + s^2*u^2 + s^2*v^2 + sd^2*u^2 + sd^2*v^2) * h + (a^2*s^2 - 2*a*c*s*u + b^2*s^2 - 2*b*c*s*v - s^2*u^2 - s^2*v^2 + u^2 + v^2) * k
  · linear_combination (-a^2*cd^2*s^2 - a^2*s^2*sd^2 + a^2*s^2 + 2*a*c*cd^2*s*u + 2*a*c*s*sd^2*u + 4*a*c*s*sd*v - 2*a*c*s*u - b^2*cd^2*s^2 - b^2*s^2*sd^2 + b^2*s^2 + 2*b*c*cd^2*s*v + 2*b*c*s*sd^2*v - 4*b*c*s*sd*u - 2*b*c*s*v - c^2*cd^2*u^2 - c^2*cd^2*v^2 - c^2*sd^2*u^2 - c^2*sd^2*v^2 + c^2*u^2 + c^2*v^2 + 2*cd^2*s^2*u^2 + 2*cd^2*s^2*v^2 - cd^2*u^2 - cd^2*v^2 + 2*s^2*sd^2*u^2 + 2*s^2*sd^2*v^2 - 2*s^2*u^2 - 2*s^2*v^2 - sd^2*u^2 - sd^2*v^2 + u^2 + v^2) * h + (-(2*s^2 - 1)*(-a^2*s^2 + 2*a*c*s*u - b^2*s^2 + 2*b*c*s*v + s^2*u^2 + s^2*v^2 - u^2 - v^2)) * k
  · linear_combination (2*(-a*c^2*sd*v + 2*a*cd^2*s^2*u + 2*a*s^2*sd^2*u + a*s^2*sd*v - 2*a*s^2*u + b*c^2*sd*u + 2*b*cd^2*s^2*v + 2*b*s^2*sd^2*v - b*s^2*sd*u - 2*b*s^2*v - c*cd^2*s*u^2 - c*cd^2*s*v^2 - c*s*sd^2*u^2 - c*s*sd^2*v^2 + c*s*u^2 + c*s*v^2)) * h + (-2*s*(a^2*c*s^2 + 2*a*s^3*u - 2*a*s*u + b^2*c*s^2 + 2*b*s^3*v - 2*b*s*v - c*s^2*u^2 - c*s^2*v^2 + c*u^2 + c*v^2)) * k
  · linear_combination (-2*(a^2*c*s*sd - a*c^2*cd*v - a*c^2*sd*u - a*cd*s^2*v - a*cd*v + a*s^2*sd*u + b^2*c*s*sd + b*c^2*cd*u - b*c^2*sd*v + b*cd*s^2*u + b*cd*u + b*s^2*sd*v - c*s*sd*u^2 - c*s*sd*v^2)) * h

/-- A filter does to a mixture what it does to each part. -/
theorem filter_mix (a b : ℝ) (s t : Light) (θ passes leaks : ℝ) :
    filter (mix a b s t) θ passes leaks = mix a b (filter s θ passes leaks) (filter t θ passes leaks) := by
  ext <;> simp only [filter, mix] <;> ring

/-- And so does a plate. -/
theorem plate_mix (a b : ℝ) (s t : Light) (θ delay : ℝ) : plate (mix a b s t) θ delay = mix a b (plate s θ delay) (plate t θ delay) := by
  ext <;> simp only [plate, mix] <;> ring

/-- Unpolarised light is half of it along any direction and half across it. -/
theorem plain_mix (θ : ℝ) : plain = mix (1 / 2) (1 / 2) (linear θ) (linear (θ + π / 2)) := by
  ext <;> simp [plain, mix, linear, mul_add, mul_div_cancel₀, cos_add_pi, sin_add_pi]; norm_num

/-- `linear θ` is a field along θ. -/
theorem linear_field (θ : ℝ) : stokes (cos θ : ℂ) (sin θ : ℂ) = linear θ := by
  have h := cos_sq_add_sin_sq θ
  ext <;> simp [stokes, linear, cos_two_mul', sin_two_mul, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> nlinarith

/-! ### Perfect filters -/

/-- What comes out is polarised along the axis, whatever went in. -/
theorem filter_axis (s : Light) (θ : ℝ) : pass s θ = times (pass s θ).s0 (linear θ) := by
  ext <;> simp [pass, filter, times, linear]

/-- **Malus's law**: light along φ gets through a filter at θ with cos² of the angle between them. -/
theorem malus (φ θ : ℝ) : (pass (linear φ) θ).s0 = cos (θ - φ) ^ 2 := by
  have e : cos (2 * φ) * cos (2 * θ) + sin (2 * φ) * sin (2 * θ) = cos (2 * (θ - φ)) := by rw [mul_sub, cos_sub]; ring
  have d := cos_two_mul (θ - φ)
  simp only [pass, filter, linear]
  linear_combination (1 / 2) * e + (1 / 2) * d

/-- Half of unpolarised light gets through, at any angle. -/
theorem plain_half (θ : ℝ) : (pass plain θ).s0 = 1 / 2 := by simp [pass, filter, plain]

theorem pass_times (a : ℝ) (s : Light) (θ : ℝ) : pass (times a s) θ = times a (pass s θ) := by
  ext <;> simp only [pass, filter, times] <;> ring

/-- The light behind the first `n + 1` of a row of perfect filters at the angles `a 0`, `a 1`, …, with unpolarised light in front. -/
noncomputable def row (a : ℕ → ℝ) : ℕ → Light
  | 0 => pass plain (a 0)
  | n + 1 => pass (row a n) (a (n + 1))

/-- **Behind a row of perfect filters there is half the power times the product of cos² of the angles from each to the next**, polarised along the last. -/
theorem row_eq (a : ℕ → ℝ) (n : ℕ) : row a n = times (1 / 2 * ∏ i ∈ range n, cos (a (i + 1) - a i) ^ 2) (linear (a n)) := by
  induction n with
  | zero => rw [row, filter_axis, plain_half]; simp
  | succ n ih => rw [row, ih, pass_times, filter_axis (linear (a n)), malus, prod_range_succ]; ext <;> simp only [times] <;> ring

/-- Two crossed filters let nothing through. -/
theorem crossed : (pass (pass plain 0) (π / 2)).s0 = 0 := by
  rw [filter_axis plain, pass_times, times, malus, sub_zero, cos_pi_div_two]; simp

/-- With a third one at θ between them, `sin²(2θ)/8` gets through. -/
theorem three (θ : ℝ) : (pass (pass (pass plain 0) θ) (π / 2)).s0 = sin (2 * θ) ^ 2 / 8 := by
  rw [filter_axis plain, pass_times, filter_axis (linear 0), pass_times, pass_times]
  simp only [times, malus, plain_half, sub_zero, cos_pi_div_two_sub, sin_two_mul]
  ring

/-- **At 45° that is an eighth**, and no other angle gives more. -/
theorem eighth : (pass (pass (pass plain 0) (π / 4)) (π / 2)).s0 = 1 / 8 := by
  rw [three, show 2 * (π / 4) = π / 2 by ring, sin_pi_div_two]; norm_num
theorem eighth_most (θ : ℝ) : (pass (pass (pass plain 0) θ) (π / 2)).s0 ≤ 1 / 8 := by rw [three]; linarith [sin_sq_le_one (2 * θ)]

/-- The angles of `ladder`: from 0 to 90° in `N` equal steps, which are `between + 1`. -/
noncomputable def rung (N : ℕ) (i : ℕ) : ℝ := π / 2 * i / N

/-- What gets through a ladder. -/
theorem ladder_eq (N : ℕ) : (row (rung N) N).s0 = 1 / 2 * (cos (π / (2 * N)) ^ 2) ^ N := by
  have e (i : ℕ) : cos (rung N (i + 1) - rung N i) ^ 2 = cos (π / (2 * N)) ^ 2 := by
    congr 2
    rcases eq_or_ne N 0 with rfl | h
    · simp [rung]
    · have : (N : ℝ) ≠ 0 := by exact_mod_cast h
      simp only [rung]; push_cast; field_simp; ring
  rw [row_eq, times, prod_congr rfl fun i _ => e i]
  simp [linear]

/-- **`N` steps keep at least `1 - π²/4N` of the half that the first filter leaves.** -/
theorem ladder_least {N : ℕ} (h : 0 < N) : 1 / 2 * (1 - π ^ 2 / (4 * N)) ≤ (row (rung N) N).s0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast h
  rw [ladder_eq]
  have small : 1 - (π / (2 * N)) ^ 2 ≤ cos (π / (2 * N)) ^ 2 := by
    have := sin_sq_le_sq (x := π / (2 * N))
    linarith [cos_sq_add_sin_sq (π / (2 * N))]
  have grow : 1 - π ^ 2 / (4 * N) ≤ (1 + (cos (π / (2 * N)) ^ 2 - 1)) ^ N := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [sq_nonneg (cos (π / (2 * N)))]) N)
    have : π ^ 2 / (4 * N) = N * (π / (2 * N)) ^ 2 := by field_simp; ring
    rw [this]; nlinarith
  rw [show 1 + (cos (π / (2 * N)) ^ 2 - 1) = cos (π / (2 * N)) ^ 2 by ring] at grow
  linarith

/-- **With ever more steps all of that half gets through.** -/
theorem ladder_limit : Filter.Tendsto (fun N : ℕ => (row (rung N) N).s0) Filter.atTop (nhds (1 / 2)) := by
  have low : Filter.Tendsto (fun N : ℕ => 1 / 2 * (1 - π ^ 2 / 4 * (1 / (N : ℝ)))) Filter.atTop (nhds (1 / 2)) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (π ^ 2 / 4)).const_sub 1 |>.const_mul (1 / 2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with N h
    have := ladder_least h
    rwa [show π ^ 2 / (4 * (N : ℝ)) = π ^ 2 / 4 * (1 / N) by ring] at this
  · refine Filter.Eventually.of_forall fun N => ?_
    rw [ladder_eq]
    have := pow_le_one₀ (n := N) (sq_nonneg (cos (π / (2 * N)))) (cos_sq_le_one (π / (2 * N)))
    linarith

/-! ### Wave plates -/

/-- **A half-wave plate mirrors the direction at its fast axis.** -/
theorem half_wave (φ θ : ℝ) : plate (linear φ) θ π = linear (2 * θ - φ) := by
  have e1 : cos (2 * (2 * θ - φ)) = cos (2 * θ + (2 * θ - 2 * φ)) := by ring_nf
  have e2 : sin (2 * (2 * θ - φ)) = sin (2 * θ + (2 * θ - 2 * φ)) := by ring_nf
  ext <;> simp [plate, linear, e1, e2, cos_add, sin_add, cos_sub, sin_sub]
  all_goals ring

/-- **A quarter-wave plate whose fast axis is 45° on from the light makes it go round**, clockwise for someone who faces it, with all of its power. -/
theorem quarter_wave (φ : ℝ) : plate (linear φ) (φ + π / 4) (π / 2) = ⟨1, 0, 0, -1⟩ := by
  have e : 2 * (φ + π / 4) = 2 * φ + π / 2 := by ring
  have h := cos_sq_add_sin_sq (2 * φ)
  ext <;> simp [plate, linear, e, cos_add_pi_div_two, sin_add_pi_div_two]
  · left; ring
  · left; ring
  · nlinarith

/-- Of light that goes round, every filter lets half through. -/
theorem round_half (c θ : ℝ) : (pass ⟨1, 0, 0, c⟩ θ).s0 = 1 / 2 := by simp [pass, filter]

theorem cos_sin_two (θ : ℝ) : cos (2 * θ) ^ 2 + sin (2 * θ) ^ 2 = 1 := cos_sq_add_sin_sq _

/-- A plate takes no power away and leaves the light as polarised as it was. -/
theorem plate_keeps (s : Light) (θ delay : ℝ) :
    (plate s θ delay).s0 = s.s0 ∧ (plate s θ delay).s1 ^ 2 + (plate s θ delay).s2 ^ 2 + (plate s θ delay).s3 ^ 2 = s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 := by
  refine ⟨rfl, ?_⟩
  have h := cos_sin_two θ
  have k := cos_sq_add_sin_sq delay
  simp only [plate]
  generalize cos (2 * θ) = c at *
  generalize sin (2 * θ) = d at *
  generalize cos delay = cd at *
  generalize sin delay = sd at *
  linear_combination ((s.s1 * c + s.s2 * d) ^ 2 + ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) ^ 2 + s.s1 ^ 2 + s.s2 ^ 2) * h + ((s.s2 * c - s.s1 * d) ^ 2 + s.s3 ^ 2) * k

/-- **What a plate has done can be undone**, by holding the other axis back as long. -/
theorem plate_back (s : Light) (θ delay : ℝ) : plate (plate s θ delay) θ (-delay) = s := by
  have h := cos_sin_two θ
  have k := cos_sq_add_sin_sq delay
  ext
  · rfl
  all_goals
    simp only [plate, cos_neg, sin_neg]
    generalize cos (2 * θ) = c at *
    generalize sin (2 * θ) = d at *
    generalize cos delay = cd at *
    generalize sin delay = sd at *
  · have e1 : ((s.s1 * c + s.s2 * d) * c - ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * d) * c + ((s.s1 * c + s.s2 * d) * d + ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * c) * d = s.s1 * c + s.s2 * d := by
      linear_combination (s.s1 * c + s.s2 * d) * h
    have e2 : ((s.s1 * c + s.s2 * d) * d + ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * c) * c - ((s.s1 * c + s.s2 * d) * c - ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * d) * d = (s.s2 * c - s.s1 * d) * cd - s.s3 * sd := by
      linear_combination ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * h
    rw [e1, e2]
    linear_combination s.s1 * h - (s.s2 * c - s.s1 * d) * d * k
  · have e1 : ((s.s1 * c + s.s2 * d) * c - ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * d) * c + ((s.s1 * c + s.s2 * d) * d + ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * c) * d = s.s1 * c + s.s2 * d := by
      linear_combination (s.s1 * c + s.s2 * d) * h
    have e2 : ((s.s1 * c + s.s2 * d) * d + ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * c) * c - ((s.s1 * c + s.s2 * d) * c - ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * d) * d = (s.s2 * c - s.s1 * d) * cd - s.s3 * sd := by
      linear_combination ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * h
    rw [e1, e2]
    linear_combination s.s2 * h + (s.s2 * c - s.s1 * d) * c * k
  · have e2 : ((s.s1 * c + s.s2 * d) * d + ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * c) * c - ((s.s1 * c + s.s2 * d) * c - ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * d) * d = (s.s2 * c - s.s1 * d) * cd - s.s3 * sd := by
      linear_combination ((s.s2 * c - s.s1 * d) * cd - s.s3 * sd) * h
    rw [e2]
    linear_combination s.s3 * k

/-- A plate that is turned by 90° does what the other one undoes, because its fast axis is where the slow one was. -/
theorem plate_quarter_turn (s : Light) (θ delay : ℝ) : plate s (θ + π / 2) delay = plate s θ (-delay) := by
  have e : 2 * (θ + π / 2) = 2 * θ + π := by ring
  ext <;> simp [plate, e, cos_add_pi, sin_add_pi] <;> ring

/-- So two plates that are alike, one at 90° to the other, leave the light as it was. -/
theorem plate_across (s : Light) (θ delay : ℝ) : plate (plate s θ delay) (θ + π / 2) delay = s := by rw [plate_quarter_turn, plate_back]

/-! ### The beam splitter -/

/-- **The two ways out of a polarising beam splitter add up to all that came in**, for any light and any angle, so no photon is lost and the chances of the two buckets are 1 in all. -/
theorem split_whole (s : Light) (θ : ℝ) : (pass s θ).s0 + (pass s (θ + π / 2)).s0 = s.s0 := by
  have e : 2 * (θ + π / 2) = 2 * θ + π := by ring
  simp only [pass, filter, e, cos_add_pi, sin_add_pi]
  ring

/-- Of light along φ the way ahead gets cos² and the way aside sin² of the angle between them. -/
theorem split_linear (φ θ : ℝ) : (pass (linear φ) θ).s0 = cos (θ - φ) ^ 2 ∧ (pass (linear φ) (θ + π / 2)).s0 = sin (θ - φ) ^ 2 := by
  refine ⟨malus φ θ, ?_⟩
  rw [malus, show θ + π / 2 - φ = θ - φ + π / 2 by ring, cos_add_pi_div_two, neg_sq]

/-- **To turn the light with a half-wave plate at θ is as good as to turn the splitter**, from χ to 2θ − χ. -/
theorem split_steer (φ θ χ : ℝ) : (pass (plate (linear φ) θ π) χ).s0 = (pass (linear φ) (2 * θ - χ)).s0 := by
  rw [half_wave, malus, malus, ← cos_neg]
  congr 2
  ring

/-! ### One photon at a time -/

/-- For light that can be, and a filter that adds none, what comes out is between nothing and all, so its share is a chance. -/
theorem chance_unit (s : Light) (θ : ℝ) {passes leaks : ℝ} (hs : 0 ≤ s.s0) (h : s.s1 ^ 2 + s.s2 ^ 2 + s.s3 ^ 2 ≤ s.s0 ^ 2)
    (hp : 0 ≤ passes ∧ passes ≤ 1) (hl : 0 ≤ leaks ∧ leaks ≤ 1) : 0 ≤ (filter s θ passes leaks).s0 ∧ (filter s θ passes leaks).s0 ≤ s.s0 := by
  have k := cos_sin_two θ
  have size : (s.s1 * cos (2 * θ) + s.s2 * sin (2 * θ)) ^ 2 ≤ s.s0 ^ 2 := by
    have : (s.s1 * cos (2 * θ) + s.s2 * sin (2 * θ)) ^ 2 + (s.s2 * cos (2 * θ) - s.s1 * sin (2 * θ)) ^ 2 = s.s1 ^ 2 + s.s2 ^ 2 := by linear_combination (s.s1 ^ 2 + s.s2 ^ 2) * k
    nlinarith [sq_nonneg (s.s2 * cos (2 * θ) - s.s1 * sin (2 * θ)), sq_nonneg s.s3]
  obtain ⟨low, high⟩ := abs_le.mp (abs_le_of_sq_le_sq size hs)
  simp only [filter]
  constructor <;> nlinarith [mul_nonneg hp.1 (by linarith : 0 ≤ s.s0 + (s.s1 * cos (2 * θ) + s.s2 * sin (2 * θ))), mul_nonneg hl.1 (by linarith : 0 ≤ s.s0 - (s.s1 * cos (2 * θ) + s.s2 * sin (2 * θ))),
    mul_nonneg (sub_nonneg.mpr hp.2) (by linarith : 0 ≤ s.s0 + (s.s1 * cos (2 * θ) + s.s2 * sin (2 * θ))), mul_nonneg (sub_nonneg.mpr hl.2) (by linarith : 0 ≤ s.s0 - (s.s1 * cos (2 * θ) + s.s2 * sin (2 * θ)))]

/-- **A photon that is asked at each piece, with the chance `power behind it / power before it`, arrives with the share of the bright beam.** `power i` is the power
behind the first `i` pieces. Once there is none, nothing comes back. -/
theorem photons (power : ℕ → ℝ) (dark : ∀ i, power i = 0 → power (i + 1) = 0) (n : ℕ) : power 0 * ∏ i ∈ range n, power (i + 1) / power i = power n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ih]
    rcases eq_or_ne (power n) 0 with h | h
    · rw [h, dark n h, zero_mul]
    · rw [mul_div_cancel₀ _ h]

/-- **Filters are no sieves.** If each photon came with its answer to every filter and no filter changed any, then what two crossed filters stop, a third one between
them could not let through: `first`, `middle` and `last` are the photons that would pass each. -/
theorem no_sieve {Photon : Type*} [DecidableEq Photon] (first middle last : Finset Photon) (h : first ∩ last = ∅) : first ∩ middle ∩ last = ∅ := by
  rw [inter_right_comm, h, empty_inter]

end QMKitChecks.Polarisers
