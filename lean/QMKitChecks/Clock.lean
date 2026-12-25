/-
# One clock in two or three places

`demos/parts/clock-schemes.js` works out what is left of a fringe when a clock lives through several amounts of time at once. These are
its formulas for the clock of two levels, for a clock of many parts, for the squeezed ion and for three places, one above the other.

A hand is measured in turns, as there.

* `half_part`, `part_ge`, `gone_at_half`, `not_before` : half in each level, the contrast is `|cos|` of half the angle between the hands, and first gone after half a turn. With more in
  one level than in the other it never is.
* `overlap_whole`, `never_whole` : the fringe of many parts is whole again only when every hand has made whole turns, and with the rates of the lab never.
* `squeezed`, `squeezed_least`, `squeezed_again`, `squeezed_between` : for the squeezed ion the lab's formula is the size of the paper's, never below `1/√cosh 2r`, and whole again
  after half a turn of the two clouds and not before.
* `three_places`, `beats`, `bend` : the chance as one beat for each pair, how the beats of the two neighbours add up, and the difference between the two steps up.

The clouds of the squeezed ion are in `Clouds.lean`, and the photon's pulse, the falling clock and the twins in `ClockSchemes.lean`. Not here: the sizes of the redshifts, which are to first
order in `1/c²`.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.NumberTheory.Real.Irrational

open Real

namespace QMKitChecks.Clock

/-! ### A clock of two levels, and one of many parts -/

/-- What one part leaves of the fringe, with the chance `u` of its upper level and one hand ahead of the other by the angle `θ`. -/
noncomputable def part (u θ : ℝ) : ℂ := (1 - u) + u * Complex.exp (θ * Complex.I)

/-- `overlap` in `demos/parts/clock-schemes.js`, for parts with the rates `each`, and with the first one's hand ahead by `lead` turns. -/
noncomputable def overlap {ι : Type*} [Fintype ι] (u : ℝ) (each : ι → ℝ) (lead : ℝ) : ℂ := ∏ i, part u (2 * π * each i * lead)

theorem part_re (u θ : ℝ) : (part u θ).re = 1 - u + u * cos θ := by
  simp [part, Complex.exp_ofReal_mul_I_re]

theorem part_im (u θ : ℝ) : (part u θ).im = u * sin θ := by
  simp [part, Complex.exp_ofReal_mul_I_im]

/-- The contrast of one part, squared. -/
theorem part_sq (u θ : ℝ) : ‖part u θ‖ ^ 2 = 1 - 4 * u * (1 - u) * sin (θ / 2) ^ 2 := by
  have h : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
    have := cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    nlinarith [sin_sq_add_cos_sq (θ / 2)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, part_re, part_im]
  have hs := sin_sq_add_cos_sq θ
  rw [show (1 - u + u * cos θ) * (1 - u + u * cos θ) + u * sin θ * (u * sin θ)
    = (1 - u) ^ 2 + 2 * u * (1 - u) * cos θ + u ^ 2 * (sin θ ^ 2 + cos θ ^ 2) by ring, hs, h]
  ring

/-- Half in each level, the contrast is `|cos(θ/2)|`. -/
theorem half_part (θ : ℝ) : ‖part (1 / 2) θ‖ = |cos (θ / 2)| := by
  rw [← abs_of_nonneg (norm_nonneg (part (1 / 2) θ)), ← sq_eq_sq_iff_abs_eq_abs, part_sq]
  nlinarith [sin_sq_add_cos_sq (θ / 2)]

theorem part_le_one {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (θ : ℝ) : ‖part u θ‖ ≤ 1 := by
  have h := part_sq u θ
  have : 0 ≤ 4 * u * (1 - u) * sin (θ / 2) ^ 2 := by
    have := sub_nonneg.2 h1
    positivity
  nlinarith [norm_nonneg (part u θ)]

/-- The least that one part leaves is `|1 − 2u|`, so the fringe can only go altogether with half in each level. -/
theorem part_ge {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (θ : ℝ) : |1 - 2 * u| ≤ ‖part u θ‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg _)
  rw [part_sq]
  nlinarith [sin_sq_le_one (θ / 2), mul_nonneg h0 (sub_nonneg.2 h1)]

/-- With one of the two levels empty nothing ticks, and the fringe stays whole. -/
theorem still (θ : ℝ) : ‖part 0 θ‖ = 1 ∧ ‖part 1 θ‖ = 1 := by
  constructor <;> simp [part, Complex.norm_exp_ofReal_mul_I]

/-- The words "first gone after" have it as half a turn: there it is gone, and not before. -/
theorem gone_at_half : part (1 / 2) (2 * π * (1 / 2)) = 0 := by
  rw [← norm_eq_zero, half_part, show 2 * π * (1 / 2) / 2 = π / 2 by ring]
  simp

theorem not_before {x : ℝ} (h0 : 0 ≤ x) (h : x < 1 / 2) : part (1 / 2) (2 * π * x) ≠ 0 := by
  rw [← norm_ne_zero_iff, half_part, show 2 * π * x / 2 = π * x by ring]
  have : 0 < cos (π * x) := cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  exact (abs_pos.2 this.ne').ne'

/-- A part is whole again just when its hand has made whole turns. -/
theorem part_whole {u : ℝ} (h0 : 0 < u) (h1 : u < 1) (x : ℝ) : ‖part u (2 * π * x)‖ = 1 ↔ ∃ n : ℤ, x = n := by
  have h := part_sq u (2 * π * x)
  rw [show 2 * π * x / 2 = π * x by ring] at h
  have hu : 0 < 4 * u * (1 - u) := by have := sub_pos.2 h1; positivity
  constructor
  · intro hw
    rw [hw] at h
    have hs : sin (π * x) = 0 := by
      have : 4 * u * (1 - u) * sin (π * x) ^ 2 = 0 := by linarith
      simpa [hu.ne'] using this
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
    exact ⟨n, mul_left_cancel₀ pi_ne_zero (by linarith)⟩
  · rintro ⟨n, rfl⟩
    rw [show π * (n : ℝ) = n * π by ring, sin_int_mul_pi] at h
    nlinarith [norm_nonneg (part u (2 * π * n))]

/-- Many parts leave as much as each of them leaves, one after the other. -/
theorem norm_overlap {ι : Type*} [Fintype ι] (u : ℝ) (each : ι → ℝ) (lead : ℝ) :
    ‖overlap u each lead‖ = ∏ i, ‖part u (2 * π * each i * lead)‖ := by
  rw [overlap, norm_prod]

/-- The fringe of many parts is never better than that of any one of them. -/
theorem overlap_le {ι : Type*} [Fintype ι] {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (each : ι → ℝ) (lead : ℝ) (i : ι) :
    ‖overlap u each lead‖ ≤ ‖part u (2 * π * each i * lead)‖ := by
  classical
  rw [norm_overlap, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => part_le_one h0 h1 _)

/-- It is whole again only when the hands of all the parts have made whole turns. -/
theorem overlap_whole {ι : Type*} [Fintype ι] {u : ℝ} (h0 : 0 < u) (h1 : u < 1) (each : ι → ℝ) (lead : ℝ) :
    ‖overlap u each lead‖ = 1 ↔ ∀ i, ∃ n : ℤ, each i * lead = n := by
  constructor
  · intro h i
    rw [← part_whole h0 h1]
    apply le_antisymm (part_le_one h0.le h1.le _)
    rw [← h, show 2 * π * (each i * lead) = 2 * π * each i * lead by ring]
    exact overlap_le h0.le h1.le each lead i
  · intro h
    rw [norm_overlap]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show 2 * π * each i * lead = 2 * π * (each i * lead) by ring, part_whole h0 h1]
    exact h i

/-- `rates` in `demos/parts/clock-schemes.js`: the first part's own rate, and then ones between a half and one and a half. -/
noncomputable def rates (i : ℕ) : ℝ := if i = 0 then 1 else 0.5 + Int.fract (i * (√5 - 1) / 2 + 0.5)

theorem rates_mem (i : ℕ) : 0.5 ≤ rates i ∧ rates i < 1.5 := by
  unfold rates
  split
  · norm_num
  · have h0 := Int.fract_nonneg ((i : ℝ) * (√5 - 1) / 2 + 0.5)
    have h1 := Int.fract_lt_one ((i : ℝ) * (√5 - 1) / 2 + 0.5)
    constructor <;> linarith

theorem rates_irrational {i : ℕ} (hi : i ≠ 0) : Irrational (rates i) := by
  have h5 : Irrational √5 := by simpa using (Nat.prime_five).irrational_sqrt
  rw [rates, ite_eq_right hi, Int.fract]
  have e : (0.5 : ℝ) + ((i : ℝ) * (√5 - 1) / 2 + 0.5 - ⌊(i : ℝ) * (√5 - 1) / 2 + 0.5⌋)
      = ((i / 2 : ℚ) : ℝ) * √5 + ((1 - i / 2 - ⌊(i : ℝ) * (√5 - 1) / 2 + 0.5⌋ : ℚ) : ℝ) := by
    push_cast; ring
  rw [e]
  exact (h5.ratCast_mul (by positivity)).add_ratCast _

/-- With the lab's rates two parts are enough: once the hands have parted, the fringe never comes back whole. -/
theorem never_whole {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) {lead : ℝ} (hl : lead ≠ 0) :
    ‖overlap u (fun i : Fin n => rates i) lead‖ < 1 := by
  refine lt_of_le_of_ne ((overlap_le h0.le h1.le _ _ ⟨0, by omega⟩).trans (part_le_one h0.le h1.le _)) fun h => ?_
  rw [overlap_whole h0 h1] at h
  obtain ⟨a, ha⟩ := h ⟨0, by omega⟩
  obtain ⟨b, hb⟩ := h ⟨1, by omega⟩
  have hr : rates 0 = 1 := by simp [rates]
  simp only [hr, one_mul] at ha
  apply rates_irrational one_ne_zero
  refine ⟨(b : ℚ) / a, ?_⟩
  push_cast
  rw [← hb, ← ha, mul_div_cancel_right₀ _ hl]

/-- A click one way or the other: the chance is one, and between 0 and 1. -/
theorem chance_mem {z : ℂ} (hz : ‖z‖ ≤ 1) (φ : ℝ) :
    0 ≤ (1 + z.re * cos φ + z.im * sin φ) / 2 ∧ (1 + z.re * cos φ + z.im * sin φ) / 2 ≤ 1 := by
  have h2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  have := sin_sq_add_cos_sq φ
  constructor <;> nlinarith [sq_nonneg (z.re - cos φ), sq_nonneg (z.im - sin φ), sq_nonneg (z.re + cos φ), sq_nonneg (z.im + sin φ)]

/-! ### The squeezed ion -/

/-- What the lab draws: `cosh² 2r · sin² x + cos² x`, of which it takes the inverse fourth root. -/
noncomputable def spread (r x : ℝ) : ℝ := cosh (2 * r) ^ 2 * sin x ^ 2 + cos x ^ 2

theorem spread_ge_one (r x : ℝ) : 1 ≤ spread r x := by
  have h : 1 ≤ cosh (2 * r) ^ 2 := by nlinarith [one_le_cosh (2 * r)]
  unfold spread
  nlinarith [sin_sq_add_cos_sq x, sq_nonneg (sin x)]

theorem norm_two_clouds (r x : ℝ) :
    ‖(cosh r : ℂ) ^ 2 - Complex.exp ((2 * x : ℝ) * Complex.I) * (sinh r : ℂ) ^ 2‖ ^ 2 = spread r x := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((cosh r : ℂ) ^ 2 - Complex.exp ((2 * x : ℝ) * Complex.I) * (sinh r : ℂ) ^ 2).re = cosh r ^ 2 - cos (2 * x) * sinh r ^ 2 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.sub_re, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
  have him : ((cosh r : ℂ) ^ 2 - Complex.exp ((2 * x : ℝ) * Complex.I) * (sinh r : ℂ) ^ 2).im = - (sin (2 * x) * sinh r ^ 2) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.sub_im, Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
    ring
  rw [hre, him, spread, cosh_two_mul, cos_two_mul, sin_two_mul, cosh_sq r]
  have hs : sin x ^ 2 = 1 - cos x ^ 2 := by linarith [sin_sq_add_cos_sq x]
  linear_combination (4 * cos x ^ 2 * sinh r ^ 4 - (2 * sinh r ^ 2 + 1) ^ 2) * hs

/-- The lab's `(cosh² 2r · sin² x + cos² x)^(−1/4)` is the size of the paper's `(cosh² r − e^{iφ} sinh² r)^(−1/2)` with `φ = 2x`. -/
theorem squeezed (r x : ℝ) :
    ‖(cosh r : ℂ) ^ 2 - Complex.exp ((2 * x : ℝ) * Complex.I) * (sinh r : ℂ) ^ 2‖ ^ (-(1 / 2) : ℝ) = spread r x ^ (-(1 / 4) : ℝ) := by
  rw [← norm_two_clouds, ← rpow_natCast, ← rpow_mul (norm_nonneg _)]
  norm_num

theorem squeezed_le_one (r x : ℝ) : spread r x ^ (-(1 / 4) : ℝ) ≤ 1 :=
  rpow_le_one_of_one_le_of_nonpos (spread_ge_one r x) (by norm_num)

/-- It is weakest a quarter turn on, at `1/√cosh 2r`. -/
theorem squeezed_least (r x : ℝ) : (√(cosh (2 * r)))⁻¹ ≤ spread r x ^ (-(1 / 4) : ℝ) ∧ (√(cosh (2 * r)))⁻¹ = spread r (π / 2) ^ (-(1 / 4) : ℝ) := by
  have hc := one_le_cosh (2 * r)
  have e : (√(cosh (2 * r)))⁻¹ = (cosh (2 * r) ^ 2) ^ (-(1 / 4) : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_neg (by linarith), ← rpow_natCast, ← rpow_mul (by linarith)]
    norm_num
  constructor
  · rw [e]
    apply rpow_le_rpow_of_nonpos (by linarith [spread_ge_one r x]) _ (by norm_num)
    unfold spread
    nlinarith [sin_sq_add_cos_sq x, sq_nonneg (cos x), one_le_pow₀ hc (n := 2)]
  · rw [e]
    simp [spread]

/-- The words "first lie on each other again after" have it as half a turn: every half turn brings the same again. -/
theorem squeezed_again (r x : ℝ) : spread r (x + π) = spread r x := by
  simp [spread, sin_add_pi, cos_add_pi]

/-- And in between it is not whole, if there is any squeezing at all. -/
theorem squeezed_between {r x : ℝ} (hr : r ≠ 0) (h0 : 0 < x) (h1 : x < π) : spread r x ^ (-(1 / 4) : ℝ) < 1 := by
  apply rpow_lt_one_of_one_lt_of_neg _ (by norm_num)
  have hc : 1 < cosh (2 * r) := one_lt_cosh.2 (by simpa using hr)
  have hs := sin_pos_of_pos_of_lt_pi h0 h1
  have : 1 < cosh (2 * r) ^ 2 := by nlinarith
  unfold spread
  nlinarith [sin_sq_add_cos_sq x, pow_pos hs 2]

/-! ### Three places, one above the other -/

/-- One clock is in one of three places, half in each of its levels. In the lower one the answer 0 is certain, and in the upper one the three
places have the phases `0`, `a` and `b` and amplitudes of `1/3`. `ofThree` in `demos/parts/clock-schemes.js` writes that chance as one beat for each pair. -/
theorem three_places (a b : ℝ) :
    1 / 2 + 1 / 2 * (‖1 + Complex.exp (a * Complex.I) + Complex.exp (b * Complex.I)‖ ^ 2 / 9)
      = 2 / 3 + (cos a + cos (b - a) + cos b) / 9 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [cos_sub]
  linear_combination (1 / 18) * sin_sq_add_cos_sq a + (1 / 18) * sin_sq_add_cos_sq b

/-- The two neighbours' beats add up to one whose strength is `|cos|` of half of what the upper one has slipped. -/
theorem beats (x slip : ℝ) : cos x + cos (x + slip) = 2 * cos (slip / 2) * cos (x + slip / 2) := by
  have h1 : cos x = cos ((x + slip / 2) - slip / 2) := by ring_nf
  have h2 : cos (x + slip) = cos ((x + slip / 2) + slip / 2) := by ring_nf
  rw [h1, h2, cos_sub (x + slip / 2), cos_add (x + slip / 2)]
  ring

/-- How much faster than on the ground, times `c²`, a clock runs at the distance `r` from the middle of the Earth, whose radius is `R`. -/
noncomputable def faster (g R r : ℝ) : ℝ := g * R ^ 2 * (1 / R - 1 / r)

/-- The second step up brings less than the first, by the lab's `2 g R² d² / (R (R + d) (R + 2d))`. -/
theorem bend {g R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    (faster g R (R + d) - faster g R R) - (faster g R (R + 2 * d) - faster g R (R + d))
      = 2 * g * R ^ 2 * d * d / (R * (R + d) * (R + 2 * d)) := by
  unfold faster
  have : R + d ≠ 0 := by positivity
  have : R + 2 * d ≠ 0 := by positivity
  field_simp
  ring

end QMKitChecks.Clock
