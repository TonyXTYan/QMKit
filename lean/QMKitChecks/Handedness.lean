/-
The mirror of the Standard Model lab: how much of a particle the W meets, when a mirror image is something that nature does, and the angles of what flies out.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Left and right

`demos/parts/handedness.js` says what stands on both sides of the mirror, and `wave` in `demos/parts/feynman.js` gives the spinor behind it.

* `left_part` : of a spinor with `√(E + p)` in one half and `m/√(E + p)` in the other, as `wave` writes it, the first half is the share `(1 + p/E)/2`, which is `leftHalf`.
* `same_iff` : a force with the strengths `L` and `R` on the two halves takes hold of a particle and of its mirror image alike exactly if the particle is at rest or `L² = R²`.
* `both_swapped` : with matter and antimatter swapped as well, the image has the hand that the W meets exactly if the thing itself has.
* `cosine_solves`, `cosine_range` : `cosineAt u a` is a cosine, and a share `u` of what leaves as `1 + a cos θ` lies below it.
-/

namespace QMKitChecks.Handedness

/-- `leftHalf` for the hand that the W meets, at the speed `β`. For the other it is this at `-β`. -/
noncomputable def half (β : ℝ) : ℝ := (1 + β) / 2

theorem half_neg (β : ℝ) : half (-β) = 1 - half β := by
  unfold half
  ring

/-- The two halves of the spinor in `wave`, squared: the larger one is the share `(1 + p/E)/2`. -/
theorem left_part {E p m : ℝ} (hE : 0 < E) (hp : 0 ≤ p) (shell : E ^ 2 = p ^ 2 + m ^ 2) :
    √(E + p) ^ 2 / (√(E + p) ^ 2 + (m / √(E + p)) ^ 2) = half (p / E) := by
  have hs : 0 < E + p := by linarith
  have hm : m ^ 2 = (E - p) * (E + p) := by linarith [shell]
  rw [div_pow, Real.sq_sqrt hs.le, hm, mul_div_assoc, div_self hs.ne', mul_one]
  unfold half
  have : E + p + (E - p) = 2 * E := by ring
  rw [this]
  field_simp

/-- How often a force takes hold of a particle that has the share `l` of itself in the left half. -/
def felt (L R l : ℝ) : ℝ := l * L ^ 2 + (1 - l) * R ^ 2

/-- A mirror turns `β` into `-β`. Nature does what it shows at rest, or for a force that likes both halves alike, and for no other. -/
theorem same_iff (L R β : ℝ) : felt L R (half (-β)) = felt L R (half β) ↔ β = 0 ∨ L ^ 2 = R ^ 2 := by
  have key : felt L R (half β) - felt L R (half (-β)) = β * (L ^ 2 - R ^ 2) := by
    unfold felt half
    ring
  constructor
  · intro h
    have h0 : β * (L ^ 2 - R ^ 2) = 0 := by rw [← key, h, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (h | h)
    · simp [h]
    · have h0 : β * (L ^ 2 - R ^ 2) = 0 := by rw [h, sub_self, mul_zero]
      linarith [key]

/-- The W has no strength for the right half, so its image is never right for a particle that moves. -/
theorem weak_minds {g β : ℝ} (hg : g ≠ 0) (hβ : β ≠ 0) : felt g 0 (half (-β)) ≠ felt g 0 (half β) := by
  intro h
  rcases (same_iff g 0 β).mp h with h1 | h1
  · exact hβ h1
  · exact hg (by simpa using h1)

/-- `chosenHand`: whether the W meets a hand, for matter (`true`) or antimatter. -/
def chosen (left matter : Bool) : Bool := left == matter

/-- A mirror alone turns the hand that the W meets into the other, and one that swaps matter and antimatter too gives it back. -/
theorem both_swapped (left matter : Bool) : chosen (!left) matter = !chosen left matter ∧ chosen (!left) (!matter) = chosen left matter := by
  cases left <;> cases matter <;> decide

/-! ### Angles -/

/-- What stands under the root in `cosineAt`. -/
def under (u a : ℝ) : ℝ := 1 - a * (2 - a - 4 * u)

theorem under_nonneg {u a : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : 0 ≤ under u a := by
  unfold under
  rcases le_total 0 a with h | h
  · nlinarith [sq_nonneg (1 - a), mul_nonneg h hu]
  · nlinarith [sq_nonneg (1 + a), mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr hu')]

/-- `cosineAt`. -/
noncomputable def cosine (u a : ℝ) : ℝ := (4 * u - 2 + a) / (1 + √(under u a))

/-- Of what leaves as `1 + a c`, with `c` the cosine, the share between `-1` and `c` is `(1 + c)/2 + a (c² - 1)/4`. At `cosine u a` it is `u`. -/
theorem cosine_solves {u a : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : (1 + cosine u a) / 2 + a * (cosine u a ^ 2 - 1) / 4 = u := by
  have hr : √(under u a) ^ 2 = under u a := Real.sq_sqrt (under_nonneg hu hu')
  have hd : (0 : ℝ) < 1 + √(under u a) := by positivity
  have hc : cosine u a * (1 + √(under u a)) = 4 * u - 2 + a := div_mul_cancel₀ _ hd.ne'
  -- `a c = √ - 1`, from which the rest is linear
  have ha : a * cosine u a = √(under u a) - 1 := by
    have : a * cosine u a * (1 + √(under u a)) = (√(under u a) - 1) * (1 + √(under u a)) := by
      calc a * cosine u a * (1 + √(under u a)) = a * (cosine u a * (1 + √(under u a))) := by ring
        _ = a * (4 * u - 2 + a) := by rw [hc]
        _ = under u a - 1 := by unfold under; ring
        _ = (√(under u a) - 1) * (1 + √(under u a)) := by rw [← hr]; ring
    exact mul_right_cancel₀ hd.ne' this
  have : a * cosine u a ^ 2 = 4 * u - 2 + a - 2 * cosine u a := by
    calc a * cosine u a ^ 2 = (a * cosine u a) * cosine u a := by ring
      _ = (√(under u a) - 1) * cosine u a := by rw [ha]
      _ = cosine u a * (1 + √(under u a)) - 2 * cosine u a := by ring
      _ = 4 * u - 2 + a - 2 * cosine u a := by rw [hc]
  linarith [this]

/-- And it is a cosine, for every lean that there can be. -/
theorem cosine_range {u a : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : -1 ≤ a) (ha' : a ≤ 1) : -1 ≤ cosine u a ∧ cosine u a ≤ 1 := by
  have hr : √(under u a) ^ 2 = under u a := Real.sq_sqrt (under_nonneg hu hu')
  have h0 : 0 ≤ √(under u a) := Real.sqrt_nonneg _
  have hd : (0 : ℝ) < 1 + √(under u a) := by positivity
  unfold cosine
  constructor
  · rw [le_div_iff₀ hd]
    -- `√ ≥ 1 - a - 4u`
    have : 1 - a - 4 * u ≤ √(under u a) := by
      rcases le_total (1 - a - 4 * u) 0 with h | h
      · linarith
      · refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
        unfold under
        nlinarith [mul_nonneg hu h]
    linarith
  · rw [div_le_iff₀ hd]
    have : 4 * u - 3 + a ≤ √(under u a) := by
      rcases le_total (4 * u - 3 + a) 0 with h | h
      · linarith
      · refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
        unfold under
        nlinarith [mul_nonneg (sub_nonneg.mpr hu') h]
    linarith

end QMKitChecks.Handedness
