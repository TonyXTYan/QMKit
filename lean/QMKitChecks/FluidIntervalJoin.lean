import QMKitChecks.FluidIntervalCheck

/-!
# Joining two trajectory intervals at a shared time

In a common coordinate chart, the first interval places a zero within
an error square. The second singles out one zero in its own square.
Inclusion of the first square in the second certifies their agreement
when the field is the same at the join. Failure leaves the identity
unresolved. No correspondence follows from overlap alone.
-/

namespace QMKitChecks.FluidInterval
open FluidCentre
open FluidInclusion (Point trial gain residualAt correction)
open Metric

section
variable {R : Type*} [Field R] [LinearOrder R]

/-- The smaller error radius at a fitted endpoint. Use only with an
accepted fit and valid error bounds at that endpoint. -/
def endpointRadius (a b : Corners R) (η κ : R) : R :=
  let p := fit a
  let q := fit b
  let M := gain p q
  M * (residualAt p q (trial a b) + η) / (1 - M*κ)

/-- The error square may touch the boundary of the uniqueness square. -/
def join (x : R × R) (r : R) (y : R × R) (s : R) : Bool :=
  decide (0 ≤ r ∧ 0 ≤ s ∧ max |x.1-y.1| |x.2-y.2| + r ≤ s)

end

/-- The inclusion decision can be evaluated using exact rational coordinates. -/
theorem join_rat (x : ℚ × ℚ) (r : ℚ) (y : ℚ × ℚ) (s : ℚ) :
    join ((x.1 : ℝ), (x.2 : ℝ)) r ((y.1 : ℝ), (y.2 : ℝ)) s = join x r y s := by
  rw [Bool.eq_iff_iff]
  simp only [join, decide_eq_true_eq]
  norm_cast

/-- Rational evaluation also gives the exact radius used in the comparison. -/
theorem endpointRadius_rat (a b : Corners ℚ) (η κ : ℚ) :
    endpointRadius (FluidInclusion.realCorners a) (FluidInclusion.realCorners b) η κ =
      (↑(endpointRadius a b η κ) : ℝ) := by
  simp only [endpointRadius, FluidInclusion.trial_rat, fit, gain, det, residualAt, value]
  simp [FluidInclusion.realCorners]

variable {x y z w : Point} {r s : ℝ}

/-- Both implications use the maximum norm. For necessity it suffices to
test two opposite corners, even when the first square is a singleton. -/
theorem join_iff (hr : 0 ≤ r) (hs : 0 ≤ s) :
    join x r y s ↔ closedBall x r ⊆ closedBall y s := by
  simp only [join, decide_eq_true_eq, hr, hs, true_and]
  constructor
  · intro h p hp
    refine mem_closedBall.mpr ((dist_triangle p x y).trans ?_)
    have hxy : dist x y + r ≤ s := by simpa [dist_eq_norm, Prod.norm_def] using h
    linarith only [mem_closedBall.mp hp, hxy]
  · intro h
    have up := h (show (x.1+r,x.2+r) ∈ closedBall x r by
      simp [mem_closedBall, dist_eq_norm, Prod.norm_def, abs_of_nonneg hr])
    have down := h (show (x.1-r,x.2-r) ∈ closedBall x r by
      simp [mem_closedBall, dist_eq_norm, Prod.norm_def, abs_of_nonneg hr])
    simp [mem_closedBall, dist_eq_norm, Prod.norm_def, abs_le] at up down
    rw [← le_sub_iff_add_le, max_le_iff, abs_le, abs_le]
    constructor <;> constructor <;> linarith

/-- A valid first-step estimate yields a radius no larger than the one
originally used for the contraction. At an interval endpoint use its
`budget` for `η` and `rateError` for `κ`. -/
theorem endpoint_bounds {a b : Corners ℝ} {η κ : ℝ} {u : Point}
    (ok : FluidInclusion.accept a b η κ r)
    (hx : |u.1 - value (fit a) (trial a b).1 (trial a b).2| ≤ η)
    (hy : |u.2 - value (fit b) (trial a b).1 (trial a b).2| ≤ η) :
    ‖correction (fit a) (fit b) u‖ / (1 - gain (fit a) (fit b)*κ) ≤ endpointRadius a b η κ ∧
    endpointRadius a b η κ ≤ r := by
  obtain ⟨_, _, _, _, _, small, room⟩ := FluidInclusion.accept_iff.mp ok
  have pos := sub_pos.mpr small
  exact ⟨div_le_div_of_nonneg_right (FluidInclusion.initial_bound hx hy) pos.le,
    (div_le_iff₀ pos).mpr (by rw [mul_comm r]; exact room)⟩

/-- The radius used for a join can be computed from the final frame
and the interval budgets, without access to the true residual. -/
theorem Model.finish_bound {F : ℝ → Point → Point} {a b c d : Corners ℝ} {ε T Lx Ly : ℝ}
    (m : Model F a b c d ε T Lx Ly)
    (ok : accept a b c d (ε+T/8) Lx Ly r) :
    ‖correction (fit a) (fit b) (F 1 (centre a b c d 1))‖ /
      (1 - rate a b (ε+T/8) Lx Ly) ≤
    endpointRadius c d (budget a b c d (ε+T/8) Lx Ly) (rateError (ε+T/8) Lx Ly) := by
  obtain ⟨_, lx, ly, ha, hb, _, last⟩ := accept_iff.mp ok
  have ht : 1 ∈ times := Set.right_mem_Icc.mpr zero_le_one
  have endTime : centre a b c d 1 = trial c d := by simp [centre, mix]
  have lastFrame (p q : Corners ℝ) : blend 1 p q = q := by simp [blend, mix]
  have same : correction (fit c) (fit d) = correction (fit a) (fit b) := by
    rw [← lastFrame a c, ← lastFrame b d, ha.blend_eq, hb.blend_eq]
    rfl
  have gain_eq : gain (fit c) (fit d) = gain (fit a) (fit b) := by
    simp only [gain, det, ← ha.1, ← ha.2, ← hb.1, ← hb.2]
  have hx := (m.bounds ok).cover 1 ht (mem_closedBall_self (m.bounds ok).radius)
  rw [endTime] at hx
  have fitEnd := m.atPoint ht hx
  simp only [cell, mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hx
  rw [endTime, rate, ← gain_eq, ← same]
  refine (endpoint_bounds last ?_ ?_).1
  · have h := fitEnd.re.value_bound hx.1 hx.2 lx ly
    rw [lastFrame] at h
    exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      ((le_max_right _ (|mixed c|)).trans (le_max_left _ _)) (by norm_num)))
  · have h := fitEnd.im.value_bound hx.1 hx.2 lx ly
    rw [lastFrame] at h
    exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      ((le_max_right _ (|mixed d|)).trans (le_max_right _ _)) (by norm_num)))

/-- The first zero belongs to the second uniqueness region. This test
requires a common field and coordinates at the shared time. -/
theorem same_zero {f : Point → Point} (ok : join x r y s)
    (inside : dist z x ≤ r) (zero : f z = 0)
    (unique : ∀ p ∈ closedBall y s, f p = 0 → p = w) : z = w := by
  obtain ⟨hr,hs,_⟩ := of_decide_eq_true ok
  exact unique z ((join_iff hr hs).mp ok (mem_closedBall.mpr inside)) zero

/-- Two squares touch at the origin. Both contain a unique zero of
the same field, but the zeros differ. -/
theorem overlap :
    let f := fun p : Point => (p.1^2-1, p.2)
    let a : Point := (-1,0)
    let b : Point := (1,0)
    (0 : Point) ∈ closedBall a 1 ∩ closedBall b 1 ∧
    (∀ p ∈ closedBall a 1, f p = 0 ↔ p = a) ∧
    (∀ p ∈ closedBall b 1, f p = 0 ↔ p = b) ∧ a ≠ b := by
  dsimp
  refine ⟨by norm_num [mem_closedBall, dist_eq_norm, Prod.norm_def], ?_, ?_, by norm_num⟩
  all_goals
    intro p hp
    constructor
    · simp [mem_closedBall, dist_eq_norm, Prod.norm_def, abs_le] at hp
      simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
      rintro ⟨h₁,h₂⟩
      exact ⟨by nlinarith, h₂⟩
    · rintro rfl
      norm_num [Prod.ext_iff]

end QMKitChecks.FluidInterval
