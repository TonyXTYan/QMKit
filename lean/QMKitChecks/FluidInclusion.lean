import QMKitChecks.FluidCentre

/-!
# Testing for one zero near a fitted centre

Use centred cell coordinates in the square of radius one half. The test
starts from the existing clipped location, even when the unconstrained
root lies outside. Its first-step budget includes the residual after
clipping. The input `η` bounds the difference from the fitted planes at
the trial point. The input `κ` bounds the operator norm of the derivative
error throughout the proposed square. Both use the maximum norm.

The numbers in the test are executable on rationals. The real theorems
give the hypotheses for a contraction argument, including containment in
the cell. A fit from four samples alone supplies neither error bound.
-/

namespace QMKitChecks.FluidInclusion
open FluidCentre

section
variable {R : Type*} [Field R] [LinearOrder R]

def trial (re im : Corners R) : R × R :=
  let z := locate re im
  (z.1 - 1/2, z.2 - 1/2)

/-- Largest absolute row sum of the inverse matrix. The singular case
is rejected separately. -/
def gain (p q : Plane R) : R :=
  max (|q.north| + |p.north|) (|q.east| + |p.east|) / |det p q|

def residualAt (p q : Plane R) (c : R × R) :=
  max |value p c.1 c.2| |value q c.1 c.2|

def accept (re im : Corners R) (η κ r : R) : Bool :=
  let p := fit re
  let q := fit im
  let c := trial re im
  let M := gain p q
  decide (det p q ≠ 0 ∧ 0 ≤ η ∧ 0 ≤ κ ∧ 0 ≤ r ∧
    max |c.1| |c.2| + r ≤ 1/2 ∧ M*κ < 1 ∧
    M * (residualAt p q c + η) ≤ (1 - M*κ) * r)

theorem accept_iff {re im : Corners R} {η κ r : R} :
    accept re im η κ r ↔
      let p := fit re
      let q := fit im
      let c := trial re im
      let M := gain p q
      det p q ≠ 0 ∧ 0 ≤ η ∧ 0 ≤ κ ∧ 0 ≤ r ∧
        max |c.1| |c.2| + r ≤ 1/2 ∧ M*κ < 1 ∧
        M * (residualAt p q c + η) ≤ (1 - M*κ) * r := by
  simp [accept]

end

noncomputable section
abbrev Point := ℝ × ℝ

private def row (a b : ℝ) : Point →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

def slopes (p q : Plane ℝ) : Point →L[ℝ] Point :=
  (row p.east p.north).prod (row q.east q.north)

/-- The fixed correction applied to the measured field. -/
def correction (p q : Plane ℝ) : Point →L[ℝ] Point :=
  (det p q)⁻¹ • (row q.north (-p.north)).prod (row (-q.east) p.east)

variable {p q : Plane ℝ} {re im : Corners ℝ} {η κ r : ℝ}

theorem slopes_apply (p q : Plane ℝ) (u : Point) :
    slopes p q u = (p.east*u.1 + p.north*u.2, q.east*u.1 + q.north*u.2) := rfl

theorem gain_nonneg (p q : Plane ℝ) : 0 ≤ gain p q := by
  unfold gain
  positivity

theorem inverse (hd : det p q ≠ 0) :
    (correction p q).comp (slopes p q) = ContinuousLinearMap.id ℝ Point := by
  apply ContinuousLinearMap.ext
  intro u
  apply Prod.ext <;> simp [correction, slopes, row] <;> field_simp <;> unfold det <;> ring

private theorem row_bound (a b : ℝ) (u : Point) :
    ‖row a b u‖ ≤ (|a| + |b|) * ‖u‖ := by
  rw [Real.norm_eq_abs, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  change |a*u.1 + b*u.2| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _))

theorem correction_bound (p q : Plane ℝ) : ‖correction p q‖ ≤ gain p q := by
  apply ContinuousLinearMap.opNorm_le_bound _ (gain_nonneg p q)
  intro u
  change ‖(det p q)⁻¹ • (row q.north (-p.north) u, row (-q.east) p.east u)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs,
    abs_inv, gain, div_eq_inv_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Prod.norm_def, max_mul_of_nonneg _ _ (norm_nonneg _)]
  apply max_le_max
  · simpa only [abs_neg] using row_bound q.north (-p.north) u
  · simpa only [abs_neg] using row_bound (-q.east) p.east u

theorem defect_bound {J : Point →L[ℝ] Point} (hd : det p q ≠ 0)
    (err : ‖J - slopes p q‖ ≤ κ) :
    ‖ContinuousLinearMap.id ℝ Point - (correction p q).comp J‖ ≤ gain p q * κ := by
  rw [← inverse hd, ← ContinuousLinearMap.comp_sub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_sub_rev]
  exact mul_le_mul (correction_bound p q) err (norm_nonneg _) (gain_nonneg p q)

open Metric

theorem contained (ok : accept re im η κ r) {x : Point}
    (hx : x ∈ closedBall (trial re im) r) : ‖x‖ ≤ 1/2 := by
  have room := (accept_iff.mp ok).2.2.2.2.1
  have bound : ‖trial re im‖ + r ≤ 1/2 := by simpa [Prod.norm_def] using room
  have he := mem_closedBall.mp hx
  rw [dist_eq_norm] at he
  linarith [norm_le_norm_sub_add x (trial re im)]

theorem initial_bound {u c : Point} (hp : |u.1 - value p c.1 c.2| ≤ η)
    (hq : |u.2 - value q c.1 c.2| ≤ η) :
    ‖correction p q u‖ ≤ gain p q * (residualAt p q c + η) := by
  refine ((correction p q).le_opNorm u).trans
    (mul_le_mul (correction_bound p q) ?_ (norm_nonneg _) (gain_nonneg p q))
  simp only [Prod.norm_def, Real.norm_eq_abs, residualAt]
  apply max_le
  · have h := norm_le_norm_sub_add u.1 (value p c.1 c.2)
    simp only [Real.norm_eq_abs] at h
    linarith [le_max_left |value p c.1 c.2| |value q c.1 c.2|]
  · have h := norm_le_norm_sub_add u.2 (value q c.1 c.2)
    simp only [Real.norm_eq_abs] at h
    linarith [le_max_right |value p c.1 c.2| |value q c.1 c.2|]

end

/-- A local derivative comparison plus a Lipschitz bound supplies the
uniform input on a square. -/
theorem uniform_error {D : Point → Point →L[ℝ] Point} {c : Point} {p q : Plane ℝ}
    {κ₀ L r : ℝ} (atCentre : ‖D c - slopes p q‖ ≤ κ₀) (pos : 0 ≤ L)
    (variation : ∀ x ∈ Metric.closedBall c r, ‖D x - D c‖ ≤ L * dist x c)
    {x : Point} (hx : x ∈ Metric.closedBall c r) :
    ‖D x - slopes p q‖ ≤ κ₀ + L * r := by
  have err := (variation x hx).trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hx) pos)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (D c) _).trans (by linarith)

/-- Unit slopes with a displaced root. The square may just touch the
cell edge. Increasing either error can make the test fail. -/
theorem examples :
    let a : Corners ℚ := sample ⟨1/4,1,0⟩
    let b : Corners ℚ := sample ⟨0,0,1⟩
    accept a b (1/8) (1/2) (1/4) = true ∧
    accept a b (1/8) (3/4) (1/4) = false ∧
    accept a b 0 0 (1/3) = false ∧
    accept a a 0 0 0 = false := by
  decide +kernel

def realCorners (v : Corners ℚ) : Corners ℝ := ⟨v.sw,v.se,v.ne,v.nw⟩

/-- Casting preserves the clipped starting point, including the singular case. -/
theorem trial_rat (re im : Corners ℚ) : trial (realCorners re) (realCorners im) =
    (↑(trial re im).1, ↑(trial re im).2) := by
  have hd : det (fit (realCorners re)) (fit (realCorners im)) =
      (↑(det (fit re) (fit im)) : ℝ) := by simp [det, fit, realCorners]
  by_cases h : det (fit re) (fit im) = 0 <;>
    simp [trial, locate, raw, hd, h, clip, root]
  simp [fit, realCorners]

/-- Exact evaluation on the represented rationals gives the real decision. -/
theorem accept_rat (re im : Corners ℚ) (η κ r : ℚ) :
    accept (realCorners re) (realCorners im) η κ r = accept re im η κ r := by
  rw [Bool.eq_iff_iff, accept_iff, accept_iff]
  simp only [trial_rat, fit, gain, det, residualAt, value]
  simp only [realCorners, ← Rat.cast_le (K := ℝ), ← Rat.cast_lt (K := ℝ)]
  simp only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_abs,
    Rat.cast_one, Rat.cast_ofNat, Rat.cast_max, Rat.cast_zero]
  congr! 2
  norm_cast

end QMKitChecks.FluidInclusion
