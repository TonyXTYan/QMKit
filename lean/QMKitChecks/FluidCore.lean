import QMKitChecks.FluidResponse

/-!
# From a noisy patch to a velocity interval

The mesh error of the clean stencil and the effect of a misplaced centre
are separate hypotheses. The sample perturbations can be correlated.
`patch_enclosure` carries these three errors through the actual stencil
and the response test. It assumes the orientation is known. All arithmetic
in the bound is real.
-/

namespace QMKitChecks.FluidCore
open FluidCurvature FluidResponse

/-- Use the largest of the three entry budgets for the response test.
The clean stencil errors are in the order xx, xy, yy. -/
def allowance {R : Type*} [Field R] [LinearOrder R]
    (hx hy η shiftError : R) (mesh : Hessian R) : R :=
  shiftError + max (mesh.xx + 4 * η / hx^2)
    (max (mesh.xy + η / (hx*hy)) (mesh.yy + 4 * η / hy^2))

/-- Carry three errors across a change of centre and two stencils. -/
private theorem combine {a b c d r u w : ℝ}
    (h₁ : |a-b| ≤ r) (h₂ : |b-c| ≤ u) (h₃ : |c-d| ≤ w) :
    |a-d| ≤ r + (u + w) :=
  (abs_sub_le a b d).trans (add_le_add h₁ ((abs_sub_le b c d).trans (add_le_add h₂ h₃)))

variable {clean seen : Pixel → ℝ} {t centre mesh : Hessian ℝ}
  {hx hy η err s b tol : ℝ}

/-- Entrywise error of the clean stencil at its actual centre. -/
def Consistent (clean : Pixel → ℝ) (hx hy : ℝ) (centre mesh : Hessian ℝ) : Prop :=
  |centre.xx - (stencil hx hy clean).xx| ≤ mesh.xx ∧
  |centre.xy - (stencil hx hy clean).xy| ≤ mesh.xy ∧
  |centre.yy - (stencil hx hy clean).yy| ≤ mesh.yy

theorem within_patch (px : 0 < hx) (py : 0 < hy)
    (data : ∀ i, |clean i - seen i| ≤ η)
    (grid : Consistent clean hx hy centre mesh) (off : Within centre t err) :
    Within (stencil hx hy seen) t (allowance hx hy η err mesh) := by
  obtain ⟨nx, nm, ny⟩ := noise px py data
  refine ⟨(combine off.1 grid.1 nx).trans (add_le_add_right (le_max_left _ _) _),
    (combine off.2.1 grid.2.1 nm).trans ?_, (combine off.2.2 grid.2.2 ny).trans ?_⟩
  · exact add_le_add_right ((le_max_left _ _).trans (le_max_right _ _)) _
  · exact add_le_add_right ((le_max_right _ _).trans (le_max_right _ _)) _

/-- A returned velocity is within tolerance in each coordinate of the response
at the true centre, provided the stated clean mesh and centre bounds hold. -/
theorem patch_enclosure {v : ℝ × ℝ} (px : 0 < hx) (py : 0 < hy)
    (data : ∀ i, |clean i - seen i| ≤ η)
    (grid : Consistent clean hx hy centre mesh) (off : Within centre t err)
    (orientation : |s| = 1)
    (ok : estimateResponse (stencil hx hy seen) s (allowance hx hy η err mesh) b tol = some v) :
    0 < t.xx ∧ 0 < det t ∧
    |(response t s b).1 - v.1| ≤ tol ∧ |(response t s b).2 - v.2| ≤ tol :=
  enclosure (within_patch px py data grid off) orientation ok


/-- Under joint scaling of both spacings by a factor `h`, a second-order
truncation budget scales as the square and the sample error as its inverse.
The nonnegative coefficients include the chosen aspect ratio.
This models one entry before adding a fixed centring allowance. -/
noncomputable def entryBudget (a c h : ℝ) : ℝ := a * h^2 + c / h^2

/-- Halving both spacings improves this bound exactly when the old
truncation allowance exceeds four times the old noise allowance. -/
theorem halve_iff (a c : ℝ) {h : ℝ} (hh : 0 < h) :
    entryBudget a c (h/2) < entryBudget a c h ↔ 4 * (c / h^2) < a * h^2 := by
  have eq : entryBudget a c (h/2) = a * h^2 / 4 + 4 * (c / h^2) := by
    unfold entryBudget
    field_simp
    ring
  rw [eq, entryBudget]
  constructor <;> intro p <;> linarith

/-- Balancing truncation and noise gives the global minimum over positive
spacings. This need not minimise the actual error of a particular sample. -/
theorem balanced_min {a c h k : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hk : 0 < k)
    (balance : a * h^2 = c / h^2) :
    entryBudget a c h ≤ entryBudget a c k := by
  have hc := (eq_div_iff (sq_pos_of_pos hh).ne').mp balance
  have eq : entryBudget a c k - entryBudget a c h =
      a * (k^2 - h^2)^2 / k^2 := by
    unfold entryBudget
    rw [← balance, ← hc]
    field_simp
    ring
  exact sub_nonneg.mp (eq.symm ▸ show 0 ≤ a * (k^2 - h^2)^2 / k^2 by positivity)

end QMKitChecks.FluidCore
