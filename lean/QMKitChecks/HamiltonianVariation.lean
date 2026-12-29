import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Area errors of the variational equation for one canonical pair

Two columns of variations form a signed area. At a fixed time the Hessian of
a Hamiltonian has entries a, b, c, giving the generator [[b,c],[-a,-b]].
The Hessian may change at every step but must be shared by the two columns.
The residuals below are errors in the *increments*, including any step factor.

An implicit midpoint solve with no residual preserves area. Inexact solves
satisfy an a posteriori bound which needs only their midpoints and residuals.
Forward Euler, even with no residual, changes the area of an oscillator.
-/

noncomputable section
namespace QMKitChecks.HamiltonianVariation
open Finset

abbrev Column := ℝ × ℝ

def area (u v : Column) : ℝ := u.1*v.2 - u.2*v.1

def mid (u v : Column) : Column := ((u.1+v.1)/2, (u.2+v.2)/2)

/-- Residual after a midpoint solve for a column of the tangent matrix. -/
def residual (a b c h : ℝ) (u v : Column) : Column :=
  (v.1-u.1-h*(b*(mid u v).1 + c*(mid u v).2),
   v.2-u.2+h*(a*(mid u v).1 + b*(mid u v).2))

theorem area_change (a b c h : ℝ) (u v U V : Column) :
    area U V - area u v =
      area (residual a b c h u U) (mid v V) + area (mid u U) (residual a b c h v V) := by
  unfold area residual mid
  dsimp only
  ring

theorem midpoint_keeps {a b c h : ℝ} {u v U V : Column}
    (hu : residual a b c h u U = 0) (hv : residual a b c h v V = 0) :
    area U V = area u v := by
  apply sub_eq_zero.mp
  rw [area_change a b c h,hu,hv]
  simp [area]

/-- Sum of absolute cross products. It is inexpensive to evaluate after a solve. -/
def cost (u v : Column) : ℝ := |u.1| * |v.2| + |u.2| * |v.1|

theorem area_le (u v : Column) : |area u v| ≤ cost u v := by
  unfold area cost
  simpa only [abs_mul] using abs_sub (u.1*v.2) (u.2*v.1)

/-- The total signed area error is controlled by the two measured residuals
at each step. No upper bound on the number or size of the steps is required. -/
theorem trajectory_error (a b c h : ℕ → ℝ) (u v : ℕ → Column) (n : ℕ) :
    |area (u n) (v n) - area (u 0) (v 0)| ≤
    ∑ i ∈ range n,
      (cost (residual (a i) (b i) (c i) (h i) (u i) (u (i+1))) (mid (v i) (v (i+1))) +
       cost (mid (u i) (u (i+1))) (residual (a i) (b i) (c i) (h i) (v i) (v (i+1)))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_comm (∑ _i ∈ range n, _)]
    apply le_trans (abs_sub_le _ (area (u n) (v n)) _)
    apply add_le_add _ ih
    rw [area_change (a n) (b n) (c n) (h n)]
    exact (abs_add_le _ _).trans (add_le_add (area_le _ _) (area_le _ _))

def euler (a b c h : ℝ) (u : Column) : Column :=
  (u.1+h*(b*u.1+c*u.2),u.2-h*(a*u.1+b*u.2))

theorem euler_area (a b c h : ℝ) (u v : Column) :
    area (euler a b c h u) (euler a b c h v) =
      (1+h^2*(a*c-b^2))*area u v := by
  unfold area euler
  dsimp only
  ring

/-- The unit oscillator at step length 2 rotates the identity columns
through a right angle under midpoint. Forward Euler multiplies area by 5. -/
theorem oscillator :
    area (0,-1) (1,0) = area (1,0) (0,1) ∧
    area (euler 1 0 1 2 (1,0)) (euler 1 0 1 2 (0,1)) = 5 := by
  constructor
  · apply midpoint_keeps (a := 1) (b := 0) (c := 1) (h := 2) <;>
      ext <;> norm_num [residual,mid]
  · rw [euler_area]
    norm_num [area]

end QMKitChecks.HamiltonianVariation
