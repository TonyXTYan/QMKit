/-
What a Feynman rule is: the part of the Lagrangian that is linear in each of the waves that meet, times i.
-/
import QMKitChecks.Minkowski

/-!
# From a term of the Lagrangian to the rule of a vertex

Put a sum of waves `t₁φ₁ + t₂φ₂ + t₃φ₃` into a cubic term of the Lagrangian. What stands with `t₁t₂t₃` is what the three have to do with each other, and `i` times it is the rule of
their vertex. For a term of the third or fourth degree, `three` and `four` take that part out by switching the waves on and off.

* `Field`, `wave` : a vector field at a point with its slopes, and that of the plane wave `a e^{−ip·x}`, which runs into the vertex with the momentum `p`.
* `three_cubic`, `four_quartic` : for a form of that degree, `three` and `four` are the sum over all ways to put the waves into its slots, which is the coefficient of `t₁t₂t₃` or `t₁t₂t₃t₄`.
-/

namespace QMKitChecks.Rules

open Minkowski

/-- A vector field at one point: `A^ν` and its slopes `∂^μ A^ν`, first index `μ`, both indices up. -/
abbrev Field := Vec × (Fin 4 → Vec)

/-- The wave `a e^{−ip·x}` at the point `x = 0`, where `∂^μ` gives `−i p^μ`. -/
def wave (p a : Vec) : Field := (a, fun μ => (-Complex.I * p μ) • a)

/-- A scalar field at one point, with its slopes `∂^μ φ`. -/
abbrev Scalar := ℂ × Vec

/-- The wave `a e^{−ip·x}` of a scalar field at `x = 0`. -/
def ripple (p : Vec) (a : ℂ) : Scalar := (a, (-Complex.I * a) • p)

variable {E : Type*} [AddCommGroup E]

/-- What a term has to say about three waves together. -/
def three (L : E → ℂ) (x y z : E) : ℂ := L (x + y + z) - L (x + y) - L (x + z) - L (y + z) + L x + L y + L z

/-- The same for four. -/
def four (L : E → ℂ) (x y z w : E) : ℂ :=
  L (x + y + z + w) - L (x + y + z) - L (x + y + w) - L (x + z + w) - L (y + z + w)
    + L (x + y) + L (x + z) + L (x + w) + L (y + z) + L (y + w) + L (z + w) - L x - L y - L z - L w

theorem three_add (L M : E → ℂ) (x y z : E) : three (L + M) x y z = three L x y z + three M x y z := by simp only [three, Pi.add_apply]; ring
theorem four_add (L M : E → ℂ) (x y z w : E) : four (L + M) x y z w = four L x y z w + four M x y z w := by simp only [four, Pi.add_apply]; ring

variable [Module ℂ E]

/-- For a cubic form it is the sum over the six ways to fill its slots: the coefficient of `t₁t₂t₃`. -/
theorem three_cubic (T : E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (x y z : E) :
    three (fun v => T v v v) x y z = T x y z + T x z y + T y x z + T y z x + T z x y + T z y x := by
  simp only [three, map_add, LinearMap.add_apply]
  ring

/-- For a quartic form it is the sum over all 24. -/
theorem four_quartic (T : E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (x y z w : E) :
    four (fun v => T v v v v) x y z w =
      T x y z w + T x y w z + T x z y w + T x z w y + T x w y z + T x w z y + T y x z w + T y x w z + T y z x w + T y z w x + T y w x z + T y w z x
        + T z x y w + T z x w y + T z y x w + T z y w x + T z w x y + T z w y x + T w x y z + T w x z y + T w y x z + T w y z x + T w z x y + T w z y x := by
  simp only [four, map_add, LinearMap.add_apply]
  ring

end QMKitChecks.Rules
