/-
The Harper–Hofstadter lab, `demos/hofstadter.js`: the Peierls hop, the reversal of the flux, and the bounds of the spectrum.
-/
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Harper–Hofstadter hops and bounds

`J` and the lattice spacing are 1. A hop to the right at height `y` carries the phase `exp (+i θ)`, with `θ = 2π α y`.

* `hop_conj` : the hop back is the conjugate, so the two-site hop is Hermitian.
* `flux_reversal` : reversing the flux conjugates that hop.
* `square_bound` : the square-lattice energy `−2 cos kx − 2 cos ky` lies in `[−4, 4]`.
* `half_flux_sq` : at half flux the energy squared is `4 (cos² kx + cos² ky)`.
* `half_flux_bound` : so `|E| ≤ 2√2`.
* `gap_quarter`, `gap_two_fifths` : with `|t| ≤ q/2`, the gap above band `p` at flux `p/q` has `t = 1`, at `1/4` and at `2/5`.
* `half_flux_sq` is the cosine identity behind the half-flux energies. The matrix itself is in `tests/symbolic/hofstadter.py`.
* `hellmann_bound` : the derivative of the ribbon on-site energy `−2 cos (kx − θ)` has size at most 2.
-/

namespace QMKitChecks.Hofstadter

open Complex
open scoped ComplexConjugate

/-- The Peierls factor of a hop to the right. -/
noncomputable def hop (θ : ℝ) : ℂ := cexp ((θ : ℂ) * I)

theorem hop_conj (θ : ℝ) : conj (hop θ) = hop (-θ) := by
  simp [hop, ← exp_conj, map_mul, conj_ofReal, conj_I]

theorem flux_reversal (θ : ℝ) : hop (-θ) = conj (hop θ) :=
  (hop_conj θ).symm

theorem square_bound (kx ky : ℝ) : |(-2 * Real.cos kx - 2 * Real.cos ky)| ≤ 4 := by
  have hx := Real.abs_cos_le_one kx
  have hy := Real.abs_cos_le_one ky
  have hsum : |(-2 * Real.cos kx - 2 * Real.cos ky)| ≤ 2 * |Real.cos kx| + 2 * |Real.cos ky| := by
    calc
      |(-2 * Real.cos kx - 2 * Real.cos ky)| = |2 * Real.cos kx + 2 * Real.cos ky| := by
        rw [show -2 * Real.cos kx - 2 * Real.cos ky = -(2 * Real.cos kx + 2 * Real.cos ky) by ring, abs_neg]
      _ ≤ |2 * Real.cos kx| + |2 * Real.cos ky| := abs_add_le _ _
      _ = 2 * |Real.cos kx| + 2 * |Real.cos ky| := by
        rw [abs_mul, abs_mul]
        norm_num
  linarith

/-- `4 cos² kx + 2 + 2 cos (2 ky) = 4 (cos² kx + cos² ky)`. -/
theorem half_flux_sq (kx ky : ℝ) :
    4 * Real.cos kx ^ 2 + 2 + 2 * Real.cos (2 * ky) = 4 * (Real.cos kx ^ 2 + Real.cos ky ^ 2) := by
  rw [Real.cos_two_mul]
  ring

theorem half_flux_bound (kx ky : ℝ) :
    Real.sqrt (4 * (Real.cos kx ^ 2 + Real.cos ky ^ 2)) ≤ 2 * Real.sqrt 2 := by
  have h : Real.cos kx ^ 2 + Real.cos ky ^ 2 ≤ 2 := by
    nlinarith [Real.cos_sq_le_one kx, Real.cos_sq_le_one ky]
  have h4 : 4 * (Real.cos kx ^ 2 + Real.cos ky ^ 2) ≤ 8 := by linarith
  have hs := Real.sqrt_le_sqrt h4
  have eight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    have four : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), four]
  rwa [eight] at hs

theorem gap_quarter (s t : ℤ) (h : (1 : ℤ) = 4 * s + t) (lo : -2 ≤ t) (hi : t ≤ 2) : t = 1 := by
  omega

theorem gap_two_fifths (s t : ℤ) (h : (2 : ℤ) = 5 * s + 2 * t) (lo : -2 ≤ t) (hi : t ≤ 2) : t = 1 := by
  omega

theorem hellmann_bound (kx θ : ℝ) : |2 * Real.sin (kx - θ)| ≤ 2 := by
  have hs := Real.abs_sin_le_one (kx - θ)
  have habs : |2 * Real.sin (kx - θ)| = 2 * |Real.sin (kx - θ)| := by
    rw [abs_mul]
    norm_num
  linarith

end QMKitChecks.Hofstadter
