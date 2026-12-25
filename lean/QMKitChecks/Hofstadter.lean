/-
The Hofstadter lab, `demos/parts/harper.js` and `demos/hofstadter.js`: the hop in a field, the reach of the energies, the half-flux matrix, and which Chern number the two large
gaps have.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Harper–Hofstadter hops, bounds and gaps

`J` and the lattice spacing are 1. A hop to the right at height `y` carries the phase `exp (+i θ)`, with `θ = 2π α y`.

* `hop_conj` : the hop back carries the conjugate, so the two hops of a bond are Hermitian, and reversing the flux conjugates every hop.
* `square_bound` : with no field the energy `−2 cos kx − 2 cos ky` lies in `[−4, 4]`.
* `half_flux_char` : at half flux the energies `E` are the roots of `E² = 4 (cos² kx + cos² ky)`, from the determinant of the matrix of a cell.
* `half_flux_bound` : so `|E| ≤ 2√2`.
* `main_gap` : at flux `p/q` in lowest terms, with `q > 2`, the only solution of `p = q s + p t` with `|t| < q/2` has `t = 1`. So the gap above band `p` has the Chern number 1.
* `speed_bound` : the slope `2 sin (kx − θ)` of a row's own energy has size at most 2, and so has its mean, the speed of an edge state.
-/

namespace QMKitChecks.Hofstadter

open Complex
open scoped ComplexConjugate

/-- The Peierls factor of a hop to the right. -/
noncomputable def hop (θ : ℝ) : ℂ := cexp ((θ : ℂ) * I)

theorem hop_conj (θ : ℝ) : conj (hop θ) = hop (-θ) := by
  simp [hop, ← exp_conj, map_mul, conj_ofReal, conj_I]

theorem square_bound (kx ky : ℝ) : |-2 * Real.cos kx - 2 * Real.cos ky| ≤ 4 := by
  rw [abs_le]
  constructor <;> linarith [Real.neg_one_le_cos kx, Real.cos_le_one kx, Real.neg_one_le_cos ky, Real.cos_le_one ky]

/-- The determinant of `E − H`, where `H` is the matrix of a cell of two rows at half flux. -/
theorem half_flux_char (kx ky E : ℂ) :
    Matrix.det !![E + 2 * cos kx, 1 + cexp (-(2 * ky) * I); 1 + cexp (2 * ky * I), E - 2 * cos kx]
      = E ^ 2 - 4 * (cos kx ^ 2 + cos ky ^ 2) := by
  have h1 : cexp (-(2 * ky) * I) * cexp (2 * ky * I) = 1 := by
    rw [← Complex.exp_add, show -(2 * ky) * I + 2 * ky * I = 0 by ring, Complex.exp_zero]
  have h2 : cexp (2 * ky * I) + cexp (-(2 * ky) * I) = 4 * cos ky ^ 2 - 2 := by
    rw [← Complex.two_cos, Complex.cos_two_mul]
    ring
  rw [Matrix.det_fin_two_of]
  linear_combination -h1 - h2

theorem half_flux_bound (kx ky E : ℝ) (h : E ^ 2 = 4 * (Real.cos kx ^ 2 + Real.cos ky ^ 2)) : |E| ≤ 2 * Real.sqrt 2 := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h]
  nlinarith [Real.cos_sq_le_one kx, Real.cos_sq_le_one ky]

theorem main_gap (p q s t : ℤ) (hq : 2 < q) (co : IsCoprime p q) (h : p = q * s + p * t) (lo : -q < 2 * t) (hi : 2 * t < q) : t = 1 := by
  have d : q ∣ p * (1 - t) := ⟨s, by linarith⟩
  obtain ⟨c, hc⟩ := co.symm.dvd_of_dvd_mul_left d
  have a : c < 1 := lt_of_mul_lt_mul_left (a := q) (by linarith) (by linarith)
  have b : -1 < c := lt_of_mul_lt_mul_left (a := q) (by linarith) (by linarith)
  have z : c = 0 := by omega
  rw [z, mul_zero] at hc
  linarith

theorem speed_bound {n : ℕ} (kx : ℝ) (θ w : Fin n → ℝ) (h : ∑ y, w y ^ 2 = 1) :
    |∑ y, 2 * Real.sin (kx - θ y) * w y ^ 2| ≤ 2 := by
  calc |∑ y, 2 * Real.sin (kx - θ y) * w y ^ 2| ≤ ∑ y, |2 * Real.sin (kx - θ y) * w y ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, 2 * w y ^ 2 := by
        apply Finset.sum_le_sum
        intro y _
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (w y))]
        have := Real.abs_sin_le_one (kx - θ y)
        nlinarith [sq_nonneg (w y)]
    _ = 2 := by rw [← Finset.mul_sum, h, mul_one]

end QMKitChecks.Hofstadter
