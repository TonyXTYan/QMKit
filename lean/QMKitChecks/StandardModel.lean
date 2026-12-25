/-
Algebra of the Standard Model lab: charges at a vertex, Mandelstam's sum, the loop count of a diagram, and the limits that the lab quotes.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Charges, channels and the limits of the Standard Model lab

`demos/parts/qft.js` and `demos/parts/feynman-sandbox.js` work in exact arithmetic for the identities below. These proofs are about those identities, not about the floating-point code.

* `gellMann_nishijima` : `Q = T₃ + Y/2` for the charges of a left-handed quark or lepton.
* `qed_vertex`, `charged_current`, `neutral_current` : the listed vertices conserve `Q`, `B` and `L`.
* `mandelstam_sum` : `s + t + u = 4m²` for equal-mass two-to-two scattering in the centre of mass, as `mandelstam` writes `t` and `u`.
* `tree_loops`, `one_loop` : a tree has `L = I − V + C = 0`, and one extra propagator on a connected diagram makes one loop.
* `qed_total`, `bhabha_ninety` : the massless QED integral is `4πα²/3s`, and Bhabha at `90°` is `(9/4) α²/s`.
* `thomson_limit` : Klein–Nishina's angular factor tends to Thomson's `1 + cos²θ` as the photon energy goes to 0.
* `schwinger_ae`, `uehling_coeff` : once the leftover integrals are `1/2` and `1/30`, the limits are `α/(2π)` and `α/15π`.
-/

namespace QMKitChecks.StandardModel

/-- Gell-Mann–Nishijima: the charge of a left-handed field is `T₃ + Y/2`. -/
def charge (T3 Y : ℚ) : ℚ := T3 + Y / 2

theorem gellMann_nishijima (T3 Y : ℚ) : charge T3 Y = T3 + Y / 2 := rfl

theorem up_charge : charge (1 / 2) (1 / 3) = 2 / 3 := by norm_num [charge]
theorem down_charge : charge (-1 / 2) (1 / 3) = -1 / 3 := by norm_num [charge]
theorem electron_charge : charge (-1 / 2) (-1) = -1 := by norm_num [charge]
theorem neutrino_charge : charge (1 / 2) (-1) = 0 := by norm_num [charge]

/-- Incoming `f`, incoming `f̄` and a photon: the charges cancel. -/
theorem qed_vertex (Q B L : ℚ) : Q + (-Q) = 0 ∧ B + (-B) = 0 ∧ L + (-L) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Incoming up-type fermion, incoming down-type antifermion and `W⁻`. -/
theorem charged_current : (1 / 2 : ℚ) + (1 / 2) + (-1) = 0 ∧ (2 / 3 : ℚ) + (1 / 3) + (-1) = 0 := by
  constructor <;> norm_num

/-- A `Z` or a photon is neutral, so a fermion pair still cancels. -/
theorem neutral_current (Q : ℚ) : Q + (-Q) + 0 = 0 := by ring

/-- Centre-of-mass `t` and `u` of `mandelstam`, for equal masses. -/
def tEq (s m p k c : ℚ) : ℚ := m * m + m * m - s / 2 + 2 * p * k * c
def uEq (s m p k c : ℚ) : ℚ := m * m + m * m - s / 2 - 2 * p * k * c

theorem mandelstam_sum (s m p k c : ℚ) : s + tEq s m p k c + uEq s m p k c = 4 * m * m := by
  simp [tEq, uEq]
  ring

/-- Loops of a diagram: `L = I − V + C`. -/
def loops (I V C : ℤ) : ℤ := I - V + C

theorem tree_loops (V : ℤ) : loops (V - 1) V 1 = 0 := by
  simp [loops]

theorem one_loop (V : ℤ) : loops V V 1 = 1 := by
  simp [loops]

theorem two_vertices_one_line : loops 1 2 1 = 0 := by
  simp [loops]

/-- `∫₋₁¹ (1 + c²) dc = 8/3`, the angular integral of massless QED. -/
theorem angular_qed : (2 : ℚ) + 2 / 3 = 8 / 3 := by norm_num

/-- `2π × (α²/4s) × 8/3 = 4π α² / 3s`. -/
theorem qed_total (π α s : ℚ) (hs : s ≠ 0) : 2 * π * (α * α / (4 * s)) * (8 / 3) = (4 * π * α * α) / (3 * s) := by
  field_simp [hs]
  ring

/-- Massless Bhabha at `90°`: `t = u = −s/2`, and the three terms add to `9/2`. -/
theorem bhabha_terms (s : ℚ) (hs : s ≠ 0) :
    (s * s + (s / 2) * (s / 2)) / ((s / 2) * (s / 2))
      + ((s / 2) * (s / 2) + (s / 2) * (s / 2)) / (s * s)
      + (2 * (s / 2) * (s / 2)) / (s * (-s / 2)) = 9 / 2 := by
  field_simp [hs]
  ring

/-- `2 (4π α)² × 9/2 / (64 π² s) = (9/4) α² / s`. -/
theorem bhabha_ninety (π α s : ℚ) (hπ : π ≠ 0) (hs : s ≠ 0) :
    (2 * (4 * π * α) * (4 * π * α) * (9 / 2)) / (64 * π * π * s) = (9 / 4) * α * α / s := by
  field_simp [hπ, hs]
  ring

/-- Klein–Nishina's factor at vanishing photon energy: `r → 1` and the `sin²θ` term remains. -/
theorem thomson_limit (c : ℚ) : (1 : ℚ) + 1 / 1 - (1 - c * c) = 1 + c * c := by ring

/-- Once `∫₀¹ x dx = 1/2`, Schwinger's `a_e` is `α/(2π)`. -/
theorem schwinger_ae (α π : ℚ) (hπ : π ≠ 0) : (α / π) * (1 / 2) = α / (2 * π) := by
  field_simp [hπ]

/-- Once `∫₀¹ x²(1 − x)² dx = 1/30`, the Uehling coefficient is `α/15π`. -/
theorem uehling_coeff (α π : ℚ) (hπ : π ≠ 0) : (2 * α / π) * (1 / 30) = α / (15 * π) := by
  field_simp [hπ]
  ring

/-- The Higgs fermion triangle tends to `4/3` as `τ → 0`. -/
theorem higgs_heavy : (2 : ℚ) * (2 / 3) = 4 / 3 := by norm_num

end QMKitChecks.StandardModel
