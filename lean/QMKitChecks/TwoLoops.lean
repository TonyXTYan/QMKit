/-
The electron's magnetism with two loops: what the seven diagrams give depends on the gauge, and their sum does not.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# The seven diagrams with two loops

`KINDS` in `demos/parts/loops.js` has a formula for what each kind gives, in units of (α/π)², in the gauge `ξ` and with `L = ln(m/λ)` for the mass `λ` lent to the photon.
`tests/symbolic/two-loops.py` derives the formulas from the Feynman rules. Here is what follows from them. `z` stands for ζ(3): nothing depends on its value.

* `sum_seven` : together they give 197/144 + π²/12 + 3ζ(3)/4 − (π²/2) ln 2, whatever `ξ` and `L` are.
* `crossed_ladder`, `corner_self` : the two sets in which the gauge drops out by itself.
* `yennie` : for `ξ = 3` no single diagram depends on the photon's mass.
-/

namespace QMKitChecks.TwoLoops

open Real

variable (z ξ L : ℝ)

noncomputable def crossed : ℝ :=
  (6 + 13 * π ^ 2 - 30 * π ^ 2 * log 2 + 45 * z) / 36 - (1 - ξ) * (12 + π ^ 2) / 36 - (1 - ξ) ^ 2 / 16

noncomputable def ladder : ℝ :=
  (33 + 8 * π ^ 2) / 144 + (1 - ξ) * (12 + π ^ 2) / 36 + (1 - ξ) ^ 2 / 16

noncomputable def corner : ℝ :=
  (-201 + 4 * π ^ 2 + 24 * π ^ 2 * log 2 - 36 * z) / 144 - (1 - ξ) * (21 - 2 * π ^ 2) / 144 + (3 - ξ) * L / 4

noncomputable def self : ℝ :=
  (33 - 4 * π ^ 2) / 144 + (1 - ξ) * (21 - 2 * π ^ 2) / 144 - (3 - ξ) * L / 4

noncomputable def pair : ℝ := 119 / 36 - π ^ 2 / 3

/-- The number of Petermann and Sommerfield, from any gauge and any small mass of the photon. -/
theorem sum_seven : crossed z ξ + ladder ξ + 2 * corner z ξ L + 2 * self ξ L + pair
    = 197 / 144 + π ^ 2 / 12 + 3 * z / 4 - π ^ 2 * log 2 / 2 := by
  unfold crossed ladder corner self pair
  ring

/-- The crossed diagram and the ladder together are the same in every gauge. -/
theorem crossed_ladder (ξ' : ℝ) : crossed z ξ + ladder ξ = crossed z ξ' + ladder ξ' := by
  unfold crossed ladder
  ring

/-- So are a corner and one on the line, and the photon's mass drops out as well. -/
theorem corner_self (ξ' L' : ℝ) : corner z ξ L + self ξ L = corner z ξ' L' + self ξ' L' := by
  unfold corner self
  ring

/-- In the gauge of Fried and Yennie soft photons do no harm to any of them. -/
theorem yennie (L' : ℝ) : corner z 3 L = corner z 3 L' ∧ self 3 L = self 3 L' := by
  unfold corner self
  constructor <;> ring

end QMKitChecks.TwoLoops
