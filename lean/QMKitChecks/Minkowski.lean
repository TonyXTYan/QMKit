/-
Spacetime and the γ matrices, as `demos/parts/feynman.js` has them: metric (+ − − −), chiral basis.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Four-vectors and the γ matrices

What every proof about the Standard Model lab starts from.

* `eta`, `dot` : the metric and the product of two four-vectors, `dot` in the code. Nothing is conjugated.
* `sig`, `bar` : `V·σ = V⁰ − V⃗·σ⃗` and `V·σ̄ = V⁰ + V⃗·σ⃗`, for a vector with upper indices. `slash` in the code applies them with `up = −1` and `up = +1`.
* `slash` : `V̸ = γ·V`, with the left-handed half first.
* `slash_mul` : `V̸ W̸ + W̸ V̸ = 2 V·W`, the one relation that all of the γ algebra follows from.
-/

namespace QMKitChecks.Minkowski

open Matrix

/-- A four-vector, with its index up: time first. Complex, because polarisations are. -/
abbrev Vec := Fin 4 → ℂ

/-- The metric's diagonal. -/
def eta : Fin 4 → ℂ := ![1, -1, -1, -1]

/-- `V·W = V⁰W⁰ − V¹W¹ − V²W² − V³W³`. -/
def dot (v w : Vec) : ℂ := v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3

theorem dot_eq_sum (v w : Vec) : dot v w = ∑ μ, eta μ * v μ * w μ := by
  simp only [Fin.sum_univ_four, eta, dot, cons_val]
  ring

theorem dot_comm (v w : Vec) : dot v w = dot w v := by simp only [dot]; ring
theorem dot_add_left (u v w : Vec) : dot (u + v) w = dot u w + dot v w := by simp only [dot, Pi.add_apply]; ring
theorem dot_add_right (u v w : Vec) : dot u (v + w) = dot u v + dot u w := by simp only [dot, Pi.add_apply]; ring
theorem dot_sub_left (u v w : Vec) : dot (u - v) w = dot u w - dot v w := by simp only [dot, Pi.sub_apply]; ring
theorem dot_sub_right (u v w : Vec) : dot u (v - w) = dot u v - dot u w := by simp only [dot, Pi.sub_apply]; ring
theorem dot_smul_left (c : ℂ) (v w : Vec) : dot (c • v) w = c * dot v w := by simp only [dot, Pi.smul_apply, smul_eq_mul]; ring
theorem dot_smul_right (c : ℂ) (v w : Vec) : dot v (c • w) = c * dot v w := by simp only [dot, Pi.smul_apply, smul_eq_mul]; ring
theorem dot_neg_left (v w : Vec) : dot (-v) w = -dot v w := by simp only [dot, Pi.neg_apply]; ring
theorem dot_neg_right (v w : Vec) : dot v (-w) = -dot v w := by simp only [dot, Pi.neg_apply]; ring
@[simp] theorem dot_zero_left (v : Vec) : dot 0 v = 0 := by simp [dot]
@[simp] theorem dot_zero_right (v : Vec) : dot v 0 = 0 := by simp [dot]

/-- A vector whose product with every other is 0 is 0. -/
theorem eq_zero_of_dot {v : Vec} (h : ∀ w, dot v w = 0) : v = 0 := by
  funext μ
  have := h (Pi.single μ 1)
  fin_cases μ <;> simpa [dot, Pi.single_apply] using this

/-- `V·σ`, with σ = (1, σ⃗) and the index lowered: `V⁰ − V⃗·σ⃗`. -/
def sig (v : Vec) : Matrix (Fin 2) (Fin 2) ℂ := !![v 0 - v 3, -(v 1 - Complex.I * v 2); -(v 1 + Complex.I * v 2), v 0 + v 3]

/-- `V·σ̄`, with σ̄ = (1, −σ⃗): `V⁰ + V⃗·σ⃗`. -/
def bar (v : Vec) : Matrix (Fin 2) (Fin 2) ℂ := !![v 0 + v 3, v 1 - Complex.I * v 2; v 1 + Complex.I * v 2, v 0 - v 3]

theorem sig_mul_bar (v : Vec) : sig v * bar v = dot v v • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sig, bar, dot, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination (v 2 * v 2) * Complex.I_mul_I

theorem bar_mul_sig (v : Vec) : bar v * sig v = dot v v • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sig, bar, dot, Matrix.mul_apply, Fin.sum_univ_two] <;> first | ring1 | linear_combination (v 2 * v 2) * Complex.I_mul_I

theorem sig_add (v w : Vec) : sig (v + w) = sig v + sig w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sig] <;> ring
theorem bar_add (v w : Vec) : bar (v + w) = bar v + bar w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bar] <;> ring
theorem sig_smul (c : ℂ) (v : Vec) : sig (c • v) = c • sig v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sig] <;> ring
theorem bar_smul (c : ℂ) (v : Vec) : bar (c • v) = c • bar v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bar] <;> ring

/-- A spinor's index: which hand, left first, and which of its two components. -/
abbrev Spin := Fin 2 ⊕ Fin 2

/-- `V̸ = γ·V` in the chiral basis. It takes the right-handed half to the left-handed one with `V·σ`, and back with `V·σ̄`. -/
def slash (v : Vec) : Matrix Spin Spin ℂ := fromBlocks 0 (sig v) (bar v) 0

theorem slash_add (v w : Vec) : slash (v + w) = slash v + slash w := by simp [slash, sig_add, bar_add, fromBlocks_add]
theorem slash_smul (c : ℂ) (v : Vec) : slash (c • v) = c • slash v := by simp [slash, sig_smul, bar_smul, fromBlocks_smul]
theorem slash_neg (v : Vec) : slash (-v) = -slash v := by rw [← neg_one_smul ℂ, slash_smul, neg_one_smul]
theorem slash_sub (v w : Vec) : slash (v - w) = slash v - slash w := by rw [sub_eq_add_neg, slash_add, slash_neg, sub_eq_add_neg]
@[simp] theorem slash_zero : slash 0 = 0 := by simpa using slash_smul 0 0

theorem slash_sq (v : Vec) : slash v * slash v = dot v v • 1 := by
  rw [slash, fromBlocks_multiply]
  simp [sig_mul_bar, bar_mul_sig, ← fromBlocks_one, fromBlocks_smul]

/-- Clifford's relation. -/
theorem slash_mul (v w : Vec) : slash v * slash w + slash w * slash v = (2 * dot v w) • 1 := by
  have h := slash_sq (v + w)
  rw [slash_add, add_mul, mul_add, mul_add, slash_sq, slash_sq, dot_add_left, dot_add_right, dot_add_right, dot_comm w v] at h
  have : slash v * slash w + slash w * slash v = (dot v v + dot v w + (dot v w + dot w w)) • (1 : Matrix Spin Spin ℂ) - dot v v • 1 - dot w w • 1 := by rw [← h]; abel
  rw [this]
  module

/-- `γ^μ` with its index up: `V̸ = Σ V_μ γ^μ`. -/
def gam (μ : Fin 4) : Matrix Spin Spin ℂ := eta μ • slash (Pi.single μ 1)

theorem slash_eq_sum (v : Vec) : slash v = ∑ μ, (eta μ * v μ) • gam μ := by
  have h : v = ∑ μ, v μ • (Pi.single μ 1 : Vec) := by
    funext ν; simp [Finset.sum_apply, Pi.single_apply]
  have sq : ∀ μ, eta μ * eta μ = 1 := by intro μ; fin_cases μ <;> simp [eta]
  conv_lhs => rw [h]
  simp only [Fin.sum_univ_four, slash_add, slash_smul, gam, smul_smul]
  congr 1; congr 1; congr 1
  all_goals congr 1; linear_combination (-(v _)) * sq _

/-- The projectors on the two hands. -/
def PL : Matrix Spin Spin ℂ := fromBlocks 1 0 0 0
def PR : Matrix Spin Spin ℂ := fromBlocks 0 0 0 1

theorem PL_add_PR : PL + PR = 1 := by simp [PL, PR, fromBlocks_add, ← fromBlocks_one]
theorem PL_mul_PL : PL * PL = PL := by simp [PL, fromBlocks_multiply]
theorem PR_mul_PR : PR * PR = PR := by simp [PR, fromBlocks_multiply]
theorem PL_mul_PR : PL * PR = 0 := by simp [PL, PR, fromBlocks_multiply]
theorem PR_mul_PL : PR * PL = 0 := by simp [PL, PR, fromBlocks_multiply]
/-- A `γ` changes the hand. -/
theorem slash_PL (v : Vec) : slash v * PL = PR * slash v := by simp [slash, PL, PR, fromBlocks_multiply]
theorem slash_PR (v : Vec) : slash v * PR = PL * slash v := by simp [slash, PL, PR, fromBlocks_multiply]

end QMKitChecks.Minkowski
