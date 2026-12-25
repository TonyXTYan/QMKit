/-
Sending a qubit's state with a shared pair and two bits: `python/qmkit/teleport.py` and the same in `js/qmkit.js`.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Teleportation, worked out on three qubits

Alice has a qubit with the arrow `v`, which may be shorter than 1, and half of a pair in `(|00⟩ + |11⟩)/√2`, mixed with white noise until a share `quality` of
its correlation is left.

* `protocol` : she finds each of the four entangled states with the chance ¼, and Bob's qubit then has the arrow that `arrows` gives for that answer.
* `fix_turns` : what `fix` does to an arrow is what 1, `σ_z`, `σ_x` or `σ_y` does to the qubit. `fixed` : after it Bob has `quality·v`.
* `nothing_early` : without the answer his qubit says nothing, whatever `v` is.
* `fidelity_eq` : if a pure state was sent, what arrives matches it as well as `fidelity` says.

Not here: that measuring and telling reaches 2/3 at best.
-/

namespace QMKitChecks.Teleport

open Complex Matrix
open scoped ComplexConjugate

/-! ### What the code works out -/

/-- `TURNS`: nothing, or half a turn about z, x or y. -/
def turns : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![-1, -1, 1], ![1, -1, -1], ![-1, 1, -1]]

/-- `arrows(v, quality)[answer]`. -/
def arrows (v : Fin 3 → ℝ) (quality : ℝ) (answer : Fin 4) (i : Fin 3) : ℝ := quality * turns answer i * v i

/-- `fix(v, answer)`. -/
def fix (v : Fin 3 → ℝ) (answer : Fin 4) (i : Fin 3) : ℝ := turns answer i * v i

/-- `fidelity(quality)`. -/
noncomputable def fidelity (quality : ℝ) : ℝ := (1 + quality) / 2

/-! ### The three qubits -/

/-- The density matrix of a qubit with the arrow `v`: `(1 + v·σ)/2`. -/
noncomputable def qubit (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(1 + v 2) / 2, (v 0 - v 1 * I) / 2; (v 0 + v 1 * I) / 2, (1 - v 2) / 2]

/-- The four states that Alice looks for, times `√2`, in the order of the answers: `|00⟩ + |11⟩`, `|00⟩ − |11⟩`, `|01⟩ + |10⟩`, `|01⟩ − |10⟩`. -/
def bell : Fin 4 → Fin 2 → Fin 2 → ℂ := ![![![1, 0], ![0, 1]], ![![1, 0], ![0, -1]], ![![0, 1], ![1, 0]], ![![0, 1], ![-1, 0]]]

/-- The pair: the first of the four, and white noise. `a, b` and `a', b'` are the places of Alice's half and of Bob's. -/
noncomputable def pair (quality : ℝ) (a b a' b' : Fin 2) : ℂ :=
  quality * (bell 0 a b * conj (bell 0 a' b') / 2) + (1 - quality) * (if a = a' ∧ b = b' then 1 / 4 else 0)

/-- Bob's qubit when Alice has found the answer, times the chance of that answer: `⟨B|ρ_v ⊗ pair|B⟩` over Alice's two qubits. -/
noncomputable def bob (v : Fin 3 → ℝ) (quality : ℝ) (answer : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun b b' => ∑ s, ∑ a, ∑ s', ∑ a', conj (bell answer s a) * (qubit v s s' * pair quality a b a' b') * bell answer s' a' / 2

/-- **The protocol**: each answer comes with the chance ¼, whatever `v` is, and leaves Bob's qubit with the arrow in `arrows`. -/
theorem protocol (v : Fin 3 → ℝ) (quality : ℝ) (answer : Fin 4) : bob v quality answer = (1 / 4 : ℂ) • qubit (arrows v quality answer) := by
  ext b b'
  fin_cases answer <;> fin_cases b <;> fin_cases b' <;> simp [bob, qubit, pair, bell, arrows, turns, Fin.sum_univ_two] <;> ring

/-- The chance is the trace. -/
theorem chance (v : Fin 3 → ℝ) (quality : ℝ) (answer : Fin 4) : (bob v quality answer).trace = 1 / 4 := by
  rw [protocol, trace_smul, Matrix.trace_fin_two]; simp [qubit]; ring

/-- What Bob does to his qubit: nothing, `σ_z`, `σ_x` or `σ_y`. -/
def undo : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![!![1, 0; 0, 1], !![1, 0; 0, -1], !![0, 1; 1, 0], !![0, -I; I, 0]]

/-- **`fix` is what these do to the arrow.** -/
theorem fix_turns (v : Fin 3 → ℝ) (answer : Fin 4) : undo answer * qubit v * (undo answer)ᴴ = qubit (fix v answer) := by
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  ext b b'
  fin_cases answer <;> fin_cases b <;> fin_cases b' <;> simp [undo, qubit, fix, turns, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [I_sq, h3] <;> ring

/-- **After the answer has come, Bob has what was sent**, shorter by `quality`. -/
theorem fixed (v : Fin 3 → ℝ) (quality : ℝ) (answer : Fin 4) : fix (arrows v quality answer) answer = fun i => quality * v i := by
  funext i
  fin_cases answer <;> fin_cases i <;> simp [fix, arrows, turns]

/-- **Before it has come he knows nothing**: the four arrows add up to 0, and his qubit is an even mixture. -/
theorem nothing_early (v : Fin 3 → ℝ) (quality : ℝ) : (∀ i, ∑ answer, arrows v quality answer i = 0) ∧ ∑ answer, bob v quality answer = (1 / 2 : ℂ) • 1 := by
  constructor
  · intro i; fin_cases i <;> simp [arrows, turns, Fin.sum_univ_four]
  · simp only [protocol, Fin.sum_univ_four]
    ext b b'; fin_cases b <;> fin_cases b' <;> simp [qubit, arrows, turns] <;> ring

/-- **`fidelity`**: a pure state was sent, and what arrives is found in it with this chance, `Tr ρ_v ρ_out`. -/
theorem fidelity_eq {v : Fin 3 → ℝ} (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (quality : ℝ) (answer : Fin 4) :
    (qubit v * qubit (fix (arrows v quality answer) answer)).trace = fidelity quality := by
  have hc : (v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hI := I_sq
  rw [fixed, Matrix.trace_fin_two]
  simp [qubit, fidelity, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (quality / 2 : ℂ) * hc - (quality * (v 1 : ℂ) ^ 2 / 2) * hI

end QMKitChecks.Teleport
