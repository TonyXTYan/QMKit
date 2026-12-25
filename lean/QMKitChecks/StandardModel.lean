/-
The Standard Model lab: what its list of vertices keeps, what any diagram made of them keeps, and three formulas of its code.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The vertices, the diagrams and a few formulas of the Standard Model lab

`demos/parts/standard-model.js` lists the vertices, `demos/parts/feynman-sandbox.js` joins them, and `demos/parts/feynman.js` works out what they give.

* `vertices_balance` : charge, quark number, lepton number and the lepton number of each generation add up to 0 at every one of the 74 fillings.
* `diagram_balance` : so they do over the outer lines of every diagram, with loops or without. The sandbox needs to check nothing else.
* `subset_sum` : the entries of the table that belong to some of the diagrams add up to `|sum of their amplitudes|²`.
* `momentum_energy` : the momentum that `collide` gives two particles is the one with which their energies add up to `E`.
* `running_solves`, `running_one` : the equation that `strong` solves is the two-loop running of the coupling, and it has one solution.
-/

namespace QMKitChecks.StandardModel

open Finset

/-! ### The list of vertices -/

/-- What a line can be, up to swapping matter and antimatter. The number is the generation. -/
inductive Kind
  | up (g : Fin 3) | down (g : Fin 3) | neutrino (g : Fin 3) | lepton (g : Fin 3)
  | W | photon | gluon | Z | higgs
  deriving DecidableEq

/-- Three times the electric charge, quarks less antiquarks, and leptons less antileptons in each generation, where a `W` changes no generation. -/
abbrev Load := ℤ × ℤ × ℤ × ℤ × ℤ

/-- `1` in the place of generation `g`. -/
def mark (g : Fin 3) : ℤ × ℤ × ℤ := (if g = 0 then 1 else 0, if g = 1 then 1 else 0, if g = 2 then 1 else 0)

/-- What a particle carries. `W` stands for `W⁺`. -/
def carries : Kind → Load
  | .up _ => (2, 1, 0, 0, 0)
  | .down _ => (-1, 1, 0, 0, 0)
  | .neutrino g => (0, 0, mark g)
  | .lepton g => (-3, 0, mark g)
  | .W => (3, 0, 0, 0, 0)
  | _ => 0

/-- A line that enters a vertex: a particle, or its antiparticle if the flag is up. -/
abbrev Line := Kind × Bool

/-- What a line brings to a vertex. -/
def load (l : Line) : Load := if l.2 then -carries l.1 else carries l.1

/-- The antiparticle's line, `anti` in the code. -/
def anti (l : Line) : Line := (l.1, !l.2)

theorem load_anti (l : Line) : load (anti l) = -load l := by
  rcases l with ⟨k, _ | _⟩ <;> simp [load, anti]

/-- The three generations. -/
def gens : List (Fin 3) := [0, 1, 2]
/-- Matter with electric charge. -/
def charged : List Kind := gens.map .up ++ gens.map .down ++ gens.map .lepton
/-- Matter with colour. -/
def quarks : List Kind := gens.map .up ++ gens.map .down
/-- All matter. -/
def matter : List Kind := charged ++ gens.map .neutrino
/-- `k`, its antiparticle and a boson. -/
def pair (b k : Kind) : List Line := [(k, false), (k, true), (b, false)]
/-- The two vertices at which a `W` turns `u` and `d` into each other. -/
def turn (u d : Kind) : List (List Line) := [[(u, false), (d, true), (.W, true)], [(d, false), (u, true), (.W, false)]]

/-- Every way to fill the lines of every vertex, as `VERTICES` in the code has them. -/
def vertices : List (List Line) :=
  let w : Line := (.W, false)
  let w' : Line := (.W, true)
  let a : Line := (.photon, false)
  let z : Line := (.Z, false)
  let g : Line := (.gluon, false)
  let h : Line := (.higgs, false)
  charged.map (pair .photon) ++ quarks.map (pair .gluon) ++ matter.map (pair .Z) ++ charged.map (pair .higgs)
    ++ gens.flatMap (fun i => turn (.neutrino i) (.lepton i))
    ++ gens.flatMap (fun i => gens.flatMap fun j => turn (.up i) (.down j))
    ++ [[w, w', a], [w, w', z], [g, g, g], [w, w', h], [z, z, h], [h, h, h], [g, g, g, g], [w, w, w', w'], [w, w', z, z], [w, w', a, a], [w, w', a, z],
      [w, w', h, h], [z, z, h, h], [h, h, h, h]]

theorem vertices_count : vertices.length = 74 := by decide

/-- Everything that a vertex must keep is kept at each of them. -/
theorem vertices_balance : ∀ v ∈ vertices, (v.map load).sum = 0 := by decide

/-- A list that is wrong would not pass: two electrons and a photon. -/
example : (([(.lepton 0, false), (.lepton 0, false), (.photon, false)] : List Line).map load).sum ≠ 0 := by decide

/-! ### Diagrams -/

/-- Ends of lines at vertices, some of them joined in pairs of opposite load. If each vertex keeps the load, then so do the ends that are left over, which are the diagram's outer
lines. It does not matter how the vertices hang together, or how many loops there are. -/
theorem diagram_balance {E V M : Type*} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [AddCommGroup M] (place : E → V) (q : E → M)
    (keeps : ∀ v, ∑ e with place e = v, q e = 0) (joined : Finset E) (mate : E → E) (stays : ∀ e ∈ joined, mate e ∈ joined) (other : ∀ e ∈ joined, mate e ≠ e)
    (back : ∀ e ∈ joined, mate (mate e) = e) (opposite : ∀ e ∈ joined, q (mate e) = -q e) : ∑ e ∈ joinedᶜ, q e = 0 := by
  have whole : ∑ e, q e = 0 := by
    rw [← sum_fiberwise univ place q]
    exact sum_eq_zero fun v _ => keeps v
  have inside : ∑ e ∈ joined, q e = 0 :=
    sum_involution (fun e _ => mate e) (fun e he => by rw [opposite e he, add_neg_cancel]) (fun e he _ => other e he) stays back
  rw [← sum_add_sum_compl joined q, inside, zero_add] at whole
  exact whole

/-! ### Some of the diagrams -/

/-- `total(table, on)` for a table of `aᵢ āⱼ`: what some diagrams give without the others is the square of the sum of their arrows. -/
theorem subset_sum {ι : Type*} (on : Finset ι) (a : ι → ℂ) :
    ∑ i ∈ on, ∑ j ∈ on, (a i * (starRingEnd ℂ) (a j)).re = Complex.normSq (∑ i ∈ on, a i) := by
  have h : ((Complex.normSq (∑ i ∈ on, a i) : ℝ) : ℂ) = ∑ i ∈ on, ∑ j ∈ on, a i * (starRingEnd ℂ) (a j) := by
    rw [← Complex.mul_conj, map_sum, sum_mul_sum]
  have := congrArg Complex.re h
  simpa using this.symm

/-! ### Two particles about their common middle -/

/-- `momentum(E, a, b)²` in the code. -/
noncomputable def pSq (E a b : ℝ) : ℝ := (E ^ 2 - (a + b) ^ 2) * (E ^ 2 - (a - b) ^ 2) / (4 * E ^ 2)

theorem pSq_swap (E a b : ℝ) : pSq E a b = pSq E b a := by
  unfold pSq
  ring

theorem energy_one {E a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 < E) (enough : a + b ≤ E) :
    √(pSq E a b + a ^ 2) = (E ^ 2 + a ^ 2 - b ^ 2) / (2 * E) := by
  have square : pSq E a b + a ^ 2 = ((E ^ 2 + a ^ 2 - b ^ 2) / (2 * E)) ^ 2 := by
    unfold pSq
    field_simp
    ring
  rw [square, Real.sqrt_sq]
  apply div_nonneg _ (by linarith)
  nlinarith [mul_self_le_mul_self (add_nonneg ha hb) enough, mul_nonneg ha hb]

/-- With this momentum, one along and one against, the two energies are all of `E`. -/
theorem momentum_energy {E a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 < E) (enough : a + b ≤ E) :
    √(pSq E a b + a ^ 2) + √(pSq E a b + b ^ 2) = E := by
  rw [energy_one ha hb hE enough, pSq_swap, energy_one hb ha hE (by linarith)]
  field_simp
  ring

/-! ### The strong coupling -/

/-- `f` in `strong`: it grows in proportion to the logarithm of the scale. -/
noncomputable def scaleOf (c a : ℝ) : ℝ := 1 / a + c * Real.log (c * a / (1 + c * a))

theorem scaleOf_deriv {c a : ℝ} (hc : 0 < c) (ha : 0 < a) : HasDerivAt (scaleOf c) (-1 / (a ^ 2 * (1 + c * a))) a := by
  have hca : 0 < c * a := mul_pos hc ha
  have h1 : HasDerivAt (fun x : ℝ => c * x) c a := by simpa using (hasDerivAt_id a).const_mul c
  have h2 : HasDerivAt (fun x : ℝ => 1 + c * x) c a := by simpa using h1.const_add 1
  have hq : HasDerivAt (fun x : ℝ => c * x / (1 + c * x)) ((c * (1 + c * a) - c * a * c) / (1 + c * a) ^ 2) a := h1.div h2 (by positivity)
  have h3 : HasDerivAt (fun x : ℝ => Real.log (c * x / (1 + c * x))) ((c * (1 + c * a) - c * a * c) / (1 + c * a) ^ 2 / (c * a / (1 + c * a))) a := hq.log (by positivity)
  have h4 : HasDerivAt (fun x : ℝ => 1 / x) (-1 / a ^ 2) a := by simpa [neg_div] using hasDerivAt_inv ha.ne'
  refine (h4.add (h3.const_mul c)).congr_deriv ?_
  field_simp
  ring

/-- A coupling that obeys the equation in `strong` runs as two loops say, `da/dL = −b a² (1 + c a)` with `L = ln μ²`. -/
theorem running_solves {a : ℝ → ℝ} {b c K L a' : ℝ} (hc : 0 < c) (ha : 0 < a L) (obeys : ∀ L, scaleOf c (a L) = b * L + K) (slope : HasDerivAt a a' L) :
    a' = -b * a L ^ 2 * (1 + c * a L) := by
  have hca : 0 < c * a L := mul_pos hc ha
  have h1 : HasDerivAt (fun L => scaleOf c (a L)) (-1 / (a L ^ 2 * (1 + c * a L)) * a') L := (scaleOf_deriv hc ha).comp L slope
  have h2 : HasDerivAt (fun L => scaleOf c (a L)) b L := by
    have : HasDerivAt (fun L => b * L + K) b L := by simpa using ((hasDerivAt_id L).const_mul b).add_const K
    exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall obeys)
  have h := h1.unique h2
  field_simp at h
  linarith

/-- And there is one such coupling at each scale, so whatever Newton's method comes to rest at is the right one. -/
theorem running_one {c : ℝ} (hc : 0 < c) : Set.InjOn (scaleOf c) (Set.Ioi 0) := by
  have falls : StrictAntiOn (scaleOf c) (Set.Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    · exact fun a ha => (scaleOf_deriv hc ha).continuousAt.continuousWithinAt
    · intro a ha
      rw [interior_Ioi] at ha
      have ha : 0 < a := ha
      rw [(scaleOf_deriv hc ha).deriv]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact falls.injOn

end QMKitChecks.StandardModel
