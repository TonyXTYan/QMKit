/-
The Standard Model of the lab as one theory: its sum over diagrams, for any tree reaction, is the amplitude of the Lagrangian of SU(3) × SU(2) × U(1).
-/
import QMKitChecks.StandardRules
import QMKitChecks.StandardTravel
import QMKitChecks.Traces

/-!
# From the Lagrangian of the Standard Model to the number on the lab's screen

* `one_lagrangian` : the theory `fields` is what the gauge invariant Lagrangian says about two, three and four waves, with Feynman's gauge term and a neutrino that meets nothing.
  `any_numbers` : for any masses of matter (none for neutrinos) and any unitary `V` there is such a Lagrangian.
* `standard_model` : **for any outer waves of any particles**, with momenta that add up to 0 and no line inside on a mass shell, the sum over the lab's list of diagrams, each the
  product of the lab's rules and propagators with its one sign, is `i` times the action at the solution of the field equations. So `ℳ`, `−i` times the products, is that action.
* `two_and_two` : two rows and two columns of any matter: the lab's sum is one boson of any kind between the two fermion lines, in two ways with opposite signs.
* `lepton_pairs` : `e⁻e⁺ → μ⁻μ⁺` and all others with two different charged leptons: photon, Z and Higgs, with `Traces.exchange`. `photon_part` : the first of them is
  `Traces.photonPair`.
* `momenta_exist`, `electron_muon` : and there are momenta on the mass shells for which all conditions hold, whatever the masses.

In the list each line inside has all 18 names of `StandardTravel.Particle` in turn, where the lab's `build` takes only those that its table of vertices allows; the others are 0
here, because a wave has no part of that name. The colours of a line are inside its wave, where the lab has them in a table of their own.

Not here: widths, which the lab puts into a propagator where a line inside can be real, a charge that runs, and loops. The condition on the momenta asks for all masses of the
theory at once, also for those of particles that the reaction cannot have on that line.
-/

namespace QMKitChecks.StandardTheory

open Finset Minkowski Electroweak WeakVertices StandardFields StandardLagrangian StandardRules StandardTravel Trees Partitions
open Matter (theory lines)
open Diagrams (part)
open Signs (diagrams sign)

noncomputable section

variable (n : Numbers)

/-! ### One Lagrangian -/

/-- **One Lagrangian behind all rules.** Take any Yukawa matrices, with turns `u` that make their masses diagonal. The Lagrangian of SU(3) × SU(2) × U(1), with Feynman's gauge
term and a right-handed neutrino that meets nothing, has parts with two, three and four fields, and what these say about two, three and four plane waves is the theory `fields`
that the diagrams are made of. -/
theorem one_lagrangian {u : Turns} {Yu Yd Ye : Matrix (Fin 3) (Fin 3) ℂ} (fit : u.Fit n.weak Yu Yd Ye n.m) (hV : u.V = n.V) :
    ∃ L₂ L₃ L₄ : Point → ℂ, (∀ X, whole n Yu Yd Ye u X + gaugeTerm X + spectator X = L₂ X + L₃ X + L₄ X)
      ∧ (∀ (t : ℂ) X, L₂ (t • X) = t ^ 2 * L₂ X ∧ L₃ (t • X) = t ^ 3 * L₃ X ∧ L₄ (t • X) = t ^ 4 * L₄ X)
      ∧ (∀ p x y, Polarisation.two L₂ (point (-p) x) (point p y) = (fields n).free p x.1 y.1 + (fields n).dirac p x.2.1 y.2.2 + (fields n).dirac (-p) y.2.1 x.2.2)
      ∧ (∀ p q r x y z, Rules.three L₃ (point p x) (point q y) (point r z) = Diagrams.plainLast (fields n) p q r x y z)
      ∧ ∀ p q r s x y z v, Rules.four L₄ (point p x) (point q y) (point r z) (point s v) = (fields n).quartic p q r s x.1 y.1 z.1 v.1 :=
  ⟨freePart n, cubicPart n, quarticPart n, whole_eq n fit hV, fun t X => ⟨freePart_smul n t X, cubicPart_smul n t X, quarticPart_smul n t X⟩, free_from_lagrangian n,
    cubic_from_lagrangian n, quartic_from_lagrangian n⟩

/-- For all masses of matter and every unitary `V` there are Yukawa matrices and turns that lead to them. -/
theorem any_numbers (nu : ∀ i, n.m .nu i = 0) (hV : n.V ∈ Matrix.unitaryGroup (Fin 3) ℂ) : ∃ Yu Yd Ye : Matrix (Fin 3) (Fin 3) ℂ, ∃ u : Turns, u.Fit n.weak Yu Yd Ye n.m ∧ u.V = n.V :=
  lab_exists n.weak n.m nu hV

/-! ### All reactions -/

section Sum

variable {ι : Type*} [LinearOrder ι] (p : ι → Vec) (w : ι → Whole)

/-- What the lab adds up for the outer lines `N` with `l` as the last: over its list of diagrams, each with its one sign, the product of the rules, with every `i`. -/
def labSum (kinds : ι → Signs.Kind) (N : Finset ι) (l : ι) : ℂ := ((diagrams kinds N l).map fun t => (sign kinds t l : ℂ) * labClose n p w l t).sum

/-- **The lab's amplitude is that of the Standard Model.** Any number of outer lines, each a boson, a row or a column, with any wave of the theory. The momenta run in and add up
to 0. Every set of lines that a line inside can carry, two or more on either side, has a momentum that is on no mass shell. Then the sums of the diagrams solve the field
equations, and the lab's sum is `i` times the part of the action, at that solution, that goes with all outer lines together. -/
theorem standard_model {N : Finset ι} {l : ι} (hl : l ∈ N) (kinds : ι → Signs.Kind) (hw : ∀ i, part (kinds i) (w i) = w i) {odd : Finset ι} (hodd : ∀ i, i ∈ odd ↔ kinds i ≠ .boson)
    (zero : ∑ i ∈ N, p i = 0) (off : ∀ S ⊆ N, 2 ≤ S.card → 2 ≤ (N \ S).card → Off n (∑ i ∈ S, p i)) :
    Amplitudes.Answers (Waves.action (theory (fields n))) odd N (Waves.outer p w) (total (Waves.meeting (lines (fields n) (travels n))) odd (Waves.outer p w))
      ∧ labSum n p w kinds N l = Complex.I * Amplitudes.together (Waves.action (theory (fields n))) odd N (total (Waves.meeting (lines (fields n)
          (travels n))) odd (Waves.outer p w)) := by
  have h := Diagrams.lab_sum (fields n) (travels n) p w hl kinds hw hodd zero fun S hS c c' => undone n (off S hS c c')
  refine ⟨h.1, ?_⟩
  rw [h.2, labSum, ← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun t _ => ?_)
  rw [(labClose_eq n p w l t).1]
  ring

end Sum

/-! ### Two fermion lines -/

/-- What a row and a column say to a boson, whatever it is. -/
def pull (r c : Stuff) : Module.Dual ℂ Force := ((meetMap n).flip r).flip c

theorem pull_apply (r c : Stuff) (b : Force) : pull n r c b = meetForm n b r c := rfl

/-- One boson, of all kinds in turn, between two fermion lines, in the lab's rules: `−i` times (rule, propagator, rule). -/
def via (q : Vec) (r c r' c' : Stuff) : ℂ := -Complex.I * (Complex.I * meetForm n (labBoson n q (Complex.I • pull n r c)) r' c')

theorem off_neg {q : Vec} (h : Off n q) : Off n (-q) := by
  have e : dot (-q) (-q) = dot q q := by rw [dot_neg_left, dot_neg_right, neg_neg]
  exact ⟨e ▸ h.1, e ▸ h.2, e ▸ h.3, e ▸ h.4, fun s i => e ▸ h.5 s i⟩

/-- Lines 0 and 3 are columns and 1 and 2 are rows, as for `e⁻e⁺ → μ⁻μ⁺` in the lab: the positron that comes in and the muon that goes out are rows. -/
def fourKinds : Fin 4 → Signs.Kind := ![.column, .row, .row, .column]
def fourWaves (c₀ r₁ r₂ c₃ : Stuff) : Fin 4 → Whole := ![(0, 0, c₀), (0, r₁, 0), (0, r₂, 0), (0, 0, c₃)]

/-- The sets of two lines out of four. -/
theorem halves {P : Finset (Fin 4) → Prop} (h01 : P {0, 1}) (h02 : P {0, 2}) (h03 : P {0, 3}) (h12 : P {1, 2}) (h13 : P {1, 3}) (h23 : P {2, 3}) (S : Finset (Fin 4)) (c : 2 ≤ S.card)
    (c' : 2 ≤ (univ \ S).card) : P S := by
  have e : ∀ S : Finset (Fin 4), 2 ≤ S.card → 2 ≤ (univ \ S).card → S = {0, 1} ∨ S = {0, 2} ∨ S = {0, 3} ∨ S = {1, 2} ∨ S = {1, 3} ∨ S = {2, 3} := by decide
  rcases e S c c' with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem offs {p : Fin 4 → Vec} (zero : p 0 + p 1 + p 2 + p 3 = 0) (h1 : Off n (p 0 + p 1)) (h2 : Off n (p 0 + p 2)) (h3 : Off n (p 0 + p 3)) (S : Finset (Fin 4)) (c :
    2 ≤ S.card) (c' : 2 ≤ (univ \ S).card) :
    Off n (∑ i ∈ S, p i) := by
  have e1 : p 2 + p 3 = -(p 0 + p 1) := by rw [← add_eq_zero_iff_eq_neg, ← zero]; abel
  have e2 : p 1 + p 3 = -(p 0 + p 2) := by rw [← add_eq_zero_iff_eq_neg, ← zero]; abel
  have e3 : p 1 + p 2 = -(p 0 + p 3) := by rw [← add_eq_zero_iff_eq_neg, ← zero]; abel
  refine halves (P := fun S => Off n (∑ i ∈ S, p i)) ?_ ?_ ?_ ?_ ?_ ?_ S c c' <;> rw [sum_pair (by decide)]
  · exact h1
  · exact h2
  · exact h3
  · rw [e3]; exact off_neg n h3
  · rw [e2]; exact off_neg n h2
  · rw [e1]; exact off_neg n h1

section Pieces

variable (p : Fin 4 → Vec) (w : Fin 4 → Whole)

/-- All diagrams with these outer lines behind them, where all four lines are matter. -/
abbrev behind (S : Finset (Fin 4)) : Whole := Waves.into (lines (fields n) (travels n)) univ p w S

theorem total_one (i : Fin 4) : total (Waves.meeting (lines (fields n) (travels n))) univ (Waves.outer p w) {i} = Finsupp.single (p i) (w i) := by
  have e : ∀ i : Fin 4, firsts {i} = ∅ := by decide
  rw [total_eq, e]
  simp [Waves.outer]

theorem behind_one (i : Fin 4) : behind n p w {i} = w i := by
  have h := (Waves.total_single (lines (fields n) (travels n)) univ p w {i}).symm.trans (total_one n p w i)
  rw [sum_singleton] at h
  exact Finsupp.single_injective _ h

theorem behind_two {i j : Fin 4} (h : i < j) :
    behind n p w {i, j} = Matter.travel (travels n) (p i + p j) (Waves.source₂ (theory (fields n)) (p i) (p j) (w i) (w j)) := by
  have e : ∀ i j : Fin 4, i < j → firsts {i, j} = {{i}} ∧ ({i, j} : Finset (Fin 4)) \ {i} = {j} ∧ firsts ({j} : Finset (Fin 4)) = ∅ ∧ ∀ k, ({i, j} : Finset (Fin 4)) ≠ {k} := by decide
  obtain ⟨e1, e2, e3, e4⟩ := e i j h
  have s : sgn univ {i} {j} = 1 := by simp [sgn, h.not_gt]
  have t := (Waves.total_single (lines (fields n) (travels n)) univ p w {i, j}).symm
  rw [total_eq, e1, sum_singleton, sum_singleton, e2, e3, sum_empty, s, one_smul, add_zero, total_one, total_one, sum_pair h.ne] at t
  simp only [e4, ite_false, sum_const_zero, zero_add, Waves.meeting_two] at t
  refine Finsupp.single_injective _ (t.trans (((map_sum (Finsupp.singleAddHom (p i + p j)) _ univ).symm).trans ?_))
  exact congrArg _ (Waves.all_leave₂ (lines (fields n) (travels n)) (p i) (p j) (w i) (w j))

/-- A column and a row make bosons, with the sign of a column that stands before its row. -/
theorem make (q q' : Vec) (c r : Stuff) : (Matter.travel (travels n) (q + q') (Waves.source₂ (theory (fields n)) q q' (0, 0, c) (0, r, 0))).1 = -(Complex.I • labBoson n (q
    + q') (pull n r c)) := by
  have e : Waves.source₂ (theory (fields n)) q q' (0, 0, c) (0, r, 0) ∘ₗ .inl ℂ Force (Stuff × Stuff) = -pull n r c := LinearMap.ext fun χ => by
    change (fields n).cubic _ q q' χ 0 0 + Matter.meets (fields n) (χ, 0) (0, 0, c) (0, r, 0) = -(fields n).meet χ r c
    simp
  change (Complex.I • labBoson n (q + q')) _ = _
  rw [e, map_neg]; rfl

/-- Two rows make nothing. -/
theorem make_none (q q' : Vec) (r r' : Stuff) : Matter.travel (travels n) (q + q') (Waves.source₂ (theory (fields n)) q q' (0, r, 0) (0, r', 0)) = 0 := by
  have e : Waves.source₂ (theory (fields n)) q q' (0, r, 0) (0, r', 0) = 0 := LinearMap.ext fun χ => by
    change (fields n).cubic _ q q' χ.1 0 0 + Matter.meets (fields n) χ (0, r, 0) (0, r', 0) = 0
    simp
  rw [e, map_zero]

/-- The last vertex, where a column is left. -/
theorem last (a b d : Vec) (c : Stuff) (y z : Whole) : (theory (fields n)).cubic a b d (0, 0, c) y z = -meetForm n y.1 z.2.1 c - meetForm n z.1 y.2.1 c := by
  change (fields n).cubic a b d 0 y.1 z.1 + Matter.meets (fields n) (0, 0, c) y z = _
  simp [meet_eq]

theorem last_none (a b d e : Vec) (c : Stuff) (x y z : Whole) : (theory (fields n)).quartic a b d e (0, 0, c) x y z = 0 := by
  change (fields n).quartic a b d e 0 x.1 y.1 z.1 = 0
  simp

end Pieces

/-- **Two rows and two columns** of any matter, leptons or quarks: the lab's whole sum is one boson between the two fermion lines, in the two ways there are, with opposite signs.
-/
theorem two_and_two (p : Fin 4 → Vec) (zero : p 0 + p 1 + p 2 + p 3 = 0) (h1 : Off n (p 0 + p 1)) (h2 : Off n (p 0 + p 2)) (h3 : Off n (p 0 + p 3)) (c₀ r₁ r₂ c₃ : Stuff) :
    labSum n p (fourWaves c₀ r₁ r₂ c₃) fourKinds univ 3 = Complex.I * (via n (p 0 + p 2) r₂ c₀ r₁ c₃ - via n (p 0 + p 1) r₁ c₀ r₂ c₃) := by
  set w := fourWaves c₀ r₁ r₂ c₃ with hw
  have all : ∑ i, p i = 0 := by rw [Fin.sum_univ_four]; exact zero
  have hodd : ∀ i : Fin 4, i ∈ (univ : Finset (Fin 4)) ↔ fourKinds i ≠ .boson := by decide
  have parts : ∀ i, part (fourKinds i) (w i) = w i := by intro i; fin_cases i <;> rfl
  have off : ∀ S ⊆ (univ : Finset (Fin 4)), 2 ≤ S.card → 2 ≤ (univ \ S).card → Off n (∑ i ∈ S, p i) := fun S _ c c' => offs n zero h1 h2 h3 S c c'
  have flips : ∀ i, (theory (fields n)).flip (w i) = (-1 : ℂ) ^ count univ {i} • w i := by
    intro i
    change Matter.flip (w i) = _
    rw [count_single, ite_eq_left (mem_univ i), pow_one, neg_one_smul]
    fin_cases i <;> simp [w, fourWaves]
  have a := (Waves.lab_amplitude (lines (fields n) (travels n)) univ p w flips (Matter.inside _ _ fun S hS c c' => undone n (off S hS c c')) all (mem_univ 3)).2
  rw [(standard_model n p w (mem_univ 3) fourKinds parts hodd all off).2, a]
  refine congrArg _ ?_
  have e0 : (univ : Finset (Fin 4)) \ {3} = {0, 1, 2} := by decide
  have e1 : firsts ({0, 1, 2} : Finset (Fin 4)) = {{0}, {0, 1}, {0, 2}} := by decide
  have e2 : ({0, 1, 2} : Finset (Fin 4)) \ {0} = {1, 2} := by decide
  have e3 : ({0, 1, 2} : Finset (Fin 4)) \ {0, 1} = {2} := by decide
  have e4 : ({0, 1, 2} : Finset (Fin 4)) \ {0, 2} = {1} := by decide
  have s1 : sgn univ ({3} : Finset (Fin 4)) {0, 1, 2} = -1 := by simp [sgn]
  have s2 : sgn univ ({0, 1} : Finset (Fin 4)) {2} = 1 := by simp [sgn]
  have s3 : sgn univ ({0, 2} : Finset (Fin 4)) {1} = -1 := by simp [sgn]
  have b1 := behind_two n p w (show (0 : Fin 4) < 1 by decide)
  have b2 := behind_two n p w (show (0 : Fin 4) < 2 by decide)
  have b3 : behind n p w {1, 2} = 0 := (behind_two n p w (show (1 : Fin 4) < 2 by decide)).trans (make_none n _ _ r₁ r₂)
  have m1 : (behind n p w {0, 1}).1 = _ := (congrArg Prod.fst b1).trans (make n (p 0) (p 1) c₀ r₁)
  have m2 : (behind n p w {0, 2}).1 = _ := (congrArg Prod.fst b2).trans (make n (p 0) (p 2) c₀ r₂)
  have w3 : w 3 = (0, 0, c₃) := rfl
  have b1' : behind n p w {1} = (0, r₁, 0) := behind_one n p w 1
  have b2' : behind n p w {2} = (0, r₂, 0) := behind_one n p w 2
  have zero' : ∀ r c : Stuff, meetForm n 0 r c = 0 := fun r c => by change meetMap n 0 r c = 0; simp
  have none' : ∀ (b : Force) (c : Stuff), meetForm n b 0 c = 0 := fun b c => by change meetMap n b 0 c = 0; simp
  have out : ∀ (β : Force) (r c : Stuff), meetForm n (-(Complex.I • β)) r c = -(Complex.I * meetForm n β r c) := fun β r c => by
    change meetMap n _ r c = -(Complex.I * meetMap n β r c); simp
  have v : ∀ q r c r' c', via n q r c r' c' = Complex.I * meetForm n (labBoson n q (pull n r c)) r' c' := fun q r c r' c' => by
    rw [via, map_smul]
    change -Complex.I * (Complex.I * meetMap n (Complex.I • _) r' c') = Complex.I * meetMap n _ r' c'
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (-(Complex.I * meetMap n (labBoson n q (pull n r c)) r' c')) * Complex.I_mul_I
  rw [e0, e1]
  simp only [w3, last_none, mul_zero, sum_const_zero, add_zero]
  rw [sum_insert (by decide), sum_insert (by decide), e2, e3, s1, s2]
  simp only [sum_singleton, e4, s3, last, b3, b1', b2', m1, m2, Prod.fst_zero, Prod.snd_zero, zero', none', out, v]
  ring

/-! ### Two pairs of leptons -/

/-- The strengths of `hands` in the code for matter at a place: `−eQ` for the photon, and for the Z `−(g/cos θ)(T₃ − Q sin²θ)` for the left hand and `(g/cos θ) Q sin²θ` for the
right one. -/
def charge (a : Place) : ℝ := -(n.weak.e * ((a.species.kind.Q : ℚ) : ℝ))
def left (a : Place) : ℝ := -(n.weak.gz * (((a.species.kind.T3 : ℚ) : ℝ) - ((a.species.kind.Q : ℚ) : ℝ) * n.weak.sin ^ 2))
def right (a : Place) : ℝ := n.weak.gz * ((a.species.kind.Q : ℚ) : ℝ) * n.weak.sin ^ 2

theorem still_hands (b : Force) (a : Place) : still n b a = slash (pho b) * Traces.hand (charge n a) (charge n a) + slash (StandardFields.zed b) * Traces.hand (left n a) (right n a)
    + (-(n.mass a / n.weak.v) * hig b) • 1 := by
  have one : (1 : Matrix Spin Spin ℂ) = PL + PR := PL_add_PR.symm
  rw [still, Traces.hand_same, Traces.hand, mul_smul_comm, mul_one]
  simp only [charge, left, right, Species.Q, Species.T3, one, Matrix.mul_add, Matrix.mul_sub, mul_smul_comm, smul_add, smul_sub, smul_smul]
  push_cast
  module

/-- Between a lepton and itself there is no W and no gluon. -/
theorem grid_lepton (b : Force) (x : Bool × Fin 3) : grid n b (.inl x) (.inl x) = still n b (.inl x) := by
  have m : mix n (.inl x) (.inl x) = 0 := by obtain ⟨s, i⟩ := x; cases s <;> rfl
  have g : ∀ A, paint A (.inl x) (.inl x) = 0 := fun A => by obtain ⟨s, i⟩ := x; cases s <;> rfl
  simp [grid, m, g]

/-- And between two different charged leptons there is nothing. -/
theorem grid_apart (b : Force) {i j : Fin 3} (h : i ≠ j) : grid n b (.inl (false, i)) (.inl (false, j)) = 0 := by
  have g : ∀ A, paint A (.inl (false, i)) (.inl (false, j)) = 0 := fun A => rfl
  have m : ∀ i j, mix n (.inl (false, i)) (.inl (false, j)) = 0 := fun i j => rfl
  simp [grid, m, g, h]

theorem eq_of_dot {u v : Vec} (h : ∀ x, dot x u = dot x v) : u = v := by
  rw [← sub_eq_zero]
  exact eq_zero_of_dot fun x => by rw [dot_comm, dot_sub_right, h, sub_self]

/-- What a pair of leptons says to photon, Z and Higgs: the currents of the code. -/
theorem pull_lepton (x : Bool × Fin 3) (χ ψ : Dirac) :
    let J := Complex.I • pull n (Pi.single (.inl x) χ) (Pi.single (.inl x) ψ)
    raise (J ∘ₗ inPho) = Complex.I • Traces.current (charge n (.inl x)) (charge n (.inl x)) χ ψ ∧ raise (J ∘ₗ inZed) = Complex.I • Traces.current (left n (.inl x))
        (right n (.inl x)) χ ψ
      ∧ J (inHig 1) = Complex.I * (-(n.mass (.inl x) / n.weak.v) * (χ ⬝ᵥ ψ)) := by
  intro J
  have e : ∀ b, J b = Complex.I * cur (still n b (.inl x)) χ ψ := fun b => by
    change Complex.I • pull n _ _ b = _
    rw [pull_apply, meet_single, grid_lepton, smul_eq_mul]
  refine ⟨eq_of_dot fun v => ?_, eq_of_dot fun v => ?_, ?_⟩
  · rw [dot_raise, LinearMap.comp_apply, e, still_hands, dot_smul_right, dot_comm v, Traces.current_dot]
    simp [inPho, pho, StandardFields.zed, hig, cur_apply]
  · rw [dot_raise, LinearMap.comp_apply, e, still_hands, dot_smul_right, dot_comm v, Traces.current_dot]
    simp [inZed, pho, StandardFields.zed, hig, cur_apply]
  · rw [e, still_hands, cur_add, cur_add, cur_smul]
    simp [inHig, pho, StandardFields.zed, hig, cur_apply]

/-- Between two pairs of leptons there are photon, Z and Higgs. For neutrinos the charge is 0, and the Z has their left hand alone. -/
theorem via_leptons (q : Vec) (x y : Bool × Fin 3) (χ ψ χ' ψ' : Dirac) :
    via n q (Pi.single (.inl x) χ) (Pi.single (.inl x) ψ) (Pi.single (.inl y) χ') (Pi.single (.inl y) ψ')
      = Traces.exchange (charge n (.inl x)) (charge n (.inl x)) (charge n (.inl y)) (charge n (.inl y)) (over q 0) q 0 χ ψ χ' ψ'
        + Traces.exchange (left n (.inl x)) (right n (.inl x)) (left n (.inl y)) (right n (.inl y)) (over q n.weak.mZ) q n.weak.mZ χ ψ χ' ψ'
        - n.mass (.inl x) * n.mass (.inl y) / n.weak.v ^ 2 * over q n.weak.mH * ((χ ⬝ᵥ ψ) * (χ' ⬝ᵥ ψ')) := by
  obtain ⟨a, z, h⟩ := pull_lepton n x χ ψ
  rw [via, meet_single, grid_lepton, still_hands]
  have p1 : pho (labBoson n q (Complex.I • pull n (Pi.single (.inl x) χ) (Pi.single (.inl x) ψ))) = Polarisation.travel (over q 0) q 0 _ :=
      congrArg (Polarisation.travel (over q 0) q 0) a
  have p2 : StandardFields.zed (labBoson n q (Complex.I • pull n (Pi.single (.inl x) χ) (Pi.single (.inl x) ψ))) = Polarisation.travel (over q n.weak.mZ) q n.weak.mZ _ :=
      congrArg (Polarisation.travel (over q n.weak.mZ) q n.weak.mZ) z
  have p3 : hig (labBoson n q (Complex.I • pull n (Pi.single (.inl x) χ) (Pi.single (.inl x) ψ))) = Polarisation.travelHiggs (over q n.weak.mH) _ :=
      congrArg (Polarisation.travelHiggs (over q n.weak.mH)) h
  rw [p1, p2, p3, cur_add, cur_add, cur_smul]
  simp only [Traces.exchange, cur_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Polarisation.travelHiggs]
  have hI := Complex.I_mul_I
  linear_combination (n.mass (.inl x) * n.mass (.inl y) / n.weak.v ^ 2 * over q n.weak.mH * ((χ ⬝ᵥ ψ) * (χ' ⬝ᵥ ψ')) * (1 - Complex.I * Complex.I)) * hI

/-- **`e⁻e⁺ → μ⁻μ⁺`** and every reaction like it, with two different charged leptons `i` and `j`: the rows and columns are those of the electron and positron that come in (0 and
1) and of the muon and antimuon that go out (2 and 3), with any spins. The lab's whole sum, over all its diagrams, is photon, Z and Higgs with the momentum of the pair, each as
`Traces.exchange` has it. The factor in front is `−i`: `i` because the sum is `iℳ`, and `−1` for the order of the four fermions, the same for all three. -/
theorem lepton_pairs {i j : Fin 3} (ij : i ≠ j) (p : Fin 4 → Vec) (zero : p 0 + p 1 + p 2 + p 3 = 0) (h1 : Off n (p 0 + p 1)) (h2 : Off n (p 0 + p 2))
    (h3 : Off n (p 0 + p 3)) (ψ χ χ' ψ' : Dirac) :
    let a : Place := .inl (false, i)
    let b : Place := .inl (false, j)
    let q := p 0 + p 1
    labSum n p (fourWaves (Pi.single a ψ) (Pi.single a χ) (Pi.single b χ') (Pi.single b ψ')) fourKinds univ 3
      = -Complex.I * (Traces.exchange n.weak.e n.weak.e n.weak.e n.weak.e (over q 0) q 0 χ ψ χ' ψ'
        + Traces.exchange (left n a) (right n a) (left n a) (right n a) (over q n.weak.mZ) q n.weak.mZ χ ψ χ' ψ'
        - n.m .el i * n.m .el j / n.weak.v ^ 2 * over q n.weak.mH * ((χ ⬝ᵥ ψ) * (χ' ⬝ᵥ ψ'))) := by
  intro a b q
  have c : ∀ k, charge n (.inl (false, k)) = n.weak.e := fun k => by simp [charge, Place.species, Species.kind, Electroweak.lepton]
  have none : pull n (Pi.single b χ') (Pi.single a ψ) = 0 := LinearMap.ext fun β => by
    rw [pull_apply, meet_single, grid_apart n β ij.symm, cur_zero]; rfl
  have zero' : via n (p 0 + p 2) (Pi.single b χ') (Pi.single a ψ) (Pi.single a χ) (Pi.single b ψ') = 0 := by
    rw [via, none, smul_zero, map_zero]
    change -Complex.I * (Complex.I * meetMap n 0 _ _) = 0
    simp
  have same : left n b = left n a ∧ right n b = right n a := ⟨rfl, rfl⟩
  rw [two_and_two n p zero h1 h2 h3, zero', via_leptons, c, c, same.1, same.2]
  change _ = -Complex.I * (_ + _ - n.mass a * n.mass b / n.weak.v ^ 2 * _ * _)
  ring

/-- The first of the three, with the spinors of the lab, is the diagram whose square and rate `Traces.photon_pair` and `Textbook.muon_pairs` have. -/
theorem photon_part {p₁ p₂ k₁ k₂ : Spinors.Real4} {s : ℝ} (e m m' : ℝ) (hs : dot (Spinors.vec p₁ + Spinors.vec p₂) (Spinors.vec p₁ + Spinors.vec p₂) = s) (s0 : s ≠ 0) (i j f g : Bool) :
    Traces.exchange e e e e (over (Spinors.vec p₁ + Spinors.vec p₂) 0) (Spinors.vec p₁ + Spinors.vec p₂) 0 (Spinors.row (Spinors.v p₂ m j)) (Spinors.u p₁ m i)
        (Spinors.row (Spinors.u k₁ m' f)) (Spinors.v k₂ m' g)
      = Traces.photonPair e e p₁ p₂ k₁ k₂ m m' s i j f g := by
  rw [Traces.photonPair, Spinors.share_eq _ _ (.inl s0), over, hs]
  simp

/-- **There are such reactions.** Whatever the masses: two particles of the mass `m₁` that meet head on with enough energy and become two of the mass `m₂` at right angles are on
their mass shells, their momenta add up, and none of the three momenta that a line inside could have is on a mass shell of the theory. -/
theorem momenta_exist (m₁ m₂ : ℝ) : ∃ p₁ p₂ k₁ k₂ : Spinors.Real4, (Spinors.OnShell p₁ m₁ ∧ Spinors.OnShell p₂ m₁ ∧ Spinors.OnShell k₁ m₂ ∧ Spinors.OnShell k₂ m₂)
    ∧ Spinors.vec p₁ + Spinors.vec p₂ + -Spinors.vec k₁ + -Spinors.vec k₂ = 0 ∧ Off n (Spinors.vec p₁ + Spinors.vec p₂) ∧ Off n (Spinors.vec p₁ + -Spinors.vec k₁)
        ∧ Off n (Spinors.vec p₁ + -Spinors.vec k₂) := by
  have high : ∀ {q : Vec} {x : ℝ}, dot q q = x → x ≠ 0 → (∀ M : ℝ, (M = n.weak.mW ∨ M = n.weak.mZ ∨ M = n.weak.mH ∨ ∃ s i, M = n.m s i) → x ≠ M ^ 2) → Off n q := by
    intro q x e x0 h
    have c : ∀ M : ℝ, x ≠ M ^ 2 → dot q q ≠ (M : ℂ) ^ 2 := fun M hM => by rw [e]; exact_mod_cast hM
    exact ⟨by rw [e]; exact_mod_cast x0, c _ (h _ (.inl rfl)), c _ (h _ (.inr (.inl rfl))), c _ (h _ (.inr (.inr (.inl rfl)))), fun s i => c _ (h _ (.inr (.inr (.inr ⟨s, i, rfl⟩))))⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, 0 < E ∧ m₁ ^ 2 < E ^ 2 ∧ m₂ ^ 2 < E ^ 2 ∧ ∀ M : ℝ, (M = n.weak.mW ∨ M = n.weak.mZ ∨ M = n.weak.mH ∨ ∃ s i, M = n.m s i) → M ^ 2 < E ^ 2 := by
    let B := |m₁| + |m₂| + |n.weak.mW| + |n.weak.mZ| + |n.weak.mH| + ∑ s, ∑ i, |n.m s i|
    have each : ∀ s i, |n.m s i| ≤ ∑ s, ∑ i, |n.m s i| := fun s i =>
      (single_le_sum (f := fun i => |n.m s i|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans (single_le_sum (f := fun s => ∑ i, |n.m s i|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ s))
    have all : 0 ≤ ∑ s, ∑ i, |n.m s i| := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    have a1 := abs_nonneg m₁; have a2 := abs_nonneg m₂; have a3 := abs_nonneg n.weak.mW; have a4 := abs_nonneg n.weak.mZ; have a5 := abs_nonneg n.weak.mH
    have sq : ∀ M : ℝ, |M| ≤ B → M ^ 2 < (B + 1) ^ 2 := fun M h => sq_lt_sq' (by linarith [neg_abs_le M]) (by linarith [le_abs_self M])
    refine ⟨B + 1, by positivity, sq _ (by simp only [B]; linarith), sq _ (by simp only [B]; linarith), ?_⟩
    rintro M (rfl | rfl | rfl | ⟨s, i, rfl⟩) <;> refine sq _ ?_ <;> simp only [B]
    · linarith
    · linarith
    · linarith
    · linarith [each s i]
  obtain ⟨E0, l1, l2, big⟩ := hE
  let a := √(E ^ 2 - m₁ ^ 2)
  let b := √(E ^ 2 - m₂ ^ 2)
  have ha : a ^ 2 = E ^ 2 - m₁ ^ 2 := Real.sq_sqrt (by linarith)
  have hb : b ^ 2 = E ^ 2 - m₂ ^ 2 := Real.sq_sqrt (by linarith)
  have s : ∀ M : ℝ, M ^ 2 < E ^ 2 → 4 * E ^ 2 ≠ M ^ 2 := fun M h => by nlinarith
  have t : ∀ M : ℝ, -(a ^ 2 + b ^ 2) ≠ M ^ 2 := fun M => by nlinarith [sq_nonneg M]
  refine ⟨![E, 0, 0, a], ![E, 0, 0, -a], ![E, b, 0, 0], ![E, -b, 0, 0], ⟨⟨E0, ?_⟩, ⟨E0, ?_⟩, ⟨E0, ?_⟩, ⟨E0, ?_⟩⟩, ?_, ?_, ?_, ?_⟩
  · simp [ha]
  · simp [ha]
  · simp [hb]
  · simp [hb]
  · ext μ; fin_cases μ <;> simp [Spinors.vec]
  · refine high (x := 4 * E ^ 2) ?_ (by positivity) fun M hM => s M (big M hM)
    simp [dot, Spinors.vec]; ring
  · refine high (x := -(a ^ 2 + b ^ 2)) ?_ (by nlinarith) fun M _ => t M
    simp [dot, Spinors.vec]; ring
  · refine high (x := -(a ^ 2 + b ^ 2)) ?_ (by nlinarith) fun M _ => t M
    simp [dot, Spinors.vec]; ring

/-- **`e⁻e⁺ → μ⁻μ⁺` in the lab, from its Lagrangian to its number**: for two different charged leptons there are momenta on their mass shells for which, with the spinors of the
lab and for all spins, the lab's whole sum is `−i` times photon, Z and Higgs, the first as in `Traces.photonPair`. -/
theorem electron_muon {i j : Fin 3} (ij : i ≠ j) : ∃ p₁ p₂ k₁ k₂ : Spinors.Real4,
    (Spinors.OnShell p₁ (n.m .el i) ∧ Spinors.OnShell p₂ (n.m .el i) ∧ Spinors.OnShell k₁ (n.m .el j) ∧ Spinors.OnShell k₂ (n.m .el j)) ∧ ∀ f g h k : Bool,
      let a : Place := .inl (false, i)
      let b : Place := .inl (false, j)
      let q := Spinors.vec p₁ + Spinors.vec p₂
      let ψ := Spinors.u p₁ (n.m .el i) f
      let χ := Spinors.row (Spinors.v p₂ (n.m .el i) g)
      let χ' := Spinors.row (Spinors.u k₁ (n.m .el j) h)
      let ψ' := Spinors.v k₂ (n.m .el j) k
      labSum n ![Spinors.vec p₁, Spinors.vec p₂, -Spinors.vec k₁, -Spinors.vec k₂] (fourWaves (Pi.single a ψ) (Pi.single a χ) (Pi.single b χ') (Pi.single b ψ')) fourKinds univ 3
        = -Complex.I * (Traces.exchange n.weak.e n.weak.e n.weak.e n.weak.e (over q 0) q 0 χ ψ χ' ψ'
          + Traces.exchange (left n a) (right n a) (left n a) (right n a) (over q n.weak.mZ) q n.weak.mZ χ ψ χ' ψ'
          - n.m .el i * n.m .el j / n.weak.v ^ 2 * over q n.weak.mH * ((χ ⬝ᵥ ψ) * (χ' ⬝ᵥ ψ'))) := by
  obtain ⟨p₁, p₂, k₁, k₂, shells, zero, h1, h2, h3⟩ := momenta_exist n (n.m .el i) (n.m .el j)
  exact ⟨p₁, p₂, k₁, k₂, shells, fun f g h k => lepton_pairs n ij _ zero h1 h2 h3 _ _ _ _⟩

end

end QMKitChecks.StandardTheory
