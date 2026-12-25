/-
The amplitude of a reaction at the lowest order, and why it does not matter on which outer line the diagrams end.
-/
import QMKitChecks.Trees

/-!
# From the action to the amplitude

The action has a free part `K`, a cubic and a quartic part, each given by what it says about two, three or four waves together. The field equations are that the action does not change:

  `K(χ, Φ) + ½ cubic(χ, Φ, Φ) + ⅙ quartic(χ, Φ, Φ, Φ) = 0` for every `χ`.

They can be solved for every set of outer lines whose momenta do not add up to that of a free wave. For all lines but one they do add up to it, minus that of the last, and there a push is
left that the free part cannot take. That push on the last wave is the amplitude ℳ.

* `amplitude` : the push of all the other lines on the last one, which is what `amplitudes` in `feynman.js` works out: its last vertex, closed with the last outer wave.
* `any_last` : it is the same whichever line is taken as the last.
* `is_action` : it is the part of the action at the solution that goes with all outer lines together, free part included.
* `trees_answer`, `amplitude_trees` : the sum of all tree diagrams is the field that the amplitude needs, if each propagator undoes the free part, and so the amplitude is the sum of all
  tree diagrams with the last line attached.
-/

namespace QMKitChecks.Amplitudes

open Finset Partitions Trees

/-- An action, by what it says about waves together. The order matters only through the signs of fermions. -/
structure Action (V : Type*) [AddCommGroup V] [Module ℂ V] where
  flip : V →ₗ[ℂ] V
  K : V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  cubic : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  quartic : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ
  K_swap : ∀ (m n : ℕ) x y, flip x = (-1 : ℂ) ^ m • x → flip y = (-1 : ℂ) ^ n • y → K y x = (-1) ^ (m * n) * K x y
  cubic_swap : ∀ (m n : ℕ) x y z, flip x = (-1 : ℂ) ^ m • x → flip y = (-1 : ℂ) ^ n • y → cubic y x z = (-1) ^ (m * n) * cubic x y z
  cubic_swap' : ∀ (m n : ℕ) x y z, flip y = (-1 : ℂ) ^ m • y → flip z = (-1 : ℂ) ^ n • z → cubic x z y = (-1) ^ (m * n) * cubic x y z
  quartic_swap : ∀ (m n : ℕ) x y z u, flip x = (-1 : ℂ) ^ m • x → flip y = (-1 : ℂ) ^ n • y → quartic y x z u = (-1) ^ (m * n) * quartic x y z u
  quartic_swap' : ∀ (m n : ℕ) x y z u, flip y = (-1 : ℂ) ^ m • y → flip z = (-1 : ℂ) ^ n • z → quartic x z y u = (-1) ^ (m * n) * quartic x y z u
  quartic_swap'' : ∀ (m n : ℕ) x y z u, flip z = (-1 : ℂ) ^ m • z → flip u = (-1 : ℂ) ^ n • u → quartic x y u z = (-1) ^ (m * n) * quartic x y z u

variable {ι : Type*} [LinearOrder ι] {V : Type*} [AddCommGroup V] [Module ℂ V] (A : Action V) (odd : Finset ι)

noncomputable section

/-- What the interaction does to a wave `χ`, from the part of the field that goes with the outer lines `S`. -/
def push (Φ : Finset ι → V) (S : Finset ι) (χ : V) : ℂ :=
  (1 / 2) * ∑ B ∈ S.powerset, sgn odd B (S \ B) * A.cubic χ (Φ B) (Φ (S \ B))
    + (1 / 6) * ∑ B ∈ S.powerset, ∑ C ∈ (S \ B).powerset, sgn odd B C * sgn odd B ((S \ B) \ C) * sgn odd C ((S \ B) \ C) * A.quartic χ (Φ B) (Φ C) (Φ ((S \ B) \ C))

/-- `Φ` answers to the outer waves `w` of the lines `N`: it is 0 with all off, `w i` with one on, and solves the field equations for every set of lines that a line inside can carry,
which has two lines or more on either side. -/
structure Answers (N : Finset ι) (w : ι → V) (Φ : Finset ι → V) : Prop where
  off : Φ ∅ = 0
  one : ∀ i ∈ N, Φ {i} = w i
  kind : ∀ S, A.flip (Φ S) = (-1 : ℂ) ^ count odd S • Φ S
  field : ∀ S ⊆ N, 2 ≤ S.card → 2 ≤ (N \ S).card → ∀ χ, A.K χ (Φ S) + push A odd Φ S χ = 0

/-- The amplitude with the line `n` as the last. The sign puts the last line first, where the field equation has it. -/
def amplitude (N : Finset ι) (Φ : Finset ι → V) (n : ι) : ℂ := sgn odd {n} (N \ {n}) * push A odd Φ (N \ {n}) (Φ {n})

/-- The cubic part of the action for a choice of parts, with the sign for sorting them. -/
def cubicOf (A : Action V) (odd : Finset ι) (Φ : Finset ι → V) (B C D : Finset ι) : ℂ := sgn odd B C * sgn odd B D * sgn odd C D * A.cubic (Φ B) (Φ C) (Φ D)

/-- The quartic part. -/
def quarticOf (A : Action V) (odd : Finset ι) (Φ : Finset ι → V) (B C D E : Finset ι) : ℂ :=
  sgn odd B C * sgn odd B D * sgn odd B E * sgn odd C D * sgn odd C E * sgn odd D E * A.quartic (Φ B) (Φ C) (Φ D) (Φ E)

/-- The part of the action that goes with all outer lines together. A wave that is free has no free action, so in the free part both have two lines or more. -/
def together (N : Finset ι) (Φ : Finset ι → V) : ℂ :=
  (1 / 2) * ∑ B ∈ N.powerset, (if 2 ≤ B.card ∧ 2 ≤ (N \ B).card then sgn odd B (N \ B) * A.K (Φ B) (Φ (N \ B)) else 0)
    + (1 / 6) * ∑ B ∈ N.powerset, ∑ C ∈ (N \ B).powerset, cubicOf A odd Φ B C ((N \ B) \ C)
    + (1 / 24) * ∑ B ∈ N.powerset, ∑ C ∈ (N \ B).powerset, ∑ D ∈ ((N \ B) \ C).powerset, quarticOf A odd Φ B C D (((N \ B) \ C) \ D)

variable {A odd}

theorem push_empty {Φ : Finset ι → V} (h : Φ ∅ = 0) (χ : V) : push A odd Φ ∅ χ = 0 := by simp [push, h]

theorem push_single {Φ : Finset ι → V} (h : Φ ∅ = 0) (i : ι) (χ : V) : push A odd Φ {i} χ = 0 := by
  have two : ∀ B ∈ ({i} : Finset ι).powerset, B = ∅ ∨ {i} \ B = ∅ := fun B hB => by
    rcases subset_singleton_iff.1 (mem_powerset.1 hB) with rfl | rfl <;> simp
  rw [push, sum_eq_zero, sum_eq_zero]
  · simp
  · intro B hB
    refine sum_eq_zero fun C hC => ?_
    rcases two B hB with e | e
    · simp [e, h]
    · rw [e, powerset_empty, mem_singleton] at hC
      simp [hC, h]
  · intro B hB
    rcases two B hB with e | e <;> simp [e, h]

private theorem sq (n : ℕ) : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num

section Parts

variable {Φ : Finset ι → V} (kind : ∀ S, A.flip (Φ S) = (-1 : ℂ) ^ count odd S • Φ S)
include kind

theorem cubicOf_swap {B C D : Finset ι} (h : Disjoint B C) : cubicOf A odd Φ B C D = cubicOf A odd Φ C B D := by
  rw [cubicOf, cubicOf, A.cubic_swap _ _ _ _ _ (kind B) (kind C), sgn_swap odd h]
  linear_combination (-(sgn odd B C * sgn odd B D * sgn odd C D * A.cubic (Φ B) (Φ C) (Φ D))) * sq (count odd B * count odd C)

theorem cubicOf_swap' {B C D : Finset ι} (h : Disjoint C D) : cubicOf A odd Φ B C D = cubicOf A odd Φ B D C := by
  rw [cubicOf, cubicOf, A.cubic_swap' _ _ _ _ _ (kind C) (kind D), sgn_swap odd h]
  linear_combination (-(sgn odd B C * sgn odd B D * sgn odd C D * A.cubic (Φ B) (Φ C) (Φ D))) * sq (count odd C * count odd D)

theorem quarticOf_swap {B C D E : Finset ι} (h : Disjoint B C) : quarticOf A odd Φ B C D E = quarticOf A odd Φ C B D E := by
  rw [quarticOf, quarticOf, A.quartic_swap _ _ _ _ _ _ (kind B) (kind C), sgn_swap odd h]
  linear_combination (-(sgn odd B C * sgn odd B D * sgn odd B E * sgn odd C D * sgn odd C E * sgn odd D E * A.quartic (Φ B) (Φ C) (Φ D) (Φ E))) * sq (count odd B * count odd C)

theorem quarticOf_swap' {B C D E : Finset ι} (h : Disjoint C D) : quarticOf A odd Φ B C D E = quarticOf A odd Φ B D C E := by
  rw [quarticOf, quarticOf, A.quartic_swap' _ _ _ _ _ _ (kind C) (kind D), sgn_swap odd h]
  linear_combination (-(sgn odd B C * sgn odd B D * sgn odd B E * sgn odd C D * sgn odd C E * sgn odd D E * A.quartic (Φ B) (Φ C) (Φ D) (Φ E))) * sq (count odd C * count odd D)

theorem quarticOf_swap'' {B C D E : Finset ι} (h : Disjoint D E) : quarticOf A odd Φ B C D E = quarticOf A odd Φ B C E D := by
  rw [quarticOf, quarticOf, A.quartic_swap'' _ _ _ _ _ _ (kind D) (kind E), sgn_swap odd h]
  linear_combination (-(sgn odd B C * sgn odd B D * sgn odd B E * sgn odd C D * sgn odd C E * sgn odd D E * A.quartic (Φ B) (Φ C) (Φ D) (Φ E))) * sq (count odd D * count odd E)

/-- The interaction as a push on the part that has a given line. -/
theorem push_all {N : Finset ι} {n : ι} (hn : n ∈ N) :
    ∑ B ∈ N.powerset with n ∈ B, sgn odd B (N \ B) * push A odd Φ (N \ B) (Φ B) =
      (1 / 6) * ∑ B ∈ N.powerset, ∑ C ∈ (N \ B).powerset, cubicOf A odd Φ B C ((N \ B) \ C)
      + (1 / 24) * ∑ B ∈ N.powerset, ∑ C ∈ (N \ B).powerset, ∑ D ∈ ((N \ B) \ C).powerset, quarticOf A odd Φ B C D (((N \ B) \ C) \ D) := by
  have join : ∀ B C D : Finset ι, C ⊆ D → sgn odd B D = sgn odd B C * sgn odd B (D \ C) := fun B C D h => by
    rw [← sgn_union_right odd B disjoint_sdiff, union_sdiff_of_subset h]
  have three := three_ways hn (cubicOf A odd Φ) (fun B C D h => cubicOf_swap kind h.1) (fun B C D h => cubicOf_swap' kind h.2.2.1)
  have four := four_ways_apart hn (quarticOf A odd Φ) (fun B C D E h => quarticOf_swap kind h.1) (fun B C D E h => quarticOf_swap' kind h.2.2.2.1)
    (fun B C D E h => quarticOf_swap'' kind h.2.2.2.2.2)
  have part : ∀ B ∈ N.powerset.filter (n ∈ ·), sgn odd B (N \ B) * push A odd Φ (N \ B) (Φ B) =
      (1 / 2) * ∑ C ∈ (N \ B).powerset, cubicOf A odd Φ B C ((N \ B) \ C)
        + (1 / 6) * ∑ C ∈ (N \ B).powerset, ∑ D ∈ ((N \ B) \ C).powerset, quarticOf A odd Φ B C D (((N \ B) \ C) \ D) := by
    intro B _
    rw [push, mul_add, mul_left_comm, mul_left_comm (sgn odd B (N \ B)) (1 / 6)]
    congr 2
    · rw [mul_sum]
      refine sum_congr rfl fun C hC => ?_
      rw [join B C (N \ B) (mem_powerset.1 hC), cubicOf]
      ring
    · rw [mul_sum]
      refine sum_congr rfl fun C hC => ?_
      rw [mul_sum]
      refine sum_congr rfl fun D hD => ?_
      rw [join B C (N \ B) (mem_powerset.1 hC), join B D _ (mem_powerset.1 hD), quarticOf]
      ring
  rw [sum_congr rfl part, sum_add_distrib, ← mul_sum, ← mul_sum, three, four, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

end Parts

/-- The amplitude is the action at the solution, taken for all outer lines together. -/
theorem is_action {N : Finset ι} {w : ι → V} {Φ : Finset ι → V} (h : Answers A odd N w Φ) {n : ι} (hn : n ∈ N) :
    amplitude A odd N Φ n = together A odd N Φ := by
  classical
  have all := push_all (A := A) (odd := odd) h.kind hn
  have split : ∑ B ∈ N.powerset with n ∈ B, sgn odd B (N \ B) * push A odd Φ (N \ B) (Φ B) =
      amplitude A odd N Φ n - ∑ B ∈ N.powerset with n ∈ B, (if 2 ≤ B.card ∧ 2 ≤ (N \ B).card then sgn odd B (N \ B) * A.K (Φ B) (Φ (N \ B)) else 0) := by
    have mem : ({n} : Finset ι) ∈ N.powerset.filter (n ∈ ·) := by simp [hn]
    rw [← add_sum_erase _ _ mem, ← add_sum_erase (a := {n}) (s := N.powerset.filter (n ∈ ·)) _ mem, amplitude]
    simp only [card_singleton, Nat.not_ofNat_le_one, false_and, ite_false, zero_add, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun B hB => ?_
    obtain ⟨hne, hB⟩ := mem_erase.1 hB
    obtain ⟨hB, hnB⟩ := mem_filter.1 hB
    have hB := mem_powerset.1 hB
    have c1 : 2 ≤ B.card := by
      by_contra c
      have : B.card = 1 := by have := card_pos.2 ⟨n, hnB⟩; omega
      obtain ⟨i, rfl⟩ := card_eq_one.1 this
      exact hne (by rw [mem_singleton.1 hnB])
    by_cases c2 : 2 ≤ (N \ B).card
    · rw [ite_eq_left ⟨c1, c2⟩]
      have := h.field (N \ B) sdiff_subset c2 (by rwa [Finset.sdiff_sdiff_eq_self hB]) (Φ B)
      linear_combination sgn odd B (N \ B) * this
    · rw [ite_eq_right (fun h => c2 h.2), neg_zero]
      rcases Nat.lt_or_ge (N \ B).card 1 with c | c
      · rw [card_eq_zero.1 (by omega : (N \ B).card = 0), push_empty h.off, mul_zero]
      · obtain ⟨i, e⟩ := card_eq_one.1 (by omega : (N \ B).card = 1)
        rw [e, push_single h.off, mul_zero]
  have free := two_ways hn (fun B C => if Disjoint B C ∧ 2 ≤ B.card ∧ 2 ≤ C.card then sgn odd B C * A.K (Φ B) (Φ C) else 0) (fun B _ => by
    have d : Disjoint B (N \ B) := disjoint_sdiff
    simp only [d, d.symm, true_and, and_comm (a := 2 ≤ (N \ B).card)]
    split_ifs
    · rw [A.K_swap _ _ _ _ (h.kind B) (h.kind (N \ B)), sgn_swap odd d]
      linear_combination (-(sgn odd B (N \ B) * A.K (Φ B) (Φ (N \ B)))) * sq (count odd B * count odd (N \ B))
    · rfl)
  simp only [disjoint_sdiff, true_and] at free
  rw [together, free, nsmul_eq_mul]
  rw [split] at all
  push_cast
  linear_combination all

/-- It does not matter which outer line is taken as the last. -/
theorem any_last {N : Finset ι} {w : ι → V} {Φ : Finset ι → V} (h : Answers A odd N w Φ) {m n : ι} (hm : m ∈ N) (hn : n ∈ N) :
    amplitude A odd N Φ m = amplitude A odd N Φ n := by
  rw [is_action h hm, is_action h hn]

/-! ### The diagrams -/

/-- The push, vertex by vertex: the sums go over the code's list of splits, each once and without factors. This is the last vertex of a diagram, closed with the wave `χ`. -/
theorem push_firsts {Φ : Finset ι → V} (off : Φ ∅ = 0) (kind : ∀ S, A.flip (Φ S) = (-1 : ℂ) ^ count odd S • Φ S) (S : Finset ι) (χ : V) :
    push A odd Φ S χ = ∑ B ∈ firsts S, sgn odd B (S \ B) * A.cubic χ (Φ B) (Φ (S \ B))
      + ∑ B ∈ firsts S, ∑ C ∈ firsts (S \ B), sgn odd B C * sgn odd B ((S \ B) \ C) * sgn odd C ((S \ B) \ C) * A.quartic χ (Φ B) (Φ C) (Φ ((S \ B) \ C)) := by
  classical
  have two := half S (fun B C => if Disjoint B C then sgn odd B C * A.cubic χ (Φ B) (Φ C) else 0) (fun B _ => by
    have d : Disjoint B (S \ B) := disjoint_sdiff
    rw [ite_eq_left d, ite_eq_left d.symm, A.cubic_swap' _ _ _ _ _ (kind B) (kind _), sgn_swap odd d]
    linear_combination (-(sgn odd B (S \ B) * A.cubic χ (Φ B) (Φ (S \ B)))) * sq (count odd B * count odd (S \ B))) (by simp [off])
  simp only [disjoint_sdiff, ite_true] at two
  have three := sixth S (fun B C D => if Split S B C D then sgn odd B C * sgn odd B D * sgn odd C D * A.quartic χ (Φ B) (Φ C) (Φ D) else 0)
    (fun B C D h => by
      have h' : Split S C B D := ⟨h.1.symm, h.2.2.1, h.2.1, by rw [union_comm C, h.2.2.2]⟩
      rw [ite_eq_left h, ite_eq_left h', A.quartic_swap' _ _ _ _ _ _ (kind B) (kind C), sgn_swap odd h.1]
      linear_combination (-(sgn odd B C * sgn odd B D * sgn odd C D * A.quartic χ (Φ B) (Φ C) (Φ D))) * sq (count odd B * count odd C))
    (fun B C D h => by
      have h' : Split S B D C := ⟨h.2.1, h.1, h.2.2.1.symm, by rw [union_right_comm, h.2.2.2]⟩
      rw [ite_eq_left h, ite_eq_left h', A.quartic_swap'' _ _ _ _ _ _ (kind C) (kind D), sgn_swap odd h.2.2.1]
      linear_combination (-(sgn odd B C * sgn odd B D * sgn odd C D * A.quartic χ (Φ B) (Φ C) (Φ D))) * sq (count odd C * count odd D)) (by simp [off])
  have splits : ∀ B ⊆ S, ∀ C ⊆ S \ B, Split S B C ((S \ B) \ C) := fun B hB C hC => split_rest hB (subset_sdiff.1 hC).1 (subset_sdiff.1 hC).2.symm
  have all := (sum_congr rfl fun B hB => sum_congr rfl fun C hC => (ite_eq_left (splits B (mem_powerset.1 hB) C (mem_powerset.1 hC))).symm).trans three
  rw [sum_congr rfl fun B hB => sum_congr rfl fun C hC => ite_eq_left (splits B (firsts_sub hB) C (firsts_sub hC))] at all
  rw [push, two, all, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

section Diagrams

variable {K L : Type*} [Fintype K] [Fintype L] (T : Meeting V K L) (w : ι → V)

/-- The propagators undo the free part of the action, with the sign that the field equations ask for, on every line that is inside a diagram with the outer lines `N`. -/
structure Undoes (A : Action V) (odd N : Finset ι) : Prop where
  same : T.flip = A.flip
  two : ∀ S ⊆ N, 2 ≤ S.card → 2 ≤ (N \ S).card → ∀ B ⊆ S, ∀ χ,
    A.K χ (∑ k, T.two k (total T odd w B) (total T odd w (S \ B))) = -A.cubic χ (total T odd w B) (total T odd w (S \ B))
  three : ∀ S ⊆ N, 2 ≤ S.card → 2 ≤ (N \ S).card → ∀ B ⊆ S, ∀ C ⊆ S \ B, ∀ χ,
    A.K χ (∑ l, T.three l (total T odd w B) (total T odd w C) (total T odd w ((S \ B) \ C)))
      = -A.quartic χ (total T odd w B) (total T odd w C) (total T odd w ((S \ B) \ C))

variable {T w}

/-- The sums of tree diagrams are the field that the amplitude needs. -/
theorem trees_answer {N : Finset ι} (hw : ∀ i, T.flip (w i) = (-1 : ℂ) ^ count odd {i} • w i) (u : Undoes T w A odd N) : Answers A odd N w (total T odd w) where
  off := total_empty T odd w
  one i _ := by
    have : firsts ({i} : Finset ι) = ∅ := by
      refine eq_empty_of_forall_notMem fun B hB => ?_
      have h1 := firsts_card hB
      have h2 := card_pos.2 (nonempty_iff_ne_empty.2 (firsts_ne hB))
      rw [card_singleton] at h1
      omega
    rw [total_eq, this]
    simp
  kind S := by rw [← u.same]; exact total_flip hw S
  field S hS c c' χ := by
    have none : ∑ i ∈ S, (if S = {i} then w i else 0) = 0 := sum_eq_zero fun i _ => ite_eq_right fun e => by simp [e] at c
    have solved := total_solves hw S
    rw [none, zero_add] at solved
    rw [solved, map_add, map_smul, map_smul, map_sum, map_sum, push, smul_eq_mul, smul_eq_mul]
    have h2 : ∀ B ∈ S.powerset, A.K χ (sgn odd B (S \ B) • ∑ k, T.two k (total T odd w B) (total T odd w (S \ B)))
        = -(sgn odd B (S \ B) * A.cubic χ (total T odd w B) (total T odd w (S \ B))) := fun B hB => by
      rw [map_smul, u.two S hS c c' B (mem_powerset.1 hB) χ, smul_eq_mul, mul_neg]
    have h3 : ∀ B ∈ S.powerset, A.K χ (∑ C ∈ (S \ B).powerset, (sgn odd B C * sgn odd B ((S \ B) \ C) * sgn odd C ((S \ B) \ C))
          • ∑ l, T.three l (total T odd w B) (total T odd w C) (total T odd w ((S \ B) \ C)))
        = -∑ C ∈ (S \ B).powerset, sgn odd B C * sgn odd B ((S \ B) \ C) * sgn odd C ((S \ B) \ C)
          * A.quartic χ (total T odd w B) (total T odd w C) (total T odd w ((S \ B) \ C)) := fun B hB => by
      rw [map_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun C hC => ?_
      rw [map_smul, u.three S hS c c' B (mem_powerset.1 hB) C (mem_powerset.1 hC) χ, smul_eq_mul, mul_neg]
    rw [sum_congr rfl h2, sum_congr rfl h3, sum_neg_distrib, sum_neg_distrib]
    ring

/-- What the lab adds up is the action at the solution of the field equations, whichever outer line the diagrams end on: the amplitude is the sum over the last vertex, with all tree diagrams
for each line that comes into it. -/
theorem amplitude_trees {N : Finset ι} (hw : ∀ i, T.flip (w i) = (-1 : ℂ) ^ count odd {i} • w i) (u : Undoes T w A odd N) {n : ι} (hn : n ∈ N) :
    together A odd N (total T odd w) = sgn odd {n} (N \ {n}) *
      (∑ B ∈ firsts (N \ {n}), sgn odd B ((N \ {n}) \ B) * A.cubic (w n) (total T odd w B) (total T odd w ((N \ {n}) \ B))
        + ∑ B ∈ firsts (N \ {n}), ∑ C ∈ firsts ((N \ {n}) \ B),
            sgn odd B C * sgn odd B (((N \ {n}) \ B) \ C) * sgn odd C (((N \ {n}) \ B) \ C)
              * A.quartic (w n) (total T odd w B) (total T odd w C) (total T odd w (((N \ {n}) \ B) \ C))) := by
  have h := trees_answer hw u
  rw [← is_action h hn, amplitude, h.one n hn, push_firsts h.off h.kind]

end Diagrams

end

end QMKitChecks.Amplitudes
