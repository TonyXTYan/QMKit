/-
Why diagrams: the sum of all tree diagrams is the solution of the field equations, and every diagram is in the lab's list once.
-/
import Mathlib.Data.Multiset.Bind
import QMKitChecks.Partitions

/-!
# Tree diagrams solve the field equations

Let every outer line `i` of a reaction be a wave `t_i w_i` that can be switched on by a small number `t_i`. The fields answer: where waves meet, the interaction makes new ones, which go on
and meet others. `Φ S` is the part of the field that goes with the product of the `t_i` in `S`. The field equations say

  `Φ = Σ t_i w_i + ½ two(Φ, Φ) + ⅙ three(Φ, Φ, Φ)`,

where `two(x, y)` is what leaves a vertex at which `x` and `y` come in, once it has travelled to the next: the rule of the vertex times the propagator. Fermions anticommute, which is kept
in the signs `sgn`.

* `Tree`, `trees` : diagrams, and the list that `build` in `feynman.js` makes: every split in two or three that has the lowest line in its first part, every tree for each part, every
  vertex that fits.
* `solves_iff` : a field solves the equations if and only if, for every set of outer lines, it is the sum of all trees in that list.
* `mem_trees`, `trees_nodup`, `drawn_once` : however a diagram is drawn, it is in the list, and it is there once.
-/

namespace QMKitChecks.Trees

open Finset Partitions

/-- What happens to waves that meet. `K` and `L` are lists of the kinds of vertices at which two lines go over into one and three lines into one, `flip` changes the sign of a fermion's wave. -/
structure Meeting (V : Type*) [AddCommGroup V] [Module ℂ V] (K L : Type*) [Fintype K] [Fintype L] where
  flip : V →ₗ[ℂ] V
  two : K → V →ₗ[ℂ] V →ₗ[ℂ] V
  three : L → V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] V
  /-- What two waves make is a fermion if one of them is. -/
  two_flip : ∀ k x y, flip (two k x y) = two k (flip x) (flip y)
  three_flip : ∀ l x y z, flip (three l x y z) = three l (flip x) (flip y) (flip z)
  /-- The order does not matter, but for the sign of two fermions. -/
  two_swap : ∀ (m n : ℕ) x y, flip x = (-1 : ℂ) ^ m • x → flip y = (-1 : ℂ) ^ n • y → ∑ k, two k y x = (-1 : ℂ) ^ (m * n) • ∑ k, two k x y
  three_swap : ∀ (m n : ℕ) x y z, flip x = (-1 : ℂ) ^ m • x → flip y = (-1 : ℂ) ^ n • y → ∑ l, three l y x z = (-1 : ℂ) ^ (m * n) • ∑ l, three l x y z
  three_swap' : ∀ (m n : ℕ) x y z, flip y = (-1 : ℂ) ^ m • y → flip z = (-1 : ℂ) ^ n • z → ∑ l, three l x z y = (-1 : ℂ) ^ (m * n) • ∑ l, three l x y z

/-- A tree diagram: an outer line, or a vertex with all that is behind it. -/
inductive Tree (ι K L : Type*)
  | leaf (i : ι) : Tree ι K L
  | two (k : K) (a b : Tree ι K L) : Tree ι K L
  | three (l : L) (a b c : Tree ι K L) : Tree ι K L
  deriving DecidableEq

variable {ι : Type*} [LinearOrder ι] {K L : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The outer lines behind it. -/
def Tree.leaves : Tree ι K L → Finset ι
  | .leaf i => {i}
  | .two _ a b => a.leaves ∪ b.leaves
  | .three _ a b c => a.leaves ∪ b.leaves ∪ c.leaves

variable [Fintype K] [Fintype L]

/-- The wave that a diagram stands for: the waves of its outer lines taken through its vertices, with the signs for sorting fermions. -/
def Tree.value (T : Meeting V K L) (odd : Finset ι) (w : ι → V) : Tree ι K L → V
  | .leaf i => w i
  | .two k a b => sgn odd a.leaves b.leaves • T.two k (a.value T odd w) (b.value T odd w)
  | .three l a b c => (sgn odd a.leaves b.leaves * sgn odd a.leaves c.leaves * sgn odd b.leaves c.leaves) • T.three l (a.value T odd w) (b.value T odd w) (c.value T odd w)

/-- The list that `build` makes for a set of outer lines, `n` steps deep. -/
def treesTo : ℕ → Finset ι → Multiset (Tree ι K L)
  | 0, _ => 0
  | n + 1, S =>
    (S.val.filter fun i => S = {i}).map .leaf
      + (firsts S).val.bind (fun A => (univ : Finset K).val.bind fun k => (treesTo n A ×ˢ treesTo n (S \ A)).map fun p => .two k p.1 p.2)
      + (firsts S).val.bind (fun A => (firsts (S \ A)).val.bind fun B => (univ : Finset L).val.bind fun l =>
          (treesTo n A ×ˢ (treesTo n B ×ˢ treesTo n ((S \ A) \ B))).map fun p => .three l p.1 p.2.1 p.2.2)

/-- As many steps as there are lines are enough. -/
theorem treesTo_enough (n : ℕ) (S : Finset ι) (h : S.card ≤ n) : (treesTo (n + 1) S : Multiset (Tree ι K L)) = treesTo n S := by
  induction n generalizing S with
  | zero =>
    obtain rfl : S = ∅ := by simpa using h
    simp [treesTo]
  | succ n ih =>
    rw [treesTo, treesTo]
    congr 1
    · congr 1
      refine Multiset.bind_congr fun A hA => Multiset.bind_congr fun k _ => ?_
      have hA : A ∈ firsts S := hA
      rw [ih A (by have := firsts_card hA; omega), ih (S \ A) (by have := rest_card hA; omega)]
    · refine Multiset.bind_congr fun A hA => Multiset.bind_congr fun B hB => Multiset.bind_congr fun l _ => ?_
      have hA : A ∈ firsts S := hA
      have hB : B ∈ firsts (S \ A) := hB
      have h1 := firsts_card hA; have h2 := rest_card hA; have h3 := firsts_card hB; have h4 := rest_card hB
      rw [ih A (by omega), ih B (by omega), ih ((S \ A) \ B) (by omega)]

/-- All tree diagrams with these outer lines. -/
def trees (S : Finset ι) : Multiset (Tree ι K L) := treesTo S.card S

theorem treesTo_eq (n : ℕ) (S : Finset ι) (h : S.card ≤ n) : (treesTo n S : Multiset (Tree ι K L)) = trees S := by
  induction n with
  | zero => rw [trees, Nat.le_zero.1 h]
  | succ n ih =>
    rcases h.lt_or_eq with l | l
    · rw [treesTo_enough n S (by omega), ih (by omega)]
    · rw [trees, l]

/-- The list, from the lists for smaller sets. -/
theorem trees_eq (S : Finset ι) : (trees S : Multiset (Tree ι K L)) =
    (S.val.filter fun i => S = {i}).map .leaf
      + (firsts S).val.bind (fun A => (univ : Finset K).val.bind fun k => (trees A ×ˢ trees (S \ A)).map fun p => .two k p.1 p.2)
      + (firsts S).val.bind (fun A => (firsts (S \ A)).val.bind fun B => (univ : Finset L).val.bind fun l =>
          (trees A ×ˢ (trees B ×ˢ trees ((S \ A) \ B))).map fun p => .three l p.1 p.2.1 p.2.2) := by
  rw [← treesTo_eq (S.card + 1) S (by omega), treesTo]
  congr 1
  · congr 1
    refine Multiset.bind_congr fun A hA => Multiset.bind_congr fun k _ => ?_
    have hA : A ∈ firsts S := hA
    rw [treesTo_eq _ A (firsts_card hA).le, treesTo_eq _ (S \ A) (rest_card hA).le]
  · refine Multiset.bind_congr fun A hA => Multiset.bind_congr fun B hB => Multiset.bind_congr fun l _ => ?_
    have hA : A ∈ firsts S := hA
    have hB : B ∈ firsts (S \ A) := hB
    have h1 := firsts_card hA; have h2 := rest_card hA; have h3 := firsts_card hB; have h4 := rest_card hB
    rw [treesTo_eq _ A (by omega), treesTo_eq _ B (by omega), treesTo_eq _ ((S \ A) \ B) (by omega)]

/-- Every tree in the list has just these outer lines. -/
theorem leaves_of_mem {S : Finset ι} {t : Tree ι K L} (h : t ∈ trees S) : t.leaves = S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S t with
  | _ n ih =>
    subst hn
    rw [trees_eq] at h
    simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_filter, Multiset.mem_bind, Multiset.mem_product, Finset.mem_val] at h
    rcases h with (⟨i, ⟨-, hi⟩, rfl⟩ | ⟨A, hA, k, -, p, ⟨h1, h2⟩, rfl⟩) | ⟨A, hA, B, hB, l, -, p, ⟨h1, h2, h3⟩, rfl⟩
    · exact hi.symm
    · rw [Tree.leaves, ih _ (firsts_card hA) h1 rfl, ih _ (rest_card hA) h2 rfl, union_sdiff_of_subset (firsts_sub hA)]
    · have c1 := firsts_card hA; have c2 := rest_card hA; have c3 := firsts_card hB; have c4 := rest_card hB
      rw [Tree.leaves, ih _ c1 h1 rfl, ih _ (by omega) h2 rfl, ih _ (by omega) h3 rfl, union_assoc, union_sdiff_of_subset (firsts_sub hB),
        union_sdiff_of_subset (firsts_sub hA)]

/-! ### The field equations -/

section Equations

variable (T : Meeting V K L) (odd : Finset ι) (w : ι → V)

/-- The field equations, part by part. The sums go over all ordered ways to share out the outer lines, as they come when the field is put into a product. -/
def Solves (Φ : Finset ι → V) : Prop := ∀ S, Φ S = (∑ i ∈ S, if S = {i} then w i else 0)
    + (1 / 2 : ℂ) • ∑ A ∈ S.powerset, sgn odd A (S \ A) • ∑ k, T.two k (Φ A) (Φ (S \ A))
    + (1 / 6 : ℂ) • ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset,
        (sgn odd A B * sgn odd A ((S \ A) \ B) * sgn odd B ((S \ A) \ B)) • ∑ l, T.three l (Φ A) (Φ B) (Φ ((S \ A) \ B))

/-- The sum of all tree diagrams with the outer lines `S`. -/
def total (S : Finset ι) : V := ((trees S).map (Tree.value T odd w)).sum

theorem sum_pairs {α β : Type*} (m : Multiset α) (n : Multiset β) (g : α → V) (h : β → V) (f : V →ₗ[ℂ] V →ₗ[ℂ] V) :
    ((m ×ˢ n).map fun p => f (g p.1) (h p.2)).sum = f (m.map g).sum (n.map h).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [Multiset.cons_product, ih, Multiset.map_map, map_multiset_sum]

theorem sum_triples {α β γ : Type*} (m : Multiset α) (n : Multiset β) (o : Multiset γ) (g : α → V) (h : β → V) (k : γ → V) (f : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] V) :
    ((m ×ˢ (n ×ˢ o)).map fun p => f (g p.1) (h p.2.1) (k p.2.2)).sum = f (m.map g).sum (n.map h).sum (o.map k).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [Multiset.cons_product, ih, Multiset.map_map, sum_pairs]

/-- The sum of diagrams in terms of the sums for smaller sets: each vertex takes in all that can come. -/
theorem total_eq (S : Finset ι) : total T odd w S = (∑ i ∈ S, if S = {i} then w i else 0)
    + ∑ A ∈ firsts S, sgn odd A (S \ A) • ∑ k, T.two k (total T odd w A) (total T odd w (S \ A))
    + ∑ A ∈ firsts S, ∑ B ∈ firsts (S \ A), (sgn odd A B * sgn odd A ((S \ A) \ B) * sgn odd B ((S \ A) \ B))
        • ∑ l, T.three l (total T odd w A) (total T odd w B) (total T odd w ((S \ A) \ B)) := by
  have hv : ∀ (A : Finset ι), ∀ t ∈ (trees A : Multiset (Tree ι K L)), t.leaves = A := fun A t h => leaves_of_mem h
  rw [total, trees_eq, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add]
  congr 1
  · congr 1
    · rw [Multiset.map_map, ← Finset.sum_filter]
      rfl
    · rw [Multiset.map_bind, Multiset.sum_bind]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [Multiset.map_bind, Multiset.sum_bind, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Multiset.map_map]
      refine Eq.trans (congrArg _ (Multiset.map_congr rfl fun p hp => ?_)) (sum_pairs (trees A) (trees (S \ A)) (Tree.value T odd w) (Tree.value T odd w) (sgn odd A (S \ A) • T.two k))
      obtain ⟨h1, h2⟩ := Multiset.mem_product.1 hp
      simp [Tree.value, hv _ _ h1, hv _ _ h2]
  · rw [Multiset.map_bind, Multiset.sum_bind]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Multiset.map_bind, Multiset.sum_bind]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Multiset.map_bind, Multiset.sum_bind, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Multiset.map_map]
    refine Eq.trans (congrArg _ (Multiset.map_congr rfl fun p hp => ?_)) (sum_triples (trees A) (trees B) (trees ((S \ A) \ B)) (Tree.value T odd w) (Tree.value T odd w)
      (Tree.value T odd w) ((sgn odd A B * sgn odd A ((S \ A) \ B) * sgn odd B ((S \ A) \ B)) • T.three l))
    obtain ⟨h1, h2⟩ := Multiset.mem_product.1 hp
    obtain ⟨h2, h3⟩ := Multiset.mem_product.1 h2
    simp [Tree.value, hv _ _ h1, hv _ _ h2, hv _ _ h3]

@[simp] theorem total_empty : total T odd w ∅ = 0 := by simp [total, trees, treesTo]

variable {T odd w}

theorem count_single (i : ι) : count odd {i} = if i ∈ odd then 1 else 0 := by
  rw [count]; split_ifs with h <;> simp [h]

/-- The sum is a fermion's wave if the number of fermions behind it is odd. -/
theorem total_flip (hw : ∀ i, T.flip (w i) = (-1 : ℂ) ^ count odd {i} • w i) (S : Finset ι) : T.flip (total T odd w S) = (-1 : ℂ) ^ count odd S • total T odd w S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rw [total_eq, map_add, map_add, smul_add, smul_add, map_sum, map_sum, map_sum, smul_sum, smul_sum, smul_sum]
    congr 1
    · congr 1
      · refine sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [hw, h]
        · simp
      · refine sum_congr rfl fun A hA => ?_
        have hc : count odd S = count odd A + count odd (S \ A) := by rw [← count_union odd disjoint_sdiff, union_sdiff_of_subset (firsts_sub hA)]
        rw [map_smul, map_sum, smul_comm]
        congr 1
        rw [smul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [T.two_flip, ih _ (firsts_card hA) A rfl, ih _ (rest_card hA) _ rfl, hc, pow_add]
        simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    · refine sum_congr rfl fun A hA => ?_
      rw [map_sum, smul_sum]
      refine sum_congr rfl fun B hB => ?_
      have hc : count odd S = count odd A + (count odd B + count odd ((S \ A) \ B)) := by
        rw [← count_union odd disjoint_sdiff, union_sdiff_of_subset (firsts_sub hB), ← count_union odd disjoint_sdiff, union_sdiff_of_subset (firsts_sub hA)]
      have c1 := firsts_card hA; have c2 := rest_card hA; have c3 := firsts_card hB; have c4 := rest_card hB
      rw [map_smul, map_sum, smul_comm]
      congr 1
      rw [smul_sum]
      refine sum_congr rfl fun l _ => ?_
      rw [T.three_flip, ih _ c1 A rfl, ih _ (by omega) B rfl, ih _ (by omega) _ rfl, hc, pow_add, pow_add]
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      congr 1
      ring

/-- The sum of all tree diagrams solves the field equations. -/
theorem total_solves (hw : ∀ i, T.flip (w i) = (-1 : ℂ) ^ count odd {i} • w i) : Solves T odd w (total T odd w) := by
  classical
  intro S
  have sq : ∀ n : ℕ, (-1 : ℂ) ^ n * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  have pair := half S (fun A B => if Disjoint A B then sgn odd A B • ∑ k, T.two k (total T odd w A) (total T odd w B) else 0) (fun A hA => by
    have d : Disjoint A (S \ A) := disjoint_sdiff
    simp only [ite_eq_left d, ite_eq_left d.symm]
    rw [T.two_swap _ _ _ _ (total_flip hw A) (total_flip hw _), sgn_swap odd d, smul_smul, mul_right_comm, sq, one_mul]) (by simp)
  simp only [disjoint_sdiff, ite_true] at pair
  have triple := sixth S (fun A B C => if Split S A B C then (sgn odd A B * sgn odd A C * sgn odd B C) • ∑ l, T.three l (total T odd w A) (total T odd w B) (total T odd w C) else 0)
    (fun A B C h => by
      have h' : Split S B A C := ⟨h.1.symm, h.2.2.1, h.2.1, by rw [union_comm B, h.2.2.2]⟩
      simp only [ite_eq_left h, ite_eq_left h']
      rw [T.three_swap _ _ _ _ _ (total_flip hw A) (total_flip hw B), sgn_swap odd h.1, smul_smul]
      congr 1
      linear_combination (-(sgn odd A B * sgn odd A C * sgn odd B C)) * sq (count odd A * count odd B))
    (fun A B C h => by
      have h' : Split S A C B := ⟨h.2.1, h.1, h.2.2.1.symm, by rw [union_right_comm, h.2.2.2]⟩
      simp only [ite_eq_left h, ite_eq_left h']
      rw [T.three_swap' _ _ _ _ _ (total_flip hw B) (total_flip hw C), sgn_swap odd h.2.2.1, smul_smul]
      congr 1
      linear_combination (-(sgn odd A B * sgn odd A C * sgn odd B C)) * sq (count odd B * count odd C)) (by simp)
  have splits : ∀ A ⊆ S, ∀ B ⊆ S \ A, Split S A B ((S \ A) \ B) := fun A hA B hB => split_rest hA (subset_sdiff.1 hB).1 (subset_sdiff.1 hB).2.symm
  rw [total_eq]
  congr 1
  · congr 1
    rw [pair, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  · have left : ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, (sgn odd A B * sgn odd A ((S \ A) \ B) * sgn odd B ((S \ A) \ B))
          • ∑ l, T.three l (total T odd w A) (total T odd w B) (total T odd w ((S \ A) \ B))
        = 6 • ∑ A ∈ firsts S, ∑ B ∈ firsts (S \ A), (sgn odd A B * sgn odd A ((S \ A) \ B) * sgn odd B ((S \ A) \ B))
          • ∑ l, T.three l (total T odd w A) (total T odd w B) (total T odd w ((S \ A) \ B)) := by
      refine Eq.trans ?_ (triple.trans ?_)
      · exact sum_congr rfl fun A hA => sum_congr rfl fun B hB => (ite_eq_left (splits A (mem_powerset.1 hA) B (mem_powerset.1 hB))).symm
      · congr 1
        exact sum_congr rfl fun A hA => sum_congr rfl fun B hB => ite_eq_left (splits A (firsts_sub hA) B (firsts_sub hB))
    rw [left, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num

/-- What the diagrams are for: a field that is 0 with all waves off solves the field equations if and only if it is, for every set of outer lines, the sum of all tree diagrams. -/
theorem solves_iff (hw : ∀ i, T.flip (w i) = (-1 : ℂ) ^ count odd {i} • w i) (Φ : Finset ι → V) :
    (Φ ∅ = 0 ∧ Solves T odd w Φ) ↔ ∀ S, Φ S = total T odd w S := by
  constructor
  · rintro ⟨h0, h⟩ S
    induction hn : S.card using Nat.strong_induction_on generalizing S with
    | _ n ih =>
      subst hn
      have same : ∀ A ⊆ S, A ≠ S → Φ A = total T odd w A := fun A hA hne => ih _ (card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hA, hne⟩)) A rfl
      have apart : ∀ A B : Finset ι, Disjoint A B → B ⊆ S → B ≠ ∅ → A ≠ S := by
        rintro A B d hB hne rfl
        exact hne (disjoint_self_iff_empty _ |>.1 (d.mono_left hB))
      rw [h S, total_solves hw S]
      congr 1
      · congr 2
        refine sum_congr rfl fun A hA => ?_
        have hA := mem_powerset.1 hA
        by_cases e1 : A = ∅
        · simp [e1, h0]
        by_cases e2 : S \ A = ∅
        · simp [e2, h0]
        rw [same A hA (apart A _ disjoint_sdiff sdiff_subset e2), same (S \ A) sdiff_subset (apart _ A sdiff_disjoint hA e1)]
      · congr 1
        refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => ?_
        have hA := mem_powerset.1 hA
        have hB := subset_sdiff.1 (mem_powerset.1 hB)
        have sp := split_rest hA hB.1 hB.2.symm
        have hC : (S \ A) \ B ⊆ S := sdiff_subset.trans sdiff_subset
        by_cases e1 : A = ∅
        · simp [e1, h0]
        by_cases e2 : B = ∅
        · simp [e2, h0]
        by_cases e3 : (S \ A) \ B = ∅
        · simp [e3, h0]
        rw [same A hA (apart A B sp.1 hB.1 e2), same B hB.1 (apart B A sp.1.symm hA e1), same _ hC (apart _ A sp.2.1.symm hA e1)]
  · intro h
    obtain rfl : Φ = total T odd w := funext h
    exact ⟨total_empty T odd w, total_solves hw⟩

end Equations

/-! ### Each diagram once -/

namespace Tree

omit [Fintype K] [Fintype L]

/-- Its lowest outer line. -/
def low : Tree ι K L → ι
  | .leaf i => i
  | .two _ a b => min a.low b.low
  | .three _ a b c => min a.low (min b.low c.low)

/-- No outer line is used twice. -/
def Fair : Tree ι K L → Prop
  | .leaf _ => True
  | .two _ a b => Disjoint a.leaves b.leaves ∧ a.Fair ∧ b.Fair
  | .three _ a b c => Disjoint a.leaves b.leaves ∧ Disjoint a.leaves c.leaves ∧ Disjoint b.leaves c.leaves ∧ a.Fair ∧ b.Fair ∧ c.Fair

/-- The lines that meet stand in the order of their lowest outer lines. -/
def Sorted : Tree ι K L → Prop
  | .leaf _ => True
  | .two _ a b => a.low < b.low ∧ a.Sorted ∧ b.Sorted
  | .three _ a b c => a.low < b.low ∧ b.low < c.low ∧ a.Sorted ∧ b.Sorted ∧ c.Sorted

/-- The same diagram, drawn with the lines at some vertices in another order. -/
inductive Redrawn : Tree ι K L → Tree ι K L → Prop
  | refl t : Redrawn t t
  | symm {s t} : Redrawn s t → Redrawn t s
  | trans {s t u} : Redrawn s t → Redrawn t u → Redrawn s u
  | two_swap k a b : Redrawn (.two k a b) (.two k b a)
  | two_same k {a b a' b'} : Redrawn a a' → Redrawn b b' → Redrawn (.two k a b) (.two k a' b')
  | three_swap l a b c : Redrawn (.three l a b c) (.three l b a c)
  | three_swap' l a b c : Redrawn (.three l a b c) (.three l a c b)
  | three_same l {a b c a' b' c'} : Redrawn a a' → Redrawn b b' → Redrawn c c' → Redrawn (.three l a b c) (.three l a' b' c')

theorem low_mem (t : Tree ι K L) : t.low ∈ t.leaves := by
  induction t with
  | leaf i => simp [low, leaves]
  | two k a b ha hb => rw [low, leaves, mem_union]; rcases min_choice a.low b.low with h | h <;> rw [h] <;> simp [ha, hb]
  | three l a b c ha hb hc =>
    rw [low, leaves, mem_union, mem_union]
    rcases min_choice a.low (min b.low c.low) with h | h
    · rw [h]; simp [ha]
    · rw [h]; rcases min_choice b.low c.low with h | h <;> rw [h] <;> simp [hb, hc]

theorem low_le (t : Tree ι K L) : ∀ s ∈ t.leaves, t.low ≤ s := by
  induction t with
  | leaf i => simp [low, leaves]
  | two k a b ha hb =>
    intro s hs
    rw [leaves, mem_union] at hs
    exact hs.elim (fun h => (min_le_left _ _).trans (ha s h)) fun h => (min_le_right _ _).trans (hb s h)
  | three l a b c ha hb hc =>
    intro s hs
    rw [leaves, mem_union, mem_union] at hs
    rcases hs with (h | h) | h
    · exact (min_le_left _ _).trans (ha s h)
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (hb s h))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (hc s h))

theorem low_ne {s t : Tree ι K L} (h : Disjoint s.leaves t.leaves) : s.low ≠ t.low := fun e =>
  Finset.disjoint_left.1 h s.low_mem (e ▸ t.low_mem)

/-- Three things in the order of their numbers. -/
def order (l : L) (i j k : ι) (a b c : Tree ι K L) : Tree ι K L :=
  if i < j then if j < k then .three l a b c else if i < k then .three l a c b else .three l c a b
  else if i < k then .three l b a c else if j < k then .three l b c a else .three l c b a

/-- The diagram drawn the way that the list has it. -/
def sort : Tree ι K L → Tree ι K L
  | .leaf i => .leaf i
  | .two k a b => if a.low < b.low then .two k a.sort b.sort else .two k b.sort a.sort
  | .three l a b c => order l a.low b.low c.low a.sort b.sort c.sort

theorem Redrawn.keeps {s t : Tree ι K L} (h : Redrawn s t) : s.leaves = t.leaves ∧ s.low = t.low ∧ (s.Fair ↔ t.Fair) ∧ (s.Fair → s.sort = t.sort) := by
  induction h with
  | refl t => simp
  | symm _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.1.symm, fun h => (ih.2.2.2 (ih.2.2.1.2 h)).symm⟩
  | trans _ _ i j => exact ⟨i.1.trans j.1, i.2.1.trans j.2.1, i.2.2.1.trans j.2.2.1, fun h => (i.2.2.2 h).trans (j.2.2.2 (i.2.2.1.1 h))⟩
  | two_swap k a b =>
    refine ⟨union_comm _ _, min_comm _ _, by simp only [Fair, disjoint_comm]; tauto, fun h => ?_⟩
    have := low_ne h.1
    simp only [sort]
    split_ifs <;> first | rfl | (exfalso; order)
  | two_same k _ _ i j => simp only [leaves, low, Fair, sort, i.1, i.2.1, i.2.2.1, j.1, j.2.1, j.2.2.1, true_and]; intro h; rw [i.2.2.2 (i.2.2.1.2 h.2.1), j.2.2.2 (j.2.2.1.2 h.2.2)]
  | three_swap l a b c =>
    refine ⟨by simp only [leaves, union_comm a.leaves], min_left_comm _ _ _, by simp only [Fair, disjoint_comm (a := a.leaves) (b := b.leaves)]; tauto, fun h => ?_⟩
    have h1 := low_ne h.1; have h2 := low_ne h.2.1; have h3 := low_ne h.2.2.1
    simp only [sort, Tree.order]
    split_ifs <;> first | rfl | (exfalso; order)
  | three_swap' l a b c =>
    refine ⟨union_right_comm _ _ _, by simp only [low, min_comm b.low], by simp only [Fair, disjoint_comm (a := b.leaves) (b := c.leaves)]; tauto, fun h => ?_⟩
    have h1 := low_ne h.1; have h2 := low_ne h.2.1; have h3 := low_ne h.2.2.1
    simp only [sort, Tree.order]
    split_ifs <;> first | rfl | (exfalso; order)
  | three_same l _ _ _ i j k =>
    simp only [leaves, low, Fair, sort, i.1, i.2.1, i.2.2.1, j.1, j.2.1, j.2.2.1, k.1, k.2.1, k.2.2.1, true_and]
    intro h
    rw [i.2.2.2 (i.2.2.1.2 h.2.2.2.1), j.2.2.2 (j.2.2.1.2 h.2.2.2.2.1), k.2.2.2 (k.2.2.1.2 h.2.2.2.2.2)]

theorem redrawn_sort (t : Tree ι K L) : Redrawn t t.sort := by
  induction t with
  | leaf i => exact .refl _
  | two k a b ha hb =>
    rw [sort]
    split_ifs
    · exact .two_same k ha hb
    · exact (Redrawn.two_same k ha hb).trans (.two_swap k _ _)
  | three l a b c ha hb hc =>
    refine (Redrawn.three_same l ha hb hc).trans ?_
    rw [sort, Tree.order]
    split_ifs
    · exact .refl _
    · exact .three_swap' l _ _ _
    · exact (Redrawn.three_swap' l _ _ _).trans (.three_swap l _ _ _)
    · exact .three_swap l _ _ _
    · exact (Redrawn.three_swap l _ _ _).trans (.three_swap' l _ _ _)
    · exact ((Redrawn.three_swap l _ _ _).trans (.three_swap' l _ _ _)).trans (.three_swap l _ _ _)

theorem sort_sorted {t : Tree ι K L} (h : t.Fair) : t.sort.Sorted := by
  have same : ∀ t : Tree ι K L, t.sort.low = t.low := fun t => (redrawn_sort t).keeps.2.1.symm
  induction t with
  | leaf i => trivial
  | two k a b ha hb =>
    have := low_ne h.1
    rw [sort]
    split_ifs with c
    · exact ⟨by rwa [same, same], ha h.2.1, hb h.2.2⟩
    · exact ⟨by rw [same, same]; order, hb h.2.2, ha h.2.1⟩
  | three l a b c ha hb hc =>
    have h1 := low_ne h.1; have h2 := low_ne h.2.1; have h3 := low_ne h.2.2.1
    have sa := ha h.2.2.2.1; have sb := hb h.2.2.2.2.1; have sc := hc h.2.2.2.2.2
    rw [sort, Tree.order]
    split_ifs <;> refine ⟨?_, ?_, by assumption, by assumption, by assumption⟩ <;> rw [same, same] <;> order

theorem sort_of_sorted {t : Tree ι K L} (h : t.Sorted) : t.sort = t := by
  induction t with
  | leaf i => rfl
  | two k a b ha hb => rw [sort, ite_eq_left h.1, ha h.2.1, hb h.2.2]
  | three l a b c ha hb hc => rw [sort, Tree.order, ite_eq_left h.1, ite_eq_left h.2.1, ha h.2.2.1, hb h.2.2.2.1, hc h.2.2.2.2]

end Tree

omit [Fintype K] [Fintype L] in
theorem firsts_of_low {S : Finset ι} {a : Tree ι K L} (h : a.leaves ⊆ S) (l : ∀ s ∈ S \ a.leaves, a.low ≤ s) (more : (S \ a.leaves).Nonempty) : a.leaves ∈ firsts S := by
  refine mem_firsts.2 ⟨h, ⟨_, a.low_mem, fun s hs => ?_⟩, fun e => ?_⟩
  · by_cases m : s ∈ a.leaves
    · exact a.low_le s m
    · exact l s (mem_sdiff.2 ⟨hs, m⟩)
  · simp [e] at more

omit [Fintype K] [Fintype L] in
theorem low_of_firsts {S : Finset ι} {a b : Tree ι K L} (h : a.leaves ∈ firsts S) (hb : b.leaves ⊆ S \ a.leaves) : a.low < b.low := by
  obtain ⟨h1, ⟨m, h2, h3⟩, -⟩ := mem_firsts.1 h
  have hm := mem_sdiff.1 (hb b.low_mem)
  exact lt_of_le_of_ne ((a.low_le m h2).trans (h3 _ hm.1)) fun e => hm.2 (e ▸ a.low_mem)

/-- What the list has: all trees with these outer lines, each used once, drawn in one order. -/
theorem mem_trees {S : Finset ι} {t : Tree ι K L} : t ∈ trees S ↔ t.Fair ∧ t.Sorted ∧ t.leaves = S := by
  constructor
  · intro h
    induction hn : S.card using Nat.strong_induction_on generalizing S t with
    | _ n ih =>
      subst hn
      have all := leaves_of_mem h
      rw [trees_eq] at h
      simp only [Multiset.mem_add, Multiset.mem_map, Multiset.mem_filter, Multiset.mem_bind, Multiset.mem_product, Finset.mem_val] at h
      rcases h with (⟨i, ⟨-, hi⟩, rfl⟩ | ⟨A, hA, k, -, p, ⟨h1, h2⟩, rfl⟩) | ⟨A, hA, B, hB, l, -, p, ⟨h1, h2, h3⟩, rfl⟩
      · exact ⟨trivial, trivial, all⟩
      · obtain ⟨f1, s1, l1⟩ := ih _ (firsts_card hA) h1 rfl
        obtain ⟨f2, s2, l2⟩ := ih _ (rest_card hA) h2 rfl
        exact ⟨⟨by rw [l1, l2]; exact disjoint_sdiff, f1, f2⟩, ⟨low_of_firsts (l1.symm ▸ hA) (by rw [l1, l2]), s1, s2⟩, all⟩
      · have c1 := firsts_card hA; have c2 := rest_card hA; have c3 := firsts_card hB; have c4 := rest_card hB
        obtain ⟨f1, s1, l1⟩ := ih _ c1 h1 rfl
        obtain ⟨f2, s2, l2⟩ := ih _ (by omega) h2 rfl
        obtain ⟨f3, s3, l3⟩ := ih _ (by omega) h3 rfl
        have sp := split_rest (firsts_sub hA) ((firsts_sub hB).trans sdiff_subset) (disjoint_sdiff.mono_right (firsts_sub hB))
        refine ⟨⟨by rw [l1, l2]; exact sp.1, by rw [l1, l3]; exact sp.2.1, by rw [l2, l3]; exact sp.2.2.1, f1, f2, f3⟩, ⟨?_, ?_, s1, s2, s3⟩, all⟩
        · exact low_of_firsts (l1.symm ▸ hA) (by rw [l1, l2]; exact firsts_sub hB)
        · exact low_of_firsts (l2.symm ▸ hB) (by rw [l2, l3])
  · rintro ⟨f, s, rfl⟩
    induction t with
    | leaf i => rw [trees_eq]; simp [Tree.leaves]
    | two k a b ha hb =>
      have rest : (a.leaves ∪ b.leaves) \ a.leaves = b.leaves := union_sdiff_cancel_left f.1
      rw [trees_eq]
      refine Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr (Multiset.mem_bind.2 ⟨a.leaves, firsts_of_low subset_union_left
        (by rw [Tree.leaves, rest]; exact fun s' hs => s.1.le.trans (b.low_le s' hs)) (by rw [Tree.leaves, rest]; exact ⟨_, b.low_mem⟩), ?_⟩))))
      refine Multiset.mem_bind.2 ⟨k, mem_univ k, Multiset.mem_map.2 ⟨(a, b), Multiset.mem_product.2 ⟨ha f.2.1 s.2.1, ?_⟩, rfl⟩⟩
      simpa only [Tree.leaves, rest] using hb f.2.2 s.2.2
    | three l a b c ha hb hc =>
      obtain ⟨d1, d2, d3, fa, fb, fc⟩ := f
      obtain ⟨l1, l2, sa, sb, sc⟩ := s
      have rest : (a.leaves ∪ b.leaves ∪ c.leaves) \ a.leaves = b.leaves ∪ c.leaves := by rw [union_assoc]; exact union_sdiff_cancel_left (disjoint_union_right.2 ⟨d1, d2⟩)
      have rest' : (b.leaves ∪ c.leaves) \ b.leaves = c.leaves := union_sdiff_cancel_left d3
      rw [trees_eq]
      refine Multiset.mem_add.2 (Or.inr (Multiset.mem_bind.2 ⟨a.leaves,
        firsts_of_low (subset_union_left.trans subset_union_left)
        (by
          rw [Tree.leaves, rest]
          exact fun s hs => (mem_union.1 hs).elim (fun h => l1.le.trans (b.low_le s h)) fun h => (l1.trans l2).le.trans (c.low_le s h))
        (by rw [Tree.leaves, rest]; exact ⟨_, mem_union_left _ b.low_mem⟩), ?_⟩))
      simp only [Tree.leaves, rest]
      refine Multiset.mem_bind.2 ⟨b.leaves, firsts_of_low subset_union_left
        (by rw [rest']; exact fun s hs => l2.le.trans (c.low_le s hs)) (by rw [rest']; exact ⟨_, c.low_mem⟩), Multiset.mem_bind.2 ⟨l, mem_univ l, Multiset.mem_map.2 ⟨(a, b, c), ?_, rfl⟩⟩⟩
      rw [rest']
      exact Multiset.mem_product.2 ⟨ha fa sa, Multiset.mem_product.2 ⟨hb fb sb, hc fc sc⟩⟩

private theorem apart {α β : Type*} (s : Finset α) (f : α → Multiset β) (h1 : ∀ a ∈ s, (f a).Nodup) (h2 : ∀ a ∈ s, ∀ b ∈ s, ∀ x, x ∈ f a → x ∈ f b → a = b) :
    (s.val.bind f).Nodup :=
  Multiset.nodup_bind.2 ⟨h1, s.nodup.pairwise fun a ha b hb ne => Multiset.disjoint_left.2 fun hx hx' => ne (h2 a ha b hb _ hx hx')⟩

/-- No tree is in the list twice. -/
theorem trees_nodup (S : Finset ι) : (trees S : Multiset (Tree ι K L)).Nodup := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    subst hn
    rw [trees_eq]
    refine Multiset.nodup_add.2 ⟨Multiset.nodup_add.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact (S.nodup.filter _).map fun i j h => by simpa using h
    · refine apart _ _ (fun A hA => apart _ _ (fun k _ => ?_) ?_) ?_
      · exact ((ih _ (firsts_card hA) A rfl).product (ih _ (rest_card hA) _ rfl)).map fun p q h => by simpa [Prod.ext_iff] using h
      · intro k _ k' _ x h h'
        obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 h
        obtain ⟨q, -, e⟩ := Multiset.mem_map.1 h'
        simp only [Tree.two.injEq] at e
        exact e.1.symm
      · intro A _ B _ x h h'
        obtain ⟨k, -, h⟩ := Multiset.mem_bind.1 h
        obtain ⟨k', -, h'⟩ := Multiset.mem_bind.1 h'
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 h
        obtain ⟨q, hq, e⟩ := Multiset.mem_map.1 h'
        simp only [Tree.two.injEq] at e
        rw [← leaves_of_mem (Multiset.mem_product.1 hp).1, ← leaves_of_mem (Multiset.mem_product.1 hq).1, e.2.1]
    · refine Multiset.disjoint_left.2 fun {x} h h' => ?_
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
      simp at h'
    · refine apart _ _ (fun A hA => apart _ _ (fun B hB => apart _ _ (fun l _ => ?_) ?_) ?_) ?_
      · have c1 := firsts_card hA; have c2 := rest_card hA; have c3 := firsts_card hB; have c4 := rest_card hB
        exact ((ih _ c1 A rfl).product ((ih _ (by omega) B rfl).product (ih _ (by omega) _ rfl))).map fun p q h => by
          simp only [Tree.three.injEq, true_and] at h; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
      · intro k _ k' _ x h h'
        obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 h
        obtain ⟨q, -, e⟩ := Multiset.mem_map.1 h'
        simp only [Tree.three.injEq] at e
        exact e.1.symm
      · intro B _ C _ x h h'
        obtain ⟨k, -, h⟩ := Multiset.mem_bind.1 h
        obtain ⟨k', -, h'⟩ := Multiset.mem_bind.1 h'
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 h
        obtain ⟨q, hq, e⟩ := Multiset.mem_map.1 h'
        simp only [Tree.three.injEq] at e
        rw [← leaves_of_mem (Multiset.mem_product.1 (Multiset.mem_product.1 hp).2).1, ← leaves_of_mem (Multiset.mem_product.1 (Multiset.mem_product.1 hq).2).1, e.2.2.1]
      · intro A _ B _ x h h'
        obtain ⟨_, -, h⟩ := Multiset.mem_bind.1 h
        obtain ⟨_, -, h'⟩ := Multiset.mem_bind.1 h'
        obtain ⟨k, -, h⟩ := Multiset.mem_bind.1 h
        obtain ⟨k', -, h'⟩ := Multiset.mem_bind.1 h'
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 h
        obtain ⟨q, hq, e⟩ := Multiset.mem_map.1 h'
        simp only [Tree.three.injEq] at e
        rw [← leaves_of_mem (Multiset.mem_product.1 hp).1, ← leaves_of_mem (Multiset.mem_product.1 hq).1, e.2.1]
    · refine Multiset.disjoint_left.2 fun {x} h h' => ?_
      simp only [Multiset.mem_bind, Multiset.mem_map] at h'
      obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h'
      simp at h

/-- However a diagram is drawn, the list has it, and has it in one way only. -/
theorem drawn_once {t : Tree ι K L} (h : t.Fair) : ∃! s, s ∈ trees t.leaves ∧ t.Redrawn s := by
  have k := (t.redrawn_sort).keeps
  refine ⟨t.sort, ⟨mem_trees.2 ⟨k.2.2.1.1 h, t.sort_sorted h, k.1.symm⟩, t.redrawn_sort⟩, ?_⟩
  rintro s ⟨hs, r⟩
  rw [r.keeps.2.2.2 h, Tree.sort_of_sorted (mem_trees.1 hs).2.1]

end QMKitChecks.Trees
