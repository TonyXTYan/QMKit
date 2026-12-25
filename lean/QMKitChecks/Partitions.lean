/-
Sums over all ways to share out the outer lines of a diagram among the lines that meet, and the signs that fermions bring.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Sharing out the outer lines

* `half`, `sixth` : a sum over all ordered ways to split a set in two or three is twice or six times the sum over the ways that `parts` in `feynman.js` lists, where the first part has
  the lowest line, and the second the lowest of the rest.
* `sgn` : the sign for sorting the fermions of two groups into one row, −1 for each pair in the wrong order. `sgn_swap`, `sgn_union_left` : what it does when groups are swapped or joined.
-/

namespace QMKitChecks.Partitions

open Finset

variable {ι : Type*} [LinearOrder ι]

/-! ### Ways to split, each once -/

/-- The parts of `S` that have its lowest line and are not all of it. -/
def firsts (S : Finset ι) : Finset (Finset ι) := S.powerset.filter fun A => (∃ m ∈ A, ∀ s ∈ S, m ≤ s) ∧ A ≠ S

theorem mem_firsts {S A : Finset ι} : A ∈ firsts S ↔ A ⊆ S ∧ (∃ m ∈ A, ∀ s ∈ S, m ≤ s) ∧ A ≠ S := by simp [firsts]

@[simp] theorem firsts_empty : firsts (∅ : Finset ι) = ∅ := by
  ext A; simp only [mem_firsts, subset_empty, notMem_empty, iff_false]; tauto

theorem firsts_sub {S A : Finset ι} (h : A ∈ firsts S) : A ⊆ S := (mem_firsts.1 h).1
theorem firsts_ne {S A : Finset ι} (h : A ∈ firsts S) : A ≠ ∅ := by
  obtain ⟨-, ⟨m, hm, -⟩, -⟩ := mem_firsts.1 h
  exact Finset.ne_empty_of_mem hm
theorem firsts_rest {S A : Finset ι} (h : A ∈ firsts S) : S \ A ≠ ∅ := by
  obtain ⟨h1, -, h2⟩ := mem_firsts.1 h
  intro e
  exact h2 (Subset.antisymm h1 (sdiff_eq_empty_iff_subset.1 e))
theorem firsts_card {S A : Finset ι} (h : A ∈ firsts S) : A.card < S.card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨firsts_sub h, (mem_firsts.1 h).2.2⟩)
theorem rest_card {S A : Finset ι} (h : A ∈ firsts S) : (S \ A).card < S.card := by
  have := card_sdiff_add_card_eq_card (firsts_sub h)
  have := card_pos.2 (nonempty_iff_ne_empty.2 (firsts_ne h))
  omega

variable {M : Type*} [AddCommGroup M]

/-- If a member `n` of `S` is in the first part or in the second, and swapping the two changes nothing, half of the sum has `n` in the first. -/
theorem two_ways {S : Finset ι} {n : ι} (hn : n ∈ S) (f : Finset ι → Finset ι → M) (sym : ∀ A ⊆ S, f A (S \ A) = f (S \ A) A) :
    ∑ A ∈ S.powerset, f A (S \ A) = 2 • ∑ A ∈ S.powerset with n ∈ A, f A (S \ A) := by
  rw [two_nsmul, ← sum_filter_add_sum_filter_not S.powerset (n ∈ ·)]
  congr 1
  refine sum_nbij' (S \ ·) (S \ ·) ?_ ?_ ?_ ?_ ?_
  · intro A hA; simp only [mem_filter, mem_powerset, mem_sdiff] at hA ⊢; exact ⟨sdiff_subset, hn, hA.2⟩
  · intro A hA; simp only [mem_filter, mem_powerset, mem_sdiff] at hA ⊢; exact ⟨sdiff_subset, fun h => h.2 hA.2⟩
  · intro A hA; simp only [mem_filter, mem_powerset] at hA; exact Finset.sdiff_sdiff_eq_self hA.1
  · intro A hA; simp only [mem_filter, mem_powerset] at hA; exact Finset.sdiff_sdiff_eq_self hA.1
  · intro A hA
    simp only [mem_filter, mem_powerset] at hA
    rw [sym A hA.1, Finset.sdiff_sdiff_eq_self hA.1]

/-- All ordered ways to split a set in two come to twice the ways in the code's list. -/
theorem half (S : Finset ι) (f : Finset ι → Finset ι → M) (sym : ∀ A ⊆ S, f A (S \ A) = f (S \ A) A) (none : f S ∅ = 0) :
    ∑ A ∈ S.powerset, f A (S \ A) = 2 • ∑ A ∈ firsts S, f A (S \ A) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [none]
  have hm := S.min'_mem hS
  rw [two_ways hm f sym]
  congr 1
  symm
  refine sum_subset (fun A hA => ?_) (fun A hA hA' => ?_)
  · obtain ⟨h1, ⟨m, h2, h3⟩, -⟩ := mem_firsts.1 hA
    refine mem_filter.2 ⟨mem_powerset.2 h1, ?_⟩
    rwa [le_antisymm (S.min'_le m (h1 h2)) (h3 _ hm)]
  · obtain ⟨h1, h2⟩ := mem_filter.1 hA
    have : A = S := by
      by_contra h
      exact hA' (mem_firsts.2 ⟨mem_powerset.1 h1, ⟨_, h2, fun s hs => S.min'_le s hs⟩, h⟩)
    subst this
    simp [none]

/-- Nested sums over a part and a part of the rest, as one sum over two parts that share nothing. -/
theorem nested (S : Finset ι) (g : Finset ι → Finset ι → M) :
    ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, g A B = ∑ p ∈ S.powerset ×ˢ S.powerset with Disjoint p.1 p.2, g p.1 p.2 := by
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext B
  simp only [mem_powerset, mem_filter, subset_sdiff, disjoint_comm]

/-- `A`, `B`, `C` share nothing, and together they are `S`. -/
def Split (S A B C : Finset ι) : Prop := Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = S

theorem split_rest {S A B : Finset ι} (hA : A ⊆ S) (hB : B ⊆ S) (h : Disjoint A B) : Split S A B ((S \ A) \ B) :=
  ⟨h, disjoint_sdiff_self_right.mono_right sdiff_subset, disjoint_sdiff_self_right, by
    ext x; simp only [mem_union, mem_sdiff]; have := @hA x; have := @hB x; tauto⟩

/-- A member of `S` is in one of three parts, and with a sum that does not care for their order a third has it in the first. -/
theorem three_ways {S : Finset ι} {n : ι} (hn : n ∈ S) (g : Finset ι → Finset ι → Finset ι → M)
    (one : ∀ A B C, Split S A B C → g A B C = g B A C) (two : ∀ A B C, Split S A B C → g A B C = g A C B) :
    ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, g A B ((S \ A) \ B) = 3 • ∑ A ∈ S.powerset with n ∈ A, ∑ B ∈ (S \ A).powerset, g A B ((S \ A) \ B) := by
  classical
  have key : ∀ A B : Finset ι, (S \ A) \ B = (S \ B) \ A := fun A B => by ext x; simp only [mem_sdiff]; tauto
  have lhs := nested S fun A B => g A B ((S \ A) \ B)
  have rhs : ∑ A ∈ S.powerset with n ∈ A, ∑ B ∈ (S \ A).powerset, g A B ((S \ A) \ B)
      = ∑ p ∈ S.powerset ×ˢ S.powerset with Disjoint p.1 p.2, if n ∈ p.1 then g p.1 p.2 ((S \ p.1) \ p.2) else 0 := by
    rw [← nested S fun A B => if n ∈ A then g A B ((S \ A) \ B) else 0, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    split_ifs <;> simp
  have second : ∑ p ∈ S.powerset ×ˢ S.powerset with Disjoint p.1 p.2, (if n ∈ p.2 then g p.1 p.2 ((S \ p.1) \ p.2) else 0)
      = ∑ p ∈ S.powerset ×ˢ S.powerset with Disjoint p.1 p.2, if n ∈ p.1 then g p.1 p.2 ((S \ p.1) \ p.2) else 0 := by
    refine sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro p hp; simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p hp; simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
    · intro p hp
      simp only [mem_filter, mem_product, mem_powerset] at hp
      have e := one _ _ _ (split_rest hp.1.1 hp.1.2 hp.2)
      rw [key p.1 p.2] at e ⊢
      simp only [e]
  have third : ∑ p ∈ S.powerset ×ˢ S.powerset with Disjoint p.1 p.2, (if n ∈ (S \ p.1) \ p.2 then g p.1 p.2 ((S \ p.1) \ p.2) else 0)
      = ∑ p ∈ S.powerset ×ˢ S.powerset with Disjoint p.1 p.2, if n ∈ p.1 then g p.1 p.2 ((S \ p.1) \ p.2) else 0 := by
    have back : ∀ p : Finset ι × Finset ι, p.1 ⊆ S → p.2 ⊆ S → Disjoint p.1 p.2 → (S \ ((S \ p.1) \ p.2)) \ p.2 = p.1 := by
      intro p h1 h2 h3
      ext x
      have := @h1 x; have := @h2 x; have : x ∈ p.1 → x ∉ p.2 := fun h => Finset.disjoint_left.1 h3 h
      simp only [mem_sdiff]; tauto
    refine sum_nbij' (fun p => ((S \ p.1) \ p.2, p.2)) (fun p => ((S \ p.1) \ p.2, p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simp only [mem_filter, mem_product, mem_powerset] at hp ⊢; exact ⟨⟨sdiff_subset.trans sdiff_subset, hp.1.2⟩, disjoint_sdiff_self_left⟩
    · intro p hp; simp only [mem_filter, mem_product, mem_powerset] at hp ⊢; exact ⟨⟨sdiff_subset.trans sdiff_subset, hp.1.2⟩, disjoint_sdiff_self_left⟩
    · intro p hp; simp only [mem_filter, mem_product, mem_powerset] at hp; exact Prod.ext (back p hp.1.1 hp.1.2 hp.2) rfl
    · intro p hp; simp only [mem_filter, mem_product, mem_powerset] at hp; exact Prod.ext (back p hp.1.1 hp.1.2 hp.2) rfl
    · intro p hp
      simp only [mem_filter, mem_product, mem_powerset] at hp
      have s := split_rest hp.1.1 hp.1.2 hp.2
      have s1 : Split S p.2 p.1 ((S \ p.1) \ p.2) := ⟨s.1.symm, s.2.2.1, s.2.1, by rw [union_comm p.2, s.2.2.2]⟩
      have s2 : Split S p.2 ((S \ p.1) \ p.2) p.1 := ⟨s1.2.1, s1.1, s1.2.2.1.symm, by rw [union_right_comm, s1.2.2.2]⟩
      simp only [back p hp.1.1 hp.1.2 hp.2]
      rw [one _ _ _ s, two _ _ _ s1, one _ _ _ s2]
  have all : ∀ x y z : M, y = x → z = x → 3 • x = x + y + z := by rintro x _ _ rfl rfl; abel
  rw [lhs, rhs, all _ _ _ second third, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  simp only [mem_filter, mem_product, mem_powerset] at hp
  have h3 : n ∈ p.1 → n ∉ p.2 := fun h => Finset.disjoint_left.1 hp.2 h
  by_cases h1 : n ∈ p.1
  · simp [h1, h3 h1]
  · by_cases h2 : n ∈ p.2 <;> simp [h1, h2, hn]

/-- All ordered ways to split a set in three come to six times the ways in the code's list. -/
theorem sixth (S : Finset ι) (g : Finset ι → Finset ι → Finset ι → M) (one : ∀ A B C, Split S A B C → g A B C = g B A C)
    (two : ∀ A B C, Split S A B C → g A B C = g A C B) (none : ∀ A B, g A B ∅ = 0) :
    ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, g A B ((S \ A) \ B) = 6 • ∑ A ∈ firsts S, ∑ B ∈ firsts (S \ A), g A B ((S \ A) \ B) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [none]
  have hm := S.min'_mem hS
  rw [three_ways hm g one two, show (6 : ℕ) = 3 * 2 from rfl, mul_smul]
  congr 1
  rw [smul_sum]
  have inner : ∀ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, g A B ((S \ A) \ B) = 2 • ∑ B ∈ firsts (S \ A), g A B ((S \ A) \ B) := by
    intro A hA
    refine half (S \ A) (g A) (fun B hB => ?_) (none _ _)
    have hB' := subset_sdiff.1 hB
    exact two _ _ _ (split_rest (mem_powerset.1 hA) hB'.1 hB'.2.symm)
  symm
  refine (sum_congr rfl fun A hA => (inner A (mem_powerset.2 (firsts_sub hA))).symm).trans ?_
  refine sum_subset (fun A hA => ?_) (fun A hA hA' => ?_)
  · obtain ⟨h1, ⟨m, h2, h3⟩, -⟩ := mem_firsts.1 hA
    refine mem_filter.2 ⟨mem_powerset.2 h1, ?_⟩
    rwa [le_antisymm (S.min'_le m (h1 h2)) (h3 _ hm)]
  · obtain ⟨h1, h2⟩ := mem_filter.1 hA
    have : A = S := by
      by_contra h
      exact hA' (mem_firsts.2 ⟨mem_powerset.1 h1, ⟨_, h2, fun s hs => S.min'_le s hs⟩, h⟩)
    subst this
    simp [none]

theorem nested_comm (S : Finset ι) (h : Finset ι → Finset ι → M) :
    ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, h A B = ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, h B A := by
  rw [nested, nested S fun A B => h B A]
  refine sum_nbij' (fun p => (p.2, p.1)) (fun p => (p.2, p.1)) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  all_goals intro p hp; simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩

/-- The same for four parts: a quarter of the sum has a given line in the first. -/
theorem four_ways {S : Finset ι} {n : ι} (hn : n ∈ S) (g : Finset ι → Finset ι → Finset ι → Finset ι → M)
    (one : ∀ A B C D, g A B C D = g B A C D) (two : ∀ A B C D, g A B C D = g A C B D) (three : ∀ A B C D, g A B C D = g A B D C) :
    ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, ∑ C ∈ ((S \ A) \ B).powerset, g A B C (((S \ A) \ B) \ C)
      = 4 • ∑ A ∈ S.powerset with n ∈ A, ∑ B ∈ (S \ A).powerset, ∑ C ∈ ((S \ A) \ B).powerset, g A B C (((S \ A) \ B) \ C) := by
  set f : Finset ι → Finset ι → M := fun A B => ∑ C ∈ ((S \ A) \ B).powerset, g A B C (((S \ A) \ B) \ C) with hf
  have key : ∀ A B : Finset ι, (S \ A) \ B = (S \ B) \ A := fun A B => by ext x; simp only [mem_sdiff]; tauto
  have fs : ∀ A B, f A B = f B A := fun A B => by simp only [hf]; rw [key A B]; exact sum_congr rfl fun C _ => one _ _ _ _
  have rest : ∑ A ∈ S.powerset with n ∉ A, ∑ B ∈ (S \ A).powerset, f A B = 3 • ∑ A ∈ S.powerset with n ∈ A, ∑ B ∈ (S \ A).powerset, f A B := by
    have h1 : ∀ A ∈ S.powerset.filter (n ∉ ·), ∑ B ∈ (S \ A).powerset, f A B = 3 • ∑ B ∈ (S \ A).powerset, if n ∈ B then f A B else 0 := by
      intro A hA
      rw [← sum_filter]
      exact three_ways (mem_sdiff.2 ⟨hn, (mem_filter.1 hA).2⟩) (g A) (fun B C D _ => two _ _ _ _) fun B C D _ => three _ _ _ _
    rw [sum_congr rfl h1, ← smul_sum]
    congr 1
    have h2 : ∑ A ∈ S.powerset with n ∉ A, ∑ B ∈ (S \ A).powerset, (if n ∈ B then f A B else 0) = ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, if n ∈ B then f A B else 0 := by
      refine sum_subset (filter_subset _ _) fun A hA hA' => sum_eq_zero fun B hB => ?_
      have : n ∈ A := by simpa [mem_powerset.1 hA] using hA'
      exact ite_eq_right fun h => (mem_sdiff.1 (mem_powerset.1 hB h)).2 this
    rw [h2, nested_comm, sum_filter]
    refine sum_congr rfl fun A _ => ?_
    split_ifs
    · exact sum_congr rfl fun B _ => fs B A
    · simp
  rw [← sum_filter_add_sum_filter_not S.powerset (n ∈ ·)]
  rw [rest]
  abel

/-- No two of the four share a line. -/
def Apart (A B C D : Finset ι) : Prop := Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧ Disjoint B C ∧ Disjoint B D ∧ Disjoint C D

theorem apart_rest {S A B C : Finset ι} (hB : B ⊆ S \ A) (hC : C ⊆ (S \ A) \ B) : Apart A B C (((S \ A) \ B) \ C) :=
  ⟨(subset_sdiff.1 hB).2.symm, (subset_sdiff.1 (hC.trans sdiff_subset)).2.symm, (subset_sdiff.1 ((sdiff_subset.trans sdiff_subset : ((S \ A) \ B) \ C ⊆ S \ A))).2.symm,
    (subset_sdiff.1 hC).2.symm, (subset_sdiff.1 (sdiff_subset : ((S \ A) \ B) \ C ⊆ (S \ A) \ B)).2.symm, disjoint_sdiff⟩

/-- `four_ways`, for a sum that does not care for the order of parts that share nothing. -/
theorem four_ways_apart {S : Finset ι} {n : ι} (hn : n ∈ S) (g : Finset ι → Finset ι → Finset ι → Finset ι → M)
    (one : ∀ A B C D, Apart A B C D → g A B C D = g B A C D) (two : ∀ A B C D, Apart A B C D → g A B C D = g A C B D)
    (three : ∀ A B C D, Apart A B C D → g A B C D = g A B D C) :
    ∑ A ∈ S.powerset, ∑ B ∈ (S \ A).powerset, ∑ C ∈ ((S \ A) \ B).powerset, g A B C (((S \ A) \ B) \ C)
      = 4 • ∑ A ∈ S.powerset with n ∈ A, ∑ B ∈ (S \ A).powerset, ∑ C ∈ ((S \ A) \ B).powerset, g A B C (((S \ A) \ B) \ C) := by
  classical
  have h := four_ways hn (fun A B C D => if Apart A B C D then g A B C D else 0)
    (fun A B C D => by
      by_cases h : Apart A B C D
      · have h' : Apart B A C D := by obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨a.symm, d, e, b, c, f⟩
        rw [ite_eq_left h, ite_eq_left h', one _ _ _ _ h]
      · have h' : ¬Apart B A C D := fun ⟨a, b, c, d, e, f⟩ => h ⟨a.symm, d, e, b, c, f⟩
        rw [ite_eq_right h, ite_eq_right h'])
    (fun A B C D => by
      by_cases h : Apart A B C D
      · have h' : Apart A C B D := by obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨b, a, c, d.symm, f, e⟩
        rw [ite_eq_left h, ite_eq_left h', two _ _ _ _ h]
      · have h' : ¬Apart A C B D := fun ⟨a, b, c, d, e, f⟩ => h ⟨b, a, c, d.symm, f, e⟩
        rw [ite_eq_right h, ite_eq_right h'])
    (fun A B C D => by
      by_cases h : Apart A B C D
      · have h' : Apart A B D C := by obtain ⟨a, b, c, d, e, f⟩ := h; exact ⟨a, c, b, e, d, f.symm⟩
        rw [ite_eq_left h, ite_eq_left h', three _ _ _ _ h]
      · have h' : ¬Apart A B D C := fun ⟨a, b, c, d, e, f⟩ => h ⟨a, c, b, e, d, f.symm⟩
        rw [ite_eq_right h, ite_eq_right h'])
  refine Eq.trans ?_ (h.trans ?_)
  · exact sum_congr rfl fun A _ => sum_congr rfl fun B hB => sum_congr rfl fun C hC => (ite_eq_left (apart_rest (mem_powerset.1 hB) (mem_powerset.1 hC))).symm
  · congr 1
    exact sum_congr rfl fun A _ => sum_congr rfl fun B hB => sum_congr rfl fun C hC => ite_eq_left (apart_rest (mem_powerset.1 hB) (mem_powerset.1 hC))

/-! ### Signs of fermions -/

/-- The sign for putting the fermions of `A`, in order, and then those of `B`, into one order: −1 for each pair that has to change places. `odd` says which lines are fermions. -/
def sgn (odd A B : Finset ι) : ℂ := ∏ a ∈ A ∩ odd, ∏ b ∈ B ∩ odd, if b < a then -1 else 1

variable (odd : Finset ι)

@[simp] theorem sgn_empty_left (B : Finset ι) : sgn odd ∅ B = 1 := by simp [sgn]
@[simp] theorem sgn_empty_right (A : Finset ι) : sgn odd A ∅ = 1 := by simp [sgn]
@[simp] theorem sgn_bosons (A B : Finset ι) : sgn ∅ A B = 1 := by simp [sgn]

theorem sgn_union_left {A B : Finset ι} (h : Disjoint A B) (C : Finset ι) : sgn odd (A ∪ B) C = sgn odd A C * sgn odd B C := by
  rw [sgn, union_inter_distrib_right, prod_union (h.mono inter_subset_left inter_subset_left), sgn, sgn]

theorem sgn_union_right (A : Finset ι) {B C : Finset ι} (h : Disjoint B C) : sgn odd A (B ∪ C) = sgn odd A B * sgn odd A C := by
  simp only [sgn, union_inter_distrib_right, prod_union (h.mono inter_subset_left inter_subset_left), prod_mul_distrib]

theorem sgn_sq (A B : Finset ι) : sgn odd A B * sgn odd A B = 1 := by
  simp only [sgn, ← prod_mul_distrib]
  refine prod_eq_one fun a _ => prod_eq_one fun b _ => ?_
  split_ifs <;> norm_num

/-- How many fermions there are in a group. -/
def count (A : Finset ι) : ℕ := (A ∩ odd).card

theorem count_union {A B : Finset ι} (h : Disjoint A B) : count odd (A ∪ B) = count odd A + count odd B := by
  rw [count, union_inter_distrib_right, card_union_of_disjoint (h.mono inter_subset_left inter_subset_left), count, count]

/-- Two groups that change places bring −1 for each pair of fermions, one from each. -/
theorem sgn_swap {A B : Finset ι} (h : Disjoint A B) : sgn odd B A = (-1) ^ (count odd A * count odd B) * sgn odd A B := by
  have both : sgn odd A B * sgn odd B A = (-1) ^ (count odd A * count odd B) := by
    simp only [sgn]
    rw [prod_comm (s := B ∩ odd), ← prod_mul_distrib, mul_comm, pow_mul, count, count]
    simp only [← prod_mul_distrib]
    have : ∀ a ∈ A ∩ odd, ∏ b ∈ B ∩ odd, ((if b < a then (-1 : ℂ) else 1) * if a < b then -1 else 1) = (-1) ^ (B ∩ odd).card := by
      intro a ha
      rw [← prod_const]
      refine prod_congr rfl fun b hb => ?_
      have : a ≠ b := fun e => Finset.disjoint_left.1 h (mem_inter.1 ha).1 (e ▸ (mem_inter.1 hb).1)
      rcases lt_or_gt_of_ne this with l | l <;> simp [l, l.not_gt]
    rw [prod_congr rfl this, prod_const]
  calc sgn odd B A = (sgn odd A B * sgn odd A B) * sgn odd B A := by rw [sgn_sq, one_mul]
    _ = (sgn odd A B * sgn odd B A) * sgn odd A B := by ring
    _ = _ := by rw [both]

end QMKitChecks.Partitions
