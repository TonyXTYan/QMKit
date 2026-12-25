/-
Quantum noughts and crosses, `demos/parts/noughts-rules.js`: how a loop is found, how it settles, and that no square ever gets two marks.
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Loops and how they settle

A move puts one mark in two squares at once. When the marks between squares close a loop, the last of them is settled in one of its two squares, and pushes
every mark that it meets into its other square. The definitions here are the loops of the code: `path` goes through the moves in turn and tries each way on, and
`settle` works through a queue.

* `path_iff`, `path_leads` : **a loop is found exactly when there is one**. `path` gives moves that lead from the one square to the other, each used once,
  whenever any chain of moves joins them.
* `settle_follows` : **one choice settles the rest**: whatever way there is to give each mark one of its squares, with no two in the same one and the last mark
  where it was put, the marks that `settle` settles are where that way has them.
* `settle_clean`, `settle_reaches` : afterwards no mark that is still in two squares touches a settled one, and every mark joined to the loop is settled.
* `outcomes_two` : each of the two choices can be carried through, they give different boards, and there is no third.
* `Good`, `good_start`, `good_place`, `good_last`, `good_outcome` : what holds from the empty board on after each move and each settling. `never_two` : so no
  two marks are ever settled in one square.
* `all_settled` : with nine marks every square is settled.

Not here: that there is only one way round a loop, which a comment in the code says and nothing in it needs. The points and the state are in `GamePlay.lean`,
and the search is in `GameSearch.lean` and `GameWorth.lean`.
-/

namespace QMKitChecks.Game

open Function

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- `settled(mark)`: both halves in the same square. -/
abbrev Settled (p : V × V) : Prop := p.1 = p.2

/-- A square that is one of the two of a mark. -/
def Has (p : V × V) (x : V) : Prop := x = p.1 ∨ x = p.2

/-- The square across: where a mark goes that is pushed out of `x`. -/
def across (p : V × V) (x : V) : V := if x = p.1 then p.2 else p.1

/-- A square is free as long as no mark is settled there: `free`. -/
def Free (m : Fin n → V × V) (s : V) : Prop := ∀ i, m i ≠ (s, s)

/-! ### Finding a loop -/

/-- `path(marks, a, b, used)`. The first number counts the moves that are left to use, and ends the recursion. In the code `used` does, which grows at each turn. -/
def path (m : Fin n → V × V) : ℕ → V → V → List (Fin n) → Option (List (Fin n))
  | 0, _, _, _ => none
  | left + 1, a, b, used =>
    if a = b then some []
    else (List.finRange n).findSome? fun i =>
      if (m i).1 = (m i).2 ∨ i ∈ used ∨ (a ≠ (m i).1 ∧ a ≠ (m i).2) then none
      else (path m left (across (m i) a) b (used ++ [i])).map (i :: ·)

/-- These moves lead from `a` to `b`, each from the square that the one before has reached to its other one. Settled marks lead nowhere. -/
def Leads (m : Fin n → V × V) : List (Fin n) → V → V → Prop
  | [], a, b => a = b
  | i :: l, a, b => ¬Settled (m i) ∧ Has (m i) a ∧ Leads m l (across (m i) a) b

/-- One move joins the two squares. -/
def Next (m : Fin n → V × V) (x y : V) : Prop := ∃ i, ¬Settled (m i) ∧ Has (m i) x ∧ across (m i) x = y

/-- Some chain of moves joins them. -/
def Joined (m : Fin n → V × V) : V → V → Prop := Relation.ReflTransGen (Next m)

theorem across_has {p : V × V} {x : V} (_ : Has p x) : Has p (across p x) := by
  unfold across; split_ifs <;> simp [Has]

theorem across_back {p : V × V} {x : V} (h : Has p x) (hp : ¬Settled p) : across p (across p x) = x := by
  rcases h with rfl | rfl
  · simp only [across, ite_true]; rw [ite_eq_right (fun h => hp h.symm)]
  · have h' : ¬p.2 = p.1 := fun h => hp h.symm
    simp [across, h']

/-- Two squares of one mark are the same or across from each other. -/
theorem has_two {p : V × V} {x y : V} (hx : Has p x) (hy : Has p y) : y = x ∨ y = across p x := by
  unfold across
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · simp
  · simp
  · split_ifs with h
    · exact .inl h.symm
    · exact .inr rfl
  · simp

theorem next_symm {m : Fin n → V × V} {x y : V} (h : Next m x y) : Next m y x := by
  obtain ⟨i, h1, h2, rfl⟩ := h
  exact ⟨i, h1, across_has h2, across_back h2 h1⟩

theorem joined_symm {m : Fin n → V × V} {x y : V} (h : Joined m x y) : Joined m y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head (next_symm h) ih

/-- Both squares of any mark are joined. -/
theorem joined_ends (m : Fin n → V × V) (i : Fin n) {x y : V} (hx : Has (m i) x) (hy : Has (m i) y) : Joined m x y := by
  by_cases h : Settled (m i)
  · have : x = y := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [Settled]
    rw [this]; exact .refl
  · rcases has_two hx hy with rfl | rfl
    · exact .refl
    · exact .single ⟨i, h, hx, rfl⟩

theorem leads_append (m : Fin n → V × V) (l k : List (Fin n)) (a b : V) : Leads m (l ++ k) a b ↔ ∃ x, Leads m l a x ∧ Leads m k x b := by
  induction l generalizing a with
  | nil => simp [Leads]
  | cons i l ih => simp only [List.cons_append, Leads, ih]; tauto

/-- If some moves lead there, then some do that are each used once. -/
theorem leads_once (m : Fin n → V × V) (l : List (Fin n)) (a b : V) (h : Leads m l a b) : ∃ k, k.Nodup ∧ Leads m k a b := by
  induction l generalizing a with
  | nil => exact ⟨[], List.nodup_nil, h⟩
  | cons i l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨k, hk, hl⟩ := ih _ h3
    by_cases hi : i ∈ k
    · obtain ⟨s, t, rfl⟩ := List.append_of_mem hi
      obtain ⟨x, -, hx⟩ := (leads_append m s (i :: t) _ b).1 hl
      have ht : (i :: t).Nodup := (List.nodup_append.1 hk).2.1
      rcases has_two h2 hx.2.1 with e | e
      · exact ⟨i :: t, ht, e ▸ hx⟩
      · refine ⟨t, (List.nodup_cons.1 ht).2, ?_⟩
        have := hx.2.2
        rwa [e, across_back h2 h1] at this
    · exact ⟨i :: k, List.nodup_cons.2 ⟨hi, hk⟩, h1, h2, hl⟩

theorem joined_leads {m : Fin n → V × V} {a b : V} (h : Joined m a b) : ∃ l, Leads m l a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], rfl⟩
  | head h _ ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨i, h1, h2, rfl⟩ := h
    exact ⟨i :: l, h1, h2, hl⟩

theorem leads_joined {m : Fin n → V × V} {l : List (Fin n)} {a b : V} (h : Leads m l a b) : Joined m a b := by
  induction l generalizing a with
  | nil => rw [show a = b from h]; exact .refl
  | cons i l ih => exact .head ⟨i, h.1, h.2.1, rfl⟩ (ih h.2.2)

theorem skip_iff (m : Fin n → V × V) (used : List (Fin n)) (a : V) (i : Fin n) :
    ¬((m i).1 = (m i).2 ∨ i ∈ used ∨ (a ≠ (m i).1 ∧ a ≠ (m i).2)) ↔ ¬Settled (m i) ∧ i ∉ used ∧ Has (m i) a := by
  unfold Settled Has; tauto

/-- **What `path` gives leads there**, uses each move once, and none that was used before. -/
theorem path_leads (m : Fin n → V × V) (left : ℕ) (a b : V) (used l : List (Fin n)) (h : path m left a b used = some l) :
    Leads m l a b ∧ l.Nodup ∧ ∀ i ∈ l, i ∉ used := by
  induction left generalizing a used l with
  | zero => simp [path] at h
  | succ left ih =>
    rw [path] at h
    split_ifs at h with hab
    · obtain rfl : [] = l := Option.some.inj h
      exact ⟨hab, List.nodup_nil, by simp⟩
    · obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
      split_ifs at hi with hs
      obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 hi
      obtain ⟨h1, h2, h3⟩ := (skip_iff m used a i).1 hs
      obtain ⟨r1, r2, r3⟩ := ih _ _ _ hk
      refine ⟨⟨h1, h3, r1⟩, List.nodup_cons.2 ⟨fun hik => r3 i hik (by simp), r2⟩, fun j hj => ?_⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact h2
      · exact fun hu => r3 j hj (List.mem_append_left _ hu)

/-- It finds one if any is left to find. -/
theorem path_finds (m : Fin n → V × V) (left : ℕ) (a b : V) (used l : List (Fin n)) (h : Leads m l a b) (hl : l.Nodup) (hu : ∀ i ∈ l, i ∉ used)
    (hc : l.length < left) :
    (path m left a b used).isSome := by
  induction left generalizing a used l with
  | zero => omega
  | succ left ih =>
    rw [path]
    split_ifs with hab
    · rfl
    · cases l with
      | nil => exact absurd h hab
      | cons i l =>
        obtain ⟨h1, h2, h3⟩ := h
        rw [List.findSome?_isSome_iff]
        refine ⟨i, List.mem_finRange i, ?_⟩
        rw [ite_eq_right ((skip_iff m used a i).2 ⟨h1, hu i (by simp), h2⟩), Option.isSome_map]
        refine ih _ _ l h3 (List.nodup_cons.1 hl).2 (fun j hj hj' => ?_) (by simpa using hc)
        rcases List.mem_append.1 hj' with hj' | hj'
        · exact hu j (by simp [hj]) hj'
        · rw [List.mem_singleton.1 hj'] at hj
          exact (List.nodup_cons.1 hl).1 hj

/-- **A loop is found exactly when there is one**: `path(marks, a, b)` is something, and not null, just when some chain of marks joins `a` and `b`. -/
theorem path_iff (m : Fin n → V × V) (a b : V) : (path m (n + 1) a b []).isSome ↔ Joined m a b := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
    exact leads_joined (path_leads m _ a b [] l hl).1
  · intro h
    obtain ⟨l, hl⟩ := joined_leads h
    obtain ⟨k, hk, hl⟩ := leads_once m l a b hl
    refine path_finds m _ a b [] k hl hk (by simp) ?_
    have := hk.length_le_card
    rw [Fintype.card_fin] at this
    omega

/-! ### Settling it -/

/-- What `settle` adds to its queue once a mark has settled in `s`: every mark still in two squares that has `s`, with the square across. -/
def pushed (out : Fin n → V × V) (s : V) : List (Fin n × V) :=
  (List.finRange n).filterMap fun j => if (out j).1 ≠ (out j).2 ∧ ((out j).1 = s ∨ (out j).2 = s) then some (j, if (out j).1 =
      s then (out j).2 else (out j).1) else none

/-- How many marks are still in two squares. -/
def open' (out : Fin n → V × V) : ℕ := (Finset.univ.filter fun j => (out j).1 ≠ (out j).2).card

theorem open_less {out : Fin n → V × V} {k : Fin n} (h : ¬Settled (out k)) (s : V) : open' (update out k (s, s)) < open' out := by
  refine Finset.card_lt_card ⟨fun j hj => ?_, fun hs => ?_⟩
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, fun e => hj.2 ?_⟩
    by_cases hjk : j = k
    · subst hjk; exact absurd e h
    · rwa [update_of_ne hjk]
  · have := (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩))).2
    simp at this

theorem pushed_length (out : Fin n → V × V) (s : V) : (pushed out s).length ≤ n := (List.length_filterMap_le _ _).trans (by simp)

/-- The loop of `settle`: it takes the first of the queue, passes it over if that mark is settled by now, and else settles it and adds what it pushes. That it
ends is part of this definition. -/
def run (out : Fin n → V × V) (queue : List (Fin n × V)) : Fin n → V × V :=
  match queue with
  | [] => out
  | (k, s) :: rest => if _h : (out k).1 = (out k).2 then run out rest else run (update out k (s, s)) (rest ++ pushed (update out k (s, s)) s)
termination_by open' out * (n + 1) + queue.length
decreasing_by
  · simp
  · have h1 := open_less _h s
    have h2 := pushed_length (update out k (s, s)) s
    have h3 := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt h1)
    rw [List.length_append, List.length_cons]
    rw [Nat.succ_mul] at h3
    omega

/-- `settle(marks, i, square)`. -/
def settle (m : Fin n → V × V) (i : Fin n) (s : V) : Fin n → V × V := run m [(i, s)]

omit [DecidableEq V] in
/-- One way in which all marks can settle: each in one of its squares, and no two in the same one. -/
structure Board (m : Fin n → V × V) (f : Fin n → V) : Prop where
  own : ∀ i, Has (m i) (f i)
  apart : Injective f

theorem mem_pushed {out : Fin n → V × V} {s t : V} {j : Fin n} : (j, t) ∈ pushed out s ↔ ¬Settled (out j) ∧ Has (out j) s ∧ t = across (out j) s := by
  simp only [pushed, List.mem_filterMap, List.mem_finRange, true_and, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Has, across, Settled]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl, rfl⟩
    refine ⟨h1, h2.imp Eq.symm Eq.symm, ?_⟩
    simp only [eq_comm]
  · rintro ⟨h1, h2, rfl⟩
    refine ⟨j, ⟨h1, h2.imp Eq.symm Eq.symm⟩, rfl, ?_⟩
    simp only [eq_comm]

/-- The loop keeps to any board that agrees with its queue. -/
theorem run_follows {m : Fin n → V × V} {f : Fin n → V} (hf : Board m f) (out : Fin n → V × V) (queue : List (Fin n × V))
    (h1 : ∀ j, (¬Settled (out j) ∧ out j = m j) ∨ out j = (f j, f j)) (h2 : ∀ q ∈ queue, q.2 = f q.1) :
    ∀ j, (¬Settled (run out queue j) ∧ run out queue j = m j) ∨ run out queue j = (f j, f j) := by
  fun_induction run out queue with
  | case1 out => exact h1
  | case2 out k s rest h ih => exact ih h1 fun q hq => h2 q (List.mem_cons_of_mem _ hq)
  | case3 out k s rest h ih =>
    have hs : s = f k := h2 (k, s) List.mem_cons_self
    refine ih (fun j => ?_) fun q hq => ?_
    · by_cases hj : j = k
      · subst hj; rw [update_self, hs]; exact .inr rfl
      · rw [update_of_ne hj]; exact h1 j
    · rcases List.mem_append.1 hq with hq | hq
      · exact h2 q (List.mem_cons_of_mem _ hq)
      · obtain ⟨j, t⟩ := q
        obtain ⟨a, b, rfl⟩ := mem_pushed.1 hq
        have hj : j ≠ k := by rintro rfl; rw [update_self] at a; exact a rfl
        rw [update_of_ne hj] at a b ⊢
        have e : out j = m j := by
          rcases h1 j with e | e
          · exact e.2
          · rw [e] at a; exact absurd rfl a
        rw [e] at b ⊢
        rcases has_two b (hf.own j) with g | g
        · exact absurd (hf.apart (g.trans hs)) hj
        · exact g.symm

/-- **One choice settles the rest.** If the marks can all settle, no two in one square, with the mark `i` in `s`, then each mark that `settle` has settled is
where it is on that board. All others are untouched. -/
theorem settle_follows {m : Fin n → V × V} {f : Fin n → V} (hf : Board m f) (i : Fin n) : ∀ j,
    (¬Settled (settle m i (f i) j) ∧ settle m i (f i) j = m j) ∨ settle m i (f i) j = (f j, f j) := by
  refine run_follows hf m _ (fun j => ?_) (by simp)
  by_cases h : Settled (m j)
  · right
    have : f j = (m j).1 := (hf.own j).elim id fun e => e.trans (Eq.symm h)
    rw [this]; exact Prod.ext rfl (Eq.symm h)
  · exact .inl ⟨h, rfl⟩

/-- As long as the queue holds every open mark that touches a settled one, none is left at the end. -/
theorem run_clean (out : Fin n → V × V) (queue : List (Fin n × V))
    (h : ∀ k j, Settled (out k) → ¬Settled (out j) → Has (out j) (out k).1 → ∃ t, (j, t) ∈ queue) :
    ∀ k j, Settled (run out queue k) → ¬Settled (run out queue j) → ¬Has (run out queue j) (run out queue k).1 := by
  fun_induction run out queue with
  | case1 out => exact fun k j h1 h2 h3 => by simpa using h k j h1 h2 h3
  | case2 out k s rest hk ih =>
    refine ih fun k' j h1 h2 h3 => ?_
    obtain ⟨t, ht⟩ := h k' j h1 h2 h3
    rcases List.mem_cons.1 ht with e | ht
    · rw [(Prod.mk.inj e).1] at h2; exact absurd hk h2
    · exact ⟨t, ht⟩
  | case3 out k s rest hk ih =>
    refine ih fun k' j h1 h2 h3 => ?_
    by_cases hk' : k' = k
    · subst hk'
      rw [update_self] at h3
      exact ⟨_, List.mem_append_right _ (mem_pushed.2 ⟨h2, h3, rfl⟩)⟩
    · have hj : j ≠ k := by rintro rfl; rw [update_self] at h2; exact h2 rfl
      rw [update_of_ne hk'] at h1 h3
      rw [update_of_ne hj] at h2 h3
      obtain ⟨t, ht⟩ := h k' j h1 h2 h3
      rcases List.mem_cons.1 ht with e | ht
      · exact absurd (Prod.mk.inj e).1 hj
      · exact ⟨t, List.mem_append_left _ ht⟩

/-- No open mark touches a settled one. -/
def Clean (m : Fin n → V × V) : Prop := ∀ k j, Settled (m k) → ¬Settled (m j) → ¬Has (m j) (m k).1

/-- **Afterwards no mark that is still in two squares touches a settled one**, if that was so before. -/
theorem settle_clean {m : Fin n → V × V} (h : Clean m) (i : Fin n) (s : V) : Clean (settle m i s) :=
  run_clean m _ fun k j h1 h2 h3 => absurd h3 (h k j h1 h2)

/-- What was settled stays as it was, and the mark that is asked for is settled where it was put. -/
theorem run_keeps (out : Fin n → V × V) (queue : List (Fin n × V)) (j : Fin n) (h : Settled (out j)) : run out queue j = out j := by
  fun_induction run out queue with
  | case1 out => rfl
  | case2 out k s rest hk ih => exact ih h
  | case3 out k s rest hk ih =>
    have hj : j ≠ k := by rintro rfl; exact hk h
    have e : update out k (s, s) j = out j := update_of_ne hj _ _
    rw [ih (by rw [e]; exact h), e]

theorem settle_first {m : Fin n → V × V} {i : Fin n} (h : ¬Settled (m i)) (s : V) : settle m i s i = (s, s) := by
  have h' : ¬(m i).1 = (m i).2 := h
  rw [settle, run, dite_eq_right h', run_keeps _ _ _ (by rw [update_self]), update_self]

/-- Every mark that is settled on the way, but for the first, has both its squares taken. -/
theorem run_fills (m : Fin n → V × V) (i : Fin n) (out : Fin n → V × V) (queue : List (Fin n × V)) (h1 : ∀ j, ¬Settled (out j) → out j = m j)
    (h2 : ∀ q ∈ queue, Has (m q.1) q.2 ∧ (q.1 = i ∨ ∀ x, Has (m q.1) x → x = q.2 ∨ ∃ k, out k = (x, x)))
    (h3 : ∀ j, ¬Settled (m j) → Settled (out j) → j = i ∨ ∀ x, Has (m j) x → ∃ k, out k = (x, x)) :
    ∀ j, ¬Settled (m j) → Settled (run out queue j) → j = i ∨ ∀ x, Has (m j) x → ∃ k, run out queue k = (x, x) := by
  fun_induction run out queue with
  | case1 out => exact h3
  | case2 out k s rest hk ih => exact ih h1 (fun q hq => h2 q (List.mem_cons_of_mem _ hq)) h3
  | case3 out k s rest hk ih =>
    have stays : ∀ x, (∃ l, out l = (x, x)) → ∃ l, update out k (s, s) l = (x, x) := fun x ⟨l, hl⟩ => by
      have : l ≠ k := by rintro rfl; exact hk (by rw [hl])
      exact ⟨l, by rw [update_of_ne this, hl]⟩
    have new : ∃ l, update out k (s, s) l = (s, s) := ⟨k, update_self _ _ _⟩
    refine ih (fun j hj => ?_) (fun q hq => ?_) fun j hj hj' => ?_
    · have : j ≠ k := by rintro rfl; rw [update_self] at hj; exact hj rfl
      rw [update_of_ne this] at hj ⊢; exact h1 j hj
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨a, b⟩ := h2 q (List.mem_cons_of_mem _ hq)
        exact ⟨a, b.imp id fun b x hx => (b x hx).imp id (stays x)⟩
      · obtain ⟨j, t⟩ := q
        obtain ⟨a, b, rfl⟩ := mem_pushed.1 hq
        have : j ≠ k := by rintro rfl; rw [update_self] at a; exact a rfl
        rw [update_of_ne this] at a b ⊢
        rw [h1 j a] at b ⊢
        refine ⟨across_has b, .inr fun x hx => ?_⟩
        rcases has_two b hx with rfl | e
        · exact .inr new
        · exact .inl e
    · by_cases hjk : j = k
      · subst hjk
        obtain ⟨-, b⟩ := h2 (j, s) List.mem_cons_self
        refine b.imp id fun b x hx => ?_
        rcases b x hx with rfl | b
        · exact new
        · exact stays x b
      · rw [update_of_ne hjk] at hj'
        exact (h3 j hj hj').imp id fun b x hx => stays x (b x hx)

/-- **Every mark that hangs together with the loop is settled.** The mark `i` closes a loop when its two squares are joined by the others, here `m` with the
mark `i` taken out. -/
theorem settle_reaches {m : Fin n → V × V} (hm : Clean m) {i : Fin n} (hi : ¬Settled (m i)) (hloop : Joined (update m i ((m i).1, (m i).1)) (m i).1 (m i).2) {s : V}
    (hs : Has (m i) s) {x : V} (hx : Joined m s x) : (∃ k, settle m i s k = (x, x)) ∧ ∀ j, Has (m j) x → Settled (settle m i s j) := by
  have clean := settle_clean hm i s
  have start : settle m i s i = (s, s) := settle_first hi s
  have same : ∀ j, ¬Settled (settle m i s j) → settle m i s j = m j := by
    have : ∀ out queue, (∀ j, ¬Settled (out j) → out j = m j) → ∀ j, ¬Settled (run out queue j) → run out queue j = m j := by
      intro out queue h
      fun_induction run out queue with
      | case1 out => exact h
      | case2 out k s rest hk ih => exact ih h
      | case3 out k s rest hk ih =>
        refine ih fun j hj => ?_
        have : j ≠ k := by rintro rfl; rw [update_self] at hj; exact hj rfl
        rw [update_of_ne this] at hj ⊢; exact h j hj
    exact this m _ fun _ _ => rfl
  have fills : ∀ j, ¬Settled (m j) → Settled (settle m i s j) → j = i ∨ ∀ x, Has (m j) x → ∃ k, settle m i s k = (x, x) :=
    run_fills m i m _ (fun _ _ => rfl) (by simpa using hs) fun j h1 h2 => absurd h2 h1
  -- a mark at a taken square is settled
  have touch : ∀ x, (∃ k, settle m i s k = (x, x)) → ∀ j, Has (m j) x → Settled (settle m i s j) := by
    rintro x ⟨k, hk⟩ j hj
    by_contra h
    refine clean k j (by rw [hk]) h ?_
    rw [same j h, hk]; exact hj
  -- so the taken squares spread along every mark but the mark `i`
  have spread : ∀ x y, Joined (update m i ((m i).1, (m i).1)) x y → (∃ k, settle m i s k = (x, x)) → ∃ k, settle m i s k = (y, y) := by
    intro x y h
    induction h with
    | refl => exact id
    | tail _ h ih =>
      intro hx
      obtain ⟨j, h1, h2, rfl⟩ := h
      have hj : j ≠ i := by rintro rfl; rw [update_self] at h1; exact h1 rfl
      rw [update_of_ne hj] at h1 h2 ⊢
      exact ((fills j h1 (touch _ (ih hx) j h2)).resolve_left hj) _ (across_has h2)
  -- both squares of the mark `i` are taken
  have both : ∀ x, Has (m i) x → ∃ k, settle m i s k = (x, x) := by
    have hs' : ∃ k, settle m i s k = (s, s) := ⟨i, start⟩
    rcases hs with rfl | rfl <;> rintro x (rfl | rfl)
    · exact hs'
    · exact spread _ _ hloop hs'
    · exact spread _ _ (joined_symm hloop) hs'
    · exact hs'
  have all : ∃ k, settle m i s k = (x, x) := by
    induction hx with
    | refl => exact ⟨i, start⟩
    | tail _ h ih =>
      obtain ⟨j, h1, h2, rfl⟩ := h
      by_cases hj : j = i
      · subst hj; exact both _ (across_has h2)
      · exact ((fills j h1 (touch _ ih j h2)).resolve_left hj) _ (across_has h2)
  exact ⟨all, touch x all⟩

/-! ### From the empty board on -/

/-- What holds of every position of a game that waits for a move: no open mark touches a settled one, and for each free square there is a way to settle
everything that leaves it free. -/
structure Good (m : Fin n → V × V) : Prop where
  clean : Clean m
  some : ∃ f, Board m f
  room : ∀ r, Free m r → ∃ f, Board m f ∧ ∀ i, f i ≠ r

omit [DecidableEq V] in
/-- **No square ever has two settled marks.** -/
theorem never_two {m : Fin n → V × V} (h : Good m) {i j : Fin n} (hi : Settled (m i)) (hj : Settled (m j)) (e : (m i).1 = (m j).1) : i = j := by
  obtain ⟨f, hf⟩ := h.some
  have own : ∀ i, Settled (m i) → f i = (m i).1 := fun i h => (hf.own i).elim id fun e => e.trans (Eq.symm h)
  exact hf.apart (by rw [own i hi, own j hj, e])

omit [DecidableEq V] in
/-- **Once there are as many marks as squares every square is settled**, so the game is over after nine moves at the latest. -/
theorem all_settled [Fintype V] {m : Fin n → V × V} (h : Good m) (hn : Fintype.card V ≤ n) (s : V) : ∃ i, m i = (s, s) := by
  by_contra hs
  obtain ⟨f, hf, hf'⟩ := h.room s fun i hi => hs ⟨i, hi⟩
  have b : Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf.apart, le_antisymm (by simpa using Fintype.card_le_of_injective f hf.apart)
      (by simpa using hn)⟩
  obtain ⟨i, hi⟩ := b.2 s
  exact hf' i hi

omit [DecidableEq V] in
/-- The empty board. -/
theorem good_start (m : Fin 0 → V × V) : Good m where
  clean := fun k => k.elim0
  some := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  room := fun _ _ => ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩

/-- Two free squares that are not joined can be left free together. -/
theorem two_free {m : Fin n → V × V} (h : Good m) {b r : V} (hb : Free m b) (hr : Free m r) (hbr : ¬Joined m r b) :
    ∃ f, Board m f ∧ (∀ i, f i ≠ b) ∧ ∀ i, f i ≠ r := by
  classical
  obtain ⟨f, hf, hf'⟩ := h.room b hb
  obtain ⟨g, hg, hg'⟩ := h.room r hr
  have near : ∀ j x, Has (m j) x → Joined m x (m j).1 := fun j x hx => joined_ends m j hx (.inl rfl)
  refine ⟨fun j => if Joined m (m j).1 b then f j else g j, ⟨fun j => ?_, fun j k e => ?_⟩, fun j => ?_, fun j => ?_⟩
  · split_ifs
    exacts [hf.own j, hg.own j]
  · split_ifs at e with h1 h2 h2
    · exact hf.apart e
    · refine absurd ?_ h2
      exact (joined_symm (near k _ (hg.own k))).trans (e ▸ (near j _ (hf.own j)).trans h1)
    · refine absurd ?_ h1
      exact (joined_symm (near j _ (hg.own j))).trans (e ▸ (near k _ (hf.own k)).trans h2)
    · exact hg.apart e
  · beta_reduce; split_ifs with h1
    · exact hf' j
    · exact fun e => h1 (joined_symm (e ▸ near j _ (hg.own j)))
  · beta_reduce; split_ifs with h1
    · exact fun e => hbr (e ▸ (near j _ (hf.own j)).trans h1)
    · exact hg' j

/-- `place(position, a, b)`: the marks with one more. -/
abbrev place (m : Fin n → V × V) (a b : V) : Fin (n + 1) → V × V := Fin.snoc m (a, b)

omit [DecidableEq V] in
theorem board_place {m : Fin n → V × V} {f : Fin n → V} (hf : Board m f) {a b c : V} (hc : c = a ∨ c = b) (hfc : ∀ i, f i ≠ c) :
    Board (place m a b) (Fin.snoc f c : Fin (n + 1) → V) where
  own i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Has] using hc
    · simpa using hf.own j
  apart i j := by
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact fun e => absurd e.symm (hfc j)
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact fun e => absurd e (hfc i)
    · simp only [Fin.snoc_castSucc]; exact fun e => congrArg _ (hf.apart e)

omit [DecidableEq V] in
theorem free_place {m : Fin n → V × V} {a b r : V} (h : Free (place m a b) r) : Free m r := fun i => by simpa using h i.castSucc

omit [DecidableEq V] in
theorem clean_place {m : Fin n → V × V} (h : Clean m) {a b : V} (ha : Free m a) (hb : Free m b) (hab : a ≠ b) : Clean (place m a b) := by
  intro k j
  refine Fin.lastCases ?_ (fun k => ?_) k <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Fin.snoc_last]; exact fun h => absurd h hab
  · simp only [Fin.snoc_last]; exact fun h => absurd h hab
  · simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rintro h1 - (e | e)
    · exact ha k (Prod.ext e (h1 ▸ e))
    · exact hb k (Prod.ext e (h1 ▸ e))
  · simp only [Fin.snoc_castSucc]; exact h k j

/-- **A mark that closes no loop** leaves the position good. -/
theorem good_place {m : Fin n → V × V} (h : Good m) {a b : V} (ha : Free m a) (hb : Free m b) (hab : ¬Joined m a b) : Good (place m a b) := by
  have ne : a ≠ b := by rintro rfl; exact hab .refl
  have room : ∀ r, Free (place m a b) r → ∃ f, Board (place m a b) f ∧ ∀ i, f i ≠ r := by
    intro r hr
    have hr' := free_place hr
    have go : ∀ c, (c = a ∨ c = b) → Free m c → ¬Joined m r c → ∃ f, Board (place m a b) f ∧ ∀ i, f i ≠ r := fun c hc hfc hj => by
      obtain ⟨f, hf, h1, h2⟩ := two_free h hfc hr' hj
      refine ⟨_, board_place hf hc h1, fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
      · simp only [Fin.snoc_last]; rintro rfl; exact hj .refl
      · simp only [Fin.snoc_castSucc]; exact h2 j
    by_cases hra : Joined m r a
    · exact go b (.inr rfl) hb fun hrb => hab ((joined_symm hra).trans hrb)
    · exact go a (.inl rfl) ha hra
  refine ⟨clean_place h.clean ha hb ne, ?_, room⟩
  obtain ⟨f, hf, hf'⟩ := h.room a ha
  exact ⟨_, board_place hf (.inl rfl) hf'⟩

/-- **The last free square takes both halves**, and nothing is open then. -/
theorem good_last {m : Fin n → V × V} (h : Good m) {a : V} (ha : Free m a) (only : ∀ b, Free m b → b = a) : Good (place m a a) := by
  have shut : ∀ j, Settled (m j) := by
    intro j
    by_contra hj
    have fr : ∀ x, Has (m j) x → Free m x := fun x hx k hk => h.clean k j (by rw [hk]) hj (by rw [hk]; exact hx)
    exact hj ((only _ (fr _ (.inl rfl))).trans (only _ (fr _ (.inr rfl))).symm)
  obtain ⟨f, hf, hf'⟩ := h.room a ha
  refine ⟨fun k j _ hj => absurd ?_ hj, ⟨_, board_place hf (.inl rfl) hf'⟩, fun r hr => absurd (only r (free_place hr)) ?_⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simpa using shut j
  · rintro rfl; exact hr (Fin.last n) (by simp)

omit [DecidableEq V] in
/-- For each square of the last mark there is a board on which it is there, whether it closes a loop or not. -/
theorem board_choice {m : Fin n → V × V} (h : Good m) {a b s : V} (ha : Free m a) (hb : Free m b) (hs : s = a ∨ s = b) :
    ∃ f, Board (place m a b) f ∧ f (Fin.last n) = s := by
  obtain ⟨f, hf, hf'⟩ := h.room s (by rcases hs with rfl | rfl <;> assumption)
  exact ⟨_, board_place hf hs hf', by simp⟩

/-- **Settling the last mark in either of its squares** leaves a good position again. -/
theorem good_outcome {m : Fin n → V × V} (h : Good m) {a b s : V} (ha : Free m a) (hb : Free m b) (hab : a ≠ b) (hs : s = a ∨ s = b) :
    Good (settle (place m a b) (Fin.last n) s) := by
  classical
  obtain ⟨f, hf, rfl⟩ := board_choice h ha hb hs
  have fol := settle_follows hf (Fin.last n)
  have clean := settle_clean (clean_place h.clean ha hb hab) (Fin.last n) (f (Fin.last n))
  set out := settle (place m a b) (Fin.last n) (f (Fin.last n)) with hout
  have done : ∀ j, Settled (out j) → out j = (f j, f j) := fun j hj => (fol j).resolve_left fun h => h.1 hj
  have last : out (Fin.last n) = (f (Fin.last n), f (Fin.last n)) := settle_first (by simpa using hab) _
  refine ⟨clean, ⟨f, fun j => ?_, hf.apart⟩, fun r hr => ?_⟩
  · rcases fol j with ⟨-, e⟩ | e
    · rw [e]; exact hf.own j
    · rw [e]; exact .inl rfl
  · have hr' : Free m r := fun i hi => by
      refine hr i.castSucc ?_
      have : Settled (place m a b i.castSucc) := by simp [hi]
      rw [hout, settle, run_keeps _ _ _ this]; simpa using hi
    obtain ⟨g, hg, hg'⟩ := h.room r hr'
    have own : ∀ j : Fin n, ¬Settled (out j.castSucc) → Has (out j.castSucc) (g j) := fun j hj => by
      rcases fol j.castSucc with ⟨-, e⟩ | e
      · rw [e]; simpa using hg.own j
      · rw [e] at hj; exact absurd rfl hj
    refine ⟨fun i => if Settled (out i) then f i else (Fin.snoc g r : Fin (n + 1) → V) i, ⟨fun i => ?_, fun i j => ?_⟩, fun i => ?_⟩
    · split_ifs with hi
      · rw [done i hi]; exact .inl rfl
      · revert hi
        refine Fin.lastCases (fun hi => ?_) (fun i hi => ?_) i
        · rw [last] at hi; exact absurd rfl hi
        · simpa using own i hi
    · have cross : ∀ i : Fin (n + 1), Settled (out i) → ∀ j, ¬Settled (out j) → f i ≠ (Fin.snoc g r : Fin (n + 1) → V) j := by
        intro i hi j
        refine Fin.lastCases (fun hj => ?_) (fun j hj e => ?_) j
        · rw [last] at hj; exact absurd rfl hj
        · refine clean i j.castSucc hi hj ?_
          rw [done i hi]
          simp only [Fin.snoc_castSucc] at e
          rw [show ((f i, f i) : V × V).1 = g j from e]; exact own j hj
      split_ifs with hi hj hj
      · exact fun e => hf.apart e
      · exact fun e => absurd e (cross i hi j hj)
      · exact fun e => absurd e.symm (cross j hj i hi)
      · revert hi hj
        refine Fin.lastCases (fun hi => ?_) (fun i hi => ?_) i
        · rw [last] at hi; exact absurd rfl hi
        · refine Fin.lastCases (fun hj => ?_) (fun j hj => ?_) j
          · rw [last] at hj; exact absurd rfl hj
          · simp only [Fin.snoc_castSucc]; exact fun e => congrArg _ (hg.apart e)
    · beta_reduce; split_ifs with hi
      · exact fun e => hr i (by rw [done i hi, e])
      · revert hi
        refine Fin.lastCases (fun hi => ?_) (fun i hi => ?_) i
        · rw [last] at hi; exact absurd rfl hi
        · simpa using hg' i

/-- **A loop has exactly two outcomes.** Each choice can be carried through to the end, with no two marks in one square. The two boards differ, and any way to
settle all marks agrees with one of the two on every mark that this settles. -/
theorem outcomes_two {m : Fin n → V × V} (h : Good m) {a b : V} (ha : Free m a) (hb : Free m b) (hab : a ≠ b) :
    (∀ s, s = a ∨ s = b → Good (settle (place m a b) (Fin.last n) s) ∧ settle (place m a b) (Fin.last n) s (Fin.last n) = (s, s)) ∧
      ∀ f, Board (place m a b) f → ∃ s, (s = a ∨ s = b) ∧
        ∀ j, Settled (settle (place m a b) (Fin.last n) s j) → settle (place m a b) (Fin.last n) s j = (f j, f j) := by
  refine ⟨fun s hs => ⟨good_outcome h ha hb hab hs, settle_first (by simpa using hab) s⟩, fun f hf => ⟨f (Fin.last n), ?_, fun j hj => ?_⟩⟩
  · simpa [Has] using hf.own (Fin.last n)
  · exact (settle_follows hf (Fin.last n) j).resolve_left fun h => h.1 hj

/-- **When a loop is closed, everything that hangs together with it settles**: every mark that has a square joined to one of the last mark's. -/
theorem loop_settles {m : Fin n → V × V} (h : Good m) {a b s : V} (ha : Free m a) (hb : Free m b) (hab : a ≠ b) (hs : s = a ∨ s = b) (hloop : Joined m a b)
    {j : Fin n} {x : V} (hx : Has (m j) x) (hj : Joined m a x) : Settled (settle (place m a b) (Fin.last n) s j.castSucc) := by
  have lift : ∀ (p : V × V) {x y : V}, Joined m x y → Joined (Fin.snoc m p : Fin (n + 1) → V × V) x y := fun p x y => by
    intro h
    induction h with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨i, h1, h2, h3⟩ := h
      exact ih.tail ⟨i.castSucc, by simpa using ⟨h1, h2, h3⟩⟩
  have e : update (place m a b) (Fin.last n) ((place m a b (Fin.last n)).1, (place m a b (Fin.last n)).1) = Fin.snoc m (a, a) := by
    simp [Fin.update_snoc_last]
  have j1 : Joined (place m a b) s x := by
    rcases hs with rfl | rfl
    · exact lift _ hj
    · exact lift _ ((joined_symm hloop).trans hj)
  refine (settle_reaches (clean_place h.clean ha hb hab) (i := Fin.last n) (by simpa using hab) ?_ (by simpa [Has] using hs) j1).2 j.castSucc (by simpa using hx)
  rw [e]; simpa using lift (a, a) hloop

end QMKitChecks.Game
