/-
The search of quantum noughts and crosses against the rules: turning or flipping the board changes nothing that a position is worth, so one entry of its table
may stand for eight positions.
-/
import QMKitChecks.GamePlay
import QMKitChecks.GameSearch

/-!
# What a position is worth

`GameSearch.lean` proves the search right if positions with one number in the table are worth the same. Here the game itself is built from the rules, with
`path` and `settle` of `Game.lean`, and the points of `GamePlay.lean`, and that is shown of it.

* `turned_keeps` : each of the eight ways to turn and flip the board takes lines to lines.
* `points_turned`, `worth_turned` : a position and the same one turned, with the halves of any mark in either order, have the same points and are worth the
  same, with a player or with chance to settle loops.
* `game_fair` : so the game is one for which the search is right.
* `search_plays` : **the search finds what a position is worth by the rules**, from the empty board or any other, whatever its table has learned before.

The search has its own quicker ways to see whether a move closes a loop, with a label for each group of squares, and to settle one, by calling itself for each
mark that is pushed. That these do what `path` and `settle` do is not proved. The bridge compares what comes out, and a test does so for whole games.
-/

open Function

namespace QMKitChecks.GameWorth

open Game (Settled Has across path run settle pushed place Joined Next Free)
open GamePlay (LINES Full lastOn pointsStep)
open GameSearch (worth Fair Right search turned key)

abbrev V := Fin 9

variable {n : ℕ}

/-! ### The rules -/

/-- When crosses and noughts finished their first line, as `points_same` says that both `score` and the search find it. -/
def lines (m : Fin n → V × V) : Option ℕ × Option ℕ := LINES.foldl (pointsStep m) (none, none)

open scoped Classical in
/-- `#points`: the points of crosses less those of noughts, or none while the game goes on. -/
noncomputable def points (m : Fin n → V × V) : Option ℝ :=
  match lines m with
  | (some x, some o) => some (if x < o then 1 / 2 else -(1 / 2))
  | (some _, none) => some 1
  | (none, some _) => some (-1)
  | (none, none) => if ∀ s, ∃ i, m i = (s, s) then some 0 else none

/-- Whether a mark in `p` and `q` closes a loop. -/
def closes (m : Fin n → V × V) (p : V × V) : Bool := (path m (n + 1) p.1 p.2 []).isSome

/-- All pairs of two free squares, each once. -/
def pairs (m : Fin n → V × V) : List (V × V) := ((List.finRange 9).flatMap fun p => (List.finRange 9).map fun q => (p, q)).filter fun p => p.1 < p.2 ∧ (∀ i,
    m i ≠ (p.1, p.1)) ∧ ∀ i, m i ≠ (p.2, p.2)

/-- The free squares, `free`. -/
def free (m : Fin n → V × V) : List V := (List.finRange 9).filter fun s => ∀ i, m i ≠ (s, s)

/-- The moves of `#turn` in its order: the last free square twice if there is only one, and otherwise first the pairs that close a loop, then the others. -/
def moves (m : Fin n → V × V) : List (V × V) := match free m with
  | [s] => [(s, s)]
  | _ => (pairs m).filter (closes m) ++ (pairs m).filter fun p => !closes m p

/-- What a settled loop leads to: the points if the game is over, and else the next turn. -/
noncomputable def onward (next : (m : Fin n → V × V) → GameSearch.Tree ℕ) (m : Fin n → V × V) : GameSearch.Tree ℕ := match points m with
  | some v => .over v
  | none => next m

/-- The game from a position on in which nothing waits to settle. `left` counts the moves that there still can be. -/
noncomputable def tree (chance : Bool) : (left : ℕ) → {n : ℕ} → (Fin n → V × V) → GameSearch.Tree ℕ
  | 0, _, _ => .over 0
  | left + 1, n, m => .turn (n % 2 = 0) (key (List.ofFn m)) (moves m).length fun i =>
      let (p, q) := (moves m)[i]
      if p = q then .over ((points (place m p q)).getD 0)
      else if closes m (p, q) then
        let one := fun s => onward (fun m => tree chance left m) (settle (place m p q) (Fin.last n) s)
        if chance then .toss (one p) (one q) else .loop ((n + 1) % 2 = 0) (one p) (one q)
      else tree chance left (place m p q)

/-! ### The same board, turned -/

/-- `m'` is `m` with every square moved by `σ`, the halves of a mark in either order. -/
def Same (σ : V ≃ V) (m m' : Fin n → V × V) : Prop := ∀ i, m' i = (σ (m i).1, σ (m i).2) ∨ m' i = (σ (m i).2, σ (m i).1)

/-- `σ` takes each line to a line, and there is no line that it takes none to. -/
def Keeps (σ : V ≃ V) : Prop := (∀ l ∈ LINES, ∃ l' ∈ LINES, ∀ y, σ y ∈ l' ↔ y ∈ l) ∧ ∀ l' ∈ LINES, ∃ l ∈ LINES, ∀ y, σ y ∈ l' ↔ y ∈ l

/-- One of the eight ways, as a map that can be undone. -/
noncomputable def way (s : Fin 8) : V ≃ V := Equiv.ofBijective (turned s) (Finite.injective_iff_bijective.1 (GameSearch.turned_injective s))

/-- **Each turn and each flip takes lines to lines.** -/
theorem turned_keeps (s : Fin 8) : Keeps (way s) := by
  have : ∀ s, (∀ l ∈ LINES, ∃ l' ∈ LINES, ∀ y, turned s y ∈ l' ↔ y ∈ l) ∧ ∀ l' ∈ LINES, ∃ l ∈ LINES, ∀ y, turned s y ∈ l' ↔ y ∈ l := by decide
  exact this s

theorem keeps_back {σ : V ≃ V} (h : Keeps σ) : Keeps σ.symm := by
  constructor
  · intro l hl
    obtain ⟨k, hk, e⟩ := h.2 l hl
    exact ⟨k, hk, fun y => by rw [← e, σ.apply_symm_apply]⟩
  · intro l hl
    obtain ⟨k, hk, e⟩ := h.1 l hl
    exact ⟨k, hk, fun y => by rw [← e, σ.apply_symm_apply]⟩

theorem keeps_both {σ τ : V ≃ V} (h : Keeps σ) (k : Keeps τ) : Keeps (σ.trans τ) := by
  constructor
  · intro l hl
    obtain ⟨a, ha, e⟩ := h.1 l hl
    obtain ⟨b, hb, e'⟩ := k.1 a ha
    exact ⟨b, hb, fun y => by rw [Equiv.trans_apply, e', e]⟩
  · intro l hl
    obtain ⟨a, ha, e⟩ := k.2 l hl
    obtain ⟨b, hb, e'⟩ := h.2 a ha
    exact ⟨b, hb, fun y => by rw [Equiv.trans_apply, e, e']⟩

section same
variable {σ : V ≃ V} {m m' : Fin n → V × V} (h : Same σ m m')
include h

theorem same_settled (i : Fin n) : Settled (m' i) ↔ Settled (m i) := by
  rcases h i with e | e <;> simp only [e, Settled, σ.injective.eq_iff]
  exact eq_comm

theorem same_at (i : Fin n) (s : V) : m' i = (σ s, σ s) ↔ m i = (s, s) := by
  rcases h i with e | e <;> rw [e] <;> simp only [σ.injective.eq_iff, Prod.ext_iff]
  exact and_comm

theorem same_has (i : Fin n) (x : V) : Has (m' i) (σ x) ↔ Has (m i) x := by
  rcases h i with e | e <;> simp only [e, Has, σ.injective.eq_iff]
  exact or_comm

theorem same_across (i : Fin n) {x : V} (hx : Has (m i) x) (hi : ¬Settled (m i)) : across (m' i) (σ x) = σ (across (m i) x) := by
  have hi' : (m i).1 ≠ (m i).2 := hi
  rcases h i with e | e <;> rcases hx with rfl | rfl <;> simp [e, across, σ.injective.eq_iff, hi', hi'.symm]

theorem same_joined {a b : V} (hab : Joined m a b) : Joined m' (σ a) (σ b) := by
  induction hab with
  | refl => exact .refl
  | tail _ hn ih =>
    obtain ⟨i, h1, h2, rfl⟩ := hn
    exact ih.tail ⟨i, (same_settled h i).not.2 h1, (same_has h i _).2 h2, same_across h i h2 h1⟩

omit h in
theorem same_back (h : Same σ m m') : Same σ.symm m' m := fun i => by
  rcases h i with e | e <;> rw [e] <;> simp

theorem same_closes (p q : V) : closes m' (σ p, σ q) = closes m (p, q) := by
  have a := Game.path_iff m p q
  have b := Game.path_iff m' (σ p) (σ q)
  have c : Joined m p q ↔ Joined m' (σ p) (σ q) := ⟨same_joined h, fun g => by simpa using same_joined (same_back h) g⟩
  rw [Bool.eq_iff_iff, closes, closes]; exact b.trans (c.symm.trans a.symm)

theorem same_place {p q : V} : Same σ (place m p q) (place m' (σ p) (σ q)) ∧ Same σ (place m p q) (place m' (σ q) (σ p)) := by
  constructor <;> intro i <;> refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simpa using h i
  · simp
  · simpa using h i

theorem same_update (k : Fin n) (s : V) : Same σ (update m k (s, s)) (update m' k (σ s, σ s)) := fun i => by
  by_cases hi : i = k
  · subst hi; simp
  · simp only [update_of_ne hi]; exact h i

theorem same_pushed (s : V) : pushed m' (σ s) = (pushed m s).map fun q => (q.1, σ q.2) := by
  rw [pushed, pushed, List.map_filterMap]
  refine List.filterMap_congr fun j _ => ?_
  have s1 := same_settled h j
  rcases h j with e | e
  · simp only [e, σ.injective.eq_iff, ne_eq]
    by_cases c : ¬(m j).1 = (m j).2 ∧ ((m j).1 = s ∨ (m j).2 = s)
    · rw [ite_eq_left c, ite_eq_left c]; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]; split_ifs <;> rfl
    · rw [ite_eq_right c, ite_eq_right c]; rfl
  · simp only [e, σ.injective.eq_iff, ne_eq]
    by_cases c : ¬(m j).1 = (m j).2 ∧ ((m j).1 = s ∨ (m j).2 = s)
    · have c' : ¬(m j).2 = (m j).1 ∧ ((m j).2 = s ∨ (m j).1 = s) := ⟨fun x => c.1 x.symm, c.2.symm⟩
      rw [ite_eq_left c, ite_eq_left c']; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      rcases c.2 with x | x
      · have : ¬(m j).2 = s := fun y => c.1 (x.trans y.symm)
        rw [ite_eq_right this, ite_eq_left x]
      · have : ¬(m j).1 = s := fun y => c.1 (y.trans x.symm)
        rw [ite_eq_left x, ite_eq_right this]
    · have c' : ¬(¬(m j).2 = (m j).1 ∧ ((m j).2 = s ∨ (m j).1 = s)) := fun x => c ⟨fun y => x.1 y.symm, x.2.symm⟩
      rw [ite_eq_right c, ite_eq_right c']; rfl

omit h in
theorem same_run (σ : V ≃ V) (out : Fin n → V × V) (queue : List (Fin n × V)) (out' : Fin n → V × V) (h : Same σ out out') :
    Same σ (run out queue) (run out' (queue.map fun q => (q.1, σ q.2))) := by
  fun_induction run out queue generalizing out' with
  | case1 out => rw [List.map_nil, run]; exact h
  | case2 out k s rest hk ih =>
    have hk' : (out' k).1 = (out' k).2 := (same_settled h k).2 hk
    rw [List.map_cons, run, dite_eq_left hk']; exact ih out' h
  | case3 out k s rest hk ih =>
    have hk' : ¬(out' k).1 = (out' k).2 := (same_settled h k).not.2 hk
    rw [List.map_cons, run, dite_eq_right hk']
    have h' := same_update h k s
    have := ih _ h'
    rwa [List.map_append, ← same_pushed h' s] at this

theorem same_settle (i : Fin n) (s : V) : Same σ (settle m i s) (settle m' i (σ s)) := same_run σ m [(i, s)] m' h

theorem same_full {l l' : List V} (hl : ∀ y, σ y ∈ l' ↔ y ∈ l) (who : ℕ) : Full m' who l' ↔ Full m who l := by
  constructor
  · intro f y hy
    obtain ⟨i, h1, h2⟩ := f (σ y) ((hl y).2 hy)
    exact ⟨i, h1, (same_at h i y).1 h2⟩
  · intro f x hx
    obtain ⟨y, rfl⟩ := σ.surjective x
    obtain ⟨i, h1, h2⟩ := f y ((hl y).1 hx)
    exact ⟨i, h1, (same_at h i y).2 h2⟩

theorem same_last {l l' : List V} (hl : ∀ y, σ y ∈ l' ↔ y ∈ l) (who : ℕ) : lastOn m' who l' = lastOn m who l := by
  rw [lastOn, lastOn]
  congr 1
  funext last i
  have : ((i : ℕ) % 2 = who ∧ (m' i).1 = (m' i).2 ∧ (m' i).1 ∈ l') ↔ ((i : ℕ) % 2 = who ∧ (m i).1 = (m i).2 ∧ (m i).1 ∈ l) := by
    have s1 : (m' i).1 = (m' i).2 ↔ (m i).1 = (m i).2 := same_settled h i
    rw [s1]
    refine and_congr_right fun _ => and_congr_right fun g => ?_
    rcases h i with e | e <;> rw [e] <;> simp only [hl]
    rw [g]
  by_cases c : (i : ℕ) % 2 = who ∧ (m i).1 = (m i).2 ∧ (m i).1 ∈ l
  · rw [ite_eq_left c, ite_eq_left (this.2 c)]
  · rw [ite_eq_right c, ite_eq_right (fun x => c (this.1 x))]

end same

/-- What a loop that keeps the least of some numbers ends with: `f` says which lines have a number. -/
theorem least_fold {ι : Type*} (f : ι → Option ℕ) (l : List ι) (b : Option ℕ) (k : ℕ) :
    (∃ x ∈ l.foldl (fun b i => match f i with | none => b | some v => some (b.elim v (min · v))) b, x ≤ k) ↔ (∃ x ∈ b, x ≤ k) ∨ ∃ i ∈ l, ∃ x ∈ f i, x ≤ k := by
  induction l generalizing b with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    have : (∃ x ∈ (match f i with | none => b | some v => some (b.elim v (min · v))), x ≤ k) ↔ (∃ x ∈ b, x ≤ k) ∨ ∃ x ∈ f i, x ≤ k := by
      cases hf : f i with
      | none => simp
      | some v =>
        cases b with
        | none => simp
        | some b => simp
    rw [this]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem least_ext {a b : Option ℕ} (h : ∀ k, (∃ x ∈ a, x ≤ k) ↔ ∃ x ∈ b, x ≤ k) : a = b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some b => have := (h b).2 ⟨b, rfl, le_rfl⟩; simp at this
  | some a => cases b with
    | none => have := (h a).1 ⟨a, rfl, le_rfl⟩; simp at this
    | some b =>
      have h1 := (h a).1 ⟨a, rfl, le_rfl⟩
      have h2 := (h b).2 ⟨b, rfl, le_rfl⟩
      simp at h1 h2; rw [le_antisymm h2 h1]

/-- The number of a line for each player, if it is theirs. -/
def ofCross (m : Fin n → V × V) (l : List V) : Option ℕ := if Full m 0 l then some (lastOn m 0 l) else none
def ofNought (m : Fin n → V × V) (l : List V) : Option ℕ := if Full m 0 l then none else if Full m 1 l then some (lastOn m 1 l) else none

theorem lines_eq (m : Fin n → V × V) (ls : List (List V)) (b : Option ℕ × Option ℕ) : ls.foldl (pointsStep m) b
    = (ls.foldl (fun b i => match ofCross m i with | none => b | some v => some (b.elim v (min · v))) b.1,
        ls.foldl (fun b i => match ofNought m i with | none => b | some v => some (b.elim v (min · v))) b.2) := by
  induction ls generalizing b with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldl_cons, ih, List.foldl_cons, List.foldl_cons, pointsStep]
    by_cases h0 : Full m 0 l
    · simp [ofCross, ofNought, h0]
    · by_cases h1 : Full m 1 l <;> simp [ofCross, ofNought, h0, h1]

/-- **The points do not change** when the board is turned. -/
theorem points_turned {σ : V ≃ V} (hσ : Keeps σ) {m m' : Fin n → V × V} (h : Same σ m m') : points m' = points m := by
  have cross : ∀ l l', (∀ y, σ y ∈ l' ↔ y ∈ l) → ofCross m' l' = ofCross m l ∧ ofNought m' l' = ofNought m l := fun l l' hl => by
    simp only [ofCross, ofNought, same_full h hl, same_last h hl, and_self]
  have e : lines m' = lines m := by
    rw [lines, lines, lines_eq, lines_eq]
    refine Prod.ext ?_ ?_ <;> refine least_ext fun k => ?_ <;> simp only [least_fold] <;> refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨l', hl', x, hx⟩
      obtain ⟨l, hl, e⟩ := hσ.2 l' hl'
      exact ⟨l, hl, x, by rwa [← (cross l l' e).1]⟩
    · rintro ⟨l, hl, x, hx⟩
      obtain ⟨l', hl', e⟩ := hσ.1 l hl
      exact ⟨l', hl', x, by rwa [(cross l l' e).1]⟩
    · rintro ⟨l', hl', x, hx⟩
      obtain ⟨l, hl, e⟩ := hσ.2 l' hl'
      exact ⟨l, hl, x, by rwa [← (cross l l' e).2]⟩
    · rintro ⟨l, hl, x, hx⟩
      obtain ⟨l', hl', e⟩ := hσ.1 l hl
      exact ⟨l', hl', x, by rwa [(cross l l' e).2]⟩
  have full : (∀ s, ∃ i, m' i = (s, s)) ↔ ∀ s, ∃ i, m i = (s, s) := by
    constructor
    · intro f s; obtain ⟨i, hi⟩ := f (σ s); exact ⟨i, (same_at h i s).1 hi⟩
    · intro f s; obtain ⟨t, rfl⟩ := σ.surjective s; obtain ⟨i, hi⟩ := f t; exact ⟨i, (same_at h i t).2 hi⟩
  rw [points, points, e]
  simp only [full]

/-! ### Every move of the one is a move of the other -/

theorem mem_pairs {m : Fin n → V × V} {p : V × V} : p ∈ pairs m ↔ p.1 < p.2 ∧ Free m p.1 ∧ Free m p.2 := by
  simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq, Free]
  exact and_iff_right ⟨p.1, p.2, rfl⟩

theorem mem_free {m : Fin n → V × V} {s : V} : s ∈ free m ↔ Free m s := by simp [free, Free]

theorem free_once (m : Fin n → V × V) : (free m).Nodup := (List.nodup_finRange 9).filter _

/-- The moves: the last free square twice if it is the only one, and any two free squares, the smaller first, if there are more. -/
theorem mem_moves {m : Fin n → V × V} {p : V × V} : p ∈ moves m ↔ (∃ s, free m = [s] ∧ p = (s, s)) ∨ ((∀ s, free m ≠ [s]) ∧ p.1 < p.2 ∧ Free m p.1 ∧
    Free m p.2) := by
  rw [moves]
  split
  · rename_i s e
    simp only [List.mem_singleton, e, List.cons.injEq, and_true]
    constructor
    · exact fun hp => .inl ⟨s, rfl, hp⟩
    · rintro (⟨t, rfl, hp⟩ | ⟨g, -⟩)
      · exact hp
      · exact absurd rfl (g s)
  · rename_i g
    have g' : ∀ s, free m ≠ [s] := g
    rw [List.mem_append, List.mem_filter, List.mem_filter, ← and_or_left]
    have : (closes m p = true ∨ (!closes m p) = true) := by cases closes m p <;> simp
    simp only [this, and_true, mem_pairs]
    constructor
    · exact fun hp => .inr ⟨g', hp⟩
    · rintro (⟨s, e, -⟩ | ⟨-, hp⟩)
      · exact absurd e (g' s)
      · exact hp

/-- While a square is free there is a move. -/
theorem some_move {m : Fin n → V × V} (h : ∃ s, Free m s) : moves m ≠ [] := by
  obtain ⟨s, hs⟩ := h
  have hs' := mem_free.2 hs
  by_cases g : ∃ t, free m = [t]
  · obtain ⟨t, e⟩ := g
    exact List.ne_nil_of_mem (mem_moves.2 (.inl ⟨t, e, rfl⟩))
  · have g' : ∀ t, free m ≠ [t] := fun t e => g ⟨t, e⟩
    obtain ⟨t, ht, hts⟩ : ∃ t ∈ free m, t ≠ s := by
      by_contra c
      push Not at c
      refine g' s ?_
      have once := free_once m
      match hf : free m with
      | [] => rw [hf] at hs'; simp at hs'
      | [x] => rw [c x (by simp [hf])]
      | x :: y :: rest =>
        rw [hf] at once
        have := c x (by simp [hf]); have := c y (by simp [hf])
        subst_vars; simp at once
    rcases lt_or_gt_of_ne hts with l | l
    · exact List.ne_nil_of_mem (mem_moves.2 (.inr ⟨g', l, mem_free.1 ht, hs⟩) : (t, s) ∈ moves m)
    · exact List.ne_nil_of_mem (mem_moves.2 (.inr ⟨g', l, hs, mem_free.1 ht⟩) : (s, t) ∈ moves m)

theorem same_free {σ : V ≃ V} {m m' : Fin n → V × V} (h : Same σ m m') (s : V) : Free m' (σ s) ↔ Free m s := forall_congr' fun i => (same_at h i s).not

theorem same_only {σ : V ≃ V} {m m' : Fin n → V × V} (h : Same σ m m') {s : V} (e : free m = [s]) : free m' = [σ s] := by
  have only : ∀ x, x ∈ free m' ↔ x = σ s := fun x => by
    obtain ⟨y, rfl⟩ := σ.surjective x
    rw [mem_free, same_free h, ← mem_free, e, List.mem_singleton, σ.injective.eq_iff]
  have once := free_once m'
  match hf : free m' with
  | [] => have := (only (σ s)).2 rfl; rw [hf] at this; simp at this
  | [x] => rw [(only x).1 (by simp [hf])]
  | x :: y :: rest =>
    rw [hf] at once
    have := (only x).1 (by simp [hf]); have := (only y).1 (by simp [hf])
    subst_vars; simp at once

theorem same_moves {σ : V ≃ V} {m m' : Fin n → V × V} (h : Same σ m m') {p : V × V} (hp : p ∈ moves m) :
    ∃ p' ∈ moves m', p' = (σ p.1, σ p.2) ∨ p' = (σ p.2, σ p.1) := by
  rcases mem_moves.1 hp with ⟨s, e, rfl⟩ | ⟨g, l, f1, f2⟩
  · exact ⟨_, mem_moves.2 (.inl ⟨σ s, same_only h e, rfl⟩), .inl rfl⟩
  · have g' : ∀ s, free m' ≠ [s] := fun s e => g _ (same_only (same_back h) e)
    rcases lt_or_gt_of_ne (σ.injective.ne l.ne) with k | k
    · exact ⟨(σ p.1, σ p.2), mem_moves.2 (.inr ⟨g', k, (same_free h _).2 f1, (same_free h _).2 f2⟩), .inl rfl⟩
    · exact ⟨(σ p.2, σ p.1), mem_moves.2 (.inr ⟨g', k, (same_free h _).2 f2, (same_free h _).2 f1⟩), .inr rfl⟩

/-- A loop that keeps the best of some values gives the same for two lists with the same values. -/
theorem best_same {a b : ℕ} (f : Fin a → ℝ) (g : Fin b → ℝ) (h1 : ∀ i, ∃ j, f i = g j) (h2 : ∀ j, ∃ i, f i = g j) (c : ℝ) :
    (List.finRange a).foldl (fun v i => max v (f i)) c = (List.finRange b).foldl (fun v i => max v (g i)) c ∧
      (List.finRange a).foldl (fun v i => min v (f i)) c = (List.finRange b).foldl (fun v i => min v (g i)) c := by
  have up : ∀ {ι : Type} (f : ι → ℝ) (l : List ι) (c x : ℝ), l.foldl (fun v i => max v (f i)) c ≤ x ↔ c ≤ x ∧ ∀ i ∈ l, f i ≤ x := by
    intro ι f l
    induction l with
    | nil => simp
    | cons i l ih => intro c x; rw [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons, and_assoc]
  have down : ∀ {ι : Type} (f : ι → ℝ) (l : List ι) (c x : ℝ), x ≤ l.foldl (fun v i => min v (f i)) c ↔ x ≤ c ∧ ∀ i ∈ l, x ≤ f i := by
    intro ι f l
    induction l with
    | nil => simp
    | cons i l ih => intro c x; rw [List.foldl_cons, ih, le_min_iff, List.forall_mem_cons, and_assoc]
  constructor
  · refine eq_of_forall_ge_iff fun x => ?_
    rw [up, up]
    refine and_congr_right fun _ => ⟨fun h j _ => ?_, fun h i _ => ?_⟩
    · obtain ⟨i, e⟩ := h2 j; rw [← e]; exact h i (List.mem_finRange i)
    · obtain ⟨j, e⟩ := h1 i; rw [e]; exact h j (List.mem_finRange j)
  · refine eq_of_forall_le_iff fun x => ?_
    rw [down, down]
    refine and_congr_right fun _ => ⟨fun h j _ => ?_, fun h i _ => ?_⟩
    · obtain ⟨i, e⟩ := h2 j; rw [← e]; exact h i (List.mem_finRange i)
    · obtain ⟨j, e⟩ := h1 i; rw [e]; exact h j (List.mem_finRange j)

/-- What one move leads to, as in `tree`. -/
noncomputable def put (chance : Bool) (left : ℕ) (m : Fin n → V × V) (p : V × V) : GameSearch.Tree ℕ :=
  if p.1 = p.2 then .over ((points (place m p.1 p.2)).getD 0)
  else if closes m p then
    if chance then .toss (onward (fun m => tree chance left m) (settle (place m p.1 p.2) (Fin.last n) p.1)) (onward (fun m => tree chance left m)
        (settle (place m p.1 p.2) (Fin.last n) p.2))
    else .loop ((n + 1) % 2 = 0) (onward (fun m => tree chance left m) (settle (place m p.1 p.2) (Fin.last n) p.1))
      (onward (fun m => tree chance left m) (settle (place m p.1 p.2) (Fin.last n) p.2))
  else tree chance left (place m p.1 p.2)

theorem tree_succ (chance : Bool) (left : ℕ) (m : Fin n → V × V) :
    tree chance (left + 1) m = .turn (n % 2 = 0) (key (List.ofFn m)) (moves m).length fun i => put chance left m (moves m)[i] := by
  rw [tree]; congr 1

theorem worth_turn {K : Type*} (crosses : Bool) (k k' : K) {a b : ℕ} (f : Fin a → GameSearch.Tree K) (g : Fin b → GameSearch.Tree K) (h1 : ∀ i, ∃ j,
    worth (f i) = worth (g j)) (h2 : ∀ j, ∃ i, worth (f i) = worth (g j)) :
    worth (.turn crosses k a f) = worth (.turn crosses k' b g) := by
  cases crosses
  · rw [worth, worth]; exact (best_same _ _ h1 h2 1).2
  · rw [worth, worth]; exact (best_same _ _ h1 h2 (-1)).1

/-- **A position is worth the same however the board is turned** or flipped, and whichever half of a mark is written first. -/
theorem worth_turned (chance : Bool) {σ : V ≃ V} (hσ : Keeps σ) (left : ℕ) {m m' : Fin n → V × V} (h : Same σ m m') : worth (tree chance left m') =
    worth (tree chance left m) := by
  induction left generalizing n with
  | zero => rfl
  | succ left ih =>
    have goes : ∀ {m m' : Fin (n + 1) → V × V}, Same σ m m' → worth (onward (fun m => tree chance left m) m') =
        worth (onward (fun m => tree chance left m) m) := fun {m m'} g => by
      rw [onward, onward, points_turned hσ g]
      cases points m with
      | none => exact ih g
      | some v => rfl
    have one : ∀ p p' : V × V, p' = (σ p.1, σ p.2) ∨ p' = (σ p.2, σ p.1) → worth (put chance left m' p') = worth (put chance left m p) := by
      rintro ⟨p, q⟩ p' hp
      have pq : p'.1 = p'.2 ↔ p = q := by rcases hp with rfl | rfl <;> simp [σ.injective.eq_iff, eq_comm]
      have pl : Same σ (place m p q) (place m' p'.1 p'.2) := by rcases hp with rfl | rfl; exacts [(same_place h).1, (same_place h).2]
      have cl : closes m' p' = closes m (p, q) := by
        rcases hp with rfl | rfl
        · exact same_closes h p q
        · rw [same_closes h q p, Bool.eq_iff_iff, closes, closes]
          exact (Game.path_iff m q p).trans (⟨Game.joined_symm, Game.joined_symm⟩ : Joined m q p ↔ Joined m p q) |>.trans (Game.path_iff m p q).symm
      have se := fun s => goes (same_settle pl (Fin.last n) s)
      rw [put, put]
      by_cases c1 : p = q
      · rw [ite_eq_left c1, ite_eq_left (pq.2 c1), worth, worth, points_turned hσ pl]
      · rw [ite_eq_right c1, ite_eq_right (fun x => c1 (pq.1 x)), cl]
        cases closes m (p, q)
        · simpa using ih pl
        · simp only [ite_true]
          rcases hp with rfl | rfl
          · cases chance
            · simp only [Bool.false_eq_true, ite_false]
              cases decide ((n + 1) % 2 = 0) <;> rw [worth, worth, se, se]
            · simp only [ite_true]; rw [worth, worth, se, se]
          · cases chance
            · simp only [Bool.false_eq_true, ite_false]
              cases decide ((n + 1) % 2 = 0) <;> rw [worth, worth, se, se]
              · exact min_comm _ _
              · exact max_comm _ _
            · simp only [ite_true]; rw [worth, worth, se, se, add_comm]
    rw [tree_succ, tree_succ]
    refine worth_turn _ _ _ _ _ (fun i => ?_) fun j => ?_
    · obtain ⟨p, hp, e⟩ := same_moves (same_back h) (List.getElem_mem i.isLt)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      refine ⟨⟨j, hj⟩, one _ _ ?_⟩
      rcases e with e | e
      · exact .inl (by simp only [Fin.getElem_fin]; rw [e]; simp)
      · exact .inr (by simp only [Fin.getElem_fin]; rw [e]; simp)
    · obtain ⟨p, hp, e⟩ := same_moves h (List.getElem_mem j.isLt)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ⟨⟨i, hi⟩, one _ _ e⟩

/-! ### The search -/

/-- Two boards with one number are the same board, turned. -/
theorem key_turned {m m' : Fin n → V × V} (h : key (List.ofFn m) = key (List.ofFn m')) : ∃ σ, Keeps σ ∧ Same σ m m' := by
  obtain ⟨s, t, f⟩ := GameSearch.key_same _ _ h
  refine ⟨(way s).trans (way t).symm, keeps_both (turned_keeps s) (keeps_back (turned_keeps t)), fun i => ?_⟩
  have := (List.forall₂_iff_get.1 f).2 i (by simp) (by simp)
  simp only [List.get_ofFn, Fin.cast_mk, Fin.eta] at this
  have back : ∀ {x y : V}, turned s x = turned t y → y = ((way s).trans (way t).symm) x := fun {x y} e => by
    rw [Equiv.trans_apply, Equiv.eq_symm_apply]; exact e.symm
  rcases this with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl (Prod.ext (back a) (back b))
  · exact .inr (Prod.ext (back b) (back a))

theorem key_count {a b : ℕ} {m : Fin a → V × V} {m' : Fin b → V × V} (h : key (List.ofFn m) = key (List.ofFn m')) : a = b := by
  obtain ⟨s, t, f⟩ := GameSearch.key_same _ _ h
  simpa using f.length_eq

open scoped Classical in
/-- What a number in the table is worth: that of any position with this number. After `n` of at most nine moves there are `9 - n` left. -/
noncomputable def told (chance : Bool) (k : ℕ) : ℝ := if h : ∃ (n : ℕ) (m : Fin n → V × V), key (List.ofFn m) =
    k then worth (tree chance (9 - h.choose) h.choose_spec.choose) else 0

theorem told_eq (chance : Bool) (m : Fin n → V × V) : worth (tree chance (9 - n) m) = told chance (key (List.ofFn m)) := by
  have h : ∃ (n' : ℕ) (m' : Fin n' → V × V), key (List.ofFn m') = key (List.ofFn m) := ⟨n, m, rfl⟩
  rw [told, dite_eq_left h]
  have any : ∀ (n' : ℕ) (m' : Fin n' → V × V), key (List.ofFn m') = key (List.ofFn m) → worth (tree chance (9 - n) m) = worth (tree chance (9 - n') m') := by
    intro n' m' e
    obtain rfl := key_count e
    obtain ⟨σ, hσ, s⟩ := key_turned e
    exact worth_turned chance hσ _ s
  exact any _ _ h.choose_spec.choose_spec

theorem points_range {m : Fin n → V × V} {v : ℝ} (h : points m = some v) : -1 ≤ v ∧ v ≤ 1 := by
  rw [points] at h
  split at h <;> try split_ifs at h
  all_goals obtain rfl := Option.some.inj h; constructor <;> norm_num

/-- Once there are no points yet, a square is free. -/
theorem points_free {m : Fin n → V × V} (h : points m = none) : ∃ s, Free m s := by
  rw [points] at h
  split at h <;> try split_ifs at h with c
  all_goals try (simp at h; done)
  push Not at c
  exact c

/-- **The game is one that the search can trust its table with.** -/
theorem game_fair (chance : Bool) (left : ℕ) (hn : n + left = 9) (m : Fin n → V × V) (hm : ∃ s, Free m s) : Fair (told chance) (tree chance left m) := by
  induction left generalizing n with
  | zero => rw [tree]; exact ⟨by norm_num, by norm_num⟩
  | succ left ih =>
    have hl : 9 - n = left + 1 := by omega
    have goes : ∀ m : Fin (n + 1) → V × V, Fair (told chance) (onward (fun m => tree chance left m) m) := fun m => by
      rw [onward]
      cases h : points m with
      | none => exact ih (by omega) m (points_free h)
      | some v => exact points_range h
    have w := told_eq chance m
    rw [hl, tree_succ] at w
    rw [tree_succ]
    refine ⟨List.length_pos_iff.2 (some_move hm), w, fun i => ?_⟩
    change Fair _ (put chance left m (moves m)[i])
    generalize (moves m)[i] = p
    rw [put]
    split_ifs with c1 c2 c3
    · cases h : points (place m p.1 p.2) with
      | none => exact ⟨by simp, by simp⟩
      | some v => exact points_range h
    · exact ⟨goes _, goes _⟩
    · exact ⟨goes _, goes _⟩
    · refine ih (by omega) _ ?_
      obtain ⟨s, hs⟩ := hm
      by_cases hs' : s = p.1 ∧ s = p.2
      · exact absurd (hs'.1.symm.trans hs'.2) c1
      · refine ⟨s, fun k => Fin.lastCases ?_ (fun k => ?_) k⟩
        · simp only [Fin.snoc_last, ne_eq, Prod.ext_iff]; exact fun x => hs' ⟨x.1.symm, x.2.symm⟩
        · simpa using hs k

/-- Nothing is worth more than a win, for any marks at all. -/
theorem tree_range (chance : Bool) (left : ℕ) (m : Fin n → V × V) : -1 ≤ worth (tree chance left m) ∧ worth (tree chance left m) ≤ 1 := by
  induction left generalizing n with
  | zero => rw [tree, worth]; constructor <;> norm_num
  | succ left ih =>
    have goes : ∀ m : Fin (n + 1) → V × V, -1 ≤ worth (onward (fun m => tree chance left m) m) ∧ worth (onward (fun m => tree chance left m) m) ≤ 1 := fun m => by
      rw [onward]
      cases h : points m with
      | none => exact ih m
      | some v => exact points_range h
    have each : ∀ p, -1 ≤ worth (put chance left m p) ∧ worth (put chance left m p) ≤ 1 := fun p => by
      rw [put]
      have a := goes (settle (place m p.1 p.2) (Fin.last n) p.1)
      have b := goes (settle (place m p.1 p.2) (Fin.last n) p.2)
      split_ifs with c1 c2 c3
      · rw [worth]
        cases h : points (place m p.1 p.2) with
        | none => simp
        | some v => exact points_range h
      · rw [worth]; constructor <;> linarith [a.1, a.2, b.1, b.2]
      · cases decide ((n + 1) % 2 = 0) <;> rw [worth]
        · exact ⟨le_min a.1 b.1, (min_le_left _ _).trans a.2⟩
        · exact ⟨a.1.trans (le_max_left _ _), max_le a.2 b.2⟩
      · exact ih _
    rw [tree_succ]
    cases decide (n % 2 = 0) <;> rw [worth]
    · exact ⟨(GameSearch.foldl_min _ _ _).2 (by norm_num) fun i => (each _).1, (GameSearch.foldl_min _ _ _).1⟩
    · exact ⟨(GameSearch.foldl_max _ _ _).1, (GameSearch.foldl_max _ _ _).2 (by norm_num) fun i => (each _).2⟩

/-- **The search finds what a position is worth by the rules**, with best play of both to the end of the game, for a player or for chance to settle the loops,
with any table that says nothing wrong. The empty table says nothing wrong, and each search leaves one that does not. -/
theorem search_plays (chance : Bool) (m : Fin n → V × V) (hn : n ≤ 9) (hm : ∃ s, Free m s) (known : GameSearch.Known ℕ) (hk : Right (told chance) known) :
    (search (tree chance (9 - n) m) known (-1) 1).1 = worth (tree chance (9 - n) m) ∧ Right (told chance) (search (tree chance (9 - n) m) known (-1) 1).2 ∧
        Right (told chance) fun _ => (-1, 1) := by
  have f := game_fair chance (9 - n) (by omega) m hm
  refine ⟨GameSearch.value_exact _ _ f known hk, (GameSearch.search_answers _ _ f known (-1) 1 hk (by norm_num)).2, GameSearch.right_start fun k => ?_⟩
  rw [told]
  split_ifs with h
  · exact tree_range chance _ _
  · constructor <;> norm_num

end QMKitChecks.GameWorth
