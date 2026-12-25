/-
Quantum noughts and crosses, `demos/parts/noughts-rules.js`: the boards that marks can still settle to, how entangled each mark is, and that the search counts
points as the rules do.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Range
import QMKitChecks.Game

/-!
# Boards, odds and points

* `boards_mem`, `boards_once` : `boards` lists every way in which all marks can settle, no two in one square, and each once.
* `own_first`, `own_second`, `own_between` : the state of the game is the sum of these boards with equal amplitudes. For one mark by itself, with all others
  traced out, `odds` has the right matrix: `[[p, c], [c, 1 - p]]`, with `c` counted from the boards that stay possible when this mark alone changes places.
* `own_values` : `(1 ± r)/2` with `r = √((2p - 1)² + (2c)²)` are the two eigenvalues of that matrix, and lie between 0 and 1. The bits come from them.
* `points_same` : **`score`, which the page shows, and `#points`, which the search plays for, see the same lines**: the same first finished line for crosses and
  for noughts, whichever way it is worked out.

Not here: that there are never more than 27 boards, as the code says. A test holds 250 random games against that.
-/

open Finset

namespace QMKitChecks.GamePlay

open Game (Has Board Settled)

/-! ### All boards -/

section boards
variable {V : Type*} [DecidableEq V]

/-- The squares that a mark can settle in, each named once: `new Set(mark)`. -/
def squares (p : V × V) : List V := if p.1 = p.2 then [p.1] else [p.1, p.2]

/-- `boards(marks)`: mark by mark, each board so far goes on with every square of the mark that is not on it yet. -/
def boards (marks : List (V × V)) : List (List V) :=
  marks.foldl (fun all mark => all.flatMap fun board => ((squares mark).filter fun s => s ∉ board).map fun s => board ++ [s]) [[]]

theorem mem_squares {p : V × V} {s : V} : s ∈ squares p ↔ Has p s := by
  unfold squares Has; split_ifs with h <;> simp [h]

theorem boards_append (marks : List (V × V)) (mark : V × V) :
    boards (marks ++ [mark]) = (boards marks).flatMap fun board => ((squares mark).filter fun s => s ∉ board).map fun s => board ++ [s] := by simp [boards]

/-- **`boards` finds just the boards**: a list of squares, one of its own for each mark in turn, and none twice. -/
theorem boards_mem (marks : List (V × V)) (board : List V) : board ∈ boards marks ↔ board.Nodup ∧ List.Forall₂ Has marks board := by
  induction marks using List.reverseRecOn generalizing board with
  | nil => simp [boards]; rintro rfl; exact List.nodup_nil
  | append_singleton marks mark ih =>
    rw [boards_append]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq, mem_squares, ih]
    constructor
    · rintro ⟨early, ⟨h1, h2⟩, s, ⟨h3, h4⟩, rfl⟩
      refine ⟨List.nodup_append.2 ⟨h1, List.nodup_singleton _, fun a ha b hb => ?_⟩, List.rel_append h2 (.cons h3 .nil)⟩
      rw [List.mem_singleton.1 hb]; rintro rfl; exact h4 ha
    · rintro ⟨h1, h2⟩
      rcases List.eq_nil_or_concat board with rfl | ⟨early, s, rfl⟩
      · have := h2.length_eq; simp at this
      · rw [List.concat_eq_append] at h1 h2 ⊢
        have hl : marks.length = early.length := by have := h2.length_eq; simpa using this
        obtain ⟨h3, h4⟩ : List.Forall₂ Has marks early ∧ List.Forall₂ Has [mark] [s] := by
          have a := List.forall₂_take marks.length h2
          have b := List.forall₂_drop marks.length h2
          rw [List.take_left, hl, List.take_left] at a
          rw [List.drop_left, hl, List.drop_left] at b
          exact ⟨a, b⟩
        have h5 := List.nodup_append.1 h1
        refine ⟨early, ⟨h5.1, h3⟩, s, ⟨?_, fun hs => h5.2.2 s hs s (by simp) rfl⟩, rfl⟩
        cases h4 with | cons h _ => exact h

/-- **And each of them once.** So counting them counts amplitudes. -/
theorem boards_once (marks : List (V × V)) : (boards marks).Nodup := by
  induction marks using List.reverseRecOn with
  | nil => simp [boards]
  | append_singleton marks mark ih =>
    rw [boards_append, List.nodup_flatMap]
    refine ⟨fun board _ => ?_, ih.imp fun {a b} hab => ?_⟩
    · have : (squares mark).Nodup := by unfold squares; split_ifs with h <;> simp [h]
      exact (this.filter _).map fun s t h => by simpa using h
    · intro x hx hy
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨t, -, h⟩ := List.mem_map.1 hy
      exact hab (List.append_inj' h rfl).1.symm

end boards

/-! ### One mark by itself -/

section odds
variable {V : Type*} [DecidableEq V] [Fintype V] {n : ℕ} (m : Fin n → V × V)

open scoped Classical in
/-- All boards, as functions from the marks to their squares. -/
noncomputable def table : Finset (Fin n → V) := {f | Board m f}

/-- The amplitude of a board: the same for all, and 0 for what is none. -/
noncomputable def amplitude (f : Fin n → V) : ℝ := open scoped Classical in if Board m f then 1 / √(#(table m)) else 0

/-- What is left of the state for the mark `i` once all others are traced out: `⟨x|ρ|y⟩` sums, over all ways for the others, the amplitude with the mark in `x`
times the one with it in `y`. -/
noncomputable def own (i : Fin n) (x y : V) : ℝ := ∑ f : Fin n → V with f i = x, amplitude m f * amplitude m (Function.update f i y)

/-- `p` of `odds`: the share of the boards on which the mark is in its first square. -/
noncomputable def first (i : Fin n) : ℝ := open scoped Classical in #{f | Board m f ∧ f i = (m i).1} / #(table m)

/-- `c` of `odds`: the share of the boards that have the mark in its first square and stay boards if it alone goes to its second one. -/
noncomputable def cross (i : Fin n) : ℝ := open scoped Classical in #{f | (Board m f ∧ f i = (m i).1) ∧ Board m (Function.update f i (m i).2)} / #(table m)

variable {m} (hm : ∃ f, Board m f) (i : Fin n)
include hm

omit [DecidableEq V] in
theorem table_pos : (0 : ℝ) < #(table m) := by
  obtain ⟨f, hf⟩ := hm
  exact_mod_cast card_pos.2 ⟨f, by simp [table, hf]⟩

omit [DecidableEq V] in
theorem amplitude_mul (f g : Fin n → V) : amplitude m f * amplitude m g = open scoped Classical in if Board m f ∧ Board m g then 1 / (#(table m) : ℝ) else 0 := by
  have h := table_pos hm
  unfold amplitude
  by_cases h1 : Board m f <;> by_cases h2 : Board m g <;> simp only [h1, h2, ite_true, ite_false, and_self, and_false, false_and, mul_zero, zero_mul]
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt h.le]

omit [Fintype V] [DecidableEq V] hm in
theorem update_same {f : Fin n → V} {x : V} (h : f i = x) : Function.update f i x = f := by subst h; simp

/-- The first entry on the diagonal is `p`. -/
theorem own_first : own m i (m i).1 (m i).1 = first m i := by
  classical
  rw [own, first, card_eq_sum_ones, Nat.cast_sum, sum_div, ← filter_filter, filter_comm, sum_filter (p := fun f => Board m f)]
  refine sum_congr rfl fun f hf => ?_
  rw [amplitude_mul hm, update_same i (mem_filter.1 hf).2]
  simp only [and_self]
  split_ifs <;> simp

/-- Beside it stands `c`. -/
theorem own_between : own m i (m i).1 (m i).2 = cross m i := by
  classical
  rw [own, cross, card_eq_sum_ones, Nat.cast_sum, sum_div]
  have : ({f | (Board m f ∧ f i = (m i).1) ∧ Board m (Function.update f i (m i).2)} : Finset (Fin n → V))
      = ({f | f i = (m i).1} : Finset (Fin n → V)).filter fun f => Board m f ∧ Board m (Function.update f i (m i).2) := by
    ext f; simp only [mem_filter, mem_univ, true_and]; tauto
  rw [this, sum_filter (p := fun f => Board m f ∧ _)]
  refine sum_congr rfl fun f _ => ?_
  rw [amplitude_mul hm]
  split_ifs <;> simp

omit hm in
/-- The matrix is symmetric. -/
theorem own_symm (x y : V) : own m i x y = own m i y x := by
  rw [own, own]
  refine sum_bij' (fun f _ => Function.update f i y) (fun f _ => Function.update f i x) ?_ ?_ ?_ ?_ ?_
  · intro f _; simp
  · intro f _; simp
  · intro f hf; simp [update_same i (mem_filter.1 hf).2]
  · intro f hf; simp [update_same i (mem_filter.1 hf).2]
  · intro f hf; simp [update_same i (mem_filter.1 hf).2, mul_comm]

/-- **And the second one is `1 - p`**, for a mark that is still in two squares. -/
theorem own_second (hi : ¬Settled (m i)) : own m i (m i).2 (m i).2 = 1 - first m i := by
  classical
  have h := table_pos hm
  have e : own m i (m i).2 (m i).2 = #{f | Board m f ∧ f i = (m i).2} / (#(table m) : ℝ) := by
    rw [own, card_eq_sum_ones, Nat.cast_sum, sum_div, ← filter_filter, filter_comm, sum_filter (p := fun f => Board m f)]
    refine sum_congr rfl fun f hf => ?_
    rw [amplitude_mul hm, update_same i (mem_filter.1 hf).2]
    simp only [and_self]
    split_ifs <;> simp
  have split : #(table m) = #{f | Board m f ∧ f i = (m i).1} + #{f | Board m f ∧ f i = (m i).2} := by
    rw [← card_union_of_disjoint, table]
    · congr 1; ext f
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · exact fun hf => (hf.own i).elim (fun a => .inl ⟨hf, a⟩) fun a => .inr ⟨hf, a⟩
      · rintro (a | a) <;> exact a.1
    · rw [disjoint_filter]; rintro f _ ⟨-, a⟩ ⟨-, b⟩; exact hi (a.symm.trans b)
  rw [e, first, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h.ne', split]; push_cast; ring

omit [Fintype V] [DecidableEq V] hm in
/-- **The two numbers of which `odds` takes the entropy** are the eigenvalues of `[[p, c], [c, 1 - p]]`: they add up to its trace and multiply to its
determinant. With `c` no more than `p` and `1 - p`, as any count of boards has it, both lie between 0 and 1. -/
theorem own_values {p c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ p) (h2 : c ≤ 1 - p) : let r := √((2 * p - 1) ^ 2 + (2 * c) ^ 2)
    (1 + r) / 2 + (1 - r) / 2 = p + (1 - p) ∧ (1 + r) / 2 * ((1 - r) / 2) = p * (1 - p) - c * c ∧ 0 ≤ (1 - r) / 2 ∧ (1 + r) / 2 ≤ 1 := by
  intro r
  have hr : r ^ 2 = (2 * p - 1) ^ 2 + (2 * c) ^ 2 := Real.sq_sqrt (by positivity)
  have r1 : r ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    nlinarith [mul_le_mul h1 h2 h0 (h0.trans h1)]
  exact ⟨by ring, by nlinarith, by linarith, by linarith⟩

end odds

/-! ### Two ways to count points -/

section points
variable {n : ℕ} (m : Fin n → Fin 9 × Fin 9)

/-- `LINES`: rows, columns and diagonals. -/
def LINES : List (List (Fin 9)) := [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8], [0, 4, 8], [2, 4, 6]]

/-- `at[s]` in `score`: the move that is settled in the square `s`, by a loop over all moves. -/
def at' (s : Fin 9) : Option ℕ := (List.finRange n).foldl (fun (x : Option ℕ) i => if m i = (s, s) then some (i : ℕ) else x) none

/-- The larger one of a list of numbers, from 0 on. -/
def largest (l : List ℕ) : ℕ := l.foldl max 0

/-- One line in the loop of `score`. The pair holds the last move of the best line so far, for crosses and for noughts. It passes a line over that has a free
square or marks of both. -/
def scoreStep (best : Option ℕ × Option ℕ) (l : List (Fin 9)) : Option ℕ × Option ℕ :=
  let moves := l.filterMap (at' m)
  if moves.length < l.length ∨ ¬∀ k ∈ moves, k % 2 = moves.headD 0 % 2 then best
  else if moves.headD 0 % 2 = 0 then (if ∀ b ∈ best.1, largest moves < b then some (largest moves) else best.1, best.2)
  else (best.1, if ∀ b ∈ best.2, largest moves < b then some (largest moves) else best.2)

/-- `last` in `#points`: the loop over the moves of one player, which keeps the last one that is settled on the line. -/
def lastOn (who : ℕ) (l : List (Fin 9)) : ℕ := (List.finRange n).foldl (fun (last : ℕ) (i : Fin n) => if (i : ℕ) % 2 = who ∧ (m i).1 = (m i).2 ∧
    (m i).1 ∈ l then (i : ℕ) else last) 0

/-- `(masks[who] & line) === line`: that player has a settled mark in each square of the line. -/
def Full (who : ℕ) (l : List (Fin 9)) : Prop := ∀ s ∈ l, ∃ i : Fin n, (i : ℕ) % 2 = who ∧ m i = (s, s)

instance (who : ℕ) (l : List (Fin 9)) : Decidable (Full m who l) := inferInstanceAs (Decidable (∀ s ∈ l, ∃ i : Fin n, (i : ℕ) % 2 = who ∧ m i = (s, s)))

/-- One line in the loop of `#points`. `none` stands for its `Infinity`. -/
def pointsStep (best : Option ℕ × Option ℕ) (l : List (Fin 9)) : Option ℕ × Option ℕ :=
  if Full m 0 l then (some (best.1.elim (lastOn m 0 l) (min · (lastOn m 0 l))), best.2)
  else if Full m 1 l then (best.1, some (best.2.elim (lastOn m 1 l) (min · (lastOn m 1 l))))
  else best

variable {m} (single : ∀ i j s, m i = (s, s) → m j = (s, s) → i = j)
include single

theorem at_iff (s : Fin 9) (k : ℕ) : at' m s = some k ↔ ∃ i : Fin n, (i : ℕ) = k ∧ m i = (s, s) := by
  have : ∀ (l : List (Fin n)) (x : Option ℕ), (∀ k, x = some k → ∃ i : Fin n, (i : ℕ) = k ∧ m i = (s, s)) →
      let y := l.foldl (fun (x : Option ℕ) i => if m i = (s, s) then some (i : ℕ) else x) x
      (∀ k, y = some k → ∃ i : Fin n, (i : ℕ) = k ∧ m i = (s, s)) ∧ ((x ≠ none ∨ ∃ i ∈ l, m i = (s, s)) → y ≠ none) := by
    intro l
    induction l with
    | nil => intro x hx; simp; exact fun k hk => hx k hk
    | cons j l ih =>
      intro x hx
      by_cases hj : m j = (s, s)
      · have := ih (some j) fun k hk => ⟨j, Option.some.inj hk, hj⟩
        simp only [List.foldl_cons, hj, ite_true]
        exact ⟨this.1, fun _ => this.2 (.inl (by simp))⟩
      · have := ih x hx
        simp only [List.foldl_cons, hj, ite_false]
        refine ⟨this.1, fun h => this.2 (h.imp id ?_)⟩
        rintro ⟨i, hi, hi'⟩
        rcases List.mem_cons.1 hi with rfl | hi
        · exact absurd hi' hj
        · exact ⟨i, hi, hi'⟩
  obtain ⟨a, b⟩ := this (List.finRange n) none (by simp)
  refine ⟨a k, fun ⟨i, hi, hi'⟩ => ?_⟩
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (b (.inr ⟨i, List.mem_finRange i, hi'⟩))
  obtain ⟨i', h1, h2⟩ := a j hj
  rw [at', hj, ← h1, single i' i s h2 hi', hi]

omit single in
theorem largest_spec (l : List ℕ) : (∀ k ∈ l, k ≤ largest l) ∧ (l ≠ [] → largest l ∈ l) := by
  have : ∀ (l : List ℕ) (b : ℕ), (∀ k ∈ l, k ≤ l.foldl max b) ∧ b ≤ l.foldl max b ∧ (l.foldl max b = b ∨ l.foldl max b ∈ l) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons a l ih =>
      intro b
      obtain ⟨h1, h2, h3⟩ := ih (max b a)
      rw [List.foldl_cons]
      refine ⟨fun k hk => ?_, (le_max_left _ _).trans h2, ?_⟩
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact (le_max_right _ _).trans h2
        · exact h1 k hk
      · rcases h3 with h3 | h3
        · rw [h3]
          rcases max_choice b a with e | e <;> rw [e] <;> simp
        · exact .inr (List.mem_cons_of_mem _ h3)
  obtain ⟨h1, -, h3⟩ := this l 0
  refine ⟨h1, fun hl => h3.elim (fun e => ?_) id⟩
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  have := h1 a List.mem_cons_self
  rw [e, Nat.le_zero] at this
  rw [largest, e, this]; exact List.mem_cons_self

omit single in
theorem lastOn_spec (who : ℕ) (l : List (Fin 9)) (h : ∃ i : Fin n, (i : ℕ) % 2 = who ∧ (m i).1 = (m i).2 ∧ (m i).1 ∈ l) :
    (∃ i : Fin n, (i : ℕ) = lastOn m who l ∧ (i : ℕ) % 2 = who ∧ (m i).1 = (m i).2 ∧ (m i).1 ∈ l) ∧
      ∀ i : Fin n, (i : ℕ) % 2 = who ∧ (m i).1 = (m i).2 ∧ (m i).1 ∈ l → (i : ℕ) ≤ lastOn m who l := by
  set P : Fin n → Prop := fun i => (i : ℕ) % 2 = who ∧ (m i).1 = (m i).2 ∧ (m i).1 ∈ l with hP
  have go : ∀ (k : List (Fin n)) (b : ℕ), k.Pairwise (· < ·) → (∀ i ∈ k, b ≤ (i : ℕ)) →
      let y := k.foldl (fun last i => if P i then (i : ℕ) else last) b
      b ≤ y ∧ (∀ i ∈ k, P i → (i : ℕ) ≤ y) ∧ ((∃ i ∈ k, P i) → ∃ i ∈ k, P i ∧ (i : ℕ) = y) := by
    intro k
    induction k with
    | nil => intro b _ _; simp
    | cons j k ih =>
      intro b hk hb
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hk
      have hbj := hb j List.mem_cons_self
      simp only [List.foldl_cons]
      by_cases hj : P j
      · obtain ⟨a, c, d⟩ := ih j h2 fun i hi => le_of_lt (h1 i hi)
        have hj' := hj
        simp only [hj, ite_true]
        refine ⟨hbj.trans a, fun i hi hp => ?_, fun _ => ?_⟩
        · rcases List.mem_cons.1 hi with rfl | hi
          · exact a
          · exact c i hi hp
        · by_cases he : ∃ i ∈ k, P i
          · obtain ⟨i, hi, h⟩ := d he
            exact ⟨i, List.mem_cons_of_mem _ hi, h⟩
          · refine ⟨j, List.mem_cons_self, hj', ?_⟩
            have : ∀ (k : List (Fin n)) (b : ℕ), (∀ i ∈ k, ¬P i) → k.foldl (fun last i => if P i then (i : ℕ) else last) b = b := by
              intro k
              induction k with
              | nil => intro b _; rfl
              | cons i k ih' => intro b h; rw [List.foldl_cons, ite_eq_right (h i List.mem_cons_self), ih' b fun i hi => h i (List.mem_cons_of_mem _ hi)]
            exact (this k j fun i hi hp => he ⟨i, hi, hp⟩).symm
      · obtain ⟨a, c, d⟩ := ih b h2 fun i hi => hb i (List.mem_cons_of_mem _ hi)
        simp only [hj, ite_false]
        refine ⟨a, fun i hi hp => ?_, fun ⟨i, hi, hp⟩ => ?_⟩
        · rcases List.mem_cons.1 hi with rfl | hi
          · exact absurd hp hj
          · exact c i hi hp
        · rcases List.mem_cons.1 hi with rfl | hi
          · exact absurd hp hj
          · obtain ⟨i, hi, h⟩ := d ⟨i, hi, hp⟩
            exact ⟨i, List.mem_cons_of_mem _ hi, h⟩
  obtain ⟨-, a, b⟩ := go (List.finRange n) 0 (List.pairwise_lt_finRange n) fun i _ => Nat.zero_le _
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, -, hj, e⟩ := b ⟨i, List.mem_finRange i, hi⟩
  exact ⟨⟨j, by rw [e]; simp only [hP, lastOn], hj⟩, fun i hi => by have := a i (List.mem_finRange i) hi; simpa only [hP, lastOn] using this⟩

/-- On a line of one player both find the same last move. -/
theorem last_same {who : ℕ} {l : List (Fin 9)} (hl : l ≠ []) (h : Full m who l) : largest (l.filterMap (at' m)) = lastOn m who l ∧
    (l.filterMap (at' m)).length = l.length ∧ (∀ k ∈ l.filterMap (at' m), k % 2 = who) ∧ (l.filterMap (at' m)).headD 0 % 2 = who := by
  have found : ∀ s ∈ l, ∃ i : Fin n, (i : ℕ) % 2 = who ∧ m i = (s, s) ∧ at' m s = some (i : ℕ) := fun s hs => by
    obtain ⟨i, h1, h2⟩ := h s hs
    exact ⟨i, h1, h2, (at_iff single s i).2 ⟨i, rfl, h2⟩⟩
  have len : (l.filterMap (at' m)).length = l.length := by
    rw [List.length_filterMap_eq_countP, List.countP_eq_length]
    intro s hs
    obtain ⟨i, -, -, e⟩ := found s hs
    rw [e]; rfl
  have par : ∀ k ∈ l.filterMap (at' m), k % 2 = who := fun k hk => by
    obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 hk
    obtain ⟨i, h1, -, e'⟩ := found s hs
    rw [e] at e'; rw [Option.some.inj e']; exact h1
  have ne : l.filterMap (at' m) ≠ [] := fun e => hl (List.length_eq_zero_iff.1 (by rw [← len, e]; rfl))
  obtain ⟨a, b⟩ := largest_spec (l.filterMap (at' m))
  obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil l hl
  obtain ⟨i₀, h1, h2, -⟩ := found s₀ hs₀
  obtain ⟨⟨j, ej, j1, j2, j3⟩, c⟩ := lastOn_spec (m := m) who l ⟨i₀, h1, by simp [h2], by simpa [h2] using hs₀⟩
  refine ⟨le_antisymm ?_ ?_, len, par, ?_⟩
  · obtain ⟨s, hs, e⟩ := List.mem_filterMap.1 (b ne)
    obtain ⟨i, g1, g2, e'⟩ := found s hs
    rw [e] at e'; rw [Option.some.inj e']
    exact c i ⟨g1, by simp [g2], by simpa [g2] using hs⟩
  · rw [← ej]
    refine a _ (List.mem_filterMap.2 ⟨(m j).1, j3, (at_iff single _ _).2 ⟨j, rfl, Prod.ext rfl j2.symm⟩⟩)
  · obtain ⟨x, k, e⟩ := List.exists_cons_of_ne_nil ne
    rw [e]; exact par x (by rw [e]; exact List.mem_cons_self)

/-- And they pass the same lines over. -/
theorem full_iff {l : List (Fin 9)} (hl : l ≠ []) :
    ¬((l.filterMap (at' m)).length < l.length ∨ ¬∀ k ∈ l.filterMap (at' m), k % 2 = (l.filterMap (at' m)).headD 0 % 2) ↔ Full m 0 l ∨ Full m 1 l := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h2 := not_not.1 h2
    have some : ∀ s ∈ l, (at' m s).isSome := by
      have : (l.filterMap (at' m)).length = l.length := le_antisymm (List.length_filterMap_le _ _) (not_lt.1 h1)
      rwa [List.length_filterMap_eq_countP, List.countP_eq_length] at this
    have full : Full m ((l.filterMap (at' m)).headD 0 % 2) l := fun s hs => by
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (some s hs)
      obtain ⟨i, rfl, hi⟩ := (at_iff single s k).1 hk
      exact ⟨i, h2 _ (List.mem_filterMap.2 ⟨s, hs, hk⟩), hi⟩
    rcases Nat.mod_two_eq_zero_or_one ((l.filterMap (at' m)).headD 0) with e | e <;> rw [e] at full
    · exact .inl full
    · exact .inr full
  · rintro (h | h) <;> obtain ⟨-, a, b, c⟩ := last_same single hl h <;> rw [not_or, not_not, a, c] <;> exact ⟨lt_irrefl _, b⟩

/-- **Both loops over the lines end with the same**: when crosses finished their first line, and when noughts did. The points follow from that in both: 1 for
the only line, and with two 1 for the one that was there first and a half for the other. It is taken here that no two marks are settled in one square, which
`Game.never_two` says of every position. -/
theorem points_same : LINES.foldl (scoreStep m) (none, none) = LINES.foldl (pointsStep m) (none, none) := by
  have lines : ∀ l ∈ LINES, l ≠ [] := by decide
  generalize LINES = lines' at lines
  generalize ((none, none) : Option ℕ × Option ℕ) = best
  induction lines' generalizing best with
  | nil => rfl
  | cons l rest ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih (fun l hl => lines l (List.mem_cons_of_mem _ hl))]
    congr 1
    have hl := lines l List.mem_cons_self
    have better : ∀ (b : Option ℕ) (k : ℕ), (if ∀ x ∈ b, k < x then some k else b) = some (b.elim k (min · k)) := by
      intro b k
      cases b with
      | none => simp
      | some x => by_cases h : k < x
                  · simp [h, min_eq_right h.le]
                  · simp [h, min_eq_left (not_lt.1 h)]
    rw [scoreStep, pointsStep]
    by_cases h0 : Full m 0 l
    · obtain ⟨e, -, -, c⟩ := last_same single hl h0
      rw [ite_eq_left h0]
      rw [ite_eq_right ((full_iff single hl).2 (.inl h0)), ite_eq_left c, e, better]
    · by_cases h1 : Full m 1 l
      · obtain ⟨e, -, -, c⟩ := last_same single hl h1
        rw [ite_eq_right h0, ite_eq_left h1]
        rw [ite_eq_right ((full_iff single hl).2 (.inr h1)), ite_eq_right (by rw [c]; norm_num), e, better]
      · rw [ite_eq_right h0, ite_eq_right h1]
        have := (not_congr (full_iff single hl)).2 (not_or.2 ⟨h0, h1⟩)
        exact ite_eq_left (not_not.1 this)

end points

end QMKitChecks.GamePlay
