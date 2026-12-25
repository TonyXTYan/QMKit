/-
The search that plays quantum noughts and crosses in `demos/parts/noughts-rules.js`: it leaves out most of the game and still finds what a position is worth.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# A search that leaves things out

`Search` asks for the worth of a position between two limits, `low` and `high`. It stops looking at a turn as soon as one move is good enough, and it keeps what
it has learned of each position, which may be only that the worth is at least or at most something. Here a game is a tree: whoever is to move picks one of some
moves, a loop is settled by a choice of two or by chance, and at the end stand the points of crosses less those of noughts.

* `worth` : best play from both, with every way to go on looked at.
* `Answers` : what an answer between two limits has to mean: the worth itself if it lies between them, and otherwise a bound on the right side.
* `search_answers` : **every answer of the search means that**, whatever the table holds from earlier searches, with a player or with chance to settle loops.
  And the table stays right.
* `value_exact` : so with the limits -1 and 1, as `value` has them, the answer is the worth.
* `as_good` : `best` asks of each move only whether it is as good as the best one, and that question gets the right answer. The `1/1024` in it could be any
  number above 0.
* `number_same`, `key_same` : positions with the same number in the table have the same marks once the one or the other board is turned or flipped.

The theorems ask that positions with the same number are worth the same. `GameWorth.lean` builds the game from the rules and shows that they are. `BOOK` is a
table of answers, which a test holds against the search.
-/

namespace QMKitChecks.GameSearch

variable {K : Type*} [DecidableEq K]

/-- A game from some position on. `turn` is a position with nothing waiting to settle: who is to move, its number in the table, and what each move leads to.
`loop` is a loop that is settled by whoever is to move, and `toss` one that chance settles. -/
inductive Tree (K : Type*) where
  | over (points : ℝ)
  | turn (crosses : Bool) (key : K) (count : ℕ) (moves : Fin count → Tree K)
  | loop (crosses : Bool) (p q : Tree K)
  | toss (p q : Tree K)

/-- What a position is worth with best play from both: crosses want it high and noughts low. -/
noncomputable def worth : Tree K → ℝ
  | .over v => v
  | .turn true _ count moves => (List.finRange count).foldl (fun v i => max v (worth (moves i))) (-1)
  | .turn false _ count moves => (List.finRange count).foldl (fun v i => min v (worth (moves i))) 1
  | .loop true p q => max (worth p) (worth q)
  | .loop false p q => min (worth p) (worth q)
  | .toss p q => (worth p + worth q) / 2

/-- What the table knows of each position: its worth is at least the first number and at most the second. What it has never seen has -1 and 1. -/
abbrev Known (K : Type*) := K → ℝ × ℝ

/-- The best value for crosses once one more is known. There is none before the first. -/
noncomputable def more : Option ℝ → ℝ → ℝ
  | none, v => v
  | some x, v => if x < v then v else x

/-- The same for noughts. -/
noncomputable def less : Option ℝ → ℝ → ℝ
  | none, v => v
  | some x, v => if v < x then v else x

/-- The loop over the moves of crosses in `#turn`: the best value so far, none at first, and the lower limit, which rises with it. It ends early once the limits
meet. -/
noncomputable def scanMax {count : ℕ} (ask : Fin count → Known K → ℝ → ℝ → ℝ × Known K) : List (Fin count) → Option ℝ → ℝ → ℝ → Known K → Option ℝ × Known K
  | [], value, _, _, known => (value, known)
  | i :: rest, value, low, high, known =>
    let v := (ask i known low high).1
    let value' := more value v
    let low' := if low < v then v else low
    if high ≤ low' then (some value', (ask i known low high).2) else scanMax ask rest (some value') low' high (ask i known low high).2

/-- And over those of noughts. -/
noncomputable def scanMin {count : ℕ} (ask : Fin count → Known K → ℝ → ℝ → ℝ × Known K) : List (Fin count) → Option ℝ → ℝ → ℝ → Known K → Option ℝ × Known K
  | [], value, _, _, known => (value, known)
  | i :: rest, value, low, high, known =>
    let v := (ask i known low high).1
    let value' := less value v
    let high' := if v < high then v else high
    if high' ≤ low then (some value', (ask i known low high).2) else scanMin ask rest (some value') low high' (ask i known low high).2

/-- The end of `#turn`: what a value that was found between `from` and `to` adds to the table. -/
noncomputable def learn (value start stop least most : ℝ) : ℝ × ℝ :=
  if value ≤ start then (least, min most value) else if stop ≤ value then (max least value, most) else (value, value)

/-- `#turn`, `#settle` and `#put` in one: the answer between `low` and `high`, and the table afterwards. -/
noncomputable def search : Tree K → Known K → ℝ → ℝ → ℝ × Known K
  | .over v, known, _, _ => (v, known)
  | .turn crosses key count moves, known, low, high =>
    let (least, most) := known key
    if high ≤ least ∨ least = most then (least, known)
    else if most ≤ low then (most, known)
    else
      let start := max low least
      let stop := min high most
      let found := match crosses with
        | true => scanMax (fun i => search (moves i)) (List.finRange count) none start stop known
        | false => scanMin (fun i => search (moves i)) (List.finRange count) none start stop known
      let value := found.1.getD 0
      (value, Function.update found.2 key (learn value start stop least most))
  | .loop true p q, known, low, high =>
    let one := search p known low high
    if one.1 < high then
      let two := search q one.2 (max low one.1) high
      (max one.1 two.1, two.2)
    else one
  | .loop false p q, known, low, high =>
    let one := search p known low high
    if low < one.1 then
      let two := search q one.2 low (min high one.1)
      (min one.1 two.1, two.2)
    else one
  | .toss p q, known, low, high =>
    let one := search p known (2 * low - 1) (2 * high + 1)
    if one.1 + 1 ≤ 2 * low then ((one.1 + 1) / 2, one.2)
    else if 2 * high ≤ one.1 - 1 then ((one.1 - 1) / 2, one.2)
    else
      let two := search q one.2 (2 * low - one.1) (2 * high - one.1)
      ((one.1 + two.1) / 2, two.2)

/-- **What an answer between two limits means**: at or below `low` the worth is no higher than the answer, at or above `high` no lower, and between the two it
is the answer. -/
def Answers (v low high w : ℝ) : Prop := (v ≤ low → w ≤ v) ∧ (high ≤ v → v ≤ w) ∧ (low < v → v < high → v = w)

/-- A game whose points lie between -1 and 1, in which there always is a move, and in which positions with the same number are worth the same. -/
def Fair (W : K → ℝ) : Tree K → Prop
  | .over v => -1 ≤ v ∧ v ≤ 1
  | .turn crosses key count moves => 0 < count ∧ worth (.turn crosses key count moves) = W key ∧ ∀ i, Fair W (moves i)
  | .loop _ p q => Fair W p ∧ Fair W q
  | .toss p q => Fair W p ∧ Fair W q

/-- The table says nothing wrong. -/
def Right (W : K → ℝ) (known : Known K) : Prop := ∀ key, (known key).1 ≤ W key ∧ W key ≤ (known key).2

theorem foldl_max {ι : Type*} (l : List ι) (f : ι → ℝ) (b : ℝ) : b ≤ l.foldl (fun v i => max v (f i)) b ∧
    ((b ≤ 1 → (∀ i, f i ≤ 1) → l.foldl (fun v i => max v (f i)) b ≤ 1)) := by
  induction l generalizing b with
  | nil => exact ⟨le_rfl, fun h _ => h⟩
  | cons i l ih => exact ⟨(le_max_left _ _).trans (ih _).1, fun h h' => (ih _).2 (max_le h (h' i)) h'⟩

theorem foldl_min {ι : Type*} (l : List ι) (f : ι → ℝ) (b : ℝ) : l.foldl (fun v i => min v (f i)) b ≤ b ∧
    ((-1 ≤ b → (∀ i, -1 ≤ f i) → -1 ≤ l.foldl (fun v i => min v (f i)) b)) := by
  induction l generalizing b with
  | nil => exact ⟨le_rfl, fun h _ => h⟩
  | cons i l ih => exact ⟨(ih _).1.trans (min_le_left _ _), fun h h' => (ih _).2 (le_min h (h' i)) h'⟩

omit [DecidableEq K] in
/-- No position is worth more than a win. -/
theorem worth_range (W : K → ℝ) (t : Tree K) (h : Fair W t) : -1 ≤ worth t ∧ worth t ≤ 1 := by
  induction t with
  | over v => exact h
  | turn crosses key count moves ih =>
    have h' := fun i => ih i (h.2.2 i)
    cases crosses
    · rw [worth]
      exact ⟨(foldl_min _ _ _).2 (by norm_num) fun i => (h' i).1, (foldl_min _ _ _).1⟩
    · rw [worth]
      exact ⟨(foldl_max _ _ _).1, (foldl_max _ _ _).2 (by norm_num) fun i => (h' i).2⟩
  | loop crosses p q ihp ihq =>
    obtain ⟨a, b⟩ := ihp h.1
    obtain ⟨c, d⟩ := ihq h.2
    cases crosses
    · rw [worth]; exact ⟨le_min a c, (min_le_left _ _).trans b⟩
    · rw [worth]; exact ⟨a.trans (le_max_left _ _), max_le b d⟩
  | toss p q ihp ihq =>
    obtain ⟨a, b⟩ := ihp h.1
    obtain ⟨c, d⟩ := ihq h.2
    rw [worth]; constructor <;> linarith

omit [DecidableEq K] in
/-- The loop of crosses. `start` is the lower limit that it began with, and `B` the worth of the best of the moves already looked at. -/
theorem scanMax_answers {W : K → ℝ} {count : ℕ} {ask : Fin count → Known K → ℝ → ℝ → ℝ × Known K} {w : Fin count → ℝ} (hw : ∀ i, -1 ≤ w i)
    (hask : ∀ i known low high, Right W known → low < high → Answers (ask i known low high).1 low high (w i) ∧ Right W (ask i known low high).2)
    {start high : ℝ} (l : List (Fin count)) (value : Option ℝ) (low B : ℝ) (known : Known K) (hk : Right W known) (hl : low < high)
    (hv : match value with | none => B = -1 ∧ low = start ∧ l ≠ [] | some x => x < high ∧ low = max start x ∧ (x ≤ start → B ≤ x) ∧ (start < x → x = B)) :
    ∃ v, (scanMax ask l value low high known).1 = some v ∧ Answers v start high (l.foldl (fun v i => max v (w i)) B) ∧
        Right W (scanMax ask l value low high known).2 := by
  induction l generalizing value low B known with
  | nil =>
    cases value with
    | none => exact absurd rfl hv.2.2
    | some x =>
      obtain ⟨h1, -, h3, h4⟩ := hv
      exact ⟨x, rfl, ⟨h3, fun h => absurd h (not_le.2 h1), fun h _ => h4 h⟩, hk⟩
  | cons i l ih =>
    obtain ⟨⟨a1, a2, a3⟩, hk'⟩ := hask i known low high hk hl
    rw [scanMax, List.foldl_cons]
    set v := (ask i known low high).1 with hv'
    -- the new best value, and what it says of the best worth so far
    have key : ∃ x, more value v = x ∧ (if low < v then v else low) = max start x ∧ (x ≤ start → max B (w i) ≤ x)
        ∧ (high ≤ x → x ≤ max B (w i)) ∧ (start < x → x < high → x = max B (w i)) := by
      cases value with
      | none =>
        obtain ⟨rfl, rfl, -⟩ := hv
        refine ⟨v, rfl, ?_, ?_⟩
        · split_ifs with h
          · exact (max_eq_right h.le).symm
          · exact (max_eq_left (not_lt.1 h)).symm
        · rw [max_eq_right (hw i)]; exact ⟨a1, a2, a3⟩
      | some x =>
        obtain ⟨h1, rfl, h3, h4⟩ := hv
        rw [show more (some x) v = if x < v then v else x from rfl]
        have hB : B ≤ max start x := by
          rcases le_or_gt x start with h | h
          · exact (h3 h).trans (le_max_right _ _)
          · rw [← h4 h]; exact le_max_right _ _
        rcases le_or_gt v (max start x) with h | h
        · -- not above the limit: it changes nothing that matters
          have hw' := a1 h
          rcases le_or_gt x start with hx | hx
          · rw [max_eq_left hx] at h ⊢
            refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
            · rw [ite_eq_right (not_lt.2 h)]
              split_ifs
              · exact (max_eq_left h).symm
              · exact (max_eq_left hx).symm
            · intro _
              split_ifs with hs
              · exact max_le ((h3 hx).trans hs.le) hw'
              · exact max_le (h3 hx) (hw'.trans (not_lt.1 hs))
            · intro hh; exfalso
              split_ifs at hh
              · linarith [le_max_left start x]
              · linarith
            · intro hh; exfalso
              split_ifs at hh <;> linarith
          · rw [max_eq_right hx.le] at h ⊢
            refine ⟨x, ite_eq_right (not_lt.2 h), ?_, ?_, ?_, ?_⟩
            · rw [ite_eq_right (not_lt.2 h), max_eq_right hx.le]
            · intro hh; linarith
            · intro hh; linarith
            · intro _ _; rw [← h4 hx, max_eq_left (hw'.trans h)]
        · have hx : x < v := (le_max_right _ _).trans_lt h
          have hs : start < v := (le_max_left _ _).trans_lt h
          refine ⟨v, ite_eq_left hx, ?_, ?_, ?_, ?_⟩
          · rw [ite_eq_left h, max_eq_right hs.le]
          · intro hh; linarith
          · intro hh; exact (a2 hh).trans (le_max_right _ _)
          · intro _ hh; rw [a3 h hh, max_eq_right]; rw [← a3 h hh]; exact hB.trans h.le
    obtain ⟨x, e1, e2, k1, k2, k3⟩ := key
    simp only [e1, e2]
    have sx : start < high := by
      cases value with
      | none => rw [← hv.2.1]; exact hl
      | some y => rw [hv.2.1] at hl; exact (le_max_left _ _).trans_lt hl
    split_ifs with h
    · have hx : high ≤ x := by
        rcases le_max_iff.1 h with h | h
        · linarith
        · exact h
      exact ⟨x, rfl, ⟨fun hh => by linarith, fun _ => (k2 hx).trans (foldl_max _ _ _).1, fun _ hh => by linarith⟩, hk'⟩
    · have h' := not_le.1 h
      exact ih (some x) _ _ _ hk' h' ⟨(le_max_right _ _).trans_lt h', rfl, k1, fun hh => k3 hh ((le_max_right _ _).trans_lt h')⟩

omit [DecidableEq K] in
/-- The loop of noughts, the same with above and below exchanged. -/
theorem scanMin_answers {W : K → ℝ} {count : ℕ} {ask : Fin count → Known K → ℝ → ℝ → ℝ × Known K} {w : Fin count → ℝ} (hw : ∀ i, w i ≤ 1)
    (hask : ∀ i known low high, Right W known → low < high → Answers (ask i known low high).1 low high (w i) ∧ Right W (ask i known low high).2)
    {stop low : ℝ} (l : List (Fin count)) (value : Option ℝ) (high B : ℝ) (known : Known K) (hk : Right W known) (hl : low < high)
    (hv : match value with | none => B = 1 ∧ high = stop ∧ l ≠ [] | some x => low < x ∧ high = min stop x ∧ (stop ≤ x → x ≤ B) ∧ (x < stop → x = B)) :
    ∃ v, (scanMin ask l value low high known).1 = some v ∧ Answers v low stop (l.foldl (fun v i => min v (w i)) B) ∧
        Right W (scanMin ask l value low high known).2 := by
  -- turned upside down it is the loop of crosses
  let flip : Known K → Known K := fun known key => (-(known key).2, -(known key).1)
  have ff : ∀ known, flip (flip known) = known := fun known => by funext key; simp [flip]
  have fr : ∀ {W : K → ℝ} {known}, Right W known → Right (fun key => -W key) (flip known) := fun h key => ⟨neg_le_neg (h key).2, neg_le_neg (h key).1⟩
  let ask' : Fin count → Known K → ℝ → ℝ → ℝ × Known K := fun i known low high => (-(ask i (flip known) (-high) (-low)).1, flip (ask i (flip known) (-high)
      (-low)).2)
  have same : ∀ (l : List (Fin count)) (value : Option ℝ) (high : ℝ) (known : Known K),
      scanMin ask l value low high known = ((scanMax ask' l (value.map (- ·)) (-high) (-low) (flip known)).1.map (- ·), flip (scanMax ask' l (value.map (- ·))
          (-high) (-low) (flip known)).2) := by
    intro l
    induction l with
    | nil => intro value high known; simp [scanMin, scanMax, ff, Option.map_map]
    | cons i l ih =>
      intro value high known
      rw [scanMin, scanMax]
      simp only [ask', ff, neg_neg]
      set v := (ask i known low high).1
      have e1 : (if v < high then v else high) = -(if -high < -v then -v else -high) := by
        simp only [neg_lt_neg_iff]; split_ifs <;> simp
      have e2 : ∀ value : Option ℝ, some (less value v) = (some (more (value.map (- ·)) (-v))).map (- ·) := by
        intro value
        cases value
        · simp [less, more]
        · simp only [less, more, Option.map_some, neg_lt_neg_iff]; split_ifs <;> simp
      have e3 : (if v < high then v else high) ≤ low ↔ -low ≤ (if -high < -v then -v else -high) := by rw [e1]; exact neg_le
      by_cases h : (if v < high then v else high) ≤ low
      · rw [ite_eq_left h, ite_eq_left (e3.1 h), e2]; simp [ff]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (e3.2 h')), ih, e2, e1]
        simp
        exact ⟨rfl, rfl⟩
  have hask' : ∀ i known low high, Right (fun key => -W key) known → low < high →
      Answers (ask' i known low high).1 low high (-w i) ∧ Right (fun key => -W key) (ask' i known low high).2 := by
    intro i known low high h1 h2
    have r : Right W (flip known) := by simpa using fr h1
    obtain ⟨⟨a, b, c⟩, d⟩ := hask i (flip known) (-high) (-low) r (neg_lt_neg h2)
    refine ⟨⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩, fr d⟩
    · exact neg_le_neg (b (by simp only [ask'] at h; linarith))
    · exact neg_le_neg (a (by simp only [ask'] at h; linarith))
    · simp only [ask'] at h h' ⊢
      have := c (by linarith) (by linarith)
      linarith
  obtain ⟨v, e, ⟨a, b, c⟩, d⟩ := scanMax_answers (W := fun key => -W key) (w := fun i => -w i) (fun i => neg_le_neg (hw i)) hask' (start := -stop) (high :=
      -low) l (value.map (- ·)) (-high) (-B)
    (flip known) (fr hk) (neg_lt_neg hl) (by
      cases value with
      | none => obtain ⟨rfl, rfl, h⟩ := hv; exact ⟨rfl, rfl, h⟩
      | some x =>
        obtain ⟨h1, rfl, h3, h4⟩ := hv
        exact ⟨neg_lt_neg h1, by rw [max_neg_neg], fun h => neg_le_neg (h3 (neg_le_neg_iff.1 h)), fun h => congrArg _ (h4 (neg_lt_neg_iff.1 h))⟩)
  have fold : ∀ (l : List (Fin count)) (B : ℝ), l.foldl (fun v i => max v (-w i)) (-B) = -l.foldl (fun v i => min v (w i)) B := by
    intro l
    induction l with
    | nil => intro B; rfl
    | cons i l ih => intro B; rw [List.foldl_cons, List.foldl_cons, max_neg_neg, ih]
  rw [fold] at a b c
  refine ⟨-v, by rw [same, e]; rfl, ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩, ?_⟩
  · have := b (by linarith); linarith
  · have := a (by linarith); linarith
  · have := c (by linarith) (by linarith); linarith
  · rw [same]
    simpa using fr d

/-- **Every answer of the search is right**, for any limits with `low < high`, and with any table that says nothing wrong. The table that it leaves says nothing
wrong either. -/
theorem search_answers (W : K → ℝ) (t : Tree K) (h : Fair W t) (known : Known K) (low high : ℝ) (hk : Right W known) (hl : low < high) :
    Answers (search t known low high).1 low high (worth t) ∧ Right W (search t known low high).2 := by
  induction t generalizing known low high with
  | over v => exact ⟨⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl⟩, hk⟩
  | turn crosses key count moves ih =>
    obtain ⟨hc, hW, hm⟩ := h
    obtain ⟨k1, k2⟩ := hk key
    rw [← hW] at k1 k2
    rw [search]
    dsimp only
    split_ifs with h1 h2
    · refine ⟨?_, hk⟩
      rcases h1 with h1 | h1
      · exact ⟨fun h => absurd (h1.trans h) (not_le.2 hl), fun _ => k1, fun _ h => absurd h (not_lt.2 h1)⟩
      · have : (known key).1 = worth (.turn crosses key count moves) := le_antisymm k1 (h1 ▸ k2)
        rw [this]; exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ => rfl⟩
    · exact ⟨⟨fun _ => k2, fun h => absurd (h.trans h2) (not_le.2 hl), fun h => absurd h (not_lt.2 h2)⟩, hk⟩
    · have h1' := not_or.1 h1
      have lm : (known key).1 < (known key).2 := lt_of_le_of_ne (k1.trans k2) h1'.2
      have window : max low (known key).1 < min high (known key).2 := max_lt (lt_min hl (not_le.1 h2)) (lt_min (not_le.1 h1'.1) lm)
      have ne : List.finRange count ≠ [] := by
        intro e
        have := congrArg List.length e
        rw [List.length_finRange] at this
        simp at this; omega
      have found : ∃ v, (match crosses with
          | true => scanMax (fun i => search (moves i)) (List.finRange count) none (max low (known key).1) (min high (known key).2) known
          | false => scanMin (fun i => search (moves i)) (List.finRange count) none (max low (known key).1) (min high (known key).2) known).1 = some v ∧
          Answers v (max low (known key).1) (min high (known key).2) (worth (.turn crosses key count moves)) ∧
          Right W (match crosses with
          | true => scanMax (fun i => search (moves i)) (List.finRange count) none (max low (known key).1) (min high (known key).2) known
          | false => scanMin (fun i => search (moves i)) (List.finRange count) none (max low (known key).1) (min high (known key).2) known).2 := by
        cases crosses
        · rw [worth]
          exact scanMin_answers (fun i => (worth_range W _ (hm i)).2) (fun i known low high hk hl => ih i (hm i) known low high hk hl) _ none _ 1 known hk window ⟨rfl, rfl, ne⟩
        · rw [worth]
          exact scanMax_answers (fun i => (worth_range W _ (hm i)).1) (fun i known low high hk hl => ih i (hm i) known low high hk hl) _ none _ (-1) known hk window ⟨rfl, rfl, ne⟩
      obtain ⟨v, e, ⟨a, b, c⟩, d⟩ := found
      rw [e, Option.getD_some]
      constructor
      · refine ⟨fun hv => a (hv.trans (le_max_left _ _)), fun hv => b ((min_le_left _ _).trans hv), fun hv hv' => ?_⟩
        rcases le_or_gt v (max low (known key).1) with h3 | h3
        · rcases le_max_iff.1 h3 with h4 | h4
          · exact absurd hv (not_lt.2 h4)
          · exact le_antisymm (h4.trans k1) (a h3)
        · rcases le_or_gt (min high (known key).2) v with h5 | h5
          · rcases min_le_iff.1 h5 with h4 | h4
            · exact absurd hv' (not_lt.2 h4)
            · exact le_antisymm (b h5) (k2.trans h4)
          · exact c h3 h5
      · intro key'
        by_cases hkey : key' = key
        · subst hkey
          simp only [Function.update_self]
          rw [← hW, learn]
          split_ifs with h3 h4
          · exact ⟨k1, le_min k2 (a h3)⟩
          · exact ⟨max_le k1 (b h4), k2⟩
          · have := c (not_le.1 h3) (not_le.1 h4)
            exact ⟨this.le, this.ge⟩
        · simp only [Function.update_of_ne hkey]; exact d key'
  | loop crosses p q ihp ihq =>
    cases crosses
    · obtain ⟨⟨a, b, c⟩, d⟩ := ihp h.1 known low high hk hl
      rw [search, worth]
      dsimp only
      split_ifs with h1
      · obtain ⟨⟨a', b', c'⟩, d'⟩ := ihq h.2 _ low (min high (search p known low high).1) d (lt_min hl h1)
        refine ⟨?_, d'⟩
        generalize (search p known low high).1 = x at *
        generalize (search q (search p known low high).2 low (min high x)).1 = y at *
        have hx : x < high → x = worth p := c h1
        have hy : y < min high x → low < y → y = worth q := fun h h' => c' h' h
        have big : min high x ≤ min x (worth p) := le_min (min_le_right _ _) (by
          rcases le_or_gt high x with h | h
          · exact (min_le_left _ _).trans (h.trans (b h))
          · rw [← hx h]; exact min_le_right _ _)
        refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
        · have : y ≤ low := by rcases min_le_iff.1 h with h | h <;> linarith
          rw [min_eq_right (this.trans h1.le)]; exact (min_le_right _ _).trans (a' this)
        · obtain ⟨h2, h3⟩ := le_min_iff.1 h
          have : min high x ≤ y := (min_le_left _ _).trans h3
          rw [min_eq_left h2] at this b'
          exact le_min ((min_le_left _ _).trans (b h2)) ((min_le_right _ _).trans (b' this))
        · obtain ⟨-, h2⟩ := lt_min_iff.1 h
          rcases le_or_gt (min high x) y with h3 | h3
          · have hxh : x < high := by
              rcases min_lt_iff.1 h' with h | h
              · exact h
              · by_contra hh; rw [min_eq_left (not_lt.1 hh)] at h3; linarith
            rw [min_eq_right hxh.le] at h3 b'
            rw [min_eq_left h3, ← hx hxh, min_eq_left (h3.trans (b' h3))]
          · rw [← hy h3 h2]; dsimp only; rw [min_eq_right (h3.le.trans (min_le_right _ _)), min_eq_right]
            exact h3.le.trans (big.trans (min_le_right _ _))
      · have h1' := not_lt.1 h1
        exact ⟨⟨fun _ => (min_le_left _ _).trans (a h1'), fun h => absurd (h.trans h1') (not_le.2 hl), fun h => absurd h h1⟩, d⟩
    · obtain ⟨⟨a, b, c⟩, d⟩ := ihp h.1 known low high hk hl
      rw [search, worth]
      dsimp only
      split_ifs with h1
      · obtain ⟨⟨a', b', c'⟩, d'⟩ := ihq h.2 _ (max low (search p known low high).1) high d (max_lt hl h1)
        refine ⟨?_, d'⟩
        generalize (search p known low high).1 = x at *
        generalize (search q (search p known low high).2 (max low x) high).1 = y at *
        have hx : low < x → x = worth p := fun h => c h h1
        have big : max x (worth p) ≤ max low x := max_le (le_max_right _ _) (by
          rcases le_or_gt x low with h | h
          · exact (a h).trans (le_max_right _ _)
          · rw [← hx h]; exact le_max_right _ _)
        refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
        · obtain ⟨h2, h3⟩ := max_le_iff.1 h
          rw [max_eq_left h2] at a'
          exact max_le ((a h2).trans (le_max_left _ _)) ((a' h3).trans (le_max_right _ _))
        · have : high ≤ y := by rcases le_max_iff.1 h with h | h <;> linarith
          rw [max_eq_right (h1.le.trans this)]; exact (b' this).trans (le_max_right _ _)
        · obtain ⟨-, h2⟩ := max_lt_iff.1 h'
          rcases le_or_gt y (max low x) with h3 | h3
          · have hxl : low < x := by
              rcases lt_max_iff.1 h with h | h
              · exact h
              · by_contra hh; rw [max_eq_left (not_lt.1 hh)] at h3; linarith
            rw [max_eq_right hxl.le] at h3 a'
            rw [max_eq_left h3, ← hx hxl, max_eq_left ((a' h3).trans h3)]
          · rw [← c' h3 h2]; dsimp only; rw [max_eq_right ((le_max_right _ _).trans h3.le), max_eq_right]
            exact (le_max_right _ _).trans (big.trans h3.le)
      · have h1' := not_lt.1 h1
        exact ⟨⟨fun h => absurd (h1'.trans h) (not_le.2 hl), fun _ => (b h1').trans (le_max_left _ _), fun _ h => absurd h h1⟩, d⟩
  | toss p q ihp ihq =>
    obtain ⟨⟨a, b, c⟩, d⟩ := ihp h.1 known (2 * low - 1) (2 * high + 1) hk (by linarith)
    obtain ⟨p1, p2⟩ := worth_range W p h.1
    obtain ⟨q1, q2⟩ := worth_range W q h.2
    rw [search, worth]
    dsimp only
    split_ifs with h1 h2
    · refine ⟨⟨fun _ => ?_, fun h => ?_, fun h => ?_⟩, d⟩
      · have := a (by linarith); linarith
      · linarith
      · linarith
    · refine ⟨⟨fun h => ?_, fun _ => ?_, fun _ h => ?_⟩, d⟩
      · linarith
      · have := b (by linarith); linarith
      · linarith
    · have e := c (by linarith [not_le.1 h1]) (by linarith [not_le.1 h2])
      obtain ⟨⟨a', b', c'⟩, d'⟩ := ihq h.2 _ (2 * low - (search p known (2 * low - 1) (2 * high + 1)).1) (2 * high - (search p known (2 * low - 1)
          (2 * high + 1)).1) d (by linarith)
      refine ⟨⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩, d'⟩
      · have := a' (by linarith); linarith
      · have := b' (by linarith); linarith
      · have := c' (by linarith) (by linarith); linarith

omit [DecidableEq K] in
/-- The empty table says nothing wrong. -/
theorem right_start {W : K → ℝ} (h : ∀ key, -1 ≤ W key ∧ W key ≤ 1) : Right W fun _ => (-1, 1) := h

/-- **`value` gives the worth** of a position, with whatever the table holds from earlier. -/
theorem value_exact (W : K → ℝ) (t : Tree K) (h : Fair W t) (known : Known K) (hk : Right W known) : (search t known (-1) 1).1 = worth t := by
  obtain ⟨⟨a, b, c⟩, -⟩ := search_answers W t h known (-1) 1 hk (by norm_num)
  obtain ⟨h1, h2⟩ := worth_range W t h
  rcases le_or_gt (search t known (-1) 1).1 (-1) with h3 | h3
  · exact le_antisymm (h3.trans h1) (a h3)
  · rcases le_or_gt 1 (search t known (-1) 1).1 with h4 | h4
    · exact le_antisymm (b h4) (h2.trans h4)
    · exact c h3 h4

/-- **`best` keeps a move exactly if it is as good as the best one.** For crosses it asks for the worth between a little below `top` and `top`, and for noughts
between `-top` and a little above. Any `least` below `top` would do. -/
theorem as_good (W : K → ℝ) (t : Tree K) (h : Fair W t) (known : Known K) (hk : Right W known) {least top : ℝ} (hl : least < top) :
    (top ≤ (search t known least top).1 ↔ top ≤ worth t) ∧ (top ≤ -(search t known (-top) (-least)).1 ↔ worth t ≤ -top) := by
  constructor
  · obtain ⟨⟨a, b, c⟩, -⟩ := search_answers W t h known least top hk hl
    refine ⟨fun h => h.trans (b h), fun h => ?_⟩
    by_contra hlt
    have hlt' := not_le.1 hlt
    rcases le_or_gt (search t known least top).1 least with h3 | h3
    · linarith [a h3]
    · linarith [c h3 hlt']
  · obtain ⟨⟨a, b, c⟩, -⟩ := search_answers W t h known (-top) (-least) hk (neg_lt_neg hl)
    refine ⟨fun h => (a (by linarith)).trans (by linarith), fun h => ?_⟩
    by_contra hlt
    have hlt' := not_le.1 hlt
    rcases le_or_gt (-least) (search t known (-top) (-least)).1 with h3 | h3
    · linarith [b h3]
    · linarith [c (by linarith) h3]

/-! ### The number of a position -/

/-- The sum in `#key`: a digit for each move in base 46, the first move last. No digit is 0. -/
def number : List ℕ → ℕ
  | [] => 0
  | d :: rest => (d + 1) + 46 * number rest

/-- **The same number means the same digits**, and as many of them. The pairs of squares have the numbers 0 to 44. -/
theorem number_same {l k : List ℕ} (hl : ∀ d ∈ l, d < 45) (hk : ∀ d ∈ k, d < 45) (h : number l = number k) : l = k := by
  induction l generalizing k with
  | nil => cases k with
    | nil => rfl
    | cons d k => rw [number, number] at h; omega
  | cons c l ih => cases k with
    | nil => rw [number, number] at h; omega
    | cons d k =>
      rw [number, number] at h
      have h1 := hl c List.mem_cons_self
      have h2 := hk d List.mem_cons_self
      have e : c = d := by omega
      subst e
      rw [ih (fun d hd => hl d (List.mem_cons_of_mem _ hd)) (fun d hd => hk d (List.mem_cons_of_mem _ hd)) (by omega)]

/-- `PAIR[a][b]`: the pairs `a ≤ b` in turn, whichever way round they are given. -/
def pair (a b : Fin 9) : ℕ := (min a b : Fin 9).val * 9 - (min a b : Fin 9).val * ((min a b : Fin 9).val - 1) / 2 - (min a b : Fin 9).val + (max a b : Fin 9).val

/-- `TURNS[s][i]`: the eight ways to turn and flip the board. -/
def turned (s : Fin 8) (i : Fin 9) : Fin 9 :=
  let (r, c) := (i.val / 3, i.val % 3)
  let (r, c) := if s.val.testBit 2 then (c, r) else (r, c)
  let r := if s.val.testBit 0 then 2 - r else r
  let c := if s.val.testBit 1 then 2 - c else c
  ⟨(3 * r + c) % 9, Nat.mod_lt _ (by norm_num)⟩

/-- `#key`: the least of the eight numbers. -/
def key (marks : List (Fin 9 × Fin 9)) : ℕ :=
  (List.finRange 8).foldl (fun k s => min k (number (marks.map fun p => pair (turned s p.1) (turned s p.2)))) (number (marks.map fun p => pair (turned 0 p.1)
      (turned 0 p.2)))

theorem pair_small : ∀ a b, pair a b < 45 := by decide

theorem pair_same : ∀ a b c d, pair a b = pair c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide

/-- A turn and a flip put each square in a place of its own, and the lines on lines. -/
theorem turned_injective : ∀ s, Function.Injective (turned s) := by
  intro s a b; revert s a b; decide

theorem key_mem (marks : List (Fin 9 × Fin 9)) : ∃ s, key marks = number (marks.map fun p => pair (turned s p.1) (turned s p.2)) := by
  have : ∀ (l : List (Fin 8)) (b : ℕ), (∃ s, b = number (marks.map fun p => pair (turned s p.1) (turned s p.2))) →
      ∃ s, l.foldl (fun k s => min k (number (marks.map fun p => pair (turned s p.1) (turned s p.2)))) b = number (marks.map fun p => pair (turned s p.1)
          (turned s p.2)) := by
    intro l
    induction l with
    | nil => exact fun b h => h
    | cons s l ih =>
      intro b h
      refine ih _ ?_
      rcases min_choice b (number (marks.map fun p => pair (turned s p.1) (turned s p.2))) with e | e
      · beta_reduce; rw [e]; exact h
      · exact ⟨s, e⟩
  exact this _ _ ⟨0, rfl⟩

/-- **Positions that share an entry in the table are the same board**, one or the other of them turned or flipped: move by move the same two squares, in either
order. -/
theorem key_same (marks others : List (Fin 9 × Fin 9)) (h : key marks = key others) : ∃ s t : Fin 8,
    List.Forall₂ (fun p q => (turned s p.1 = turned t q.1 ∧ turned s p.2 = turned t q.2) ∨ (turned s p.1 = turned t q.2 ∧ turned s p.2 =
        turned t q.1)) marks others := by
  obtain ⟨s, hs⟩ := key_mem marks
  obtain ⟨t, ht⟩ := key_mem others
  refine ⟨s, t, ?_⟩
  have e := number_same (fun d hd => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hd; exact pair_small _ _)
    (fun d hd => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hd; exact pair_small _ _) (hs.symm.trans (h.trans ht))
  clear hs ht h
  induction marks generalizing others with
  | nil => cases others with
    | nil => exact .nil
    | cons q others => simp at e
  | cons p marks ih => cases others with
    | nil => simp at e
    | cons q others =>
      simp only [List.map_cons, List.cons.injEq] at e
      exact .cons (pair_same _ _ _ _ e.1) (ih others e.2)

end QMKitChecks.GameSearch
