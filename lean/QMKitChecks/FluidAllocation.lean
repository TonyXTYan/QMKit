import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allocating an exact number of observations across windows

Each window admits two, three or four new pictures. Give a score for each
choice, including any negative scores. A window contributes the same score
regardless of choices elsewhere, and scores add. The best total at a given
cost is the largest attainable score, even if saving more can make it worse.

Start with zero score at cost zero and prepend windows from last to first.
With `n` windows already accounted for, slot `j` represents cost `2*n + j`.
Each old score gives three candidates in consecutive slots. The first two
slots of a partial row are the only ones a new candidate can overlap. This
allows a single pass using lists, without indexing into a row for each update.

`table` keeps scores only. `choose` also keeps a plan for each score, at an
additional storage cost. Both use the same recurrence. The interpretation
is an offline optimum, or an optimum for a supplied table of forecasts.
-/

namespace QMKitChecks.FluidAllocation

/-- The entry at `i` scores a choice of `2 + i` new pictures. -/
abbrev Window (R : Type*) := Fin 3 → R

/-- Each entry counts pictures above the compulsory two in its window. -/
abbrev Plan := List (Fin 3)

def extra : Plan → ℕ
  | [] => 0
  | i :: p => i.val + extra p

def cost (p : Plan) : ℕ := 2 * p.length + extra p

variable {R P : Type*}

def feasible (ws : List (Window R)) (b : ℕ) (p : Plan) : Prop :=
  p.length = ws.length ∧ cost p = b

/-- Scores are used with plans of the matching length. -/
def score [Zero R] [Add R] : List (Window R) → Plan → R
  | w :: ws, i :: p => w i + score ws p
  | _, _ => 0

/-- `P` holds either no information or a witness. Slots count old and
new rows together. They exclude inputs, the payload, the call stack,
scalar temporaries, bit lengths and allocator bookkeeping. -/
structure Table (R P : Type*) where
  cells : List (R × P)
  updates : ℕ
  comparisons : ℕ
  slots : ℕ
  deriving Repr

section
variable [LinearOrder R]

private def better (a b : R × P) := if a.1 < b.1 then b else a

private def overlap (a b : R × P) : List (R × P) → List (R × P)
  | [] => [a,b]
  | x :: [] => [better a x,b]
  | x :: y :: xs => better a x :: better b y :: xs

private structure Layer (R P : Type*) where
  cells : List (R × P)
  updates : ℕ
  comparisons : ℕ

variable [Add R] (tag : Fin 3 → P → P) (w : Window R)

private def candidate (i : Fin 3) (x : R × P) : R × P :=
  (w i + x.1, tag i x.2)

private def sweep : List (R × P) → Layer R P
  | [] => ⟨[], 0, 0⟩
  | x :: xs =>
    let rest := sweep xs
    let cells := candidate tag w 0 x ::
      overlap (candidate tag w 1 x) (candidate tag w 2 x) rest.cells
    ⟨cells, rest.updates + 3, rest.comparisons + (if rest.cells.isEmpty then 0 else 2)⟩

variable [Zero R] (base : P)

/-- The same scan can retain an optional witness alongside each best score. -/
def run : List (Window R) → Table R P
  | [] => ⟨[(0, base)], 0, 0, 1⟩
  | a :: ws =>
    let old := run ws
    let new := sweep tag a old.cells
    ⟨new.cells, old.updates + new.updates, old.comparisons + new.comparisons,
      max old.slots (old.cells.length + new.cells.length)⟩

/-- Only logical score slots are required when the payload is empty. -/
def table (ws : List (Window R)) : Table R Unit := run (fun _ _ => ()) () ws

private def entry (ws : List (Window R)) (b : ℕ) : Option (R × P) :=
  if 2 * ws.length ≤ b then (run tag base ws).cells[b - 2 * ws.length]? else none

/-- Best score at exactly `b` new pictures, or `none` if it is impossible. -/
def optimum (ws : List (Window R)) (b : ℕ) : Option R :=
  (entry (fun _ _ => ()) () ws b).map Prod.fst

/-- Also return one allocation attaining that score. -/
def choose (ws : List (Window R)) (b : ℕ) : Option (R × Plan) :=
  entry List.cons [] ws b

end

section Work

variable [LinearOrder R] [Add R]
variable (tag : Fin 3 → P → P) (w : Window R)

private theorem counts (x : R × P) (xs : List (R × P)) :
    let q := sweep tag w (x :: xs)
    q.cells.length = xs.length + 3 ∧ q.updates = 3 * (xs.length + 1) ∧
      q.comparisons = 2 * xs.length := by
  induction xs generalizing x with
  | nil => simp [sweep, overlap]
  | cons y ys ih =>
    obtain ⟨size, updates, comparisons⟩ := ih y
    rw [sweep]
    dsimp only
    generalize (sweep tag w (y :: ys)).cells = cs at *
    match cs with
    | [] | [_] => simp at size
    | _ :: _ :: _ => simp [overlap, updates, comparisons] at *; omega

variable [Zero R] (base : P)

/-- Score updates and comparisons in all the sweeps. The peak counts
two adjacent score rows. Indexing the final list and producing the input
scores are separate operations. -/
theorem work (ws : List (Window R)) :
    let q := run tag base ws
    let n := ws.length
    q.cells.length = 2*n+1 ∧ q.updates = 3*n^2 ∧ q.comparisons = 2*n*(n-1) ∧
      q.slots = max 1 (4*n) := by
  induction ws with
  | nil => simp [run]
  | cons a ws ih =>
    obtain ⟨size, updates, comparisons, slots⟩ := ih
    have new :
        let z := sweep tag a (run tag base ws).cells
        z.cells.length = 2*ws.length + 3 ∧ z.updates = 3*(2*ws.length + 1) ∧
        z.comparisons = 2*(2*ws.length) := by
      generalize (run tag base ws).cells = cs at *
      cases cs with
      | nil => simp at size
      | cons x xs =>
        have len : xs.length = 2*ws.length := by simpa using size
        simpa only [len] using counts tag a x xs
    obtain ⟨len, up, cmp⟩ := new
    rw [run]
    simp only [List.length_cons, len, size, up, cmp, updates, comparisons, slots]
    refine ⟨by omega, by ring, ?_, by omega⟩
    cases ws.length <;> simp; ring

end Work

section Maxima

variable [LinearOrder R]

/-- Represent the best possible entry. Both directions matter, since an
upper bound alone need not be attainable. -/
private def Best (possible : R × P → Prop) (out : Option (R × P)) : Prop :=
  (∀ x, out = some x → possible x) ∧
  (∀ x, possible x → ∃ y, out = some y ∧ x.1 ≤ y.1)

variable {S U : R × P → Prop} {u v : Option (R × P)}

private theorem Best.iff (h : Best S u) (hs : ∀ x, S x ↔ U x) : Best U u :=
  (funext fun x => propext (hs x)) ▸ h

private theorem keep (x : Option (R × P)) : Best (fun y => x = some y) x :=
  ⟨fun _ e => e, fun y e => ⟨y, e, le_rfl⟩⟩

private theorem compare_two (x y : R × P) :
    Best (fun z => x = z ∨ y = z) (some (better x y)) := by
  unfold better
  split
  · rename_i lt
    refine ⟨fun _ h => .inr (Option.some.inj h), ?_⟩
    rintro _ (rfl | rfl)
    · exact ⟨_, rfl, lt.le⟩
    · exact ⟨_, rfl, le_rfl⟩
  · rename_i ge
    refine ⟨fun _ h => .inl (Option.some.inj h), ?_⟩
    rintro _ (rfl | rfl)
    · exact ⟨_, rfl, le_rfl⟩
    · exact ⟨_, rfl, le_of_not_gt ge⟩

private theorem Best.combine (h : Best S u) (g : Best (fun x => U x ∨ u = some x) v) :
    Best (fun x => U x ∨ S x) v := by
  refine ⟨fun x e => (g.1 x e).imp_right (h.1 x), ?_⟩
  rintro x (hx | hx)
  · exact g.2 x (.inl hx)
  · obtain ⟨y, hy, xy⟩ := h.2 x hx
    obtain ⟨z, hz, yz⟩ := g.2 y (.inr hy)
    exact ⟨z, hz, xy.trans yz⟩

private theorem overlap_best (a b : R × P) (xs : List (R × P)) (j : ℕ) :
    Best (fun z => ((j = 0 ∧ a = z) ∨ (j = 1 ∧ b = z)) ∨ xs[j]? = some z)
      (overlap a b xs)[j]? := by
  match j, xs with
  | 0, [] => simpa [overlap] using keep (some a)
  | 0, [x] | 0, x :: _ :: _ => simpa [overlap] using compare_two a x
  | 1, [] | 1, [_] => simpa [overlap] using keep (some b)
  | 1, _ :: y :: _ => simpa [overlap] using compare_two b y
  | j+2, [] | j+2, [_] => simpa [overlap] using keep (R := R) (P := P) none
  | j+2, _ :: _ :: ys => simpa [overlap] using keep ys[j]?

variable [Add R] (tag : Fin 3 → P → P) (w : Window R)

private def Offer (xs : List (R × P)) (j : ℕ) (z : R × P) : Prop :=
  ∃ (i : Fin 3) (k : ℕ) (x : R × P), j = i.val + k ∧ xs[k]? = some x ∧ candidate tag w i x = z

private theorem sweep_best (xs : List (R × P)) (j : ℕ) :
    Best (Offer tag w xs j) (sweep tag w xs).cells[j]? := by
  induction xs generalizing j with
  | nil => simp [Best, Offer, sweep]
  | cons x xs ih =>
    cases j with
    | zero =>
      rw [sweep]
      simp only [List.getElem?_cons_zero]
      apply (keep _).iff
      intro z
      constructor
      · intro h
        exact ⟨0, 0, x, rfl, rfl, Option.some.inj h⟩
      · rintro ⟨i, k, y, e, hy, rfl⟩
        obtain rfl : k = 0 := by omega
        have : x = y := by simpa using hy
        rw [this, show i = 0 from Fin.ext (by simp; omega)]
    | succ j =>
      rw [sweep]
      simp only [List.getElem?_cons_succ]
      apply ((ih j).combine (overlap_best _ _ _ j)).iff
      intro z
      constructor
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨i, k, y, e, hy, rfl⟩)
        · exact ⟨1, 0, x, rfl, rfl, rfl⟩
        · exact ⟨2, 0, x, rfl, rfl, rfl⟩
        · exact ⟨i, k+1, y, by omega, by simpa using hy, rfl⟩
      · rintro ⟨i, k, y, e, hy, rfl⟩
        cases k with
        | zero =>
          obtain rfl : x = y := by simpa using hy
          obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          · exact .inl (.inl ⟨rfl, by rw [show i = 1 from Fin.ext (by simp; omega)]⟩)
          · exact .inl (.inr ⟨rfl, by rw [show i = 2 from Fin.ext (by simp; omega)]⟩)
        | succ k => exact .inr ⟨i, k, y, by omega, by simpa using hy, rfl⟩

end Maxima

section Correctness

variable [LinearOrder R] [AddCommMonoid R] [IsOrderedAddMonoid R]
variable (tag : Fin 3 → P → P) (base : P)

/-- At each slot the score and the accumulated payload both come from
one plan. Keeping a single maximiser in each predecessor slot is enough. -/
private theorem correct (ws : List (Window R)) (j : ℕ) :
    Best (fun z => ∃ p : Plan, p.length = ws.length ∧ extra p = j ∧
        (score ws p, p.foldr tag base) = z)
      (run tag base ws).cells[j]? := by
  induction ws generalizing j with
  | nil =>
    cases j with
    | zero => simpa [run, extra, score] using keep (some ((0 : R), base))
    | succ j => simp [Best, run, extra]
  | cons a ws ih =>
    have best := sweep_best tag a (run tag base ws).cells j
    constructor
    · intro z hz
      obtain ⟨i,k,x,e,hx,rfl⟩ := best.1 z hz
      obtain ⟨p,hp,ep,rfl⟩ := (ih k).1 x hx
      exact ⟨i :: p, by simp [hp], by simp [extra, ep, e], rfl⟩
    · rintro _ ⟨p, hp, ep, rfl⟩
      cases p with
      | nil => simp at hp
      | cons i p =>
        obtain ⟨y,hy,sy⟩ := (ih (extra p)).2 _ ⟨p, by simpa using hp, rfl, rfl⟩
        obtain ⟨z,hz,yz⟩ := best.2 (candidate tag a i y) ⟨i, extra p, y, ep.symm, hy, rfl⟩
        exact ⟨z, hz, (add_le_add_right sy (a i)).trans yz⟩

private theorem exact_budget (ws : List (Window R)) (b : ℕ) :
    Best (fun z => ∃ p : Plan, feasible ws b p ∧ (score ws p, p.foldr tag base) = z)
      (entry tag base ws b) := by
  unfold entry
  split
  · apply (correct _ _ _ _).iff
    intro z
    constructor
    · rintro ⟨p, len, e, rfl⟩
      exact ⟨p, ⟨len, by unfold cost; omega⟩, rfl⟩
    · rintro ⟨p, ⟨len, c⟩, rfl⟩
      exact ⟨p, len, by unfold cost at c; omega, rfl⟩
  · refine ⟨by simp, ?_⟩
    rintro _ ⟨p, ⟨len, c⟩, rfl⟩
    unfold cost at c
    omega

variable {ws : List (Window R)} {b : ℕ} {v : R} {p : Plan}

/-- The exact-budget optimum is attained and dominates every feasible plan. -/
theorem optimum_iff :
    optimum ws b = some v ↔
      (∃ p, feasible ws b p ∧ score ws p = v) ∧ (∀ q, feasible ws b q → score ws q ≤ v) := by
  have h := exact_budget (fun _ _ => ()) () ws b
  rw [optimum, Option.map_eq_some_iff]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨a, ha, rfl⟩ := h.1 x hx
    refine ⟨⟨a, ha, rfl⟩, fun q hq => ?_⟩
    obtain ⟨y, hy, val⟩ := h.2 _ ⟨q, hq, rfl⟩
    rw [← Option.some.inj (hx.symm.trans hy)] at val
    exact val
  · rintro ⟨⟨a, ha, rfl⟩, upper⟩
    obtain ⟨y, hy, val⟩ := h.2 _ ⟨a, ha, rfl⟩
    obtain ⟨q, hq, rfl⟩ := h.1 y hy
    exact ⟨_, hy, le_antisymm (upper _ hq) val⟩

/-- The second component of a returned pair is a plan for the same budget. -/
theorem choose_spec (chosen : choose ws b = some (v,p)) :
    feasible ws b p ∧ score ws p = v ∧ ∀ q, feasible ws b q → score ws q ≤ v := by
  have h := exact_budget List.cons ([] : Plan) ws b
  obtain ⟨a, ha, e⟩ := h.1 _ chosen
  simp at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨ha, rfl, fun q hq => ?_⟩
  obtain ⟨y, hy, val⟩ := h.2 _ ⟨q, hq, rfl⟩
  rw [← Option.some.inj (chosen.symm.trans hy)] at val
  exact val

omit [IsOrderedAddMonoid R] in
private theorem impossible (tag : Fin 3 → P → P) (base : P) (ws : List (Window R)) (b : ℕ) :
    entry tag base ws b = none ↔ b < 2*ws.length ∨ 4*ws.length < b := by
  unfold entry
  split
  · rw [List.getElem?_eq_none_iff, (work tag base ws).1]
    omega
  · simp only [true_iff]; omega

omit [IsOrderedAddMonoid R] in
theorem optimum_none : optimum ws b = none ↔ b < 2*ws.length ∨ 4*ws.length < b := by
  simp [optimum, impossible]

omit [IsOrderedAddMonoid R] in
theorem choose_none : choose ws b = none ↔ b < 2*ws.length ∨ 4*ws.length < b :=
  impossible _ _ _ _

theorem choose_score (ws : List (Window R)) (b : ℕ) :
    (choose ws b).map Prod.fst = optimum ws b := by
  cases h : choose ws b with
  | none => exact (optimum_none.mpr (choose_none.mp h)).symm
  | some answer =>
    obtain ⟨v,p⟩ := answer
    obtain ⟨hp, hv, upper⟩ := choose_spec h
    exact (optimum_iff.mpr ⟨⟨p,hp,hv⟩, upper⟩).symm

omit [IsOrderedAddMonoid R] in
/-- A single table answers all budgets by increasing slot number. -/
theorem table_index (ws : List (Window R)) (j : ℕ) :
    (table ws).cells[j]?.map Prod.fst = optimum ws (2 * ws.length + j) := by
  simp [table, optimum, entry]

end Correctness

section Witnesses
variable [LinearOrder R] [AddCommMonoid R] [IsOrderedAddMonoid R]

/-- If all the plans are requested, the final row has this many choices
when written out in full. The score-only `table` avoids this cost. -/
theorem witness_length (ws : List (Window R)) :
    let q := run List.cons ([] : Plan) ws
    (q.cells.map Prod.snd).flatten.length = (2*ws.length+1)*ws.length := by
  let q := run List.cons ([] : Plan) ws
  have len (x : R × Plan) (hx : x ∈ q.cells) : x.2.length = ws.length := by
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hx
    obtain ⟨p,hp,_,rfl⟩ := (correct List.cons ([] : Plan) ws j).1 x hj
    simpa using hp
  dsimp only
  rw [List.length_flatten, List.map_map]
  change (q.cells.map (fun x => x.2.length)).sum = _
  rw [List.map_congr_left (g := fun _ => ws.length) len, List.map_const', List.sum_replicate_nat]
  exact congrArg (· * ws.length) (work List.cons ([] : Plan) ws).1

end Witnesses

section Forecasts

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {ws forecast : List (Window R)} {δ v : R} {p : Plan} {b : ℕ}

/-- A pointwise bound on all three scores in every window, including
the alternatives that will not be used. -/
def Close (δ : R) (ws forecast : List (Window R)) : Prop :=
  List.Forall₂ (fun w f => ∀ i, |w i - f i| ≤ δ) ws forecast

theorem score_error (h : Close δ ws forecast) (len : p.length = ws.length) :
    |score ws p - score forecast p| ≤ ws.length * δ := by
  induction h generalizing p with
  | nil => simp [score]
  | cons h _ ih =>
    cases p with
    | nil => simp at len
    | cons i p =>
      rw [score, score, add_sub_add_comm, List.length_cons, Nat.cast_succ, add_mul, one_mul]
      exact (abs_add_le _ _).trans (by rw [add_comm _ δ]; exact add_le_add (h i) (ih (by simpa using len)))

/-- The selected plan guarantees the lower bound, while no feasible
plan can beat the upper bound. A target outside this interval is decided
without knowing any of the exact scores. -/
theorem guarantee (h : Close δ ws forecast) (chosen : choose forecast b = some (v,p)) :
    feasible ws b p ∧ v - ws.length * δ ≤ score ws p ∧
    ∀ q, feasible ws b q → score ws q ≤ v + ws.length * δ := by
  obtain ⟨hp, value, best⟩ := choose_spec chosen
  have len := List.Forall₂.length_eq h
  have fit : feasible ws b p := ⟨hp.1.trans len.symm, hp.2⟩
  refine ⟨fit, ?_, fun q hq => ?_⟩
  · have err := (abs_sub_le_iff.mp (score_error h fit.1)).2
    rw [value] at err
    exact sub_le_comm.mp err
  · have err := (abs_sub_le_iff.mp (score_error h hq.1)).1
    have upper := best q ⟨hq.1.trans len, hq.2⟩
    linarith only [err, upper]

/-- Regret compares the actual score of the selected plan with that of
any other plan at the same exact cost. This is conditional on the given
forecasts and needs no independence between their errors. -/
theorem regret (h : Close δ ws forecast) (chosen : choose forecast b = some (v,p))
    {q : Plan} (hq : feasible ws b q) :
    score ws q - score ws p ≤ 2 * ws.length * δ := by
  obtain ⟨_, lower, upper⟩ := guarantee h chosen
  linarith only [lower, upper q hq]

/-- The optimal score itself moves by at most one error allowance per
window, even if the maximising plan changes. -/
theorem optimum_error (h : Close δ ws forecast) {u : R} (best : optimum ws b = some u)
    (pred : optimum forecast b = some v) : |u - v| ≤ ws.length * δ := by
  rw [← choose_score, Option.map_eq_some_iff] at pred
  obtain ⟨⟨_,p⟩, pick, rfl⟩ := pred
  obtain ⟨hp, lower, upper⟩ := guarantee h pick
  obtain ⟨⟨q, hq, rfl⟩, maxp⟩ := optimum_iff.mp best
  rw [abs_le]
  constructor <;> linarith only [lower, upper q hq, maxp p hp]

/-- Two equally good forecasts can favour opposite allocations. In
this example the realised gap is exactly twice the total allowance. -/
theorem sharp_regret :
    let ws : List (Window ℤ) := [fun i => 1 - (i.val : ℤ), fun i => (i.val : ℤ) - 1]
    let est : List (Window ℤ) := [fun _ => 0, fun _ => 0]
    Close 1 ws est ∧ choose est 6 = some (0, [2,0]) ∧ optimum ws 6 = some 2 ∧
      2 - score ws [2,0] = 2 * (ws.length : ℤ) * 1 := by
  refine ⟨.cons (by decide) (.cons (by decide) .nil), by decide, by decide, by decide⟩

end Forecasts


section Orders

/-- Fill a four-unit window with gaps of one or two units. Two or four
pictures have just one order. Three pictures admit three orders, indexed
by the position of the long gap, starting at zero. -/
structure Menu (R : Type*) where
  two : R
  three : Fin 3 → R
  four : R

/-- Use the given order when spending three pictures. -/
def Menu.atOrder (m : Menu R) (order : Fin 3) : Window R :=
  fun i => if i = 1 then m.three order else if i = 0 then m.two else m.four

def windows (ms : List (Menu R)) (orders : List (Fin 3)) : List (Window R) :=
  List.zipWith Menu.atOrder ms orders

variable [LinearOrder R]

private def pick (f : Fin 3 → R) (i j : Fin 3) : Fin 3 :=
  if f i < f j then j else i

def Menu.preferred (m : Menu R) : Fin 3 := pick m.three (pick m.three 0 1) 2

/-- Compress the five alternatives to three scores before allocating. -/
def compress (ms : List (Menu R)) : List (Window R) :=
  windows ms (ms.map Menu.preferred)

private theorem pick_le (f : Fin 3 → R) (i j : Fin 3) :
    f i ≤ f (pick f i j) ∧ f j ≤ f (pick f i j) := by
  unfold pick
  split
  · rename_i h; exact ⟨h.le, le_rfl⟩
  · rename_i h; exact ⟨le_rfl, le_of_not_gt h⟩

theorem Menu.preferred_ge (m : Menu R) (j i : Fin 3) :
    m.atOrder j i ≤ m.atOrder m.preferred i := by
  unfold atOrder
  split
  · obtain ⟨a,b⟩ := pick_le m.three 0 1
    obtain ⟨c,d⟩ := pick_le m.three (pick m.three 0 1) 2
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact a.trans c
    · exact b.trans c
    · exact d
  · exact le_rfl

theorem compress_length (ms : List (Menu R)) : (compress ms).length = ms.length := by
  simp [compress, windows]

variable [AddCommMonoid R] [IsOrderedAddMonoid R]

private theorem compress_ge (ms : List (Menu R)) (orders : List (Fin 3))
    (h : orders.length = ms.length) (p : Plan) :
    score (windows ms orders) p ≤ score (compress ms) p := by
  induction ms generalizing orders p with
  | nil => simp [compress, windows]
  | cons m ms ih =>
    cases orders with
    | nil => simp at h
    | cons j js =>
      cases p with
      | nil => exact le_rfl
      | cons i p => exact add_le_add (m.preferred_ge j i) (ih js (by simpa using h) p)

variable {ms : List (Menu R)} {p q : Plan} {b : ℕ} {v : R}

/-- Maximising separately at cost three keeps the optimum over all
orders, since an order never influences a different window. -/
theorem order_optimal (chosen : choose (compress ms) b = some (v,p))
    {orders : List (Fin 3)} (len : orders.length = ms.length)
    (hq : feasible (windows ms orders) b q) : score (windows ms orders) q ≤ v := by
  have size : (windows ms orders).length = (compress ms).length := by
    simp [windows, len, compress_length]
  exact (compress_ge ms orders len q).trans
    ((choose_spec chosen).2.2 q ⟨hq.1.trans size, hq.2⟩)

end Orders

section OrderForecasts

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {ms estimates : List (Menu R)} {δ v : R} {p : Plan} {b : ℕ}

/-- All five alternatives must be within the allowance. Bounding only
the maximum score would overlook errors in the selected order. -/
def CloseMenus (δ : R) (ms estimates : List (Menu R)) : Prop :=
  List.Forall₂ (fun m e => ∀ j i, |m.atOrder j i - e.atOrder j i| ≤ δ) ms estimates

omit [IsStrictOrderedRing R] in
private theorem at_orders (h : CloseMenus δ ms estimates) (orders : List (Fin 3)) :
    Close δ (windows ms orders) (windows estimates orders) := by
  induction h generalizing orders with
  | nil => exact .nil
  | cons near _ ih =>
    cases orders with
    | nil => exact .nil
    | cons j js => exact .cons (near j) (ih js)

/-- Evaluate the order selected by the forecast, without replacing it
by the best order after the true scores become known. -/
theorem order_guarantee (h : CloseMenus δ ms estimates)
    (chosen : choose (compress estimates) b = some (v,p)) :
    let used := windows ms (estimates.map Menu.preferred)
    feasible used b p ∧ v - ms.length * δ ≤ score used p ∧
      ∀ orders q, orders.length = ms.length → feasible (windows ms orders) b q →
        score (windows ms orders) q ≤ v + ms.length * δ := by
  have size := List.Forall₂.length_eq h
  have chosenLen : (windows ms (estimates.map Menu.preferred)).length = ms.length := by
    simp [windows, size]
  obtain ⟨fit, lower, _⟩ := guarantee (at_orders h (estimates.map Menu.preferred)) chosen
  rw [chosenLen] at lower
  refine ⟨fit, lower, fun orders q len hq => ?_⟩
  have n : (windows ms orders).length = ms.length := by simp [windows, len]
  have valid : feasible (windows estimates orders) b q := by
    refine ⟨?_, hq.2⟩
    rw [hq.1, n]
    simp [windows, len, size]
  have upper := order_optimal chosen (len.trans size) valid
  have err := (abs_sub_le_iff.mp (score_error (at_orders h orders) hq.1)).1
  rw [n] at err
  linarith only [err, upper]

/-- Choosing both the order and the budget from the forecasts still
pays at most twice the total error allowance. -/
theorem order_regret (h : CloseMenus δ ms estimates)
    (chosen : choose (compress estimates) b = some (v,p))
    {orders : List (Fin 3)} (len : orders.length = ms.length)
    {q : Plan} (hq : feasible (windows ms orders) b q) :
    score (windows ms orders) q - score (windows ms (estimates.map Menu.preferred)) p ≤
      2 * ms.length * δ := by
  obtain ⟨_, lower, upper⟩ := order_guarantee h chosen
  linarith only [lower, upper orders q len hq]

end OrderForecasts


section Schedules

/-- A four-unit window admits exactly these gap lists. The first
argument is the number of pictures above two, the second picks the
position of the long gap when there are three pictures. -/
def block (i j : Fin 3) : List ℕ :=
  if i = 0 then [2,2] else if i = 2 then [1,1,1,1] else
  if j = 0 then [2,1,1] else if j = 1 then [1,2,1] else [1,1,2]

private theorem block_spec : ∀ i j : Fin 3,
    (block i j).length = 2 + i.val ∧ (block i j).sum = 4 ∧
      ∀ g ∈ block i j, g = 1 ∨ g = 2 := by decide

variable [LinearOrder R]

/-- Physical gaps for an allocation, in chronological order. -/
def order_gaps (ms : List (Menu R)) (p : Plan) : List ℕ :=
  (List.zipWith (fun m i => block i (Menu.preferred m)) ms p).flatten

/-- Actual observation times after the initial picture at time zero. -/
def order_times (ms : List (Menu R)) (p : Plan) : List ℕ :=
  ((order_gaps ms p).scanl (· + ·) 0).tail

private theorem gap_counts (ms : List (Menu R)) (p : Plan) (h : p.length = ms.length) :
    let gs := order_gaps ms p
    gs.length = cost p ∧ gs.sum = 4 * ms.length ∧ ∀ g ∈ gs, g = 1 ∨ g = 2 := by
  induction ms generalizing p with
  | nil =>
    obtain rfl : p = [] := by simpa using h
    simp [order_gaps, cost, extra]
  | cons m ms ih =>
    cases p with
    | nil => simp at h
    | cons i p =>
      obtain ⟨len, total, small⟩ := ih p (by simpa using h)
      obtain ⟨size, span, one⟩ := block_spec i m.preferred
      change (block i m.preferred ++ order_gaps ms p).length = _ ∧
        (block i m.preferred ++ order_gaps ms p).sum = _ ∧
        ∀ g ∈ block i m.preferred ++ order_gaps ms p, _
      simp only [List.length_append, List.sum_append, List.length_cons, size, span, len,
        total, List.mem_append, cost, extra]
      refine ⟨by omega, by omega, fun g hg => hg.elim (one g) (small g)⟩

private theorem clock (gs : List ℕ) (short : ∀ g ∈ gs, g = 1 ∨ g = 2) (s d : ℕ) :
    (gs.scanl (· + ·) s).IsChain (fun x y => x < y ∧ y ≤ x+2) ∧
      (gs.scanl (· + ·) s).getLastD d = s + gs.sum := by
  induction gs generalizing s d with
  | nil => simp
  | cons g gs ih =>
    have small := short g List.mem_cons_self
    obtain ⟨chain, last⟩ := ih (fun i hi => short i (List.mem_cons_of_mem _ hi)) (s+g) s
    rw [List.scanl_cons, List.getLastD_cons, last, List.sum_cons, Nat.add_assoc]
    refine ⟨chain.cons ?_, rfl⟩
    intro y hy
    simp at hy
    omega

private theorem full_times (ms : List (Menu R)) (p : Plan) :
    0 :: order_times ms p = (order_gaps ms p).scanl (· + ·) 0 := by
  unfold order_times
  cases order_gaps ms p <;> simp

variable [AddCommMonoid R] [IsOrderedAddMonoid R]
variable {ms : List (Menu R)} {b : ℕ} {v : R} {p : Plan}

/-- An allocation for a compressed menu is a strictly increasing
sampling schedule on the original time axis, including the empty case. -/
theorem order_schedule (chosen : choose (compress ms) b = some (v,p)) :
    let gs := order_gaps ms p
    let ts := order_times ms p
    gs.length = b ∧ gs.sum = 4 * ms.length ∧ (∀ g ∈ gs, g = 1 ∨ g = 2) ∧
      ts.length = b ∧ (0 :: ts).IsChain (fun s t => s < t ∧ t ≤ s+2) ∧
      ts.getLastD 0 = 4 * ms.length := by
  obtain ⟨len, paid⟩ := (choose_spec chosen).1
  obtain ⟨size, total, small⟩ := gap_counts ms p (len.trans (compress_length ms))
  obtain ⟨chain, last⟩ := clock _ small 0 0
  rw [← full_times, List.getLastD_cons, total, zero_add] at last
  rw [← full_times] at chain
  exact ⟨size.trans paid, total, small, by simp [order_times, size, paid], chain, last⟩

private theorem scan_suffix (left right : List ℕ) (s : ℕ) :
    right.scanl (· + ·) (s + left.sum) ⊆ (left ++ right).scanl (· + ·) s := by
  induction left generalizing s with
  | nil => simp
  | cons g gs ih =>
    rw [List.cons_append, List.scanl_cons, List.sum_cons, ← Nat.add_assoc]
    exact fun x h => List.mem_cons_of_mem _ (ih (s+g) h)

omit [IsOrderedAddMonoid R] [AddCommMonoid R] in
private theorem boundaries (ms : List (Menu R)) (p : Plan) (h : p.length = ms.length)
    (s i : ℕ) (hi : i ≤ ms.length) :
    s + 4*i ∈ (order_gaps ms p).scanl (· + ·) s := by
  induction ms generalizing s p i with
  | nil =>
    obtain rfl : i = 0 := by simpa using hi
    simp [order_gaps]
  | cons m ms ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      cases order_gaps (m :: ms) p <;> simp
    | succ i =>
      cases p with
      | nil => simp at h
      | cons c p =>
        apply scan_suffix (block c m.preferred) (order_gaps ms p) s
        rw [(block_spec c m.preferred).2.1, show s + 4*(i+1) = s + 4 + 4*i by omega]
        exact ih p (by simpa using h) _ _ (by simpa using hi)

/-- Every allocation observes all window boundaries, even when the
numbers of intervening observations vary from window to window. -/
theorem order_boundaries (chosen : choose (compress ms) b = some (v,p)) (i : ℕ)
    (hi : i ≤ ms.length) : 4*i ∈ 0 :: order_times ms p := by
  rw [full_times]
  have len := (choose_spec chosen).1.1.trans (compress_length ms)
  simpa using boundaries ms p len 0 i hi

end Schedules

section Targets

variable [LinearOrder R]

/-- Scan in order of budget. Better scores need not be monotone in the
number of pictures. The second component counts target comparisons. -/
private def search (target : R) : List (R × Unit) → Option ℕ × ℕ
  | [] => (none, 0)
  | x :: xs =>
    if target ≤ x.1 then (some 0, 1)
    else
      let rest := search target xs
      (rest.1.map Nat.succ, rest.2 + 1)

private theorem search_spec (t : R) (xs : List (R × Unit)) :
    (∀ j, (search t xs).1 = some j → ∃ x, xs[j]? = some x ∧ t ≤ x.1) ∧
    (∀ j x, xs[j]? = some x → t ≤ x.1 → ∃ i, (search t xs).1 = some i ∧ i ≤ j) ∧
    (search t xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [search]
  | cons x xs ih =>
    rw [search]
    split
    next h =>
      refine ⟨?_, fun j _ _ _ => ⟨0, rfl, Nat.zero_le j⟩, by simp⟩
      intro j hj
      obtain rfl : 0 = j := Option.some.inj hj
      exact ⟨x, rfl, h⟩
    next h =>
      refine ⟨?_, ?_, Nat.succ_le_succ ih.2.2⟩
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hj
        obtain ⟨y, hy, ht⟩ := ih.1 i hi
        exact ⟨y, by simpa using hy, ht⟩
      · intro j y hy ht
        cases j with
        | zero =>
          obtain rfl : x = y := Option.some.inj hy
          exact (h ht).elim
        | succ j =>
          obtain ⟨i, hi, le⟩ := ih.2.1 j y (by simpa using hy) ht
          exact ⟨i+1, by simp [hi], Nat.succ_le_succ le⟩

variable [AddCommMonoid R]

/-- The least number of pictures giving at least `t` total score,
or no answer if the target is impossible, and the extra comparisons. -/
def leastBudget (ws : List (Window R)) (t : R) : Option ℕ × ℕ :=
  let r := search t (table ws).cells
  (r.1.map (2 * ws.length + ·), r.2)

theorem search_work (ws : List (Window R)) (t : R) :
    (leastBudget ws t).2 ≤ 2 * ws.length + 1 :=
  (search_spec t (table ws).cells).2.2.trans_eq (work (fun _ _ => ()) () ws).1

def Meets (ws : List (Window R)) (t : R) (b : ℕ) : Prop :=
  ∃ p, feasible ws b p ∧ t ≤ score ws p

variable [IsOrderedAddMonoid R]

theorem leastBudget_spec (ws : List (Window R)) (t : R) :
    (∀ b, (leastBudget ws t).1 = some b → Meets ws t b) ∧
    (∀ b, Meets ws t b → ∃ k, (leastBudget ws t).1 = some k ∧ k ≤ b) := by
  have h := search_spec t (table ws).cells
  constructor
  · intro b hb
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨x, hx, ht⟩ := h.1 j hj
    have best : optimum ws (2 * ws.length + j) = some x.1 := by
      rw [← table_index, hx]
      rfl
    obtain ⟨p, hp, eq⟩ := (optimum_iff.mp best).1
    exact ⟨p, hp, ht.trans_eq eq.symm⟩
  · rintro b ⟨p, ⟨len, paid⟩, ht⟩
    obtain ⟨x, hx, le⟩ := (correct (fun _ _ => ()) () ws (extra p)).2 _ ⟨p, len, rfl, rfl⟩
    obtain ⟨i, hi, bound⟩ := h.2.1 (extra p) x hx (ht.trans le)
    exact ⟨2*ws.length+i, by simp [leastBudget, hi], by unfold cost at paid; omega⟩

theorem leastBudget_none (ws : List (Window R)) (t : R) :
    (leastBudget ws t).1 = none ↔ ∀ b, ¬ Meets ws t b := by
  constructor
  · intro h b met
    obtain ⟨k, hk, _⟩ := (leastBudget_spec ws t).2 b met
    simp [h] at hk
  · intro h
    cases pick : (leastBudget ws t).1 with
    | none => rfl
    | some b => exact (h b ((leastBudget_spec ws t).1 b pick)).elim

end Targets

section ForecastTargets

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {ws forecast : List (Window R)} {δ t : R} {b : ℕ}

/-- Searching with the error allowance subtracted yields a lower bound
on any budget that reaches the target. Failure rules out all budgets. -/
theorem budget_lower (h : Close δ ws forecast) (met : Meets ws t b) :
    ∃ k, (leastBudget forecast (t - ws.length * δ)).1 = some k ∧ k ≤ b := by
  obtain ⟨p, hp, ht⟩ := met
  apply (leastBudget_spec _ _).2 b
  have err := (abs_sub_le_iff.mp (score_error h hp.1)).1
  exact ⟨p, ⟨hp.1.trans (List.Forall₂.length_eq h), hp.2⟩, by linarith only [err, ht]⟩

/-- Searching with the allowance added gives a sufficient budget
and a forecast-selected plan meeting the true target, if found. -/
theorem budget_upper (h : Close δ ws forecast)
    (hit : (leastBudget forecast (t + ws.length * δ)).1 = some b) :
    ∃ v p, choose forecast b = some (v,p) ∧ feasible ws b p ∧ t ≤ score ws p := by
  obtain ⟨q, hq, ht⟩ := (leastBudget_spec _ _).1 b hit
  obtain ⟨⟨v,p⟩, chosen, upper⟩ :=
    (exact_budget List.cons ([] : Plan) forecast b).2 _ ⟨q, hq, rfl⟩
  obtain ⟨fit, lower, _⟩ := guarantee h chosen
  refine ⟨v, p, chosen, fit, ?_⟩
  have le : t + ws.length * δ ≤ v := ht.trans upper
  linarith only [lower, le]

end ForecastTargets

end QMKitChecks.FluidAllocation
