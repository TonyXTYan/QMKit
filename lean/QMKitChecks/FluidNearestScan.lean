import QMKitChecks.FluidNearest

/-!
# Reciprocal nearest links in one pass

Each read of a pair gives either no candidate or one cost. The same
cost updates both a row and a column. A tied minimum retains its cost
but has no winner. Even a row that ends in a tie can block a column.

The scan visits the rows and columns in descending order, as in the
separate minimum scans. It stores two vectors of summaries. Only when every pair has
been examined do we check that the two winners agree. The resulting
ordered links and the candidate counts agree with the specification
that scans the two directions separately.

The resource bounds count pair reads, final lookups and logical
records. They exclude preparing the pictures, the work inside a
single read, iteration indices, scalar temporaries and allocation.
-/

namespace QMKitChecks.FluidNearestScan

variable {R ι : Type*} {m n : ℕ}

/-- One counter and one minimum. The index is absent at a tie. -/
structure Summary (R ι : Type*) where
  count : ℕ
  best : FluidNearest.Best R ι

def Summary.winner (s : Summary R ι) : Option ι := s.best.bind Prod.snd

/-- A fixed number of records, even when every pair is a candidate. -/
structure State (R : Type*) (m n : ℕ) where
  left : Vector (Summary R (Fin n)) m
  right : Vector (Summary R (Fin m)) n
  calls : ℕ

def empty : State R m n :=
  ⟨Vector.replicate m ⟨0, none⟩, Vector.replicate n ⟨0, none⟩, 0⟩

/-- The scan keeps one summary record per detection throughout.
There is no matrix of distances or candidates. -/
def slots (a : State R m n) := a.left.toArray.size + a.right.toArray.size

theorem storage (a : State R m n) : slots a = m + n := by
  rw [slots, a.left.size_toArray, a.right.size_toArray]

variable [LinearOrder R]

/-- Incorporate one possible match, including it in the count even if
its cost is too high to win. -/
def observe (i : ι) (v : Option R) (s : Summary R ι) : Summary R ι :=
  match v with
  | none => s
  | some r => ⟨s.count + 1, FluidNearest.visit (fun _ => r) i s.best⟩

variable (read : Fin m → Fin n → Option R)

/-- Read the pair once. Update both ends before advancing. -/
def visit (i : Fin m) (j : Fin n) (a : State R m n) : State R m n :=
  let v := read i j
  ⟨a.left.set i.val (observe j v a.left[i.val]),
    a.right.set j.val (observe i v a.right[j.val]), a.calls + 1⟩

def row (i : Fin m) (a : State R m n) : State R m n :=
  (List.finRange n).foldr (visit read i) a

def stream : State R m n := (List.finRange m).foldr (row read) empty

private def reduce (p : ι → Option R) (xs : List ι) (s : Summary R ι) :=
  xs.foldr (fun i => observe i (p i)) s

private theorem sweep (i : Fin m) {js : List (Fin n)} (hj : js.Nodup) (a : State R m n) :
    let out := js.foldr (visit read i) a
    (∀ k : Fin m, out.left[k.val] =
      if i = k then reduce (read k) js a.left[k.val] else a.left[k.val]) ∧
    (∀ l : Fin n, out.right[l.val] =
      if l ∈ js then observe i (read i l) a.right[l.val] else a.right[l.val]) ∧
    out.calls = a.calls + js.length := by
  induction js with
  | nil => simp [reduce]
  | cons j js ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp hj
    obtain ⟨left, right, calls⟩ := ih rest
    refine ⟨fun k => ?_, fun l => ?_, ?_⟩
    · by_cases h : i = k
      · subst k
        simp [visit, left, reduce]
      · have ne : i.val ≠ k.val := fun e => h (Fin.ext e)
        simp [visit, left, h, ne]
    · by_cases h : j = l
      · subst l
        simp [visit, right, fresh]
      · have ne : j.val ≠ l.val := fun e => h (Fin.ext e)
        simp [visit, right, ne, Ne.symm h]
    · simp [visit, calls, Nat.add_assoc]

private theorem passes {is : List (Fin m)} (hi : is.Nodup) (a : State R m n) :
    let out := is.foldr (row read) a
    (∀ k : Fin m, out.left[k.val] =
      if k ∈ is then reduce (read k) (List.finRange n) a.left[k.val] else a.left[k.val]) ∧
    (∀ l : Fin n, out.right[l.val] =
      reduce (fun i => read i l) is a.right[l.val]) ∧
    out.calls = a.calls + is.length * n := by
  induction is with
  | nil => simp [reduce]
  | cons i is ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp hi
    obtain ⟨left, right, calls⟩ := ih rest
    obtain ⟨hl, hr, hc⟩ := sweep read i (List.nodup_finRange n) (is.foldr (row read) a)
    refine ⟨fun k => ?_, fun l => ?_, ?_⟩
    · by_cases h : i = k
      · subst k
        simp [row, hl, left, fresh]
      · simp [row, hl, left, h, Ne.symm h]
    · simp [row, hr, right, List.mem_finRange, reduce]
    · simp [row, hc, calls, Nat.add_mul, Nat.add_assoc]

/-- The same bound on reads applies to any prefix of the computation,
with one charge per pair even when all candidates are rejected. -/
theorem pair_reads (is : List (Fin m)) (h : is.Nodup) :
    (is.foldr (row read) empty).calls = is.length * n := by
  simpa only [empty, Nat.zero_add] using (passes read h empty).2.2

private theorem reduce_eq (p : ι → Bool) (d : ι → R) (xs : List ι) (s : Summary R ι) :
    reduce (fun j => if p j then some (d j) else none) xs s =
      ⟨s.count + (xs.filter p).length, (xs.filter p).foldr (FluidNearest.visit d) s.best⟩ := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [reduce, List.foldr_cons] at *
    rw [ih]
    cases h : p i
    · simp [h, observe]
    · simp [h, observe, Nat.add_assoc]
      cases (xs.filter p).foldr (FluidNearest.visit d) s.best with
      | none => rfl
      | some pair => cases pair; rfl

variable (c : Fin m → Fin n → Bool) (d : Fin m → Fin n → R)

/-- Read the mask and, on a hit, supply the cost. A geometric implementation
can form the displacement once and use it for both decisions. -/
def scan : State R m n := stream (fun i j => if c i j then some (d i j) else none)

theorem stream_eq (h : ∀ i j, read i j = if c i j then some (d i j) else none) :
    stream read = scan c d := by
  rw [show read = _ from funext fun i => funext (h i)]
  rfl

private theorem summaries :
    (∀ i : Fin m, (scan c d).left[i.val] =
      ⟨FluidLink.before c i, ((List.finRange n).filter (c i)).foldr
        (FluidNearest.visit (d i)) none⟩) ∧
    (∀ j : Fin n, (scan c d).right[j.val] =
      ⟨FluidLink.after c j, ((List.finRange m).filter (fun i => c i j)).foldr
        (FluidNearest.visit (fun i => d i j)) none⟩) := by
  obtain ⟨left, right, _⟩ :=
    passes (fun i j => if c i j then some (d i j) else none) (List.nodup_finRange m) empty
  constructor
  · intro i
    unfold scan stream
    rw [left, ite_eq_left (List.mem_finRange i), reduce_eq (c i) (d i)]
    simp only [empty, Vector.getElem_replicate, Nat.zero_add]
    rfl
  · intro j
    unfold scan stream
    rw [right, reduce_eq (fun i => c i j) (fun i => d i j)]
    simp only [empty, Vector.getElem_replicate, Nat.zero_add]
    rfl

/-- Every candidate contributes to both counts, including candidates
that were displaced by a lower cost or tied for the minimum. -/
theorem counts :
    (∀ i : Fin m, (scan c d).left[i.val].count = FluidLink.before c i) ∧
    (∀ j : Fin n, (scan c d).right[j.val].count = FluidLink.after c j) :=
  ⟨fun i => congrArg Summary.count ((summaries c d).1 i),
   fun j => congrArg Summary.count ((summaries c d).2 j)⟩

/-- Each direction gives precisely the strict minimum from a separate
scan, or no index when the candidate list is empty or tied. -/
theorem winners :
    (∀ i : Fin m, (scan c d).left[i.val].winner = FluidNearest.winner (c i) (d i)) ∧
    (∀ j : Fin n, (scan c d).right[j.val].winner =
      FluidNearest.winner (fun i => c i j) (fun i => d i j)) :=
  ⟨fun i => congrArg Summary.winner ((summaries c d).1 i),
   fun j => congrArg Summary.winner ((summaries c d).2 j)⟩

/-- A single lookup at the proposed other end decides reciprocity. -/
def partner (a : State R m n) (i : Fin m) : Option (Fin n) :=
  a.left[i.val].winner.filter fun j => a.right[j.val].winner == some i

theorem partner_eq (i : Fin m) : partner (scan c d) i = FluidNearest.partner c d i := by
  simp only [partner, (winners c d).1, (winners c d).2, FluidNearest.partner]

/-- The result counts the row inspections and the column lookups separately. -/
structure Output (m n : ℕ) where
  pairs : List (Fin m × Fin n)
  rows : ℕ
  checks : ℕ

def check (a : State R m n) (i : Fin m) (out : Output m n) : Output m n :=
  match a.left[i.val].winner with
  | none => ⟨out.pairs, out.rows + 1, out.checks⟩
  | some j =>
    let pairs := if a.right[j.val].winner == some i then (i,j) :: out.pairs else out.pairs
    ⟨pairs, out.rows + 1, out.checks + 1⟩

def collect (a : State R m n) (is : List (Fin m)) : Output m n :=
  is.foldr (check a) ⟨[], 0, 0⟩

def finish (a : State R m n) : Output m n := collect a (List.finRange m)

def links := (finish (scan c d)).pairs

omit [LinearOrder R] in
private theorem collect_spec (a : State R m n) (is : List (Fin m)) :
    (collect a is).pairs = is.filterMap (fun i => (partner a i).map (Prod.mk i)) ∧
    (collect a is).rows = is.length ∧
    (collect a is).checks = (is.filter fun i => a.left[i.val].winner.isSome).length := by
  induction is with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨pairs, rows, checks⟩ := ih
    rw [show collect a (i :: is) = check a i (collect a is) from rfl]
    rw [List.filterMap_cons]
    cases h : a.left[i.val].winner with
    | none => simp [check, partner, h, pairs, rows, checks]
    | some j =>
      by_cases test : a.right[j.val].winner = some i <;>
        simp [check, partner, h, test, pairs, rows, checks, Option.filter]

/-- The complete list agrees in input order, including non-square and
empty pictures. -/
theorem links_eq : links c d = FluidNearest.links c d := by
  simp only [links, finish, (collect_spec _ _).1, partner_eq, FluidNearest.links]

/-- Swapping the two pictures gives all the reversed pairs, now ordered
by the input indices of the second picture. -/
theorem transpose (i : Fin m) (j : Fin n) :
    (i,j) ∈ links c d ↔ (j,i) ∈ links (fun j i => c i j) (fun j i => d i j) := by
  simp only [links_eq, FluidNearest.mem_links_iff, and_comm]

/-- Exactly one pair read for every cell of the rectangular input. -/
theorem comparisons : (scan c d).calls = m * n := by
  simp only [scan, stream, pair_reads _ _ (List.nodup_finRange _), List.length_finRange]

/-- Every row is inspected once. A column is consulted for that row
exactly when the row has a unique nearest candidate. -/
theorem final_lookups :
    (finish (scan c d)).rows = m ∧
    (finish (scan c d)).checks =
      ((List.finRange m).filter fun i => (FluidNearest.winner (c i) (d i)).isSome).length := by
  simp only [finish, (collect_spec _ _).2.1, (collect_spec _ _).2.2, List.length_finRange,
    (winners c d).1, and_self]

theorem final_checks : (finish (scan c d)).checks ≤ m := by
  rw [(final_lookups c d).2]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

/-- Pair reads and reciprocity tests. -/
theorem cost : (scan c d).calls + (finish (scan c d)).checks ≤ m * n + m := by
  rw [comparisons]
  exact Nat.add_le_add_left (final_checks c d) _

/-- Including the row inspections adds exactly one charge per row. -/
theorem work :
    let out := finish (scan c d)
    (scan c d).calls + out.rows + out.checks ≤ m * n + 2 * m := by
  have h := final_checks c d
  simp only [comparisons, (final_lookups c d).1]
  omega

theorem output_size : (links c d).length ≤ min m n := by
  rw [links_eq]
  have earlier : ((FluidNearest.links c d).map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (FluidNearest.ordered c d).imp fun h => ne_of_lt h
  have later : ((FluidNearest.links c d).map Prod.snd).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (FluidNearest.ordered c d).imp_of_mem
    rintro ⟨i,j⟩ ⟨k,l⟩ hi hk lt eq
    exact (ne_of_lt lt) ((FluidNearest.matching hi hk).mpr eq)
  exact le_min (by simpa using earlier.length_le_card) (by simpa using later.length_le_card)

/-- Including the output pairs accumulated during any part of the
final pass still requires only linearly many records. -/
theorem storage_with_output {is : List (Fin m)} (h : is.Sublist (List.finRange m)) :
    slots (scan c d) + (collect (scan c d) is).pairs.length ≤ m + n + min m n := by
  rw [storage]
  apply Nat.add_le_add_left
  have maxPairs := output_size c d
  unfold links finish at maxPairs
  rw [(collect_spec _ _).1] at maxPairs ⊢
  exact (h.filterMap _).length_le.trans maxPairs

-- In column zero a strict improvement replaces a tie. In column
-- one the tie survives, even though both rows prefer that column.
example :
    let s := scan (fun _ _ => true) (![![1,4], ![2,1], ![2,1]] : Fin 3 → Fin 2 → ℕ)
    s.calls = 6 ∧ slots s = 5 ∧ s.right[0].winner = some 0 ∧ s.right[1].winner = none ∧
    (finish s).checks = 3 ∧ (finish s).pairs = [(0,0)] := by decide

end QMKitChecks.FluidNearestScan
