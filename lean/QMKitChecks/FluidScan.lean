import QMKitChecks.FluidLink

/-!
# One pass over the candidates in two pictures

The input `c i j` is a predicate, so the table of candidates need never
be kept. The inner loop counts a row, remembers its first hit and increments
the column counters for all hits. At the end of a row we keep at most one
provisional index pair. Only after every row is counted do we decide which
of these pairs to retain. An ambiguous row can still block another row.

The counts and the ordered list of pairs agree with `FluidLink`. Each pair
in the Cartesian product costs one predicate call, even if a sign test
alone rules it out. Storage here counts logical counter and pair slots,
excluding iteration, scalar temporaries, allocation and the input pictures.
-/

namespace QMKitChecks.FluidScan

variable {m n : ℕ}

/-- Local work on one row, sharing the column counters. `calls` counts
the number of entries tested so far. -/
structure Row (n : ℕ) where
  hits : ℕ
  first : Option (Fin n)
  right : Fin n → ℕ
  calls : ℕ

/-- Consult `p` exactly once. A second hit increments both counters,
preserving the first index until the final decision. -/
def visit (p : Fin n → Bool) (r : Row n) (j : Fin n) : Row n :=
  if p j then ⟨r.hits + 1, r.first.or (some j),
    fun k => r.right k + if j = k then 1 else 0, r.calls + 1⟩
  else { r with calls := r.calls + 1 }

/-- Invariant for any group of columns, also with an incoming partial row. -/
theorem row_count (p : Fin n → Bool) (js : List (Fin n)) (r : Row n) :
    let out := js.foldl (visit p) r
    out.hits = r.hits + (js.filter p).length ∧
    out.first = r.first.or (js.filter p).head? ∧
    (∀ k, out.right k = r.right k + if p k then js.count k else 0) ∧
    out.calls = r.calls + js.length := by
  induction js generalizing r with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons]
    obtain ⟨hits, first, right, calls⟩ := ih (visit p r j)
    refine ⟨?_, ?_, fun k => ?_, ?_⟩
    · rw [hits]
      cases h : p j <;> simp [visit, h]
      omega
    · rw [first]
      cases h : p j <;> cases v : r.first <;> simp [visit, h, v]
    · rw [right]
      by_cases e : j = k
      · subst k
        cases h : p j <;> simp [visit, h]
        omega
      · cases h : p j <;> simp [visit, h, e]
    · rw [calls]
      cases h : p j <;> simp [visit, h] <;> omega

/-- State between rows. Provisional pairs are stored in reverse order so
that adding a new one takes a single cons. -/
structure State (m n : ℕ) where
  left : Fin m → ℕ
  right : Fin n → ℕ
  provisional : List (Fin m × Fin n)
  calls : ℕ

def empty : State m n := ⟨fun _ => 0, fun _ => 0, [], 0⟩

variable (c : Fin m → Fin n → Bool)

/-- Start a fresh row and process all its columns. -/
def process (st : State m n) (i : Fin m) : State m n :=
  let out := (List.finRange n).foldl (visit (c i)) ⟨0, none, st.right, st.calls⟩
  let pairs := match out.first with
    | none => st.provisional
    | some j => (i, j) :: st.provisional
  ⟨fun k => if i = k then out.hits else st.left k, out.right, pairs, out.calls⟩

/-- A complete scan. No column count is used for acceptance during the scan. -/
def scan : State m n := (List.finRange m).foldl (process c) empty

private def firstPair (i : Fin m) : Option (Fin m × Fin n) :=
  ((List.finRange n).filter (c i)).head?.map (Prod.mk i)

private theorem process_eq (st : State m n) (i : Fin m) :
    (process c st i).left = (fun k => if i = k then FluidLink.before c i else st.left k) ∧
    (process c st i).right = (fun j => st.right j + if c i j then 1 else 0) ∧
    (process c st i).provisional.reverse = st.provisional.reverse ++ (firstPair c i).toList ∧
    (process c st i).calls = st.calls + n := by
  obtain ⟨hits, first, right, calls⟩ :=
    row_count (c i) (List.finRange n) ⟨0, none, st.right, st.calls⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [process, hits, Nat.zero_add]
    rfl
  · funext j
    simp only [process, right, List.count_finRange]
  · simp only [process, first, firstPair, Option.none_or]
    cases ((List.finRange n).filter (c i)).head? <;> simp
  · simp only [process, calls, List.length_finRange]


private theorem rows_count (is : List (Fin m)) (st : State m n) :
    let out := is.foldl (process c) st
    (∀ k, out.left k = if k ∈ is then FluidLink.before c k else st.left k) ∧
    (∀ j, out.right j = st.right j + (is.filter (fun i => c i j)).length) ∧
    out.provisional.reverse = st.provisional.reverse ++ is.filterMap (firstPair c) ∧
    out.calls = st.calls + is.length * n := by
  induction is generalizing st with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons]
    obtain ⟨hl, hr, hp, hc⟩ := ih (process c st i)
    obtain ⟨left, right, pairs, calls⟩ := process_eq c st i
    refine ⟨fun k => ?_, fun j => ?_, ?_, ?_⟩
    · rw [hl, left]
      by_cases e : i = k
      · subst k
        simp
      · simp [e, Ne.symm e]
    · rw [hr, right]
      cases h : c i j <;> simp [h]
      omega
    · rw [hp, pairs, List.append_assoc, List.filterMap_cons]
      cases firstPair c i <;> simp
    · rw [hc, calls, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- All row and column counts agree with the specification, even those
affected by candidates which will later be discarded. -/
theorem counts : (scan c).left = FluidLink.before c ∧ (scan c).right = FluidLink.after c := by
  obtain ⟨left, right, _⟩ := rows_count c (List.finRange m) empty
  constructor
  · funext i
    simp [scan, left, List.mem_finRange]
  · funext j
    unfold scan
    rw [right]
    simp only [empty, Nat.zero_add]
    rfl

/-- Each input pair is visited once, with one predicate call per visit. -/
theorem comparisons : (scan c).calls = m * n := by
  simpa only [empty, List.length_finRange, Nat.zero_add, scan]
    using (rows_count c (List.finRange m) empty).2.2.2

private theorem provisional :
    (scan c).provisional.reverse = (List.finRange m).filterMap (firstPair c) := by
  simpa only [empty, List.reverse_nil, List.nil_append, scan]
    using (rows_count c (List.finRange m) empty).2.2.1

/-- Delay acceptance until the last row, restoring the order of the first
picture. No call to `c` is needed in the final filter. -/
def finish (a : State m n) : List (Fin m × Fin n) :=
  a.provisional.reverse.filter fun p => a.left p.1 == 1 && a.right p.2 == 1

def links := finish (scan c)

/-- The final filter returns exactly the list in the specification, in order. -/
theorem links_eq : links c = FluidLink.links c := by
  unfold links finish
  rw [provisional, (counts c).1, (counts c).2, List.filter_filterMap]
  change _ = (List.finRange m).filterMap fun i =>
    (match (List.finRange n).filter (c i) with
     | [j] => if FluidLink.after c j = 1 then some j else none
     | _ => none).map (Prod.mk i)
  apply List.filterMap_congr
  intro i _
  unfold firstPair
  have row : FluidLink.before c i = ((List.finRange n).filter (c i)).length := rfl
  match heq : (List.finRange n).filter (c i) with
  | [] => rfl
  | [j] => rw [heq] at row; by_cases h : FluidLink.after c j = 1 <;> simp [h, row]
  | j :: k :: js => rw [heq] at row; simp [row]


/-- The vectorised implementation drops ambiguous rows from its provisional
list once their own contributions to every column count have been recorded.
This yields the same ordered pairs as retaining all first hits. -/
theorem filter_rows_first :
    let a := scan c
    ((a.provisional.reverse.filter fun p => a.left p.1 == 1).filter
      fun p => a.right p.2 == 1) = FluidLink.links c := by
  rw [← links_eq]
  simp only [links, finish, List.filter_filter, Bool.and_comm]

/-- Logical storage for the two counter arrays and the pending pairs.
A pair that stores its displacement still uses one record. -/
def slots (a : State m n) := m + n + a.provisional.length

/-- Even on a prefix of rows there is at most one provisional pair per
visited row. In particular the storage bound holds throughout the scan. -/
theorem storage (k : ℕ) :
    slots (((List.finRange m).take k).foldl (process c) empty) ≤ m + n + min k m := by
  let rows := (List.finRange m).take k
  have p := (rows_count c rows empty).2.2.1
  simp only [show (empty : State m n).provisional = [] by rfl, List.reverse_nil, List.nil_append] at p
  unfold slots
  apply Nat.add_le_add_left
  rw [← List.length_reverse, p]
  simpa only [rows, List.length_take, List.length_finRange] using
    List.length_filterMap_le (firstPair c) rows

/-- The final pass tests at most `m` provisional pairs, even if every
detection in the second picture was a candidate for every first detection. -/
theorem final_checks : (scan c).provisional.length ≤ m := by
  rw [← List.length_reverse, provisional]
  simpa only [List.length_finRange] using List.length_filterMap_le (firstPair c) (List.finRange m)

/-- Counting one call for every candidate test and one for every final
filter test, the total is at most `mn + m`. -/
theorem cost : (scan c).calls + (scan c).provisional.length ≤ m * n + m := by
  rw [comparisons]
  exact Nat.add_le_add_left (final_checks c) _

/-- The indices in either picture occur at most once, so the retained
list has at most the length of the smaller input. -/
theorem output_size : (links c).length ≤ min m n := by
  rw [links_eq]
  have earlier : ((FluidLink.links c).map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (FluidLink.links_ordered c).imp fun h => ne_of_lt h
  have later : ((FluidLink.links c).map Prod.snd).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply (FluidLink.links_ordered c).imp_of_mem
    rintro ⟨i, j⟩ ⟨k, l⟩ hi hk lt eq
    exact (ne_of_lt lt) ((FluidLink.matching hi hk).mpr eq)
  exact le_min (by simpa using earlier.length_le_card) (by simpa using later.length_le_card)

/-- Both empty pictures, or just one empty picture, need no comparisons
and give no links. -/
theorem empty_side (side : m = 0 ∨ n = 0) : (scan c).calls = 0 ∧ links c = [] := by
  have out := output_size c
  rw [comparisons, ← List.length_eq_zero_iff]
  rcases side with h | h <;> simp [h] at out ⊢ <;> exact out

-- First row blocked by a later ambiguous row. Only the third row makes
-- a mutual match, even though all three rows have a first candidate.
private def blocked (i : Fin 3) (j : Fin 4) : Bool :=
  (i == 0 && j == 0) || (i == 1 && (j == 0 || j == 1)) || (i == 2 && j == 2)

example :
    List.ofFn (scan blocked).left = [1, 2, 1] ∧
    List.ofFn (scan blocked).right = [2, 1, 1, 0] ∧
    (scan blocked).calls = 12 ∧ (scan blocked).provisional.reverse = [(0, 0), (1, 0), (2, 2)] ∧
    links blocked = [(2, 2)] := by decide

end QMKitChecks.FluidScan
