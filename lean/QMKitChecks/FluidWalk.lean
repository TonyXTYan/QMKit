import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic

/-!
# Walking the segments of a vortex line

A segment has a starting point and an end, both keys for face centres.
`order` lists its starting points in the order of the retained cells.
`next x` gives the other end and is read only at a remaining key. Lists
model the membership and deletion operations on that dictionary.

The first pass starts wherever no segment arrives. The second scans the
same keys again, skipping those already consumed. It closes each loop from
its first remaining segment in cell order. Every reported path includes
the terminal point, repeating the starting point for a loop.

Key uniqueness at each end is a hypothesis on the supplied segments.
The counting model charges successful pops and key visits. It says nothing
about the costs of implementing those operations by lists or hash tables.
-/

namespace QMKitChecks.FluidWalk

variable {V : Type*}

/-- `used` is the list of popped keys. The last insertion is the point
at which the next lookup failed. -/
structure Path (V : Type*) where
  used : List V
  stop : V
  deriving Repr

def Path.points (p : Path V) : List V := p.used ++ [p.stop]

def Path.start (p : Path V) := p.used.headD p.stop

/-- The complete list of points is the start followed by the successive
destinations. In particular this is a nonempty chain of segments. -/
def Path.Follows (p : Path V) (next : V → V) : Prop :=
  p.used ≠ [] ∧ p.points = p.start :: p.used.map next

structure Pass (V : Type*) where
  out : List (Path V)
  rest : List V
  deriving Repr

variable [DecidableEq V] (next : V → V)

/-- Follow and remove one edge at a time. A budget equal to the number
of live keys suffices, including when a circuit closes on itself. -/
def follow : ℕ → List V → V → Path V × List V
  | 0, keys, x => (⟨[], x⟩, keys)
  | n+1, keys, x =>
    if x ∈ keys then
      let (p, rest) := follow n (keys.erase x) (next x)
      (⟨x :: p.used, p.stop⟩, rest)
    else (⟨[], x⟩, keys)

/-- All removed keys are accounted for, and the terminal point is absent
from the remaining dictionary. This proves that the fuel is sufficient. -/
theorem follow_spec (n : ℕ) (keys : List V) (x : V) (enough : keys.length ≤ n) :
    let (p, rest) := follow next n keys x
    (p.used ++ rest).Perm keys ∧ p.stop ∉ rest ∧ p.points = x :: p.used.map next ∧
      (x ∈ keys → ∃ tail, p.used = x :: tail) := by
  induction n generalizing keys x with
  | zero =>
    have : keys = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst keys
    simp [follow, Path.points]
  | succ n ih =>
    rw [follow]
    by_cases hx : x ∈ keys
    · rw [ite_eq_left hx]
      have small : (keys.erase x).length ≤ n := by
        rw [List.length_erase_of_mem hx]
        omega
      have spec := ih _ (next x) small
      cases eq : follow next n (keys.erase x) (next x) with
      | mk p rest =>
        rw [eq] at spec
        obtain ⟨perm, stop, chain, _⟩ := spec
        refine ⟨(perm.cons x).trans (List.perm_cons_erase hx).symm, stop, ?_, fun _ => ⟨_, rfl⟩⟩
        exact congrArg (x :: ·) chain
    · simp [hx, Path.points]

/-- Interface of one successful walk. -/
structure Taken (keys : List V) (x : V) (p : Path V) (rest : List V) : Prop where
  perm : (p.used ++ rest).Perm keys
  stop : p.stop ∉ rest
  chain : p.Follows next
  start : p.start = x

private theorem taken (keys : List V) (x : V) (hx : x ∈ keys) :
    let (p, rest) := follow next keys.length keys x
    Taken next keys x p rest := by
  have spec := follow_spec next keys.length keys x (Nat.le_refl _)
  cases eq : follow next keys.length keys x with
  | mk p rest =>
    rw [eq] at spec
    obtain ⟨perm, stop, chain, head⟩ := spec
    obtain ⟨tail, ht⟩ := head hx
    have hs : p.start = x := by simp [Path.start, ht]
    exact ⟨perm, stop, ⟨by simp [ht], hs.symm ▸ chain⟩, hs⟩

/-- Scan a fixed list of candidate starts, skipping consumed keys. -/
def sweep : List V → List V → Pass V
  | [], keys => ⟨[], keys⟩
  | x :: xs, keys =>
    if x ∈ keys then
      let (p, rest) := follow next keys.length keys x
      let tail := sweep xs rest
      ⟨p :: tail.out, tail.rest⟩
    else sweep xs keys

/-- Original source keys with no incoming segment, in cell order. -/
def free (order : List V) : List V := order.filter fun x => decide (x ∉ order.map next)

def first (order : List V) := sweep next (free next order) order

def second (order : List V) := sweep next order (first next order).rest

def traces (order : List V) := (first next order).out ++ (second next order).out

def paths (order : List V) := (traces next order).map Path.points


section
omit [DecidableEq V]
variable {next} {keys rest : List V} {x : V} {p : Path V}

private theorem Path.Follows.head (h : p.Follows next) :
    ∃ t, p.used = p.start :: t ∧ p.used.map next = t ++ [p.stop] := by
  obtain ⟨ne, eq⟩ := h
  cases u : p.used with
  | nil => contradiction
  | cons y ys =>
    have hstart : p.start = y := by simp [Path.start, u]
    rw [Path.points, u, hstart, List.cons_append] at eq
    exact ⟨ys, by rw [hstart], (List.cons.inj eq).2.symm⟩

private theorem Taken.start_mem (t : Taken next keys x p rest) : x ∈ p.used := by
  obtain ⟨s, eq, _⟩ := t.chain.head
  simp [eq, t.start]

private theorem Taken.sub (t : Taken next keys x p rest) : rest ⊆ keys :=
  fun _ h => t.perm.subset (List.mem_append_right _ h)

private theorem Taken.pop (t : Taken next keys x p rest) (nd : keys.Nodup) : x ∉ rest := by
  have h := List.nodup_append.mp (t.perm.nodup_iff.mpr nd)
  exact fun hx => h.2.2 x t.start_mem x hx rfl

private theorem Taken.nd (t : Taken next keys x p rest) (nd : keys.Nodup) : rest.Nodup :=
  (List.nodup_append.mp (t.perm.nodup_iff.mpr nd)).2.1

end

/-- The popped sources followed by the remaining sources permute the
input keys. A requested start is never left behind. -/
theorem sweep_spec (todo keys : List V) (nd : keys.Nodup) :
    let a := sweep next todo keys
    (a.out.flatMap Path.used ++ a.rest).Perm keys ∧
    (a.out.map Path.start).Sublist todo ∧
    (∀ p ∈ a.out, p.Follows next) ∧
    (∀ x ∈ a.rest, x ∉ todo) := by
  induction todo generalizing keys with
  | nil => simp [sweep]
  | cons x xs ih =>
    rw [sweep]
    by_cases hx : x ∈ keys
    · rw [ite_eq_left hx]
      have t := taken next keys x hx
      cases eq : follow next keys.length keys x with
      | mk p rest =>
        rw [eq] at t
        change Taken next keys x p rest at t
        obtain ⟨perm, starts, lines, gone⟩ := ih rest (t.nd nd)
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.flatMap_cons, List.append_assoc]
          exact (perm.append_left _).trans t.perm
        · simp only [List.map_cons, t.start]
          exact starts.cons_cons x
        · exact fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ t.chain) (lines _)
        · intro y hy mem
          rcases List.mem_cons.mp mem with rfl | hm
          · exact t.pop nd (perm.subset (List.mem_append_right _ hy))
          · exact gone _ hy hm
    · rw [ite_eq_right hx]
      obtain ⟨perm, starts, lines, gone⟩ := ih keys nd
      refine ⟨perm, starts.cons x, lines, ?_⟩
      intro y hy mem
      rcases List.mem_cons.mp mem with rfl | hm
      · exact hx (perm.subset (List.mem_append_right _ hy))
      · exact gone _ hy hm

/-- Propagate an invariant on the live dictionary through a pass. -/
private theorem sweep_inv {P : List V → Prop} {Q : Path V → Prop} (todo keys : List V)
    (inv : P keys)
    (step : ∀ x ∈ todo, ∀ live p rest, P live → Taken next live x p rest → P rest ∧ Q p) :
    P (sweep next todo keys).rest ∧ ∀ p ∈ (sweep next todo keys).out, Q p := by
  induction todo generalizing keys with
  | nil => simp [sweep, inv]
  | cons x xs ih =>
    have smaller := fun i hi => step i (List.mem_cons_of_mem x (a := i) (l := xs) hi)
    rw [sweep]
    by_cases hx : x ∈ keys
    · rw [ite_eq_left hx]
      have t := taken next keys x hx
      cases eq : follow next keys.length keys x with
      | mk p rest =>
        rw [eq] at t
        obtain ⟨post, qp⟩ := step x List.mem_cons_self keys p rest inv t
        obtain ⟨fin, lines⟩ := ih rest post smaller
        exact ⟨fin, fun _ h => (List.mem_cons.mp h).elim (fun e => e.symm ▸ qp) (lines _)⟩
    · rw [ite_eq_right hx]
      exact ih keys inv smaller


section
omit [DecidableEq V]
variable {next} {keys rest : List V} {x : V} {p : Path V}

private theorem remainder {used : List V} (h : (used ++ rest).Perm keys) (nd : keys.Nodup)
    (i : V) : i ∈ rest ↔ i ∈ keys ∧ i ∉ used := by
  constructor
  · intro hi
    have nr := List.nodup_append.mp (h.nodup_iff.mpr nd)
    exact ⟨h.subset (List.mem_append_right _ hi), fun hu => nr.2.2 _ hu _ hi rfl⟩
  · exact fun hi => (List.mem_append.mp (h.symm.subset hi.1)).resolve_left hi.2

private theorem Taken.map_perm (t : Taken next keys x p rest) :
    (p.used.map next ++ rest.map next).Perm (keys.map next) := by
  simpa only [List.map_append] using t.perm.map next

-- The terminal point has a predecessor. If it was a key in the live
-- dictionary, that key must have been consumed at the very first step.
private theorem Taken.ending (t : Taken next keys x p rest) (nd : (keys.map next).Nodup) :
    p.stop ∈ keys.map next ∧ (p.stop ∈ keys → p.stop = x) := by
  obtain ⟨xs, a, b⟩ := t.chain.head
  have nd' := (List.nodup_append.mp (t.map_perm.nodup_iff.mpr nd)).1
  rw [b] at nd'
  refine ⟨t.map_perm.subset (List.mem_append_left _ (by simp [b])), ?_⟩
  intro h
  have hs := (List.mem_append.mp (t.perm.symm.subset h)).resolve_right t.stop
  rw [a, t.start] at hs
  exact (List.mem_cons.mp hs).resolve_right fun hm =>
    (List.nodup_append.mp nd').2.2 _ hm _ List.mem_cons_self rfl

/-- Inside the live part of the original dictionary an interior vertex
still has both of its incident edges, or neither. -/
private structure Stable (next : V → V) (order live : List V) : Prop where
  sub : live ⊆ order
  src : live.Nodup
  dst : (live.map next).Nodup
  both : ∀ i ∈ order, i ∈ order.map next → (i ∈ live ↔ i ∈ live.map next)

private theorem open_step {order : List V} (s : Stable next order keys)
    (hx : x ∉ order.map next) (t : Taken next keys x p rest) :
    Stable next order rest ∧ p.start ∉ order.map next ∧ p.stop ∉ order := by
  obtain ⟨target, closes⟩ := t.ending s.dst
  have entered := List.map_subset next s.sub target
  have outside : p.stop ∉ order := by
    intro h
    have eq := closes ((s.both _ h entered).mpr target)
    exact hx (eq ▸ entered)
  refine ⟨⟨t.sub.trans s.sub, t.nd s.src, (List.nodup_append.mp (t.map_perm.nodup_iff.mpr s.dst)).2.1,
    ?_⟩, t.start.symm ▸ hx, outside⟩
  intro i hi dest
  rw [remainder t.perm s.src, remainder t.map_perm s.dst, s.both i hi dest]
  obtain ⟨xs, a, b⟩ := t.chain.head
  have ne : i ≠ x := fun eq => hx (eq ▸ dest)
  have ne' : i ≠ p.stop := fun eq => outside (eq ▸ hi)
  rw [b, a, t.start]
  simp [ne, ne']

private theorem closed_step (nd : keys.Nodup) (balanced : (keys.map next).Perm keys)
    (t : Taken next keys x p rest) :
    (rest.map next).Perm rest ∧ p.stop = p.start := by
  obtain ⟨target, closes⟩ := t.ending (balanced.nodup_iff.mpr nd)
  have eq := (closes (balanced.subset target)).trans t.start.symm
  have cycle : (p.used.map next).Perm p.used := by
    obtain ⟨xs, a, b⟩ := t.chain.head
    rw [b, a, eq]
    exact List.perm_append_comm
  refine ⟨(List.perm_append_left_iff p.used).mp ?_, eq⟩
  exact (cycle.symm.append_right _).trans (t.map_perm.trans (balanced.trans t.perm.symm))

end

variable {next} {order : List V}

/-- The first pass gives open paths from a point with no predecessor to
a point with no successor. The remaining keys permute their own targets. -/
theorem first_pass (src : order.Nodup) (dst : (order.map next).Nodup) :
    let a := first next order
    a.rest.Nodup ∧ (a.rest.map next).Perm a.rest ∧
      ∀ p ∈ a.out, p.start ∉ order.map next ∧ p.stop ∉ order := by
  have inv : Stable next order order :=
    ⟨List.Subset.refl _, src, dst, fun _ hi ht => iff_of_true hi ht⟩
  obtain ⟨h, lines⟩ := sweep_inv next (P := Stable next order)
    (Q := fun p => p.start ∉ order.map next ∧ p.stop ∉ order)
    (free next order) order inv (fun x hx _ _ _ s t =>
      open_step s (of_decide_eq_true (List.mem_filter.mp hx).2) t)
  have gone := (sweep_spec next (free next order) order src).2.2.2
  refine ⟨h.src, List.Perm.symm (List.Subperm.perm_of_length_le
    (List.subperm_of_subset h.src ?_) (by simp)), lines⟩
  intro i hi
  have hm := h.sub hi
  apply (h.both _ hm ?_).mp hi
  by_contra bad
  exact gone _ hi (List.mem_filter.mpr ⟨hm, decide_eq_true bad⟩)

/-- Every path from the second pass repeats its starting point at the end. -/
theorem second_pass (src : order.Nodup) (dst : (order.map next).Nodup) :
    ∀ p ∈ (second next order).out, p.stop = p.start := by
  obtain ⟨nd, h, _⟩ := first_pass src dst
  refine (sweep_inv next (P := fun l => l.Nodup ∧ (l.map next).Perm l)
    (Q := fun p => p.stop = p.start) order (first next order).rest ⟨nd, h⟩ ?_).2
  intro _ _ _ _ _ inv t
  obtain ⟨bal, eq⟩ := closed_step inv.1 inv.2 t
  exact ⟨⟨t.nd inv.1, bal⟩, eq⟩


private theorem rest_subset (next : V → V) (src : order.Nodup) :
    (first next order).rest ⊆ order :=
  fun _ h => (sweep_spec next (free next order) order src).1.subset (List.mem_append_right _ h)

private theorem rest_nodup (next : V → V) (src : order.Nodup) :
    (first next order).rest.Nodup :=
  (List.nodup_append.mp ((sweep_spec next (free next order) order src).1.nodup_iff.mpr src)).2.1

/-- Every source was popped, even without assuming unique destinations. -/
theorem exhausted (next : V → V) (src : order.Nodup) : (second next order).rest = [] := by
  obtain ⟨perm, _, _, done⟩ := sweep_spec next order _ (rest_nodup next src)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  exact done _ hx (rest_subset next src (perm.subset (List.mem_append_right _ hx)))

/-- The concatenated lists of successful removals are a permutation of
the original keys. In particular no two paths consume the same segment. -/
theorem consumed (next : V → V) (src : order.Nodup) :
    ((traces next order).flatMap Path.used).Perm order := by
  have f := (sweep_spec next (free next order) order src).1
  have g := (sweep_spec next order _ (rest_nodup next src)).1
  change ((first next order).out.flatMap Path.used ++ (first next order).rest).Perm order at f
  change ((second next order).out.flatMap Path.used ++ (second next order).rest).Perm _ at g
  rw [exhausted next src, List.append_nil] at g
  rw [traces, List.flatMap_append]
  exact (g.append_left _).trans f

/-- Every list contains one or more segments and follows their directions. -/
theorem follows (next : V → V) (src : order.Nodup) :
    ∀ p ∈ traces next order, p.Follows next := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact (sweep_spec next (free next order) order src).2.2.1 _ h
  · exact (sweep_spec next order _ (rest_nodup next src)).2.2.1 _ h

omit [DecidableEq V] in
private theorem consecutive {p : Path V} (h : p.Follows next) :
    p.points.zip p.points.tail = p.used.map (fun x => (x, next x)) := by
  have tail : p.points.tail = p.used.map next := by rw [h.2]; rfl
  rw [tail, Path.points]
  generalize p.used = l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Read the directed edges straight off the returned point lists.
Each original directed segment occurs exactly once. -/
theorem edges (next : V → V) (src : order.Nodup) :
    ((paths next order).flatMap (fun l => l.zip l.tail)).Perm
      (order.map (fun x => (x, next x))) := by
  have h := (consumed next src).map (fun x => (x, next x))
  rw [List.map_flatMap] at h
  rw [paths, List.flatMap_map]
  have eq : (traces next order).flatMap (fun p => p.points.zip p.points.tail) =
      (traces next order).flatMap (fun p => p.used.map fun x => (x, next x)) := by
    apply List.flatMap_congr
    exact fun p hp => consecutive (follows next src p hp)
  rw [eq]
  exact h

/-- The first pass emits every free key as a start in cell order, with
no extra starts. This equality needs only unique keys. -/
theorem open_order (next : V → V) (src : order.Nodup) :
    (first next order).out.map Path.start = free next order := by
  obtain ⟨perm, sub, lines, skipped⟩ := sweep_spec next (free next order) order src
  apply sub.eq_of_length
  refine Nat.le_antisymm sub.length_le (List.subperm_of_subset
    (List.Nodup.sublist (show (free next order).Sublist order from List.filter_sublist) src) ?_).length_le
  intro x hx
  obtain ⟨hx', no⟩ := List.mem_filter.mp hx
  have hx'' := (List.mem_append.mp (perm.symm.subset hx')).resolve_right fun r => skipped _ r hx
  obtain ⟨p, hp, used⟩ := List.mem_flatMap.mp hx''
  have eq := (lines p hp).2
  have point : x ∈ p.points := List.mem_append_left _ used
  rw [eq] at point
  rcases List.mem_cons.mp point with first | later
  · exact List.mem_map.mpr ⟨p, hp, first.symm⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp later
    have hk' := perm.subset (List.mem_append_left _ (List.mem_flatMap.mpr ⟨p, hp, hk⟩))
    exact False.elim (of_decide_eq_true no (List.mem_map_of_mem hk'))

/-- A suffix beginning at the emitted start still contains every key of
that path. For distinct keys, that start is the earliest in cell order. -/
def Earliest (todo : List V) (p : Path V) : Prop :=
  ∃ pre post, todo = pre ++ p.start :: post ∧ p.used ⊆ p.start :: post

private theorem earliest (next : V → V) (todo keys : List V) (nd : keys.Nodup) (sub : keys ⊆ todo) :
    ∀ p ∈ (sweep next todo keys).out, Earliest todo p := by
  induction todo generalizing keys with
  | nil => simp [sweep]
  | cons x xs ih =>
    have lift : ∀ p, Earliest xs p → Earliest (x :: xs) p := by
      rintro p ⟨a, l, h, u⟩
      exact ⟨x :: a, l, by rw [h]; rfl, u⟩
    rw [sweep]
    by_cases hx : x ∈ keys
    · rw [ite_eq_left hx]
      have t := taken next keys x hx
      cases eq : follow next keys.length keys x with
      | mk p rest =>
        rw [eq] at t
        change Taken next keys x p rest at t
        have ss : rest ⊆ xs := by
          intro y hy
          exact (List.mem_cons.mp (sub (t.sub hy))).resolve_left fun h => t.pop nd (h ▸ hy)
        intro q hq
        rcases List.mem_cons.mp hq with rfl | later
        · refine ⟨[], xs, by simp [t.start], ?_⟩
          rw [t.start]
          exact fun _ h => sub (t.perm.subset (List.mem_append_left _ h))
        · exact lift q (ih rest (t.nd nd) ss q later)
    · rw [ite_eq_right hx]
      have ss : keys ⊆ xs := fun _ h =>
        (List.mem_cons.mp (sub h)).resolve_left fun e => hx (e ▸ h)
      exact fun q hq => lift _ (ih keys nd ss q hq)

/-- Loops are ordered by their first segment and each is traversed
from the earliest segment belonging to it. -/
theorem loop_order (next : V → V) (src : order.Nodup) :
    ((second next order).out.map Path.start).Sublist order ∧
      ∀ p ∈ (second next order).out, Earliest order p :=
  ⟨(sweep_spec next order _ (rest_nodup next src)).2.1,
    earliest next order _ (rest_nodup next src) (rest_subset next src)⟩


/-- All popped sources are distinct, both within a path and between
different paths. A loop thus repeats its start exactly once at the end. -/
theorem distinct (next : V → V) (src : order.Nodup) :
    (∀ p ∈ traces next order, p.used.Nodup) ∧
    (traces next order).Pairwise (fun p q => p.used.Disjoint q.used) :=
  List.nodup_flatMap.mp ((consumed next src).nodup_iff.mpr src)

/-- Even the last point of an open path has not been seen in that path. -/
theorem open_simple (src : order.Nodup) (dst : (order.map next).Nodup)
    {p : Path V} (hp : p ∈ (first next order).out) : p.points.Nodup := by
  have mem : p ∈ traces next order := List.mem_append_left _ hp
  have out := ((first_pass src dst).2.2 _ hp).2
  refine List.nodup_append.mpr ⟨(distinct next src).1 p mem, by simp, ?_⟩
  intro a ha b hb eq
  obtain rfl := List.mem_singleton.mp hb
  subst a
  exact out ((consumed next src).subset (List.mem_flatMap.mpr ⟨p, mem, ha⟩))

/-- Number of successful pops recorded during the walks. -/
def pops (next : V → V) (order : List V) := ((traces next order).flatMap Path.used).length

/-- Every segment is removed once. -/
theorem pop_count (next : V → V) (src : order.Nodup) :
    pops next order = order.length := (consumed next src).length_eq

omit [DecidableEq V] in
private theorem lengths (l : List (Path V)) (h : ∀ p ∈ l, p.used ≠ []) :
    l.length ≤ (l.flatMap Path.used).length ∧
    (l.map Path.points).flatten.length = (l.flatMap Path.used).length + l.length := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨bound, count⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have pos := List.length_pos_of_ne_nil (h p List.mem_cons_self)
    simp only [List.length_cons, List.flatMap_cons, List.length_append, List.map_cons,
      List.flatten_cons, Path.points, List.length_nil]
    omega

/-- For E segments and P paths, P ≤ E and the output has exactly E + P
points. This counts repeated endpoints too. -/
theorem output_size (next : V → V) (src : order.Nodup) :
    (paths next order).length ≤ order.length ∧
      (paths next order).flatten.length = order.length + (paths next order).length := by
  have h := lengths (traces next order) fun p hp => (follows next src p hp).1
  rw [(consumed next src).length_eq] at h
  simp only [paths, List.length_map]
  exact h

/-- Charge one dictionary test per candidate start per pass, one successful
pop per edge and one terminal miss per path. The fixed incoming-set filter
can additionally be computed by one scan of the original start keys. -/
def probes (next : V → V) (order : List V) :=
  (free next order).length + order.length + pops next order + (paths next order).length

theorem probe_bound (next : V → V) (src : order.Nodup) :
    probes next order ≤ 4 * order.length := by
  have starts : (free next order).length ≤ order.length := List.length_filter_le _ _
  have size := (output_size next src).1
  rw [probes, pop_count next src]
  omega

-- The first segment in cell order belongs to a loop. A later segment
-- begins the open path, and the first loop encountered closes before the
-- self-loop. The algorithm never needs to read the value at key 9.
private def fixture (x : ℕ) := match x with
  | 4 => 2
  | 2 => 4
  | 5 => 3
  | 3 => 9
  | _ => x

example : paths fixture [4, 3, 8, 2, 5] = [[5, 3, 9], [4, 2, 4], [8, 8]] ∧
    pops fixture [4, 3, 8, 2, 5] = 5 ∧ paths fixture [] = [] := by decide

end QMKitChecks.FluidWalk
