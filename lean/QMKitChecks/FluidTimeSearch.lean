import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive time intervals with shared frames

Read two endpoints. If the spatial search resolves the interval, keep it.
Otherwise request one new frame at the midpoint and search the left and
right halves in order, passing the midpoint to both. At zero remaining
depth keep even an unresolved interval. The output lists frames in time
order and contains every leaf, including failures.

The decision may use masks and any spatial tests. The bounds count frame
requests, calls to that decision and simultaneous calls in depth-first
evaluation. They exclude the cost of a spatial test and the report storage.
Time arithmetic is exact.
-/
namespace QMKitChecks.FluidTimeSearch

structure Slab (R : Type*) where
  lo : R
  hi : R
  resolved : Bool
  deriving Repr, DecidableEq

structure Report (R : Type*) where
  leaves : List (Slab R)
  frames : List R
  tests : ℕ
  stack : ℕ
  deriving Repr, DecidableEq

variable {R α : Type*} [Field R]
variable (read : R → α) (resolve : R → R → α → α → Bool)

private def leaf (a b : R) (ok : Bool) : Report R := ⟨[⟨a,b,ok⟩], [], 1, 1⟩

private def splitAt (m : R) (l r : Report R) : Report R :=
  ⟨l.leaves ++ r.leaves, l.frames ++ m :: r.frames,
    l.tests + r.tests + 1, max l.stack r.stack + 1⟩

/-- Internal reports list newly requested frames only. Recursion decreases
the depth allowance separately for each child. -/
private def run : ℕ → R → R → α → α → Report R
  | 0, a, b, u, v => leaf a b (resolve a b u v)
  | d+1, a, b, u, v =>
    if resolve a b u v then leaf a b true
    else
      let m := (a+b)/2
      let w := read m
      splitAt m (run d a m u w) (run d m b w v)

def search (d : ℕ) (a b : R) : Report R :=
  let inner := run read resolve d a b (read a) (read b)
  { inner with frames := a :: (inner.frames ++ [b]) }

/-- Unresolved time remains in the total. -/
theorem duration (d : ℕ) (a b : R) :
    ((search read resolve d a b).leaves.map fun p => p.hi-p.lo).sum = b-a := by
  induction d generalizing a b with
  | zero => simp [search, run, leaf]
  | succ d ih =>
    simp only [search] at ih ⊢
    rw [run]
    split
    · simp [leaf]
    · simp only [splitAt, List.map_append, List.sum_append, ih]
      ring

variable [LinearOrder R]

/-- Every physical time in the original interval belongs to a reported
leaf. The midpoint of a split belongs to both neighbouring intervals. -/
theorem cover (d : ℕ) {a b t : R} (lo : a ≤ t) (hi : t ≤ b) :
    ∃ p ∈ (search read resolve d a b).leaves, p.lo ≤ t ∧ t ≤ p.hi := by
  induction d generalizing a b with
  | zero => simp [search, run, leaf, lo, hi]
  | succ d ih =>
    simp only [search] at ih ⊢
    rw [run]
    split
    · simp [leaf, lo, hi]
    · rcases le_total t ((a+b)/2) with h | h
      · obtain ⟨p,hp,k⟩ := ih lo h
        exact ⟨p, List.mem_append_left _ hp, k⟩
      · obtain ⟨p,hp,k⟩ := ih h hi
        exact ⟨p, List.mem_append_right _ hp, k⟩

variable [IsStrictOrderedRing R]

/-- Each label is the decision on the corresponding actual frames.
Any unresolved leaf has the full depth and hence the minimum duration. -/
theorem decision {d : ℕ} {a b : R} {p : Slab R}
    (hp : p ∈ (search read resolve d a b).leaves) :
    p.resolved = resolve p.lo p.hi (read p.lo) (read p.hi) ∧
      (p.resolved = false → (p.hi-p.lo) * 2^d = b-a) := by
  induction d generalizing a b with
  | zero =>
    simp [search, run, leaf] at hp
    subst p
    simp
  | succ d ih =>
    simp only [search] at ih hp
    rw [run] at hp
    split at hp
    · rename_i ok
      simp [leaf] at hp
      subst p
      simp [ok]
    · rcases List.mem_append.mp hp with h | h
      · obtain ⟨decision,width⟩ := ih h
        exact ⟨decision, fun bad => by rw [pow_succ, ← mul_assoc, width bad]; ring⟩
      · obtain ⟨decision,width⟩ := ih h
        exact ⟨decision, fun bad => by rw [pow_succ, ← mul_assoc, width bad]; ring⟩

private def Ordered (a b : R) (xs : List R) : Prop :=
  (∀ t ∈ xs, a < t ∧ t < b) ∧ xs.Pairwise (· < ·)

omit [Field R] [IsStrictOrderedRing R] in
private theorem ordered_split {a b m : R} {l r : List R}
    (am : a < m) (mb : m < b) (hl : Ordered a m l) (hr : Ordered m b r) :
    Ordered a b (l ++ m :: r) := by
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact ⟨(hl.1 t h).1, (hl.1 t h).2.trans mb⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨am,mb⟩
    exact ⟨am.trans (hr.1 t h).1, (hr.1 t h).2⟩
  · refine List.pairwise_append.mpr ⟨hl.2, List.pairwise_cons.mpr
      ⟨fun t ht => (hr.1 t ht).1,hr.2⟩,?_⟩
    intro t ht u hu
    rcases List.mem_cons.mp hu with rfl | h
    · exact (hl.1 t ht).2
    exact (hl.1 t ht).2.trans (hr.1 u h).1

private theorem counts (d : ℕ) {a b : R} (h : a < b) :
    let q := run read resolve d a b (read a) (read b)
    Ordered a b q.frames ∧ q.frames.length + 1 = q.leaves.length ∧
    q.leaves.length ≤ 2^d ∧ q.tests + 1 = 2*q.leaves.length ∧ q.stack ≤ d+1 := by
  induction d generalizing a b with
  | zero => simp [run, leaf, Ordered]
  | succ d ih =>
    rw [run]
    split
    · have pos := Nat.one_le_pow d 2 (by decide)
      simp [leaf, Ordered, pow_succ]
      omega
    · have am : a < (a+b)/2 := by linarith
      have mb : (a+b)/2 < b := by linarith
      obtain ⟨l,lf,ll,lt,ls⟩ := ih am
      obtain ⟨r,rf,rl,rt,rs⟩ := ih mb
      refine ⟨ordered_split am mb l r, ?_⟩
      simp only [splitAt, List.length_append, List.length_cons, pow_succ]
      omega

/-- With distinct endpoints, each new time is read exactly once. The
number of active recursive calls includes the leaf currently tested. -/
theorem work (d : ℕ) {a b : R} (h : a < b) :
    let q := search read resolve d a b
    q.frames.Nodup ∧ q.frames.length = q.leaves.length + 1 ∧
    q.frames.length ≤ 2^d + 1 ∧ q.tests + 1 = 2*q.leaves.length ∧ q.stack ≤ d+1 := by
  obtain ⟨ord,frames,leaves,tests,stack⟩ := counts read resolve d h
  refine ⟨?_, ?_, ?_, tests, stack⟩
  · apply List.Pairwise.nodup (r := (· < ·))
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨ord.2, by simp, ?_⟩⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact (ord.1 x hx).1
      simpa [List.mem_singleton.mp hx] using h
    · intro x hx y hy
      rw [List.mem_singleton.mp hy]
      exact (ord.1 x hx).2
  · simp [search, frames]
  · simp only [search, List.length_cons, List.length_append, List.length_nil]
    omega

/-- A mask in the first half forces refinement there. The second half is
resolved immediately. No frame at time 3/4 is needed. -/
theorem masked_half :
    let q := search (fun t : ℚ => decide (t < 1/2)) (fun _ _ u v => !(u || v)) 2 0 1
    q.frames = [0,1/4,1/2,1] ∧
    q.leaves = [⟨0,1/4,false⟩, ⟨1/4,1/2,false⟩, ⟨1/2,1,true⟩] ∧
    q.tests = 5 ∧ q.stack = 3 := by
  decide +kernel

end QMKitChecks.FluidTimeSearch
