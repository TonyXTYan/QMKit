import QMKitChecks.FluidNearestScan
import QMKitChecks.FluidSchedule

/-!
# Following periodic detections within a comparison budget

The geometric reader computes the two wrapped displacements once per
input pair. It uses their squared norm for both selection and ordering.
On real inputs the links therefore agree with those defined using
the actual distance. On rational inputs the same reader is executable.

The serial scan sends the current list of links to a consumer, then
advances. One consumer counts work. A second follows an index through
the lists. A third does both at once and counts the output pairs it
consults. Matching charges are independent of the consumer. They
exclude selecting times, finding detections and the representation
costs of the numbers.
-/

namespace QMKitChecks.FluidStream

open FluidSampling FluidPeriodic

variable {m n : ℕ}

section Pair
variable {R : Type*} [Field R] [LinearOrder R] [FloorRing R]
  (lx ly r : R) (a : Fin m → Detection R) (b : Fin n → Detection R)

/-- Issue one candidate query and share the squared distance across
both directions. The radius test includes its boundary. -/
def read (i : Fin m) (j : Fin n) : Option R :=
  let (x,y) := displacement lx ly (a i) (b j)
  let d := x*x + y*y
  if decide ((a i).sign = (b j).sign ∧ d ≤ r*r) then some d else none

def squared (i : Fin m) (j : Fin n) : R :=
  let (x,y) := displacement lx ly (a i) (b j)
  x*x + y*y

def scan := FluidNearestScan.stream (read lx ly r a b)

theorem scan_eq : scan lx ly r a b =
    FluidNearestScan.scan (candidates lx ly r a b) (squared lx ly a b) := by
  apply FluidNearestScan.stream_eq
  intro i j
  rfl

end Pair

/-- Work on a single pair of pictures and the list to emit. The two
summary vectors can be released before the next step. -/
structure Batch (m n : ℕ) where
  pairs : List (Fin m × Fin n)
  calls : ℕ
  rows : ℕ
  checks : ℕ
  slots : ℕ

def batch {R : Type*} [Field R] [LinearOrder R] [FloorRing R]
    (lx ly r : R) (a : Fin m → Detection R) (b : Fin n → Detection R) : Batch m n :=
  let s := scan lx ly r a b
  let out := FluidNearestScan.finish s
  ⟨out.pairs, s.calls, out.rows, out.checks, FluidNearestScan.slots s⟩

/-- Rectangular inputs are allowed, including an empty picture. -/
theorem batch_cost {R : Type*} [Field R] [LinearOrder R] [FloorRing R]
    (lx ly r : R) (a : Fin m → Detection R) (b : Fin n → Detection R) :
    let step := batch lx ly r a b
    step.calls = m*n ∧ step.rows = m ∧ step.checks ≤ m ∧
    step.slots = m+n ∧ step.pairs.length ≤ min m n := by
  simp only [batch, scan_eq]
  exact ⟨FluidNearestScan.comparisons _ _, (FluidNearestScan.final_lookups _ _).1,
    FluidNearestScan.final_checks _ _, FluidNearestScan.storage _,
    FluidNearestScan.output_size _ _⟩

section Real
variable (box : Box) (frames : ℕ → Frame n) (reach : ℕ → ℕ → ℝ)

private theorem order (a : Fin m → Point) (b : Fin n → Point) (i k : Fin m) (j l : Fin n) :
    cost box a b i j < cost box a b k l ↔
      squared box.lx box.ly a b i j < squared box.lx box.ly a b k l := by
  simp only [cost, gap, squared, displacement, pow_two]
  apply Real.sqrt_lt_sqrt_iff
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Comparing squared distances preserves exact ties as well as strict winners. -/
theorem batch_eq (r : ℝ) (a : Fin m → Point) (b : Fin n → Point) :
    (batch box.lx box.ly r a b).pairs = nearest box r a b := by
  simp only [batch, scan_eq]
  change FluidNearestScan.links (mask box r a b) (squared box.lx box.ly a b) =
    FluidNearest.links (mask box r a b) (cost box a b)
  rw [FluidNearestScan.links_eq]
  unfold FluidNearest.links
  apply List.filterMap_congr
  intro i _
  apply congrArg (Option.map (Prod.mk i))
  apply Option.ext
  intro j
  simp only [← FluidNearest.mem_partner, FluidNearest.mem_links_iff, order]

/-- One step on the time series. -/
noncomputable def step (t u : ℕ) : Batch n n :=
  batch box.lx box.ly (reach t u) (frames t).points (frames u).points

theorem links_eq (t u : ℕ) :
    (step box frames reach t u).pairs =
      nearest box (reach t u) (frames t).points (frames u).points :=
  batch_eq box _ _ _

/-- The consumer gets one batch at a time. The scan itself never needs
an earlier batch to produce a later one. -/
noncomputable def run {α : Type*} (put : α → Batch n n → α) (t : ℕ) (x : α) : List ℕ → α
  | [] => x
  | u :: us => run put u (put x (step box frames reach t u)) us

/-- Work totals and peak storage for the two summary vectors. -/
structure Usage where
  calls : ℕ
  rows : ℕ
  checks : ℕ
  peak : ℕ
  emitted : ℕ

def tally (w : Usage) (s : Batch n n) : Usage :=
  ⟨w.calls + s.calls, w.rows + s.rows, w.checks + s.checks,
   max w.peak s.slots, w.emitted + s.pairs.length⟩

noncomputable def work (t : ℕ) (us : List ℕ) :=
  run box frames reach tally t ⟨0,0,0,0,0⟩ us

private theorem accumulated (t : ℕ) (us : List ℕ) (w : Usage) :
    let out := run box frames reach tally t w us
    out.calls = w.calls + us.length * n^2 ∧ out.rows = w.rows + us.length * n ∧
    out.checks ≤ w.checks + us.length * n ∧ out.peak ≤ max w.peak (2*n) ∧
    out.emitted ≤ w.emitted + us.length*n := by
  induction us generalizing t w with
  | nil => simp [run]
  | cons u us ih =>
    have law := batch_cost box.lx box.ly (reach t u) (frames t).points (frames u).points
    obtain ⟨calls, rows, checks, slots, pairs⟩ := law
    specialize ih u (tally w (step box frames reach t u))
    simp only [run, List.length_cons, Nat.add_mul, Nat.one_mul, pow_two]
    simp only [tally, step, calls, rows, slots, pow_two] at ih ⊢
    rw [min_self] at pairs
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- For a constant number of detections the matching cost depends on
the number of pictures, even if the gaps vary or a track is lost.
The peak counts summary records, excluding storage chosen by the consumer. -/
theorem budget (t : ℕ) (us : List ℕ) :
    let w := work box frames reach t us
    w.calls = us.length * n^2 ∧ w.rows = us.length * n ∧ w.checks ≤ us.length * n ∧
    w.peak ≤ 2*n ∧ w.emitted ≤ us.length*n := by
  simpa only [work, Nat.zero_add, Nat.zero_max] using
    accumulated box frames reach t us ⟨0,0,0,0,0⟩

/-- Count all links, without searching the output for a given index. -/
theorem matching_cost (t : ℕ) (us : List ℕ) :
    let w := work box frames reach t us
    w.calls + w.rows + w.checks ≤ us.length * (n^2 + 2*n) := by
  obtain ⟨calls, rows, checks, _, _⟩ := budget box frames reach t us
  simp only [calls, rows, Nat.mul_add, Nat.mul_left_comm us.length 2]
  omega

/-- Include the current output alongside both vectors, even if the
consumer releases it immediately. Excludes any retained past output. -/
noncomputable def buffered (t : ℕ) (us : List ℕ) : ℕ :=
  run box frames reach (fun p s => max p (s.slots + s.pairs.length)) t 0 us

theorem storage (t : ℕ) (us : List ℕ) :
    buffered box frames reach t us ≤ 3*n := by
  suffices ∀ p, p ≤ 3*n →
      run box frames reach (fun q s => max q (s.slots + s.pairs.length)) t p us ≤ 3*n
    from this 0 (Nat.zero_le _)
  induction us generalizing t with
  | nil => exact fun _ h => h
  | cons u us ih =>
    intro p hp
    rw [run]
    apply ih u
    obtain ⟨_, _, _, slots, pairs⟩ :=
      batch_cost box.lx box.ly (reach t u) (frames t).points (frames u).points
    rw [min_self] at pairs
    simp only [step, slots]
    omega

private theorem lookup (is : List (Fin n)) (f : Fin n → Option (Fin n)) (k : Fin n) :
    List.lookup k (is.filterMap fun i => (f i).map (Prod.mk i)) =
      if k ∈ is then f k else none := by
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.filterMap_cons]
    by_cases h : k = i
    · subst k
      cases h : f i <;> simp [ih, h]
    · have ne : (k == i) = false := by simp [h]
      cases f i <;> simp [List.lookup, ih, h, ne]

/-- One downstream consumer. A broken track stays broken. -/
def advance (k : Option (Fin n)) (s : Batch n n) :=
  k.bind fun i => s.pairs.lookup i

noncomputable def follow (t : ℕ) (i : Fin n) (us : List ℕ) :=
  run box frames reach advance t (some i) us

private theorem follows (t : ℕ) (us : List ℕ) (k : Option (Fin n)) :
    run box frames reach advance t k us =
      k.bind (fun i => FluidSampling.follow box frames reach t i us) := by
  induction us generalizing t k with
  | nil => cases k <;> rfl
  | cons u us ih =>
    rw [run, ih]
    cases k with
    | none => rfl
    | some i =>
      simp only [advance, links_eq, nearest, FluidNearest.links, lookup, List.mem_finRange,
        ite_eq_left, Option.bind_some, FluidSampling.follow]

/-- The index tracked from the streamed output equals the mathematical
tracker even on a sequence containing a tie, disappearance or refusal. -/
theorem follow_eq (t : ℕ) (i : Fin n) (us : List ℕ) :
    follow box frames reach t i us = FluidSampling.follow box frames reach t i us :=
  follows box frames reach t us (some i)

/-- Count the pairs inspected when looking for one starting index. -/
def seek (k : Fin n) (probes : ℕ) : List (Fin n × Fin n) → Option (Fin n) × ℕ
  | [] => (none, probes)
  | (i,j) :: rest =>
    if k == i then (some j, probes + 1) else seek k (probes + 1) rest

theorem seek_spec (k : Fin n) (probes : ℕ) (pairs : List (Fin n × Fin n)) :
    (seek k probes pairs).1 = pairs.lookup k ∧
    (seek k probes pairs).2 ≤ probes + pairs.length := by
  induction pairs generalizing probes with
  | nil => simp [seek]
  | cons p pairs ih =>
    obtain ⟨i,j⟩ := p
    cases test : k == i with
    | true => simp [seek, List.lookup, test]
    | false =>
      simp only [seek, List.lookup, test, Bool.false_eq_true, ite_false, List.length_cons]
      obtain ⟨eq, le⟩ := ih (probes + 1)
      exact ⟨eq, by omega⟩

/-- Follow one index and count the cost of both matching and following it. -/
structure Report (n : ℕ) where
  current : Option (Fin n)
  probes : ℕ
  usage : Usage

def consume (r : Report n) (s : Batch n n) : Report n :=
  let (current, probes) := match r.current with
    | none => (none, r.probes)
    | some i => seek i r.probes s.pairs
  ⟨current, probes, tally r.usage s⟩

private theorem consume_spec (r : Report n) (s : Batch n n)
    (h : r.probes ≤ r.usage.emitted) :
    (consume r s).current = advance r.current s ∧
    (consume r s).probes ≤ (consume r s).usage.emitted := by
  cases eq : r.current with
  | none => simp [consume, eq, advance, tally, h.trans (Nat.le_add_right _ _)]
  | some i =>
    simp only [consume, eq, advance, Option.bind_some, tally]
    obtain ⟨value, le⟩ := seek_spec i r.probes s.pairs
    exact ⟨value, le.trans (Nat.add_le_add_right h _)⟩

private theorem report_spec (t : ℕ) (r : Report n) (us : List ℕ)
    (h : r.probes ≤ r.usage.emitted) :
    let out := run box frames reach consume t r us
    out.current = run box frames reach advance t r.current us ∧
    out.usage = run box frames reach tally t r.usage us ∧ out.probes ≤ out.usage.emitted := by
  induction us generalizing t r with
  | nil => exact ⟨rfl, rfl, h⟩
  | cons u us ih =>
    obtain ⟨eq, le⟩ := consume_spec r (step box frames reach t u) h
    specialize ih u (consume r (step box frames reach t u)) le
    simp only [run]
    rw [← eq]
    exact ih

noncomputable def report (t : ℕ) (i : Fin n) (us : List ℕ) :=
  run box frames reach consume t ⟨some i, 0, ⟨0,0,0,0,0⟩⟩ us

/-- The combined consumer follows the reference tracker and charges
at most the number of pairs emitted, even after a track is lost. -/
theorem report_eq (t : ℕ) (i : Fin n) (us : List ℕ) :
    let out := report box frames reach t i us
    out.current = FluidSampling.follow box frames reach t i us ∧
    out.usage = work box frames reach t us ∧ out.probes ≤ out.usage.emitted := by
  rw [← follow_eq]
  exact report_spec box frames reach t ⟨some i, 0, ⟨0,0,0,0,0⟩⟩ us (le_refl _)

/-- All pair reads, final row inspections, column lookups and probes for
one tracked index. These are charges for logical operations. -/
theorem report_cost (t : ℕ) (i : Fin n) (us : List ℕ) :
    let out := report box frames reach t i us
    out.usage.calls + out.usage.rows + out.usage.checks + out.probes ≤
      us.length * (n^2 + 3*n) := by
  obtain ⟨_, usage, probes⟩ := report_eq box frames reach t i us
  obtain ⟨calls, rows, checks, _, emitted⟩ := budget box frames reach t us
  rw [usage] at probes
  simp only [usage, calls, rows, Nat.mul_add, Nat.mul_left_comm us.length 3]
  omega

open FluidSchedule

private theorem times_length (t : ℕ) (gs : List ℕ) : (times t gs).length = gs.length := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih => simp [times, ih]

/-- For a covered schedule the same pass gives a certified endpoint
and a work bound independent of the order of short and long gaps. -/
theorem scheduled (k : Fin n) (p : ℕ → Bool) (t short long : ℕ)
    (safe : (t :: times t (gaps p t short long)).IsChain (covered box frames reach k)) :
    let us := times t (gaps p t short long)
    let out := report box frames reach t ((frames t).slot k) us
    out.current = some ((frames (t + (short + 2*long))).slot k) ∧
    out.usage.calls = (short + long) * n^2 ∧
    out.usage.calls + out.usage.rows + out.usage.checks + out.probes ≤
      (short + long) * (n^2 + 3*n) ∧ buffered box frames reach t us ≤ 3*n := by
  let us := times t (gaps p t short long)
  have length : us.length = short + long :=
    (times_length _ _).trans (FluidSchedule.budget p t short long).1
  obtain ⟨current, usage, _⟩ := report_eq box frames reach t ((frames t).slot k) us
  have total := report_cost box frames reach t ((frames t).slot k) us
  rw [length] at total
  refine ⟨current.trans (FluidSchedule.endpoint box frames reach k p t short long safe),
    ?_, total, storage box frames reach t us⟩
  exact (congrArg Usage.calls usage).trans
    ((budget box frames reach t us).1.trans (congrArg (· * n^2) length))

end Real

end QMKitChecks.FluidStream
