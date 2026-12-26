import QMKitChecks.FluidNearest
import QMKitChecks.FluidPeriodic
import Mathlib.Data.List.Chain

/-!
# When does skipping pictures preserve a vortex track?

The geometry uses the shortest displacement in a rectangular periodic box.
A local check concerns a proposed pair of *detections*, even if the rest of
the picture is incomplete. To follow the same physical vortex we separately
assume a fixed population, one detection per vortex, correct signs and
bounds on displacement and localisation error. Different pictures may
list the detections in entirely different orders.
-/

namespace QMKitChecks.FluidSampling
open FluidPeriodic

abbrev Point := Detection ℝ

structure Box where
  lx : ℝ
  ly : ℝ
  hx : 0 < lx
  hy : 0 < ly

/-- Periodic distance, ignoring the circulation sign. -/
noncomputable def gap (box : Box) (a b : Point) : ℝ :=
  √(step (b.x - a.x) box.lx ^ 2 + step (b.y - a.y) box.ly ^ 2)

variable {box : Box} {r : ℝ} {m n : ℕ}

theorem gap_reverse (box : Box) (a b : Point) : gap box a b = gap box b a := by
  unfold gap
  rw [← neg_sub b.x a.x, ← neg_sub b.y a.y, step_neg _ box.hx, step_neg _ box.hy,
    neg_sq, neg_sq]

private theorem coord (a b c : ℝ) {L : ℝ} (h : 0 < L) :
    step (c - a) L ^ 2 ≤ (step (b - a) L + step (c - b) L) ^ 2 := by
  obtain ⟨i, hi⟩ := image (b - a) L
  obtain ⟨j, hj⟩ := image (c - b) L
  rw [hi, hj, show b - a + i * L + (c - b + j * L) =
    c - a + ((i + j : ℤ) : ℝ) * L by push_cast; ring]
  exact sq_le_sq.mpr (shortest _ h _)

private theorem plane (a b c d : ℝ) :
    √((a + c) ^ 2 + (b + d) ^ 2) ≤ √(a ^ 2 + b ^ 2) + √(c ^ 2 + d ^ 2) := by
  have p := Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)
  have q := Real.sq_sqrt (show 0 ≤ c ^ 2 + d ^ 2 by positivity)
  have dot : (a*c + b*d) ^ 2 ≤ (√(a ^ 2 + b ^ 2) * √(c ^ 2 + d ^ 2)) ^ 2 := by
    rw [mul_pow, p, q]
    nlinarith [sq_nonneg (a*d - b*c)]
  have bound := (le_abs_self _).trans (sq_le_sq.mp dot)
  rw [abs_of_nonneg (by positivity)] at bound
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

/-- Even when the two shorter legs cross different seams, their images
give an upper bound for the shortest direct route. -/
theorem triangle (box : Box) (a b c : Point) :
    gap box a c ≤ gap box a b + gap box b c :=
  (Real.sqrt_le_sqrt (add_le_add (coord a.x b.x c.x box.hx)
    (coord a.y b.y c.y box.hy))).trans (plane _ _ _ _)

noncomputable section

/-- The same sign and reach tests are used for both matching rules. -/
def mask (box : Box) (r : ℝ) (a : Fin m → Point) (b : Fin n → Point) :=
  candidates box.lx box.ly r a b

def cost (box : Box) (a : Fin m → Point) (b : Fin n → Point) (i : Fin m) (j : Fin n) :=
  gap box (a i) (b j)

def nearest (box : Box) (r : ℝ) (a : Fin m → Point) (b : Fin n → Point) :=
  FluidNearest.links (mask box r a b) (cost box a b)

variable {a : Fin m → Point} {b : Fin n → Point} {i : Fin m} {j : Fin n}

theorem mask_iff (hr : 0 ≤ r) :
    mask box r a b i j ↔ (a i).sign = (b j).sign ∧ gap box (a i) (b j) ≤ r :=
  FluidLink.candidate_iff hr

/-- Interchanging the two pictures reverses the pairs, including
for candidates at equal distances across a seam. -/
theorem nearest_reverse (hr : 0 ≤ r) :
    (j,i) ∈ nearest box r b a ↔ (i,j) ∈ nearest box r a b := by
  have rev (u : Fin m) (v : Fin n) :
      mask box r b a v u = mask box r a b u v := by
    rw [Bool.eq_iff_iff, mask_iff hr, mask_iff hr, gap_reverse, eq_comm]
  have dist (u : Fin m) (v : Fin n) :
      cost box b a v u = cost box a b u v := gap_reverse _ _ _
  simp only [nearest, FluidNearest.mem_links_iff, rev, dist]
  exact and_congr_right fun _ => and_comm

/-- All rivals of the same sign lie strictly more than twice the reach away. -/
def isolated (box : Box) (r : ℝ) (a : Fin m → Point) (i : Fin m) : Prop :=
  ∀ k, k ≠ i → (a i).sign = (a k).sign → 2*r < gap box (a i) (a k)

/-- A local test for a proposed link. No assumptions about detections
elsewhere in the pictures, or about the physical origin of this pair. -/
theorem local_link (hr : 0 ≤ r) (sign : (a i).sign = (b j).sign)
    (close : gap box (a i) (b j) ≤ r) (left : isolated box r a i) (right : isolated box r b j) :
    (i, j) ∈ FluidLink.links (mask box r a b) ∧ (i, j) ∈ nearest box r a b := by
  suffices h : (i, j) ∈ FluidLink.links (mask box r a b) from
    ⟨h, FluidNearest.of_sole _ h⟩
  apply FluidLink.mem_links_iff.mpr
  refine ⟨(mask_iff hr).mpr ⟨sign,close⟩, ?_, ?_⟩
  · intro k h
    obtain ⟨s,d⟩ := (mask_iff hr).mp h
    by_contra ne
    have far := right k ne (sign.symm.trans s)
    have via := triangle box (b j) (a i) (b k)
    rw [gap_reverse box (b j) (a i)] at via
    linarith
  · intro k h
    obtain ⟨s,d⟩ := (mask_iff hr).mp h
    by_contra ne
    have far := left k ne (sign.trans s.symm)
    have via := triangle box (a i) (b j) (a k)
    rw [gap_reverse box (b j) (a k)] at via
    linarith

/-- A complete picture. The unknown permutation maps a persistent identity to
its index in the picture. Only the points are supplied to the matching rule. -/
structure Frame (n : ℕ) where
  points : Fin n → Point
  slot : Equiv.Perm (Fin n)

def Frame.reading (f : Frame n) (k : Fin n) := f.points (f.slot k)

variable {f g : Frame n} {k : Fin n}

/-- The two pictures lie in discs about the same reference positions.
Their radii add up to the allowed reach. Only the chosen identity needs
the strict spacing bound. -/
def Safe (box : Box) (r : ℝ) (f g : Frame n) (k : Fin n) : Prop :=
  0 ≤ r ∧ ∃ (x : Fin n → Point) (e : ℝ), isolated box r x k ∧
    ∀ l, (f.reading l).sign = (x l).sign ∧ (g.reading l).sign = (x l).sign ∧
      gap box (x l) (f.reading l) ≤ e ∧ gap box (x l) (g.reading l) ≤ r - e

/-- Use true starting positions as centres. A speed bound over the
sampling gap gives a displacement bound. The two localisation errors
each contribute once to the reach. -/
theorem safe_of_motion {v dt ε : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ dt) (he : 0 ≤ ε)
    (x y : Fin n → Point) (space : isolated box (v*dt + 2*ε) x k)
    (sign : ∀ l, (x l).sign = (y l).sign)
    (motion : ∀ l, gap box (x l) (y l) ≤ v*dt)
    (first : ∀ l, (f.reading l).sign = (x l).sign ∧ gap box (x l) (f.reading l) ≤ ε)
    (last : ∀ l, (g.reading l).sign = (y l).sign ∧ gap box (y l) (g.reading l) ≤ ε) :
    Safe box (v*dt + 2*ε) f g k := by
  refine ⟨by positivity, x, ε, space, fun l =>
    ⟨(first l).1, (last l).1.trans (sign l).symm, (first l).2, ?_⟩⟩
  have bound := (triangle box (x l) (y l) (g.reading l)).trans
    (add_le_add (motion l) (last l).2)
  linarith

theorem gap_self (box : Box) (a : Point) : gap box a a = 0 := by
  have zero {L : ℝ} (h : 0 < L) : step 0 L = 0 := by
    have e := step_neg 0 h
    rw [neg_zero] at e
    linarith
  simp [gap, zero box.hx, zero box.hy]

/-- Alternatively use the first detections themselves as centres,
given a bound on the displacement of *every* observed identity. -/
theorem safe_of_observed (hr : 0 ≤ r) (space : isolated box r f.reading k)
    (move : ∀ l, (g.reading l).sign = (f.reading l).sign ∧
      gap box (f.reading l) (g.reading l) ≤ r) :
    Safe box r f g k := by
  refine ⟨hr, f.reading, 0, space, fun l => ⟨rfl, (move l).1, (gap_self _ _).le, ?_⟩⟩
  simpa using (move l).2

/-- Recovery in the actual input indices, even when the later picture
has been permuted. No other candidate can enter either end's disc. -/
theorem recover (h : Safe box r f g k) :
    (f.slot k, g.slot k) ∈ FluidLink.links (mask box r f.points g.points) ∧
    (f.slot k, g.slot k) ∈ nearest box r f.points g.points := by
  suffices matchOne : (f.slot k, g.slot k) ∈ FluidLink.links (mask box r f.points g.points)
    from ⟨matchOne, FluidNearest.of_sole _ matchOne⟩
  obtain ⟨hr, x, e, space, discs⟩ := h
  have through (u w : Fin n) (hit : mask box r f.points g.points (f.slot u) (g.slot w)) :
      (x u).sign = (x w).sign ∧ gap box (x u) (x w) ≤ 2*r := by
    obtain ⟨s,d⟩ := (mask_iff hr).mp hit
    refine ⟨(discs u).1.symm.trans (s.trans (discs w).2.1), ?_⟩
    have near := (triangle box (x u) (f.reading u) (g.reading w)).trans
      (add_le_add (discs u).2.2.1 d)
    have via := triangle box (x u) (g.reading w) (x w)
    rw [gap_reverse box (g.reading w) (x w)] at via
    linarith only [near, via, (discs w).2.2.2]
  apply FluidLink.mem_links_iff.mpr
  refine ⟨(mask_iff hr).mpr ⟨(discs k).1.trans (discs k).2.1.symm, ?_⟩, ?_, ?_⟩
  · have via := triangle box (f.reading k) (x k) (g.reading k)
    rw [gap_reverse box (f.reading k) (x k)] at via
    change gap box (f.reading k) (g.reading k) ≤ r
    linarith only [via, (discs k).2.2.1, (discs k).2.2.2]
  · intro j hj
    obtain ⟨l,rfl⟩ := g.slot.surjective j
    obtain ⟨s,d⟩ := through k l hj
    apply congrArg g.slot
    by_contra ne
    exact (space l ne s).not_ge d
  · intro i hi
    obtain ⟨l,rfl⟩ := f.slot.surjective i
    obtain ⟨s,d⟩ := through l k hi
    rw [gap_reverse] at d
    apply congrArg f.slot
    by_contra ne
    exact (space l ne s.symm).not_ge d

/-- With the spacing check for every identity, both rules recover
exactly the graph of the same bijection. -/
theorem both_iff (h : ∀ l, Safe box r f g l) (u w : Fin n) :
    ((u,w) ∈ FluidLink.links (mask box r f.points g.points) ↔ w = g.slot (f.slot.symm u)) ∧
    ((u,w) ∈ nearest box r f.points g.points ↔ w = g.slot (f.slot.symm u)) := by
  obtain ⟨l,rfl⟩ := f.slot.surjective u
  rw [Equiv.symm_apply_apply]
  obtain ⟨sole, near⟩ := recover (h l)
  exact ⟨⟨fun h' => (FluidLink.matching h' sole).mp rfl, by rintro rfl; exact sole⟩,
    ⟨fun h' => (FluidNearest.matching h' near).mp rfl, by rintro rfl; exact near⟩⟩

variable (box : Box) (frames : ℕ → Frame n) (reach : ℕ → ℕ → ℝ)

/-- Follow the reciprocal nearest indices through a list of subsequent
picture numbers. Once a link is lost there is no attempt to restart. -/
def follow (t : ℕ) (index : Fin n) : List ℕ → Option (Fin n)
  | [] => some index
  | u :: us =>
    let a := (frames t).points
    let b := (frames u).points
    (FluidNearest.partner (mask box (reach t u) a b) (cost box a b) index).bind
      fun j => follow u j us

def covered (k : Fin n) (t u : ℕ) := Safe box (reach t u) (frames t) (frames u) k

/-- Each gap may use a different reach. A proof for a single identity
suffices, irrespective of the success of the other tracks. -/
theorem follow_correct {t : ℕ} {us : List ℕ}
    (safe : (t :: us).IsChain (covered box frames reach k)) :
    follow box frames reach t ((frames t).slot k) us =
      some ((frames (us.getLastD t)).slot k) := by
  induction us generalizing t with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨one, rest⟩ := List.isChain_cons_cons.mp safe
    have win := FluidNearest.mem_partner.mp (recover one).2
    simp only [follow, win, Option.bind_some, List.getLastD_cons]
    exact ih rest

/-- Skipping pictures preserves the endpoint when every consecutive
gap in each schedule satisfies its own spacing and displacement bounds. -/
theorem thinning {t : ℕ} {us vs : List ℕ}
    (dense : (t :: us).IsChain (covered box frames reach k))
    (sparse : (t :: vs).IsChain (covered box frames reach k))
    (sameEnd : us.getLastD t = vs.getLastD t) :
    follow box frames reach t ((frames t).slot k) us =
      follow box frames reach t ((frames t).slot k) vs := by
  rw [follow_correct box frames reach dense, follow_correct box frames reach sparse, sameEnd]

end

end QMKitChecks.FluidSampling
