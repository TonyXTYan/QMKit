import QMKitChecks.FluidWalk
import QMKitChecks.FluidTracks
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real

/-!
# What a turn of a tracked vortex can establish

The observation is local to an ordered path of face keys. A time minimum
or maximum needs two strict inequalities. An open end can indicate the edge
of the observation window, a missing cell or a gap of unknown origin.

A second stage requires independent counts on earlier and later sections
and an explicit resolution check. Only with a continuous fold model do we
deduce physical contact in the interior of the time interval.
-/

namespace QMKitChecks.FluidEvents
open FluidFaces FluidTracks

inductive Label where
  | minimum | maximum | through | boundary | masked | unresolved
  deriving DecidableEq, Repr

/-- Time coordinates in half grid steps. Equal adjacent times leave the
direction undecided even if one side of the proposed turn is clear. -/
def turn (a b c : ℕ) : Label :=
  if b < a ∧ b < c then .minimum
  else if a < b ∧ c < b then .maximum
  else if a < b ∧ b < c ∨ c < b ∧ b < a then .through
  else .unresolved

theorem minimum_iff (a b c : ℕ) : turn a b c = .minimum ↔ b < a ∧ b < c := by
  unfold turn
  split_ifs <;> simp_all

theorem maximum_iff (a b c : ℕ) : turn a b c = .maximum ↔ a < b ∧ c < b := by
  unfold turn
  split_ifs <;> simp_all
  omega

/-- Reversing the traversal alone preserves the kind of turn. -/
theorem traversal (a b c : ℕ) : turn c b a = turn a b c := by
  unfold turn
  split_ifs <;> first | rfl | omega

def Label.mirror : Label → Label
  | .minimum => .maximum
  | .maximum => .minimum
  | l => l

/-- Reflect time about T/2 and reverse the order of the oriented keys. -/
theorem reflect {T a b c : ℕ} (ha : a ≤ T) (hb : b ≤ T) (hc : c ≤ T) :
    turn (T-c) (T-b) (T-a) = (turn a b c).mirror := by
  unfold turn
  split_ifs <;> first | rfl | omega

/-- A missing or ambiguous cell affects precisely its six face keys.
Cell coordinates and face keys have different units. -/
def touches (g : Grid) (cells : List Point) (p : Point) : Bool :=
  cells.any fun c => (List.finRange 6).any fun i => key g.xPeriod g.yPeriod c i == p

def atBoundary (g : Grid) (p : Point) : Bool :=
  p.2.2 == 0 || p.2.2 == 2*(g.nt-1) ||
    (!g.periodic && (p.1 == 0 || p.1 == 2*(g.nx-1) ||
                    p.2.1 == 0 || p.2.1 == 2*(g.ny-1)))

/-- The two optional points are the immediate neighbours on the path.
A gap touching an ambiguous cell takes precedence over a boundary label.
An isolated sample supplies no evidence of a boundary crossing. -/
def inspect (g : Grid) (r : Result) (left : Option Point) (p : Point)
    (right : Option Point) : Label :=
  if touches g r.masked p then .masked
  else if touches g r.ambiguous p then .unresolved
  else match left, right with
    | some a, some b => turn a.2.2 p.2.2 b.2.2
    | none, none => .unresolved
    | _, _ => if atBoundary g p then .boundary else .unresolved

theorem exclusive {g : Grid} {r : Result} {l u : Option Point} {p : Point}
    {x y : Label} (different : x ≠ y) :
    ¬ (inspect g r l p u = x ∧ inspect g r l p u = y) :=
  fun h => different (h.1.symm.trans h.2)

private def scan (g : Grid) (r : Result) (closing : Option Point) :
    Option Point → List Point → List Label
  | _, [] => []
  | prev, p::ps =>
    inspect g r prev p (ps.head?.orElse fun _ => closing) :: scan g r closing (some p) ps

/-- Label each path point once. For a closed path, remove the repeated
final key and supply the wraparound neighbours at the two ends. -/
def report (g : Grid) (r : Result) : List Point → List Label
  | [] => []
  | p::ps =>
    if ps.getLast? = some p then
      let body := p :: ps.dropLast
      scan g r (some p) body.getLast? body
    else scan g r none none (p::ps)

def reports (g : Grid) (r : Result) := r.tracks.map (report g r)

inductive Change where
  | creation | annihilation
  deriving DecidableEq, Repr

def Change.mirror : Change → Change
  | .creation => .annihilation
  | .annihilation => .creation

/-- Counts are independently certified on the earlier and later time
sections. `none` means unknown, including a section with an unresolved
core. The caller checks adequate resolution and isolation of the pair. -/
def bracket (seen : Label) (adequate : Bool) (before after : Option ℕ) : Option Change :=
  match seen with
  | .minimum => if adequate ∧ before = some 0 ∧ after = some 2 then some .creation else none
  | .maximum => if adequate ∧ before = some 2 ∧ after = some 0 then some .annihilation else none
  | _ => none

theorem creation_iff (s : Label) (ok : Bool) (a b : Option ℕ) :
    bracket s ok a b = some .creation ↔
    s = .minimum ∧ ok = true ∧ a = some 0 ∧ b = some 2 := by
  cases s <;> simp [bracket]

theorem annihilation_iff (s : Label) (ok : Bool) (a b : Option ℕ) :
    bracket s ok a b = some .annihilation ↔
    s = .maximum ∧ ok = true ∧ a = some 2 ∧ b = some 0 := by
  cases s <;> simp [bracket]

theorem reverse_bracket (s : Label) (ok : Bool) (a b : Option ℕ) :
    bracket s.mirror ok b a = (bracket s ok a b).map Change.mirror := by
  cases s <;> simp [Label.mirror, bracket, apply_ite, Change.mirror, and_comm]

theorem insufficient (s : Label) (ok : Bool) (a b : Option ℕ)
    (h : ok = false ∨ a = none ∨ b = none) : bracket s ok a b = none := by
  rcases h with rfl | rfl | rfl <;> cases s <;> simp [bracket]

/-- Even apparently decisive counts cannot turn a broken path into a
creation or annihilation bracket. This covers ordinary track loss,
masked points and exits at the edge of the observation window. -/
theorem broken (g : Grid) (r : Result) (l u : Option Point) (p : Point)
    (ok : Bool) (a b : Option ℕ) (h : l = none ∨ u = none) :
    bracket (inspect g r l p u) ok a b = none := by
  rcases h with rfl | rfl
  · cases u <;> simp only [inspect] <;> split_ifs <;> rfl
  · cases l <;> simp only [inspect] <;> split_ifs <;> rfl

/-- Verify the geometric evidence demanded by a successful bracket,
including both adjacent samples and the exact sense of the turn. -/
theorem supported {g : Grid} {r : Result} {l u : Option Point} {p : Point}
    {ok : Bool} {a b : Option ℕ} {event : Change}
    (h : bracket (inspect g r l p u) ok a b = some event) :
    touches g r.masked p = false ∧ touches g r.ambiguous p = false ∧
    ∃ x y : Point, l = some x ∧ u = some y ∧
      match event with
      | .creation => p.2.2 < x.2.2 ∧ p.2.2 < y.2.2
      | .annihilation => x.2.2 < p.2.2 ∧ y.2.2 < p.2.2 := by
  cases l with
  | none => rw [broken g r _ _ _ _ _ _ (.inl rfl)] at h; contradiction
  | some x =>
    cases u with
    | none => rw [broken g r _ _ _ _ _ _ (.inr rfl)] at h; contradiction
    | some y =>
      simp only [inspect] at h
      split at h
      · cases h
      split at h
      · cases h
      refine ⟨by simp_all, by simp_all, x, y, rfl, rfl, ?_⟩
      cases event with
      | creation => exact (minimum_iff _ _ _).mp ((creation_iff _ _ _ _).mp h).1
      | annihilation => exact (maximum_iff _ _ _).mp ((annihilation_iff _ _ _ _).mp h).1

/-- In the normal form (x² − f(t), y), a negative parameter gives
an empty section and a positive parameter gives a pair. Exclude the
singular section itself from either count. -/
noncomputable def count (u : ℝ) : Option ℕ :=
  if u < 0 then some 0 else if 0 < u then some 2 else none

theorem empty_iff (u : ℝ) : count u = some 0 ↔ u < 0 := by
  unfold count
  split_ifs <;> simp_all

theorem pair_iff (u : ℝ) : count u = some 2 ↔ 0 < u := by
  unfold count
  split_ifs <;> simp_all
  exact le_of_lt (by assumption)

/-- A bracket supported by the signs of a continuous fold parameter
forces a contact strictly between the sections. Uniqueness would need
more information about the function between the samples. -/
theorem contact {l u : ℝ} {f : ℝ → ℝ} (order : l ≤ u)
    (hc : ContinuousOn f (Set.Icc l u)) {s : Label} {ok : Bool} {event : Change}
    (h : bracket s ok (count (f l)) (count (f u)) = some event) :
    ∃ t ∈ Set.Ioo l u, f t = 0 := by
  have signs : f l < 0 ∧ 0 < f u ∨ 0 < f l ∧ f u < 0 := by
    cases event with
    | creation =>
      rw [creation_iff, empty_iff, pair_iff] at h
      exact .inl h.2.2
    | annihilation =>
      rw [annihilation_iff, pair_iff, empty_iff] at h
      exact .inr h.2.2
  have zero : 0 ∈ f '' Set.Icc l u := by
    rcases signs with ⟨a,b⟩ | ⟨a,b⟩
    · exact intermediate_value_Icc order hc ⟨a.le,b.le⟩
    · exact intermediate_value_Icc' order hc ⟨b.le,a.le⟩
  obtain ⟨t,⟨lo,hi⟩,ht⟩ := zero
  refine ⟨t,⟨lo.lt_of_ne ?_, hi.lt_of_ne ?_⟩,ht⟩
  · rintro rfl
    rcases signs with h | h <;> linarith
  · rintro rfl
    rcases signs with h | h <;> linarith

/-! ### Exact small phase stacks

The fold samples use quadrant representatives in eighths of a turn. For
(x² − t, y) at x = −1, 0, 1 and y, t = ±½, the real part is negative
only at x = 0 on the positive section. The phase magnitudes 1 and 3
encode these two quadrants. These fixtures specify sampled data independently
of any approximation for arctangent. -/

namespace Fixtures
def slab : Grid := ⟨3,2,2,false⟩
def phases (occupied : ℕ → Bool) (p : Point) : Option ℚ :=
  some ((if p.2.1 = 0 then -1 else 1) * (if p.1 = 1 ∧ occupied p.2.2 then 3 else 1))
def fold := run slab (4:ℚ) 0 (phases (· == 1))
def reversed := run slab (4:ℚ) 0 (phases (· == 0))
def unresolvedPair := run slab (4:ℚ) 0 (phases fun _ => true)
def refined : Grid := ⟨3,2,3,false⟩
def resolvedPair := run refined (4:ℚ) 0 (phases (· != 1))
def loop := run refined (4:ℚ) 0 (phases (· == 1))

def cut : Grid := ⟨2,2,3,false⟩
def missing := run cut (4:ℚ) 0 (fun p => if p.2.2 = 2 then none else phases (fun _ => true) p)
def cube : Grid := ⟨2,2,2,false⟩
def sixPhases (p : Point) : ℚ := [0,0,1,-2,-2,2,1,-1].getD (p.1+2*p.2.1+4*p.2.2) 0
def six := run cube (5/2:ℚ) 0 (some ∘ sixPhases)

theorem fold_reports :
    reports slab fold = [[.boundary,.minimum,.boundary]] ∧
    reports slab reversed = [[.boundary,.maximum,.boundary]] := by
  decide +kernel

/-- Both directions use the actual middle label made by the traversal.
Assume separate local counts and adequate resolution in each fixture. -/
theorem fold_brackets :
    bracket (((reports slab fold).headD []).getD 1 .unresolved) true (some 0) (some 2)
      = some .creation ∧
    bracket (((reports slab reversed).headD []).getD 1 .unresolved) true (some 2) (some 0)
      = some .annihilation := by
  rw [fold_reports.1, fold_reports.2]
  decide

/-- The end facing the missing plane belongs to the mask. -/
theorem masked_end :
    missing.masked = [(0,0,1)] ∧ reports cut missing = [[.masked,.boundary]] := by
  decide +kernel

/-- All six faces have nonzero flux, leaving no unique pairing. -/
theorem six_faces :
    (List.finRange 6).map (flux (5/2:ℚ) (vertices 0 0 sixPhases (0,0,0))) =
      [-1,-1,1,-1,1,1] ∧
    six.ambiguous = [(0,0,0)] ∧ reports cube six = [] ∧
    inspect cube six none (1,1,2) (some (1,1,0)) = .unresolved := by
  decide +kernel

/-- The two parameters t² − ½ and ½ agree at t = ±1 but have different
zero counts at the midpoint. The first loses its pair and regains it,
while the second retains the pair. -/
theorem hidden :
    (∀ t : ℝ, t = -1 ∨ t = 1 → t^2 - 1/2 = 1/2) ∧
    count ((0:ℝ)^2 - 1/2) = some 0 ∧ count (1/2) = some 2 := by
  refine ⟨?_, (empty_iff _).mpr (by norm_num), (pair_iff _).mpr (by norm_num)⟩
  rintro t (rfl | rfl) <;> norm_num

/-- At the two sampled sections both vortices appear to persist. Adding
the middle section reveals two turns, in chronological order. -/
theorem undersampling :
    reports slab unresolvedPair =
      [[.boundary,.boundary],[.boundary,.boundary]] ∧
    reports refined resolvedPair =
      [[.boundary,.maximum,.boundary],[.boundary,.minimum,.boundary]] := by
  decide +kernel

/-- The opposite three-section pattern closes up. Its first key is
traversed once even though the path repeats it to encode closure. -/
theorem closed_path :
    loop.tracks = [[(1,1,2),(2,1,1),(3,1,2),(2,1,3),(1,1,2)]] ∧
    reports refined loop = [[.through,.minimum,.through,.maximum]] := by
  decide +kernel

end Fixtures
end QMKitChecks.FluidEvents
