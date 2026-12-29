import QMKitChecks.FluidFaces
import QMKitChecks.FluidWalk
import Mathlib.Data.List.ProdSigma

/-!
# Tracing the occupied cells of a phase stack

The input is a grid of principal phases or missing values. Use the sample
counts along x, y and time. Cell order has x varying fastest. The integer
keys on a path are twice the returned coordinates. Masked and ambiguous
cells use ordinary grid coordinates. Lists model the ordering of the
operations. Only the segment dictionary persists across time slabs in
the scan, apart from output lists.
-/

namespace QMKitChecks.FluidTracks
open FluidFaces FluidWalk

structure Grid where
  nx : ℕ
  ny : ℕ
  nt : ℕ
  periodic : Bool

namespace Grid
variable (g : Grid)

def xPeriod := if g.periodic then g.nx else 0
def yPeriod := if g.periodic then g.ny else 0
def width := if g.periodic then g.nx else g.nx - 1
def height := if g.periodic then g.ny else g.ny - 1

def cells : List Point :=
  ((List.range (g.nt - 1)) ×ˢ
    ((List.range g.height) ×ˢ (List.range g.width))).map fun (t,y,x) => (x,y,t)

theorem count : g.cells.length = (g.nt - 1) * (g.height * g.width) := by
  simp [cells,List.length_product]

theorem distinct : g.cells.Nodup := by
  apply List.Nodup.map _ (List.nodup_range.product (List.nodup_range.product List.nodup_range))
  rintro ⟨t,y,x⟩ ⟨s,v,u⟩
  simp [and_comm, and_assoc]

theorem inside {c : Point} (hc : c ∈ g.cells) :
    c.1 < g.width ∧ c.2.1 < g.height ∧ c.2.2 + 1 < g.nt := by
  rcases c with ⟨x,y,t⟩
  simp [cells] at hc
  dsimp only
  omega

end Grid

variable {R : Type*} [Field R] [LinearOrder R]
variable (g : Grid) (h δ : R) (p : Point → Option R)

def status (c : Point) := classify h δ (vertices g.xPeriod g.yPeriod p c)
def segments := g.cells.filterMap (edge g.xPeriod g.yPeriod h δ p)

/-- A cell reads only the two indicated phase planes. No hypothesis on the
other times is required, including for the masked and ambiguous lists. -/
theorem two_planes {q : Point → Option R} (x y t : ℕ)
    (same : ∀ i j k, k = t ∨ k = t+1 → p (i,j,k) = q (i,j,k)) :
    status g h δ p (x,y,t) = status g h δ q (x,y,t) ∧
    edge g.xPeriod g.yPeriod h δ p (x,y,t) = edge g.xPeriod g.yPeriod h δ q (x,y,t) := by
  have eq : vertices g.xPeriod g.yPeriod p (x,y,t) =
      vertices g.xPeriod g.yPeriod q (x,y,t) := by
    funext i
    fin_cases i <;> apply same <;> simp
  unfold status edge
  rw [eq]
  exact ⟨rfl,rfl⟩

/-- Number of slots in two adjacent planes with the periodic copies
of the first row and column. This excludes the input stack, work arrays
for face tests, stored segments and all returned records. -/
def planeSlots (shape : Grid) : ℕ := 2 * (shape.width + 1) * (shape.height + 1)

theorem plane_bound : planeSlots g ≤ 2 * (g.nx + 1) * (g.ny + 1) := by
  unfold planeSlots Grid.width Grid.height
  split <;> gcongr <;> omega

theorem segment_bound : (segments g h δ p).length ≤ (g.nt - 1) * (g.height * g.width) := by
  rw [← g.count]
  exact List.length_filterMap_le _ _

structure Result where
  tracks : List (List Point)
  masked : List Point
  ambiguous : List Point
  deriving Repr

def run : Result :=
  let es := segments g h δ p
  ⟨paths (FluidFaces.next es) (es.map Prod.fst),
    g.cells.filter (fun c => status g h δ p c == .masked),
    g.cells.filter (fun c => status g h δ p c == .ambiguous)⟩

theorem masked {c : Point} :
    c ∈ (run g h δ p).masked ↔ c ∈ g.cells ∧
    ∃ i, vertices g.xPeriod g.yPeriod p c i = none := by
  simp [run, status, masked_iff]

theorem ambiguous {c : Point} :
    c ∈ (run g h δ p).ambiguous ↔ c ∈ g.cells ∧ status g h δ p c = .ambiguous := by
  simp [run]

variable [IsStrictOrderedRing R]

/-- The source and target uniqueness needed by both passes follow from
the branch corrections on the actual grid. -/
theorem unique_keys (hh : 0 < h) :
    let es := segments g h δ p
    let order := es.map Prod.fst
    order.Nodup ∧ (order.map (FluidFaces.next es)).Nodup := by
  intro es order
  obtain ⟨src,dst⟩ := endpoints g.xPeriod g.yPeriod h δ p hh g.distinct
  exact ⟨src, (targets src).symm ▸ dst⟩

/-- Every retained segment appears once as a pair of consecutive output
points and there are no extra steps. Loops include their closing step. -/
theorem exact_edges (hh : 0 < h) :
    ((run g h δ p).tracks.flatMap fun l => l.zip l.tail).Perm (segments g h δ p) := by
  let es := segments g h δ p
  have src := (unique_keys g h δ p hh).1
  have perm := edges (FluidFaces.next es) src
  have eq : (es.map Prod.fst).map (fun x => (x, FluidFaces.next es x)) = es := by
    let f : Point × Point → Point × Point := fun a => (a.1, FluidFaces.next es a.1)
    have e : es.map f = es.map id := by
      refine List.map_congr_left fun a ha => ?_
      exact Prod.ext rfl (FluidFaces.lookup src ha)
    simpa [List.map_map, Function.comp_def, f] using e
  rw [eq] at perm
  exact perm


/-- Number of successful removals, number of key probes and space for
the ordered output in point records, including closure of loops. -/
theorem work (hh : 0 < h) :
    let es := segments g h δ p
    let order := es.map Prod.fst
    let out := (run g h δ p).tracks
    pops (FluidFaces.next es) order = es.length ∧
    probes (FluidFaces.next es) order ≤ 4 * es.length ∧
    out.flatten.length = es.length + out.length ∧ out.flatten.length ≤ 2 * es.length := by
  intro es order out
  have src := (unique_keys g h δ p hh).1
  have a := pop_count (FluidFaces.next es) src
  have b := probe_bound (FluidFaces.next es) src
  have c := output_size (FluidFaces.next es) src
  have l : order.length = es.length := List.length_map _
  change out.length ≤ order.length ∧ out.flatten.length = order.length + out.length at c
  rw [l] at c
  exact ⟨a.trans l, b.trans (by exact le_of_eq (congrArg (4 * ·) l)), c.2, by omega⟩

end QMKitChecks.FluidTracks
