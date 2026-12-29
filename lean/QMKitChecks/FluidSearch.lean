import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Searching overlapping windows without an initial position

Indices count elementary tiles. A window of side s contains s² tiles.
A tile survives the exclusion pass if a zero cannot be ruled out there.
For each such tile generate origins by subtracting possible offsets, then
remove repeats and windows that intersect a mask.

A surviving tile outside all accepted windows remains unresolved. Counts
here are bounds on distinct windows tested, before comparing trajectories.
They do not include the initial scan of the two frames.
-/
namespace QMKitChecks.FluidSearch

abbrev Tile := ℕ × ℕ

def inside (s : ℕ) (o p : Tile) : Prop :=
  o.1 ≤ p.1 ∧ p.1 < o.1+s ∧ o.2 ≤ p.2 ∧ p.2 < o.2+s

instance (s : ℕ) (o p : Tile) : Decidable (inside s o p) := by
  unfold inside
  infer_instance

def offsets (s : ℕ) := (Finset.range s) ×ˢ (Finset.range s)

/-- Truncated subtraction below zero can repeat an existing origin. -/
def origins (s : ℕ) (p : Tile) : Finset Tile :=
  (offsets s).image fun d => (p.1-d.1, p.2-d.2)

def candidates (nx ny s : ℕ) (possible masked : Finset Tile) : Finset Tile :=
  (possible.biUnion (origins s)).filter fun o =>
    o.1+s ≤ nx ∧ o.2+s ≤ ny ∧ ∀ p ∈ masked, ¬inside s o p

variable {nx ny s : ℕ} {possible masked : Finset Tile} {o p : Tile}

theorem mem_origins : o ∈ origins s p ↔ inside s o p := by
  simp only [origins, Finset.mem_image, offsets, Finset.mem_product, Finset.mem_range, inside]
  constructor
  · rintro ⟨d, ⟨dx,dy⟩, rfl⟩
    dsimp
    omega
  · intro h
    refine ⟨(p.1-o.1,p.2-o.2), ?_, ?_⟩
    · dsimp; omega
    · ext <;> dsimp <;> omega

theorem mem_candidates : o ∈ candidates nx ny s possible masked ↔
    (∃ p ∈ possible, inside s o p) ∧ o.1+s ≤ nx ∧ o.2+s ≤ ny ∧
      ∀ p ∈ masked, ¬inside s o p := by
  simp only [candidates, Finset.mem_filter, Finset.mem_biUnion, mem_origins]

theorem work :
    (candidates nx ny s possible masked).card ≤ possible.card * s^2 := by
  apply (Finset.card_filter_le _ _).trans
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ possible, s^2 := by
      apply Finset.sum_le_sum
      intro p _
      exact (Finset.card_image_le).trans (by simp [offsets, sq])
    _ = _ := by simp

/-- When exclusion is sound, every unmasked window that contains a
zero in one of its tiles is tested, including at shared tile edges. -/
theorem no_loss {α : Type*} {tile : Tile → Set α} {zero : α → Prop}
    (classify : ∀ p, p.1 < nx → p.2 < ny → p ∉ masked → p ∉ possible →
      ∀ x ∈ tile p, ¬zero x)
    (hx : o.1+s ≤ nx) (hy : o.2+s ≤ ny)
    (clear : ∀ p ∈ masked, ¬inside s o p)
    (hit : ∃ p, inside s o p ∧ ∃ x ∈ tile p, zero x) :
    o ∈ candidates nx ny s possible masked := by
  obtain ⟨p,hp,x,h,z⟩ := hit
  refine mem_candidates.mpr ⟨⟨p,?_,hp⟩,hx,hy,clear⟩
  by_contra out
  exact classify p (hp.2.1.trans_le hx) (hp.2.2.2.trans_le hy)
    (fun hm => clear p hm hp) out x h z

end QMKitChecks.FluidSearch
