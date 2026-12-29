import QMKitChecks.FluidSearch
import QMKitChecks.FluidTimeSearch

/-!
# Stopping a spatial search before a time split

An interval can be accepted only if each surviving tile is covered by
a retained window and no tile is masked. Retained windows must have
passed the fit. Thus one uncovered tile can force a split before the
other windows are tested. At the depth cap the search still needs to
report every available patch. This test is only for splittable intervals.
-/

namespace QMKitChecks.FluidPrune
open FluidSearch

/-- All admissible origins that could cover this tile. -/
def options (nx ny s : ℕ) (masked : Finset Tile) (p : Tile) :=
  candidates nx ny s {p} masked

variable {nx ny s : ℕ} {p o : Tile} {possible masked tested kept : Finset Tile}

theorem options_iff (hp : p ∈ possible) :
    o ∈ options nx ny s masked p ↔
    o ∈ candidates nx ny s possible masked ∧ inside s o p := by
  simp only [options, mem_candidates, Finset.mem_singleton, exists_eq_left]
  constructor
  · exact fun h => ⟨⟨⟨p, hp, h.1⟩, h.2⟩, h.1⟩
  · exact fun h => ⟨h.2, h.1.2⟩

/-- Testing a new tile costs at most s² new fits. Earlier fits can
be reused and at most this many origins can be added to the cache. -/
theorem marginal (tested : Finset Tile) :
    (options nx ny s masked p \ tested).card ≤ s^2 := by
  apply (Finset.card_le_card Finset.sdiff_subset).trans
  simpa [options] using (work (nx := nx) (ny := ny) (s := s)
    (possible := {p}) (masked := masked))

theorem cache_size (hp : p ∈ possible)
    (old : tested ⊆ candidates nx ny s possible masked)
    (added : kept ⊆ options nx ny s masked p \ tested) :
    Disjoint tested kept ∧ (tested ∪ kept).card ≤ possible.card * s^2 := by
  have sub : tested ∪ kept ⊆ candidates nx ny s possible masked := by
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact old h
    · exact ((options_iff hp).mp (Finset.mem_sdiff.mp (added h)).1).1
  exact ⟨Finset.disjoint_left.mpr (fun _ ht hk => (Finset.mem_sdiff.mp (added hk)).2 ht),
    (Finset.card_le_card sub).trans work⟩

def complete (s : ℕ) (possible masked kept : Finset Tile) : Prop :=
  masked = ∅ ∧ ∀ p ∈ possible, ∃ o ∈ kept, inside s o p

/-- Even allowing arbitrary further removals by the duplicate and
ambiguity checks, a masked tile or a failed list of fits forces refusal. -/
theorem obstruction {fit : Tile → Bool}
    (sound : ∀ o ∈ kept, o ∈ candidates nx ny s possible masked ∧ fit o)
    (bad : masked.Nonempty ∨ ∃ p ∈ possible, ∀ o ∈ options nx ny s masked p, fit o = false) :
    ¬complete s possible masked kept := by
  rintro ⟨empty,cover⟩
  rcases bad with hm | ⟨p,hp,h⟩
  · exact hm.ne_empty empty
  obtain ⟨o,ho,hp'⟩ := cover p hp
  obtain ⟨hc,ok⟩ := sound o ho
  exact Bool.noConfusion (ok.symm.trans (h o ((options_iff hp).mpr ⟨hc,hp'⟩)))

/-- Any sound early refusal preserves the entire time search report,
including the order of frames, unresolved leaves and call counts. -/
theorem schedule {α : Type*} (read : ℚ → α) (full stop : ℚ → ℚ → α → α → Bool)
    (sound : ∀ a b x y, stop a b x y → full a b x y = false) (d : ℕ) (a b : ℚ) :
    FluidTimeSearch.search read
      (fun l r x y => if stop l r x y then false else full l r x y) d a b =
    FluidTimeSearch.search read full d a b := by
  have same : (fun l r x y => if stop l r x y then false else full l r x y) = full := by
    funext l r x y
    split
    · exact (sound _ _ _ _ (by assumption)).symm
    · rfl
  rw [same]

end QMKitChecks.FluidPrune
