import Mathlib.Data.List.Nodup
import Mathlib.Analysis.Real.Sqrt

/-!
# Linking vortices between two pictures

The rows and columns of `c` index detections, so even coincident detections count separately.
As in `fluid.link`, keep only rows with a single candidate and check that candidate's column
against *all* rows. A row with several candidates still counts in every one of those columns.

`candidate_iff` uses the displacement supplied to the test, already reduced to the shortest
route in a periodic box. The matching theorems concern the detections, and cannot tell whether
a vortex survived between pictures.
-/

namespace QMKitChecks.FluidLink

/-- The two senses of rotation are represented by the two Boolean values. Squaring the
distance makes the same test executable on exact rational data. -/
def candidate {R : Type*} [Mul R] [Add R] [LE R] [DecidableLE R]
    (s t : Bool) (dx dy reach : R) : Bool :=
  decide (s = t ∧ dx * dx + dy * dy ≤ reach * reach)

/-- On real displacements the test includes the boundary of the disc of radius `reach`. -/
theorem candidate_iff {s t : Bool} {dx dy reach : ℝ} (hr : 0 ≤ reach) :
    candidate s t dx dy reach ↔ s = t ∧ Real.sqrt (dx ^ 2 + dy ^ 2) ≤ reach := by
  simp [candidate, Real.sqrt_le_iff, hr, pow_two]

variable {m n : ℕ}

private def choices (p : Fin n → Bool) := (List.finRange n).filter p

private theorem mem_choices {p : Fin n → Bool} {j : Fin n} :
    j ∈ choices p ↔ p j := by simp [choices, List.mem_finRange]

private theorem one_iff {p : Fin n → Bool} {j : Fin n} (hj : p j) :
    (choices p).length = 1 ↔ ∀ k, p k → k = j := by
  have h := mem_choices.mpr hj
  constructor
  · intro hlen k hk
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
    have h' := mem_choices.mpr hk
    rw [ha, List.mem_singleton] at h h'
    exact h'.trans h.symm
  · intro sole
    have hd : (choices p).Nodup := (List.nodup_finRange n).filter p
    suffices choices p = [j] by simp [this]
    by_contra hne
    rcases (hd.ne_singleton_iff j).mp hne with he | ⟨k, hk, hkj⟩
    · exact List.ne_nil_of_mem h he
    · exact hkj (sole k (mem_choices.mp hk))

variable (c : Fin m → Fin n → Bool)

/-- How many candidates the earlier detection has in the later picture. -/
def before (i : Fin m) := (choices (c i)).length

/-- How many earlier detections could give this later one. -/
def after (j : Fin n) := (choices fun i => c i j).length

private def partner (i : Fin m) : Option (Fin n) :=
  match choices (c i) with
  | [j] => if after c j = 1 then some j else none
  | _ => none

/-- The index pairs returned by `link`, in the order of the first picture. -/
def links : List (Fin m × Fin n) :=
  (List.finRange m).filterMap fun i => (partner c i).map (Prod.mk i)

variable {c} {i i' : Fin m} {j j' : Fin n}

private theorem partner_iff :
    partner c i = some j ↔ c i j ∧ before c i = 1 ∧ after c j = 1 := by
  unfold partner before
  rw [← mem_choices]
  match choices (c i) with
  | [] => simp
  | [k] => by_cases h : j = k <;> simp [h, eq_comm]
  | _ :: _ :: _ => simp

/-- Count every candidate at both ends before discarding any ambiguous matches. -/
theorem mem_links_counts :
    (i, j) ∈ links c ↔ c i j ∧ before c i = 1 ∧ after c j = 1 := by
  simp [links, List.mem_filterMap, List.mem_finRange, Option.map_eq_some_iff, partner_iff]

/-- Soundness and completeness. Keep exactly the pairs that are each other's sole candidate. -/
theorem mem_links_iff :
    (i, j) ∈ links c ↔ c i j ∧ (∀ k, c i k → k = j) ∧ (∀ k, c k j → k = i) := by
  rw [mem_links_counts]
  apply and_congr_right
  intro h
  exact and_congr (one_iff h) (one_iff (p := fun k => c k j) h)

/-- The links are an injective partial matching. Sharing either end forces the other to agree. -/
theorem matching (h : (i, j) ∈ links c) (h' : (i', j') ∈ links c) :
    i = i' ↔ j = j' := by
  obtain ⟨hc, -, -⟩ := mem_links_iff.mp h
  obtain ⟨-, row, col⟩ := mem_links_iff.mp h'
  constructor
  · rintro rfl
    exact row j hc
  · rintro rfl
    exact col i hc

/-- Each earlier index occurs at most once, and the output keeps the original order. -/
theorem links_ordered (c : Fin m → Fin n → Bool) :
    (links c).Pairwise (fun a b => a.1 < b.1) := by
  apply (List.pairwise_lt_finRange m).filterMap
  intro i i' h a ha b hb
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact h

-- The first two rows compete for column zero. Removing the ambiguous second row too
-- early would let the first through. The last column has the opposite sign.
private def crowded (i : Fin 3) (j : Fin 4) : Bool :=
  candidate true (j != 3) ((![0, 2, 5, 4] j : ℤ) - ![0, 1, 4] i) 0 1

example : List.ofFn (before crowded) = [1, 2, 1] ∧
    List.ofFn (after crowded) = [2, 1, 1, 0] ∧ links crowded = [(2, 2)] := by decide

end QMKitChecks.FluidLink
