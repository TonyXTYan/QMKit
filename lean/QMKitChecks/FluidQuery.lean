import QMKitChecks.FluidNearestScan

/-!
# Optimal number of pair queries without geometric information

A deterministic decision tree can only inspect a cell by asking for
its optional cost. Its next question may depend on all previous answers.
All branches terminate and repeated queries are charged again. There is
no restriction on computation between queries. No relation between
different cells is assumed.

This bound concerns arbitrary masks and costs. It gives no lower bound
on arithmetic or storage, or on a search given point coordinates or a
spatial index.
-/

namespace QMKitChecks.FluidQuery

open FluidNearestScan

inductive Tree (R : Type*) (m n : ℕ) where
  | done (links : List (Fin m × Fin n))
  | ask (i : Fin m) (j : Fin n) (next : Option R → Tree R m n)

variable {R : Type*} {m n : ℕ}

abbrev Oracle (R : Type*) (m n : ℕ) := Fin m → Fin n → Option R

def output (f : Oracle R m n) : Tree R m n → List (Fin m × Fin n)
  | .done ps => ps
  | .ask i j next => output f (next (f i j))

def queries (f : Oracle R m n) : Tree R m n → List (Fin m × Fin n)
  | .done _ => []
  | .ask i j next => (i,j) :: queries f (next (f i j))

/-- Changing only unqueried cells cannot change the answer. -/
theorem indistinguishable (q : Tree R m n) (f g : Oracle R m n)
    (same : ∀ i j, (i,j) ∈ queries f q → f i j = g i j) :
    output f q = output g q := by
  induction q with
  | done => rfl
  | ask i j next ih =>
    rw [output, output, ← same i j (by simp [queries])]
    apply ih
    exact fun a b h => same a b (List.mem_cons_of_mem _ h)

variable [LinearOrder R]

def Correct (q : Tree R m n) : Prop :=
  ∀ (c : Fin m → Fin n → Bool) (d : Fin m → Fin n → R),
    output (fun i j => if c i j then some (d i j) else none) q = FluidNearest.links c d

/-- A single finite cost hidden at any missed cell would give a link
where previously there was none. -/
theorem necessary [Nonempty R] (q : Tree R m n) (h : Correct q) (i : Fin m) (j : Fin n) :
    (i,j) ∈ queries (fun _ _ => none) q := by
  obtain ⟨r⟩ := ‹Nonempty R›
  let c := fun a b => decide ((a,b) = (i,j))
  let d := fun (_ : Fin m) (_ : Fin n) => r
  by_contra miss
  have same : output (fun _ _ => none) q =
      output (fun a b => if c a b then some (d a b) else none) q := by
    apply indistinguishable
    intro a b mem
    have ne : (a,b) ≠ (i,j) := fun e => miss (e ▸ mem)
    simp only [c, decide_eq_true_eq, ite_eq_right ne]
  have empty : output (fun _ _ => none) q = FluidNearest.links (fun _ _ => false) d := by
    simpa using h (fun _ _ => false) d
  have hit : (i,j) ∈ FluidNearest.links c d := by
    simp [FluidNearest.mem_links_iff, c]
  rw [empty, h] at same
  rw [← same] at hit
  simp [FluidNearest.mem_links_iff] at hit

theorem lower_bound [Nonempty R] (q : Tree R m n) (h : Correct q) :
    m*n ≤ (queries (fun _ _ => none) q).length := by
  have sub : Finset.univ ⊆ (queries (fun _ _ => none) q).toFinset := by
    rintro ⟨i,j⟩ _
    exact List.mem_toFinset.mpr (necessary q h i j)
  simpa using (Finset.card_le_card sub).trans (List.toFinset_card_le _)

/-- Decision tree for the streaming scan. The schedule is a proof
device, independent of the storage used by the vector implementation. -/
def plan (s : State R m n) : List (Fin m × Fin n) → Tree R m n
  | [] => .done (finish s).pairs
  | (i,j) :: ps => .ask i j fun v => plan (visit (fun _ _ => v) i j s) ps

private theorem plan_spec (s : State R m n) (ps : List (Fin m × Fin n)) (f : Oracle R m n) :
    output f (plan s ps) =
      (finish (ps.foldl (fun a p => visit f p.1 p.2 a) s)).pairs ∧
    queries f (plan s ps) = ps := by
  induction ps generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨out, path⟩ := ih (visit (fun _ _ => f i j) i j s)
    exact ⟨out, congrArg (List.cons (i,j)) path⟩

def exhaustive : Tree R m n :=
  plan empty (((List.finRange m).product (List.finRange n)).reverse)

theorem exhaustive_correct : Correct (exhaustive : Tree R m n) := by
  intro c d
  rw [← links_eq]
  unfold exhaustive
  rw [(plan_spec _ _ _).1]
  simp only [List.foldl_reverse, List.product, List.foldr_flatMap, List.foldr_map]
  rfl

theorem exhaustive_count (f : Oracle R m n) :
    (queries f exhaustive).length = m*n := by
  simp [exhaustive, (plan_spec _ _ _).2, List.product, List.length_flatMap]

/-- The least possible uniform bound on the number of queries. -/
theorem optimal (R : Type*) [LinearOrder R] [Nonempty R] (m n : ℕ) :
    IsLeast {k : ℕ | ∃ q : Tree R m n, Correct q ∧ ∀ f, (queries f q).length ≤ k} (m*n) := by
  refine ⟨⟨exhaustive, exhaustive_correct, fun f => (exhaustive_count f).le⟩, ?_⟩
  rintro k ⟨q, h, bound⟩
  exact (lower_bound q h).trans (bound _)

end QMKitChecks.FluidQuery
