import QMKitChecks.FluidLink

/-!
# Reciprocal nearest detections

The candidate mask contains the sign and reach tests. Among the candidates, keep a
strict minimum in a row only if the same entry is a strict minimum in its column.
The running minimum retains its cost even in a tie. A closer candidate can therefore
win outright after a tie, while a more distant one cannot.

This models the two independent directions of the scan in exact arithmetic. The order
of visits within each row or column is immaterial as long as each index occurs once.
-/

namespace QMKitChecks.FluidNearest

section Scan
variable {ι R : Type*} [LinearOrder R]

/-- No hit yet, a minimum shared by several hits, or a unique minimiser. -/
abbrev Best (R ι : Type*) := Option (R × Option ι)

/-- Update the best cost and the index to return, if unique. -/
def visit (d : ι → R) (i : ι) : Best R ι → Best R ι
  | none => some (d i, some i)
  | some (r, j) =>
    if d i < r then some (d i, some i)
    else if d i = r then some (r, none)
    else some (r, j)

private def better (r : R) : Best R ι → Prop
  | none => True
  | some (s, _) => r < s

private theorem better_visit (r : R) (d : ι → R) (i : ι) (b : Best R ι) :
    better r (visit d i b) ↔ r < d i ∧ better r b := by
  rcases b with _ | ⟨s,j⟩
  · simp [visit, better]
  rcases lt_trichotomy (d i) s with h | h | h
  · simp [visit, better, h]
    exact fun p => p.trans h
  · simp [visit, better, h]
  · simp [visit, better, h.not_gt, h.ne', and_iff_right_of_imp (fun p => lt_trans p h)]

private theorem better_fold (r : R) (d : ι → R) (xs : List ι) :
    better r (xs.foldr (visit d) none) ↔ ∀ i ∈ xs, r < d i := by
  induction xs with
  | nil => simp [better]
  | cons i xs ih => simp [better_visit, ih]

private theorem visit_some (d : ι → R) (i j : ι) (b : Best R ι) :
    visit d i b = some (d j, some j) ↔
      (i = j ∧ better (d j) b) ∨ (d j < d i ∧ b = some (d j, some j)) := by
  rcases b with _ | ⟨s,k⟩
  · simp [visit, better, and_iff_right_of_imp (fun e : i = j => congrArg d e)]
  rcases lt_trichotomy (d i) s with h | h | h
  · simp [visit, h, better]
    constructor
    · rintro ⟨_,rfl⟩
      exact Or.inl ⟨rfl,h⟩
    · rintro (⟨rfl,_⟩ | ⟨lt,eq,_⟩)
      · exact ⟨rfl,rfl⟩
      · exact (lt.not_ge (h.le.trans_eq eq)).elim
  · simp [visit, h, better]
    exact ⟨by rintro rfl; exact h.ge, fun lt eq => (lt.ne eq.symm).elim⟩
  · simp [visit, h.not_gt, h.ne', better]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact Or.inr ⟨h,rfl,rfl⟩
    · rintro (⟨rfl,lt⟩ | ⟨_,e⟩)
      · exact (lt.asymm h).elim
      · exact e

/-- A single scan finds precisely the strict minimum. -/
theorem scan_iff (d : ι → R) (j : ι) {xs : List ι} (nd : xs.Nodup) :
    xs.foldr (visit d) none = some (d j, some j) ↔
    j ∈ xs ∧ ∀ k ∈ xs, k ≠ j → d j < d k := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp nd
    rw [List.foldr_cons, visit_some, better_fold, ih hn, List.mem_cons, List.forall_mem_cons]
    by_cases e : i = j
    · subst i
      have ne : ∀ k ∈ xs, k ≠ j := by rintro k hk rfl; exact hi hk
      simp [hi]
      exact ⟨fun h k hk _ => h k hk, fun h k hk => h k hk (ne k hk)⟩
    · simp [e, Ne.symm e, and_left_comm]

private theorem cost_eq (d : ι → R) (xs : List ι) (r : R) (j : ι)
    (h : xs.foldr (visit d) none = some (r, some j)) : r = d j := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    rw [List.foldr_cons] at h
    rcases e : xs.foldr (visit d) none with _ | ⟨s,k⟩
    · simp [e, visit] at h
      exact h.1.symm.trans (congrArg d h.2)
    rw [e, visit] at h
    split at h
    · simp at h
      exact h.1.symm.trans (congrArg d h.2)
    split at h
    · simp at h
    exact ih (e.trans h)

variable {m n : ℕ}

/-- The index of the unique minimum over candidates, if it exists. -/
def winner (p : Fin n → Bool) (d : Fin n → R) : Option (Fin n) :=
  (((List.finRange n).filter p).foldr (visit d) none).bind Prod.snd

theorem winner_iff {p : Fin n → Bool} {d : Fin n → R} {j : Fin n} :
    winner p d = some j ↔ p j ∧ ∀ k, p k → k ≠ j → d j < d k := by
  have h := scan_iff d j ((List.nodup_finRange n).filter p)
  simp only [List.mem_filter, List.mem_finRange, true_and] at h
  rw [← h]
  unfold winner
  constructor
  · intro win
    obtain ⟨⟨r,k⟩, e, hk⟩ := Option.bind_eq_some_iff.mp win
    change k = some j at hk
    subst k
    rwa [← cost_eq _ _ _ _ e]
  · intro e
    rw [e]
    rfl

/-- Run the column scan against every row, including the rows whose own
minimum was absent or tied. -/
def partner (c : Fin m → Fin n → Bool) (d : Fin m → Fin n → R) (i : Fin m) : Option (Fin n) :=
  (winner (c i) (d i)).filter fun j =>
    winner (fun k => c k j) (fun k => d k j) == some i

/-- Reciprocal nearest links in input order. -/
def links (c : Fin m → Fin n → Bool) (d : Fin m → Fin n → R) : List (Fin m × Fin n) :=
  (List.finRange m).filterMap fun i => (partner c d i).map (Prod.mk i)

variable {c : Fin m → Fin n → Bool} {d : Fin m → Fin n → R}
  {i i' : Fin m} {j j' : Fin n}

theorem mem_partner : (i, j) ∈ links c d ↔ partner c d i = some j := by
  simp [links, List.mem_filterMap, List.mem_finRange, Option.map_eq_some_iff]

/-- Each endpoint sees this candidate strictly ahead of all its rivals. -/
theorem mem_links_iff :
    (i, j) ∈ links c d ↔ c i j ∧
      (∀ k, c i k → k ≠ j → d i j < d i k) ∧
      (∀ k, c k j → k ≠ i → d i j < d k j) := by
  simp [mem_partner, partner, Option.filter_eq_some_iff, winner_iff, and_assoc, and_left_comm]

/-- Equal distances at either end exclude the pair. -/
theorem row_tie (h : c i j') (ne : j' ≠ j) (eq : d i j = d i j') :
    (i, j) ∉ links c d :=
  fun pair => ((mem_links_iff.mp pair).2.1 j' h ne).ne eq

theorem column_tie (h : c i' j) (ne : i' ≠ i) (eq : d i j = d i' j) :
    (i, j) ∉ links c d :=
  fun pair => ((mem_links_iff.mp pair).2.2 i' h ne).ne eq

/-- No two output pairs can share just one endpoint. -/
theorem matching (a : (i, j) ∈ links c d) (b : (i', j') ∈ links c d) :
    i = i' ↔ j = j' := by
  obtain ⟨ha, ra, ca⟩ := mem_links_iff.mp a
  obtain ⟨hb, rb, cb⟩ := mem_links_iff.mp b
  constructor
  · rintro rfl
    by_contra h
    exact (ra _ hb (Ne.symm h)).asymm (rb _ ha h)
  · rintro rfl
    by_contra h
    exact (ca _ hb (Ne.symm h)).asymm (cb _ ha h)

/-- The stricter sole-candidate rule never returns a pair missed here. -/
theorem of_sole (d : Fin m → Fin n → R) (h : (i, j) ∈ FluidLink.links c) :
    (i, j) ∈ links c d := by
  obtain ⟨hc, row, col⟩ := FluidLink.mem_links_iff.mp h
  exact mem_links_iff.mpr ⟨hc, fun k hk ne => (ne (row k hk)).elim,
    fun k hk ne => (ne (col k hk)).elim⟩

/-- Input order rules out duplicate index pairs. -/
theorem ordered (c : Fin m → Fin n → Bool) (d : Fin m → Fin n → R) :
    (links c d).Pairwise (fun p q => p.1 < q.1) := by
  apply (List.pairwise_lt_finRange m).filterMap
  intro i i' h a ha b hb
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hb
  exact h

-- An early tie is displaced by a closer detection. The two crowded
-- pictures also show that mutual nearest need not mean mutual sole.
example : winner (fun _ => true) (![2, 3, 3] : Fin 3 → ℕ) = some 0 := by decide
example : links (fun _ _ => true) (![![1, 2], ![2, 1]] : Fin 2 → Fin 2 → ℕ) =
    [(0, 0), (1, 1)] := by decide

end Scan

-- Two equal signs occupy opposite ends of a diameter. Four short
-- moves exchange the positions. The measured distance is squared,
-- so both the cost and the inclusive cutoff are exact integers.
private def diameter (r : ℤ) (a b : ℤ × ℤ) :=
  let d := fun i j : Fin 2 =>
    let v := ![a, -a] i - ![b, -b] j
    v.1 ^ 2 + v.2 ^ 2
  links (fun i j => decide (d i j ≤ r ^ 2)) d

-- Ties at the quarter turn reject both pairs. A single long jump
-- gives two wrong identities without a tie or a missing link.
example :
    diameter 5 (6,0) (4,4) = [(0,0),(1,1)] ∧
    diameter 5 (4,4) (0,6) = [(0,0),(1,1)] ∧
    diameter 5 (0,6) (-4,4) = [(0,0),(1,1)] ∧
    diameter 5 (-4,4) (-6,0) = [(0,0),(1,1)] ∧
    diameter 10 (6,0) (0,6) = [] ∧
    diameter 20 (6,0) (-6,0) = [(0,1),(1,0)] := by decide

end QMKitChecks.FluidNearest
