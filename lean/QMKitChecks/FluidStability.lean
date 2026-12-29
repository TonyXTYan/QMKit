import QMKitChecks.FluidTracks

/-!
# When the entire directed track list survives phase and arithmetic errors

The input phases may cross the cut at either end of the principal interval.
The comparison uses a circular error per vertex, a separate error in each
raw difference and one in the distance from a half turn. A strict margin on
the reference data certifies the same ordered paths, masked cells and
ambiguous cells. A failed test gives no conclusion about a change.

The arithmetic model assumes a reliable missing-value flag, fixed represented
half period and tie tolerance, and exact comparisons on the reported values.
The test itself can run on rational representations of stored data.
-/

namespace QMKitChecks.FluidStability
open FluidFaces FluidTracks

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- `phase` bounds one vertex in circular distance. The two arithmetic
errors apply after reading the perturbed phases. -/
structure Errors (R : Type*) where
  phase : R
  difference : R
  gap : R

def Errors.total (e : Errors R) := 2 * e.phase + e.difference + e.gap

structure Arithmetic (R : Type*) where
  diff : R → R → R
  gap : R → R

def exactOps (h : R) : Arithmetic R := ⟨fun a b => b-a, fun d => abs (|d| - h)⟩

/-- The bound on the gap includes errors in calculating the absolute
difference from the represented half period. -/
structure Accurate (m : Arithmetic R) (h δ : R) (e : Errors R) : Prop where
  period : 0 < h
  band : 0 ≤ δ
  nonneg : 0 ≤ e.phase ∧ 0 ≤ e.difference ∧ 0 ≤ e.gap
  diff : ∀ a b, |a| ≤ h → |b| ≤ h → |m.diff a b - (b-a)| ≤ e.difference
  gap : ∀ d, |d| < 3*h → |m.gap d - abs (|d| - h)| ≤ e.gap

/-- The two subtractions in the array implementation. Negation and
absolute value are exact on the finite range in use. -/
def rounded (round : R → R) (h : R) : Arithmetic R :=
  ⟨fun a b => round (b-a), fun d => |round (|d|-h)|⟩

/-- Both exact inputs to rounding are at most two half periods in
magnitude on a certified edge. A relative bound with an absolute floor
therefore suffices, including at cancellation. -/
theorem rounding_accurate {h δ ε u α : R} {round : R → R}
    (hh : 0 < h) (hd : 0 ≤ δ) (he : 0 ≤ ε) (hu : 0 ≤ u) (ha : 0 ≤ α)
    (rule : ∀ x, |x| ≤ 2*h → |round x - x| ≤ u*|x| + α) :
    Accurate (rounded round h) h δ ⟨ε,u*(2*h)+α,u*(2*h)+α⟩ := by
  have bound (x : R) (hx : |x| ≤ 2*h) : |round x - x| ≤ u*(2*h)+α :=
    (rule x hx).trans (add_le_add_left (mul_le_mul_of_nonneg_left hx hu) α)
  have hn : 0 ≤ u*(2*h)+α := by positivity
  refine ⟨hh, hd, ⟨he, hn, hn⟩, ?_, ?_⟩
  · intro a b h₁ h₂
    apply bound
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  · intro d h₁
    exact (abs_abs_sub_abs_le _ _).trans
      (bound (|d|-h) (by rw [abs_le]; constructor <;> linarith [abs_nonneg d]))

/-- An integer number of periods is immaterial at one vertex. -/
def Close (h ε a u : R) (k : ℤ) : Prop :=
  |a| ≤ h ∧ |u| ≤ h ∧ |u - a - (2*h)*k| ≤ ε

def safe (h δ : R) (e : Errors R) (a b : R) : Bool :=
  decide (δ + e.total < abs (|b-a| - h))

private theorem margin {a b h E : R} (ha : |a| ≤ h) (hb : |b| ≤ h)
    (s : E < abs (|b-a| - h)) :
    |b-a + 2*h*(branch h a b : R)| < h-E := by
  rw [abs_le] at ha hb
  rw [lt_abs] at s
  unfold branch
  rw [abs_lt]
  split_ifs <;> norm_num <;> constructor <;> cases s <;>
    rcases le_total 0 (b-a) with hp|hn <;>
    first | rw [abs_of_nonneg hp] at *; linarith | rw [abs_of_nonpos hn] at *; linarith

/-- A raw difference between principal readings cannot need more than
one correction, provided its numerical error is below one half period. -/
private theorem branch_of_short {d h : R} {k : ℤ} (hh : 0 < h)
    (hd : |d| < 3*h) (hs : |d + 2*h*k| < h) :
    branch h 0 d = k := by
  rw [abs_lt] at hd hs
  have lo : (-2 : ℤ) < k := by
    by_contra! hn
    have u : (k : R) ≤ -2 := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_left u hh.le]
  have hi : k < (2 : ℤ) := by
    by_contra! hn
    have u : 2 ≤ (k : R) := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_left u hh.le]
  rcases (show k = -1 ∨ k = 0 ∨ k = 1 by omega) with rfl|rfl|rfl <;>
    norm_num at hs <;> unfold branch <;> split_ifs <;> first | rfl | exfalso; linarith

variable {h δ : R} {e : Errors R} {m : Arithmetic R}

/-- The two integer shifts at the ends change the recorded branch
correction by a difference. The extra terms cancel around a face. -/
theorem safe_edge {a b u v : R} {k l : ℤ} (acc : Accurate m h δ e)
    (left : Close h e.phase a u k) (right : Close h e.phase b v l)
    (ok : safe h δ e a b) :
    branch h 0 (m.diff u v) = branch h a b + k - l ∧ δ < m.gap (m.diff u v) := by
  obtain ⟨ep,ed,eg⟩ := acc.nonneg
  have hd := acc.band
  have hp := acc.period
  have ref := margin left.1 right.1 (of_decide_eq_true ok)
  have hu := left.2.1
  have hv := right.2.1
  have du := left.2.2
  have dv := right.2.2
  have err := acc.diff u v hu hv
  have hq : e.difference < h := by
    unfold Errors.total at ref
    linarith [abs_nonneg (b-a + 2*h*(branch h a b : R))]
  have raw : |m.diff u v| < 3*h := by
    rw [abs_le] at hu hv err
    rw [abs_lt]
    constructor <;> linarith
  have wrapped : |m.diff u v + 2*h*((branch h a b + k - l : ℤ) : R)| < h - δ - e.gap := by
    rw [abs_le] at du dv err
    rw [abs_lt] at ref ⊢
    unfold Errors.total at ref
    push_cast
    constructor <;> linarith
  have correction := branch_of_short hp raw (wrapped.trans_le (by linarith))
  refine ⟨correction, ?_⟩
  rw [← correction] at wrapped
  have good : δ + e.gap < abs (|m.diff u v| - h) := by
    rw [abs_lt] at wrapped
    unfold branch at wrapped
    rw [lt_abs]
    generalize m.diff u v = d at *
    split_ifs at wrapped <;> norm_num at wrapped <;>
      rcases le_total 0 d with h1 | h1
    all_goals first | rw [abs_of_nonneg h1]; first | left; linarith | right; linarith
                    | rw [abs_of_nonpos h1]; first | left; linarith | right; linarith
  linarith [(abs_le.mp (acc.gap (m.diff u v) raw)).1]

def safeFace (h δ : R) (e : Errors R) (p : Fin 4 → R) : Bool :=
  safe h δ e (p 0) (p 1) && safe h δ e (p 1) (p 2) &&
  safe h δ e (p 2) (p 3) && safe h δ e (p 3) (p 0)

/-- Replay the four reported differences in their original order. -/
def face (m : Arithmetic R) (h δ : R) (p : Fin 4 → R) : Bool × ℤ :=
  let a := m.diff (p 0) (p 1)
  let b := m.diff (p 1) (p 2)
  let c := m.diff (p 2) (p 3)
  let d := m.diff (p 3) (p 0)
  (decide (m.gap a ≤ δ) || decide (m.gap b ≤ δ) ||
    decide (m.gap c ≤ δ) || decide (m.gap d ≤ δ),
    branch h 0 a + branch h 0 b + branch h 0 c + branch h 0 d)

theorem face_stable (acc : Accurate m h δ e) {p q : Fin 4 → R}
    (close : ∀ i, ∃ k, Close h e.phase (p i) (q i) k) (ok : safeFace h δ e p) :
    face m h δ q = (false, winding h p) := by
  choose k hk using close
  simp only [safeFace, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ok
  obtain ⟨a₁,a₂⟩ := safe_edge acc (hk 0) (hk 1) a
  obtain ⟨b₁,b₂⟩ := safe_edge acc (hk 1) (hk 2) b
  obtain ⟨c₁,c₂⟩ := safe_edge acc (hk 2) (hk 3) c
  obtain ⟨d₁,d₂⟩ := safe_edge acc (hk 3) (hk 0) d
  simp [face, a₂.not_ge, b₂.not_ge, c₂.not_ge, d₂.not_ge, a₁,b₁,c₁,d₁,winding]
  omega

def safeCell (h δ : R) (e : Errors R) (v : Fin 8 → Option R) : Bool :=
  hidden v || (List.finRange 6).all fun f =>
    safeFace h δ e (fun i => (v (corners f i)).getD 0)

def replayCell (m : Arithmetic R) (h δ : R) (v : Fin 8 → Option R) : Status :=
  if hidden v then .masked else
    let obs := fun f => face m h δ (fun i => (v (corners f i)).getD 0)
    if (List.finRange 6).any (fun f => (obs f).1) then .ambiguous
    else choose (fun f => (obs f).2)

omit [IsStrictOrderedRing R] in
theorem exact_cell (h δ : R) (v : Fin 8 → Option R) :
    replayCell (exactOps h) h δ v = classify h δ v := by
  simp only [replayCell, classify, unsure, tie, near, face, exactOps, branch, Function.comp_apply, sub_zero]
  rfl

/-- The same mask, with circular perturbations allowed on visible samples. -/
def Matches (h ε : R) (p q : Option R) : Prop :=
  p.isNone = q.isNone ∧ ∃ k, Close h ε (p.getD 0) (q.getD 0) k

theorem cell_stable (acc : Accurate m h δ e) {v w : Fin 8 → Option R}
    (close : ∀ i, Matches h e.phase (v i) (w i)) (ok : safeCell h δ e v) :
    replayCell m h δ w = classify h δ v := by
  have hm : hidden w = hidden v := by
    unfold FluidFaces.hidden
    rw [show (fun i => (w i).isNone) = (fun i => (v i).isNone) from
      funext fun i => (close i).1.symm]
  by_cases masked : hidden v
  · simp [classify, replayCell, hm, masked]
  have safeAll : ∀ f, safeFace h δ e (fun i => (v (corners f i)).getD 0) := by
    simpa [safeCell, masked, List.all_eq_true] using ok
  have result (f : Face) :
      face m h δ (fun i => (w (corners f i)).getD 0) =
      (false,flux h (fun i => (v i).getD 0) f) :=
    face_stable acc (q := fun i => (w (corners f i)).getD 0)
      (fun i => (close (corners f i)).2) (safeAll f)
  have clear : unsure h δ (fun i => (v i).getD 0) = false := by
    simp only [unsure, List.any_eq_false]
    intro f _
    have hb {x y} (s : safe h δ e x y) : near h δ x y = false := by
      obtain ⟨a,b,c⟩ := acc.nonneg
      have s₁ := of_decide_eq_true s
      unfold Errors.total at s₁
      simp only [near, decide_eq_false_iff_not, not_le]
      linarith
    have hs := safeAll f
    simp only [safeFace, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := hs
    simp only [tie, Function.comp_apply, hb a,hb b,hb c,hb d,Bool.or_false, Bool.false_eq_true, not_false_eq_true]
  simp [classify, replayCell, hm, masked, result, clear]

variable (g : Grid) (p : Point → Option R)

/-- Check all cells of this stack, including spatial seams. -/
def certify (h δ : R) (e : Errors R) : Bool :=
  g.cells.all fun c => safeCell h δ e (vertices g.xPeriod g.yPeriod p c)

/-- Run the same two passes after replaying the reported differences.
The grid keys and dictionary operations are exact. -/
def replay (m : Arithmetic R) (h δ : R) : Result :=
  let state := fun c => replayCell m h δ (vertices g.xPeriod g.yPeriod p c)
  let es := g.cells.filterMap fun c =>
    match state c with
    | .segment i j => some (key g.xPeriod g.yPeriod c i, key g.xPeriod g.yPeriod c j)
    | _ => none
  ⟨FluidWalk.paths (FluidFaces.next es) (es.map Prod.fst),
    g.cells.filter fun c => state c == .masked,
    g.cells.filter fun c => state c == .ambiguous⟩

omit [IsStrictOrderedRing R] in
theorem exact_replay : replay g p (exactOps h) h δ = run g h δ p := by
  simp only [replay, exact_cell]
  rfl

/-- Equality of the full ordered output, including the two omission lists.
No search for a correspondence between perturbed paths is needed. -/
theorem tracks_stable (acc : Accurate m h δ e) {q : Point → Option R}
    (close : ∀ x, Matches h e.phase (p x) (q x)) (ok : certify g p h δ e) :
    replay g q m h δ = run g h δ p := by
  have eq (c) (hc : c ∈ g.cells) :
      replayCell m h δ (vertices g.xPeriod g.yPeriod q c) = status g h δ p c := by
    refine cell_stable acc ?_ (List.all_eq_true.mp ok c hc)
    intro i
    fin_cases i <;> apply close
  have es : (g.cells.filterMap fun c =>
      match replayCell m h δ (vertices g.xPeriod g.yPeriod q c) with
      | .segment i j => some (key g.xPeriod g.yPeriod c i, key g.xPeriod g.yPeriod c j)
      | _ => none) = segments g h δ p := by
    apply List.filterMap_congr
    intro c hc
    rw [eq c hc]
    rfl
  unfold replay run
  dsimp only
  rw [es]
  congr 1 <;> apply List.filter_congr <;> intro c hc <;> rw [eq c hc]

/-- The perturbations alone can include a wrap of the phase origin. -/
theorem exact_tracks {ε : R} (hh : 0 < h) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    {q : Point → Option R} (close : ∀ x, Matches h ε (p x) (q x))
    (ok : certify g p h δ ⟨ε,0,0⟩) :
    run g h δ q = run g h δ p := by
  rw [← exact_replay g q]
  exact tracks_stable g p ⟨hh,hd,⟨he, le_rfl, le_rfl⟩,
    by intros; simp [exactOps], by intros; simp [exactOps]⟩ close ok

/-- The phase cut can change a single branch correction without changing
the winding of the full face. Here the half period is eight units. -/
theorem across_cut :
    let a : Fin 4 → ℚ := ![7,-5,-1,3]
    let b : Fin 4 → ℚ := ![-8,-5,-1,3]
    safeFace 8 0 ⟨1,0,0⟩ a = true ∧
    branch 8 (a 0) (a 1) ≠ branch 8 (b 0) (b 1) ∧
    winding 8 a = 1 ∧ winding 8 b = 1 := by
  decide +kernel

/-- At equality the safe margin cannot be weakened. A perturbation of
one unit at each end changes an empty cell into an ambiguous one. -/
theorem equality_fails :
    let a : Fin 8 → Option ℚ := fun i => some (if i = 7 then 6 else 0)
    let b : Fin 8 → Option ℚ := fun i => some (if i = 7 then 7 else -1)
    safeCell 8 0 ⟨1,0,0⟩ a = false ∧
    classify 8 0 a = .empty ∧ classify 8 0 b = .ambiguous := by
  decide +kernel

end QMKitChecks.FluidStability
