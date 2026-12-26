import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# From a cell of phase samples to a directed segment

Use the half-period `h` in the same units as the samples. The implementation
uses π and a tolerance of 10⁻¹² radians. Keeping both parameters explicit
lets us check rational examples in turns. Each face is visited anticlockwise
from outside. We sum branch corrections alone, since raw differences telescope.

Face keys are centres in half grid steps, with x first. The normal coordinate
is even and both tangential coordinates are odd. A zero period denotes an
open axis. Time is always open.
-/

namespace QMKitChecks.FluidFaces

abbrev Point := ℕ × ℕ × ℕ
abbrev Face := Fin 6

/-- Successor with an optional seam. -/
def advance (n x : ℕ) := if x+1 = n then 0 else x+1

theorem seam (n : ℕ) (hn : 0 < n) : advance n (n-1) = 0 := by
  simp [advance, Nat.sub_add_cancel hn]

theorem advance_injective (n : ℕ) : Function.Injective (advance n) := by
  intro x y he
  unfold advance at he
  split at he <;> split at he <;> omega

/-- The eight vertices, in increasing binary order with x in the low bit. -/
def vertices {T : Type*} (nx ny : ℕ) (p : Point → T) (c : Point) : Fin 8 → T :=
  let (x,y,t) := c
  let u := advance nx x
  let v := advance ny y
  ![p (x,y,t), p (u,y,t), p (x,v,t), p (u,v,t),
    p (x,y,t+1), p (u,y,t+1), p (x,v,t+1), p (u,v,t+1)]

def key (nx ny : ℕ) (c : Point) : Face → Point :=
  let (x,y,t) := c
  ![(2*x,2*y+1,2*t+1), (2*advance nx x,2*y+1,2*t+1),
    (2*x+1,2*y,2*t+1), (2*x+1,2*advance ny y,2*t+1),
    (2*x+1,2*y+1,2*t), (2*x+1,2*y+1,2*(t+1))]

/-- Each shared face has one key, including at the spatial seams. -/
theorem shared (nx ny x y t : ℕ) :
    key nx ny (x,y,t) 1 = key nx ny (advance nx x,y,t) 0 ∧
    key nx ny (x,y,t) 3 = key nx ny (x,advance ny y,t) 2 ∧
    key nx ny (x,y,t) 5 = key nx ny (x,y,t+1) 4 := by
  exact ⟨rfl,rfl,rfl⟩

def corners : Face → Fin 4 → Fin 8 := ![
  ![0,4,6,2], ![1,3,7,5], ![0,1,5,4], ![2,6,7,3], ![0,2,3,1], ![4,5,7,6]]

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def branch (h a b : R) : ℤ :=
  if b-a < -h then 1 else if h < b-a then -1 else 0

def winding (h : R) (p : Fin 4 → R) : ℤ :=
  branch h (p 0) (p 1) + branch h (p 1) (p 2) +
  branch h (p 2) (p 3) + branch h (p 3) (p 0)

def flux (h : R) (p : Fin 8 → R) (i : Face) := winding h (p ∘ corners i)

def near (h δ a b : R) : Bool := decide (abs (|b-a| - h) ≤ δ)

def tie (h δ : R) (p : Fin 4 → R) : Bool :=
  near h δ (p 0) (p 1) || near h δ (p 1) (p 2) ||
  near h δ (p 2) (p 3) || near h δ (p 3) (p 0)

variable {h δ : R}

theorem reverse (hh : 0 < h) (a b : R) : branch h a b = -branch h b a := by
  unfold branch
  split_ifs <;> first | norm_num1; done | exfalso; linarith

/-- Every edge occurs twice, with opposite traversal. -/
theorem balance (hh : 0 < h) (p : Fin 8 → R) : ∑ i, flux h p i = 0 := by
  simp [Fin.sum_univ_succ, flux, winding, corners]
  rw [reverse hh (p 4) (p 0), reverse hh (p 6) (p 4), reverse hh (p 2) (p 6),
    reverse hh (p 0) (p 2), reverse hh (p 3) (p 1), reverse hh (p 7) (p 3),
    reverse hh (p 5) (p 7), reverse hh (p 1) (p 5), reverse hh (p 1) (p 0),
    reverse hh (p 4) (p 5), reverse hh (p 6) (p 7), reverse hh (p 3) (p 2)]
  omega

private theorem short (hh : 0 < h) (hd : 0 ≤ δ) {a b : R}
    (ha : |a| ≤ h) (hb : |b| ≤ h) (ht : near h δ a b = false) :
    |b-a + 2*h*(branch h a b : R)| < h := by
  rw [abs_le] at ha hb
  simp [near] at ht
  have ne := (lt_of_le_of_lt hd ht).ne'
  have high : b-a ≠ h := by
    intro e
    exact ne (by rw [e, abs_of_pos hh, sub_self, abs_zero])
  have low : b-a ≠ -h := by
    intro e
    exact ne (by rw [e, abs_neg, abs_of_pos hh, sub_self, abs_zero])
  rw [abs_lt]
  unfold branch
  split_ifs <;> norm_num <;> constructor <;> linarith +splitNe

theorem unit_winding (hh : 0 < h) (hd : 0 ≤ δ) (p : Fin 4 → R)
    (hp : ∀ i, |p i| ≤ h) (ht : tie h δ p = false) :
    -1 ≤ winding h p ∧ winding h p ≤ 1 := by
  simp only [tie, Bool.or_eq_false_iff] at ht
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ht
  have A := abs_lt.mp (short hh hd (hp 0) (hp 1) a)
  have B := abs_lt.mp (short hh hd (hp 1) (hp 2) b)
  have C := abs_lt.mp (short hh hd (hp 2) (hp 3) c)
  have D := abs_lt.mp (short hh hd (hp 3) (hp 0) d)
  have hw : -2 < (winding h p : R) ∧ (winding h p : R) < 2 := by
    constructor <;> apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*h by positivity) <;>
      unfold winding <;> push_cast <;> linarith
  have hw' : -2 < winding h p ∧ winding h p < 2 := by exact_mod_cast hw
  omega

end

inductive Status where
  | masked
  | ambiguous
  | empty
  | segment (entry exit : Face)
  deriving DecidableEq, Repr

def active (w : Face → ℤ) : List Face := (List.finRange 6).filter fun i => w i != 0

def choose (w : Face → ℤ) : Status :=
  match active w with
  | [] => .empty
  | [i,j] => if w i < 0 then .segment i j else .segment j i
  | _ => .ambiguous

private theorem pair {w : Face → ℤ} {i j : Face} (hw : ∑ f, w f = 0)
    (ha : active w = [i,j]) :
    i ≠ j ∧ w i ≠ 0 ∧ w i + w j = 0 := by
  have nd : (active w).Nodup := (List.nodup_finRange 6).filter _
  have wi : i ∈ active w := by simp [ha]
  refine ⟨by simpa [ha] using nd, by simpa [active, List.mem_filter] using wi, ?_⟩
  have s : (active w).toFinset.sum w = ∑ f, w f := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro f _ hf
    simpa [active] using hf
  rw [List.sum_toFinset _ nd, hw, ha] at s
  simpa using s

theorem chosen {w : Face → ℤ} (hw : ∑ f, w f = 0)
    {i j : Face} (ok : choose w = .segment i j) :
    i ≠ j ∧ w i < 0 ∧ 0 < w j ∧ (∀ f, w f ≠ 0 ↔ f = i ∨ f = j) := by
  unfold choose at ok
  split at ok <;> try contradiction
  rename_i a b ha
  obtain ⟨ne, nz, sum⟩ := pair hw ha
  have mem (f) : w f ≠ 0 ↔ f = a ∨ f = b := by
    have eq : f ∈ active w ↔ w f ≠ 0 := by simp [active]
    rw [← eq, ha]
    simp
  split at ok <;> cases ok
  · exact ⟨ne, by omega, by omega, mem⟩
  · exact ⟨ne.symm, by omega, by omega, fun f => (mem f).trans or_comm⟩

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def hidden (v : Fin 8 → Option R) : Bool :=
  (List.finRange 8).any fun i => (v i).isNone

def unsure (h δ : R) (p : Fin 8 → R) : Bool :=
  (List.finRange 6).any fun i => tie h δ (p ∘ corners i)

/-- No arbitrary filling of missing data can create a segment. -/
def classify (h δ : R) (v : Fin 8 → Option R) : Status :=
  if hidden v then .masked else
  let p := fun i => (v i).getD 0
  if unsure h δ p then .ambiguous else choose (flux h p)

variable {h δ : R} {v : Fin 8 → Option R}

omit [IsStrictOrderedRing R] in
theorem masked_iff : classify h δ v = .masked ↔ ∃ i, v i = none := by
  have hm : hidden v ↔ ∃ i, v i = none := by simp [hidden, List.any_eq_true]
  rw [← hm]
  unfold classify
  split
  · simp_all
  · simp only [choose]
    split <;> (try split) <;> (try split) <;> simp_all

omit [IsStrictOrderedRing R] in
theorem uncertain (clear : hidden v = false)
    (ht : ∃ i, tie h δ ((fun k => (v k).getD 0) ∘ corners i)) :
    classify h δ v = .ambiguous := by
  simp [classify, clear, unsure, List.any_eq_true, ht]

omit [IsStrictOrderedRing R] in
theorem multiple (clear : hidden v = false)
    (many : 2 < (active (flux h fun i => (v i).getD 0)).length) :
    classify h δ v = .ambiguous := by
  simp only [classify, clear, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · unfold choose
    split <;> simp_all

theorem oriented (hh : 0 < h) (hd : 0 ≤ δ)
    (hp : ∀ k, |(v k).getD 0| ≤ h) {i j : Face} (ok : classify h δ v = .segment i j) :
    let w := flux h (fun k => (v k).getD 0)
    i ≠ j ∧ w i = -1 ∧ w j = 1 ∧ (∀ f, w f ≠ 0 ↔ f = i ∨ f = j) := by
  intro w
  unfold classify at ok
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i hu
  obtain ⟨ne,a,b,mem⟩ := chosen (balance hh _) ok
  have bound (k) : -1 ≤ w k ∧ w k ≤ 1 := by
    apply unit_winding hh hd _ (fun l => hp (corners k l))
    simp [unsure, List.any_eq_true] at hu
    exact hu k
  exact ⟨ne, le_antisymm (by change w i < 0 at a; omega) (bound i).1,
    le_antisymm (bound j).2 (by change 0 < w j at b; omega), mem⟩
end

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem backwards {h : R} (hh : 0 < h) (a b c d : R) :
    branch h a b + branch h b c + branch h c d + branch h d a =
    -(branch h a d + branch h d c + branch h c b + branch h b a) := by
  rw [reverse hh a b, reverse hh b c, reverse hh c d, reverse hh d a]
  omega

/-- Matching centres in different cells carry opposite windings. The field
is sampled on the grid, so the two loops use the same four values. -/
theorem same_key {nx ny : ℕ} {h : R} (hh : 0 < h) (p : Point → R)
    {c d : Point} {i j : Face} (he : key nx ny c i = key nx ny d j) :
    c = d ∧ i = j ∨
    flux h (vertices nx ny p c) i = -flux h (vertices nx ny p d) j := by
  rcases c with ⟨x,y,t⟩
  rcases d with ⟨u,v,s⟩
  fin_cases i <;> fin_cases j <;> simp [key, Prod.ext_iff] at he <;>
    (try omega)
  all_goals
    rcases he with ⟨h₁,h₂,h₃⟩
    try
      first
      | replace h₁ := advance_injective nx h₁
      | replace h₂ := advance_injective ny h₂
    first
    | left; simp [h₁,h₂,h₃]; done
    | right; simp [flux, vertices, corners, winding, h₁,h₂,h₃, -neg_add_rev]; exact backwards hh _ _ _ _

variable (nx ny : ℕ) (h δ : R) (p : Point → Option R)

/-- Only regular occupied cells contribute to the walk. -/
def edge (c : Point) : Option (Point × Point) :=
  match classify h δ (vertices nx ny p c) with
  | .segment i j => some (key nx ny c i, key nx ny c j)
  | _ => none

private theorem signed {c : Point} {a : Point × Point} (hh : 0 < h)
    (e : edge nx ny h δ p c = some a) :
    let w := flux h (vertices nx ny (fun x => (p x).getD 0) c)
    ∃ i j, a = (key nx ny c i, key nx ny c j) ∧ w i < 0 ∧ 0 < w j := by
  unfold edge at e
  split at e <;> try contradiction
  rename_i i j he
  unfold classify at he
  split at he <;> try contradiction
  dsimp only at he
  split at he <;> try contradiction
  obtain ⟨_,hin,hout,_⟩ := chosen (balance hh _) he
  have eq : (fun k => (vertices nx ny p c k).getD 0) =
      vertices nx ny (fun x => (p x).getD 0) c := by
    funext k
    fin_cases k <;> rfl
  rw [eq] at hin hout
  exact ⟨i,j,(Option.some.inj e).symm,hin,hout⟩

/-- No overwriting a starting key or branching at an ending key. This
also covers holes, ambiguous cells and periodic spatial boundaries. -/
theorem endpoints (hh : 0 < h) {cells : List Point} (nd : cells.Nodup) :
    let es := cells.filterMap (edge nx ny h δ p)
    (es.map Prod.fst).Nodup ∧ (es.map Prod.snd).Nodup := by
  intro es
  have both : es.Pairwise (fun a b => a.1 ≠ b.1 ∧ a.2 ≠ b.2) := by
    rw [List.pairwise_filterMap]
    refine (List.nodup_iff_pairwise_ne.mp nd).imp ?_
    intro c d ne a ea b eb
    obtain ⟨i,j,rfl,hi,hj⟩ := signed nx ny h δ p hh ea
    obtain ⟨u,v,rfl,hu,hv⟩ := signed nx ny h δ p hh eb
    constructor
    · intro e
      rcases same_key hh (fun x => (p x).getD 0) (c := c) (d := d)
        (nx := nx) (ny := ny) (i := i) (j := u) e with eq | eq
      · exact ne eq.1
      · omega
    · intro e
      rcases same_key hh (fun x => (p x).getD 0) (c := c) (d := d)
        (nx := nx) (ny := ny) (i := j) (j := v) e with eq | eq
      · exact ne eq.1
      · omega
  rw [List.nodup_iff_pairwise_ne, List.nodup_iff_pairwise_ne, List.pairwise_map,
    List.pairwise_map]
  exact ⟨both.imp fun h => h.1, both.imp fun h => h.2⟩

end

/-- A list lookup represents the dictionary only on retained source keys. -/
def next (es : List (Point × Point)) (x : Point) : Point := (es.lookup x).getD x

theorem lookup {es : List (Point × Point)} (nd : (es.map Prod.fst).Nodup)
    {a : Point × Point} (ha : a ∈ es) : next es a.1 = a.2 := by
  induction es with
  | nil => contradiction
  | cons b es ih =>
    rcases b with ⟨s,t⟩
    simp only [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp ha with eq | mem
    · subst a
      simp [next, List.lookup]
    · have ne : a.1 ≠ s := fun e => nd.1 (List.mem_map.mpr ⟨a,mem,e⟩)
      have no : (a.1 == s) = false := by simp [ne]
      simpa [next, List.lookup, no] using ih nd.2 mem

theorem targets {es : List (Point × Point)} (nd : (es.map Prod.fst).Nodup) :
    (es.map Prod.fst).map (next es) = es.map Prod.snd := by
  rw [List.map_map]
  exact List.map_congr_left fun _ ha => lookup nd ha


private theorem not_one {w : Face → ℤ} (sum : ∑ i, w i = 0) (f : Face) :
    active w ≠ [f] := by
  intro he
  have nz : w f ≠ 0 := by
    have m : f ∈ active w := by simp [he]
    simpa [active] using m
  have eq : (active w).toFinset.sum w = ∑ i, w i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simpa [active] using hi
  simp [he, sum, nz] at eq

/-- With balanced flux a single occupied face is impossible. -/
theorem ambiguous_iff {w : Face → ℤ} (sum : ∑ i, w i = 0) :
    choose w = .ambiguous ↔ 2 < (active w).length := by
  unfold choose
  cases he : active w with
  | nil => simp
  | cons i is =>
    cases is with
    | nil => exact (not_one sum i he).elim
    | cons j js => cases js <;> simp; split <;> simp

end QMKitChecks.FluidFaces
