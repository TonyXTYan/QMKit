/-
One particle on a flat grid between walls of any shape: the pieces, the matrix and the solver by rows of `solve2d.py`.
-/
import QMKitChecks.Levels
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation
import Mathlib.LinearAlgebra.Matrix.PosDef
/-!
# Walls of any shape

* `pieces_right` : `_pieces` gives the connected pieces, each point in exactly one, and neighbours together.
* `whole_levels`, `piece_state` : the levels of the whole are those of its pieces, each as often as it occurs, and a state of a piece with zeros on the rest is one of the whole.
* `share_between`, `entry_symmetric`, `above_shift` : a wall leaves a share between `NEAR_WALL` and 1 of a step; the matrix stays symmetric, and all its levels lie above the lowest `V`.
  The seam, where the grid closes on itself, is a wall like the others.
* `pivot_positive`, `taken_away`, `rows_solved` : the elimination, a whole row of the grid at a time: every block that it inverts is positive, one line of the code is one step of it, and
  down and up again solves the equation.
* `solve2d_inverse`, `piece_inverse` : so `_Inverse` is exactly the inverse of the matrix of a piece less `shift`.

`Lanczos.lean` goes on from there. In the code the two axes may change places first, which only names them the other way round. The elimination by single places in the JavaScript track is in
`Elimination.lean`. Not here: how near the levels of the grid are to those of the region, the sorting of the list, and the rounding.
-/

open Finset

namespace QMKitChecks.Shapes

/-! ### The pieces -/

section pieces
variable {P : Type*} [DecidableEq P] (beside : P → List P)

/-- One neighbour in the inner loop of `_pieces`: if it is still left, it is taken and goes to the end of the points. -/
def take (st : Finset P × List P) (q : P) : Finset P × List P := if q ∈ st.1 then (st.1.erase q, st.2 ++ [q]) else st

/-- `for i, j in points`: the points one after the other, while new ones come to the end. `fuel` is how many turns are allowed. -/
def walk : ℕ → ℕ → Finset P × List P → Finset P × List P
  | 0, _, st => st
  | fuel + 1, at_, st => match st.2[at_]? with
    | none => st
    | some p => walk fuel (at_ + 1) ((beside p).foldl take st)

/-- `_pieces`: from each point in turn that is still left, everything that the walk finds. -/
def pieces (fuel : ℕ) : List P → Finset P → List (List P)
  | [], _ => []
  | p :: rest, left => if p ∈ left then
      let st := walk beside fuel 0 (left.erase p, [p])
      st.2 :: pieces fuel rest st.1
    else pieces fuel rest left

variable {beside}

/-- What stays true in the walk. `whole` is what was left when it began. -/
structure Walks (whole : Finset P) (first : P) (at_ : ℕ) (st : Finset P × List P) : Prop where
  once : st.2.Nodup
  left : ∀ q, q ∈ st.1 ↔ q ∈ whole ∧ q ∉ st.2
  inside : ∀ q ∈ st.2, q ∈ whole
  holds : first ∈ st.2
  short : at_ ≤ st.2.length
  from_ : ∀ q ∈ st.2, Relation.ReflTransGen (fun p q => q ∈ beside p ∧ q ∈ whole) first q
  done : ∀ k < at_, ∀ p, st.2[k]? = some p → ∀ q ∈ beside p, q ∈ whole → q ∈ st.2

lemma take_all {whole : Finset P} {first : P} {at_ : ℕ} {p : P} (l : List P) : ∀ {st : Finset P × List P}, Walks (beside := beside) whole first at_ st → p ∈ st.2 →
    (∀ q ∈ l, q ∈ beside p) → Walks (beside := beside) whole first at_ (l.foldl take st) ∧ (∃ more, (l.foldl take st).2 = st.2 ++ more) ∧ (∀ q ∈ l, q ∈ whole → q ∈ (l.foldl take st).2)
      ∧ (l.foldl take st).1.card + (l.foldl take st).2.length = st.1.card + st.2.length := by
  induction l with
  | nil => intro st h _ _; exact ⟨h, ⟨[], by simp⟩, by simp, rfl⟩
  | cons q l ih =>
    intro st h hp hl
    have hq : q ∈ beside p := hl q (by simp)
    have h' : Walks (beside := beside) whole first at_ (take st q) ∧ (∃ more, (take st q).2 = st.2 ++ more) ∧ (q ∈ whole → q ∈ (take st q).2)
        ∧ (take st q).1.card + (take st q).2.length = st.1.card + st.2.length := by
      rw [take]
      split_ifs with hs
      · obtain ⟨hw, hn⟩ := (h.left q).1 hs
        refine ⟨⟨?_, fun r => ?_, fun r hr => ?_, by simp [h.holds], by have := h.short; simp only [List.length_append, List.length_singleton]; omega, fun r hr => ?_, fun k hk p' hp' r hr hrw => ?_⟩, ⟨[q], rfl⟩, by simp, ?_⟩
        · exact h.once.append (by simp) (by simpa using hn)
        · simp only [mem_erase, h.left r, List.mem_append, List.mem_singleton]; tauto
        · rcases List.mem_append.1 hr with hr | hr
          · exact h.inside r hr
          · rw [List.mem_singleton.1 hr]; exact hw
        · rcases List.mem_append.1 hr with hr | hr
          · exact h.from_ r hr
          · rw [List.mem_singleton.1 hr]; exact (h.from_ p hp).tail ⟨hq, hw⟩
        · rw [List.getElem?_append_left (hk.trans_le h.short)] at hp'
          exact List.mem_append_left _ (h.done k hk p' hp' r hr hrw)
        · have := card_erase_add_one hs
          simp only [List.length_append, List.length_singleton]; omega
      · refine ⟨h, ⟨[], by simp⟩, fun hw => ?_, rfl⟩
        by_contra hn
        exact hs ((h.left q).2 ⟨hw, hn⟩)
    obtain ⟨a, ⟨m, b⟩, c, d⟩ := h'
    obtain ⟨a', ⟨m', b'⟩, c', d'⟩ := ih a (by rw [b]; exact List.mem_append_left _ hp) fun r hr => hl r (List.mem_cons_of_mem _ hr)
    rw [List.foldl_cons]
    refine ⟨a', ⟨m ++ m', by rw [b', b, List.append_assoc]⟩, fun r hr hrw => ?_, d'.trans d⟩
    rcases List.mem_cons.1 hr with rfl | hr
    · rw [b']; exact List.mem_append_left _ (c hrw)
    · exact c' r hr hrw

/-- The walk goes on until nothing is left to look at, and then every neighbour of its points is one of them. -/
lemma walk_closed {whole : Finset P} {first : P} : ∀ (fuel at_ : ℕ) (st : Finset P × List P), Walks (beside := beside) whole first at_ st → st.1.card + st.2.length ≤ at_ + fuel →
    ∃ k, Walks (beside := beside) whole first k (walk beside fuel at_ st) ∧ k = (walk beside fuel at_ st).2.length := by
  intro fuel
  induction fuel with
  | zero => intro at_ st h hf; exact ⟨at_, h, by have := h.short; simp only [walk]; omega⟩
  | succ fuel ih =>
    intro at_ st h hf
    rw [walk]
    split
    · next hn => exact ⟨at_, h, by have := h.short; have := List.getElem?_eq_none_iff.1 hn; omega⟩
    · next p hp =>
      obtain ⟨a, ⟨m, b⟩, c, d⟩ := take_all (beside p) h (List.mem_of_getElem? hp) fun _ hq => hq
      have hlt : at_ < st.2.length := (List.getElem?_eq_some_iff.1 hp).1
      refine ih _ _ { a with short := by rw [b, List.length_append]; omega, done := fun k hk p' hp' q hq hw => ?_ } (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact a.done k hk p' hp' q hq hw
      · rw [b, List.getElem?_append_left hlt, hp, Option.some.injEq] at hp'
        subst hp'; exact c q hq hw

/-- Two points hang together: single steps lead from the one to the other, inside all the way. -/
def Together (beside : P → List P) (inside : Finset P) : P → P → Prop := Relation.ReflTransGen fun p q => q ∈ beside p ∧ q ∈ inside

lemma pieces_left (sym : ∀ p q, q ∈ beside p → p ∈ beside q) {inside : Finset P} {fuel : ℕ} (hf : inside.card ≤ fuel) : ∀ (order : List P) (left : Finset P), left ⊆ inside →
    (∀ p ∈ left, ∀ q ∈ beside p, q ∈ inside → q ∈ left) → (∀ p ∈ left, p ∈ order) → (pieces beside fuel order left).flatten.Nodup ∧
      (∀ p, p ∈ (pieces beside fuel order left).flatten ↔ p ∈ left) ∧ ∀ l ∈ pieces beside fuel order left, l ≠ [] ∧ ∀ p ∈ l, ∀ q, q ∈ l ↔ Together beside inside p q := by
  intro order
  induction order with
  | nil => intro left _ _ h; simp only [pieces]; exact ⟨by simp, fun p => ⟨by simp, fun hp => absurd (h p hp) (by simp)⟩, by simp⟩
  | cons f rest ih =>
    intro left hsub hcl hor
    rw [pieces]
    split_ifs with hl
    · have start : Walks (beside := beside) left f 0 (left.erase f, [f]) := ⟨by simp, fun q => by simp [and_comm], by simp [hl], by simp, by simp,
        fun q hq => by rw [List.mem_singleton.1 hq], fun k hk => absurd hk (by omega)⟩
      obtain ⟨k, w, hk⟩ := walk_closed (beside := beside) fuel 0 _ start (by
        have := card_erase_add_one hl; have := card_le_card hsub
        simp only [List.length_singleton]; omega)
      set st := walk beside fuel 0 (left.erase f, [f]) with hst
      have closed : ∀ p ∈ st.2, ∀ q ∈ beside p, q ∈ left → q ∈ st.2 := fun p hp q hq hw => by
        obtain ⟨i, hi, hp'⟩ := List.mem_iff_getElem.1 hp
        exact w.done i (by omega) p (by rw [List.getElem?_eq_getElem hi, hp']) q hq hw
      have sub : st.1 ⊆ left := fun q hq => ((w.left q).1 hq).1
      obtain ⟨a, b, c⟩ := ih st.1 (sub.trans hsub) (fun p hp q hq hi => by
        have hp' := (w.left p).1 hp
        refine (w.left q).2 ⟨hcl p hp'.1 q hq hi, fun hq' => hp'.2 (closed q hq' p (sym p q hq) hp'.1)⟩) (fun p hp => by
        have hp' := (w.left p).1 hp
        rcases List.mem_cons.1 (hor p hp'.1) with rfl | h
        · exact absurd w.holds hp'.2
        · exact h)
      simp only [List.flatten_cons]
      refine ⟨?_, fun p => ?_, fun l hl' => ?_⟩
      · exact w.once.append a fun p hp hp' => ((w.left p).1 ((b p).1 hp')).2 hp
      · rw [List.mem_append, b, w.left]
        constructor
        · rintro (h | h)
          · exact w.inside p h
          · exact h.1
        · intro h; by_cases hp : p ∈ st.2
          · exact Or.inl hp
          · exact Or.inr ⟨h, hp⟩
      · rcases List.mem_cons.1 hl' with rfl | hl'
        · refine ⟨List.ne_nil_of_mem w.holds, fun p hp q => ⟨fun hq => ?_, fun h => ?_⟩⟩
          · -- back to the first point and on to `q`
            have wide : ∀ {x y}, Relation.ReflTransGen (fun p q => q ∈ beside p ∧ q ∈ left) x y → Together beside inside x y := fun h => by
              induction h with
              | refl => exact .refl
              | tail _ hxy ih => exact ih.tail ⟨hxy.1, hsub hxy.2⟩
            have back : ∀ {y}, Relation.ReflTransGen (fun p q => q ∈ beside p ∧ q ∈ left) f y → Together beside inside y f := fun {y} h => by
              induction h with
              | refl => exact .refl
              | @tail x y hx hxy ih =>
                have hx' : x ∈ left := by
                  rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨_, _, hz⟩
                  · exact hl
                  · exact hz.2
                exact .head ⟨sym x y hxy.1, hsub hx'⟩ ih
            exact (back (w.from_ p hp)).trans (wide (w.from_ q hq))
          · induction h with
            | refl => exact hp
            | @tail x y _ hxy ih => exact closed x ih y hxy.1 (hcl x (w.inside x ih) y hxy.1 hxy.2)
        · exact c l hl'
    · exact ih left hsub hcl fun p hp => by
        rcases List.mem_cons.1 (hor p hp) with rfl | h
        · exact absurd hp hl
        · exact h

/-- **`_pieces` gives the connected pieces.** Every point inside is in exactly one of them, and two points are in the same one just when steps from neighbour to neighbour, all inside,
lead from the one to the other. -/
theorem pieces_right (sym : ∀ p q, q ∈ beside p → p ∈ beside q) (inside : Finset P) {order : List P} (h : ∀ p ∈ inside, p ∈ order) :
    (pieces beside inside.card order inside).flatten.Nodup ∧ (∀ p, p ∈ (pieces beside inside.card order inside).flatten ↔ p ∈ inside) ∧
      ∀ l ∈ pieces beside inside.card order inside, l ≠ [] ∧ ∀ p ∈ l, ∀ q, q ∈ l ↔ Together beside inside p q :=
  pieces_left sym le_rfl order inside subset_rfl (fun _ _ _ _ h => h) h

/-- The four neighbours, in the order in which the code looks. -/
def four (p : ℤ × ℤ) : List (ℤ × ℤ) := [(p.1 - 1, p.2), (p.1 + 1, p.2), (p.1, p.2 - 1), (p.1, p.2 + 1)]

lemma four_symmetric (p q : ℤ × ℤ) (h : q ∈ four p) : p ∈ four q := by
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q
  simp only [four, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
  omega

end pieces

/-! ### The levels of the whole -/

section whole
open Matrix QMKitChecks.Levels
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {K : Type*} [Fintype K] [DecidableEq K] {m : K → ℕ} (at_ : (Σ k, Fin (m k)) ≃ Fin n)

/-- The matrix of one piece. -/
def onPiece (A : Matrix (Fin n) (Fin n) ℝ) (k : K) : Matrix (Fin (m k)) (Fin (m k)) ℝ := fun i j => A (at_ ⟨k, i⟩) (at_ ⟨k, j⟩)

omit [Fintype K] [DecidableEq K] in
lemma onPiece_symmetric (hA : A.IsHermitian) (k : K) : (onPiece at_ A k).IsHermitian := by
  ext i j
  have := congrFun (congrFun hA (at_ ⟨k, i⟩)) (at_ ⟨k, j⟩)
  simpa [onPiece, conjTranspose_apply] using this

/-- What a wave over all points is on one piece. -/
def part (x : Fin n → ℝ) (k : K) (i : Fin (m k)) : ℝ := x (at_ ⟨k, i⟩)

omit [DecidableEq K] in
/-- **The levels of the whole are those of its pieces**: if no entry joins two pieces, there are as many levels below any energy as the pieces have together. So the lowest few of
the whole are the lowest few of all that the pieces give, each as often as it occurs. -/
theorem whole_levels (hA : A.IsHermitian) (hB : ∀ k, (onPiece at_ A k).IsHermitian) (h : ∀ k l, k ≠ l → ∀ i j, A (at_ ⟨k, i⟩) (at_ ⟨l, j⟩) = 0) (μ : ℝ) :
    below hA μ = ∑ k, below (hB k) μ := by
  -- both sums of squares are `x·Ax − μ x·x`
  let c : (Fin n → ℝ) →ₗ[ℝ] (Σ k, Fin (m k)) → ℝ :=
    { toFun := fun x p => Levels.along (hB p.1) (part at_ x p.1) p.2
      map_add' := fun x y => funext fun p => congrFun ((Levels.along (hB p.1)).map_add (part at_ x p.1) (part at_ y p.1)) p.2
      map_smul' := fun r x => funext fun p => congrFun ((Levels.along (hB p.1)).map_smul r (part at_ x p.1)) p.2 }
  have hcx : ∀ x p, c x p = Levels.along (hB p.1) (part at_ x p.1) p.2 := fun _ _ => rfl
  clear_value c
  have hc : Function.Injective c := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext q
    obtain ⟨⟨k, i⟩, rfl⟩ := at_.surjective q
    have : part at_ x k = 0 := (injective_iff_map_eq_zero _).1 (along_injective (hB k)) _ (funext fun j => by rw [← hcx x ⟨k, j⟩, hx]; rfl)
    exact congrFun this i
  have card : Fintype.card (Σ k, Fin (m k)) = n := by rw [Fintype.card_congr at_, Fintype.card_fin]
  have e : ∀ x, ∑ p : Σ k, Fin (m k), ((hB p.1).eigenvalues p.2 - μ) * c x p ^ 2 = ∑ i, (hA.eigenvalues i - μ) * Levels.along hA x i ^ 2 := fun x => by
    rw [by_levels, Fintype.sum_sigma]
    simp only [hcx]
    have e1 := fun k => by_levels (hB k) μ (part at_ x k)
    rw [sum_congr rfl fun k _ => e1 k, sum_sub_distrib, ← mul_sum]
    congr 2
    · simp only [dotProduct, mulVec, onPiece, part]
      rw [← Equiv.sum_comp at_, Fintype.sum_sigma]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
      rw [← Equiv.sum_comp at_, Fintype.sum_sigma, sum_eq_single k (fun l _ hl => sum_eq_zero fun j _ => by rw [h k l (Ne.symm hl), zero_mul]) (by simp)]
    · simp only [dotProduct, part]
      rw [← Equiv.sum_comp at_, Fintype.sum_sigma]
  have s1 := neg_le_neg (fun i => hA.eigenvalues i - μ) (fun p : Σ k, Fin (m k) => (hB p.1).eigenvalues p.2 - μ) (Levels.along hA) c hc (by rw [card]; simp) fun x => (e x).ge
  have s2 := neg_le_neg (fun p : Σ k, Fin (m k) => (hB p.1).eigenvalues p.2 - μ) (fun i => hA.eigenvalues i - μ) c (Levels.along hA) (along_injective hA) (by simp) fun x => (e x).le
  have s3 : #{p : Σ k, Fin (m k) | (hB p.1).eigenvalues p.2 - μ < 0} = ∑ k, below (hB k) μ := by
    rw [card_filter, Fintype.sum_sigma]
    exact sum_congr rfl fun k _ => by rw [below_def', card_filter]
  rw [below_def', ← s3]
  exact le_antisymm s2 s1

/-- A state of one piece, with zeros on the rest, solves the equation of the whole. -/
theorem piece_state (h : ∀ k l, k ≠ l → ∀ i j, A (at_ ⟨k, i⟩) (at_ ⟨l, j⟩) = 0) {k : K} {x : Fin (m k) → ℝ} {E : ℝ} (hx : onPiece at_ A k *ᵥ x = E • x) :
    let ψ : Fin n → ℝ := fun q => ∑ i, if at_ ⟨k, i⟩ = q then x i else 0
    A *ᵥ ψ = E • ψ := by
  intro ψ
  have on_ : ∀ i, ψ (at_ ⟨k, i⟩) = x i := fun i => by simp [ψ]
  have off : ∀ l, l ≠ k → ∀ j, ψ (at_ ⟨l, j⟩) = 0 := fun l hl j => by simp [ψ, Ne.symm hl]
  funext q
  obtain ⟨⟨l, j⟩, rfl⟩ := at_.surjective q
  rw [mulVec, dotProduct, ← Equiv.sum_comp at_, Fintype.sum_sigma, sum_eq_single k (fun l' _ hl' => sum_eq_zero fun j' _ => by rw [off l' hl', mul_zero]) (by simp), Pi.smul_apply]
  by_cases hl : l = k
  · subst hl
    rw [on_, ← Pi.smul_apply, ← hx]
    exact sum_congr rfl fun i _ => by rw [on_]; rfl
  · rw [off l hl, smul_zero]
    exact sum_eq_zero fun i _ => by rw [h l k hl, zero_mul]

end whole

/-! ### The matrix between the walls -/

section walls
variable (nx ny : ℕ) (V : ℕ → ℕ → ℝ) (region : Option (ℕ → ℕ → ℝ)) (tx ty : ℝ)

/-- `inside`: where `region` is positive, or everywhere without one, but not on the first row or column of the grid. That seam, where the grid closes on itself, is a wall. -/
def Inside (i j : ℕ) : Prop := (∀ r ∈ region, 0 < r i j) ∧ i ≠ 0 ∧ j ≠ 0 ∧ i < nx ∧ j < ny

open Classical in
/-- `share` in `_diagonal`: what a wall leaves of the step from the point `p` to its neighbour `q`, if there is one between them, with `NEAR_WALL` as the least, and 1 if not. -/
noncomputable def share (p q : ℕ × ℕ) : ℝ := match region with
  | none => 1
  | some r => if Inside nx ny region p.1 p.2 ∧ ¬0 < r q.1 q.2 then max (r p.1 p.2 / (r p.1 p.2 - r q.1 q.2)) 1e-4 else 1

/-- `_diagonal`: `V`, and for each way out of a point `ħ²/2m dx²` over the share. The neighbours are those of `np.roll`. -/
noncomputable def diagonal (i j : ℕ) : ℝ := V i j + tx / share nx ny region (i, j) ((i + 1) % nx, j) + tx / share nx ny region (i, j) ((i + nx - 1) % nx, j)
  + ty / share nx ny region (i, j) (i, (j + 1) % ny) + ty / share nx ny region (i, j) (i, (j + ny - 1) % ny)

/-- The matrix that `_lowest` makes of a diagonal: `−far` between neighbours in one column and `−near` between neighbours in one row of the grid. -/
def entry (d : ℕ → ℕ → ℝ) (far near : ℝ) (p q : ℕ × ℕ) : ℝ := (if p = q then d p.1 p.2 else 0)
  - (if (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2 then far else 0) - if p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) then near else 0

/-- **The matrix is symmetric**, whatever the walls leave of the steps, since that only goes into the diagonal. -/
theorem entry_symmetric (d : ℕ → ℕ → ℝ) (far near : ℝ) (p q : ℕ × ℕ) : entry d far near p q = entry d far near q p := by
  have e1 : (if p = q then d p.1 p.2 else 0) = if q = p then d q.1 q.2 else 0 := by
    by_cases h : p = q
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have e2 : ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) = ((q.1 + 1 = p.1 ∨ p.1 + 1 = q.1) ∧ q.2 = p.2) := propext ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  have e3 : (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) = (q.1 = p.1 ∧ (q.2 + 1 = p.2 ∨ p.2 + 1 = q.2)) := propext ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
  rw [entry, entry, e1]
  simp only [e2, e3]

/-- `y·H y`, for the matrix `entry`. -/
def form (d : ℕ → ℕ → ℝ) (far near : ℝ) (y : ℕ → ℕ → ℝ) : ℝ := ∑ i ∈ range nx, ∑ j ∈ range ny, ∑ i' ∈ range nx, ∑ j' ∈ range ny, y i j * entry d far near (i, j) (i', j') * y i' j'

variable {nx ny V region tx ty}

theorem share_between {i j : ℕ} (h : Inside nx ny region i j) (q : ℕ × ℕ) : 1e-4 ≤ share nx ny region (i, j) q ∧ share nx ny region (i, j) q ≤ 1 := by
  cases region with
  | none => simp only [share]; norm_num
  | some r =>
    simp only [share]
    split_ifs with hq
    · have h0 : 0 < r i j := h.1 r rfl
      have hq2 := not_lt.1 hq.2
      refine ⟨le_max_right _ _, max_le ?_ (by norm_num)⟩
      rw [div_le_one (by linarith)]; linarith
    · norm_num

/-- Twice the squares along a line less what its neighbours have in common: the squares of the steps, with a wall at either end. -/
lemma line (f : ℕ → ℝ) (n : ℕ) : 2 * ∑ i ∈ range (n + 1), f i ^ 2 - ∑ i ∈ range (n + 1), ∑ k ∈ range (n + 1), (if i + 1 = k ∨ k + 1 = i then f i * f k else 0)
    = f 0 ^ 2 + f n ^ 2 + ∑ i ∈ range n, (f (i + 1) - f i) ^ 2 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have e1 : ∑ i ∈ range (n + 1 + 1), ∑ k ∈ range (n + 1 + 1), (if i + 1 = k ∨ k + 1 = i then f i * f k else 0)
        = ∑ i ∈ range (n + 1), ∑ k ∈ range (n + 1), (if i + 1 = k ∨ k + 1 = i then f i * f k else 0) + 2 * (f n * f (n + 1)) := by
      rw [sum_range_succ _ (n + 1), sum_range_succ _ (n + 1), sum_congr rfl fun i _ => sum_range_succ _ (n + 1), sum_add_distrib]
      have a : ∑ i ∈ range (n + 1), (if i + 1 = n + 1 ∨ n + 1 + 1 = i then f i * f (n + 1) else 0) = f n * f (n + 1) := by
        rw [sum_eq_single n (fun i hi hin => ite_eq_right (by have := mem_range.1 hi; omega)) (by simp)]; simp
      have b : ∑ k ∈ range (n + 1), (if n + 1 + 1 = k ∨ k + 1 = n + 1 then f (n + 1) * f k else 0) = f n * f (n + 1) := by
        rw [sum_eq_single n (fun i hi hin => ite_eq_right (by have := mem_range.1 hi; omega)) (by simp)]; simp [mul_comm]
      rw [a, b, ite_eq_right (by omega)]; ring
    rw [e1, sum_range_succ (fun i => f i ^ 2) (n + 1), sum_range_succ (fun i => (f (i + 1) - f i) ^ 2) n]
    linear_combination ih

lemma form_eq (d : ℕ → ℕ → ℝ) (far near : ℝ) (y : ℕ → ℕ → ℝ) : form nx ny d far near y = ∑ i ∈ range nx, ∑ j ∈ range ny, d i j * y i j ^ 2
    - far * ∑ j ∈ range ny, ∑ i ∈ range nx, ∑ k ∈ range nx, (if i + 1 = k ∨ k + 1 = i then y i j * y k j else 0)
    - near * ∑ i ∈ range nx, ∑ j ∈ range ny, ∑ k ∈ range ny, (if j + 1 = k ∨ k + 1 = j then y i j * y i k else 0) := by
  have e : ∀ i ∈ range nx, ∀ j ∈ range ny, ∑ i' ∈ range nx, ∑ j' ∈ range ny, y i j * entry d far near (i, j) (i', j') * y i' j'
      = d i j * y i j ^ 2 - far * ∑ k ∈ range nx, (if i + 1 = k ∨ k + 1 = i then y i j * y k j else 0) - near * ∑ k ∈ range ny, (if j + 1 = k ∨ k + 1 = j then y i j * y i k else 0) := by
    intro i hi j hj
    have t : ∀ i' j', y i j * entry d far near (i, j) (i', j') * y i' j' = (if i' = i then if j' = j then d i j * y i j ^ 2 else 0 else 0)
        - (if j' = j then far * (if i + 1 = i' ∨ i' + 1 = i then y i j * y i' j else 0) else 0) - (if i' = i then near * (if j + 1 = j' ∨ j' + 1 = j then y i j * y i j' else 0) else 0) := by
      intro i' j'
      simp only [entry, Prod.mk.injEq]
      by_cases h1 : i' = i <;> by_cases h2 : j' = j
      · subst h1; subst h2; simp; ring
      · subst h1; simp only [h2, Ne.symm h2, and_false, true_and, ite_true, ite_false]; split_ifs <;> ring
      · subst h2; simp only [h1, Ne.symm h1, and_true, false_and, ite_true, ite_false]; split_ifs <;> ring
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    simp only [t, sum_sub_distrib]
    rw [sum_comm (f := fun i' j' => if j' = j then _ else _)]
    simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', hi, hj, ite_true, ← mul_sum]
  rw [form, sum_congr rfl fun i hi => sum_congr rfl fun j hj => e i hi j hj]
  simp only [sum_sub_distrib, ← mul_sum]
  rw [sum_comm (f := fun i j => ∑ k ∈ range nx, _)]

/-- **All levels lie above the lowest place of `V`.** For a wave `y` that is 0 outside, on one piece or on all, `y·H y` is more than `shift` times `y·y` if `V` is nowhere below `shift` where
`y` is not 0. So the matrix less `shift`, the lowest `V` of the piece, is positive, and `_Inverse` can solve with it. -/
theorem above_shift (htx : 0 < tx) (hty : 0 < ty) {y : ℕ → ℕ → ℝ} (h0 : ∀ i j, ¬Inside nx ny region i j → y i j = 0) {shift : ℝ} (hV : ∀ i j, y i j ≠ 0 → shift ≤ V i j)
    {a b : ℕ} (hy : y a b ≠ 0) : 0 < form nx ny (fun i j => diagonal nx ny V region tx ty i j - shift) tx ty y := by
  have hab : Inside nx ny region a b := by by_contra h; exact hy (h0 a b h)
  obtain ⟨n, rfl⟩ : ∃ n, nx = n + 1 := ⟨nx - 1, by have := hab.2.2.2.1; omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, ny = m + 1 := ⟨ny - 1, by have := hab.2.2.2.2; omega⟩
  -- the diagonal is at least what the steps need
  have hd : ∀ i j, (2 * tx + 2 * ty) * y i j ^ 2 ≤ (diagonal (n + 1) (m + 1) V region tx ty i j - shift) * y i j ^ 2 := fun i j => by
    by_cases hz : y i j = 0
    · rw [hz]; norm_num
    · have hi : Inside (n + 1) (m + 1) region i j := by by_contra h; exact hz (h0 i j h)
      have q : ∀ {t : ℝ}, 0 < t → ∀ q, t ≤ t / share (n + 1) (m + 1) region (i, j) q := fun {t} ht q => by
        have s := share_between hi q
        rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) s.1)]; nlinarith [s.2]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [diagonal]
      linarith [q htx ((i + 1) % (n + 1), j), q htx ((i + (n + 1) - 1) % (n + 1), j), q hty (i, (j + 1) % (m + 1)), q hty (i, (j + (m + 1) - 1) % (m + 1)), hV i j hz]
  have lx := fun j => line (fun i => y i j) n
  have ly := fun i => line (fun j => y i j) m
  have low : tx * ∑ j ∈ range (m + 1), (y 0 j ^ 2 + y n j ^ 2 + ∑ i ∈ range n, (y (i + 1) j - y i j) ^ 2)
      + ty * ∑ i ∈ range (n + 1), (y i 0 ^ 2 + y i m ^ 2 + ∑ j ∈ range m, (y i (j + 1) - y i j) ^ 2)
      ≤ form (n + 1) (m + 1) (fun i j => diagonal (n + 1) (m + 1) V region tx ty i j - shift) tx ty y := by
    rw [form_eq]
    have e1 := sum_le_sum fun i (_ : i ∈ range (n + 1)) => sum_le_sum fun j (_ : j ∈ range (m + 1)) => hd i j
    simp only [← mul_sum] at e1
    simp only [← lx, ← ly, sum_sub_distrib, ← mul_sum]
    have e2 : ∑ j ∈ range (m + 1), ∑ i ∈ range (n + 1), y i j ^ 2 = ∑ i ∈ range (n + 1), ∑ j ∈ range (m + 1), y i j ^ 2 := sum_comm
    rw [e2]; linarith
  have p1 : ∀ j, 0 ≤ y 0 j ^ 2 + y n j ^ 2 + ∑ i ∈ range n, (y (i + 1) j - y i j) ^ 2 := fun j => by positivity
  have p2 : 0 ≤ ty * ∑ i ∈ range (n + 1), (y i 0 ^ 2 + y i m ^ 2 + ∑ j ∈ range m, (y i (j + 1) - y i j) ^ 2) := by positivity
  refine lt_of_lt_of_le ?_ low
  suffices h : 0 < y 0 b ^ 2 + y n b ^ 2 + ∑ i ∈ range n, (y (i + 1) b - y i b) ^ 2 by
    have := mul_pos htx (sum_pos' (fun j _ => p1 j) ⟨b, mem_range.2 hab.2.2.2.2, h⟩)
    linarith
  refine (p1 b).lt_of_ne' fun hz => hy ?_
  -- without a step anywhere the line is as low as at its end
  have s := sum_nonneg (s := range n) fun i _ => sq_nonneg (y (i + 1) b - y i b)
  have z0 : y 0 b = 0 := by have : y 0 b ^ 2 = 0 := by nlinarith [sq_nonneg (y 0 b), sq_nonneg (y n b)]
                            exact pow_eq_zero_iff two_ne_zero |>.1 this
  have zs : ∑ i ∈ range n, (y (i + 1) b - y i b) ^ 2 = 0 := by nlinarith [sq_nonneg (y 0 b), sq_nonneg (y n b)]
  have all : ∀ i < n + 1, y i b = 0 := fun i => by
    induction i with
    | zero => exact fun _ => z0
    | succ i ih =>
      intro hi
      have := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y (i + 1) b - y i b)).1 zs i (mem_range.2 (by omega))
      have := pow_eq_zero_iff two_ne_zero |>.1 this
      rw [ih (by omega), sub_zero] at this; exact this
  exact all a hab.2.2.2.1

end walls

/-! ### Solving by rows -/

section rows
open Matrix
variable {ι : ℕ → Type} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)] (D : ∀ k, Matrix (ι k) (ι k) ℝ) (C : ∀ k, Matrix (ι (k + 1)) (ι k) ℝ)

/-- `A` in `_Inverse` after the lines above it are taken out: `D` of a row less `C·A⁻¹·Cᵀ` of the row before. -/
noncomputable def pivot : ∀ k, Matrix (ι k) (ι k) ℝ
  | 0 => D 0
  | k + 1 => D (k + 1) - C k * (pivot k)⁻¹ * (C k)ᵀ

/-- The first loop of `__call__`, down the rows. -/
noncomputable def down (b : ∀ k, ι k → ℝ) : ∀ k, ι k → ℝ
  | 0 => b 0
  | k + 1 => b (k + 1) - C k *ᵥ ((pivot D C k)⁻¹ *ᵥ down b k)

/-- The second loop, up again from the last row `m`: each row is solved and then taken out of the one above it. -/
noncomputable def up : ℕ → (∀ k, ι k → ℝ) → ∀ k, ι k → ℝ
  | 0, y => Function.update y 0 ((pivot D C 0)⁻¹ *ᵥ y 0)
  | m + 1, y => Function.update (up m (Function.update y m (y m - (C m)ᵀ *ᵥ ((pivot D C (m + 1))⁻¹ *ᵥ y (m + 1))))) (m + 1) ((pivot D C (m + 1))⁻¹ *ᵥ y (m + 1))

/-- `x·H x` over the rows up to `m`. -/
def rowForm (x : ∀ k, ι k → ℝ) (m : ℕ) : ℝ := ∑ k ∈ range (m + 1), x k ⬝ᵥ D k *ᵥ x k + 2 * ∑ k ∈ range m, x (k + 1) ⬝ᵥ C k *ᵥ x k

variable {D C}

omit [∀ k, DecidableEq (ι k)] in
lemma rowForm_congr {x x' : ∀ k, ι k → ℝ} {m : ℕ} (h : ∀ k ≤ m, x k = x' k) : rowForm D C x m = rowForm D C x' m := by
  rw [rowForm, rowForm]
  congr 1
  · exact sum_congr rfl fun k hk => by rw [h k (by have := mem_range.1 hk; omega)]
  · congr 1
    exact sum_congr rfl fun k hk => by rw [h k (by have := mem_range.1 hk; omega), h (k + 1) (by have := mem_range.1 hk; omega)]

/-- With the rows above chosen to make it least, `x·H x` is what the pivot of the last row gives. -/
lemma least_above {m : ℕ} (hp : ∀ k < m, IsUnit (pivot D C k)) (z : ι m → ℝ) :
    ∃ x : ∀ k, ι k → ℝ, x m = z ∧ rowForm D C x m = z ⬝ᵥ pivot D C m *ᵥ z := by
  induction m with
  | zero => exact ⟨Function.update (fun _ _ => 0) 0 z, by simp, by simp [rowForm, pivot]⟩
  | succ m ih =>
    set w := -((pivot D C m)⁻¹ *ᵥ ((C m)ᵀ *ᵥ z)) with hw
    obtain ⟨x, hx, hf⟩ := ih (fun k hk => hp k (by omega)) w
    refine ⟨Function.update x (m + 1) z, by simp, ?_⟩
    have a : rowForm D C (Function.update x (m + 1) z) (m + 1) = rowForm D C x m + z ⬝ᵥ D (m + 1) *ᵥ z + 2 * (z ⬝ᵥ C m *ᵥ w) := by
      have b := rowForm_congr (D := D) (C := C) (x := Function.update x (m + 1) z) (x' := x) (m := m) fun k hk => Function.update_of_ne (by omega) _ _
      rw [← b, rowForm, rowForm, sum_range_succ _ (m + 1), sum_range_succ _ m, sum_range_succ _ m, Function.update_self, Function.update_of_ne (show m ≠ m + 1 by omega), hx]; ring
    have u : pivot D C m *ᵥ w = -((C m)ᵀ *ᵥ z) := by
      rw [hw, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hp m (by omega))), one_mulVec]
    have v : z ⬝ᵥ C m *ᵥ w = w ⬝ᵥ (C m)ᵀ *ᵥ z := by rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have t : z ⬝ᵥ (C m * (pivot D C m)⁻¹ * (C m)ᵀ) *ᵥ z = -(z ⬝ᵥ C m *ᵥ w) := by
      rw [hw, mulVec_neg, dotProduct_neg, neg_neg, mulVec_mulVec, mulVec_mulVec]
    rw [a, hf, u, dotProduct_neg, ← v, pivot, sub_mulVec, dotProduct_sub, t]; ring

/-- **Every pivot is positive**, if the matrix is: each `np.linalg.inv` is of a matrix that has an inverse. -/
theorem pivot_positive {m : ℕ} (pos : ∀ x : ∀ k, ι k → ℝ, (∀ k > m, x k = 0) → (∃ k ≤ m, x k ≠ 0) → 0 < rowForm D C x m) :
    ∀ k ≤ m, (∀ z, z ≠ 0 → 0 < z ⬝ᵥ pivot D C k *ᵥ z) ∧ IsUnit (pivot D C k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have h1 : ∀ z, z ≠ 0 → 0 < z ⬝ᵥ pivot D C k *ᵥ z := fun z hz => by
      obtain ⟨x, hx, hf⟩ := least_above (fun l hl => (ih l hl (by omega)).2) z
      -- the same wave with zeros below the row
      have e : rowForm D C (fun l => if l ≤ k then x l else 0) m = rowForm D C x k := by
        have a : ∑ l ∈ range (m + 1), (if l ≤ k then x l else 0) ⬝ᵥ D l *ᵥ (if l ≤ k then x l else 0) = ∑ l ∈ range (k + 1), x l ⬝ᵥ D l *ᵥ x l := by
          rw [← sum_subset (range_mono (show k + 1 ≤ m + 1 by omega)) fun l _ hl => by rw [mem_range] at hl; rw [ite_eq_right (by omega), zero_dotProduct]]
          exact sum_congr rfl fun l hl => by rw [ite_eq_left (by have := mem_range.1 hl; omega)]
        have b : ∑ l ∈ range m, (if l + 1 ≤ k then x (l + 1) else 0) ⬝ᵥ C l *ᵥ (if l ≤ k then x l else 0) = ∑ l ∈ range k, x (l + 1) ⬝ᵥ C l *ᵥ x l := by
          rw [← sum_subset (range_mono hk) fun l _ hl => by rw [mem_range] at hl; rw [ite_eq_right (by omega), zero_dotProduct]]
          exact sum_congr rfl fun l hl => by have := mem_range.1 hl; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        rw [rowForm, rowForm, a, b]
      rw [← hf, ← e]
      exact pos _ (fun l hl => ite_eq_right (by omega)) ⟨k, hk, by rw [ite_eq_left le_rfl, hx]; exact hz⟩
    refine ⟨h1, ?_⟩
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
    have := h1 v hv
    rw [hv0, dotProduct_zero] at this
    exact lt_irrefl _ this

lemma up_beyond (m : ℕ) (y : ∀ k, ι k → ℝ) {k : ℕ} (hk : m < k) : up D C m y k = y k := by
  induction m generalizing y with
  | zero => rw [up, Function.update_of_ne (by omega)]
  | succ m ih => rw [up, Function.update_of_ne (by omega), ih _ (by omega), Function.update_of_ne (by omega)]

/-- What the second loop leaves solves the upper triangle. -/
lemma up_solves {m : ℕ} (hp : ∀ k ≤ m, IsUnit (pivot D C k)) (y : ∀ k, ι k → ℝ) :
    pivot D C m *ᵥ up D C m y m = y m ∧ ∀ k < m, pivot D C k *ᵥ up D C m y k + (C k)ᵀ *ᵥ up D C m y (k + 1) = y k := by
  have inv : ∀ k ≤ m, ∀ v, pivot D C k *ᵥ ((pivot D C k)⁻¹ *ᵥ v) = v := fun k hk v => by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (hp k hk)), one_mulVec]
  induction m generalizing y with
  | zero => exact ⟨by rw [up, Function.update_self]; exact inv 0 le_rfl _, fun k hk => absurd hk (by omega)⟩
  | succ m ih =>
    refine ⟨by rw [up, Function.update_self]; exact inv _ le_rfl _, fun k hk => ?_⟩
    obtain ⟨a, b⟩ := ih (fun k hk => hp k (by omega)) (Function.update y m (y m - (C m)ᵀ *ᵥ ((pivot D C (m + 1))⁻¹ *ᵥ y (m + 1)))) fun k hk => inv k (by omega)
    rw [up, Function.update_of_ne (show k ≠ m + 1 by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · rw [Function.update_of_ne (show k + 1 ≠ m + 1 by omega), b k hk, Function.update_of_ne (show k ≠ m by omega)]
    · rw [Function.update_self, a, Function.update_self, sub_add_cancel]

/-- **Down and up again solves the equation**, row by row: the row above through `C`, the row itself through `D`, and the row below through `Cᵀ` give back `b`. -/
theorem rows_solved {m : ℕ} (hp : ∀ k ≤ m, IsUnit (pivot D C k)) (b : ∀ k, ι k → ℝ) :
    let x := up D C m (down D C b)
    (D 0 *ᵥ x 0 + (if 0 < m then (C 0)ᵀ *ᵥ x 1 else 0) = b 0) ∧
      ∀ k < m, C k *ᵥ x k + D (k + 1) *ᵥ x (k + 1) + (if k + 1 < m then (C (k + 1))ᵀ *ᵥ x (k + 1 + 1) else 0) = b (k + 1) := by
  intro x
  obtain ⟨last, more⟩ := up_solves hp (down D C b)
  have each : ∀ k ≤ m, pivot D C k *ᵥ x k + (if k < m then (C k)ᵀ *ᵥ x (k + 1) else 0) = down D C b k := fun k hk => by
    split_ifs with h
    · exact more k h
    · obtain rfl : k = m := by omega
      rw [add_zero]; exact last
  refine ⟨each 0 (Nat.zero_le _), fun k hk => ?_⟩
  have h1 := each (k + 1) hk
  have h0 := each k hk.le
  rw [ite_eq_left hk] at h0
  rw [pivot, sub_mulVec, down, ← h0, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hp k hk.le)), one_mulVec, mulVec_add] at h1
  have h2 : (C k * (pivot D C k)⁻¹ * (C k)ᵀ) *ᵥ x (k + 1) = C k *ᵥ ((pivot D C k)⁻¹ *ᵥ ((C k)ᵀ *ᵥ x (k + 1))) := by rw [mulVec_mulVec, mulVec_mulVec]
  rw [h2] at h1
  generalize (if k + 1 < m then (C (k + 1))ᵀ *ᵥ x (k + 1 + 1) else 0) = e at h1 ⊢
  rw [← sub_eq_zero] at h1 ⊢
  rw [← h1]; abel

end rows

/-! ### `_Inverse` on the grid -/

section grid
open Matrix
variable (nx ny : ℕ) (within : ℕ → ℕ → Prop) [∀ i j, Decidable (within i j)] (d : ℕ → ℕ → ℝ) (far near : ℝ)

/-- The places of the piece in one row of the grid. -/
abbrev Row (k : ℕ) : Type := {j : Fin ny // within k j}

/-- `A` before anything is taken out: the diagonal, less `shift`, and `−near` beside it. -/
def across (k : ℕ) : Matrix (Row ny within k) (Row ny within k) ℝ := fun j j' => (if j = j' then d k j.1 else 0)
  - if (j.1 : ℕ) + 1 = j'.1 ∨ (j'.1 : ℕ) + 1 = j.1 then near else 0

/-- `here` and `before`: the places that have one above them in the row before, each linked to it by `−far`. -/
def links (k : ℕ) : Matrix (Row ny within (k + 1)) (Row ny within k) ℝ := fun h b => if h.1 = b.1 then -far else 0

variable {nx ny within d far near}

/-- **One line of the code**: `A[here, here] −= far²·inverse[before, before]`. An entry changes only where both of its places have one above them, by `far²` times the entry of the inverse
between those two. -/
theorem taken_away (k : ℕ) (h h' : Row ny within (k + 1)) : pivot (across ny within d near) (links ny within far) (k + 1) h h'
    = across ny within d near (k + 1) h h' - if hb : within k h.1 ∧ within k h'.1 then
        far ^ 2 * (pivot (across ny within d near) (links ny within far) k)⁻¹ ⟨h.1, hb.1⟩ ⟨h'.1, hb.2⟩ else 0 := by
  have a : ∀ (g : Row ny within k → ℝ) (h : Row ny within (k + 1)), ∑ b, links ny within far k h b * g b = if hb : within k h.1 then -far * g ⟨h.1, hb⟩ else 0 := fun g h => by
    split_ifs with hb
    · rw [sum_eq_single ⟨h.1, hb⟩ (fun b _ hbn => by rw [links, ite_eq_right fun e => hbn (Subtype.ext e.symm), zero_mul]) (by simp), links, ite_eq_left rfl]
    · exact sum_eq_zero fun b _ => by rw [links, ite_eq_right fun (e : h.1 = b.1) => hb (by rw [e]; exact b.2), zero_mul]
  rw [pivot, Matrix.sub_apply]
  congr 1
  rw [Matrix.mul_apply, sum_congr rfl fun b _ => by rw [transpose_apply, mul_comm], a]
  split_ifs with h1 h2 h2
  · rw [Matrix.mul_apply, a, dite_eq_left h2.1]; ring
  · rw [Matrix.mul_apply, a, dite_eq_right fun h3 => h2 ⟨h3, h1⟩, mul_zero]
  · exact absurd h2.2 h1
  · rfl

/-- What a wave on the grid is on one row. -/
def rowOf (y : ℕ → ℕ → ℝ) (k : ℕ) (j : Row ny within k) : ℝ := y k j.1

open Classical in
/-- And back: 0 outside the piece. -/
noncomputable def ofRows (x : ∀ k, Row ny within k → ℝ) (i j : ℕ) : ℝ := if h : j < ny ∧ within i j then x i ⟨⟨j, h.1⟩, h.2⟩ else 0

lemma sum_row (k : ℕ) (f : ℕ → ℝ) (h0 : ∀ j, ¬within k j → f j = 0) : ∑ j : Row ny within k, f j.1 = ∑ j ∈ range ny, f j := by
  rw [← Fin.sum_univ_eq_sum_range, ← sum_filter_of_ne (p := fun j : Fin ny => within k j) fun j _ hj => by by_contra h; exact hj (h0 j h)]
  exact (sum_subtype _ (fun j => by simp) fun j : Fin ny => f j).symm

lemma ofRows_at (x : ∀ k, Row ny within k → ℝ) (k : ℕ) (j : Row ny within k) : ofRows x k j.1 = x k j := by
  rw [ofRows, dite_eq_left ⟨j.1.2, j.2⟩]

lemma ofRows_out (x : ∀ k, Row ny within k → ℝ) {i j : ℕ} (h : ¬within i j) : ofRows x i j = 0 := by rw [ofRows, dite_eq_right fun h' => h h'.2]

lemma across_apply (x : ∀ k, Row ny within k → ℝ) (k : ℕ) (j : Row ny within k) : (across ny within d near k *ᵥ x k) j
    = d k j.1 * ofRows x k j.1 - near * ∑ l ∈ range ny, if (j.1 : ℕ) + 1 = l ∨ l + 1 = j.1 then ofRows x k l else 0 := by
  have e : ∑ l ∈ range ny, (if (j.1 : ℕ) + 1 = l ∨ l + 1 = j.1 then ofRows x k l else 0) = ∑ l : Row ny within k, if (j.1 : ℕ) + 1 = l.1 ∨ (l.1 : ℕ) + 1 = j.1 then x k l else 0 := by
    rw [← sum_row (within := within) k _ fun l hl => by rw [ofRows_out x hl, ite_self]]
    exact sum_congr rfl fun l _ => by rw [ofRows_at]
  rw [e, mulVec, dotProduct, mul_sum, ofRows_at]
  simp only [across, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, mul_ite, mul_zero]

lemma links_apply (x : ∀ k, Row ny within k → ℝ) (k : ℕ) (h : Row ny within (k + 1)) : (links ny within far k *ᵥ x k) h = -far * ofRows x k h.1 := by
  rw [mulVec, dotProduct]
  by_cases hb : within k h.1
  · rw [sum_eq_single ⟨h.1, hb⟩ (fun b _ hbn => by rw [links, ite_eq_right fun e => hbn (Subtype.ext e.symm), zero_mul]) (by simp), links, ite_eq_left rfl]
    rw [← ofRows_at x k ⟨h.1, hb⟩]
  · rw [ofRows_out x hb, mul_zero]
    exact sum_eq_zero fun b _ => by rw [links, ite_eq_right fun (e : h.1 = b.1) => hb (by rw [e]; exact b.2), zero_mul]

lemma links_back (x : ∀ k, Row ny within k → ℝ) (k : ℕ) (b : Row ny within k) : ((links ny within far k)ᵀ *ᵥ x (k + 1)) b = -far * ofRows x (k + 1) b.1 := by
  rw [mulVec, dotProduct]
  by_cases hb : within (k + 1) b.1
  · rw [sum_eq_single ⟨b.1, hb⟩ (fun h _ hbn => by rw [transpose_apply, links, ite_eq_right fun e => hbn (Subtype.ext e), zero_mul]) (by simp), transpose_apply, links, ite_eq_left rfl]
    rw [← ofRows_at x (k + 1) ⟨b.1, hb⟩]
  · rw [ofRows_out x hb, mul_zero]
    exact sum_eq_zero fun h _ => by rw [transpose_apply, links, ite_eq_right fun (e : h.1 = b.1) => hb (by rw [← e]; exact h.2), zero_mul]

omit [∀ i j, Decidable (within i j)] in
lemma neighbours (f : ℕ → ℝ) (m : ℕ) {i : ℕ} (hi : i < m + 1) :
    ∑ k ∈ range (m + 1), (if i + 1 = k ∨ k + 1 = i then f k else 0) = (if i < m then f (i + 1) else 0) + if 0 < i then f (i - 1) else 0 := by
  have e : ∀ k, (if i + 1 = k ∨ k + 1 = i then f k else 0) = (if i + 1 = k then f k else 0) + if k + 1 = i then f k else 0 := fun k => by
    by_cases h1 : i + 1 = k <;> by_cases h2 : k + 1 = i <;> simp [h1, h2]
    omega
  simp only [e, sum_add_distrib, sum_ite_eq, mem_range]
  congr 1
  · split_ifs <;> first | rfl | omega
  · split_ifs with h
    · rw [sum_eq_single (i - 1) (fun k _ hk => ite_eq_right (by omega)) (fun h' => absurd (mem_range.2 (by omega)) h'), ite_eq_left (by omega)]
    · exact sum_eq_zero fun k _ => ite_eq_right (by omega)

omit [∀ i j, Decidable (within i j)] in
lemma entry_apply (y : ℕ → ℕ → ℝ) {i j : ℕ} (hi : i ∈ range nx) (hj : j ∈ range ny) : ∑ i' ∈ range nx, ∑ j' ∈ range ny, entry d far near (i, j) (i', j') * y i' j'
    = d i j * y i j - far * ∑ k ∈ range nx, (if i + 1 = k ∨ k + 1 = i then y k j else 0) - near * ∑ k ∈ range ny, if j + 1 = k ∨ k + 1 = j then y i k else 0 := by
  have t : ∀ i' j', entry d far near (i, j) (i', j') * y i' j' = (if i' = i then if j' = j then d i j * y i j else 0 else 0)
      - (if j' = j then far * (if i + 1 = i' ∨ i' + 1 = i then y i' j else 0) else 0) - (if i' = i then near * (if j + 1 = j' ∨ j' + 1 = j then y i j' else 0) else 0) := by
    intro i' j'
    simp only [entry, Prod.mk.injEq]
    by_cases h1 : i' = i <;> by_cases h2 : j' = j
    · subst h1; subst h2; simp
    · subst h1; simp only [h2, Ne.symm h2, and_false, true_and, ite_true, ite_false]; split_ifs <;> ring
    · subst h2; simp only [h1, Ne.symm h1, and_true, false_and, ite_true, ite_false]; split_ifs <;> ring
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  simp only [t, sum_sub_distrib]
  rw [sum_comm (f := fun i' j' => if j' = j then _ else _)]
  simp only [sum_ite_irrel, sum_const_zero, sum_ite_eq', hi, hj, ite_true, ← mul_sum]

lemma form_rows (x : ∀ k, Row ny within k → ℝ) (m : ℕ) : rowForm (across ny within d near) (links ny within far) x m = form (m + 1) ny d far near (ofRows x) := by
  have dot : ∀ k (g : ℕ → ℝ), (x k ⬝ᵥ fun j : Row ny within k => g j.1) = ∑ j ∈ range ny, ofRows x k j * g j := fun k g => by
    rw [← sum_row (within := within) k _ fun j hj => by rw [ofRows_out x hj, zero_mul]]
    exact sum_congr rfl fun j _ => by rw [ofRows_at]
  have a : ∀ k, x k ⬝ᵥ across ny within d near k *ᵥ x k = ∑ j ∈ range ny, ofRows x k j * (d k j * ofRows x k j - near * ∑ l ∈ range ny, if j + 1 = l ∨ l + 1 = j then ofRows x k l else 0) := fun k => by
    rw [← dot]; congr 1; funext j; exact across_apply x k j
  have b : ∀ k, x (k + 1) ⬝ᵥ links ny within far k *ᵥ x k = ∑ j ∈ range ny, ofRows x (k + 1) j * (-far * ofRows x k j) := fun k => by
    rw [← dot]; congr 1; funext j; exact links_apply x k j
  have c : ∀ f : ℕ → ℝ, ∑ i ∈ range (m + 1), ∑ k ∈ range (m + 1), (if i + 1 = k ∨ k + 1 = i then f i * f k else 0) = 2 * ∑ i ∈ range m, f (i + 1) * f i := fun f => by
    have l := line f m
    have s1 := sum_range_succ (fun i => f i ^ 2) m
    have s2 := sum_range_succ' (fun i => f i ^ 2) m
    have s3 : ∑ i ∈ range m, (f (i + 1) - f i) ^ 2 = ∑ i ∈ range m, f (i + 1) ^ 2 + ∑ i ∈ range m, f i ^ 2 - 2 * ∑ i ∈ range m, f (i + 1) * f i := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    linarith
  rw [rowForm, form_eq]
  simp only [a, b, c]
  rw [← mul_sum, sum_comm (s := range ny)]
  have e1 : ∀ k j, ofRows x k j * (d k j * ofRows x k j - near * ∑ l ∈ range ny, if j + 1 = l ∨ l + 1 = j then ofRows x k l else 0)
      = d k j * ofRows x k j ^ 2 - near * ∑ l ∈ range ny, if j + 1 = l ∨ l + 1 = j then ofRows x k j * ofRows x k l else 0 := fun k j => by
    rw [show (∑ l ∈ range ny, if j + 1 = l ∨ l + 1 = j then ofRows x k j * ofRows x k l else 0) = ofRows x k j * ∑ l ∈ range ny, if j + 1 = l ∨ l + 1 = j then ofRows x k l else 0 by
      rw [mul_sum]; exact sum_congr rfl fun l _ => by split_ifs <;> simp]
    ring
  have e2 : ∑ k ∈ range m, ∑ j ∈ range ny, ofRows x (k + 1) j * (-far * ofRows x k j) = -far * ∑ k ∈ range m, ∑ j ∈ range ny, ofRows x (k + 1) j * ofRows x k j := by
    simp only [mul_sum]; exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  simp only [e1, sum_sub_distrib, ← mul_sum]
  rw [e2]; ring

/-- `_Inverse(...)(B)`: `B` by rows, down, and up again. -/
noncomputable def inverse (ny : ℕ) (within : ℕ → ℕ → Prop) [∀ i j, Decidable (within i j)] (d : ℕ → ℕ → ℝ) (far near : ℝ) (m : ℕ) (B : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  ofRows (up (across ny within d near) (links ny within far) m (down (across ny within d near) (links ny within far) (rowOf B)))

/-- **`_Inverse` solves its equation exactly**, and nothing that it inverts on the way is without an inverse. The matrix is `entry` on the points of one piece, with any diagonal `d`, as long
as it is positive there. `d` is `_diagonal` less `shift` in the code, and `above_shift` says that this is so. -/
theorem inverse_right {m : ℕ} (pos : ∀ y : ℕ → ℕ → ℝ, (∀ i j, ¬(i ≤ m ∧ j < ny ∧ within i j) → y i j = 0) → (∃ i j, y i j ≠ 0) → 0 < form (m + 1) ny d far near y) (B : ℕ → ℕ → ℝ) :
    (∀ k ≤ m, IsUnit (pivot (across ny within d near) (links ny within far) k)) ∧ (∀ i j, ¬within i j → inverse ny within d far near m B i j = 0) ∧
      ∀ i ≤ m, ∀ j < ny, within i j → ∑ i' ∈ range (m + 1), ∑ j' ∈ range ny, entry d far near (i, j) (i', j') * inverse ny within d far near m B i' j' = B i j := by
  have hp := fun k hk => (pivot_positive (D := across ny within d near) (C := links ny within far) (m := m) (fun x hx hx0 => by
    rw [form_rows]
    refine pos _ (fun i j h => ?_) ?_
    · rw [ofRows]
      split_ifs with h'
      · rw [hx i (by by_contra hi; exact h ⟨by omega, h'.1, h'.2⟩)]; rfl
      · rfl
    · obtain ⟨k, _, hk0⟩ := hx0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hk0
      exact ⟨k, j.1, by rw [ofRows_at]; exact hj⟩) k hk).2
  refine ⟨hp, fun i j h => ofRows_out _ h, fun i hi j hj hw => ?_⟩
  obtain ⟨first, next⟩ := rows_solved hp (rowOf (within := within) B)
  set x := up (across ny within d near) (links ny within far) m (down (across ny within d near) (links ny within far) (rowOf B)) with hx
  change ∑ i' ∈ range (m + 1), ∑ j' ∈ range ny, entry d far near (i, j) (i', j') * ofRows x i' j' = B i j
  rw [entry_apply _ (mem_range.2 (by omega)) (mem_range.2 hj), neighbours (fun k => ofRows x k j) m (by omega)]
  cases i with
  | zero =>
    have := congrFun first ⟨⟨j, hj⟩, hw⟩
    rw [Pi.add_apply, across_apply] at this
    rw [show rowOf B 0 ⟨⟨j, hj⟩, hw⟩ = B 0 j from rfl] at this
    rw [← this]
    rw [ite_eq_right (lt_irrefl 0), add_zero]
    split_ifs with h1
    · have lb : ((links ny within far 0)ᵀ *ᵥ x 1) ⟨⟨j, hj⟩, hw⟩ = -far * ofRows x 1 j := links_back x 0 _
      rw [lb]; ring
    · simp
  | succ i =>
    have := congrFun (next i (by omega)) ⟨⟨j, hj⟩, hw⟩
    rw [Pi.add_apply, Pi.add_apply, across_apply, links_apply] at this
    rw [show rowOf B (i + 1) ⟨⟨j, hj⟩, hw⟩ = B (i + 1) j from rfl] at this
    rw [← this]
    rw [ite_eq_left (Nat.succ_pos i), Nat.add_sub_cancel]
    split_ifs with h1
    · have lb : ((links ny within far (i + 1))ᵀ *ᵥ x (i + 1 + 1)) ⟨⟨j, hj⟩, hw⟩ = -far * ofRows x (i + 1 + 1) j := links_back x (i + 1) _
      rw [lb]; ring
    · simp; ring

/-- **All of it together**: on a piece of the grid between walls, with `shift` no higher than `V` on the piece, `_Inverse` gives a wave on the piece whose product with the matrix less `shift`
is `B`. -/
theorem solve2d_inverse {V : ℕ → ℕ → ℝ} {region : Option (ℕ → ℕ → ℝ)} {tx ty shift : ℝ} (htx : 0 < tx) (hty : 0 < ty) {m : ℕ} (hw : ∀ i j, within i j → Inside (m + 1) ny region i j)
    (hV : ∀ i j, within i j → shift ≤ V i j) (B : ℕ → ℕ → ℝ) {i j : ℕ} (hij : within i j) :
    ∑ i' ∈ range (m + 1), ∑ j' ∈ range ny, entry (fun i j => diagonal (m + 1) ny V region tx ty i j - shift) tx ty (i, j) (i', j')
      * inverse ny within (fun i j => diagonal (m + 1) ny V region tx ty i j - shift) tx ty m B i' j' = B i j := by
  refine (inverse_right (fun y h0 hy => ?_) B).2.2 i (by have := (hw i j hij).2.2.2.1; omega) j (hw i j hij).2.2.2.2 hij
  obtain ⟨a, b, hab⟩ := hy
  have z : ∀ i j, ¬within i j → y i j = 0 := fun i j h => h0 i j fun h' => h h'.2.2
  exact above_shift htx hty (fun i j h => z i j fun h' => h (hw i j h')) (fun i j h => hV i j (by by_contra h'; exact h (z i j h'))) hab

end grid

/-! ### As one matrix over the points of a piece -/

section onePiece
open Matrix
variable {m ny n : ℕ} {within : ℕ → ℕ → Prop} [∀ i j, Decidable (within i j)]

/-- The matrix of a piece whose points are numbered by `point`, as `_lowest` writes it out for a small one. -/
noncomputable def pieceMatrix (V : ℕ → ℕ → ℝ) (region : Option (ℕ → ℕ → ℝ)) (tx ty : ℝ) (m ny : ℕ) (point : Fin n → ℕ × ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun a b => entry (diagonal (m + 1) ny V region tx ty) tx ty (point a) (point b)

/-- **`_Inverse` is the inverse**: on the numbered points of a piece, what it makes of `B` is the inverse of the matrix less `shift`, times `B`. That inverse is symmetric and undoes the
matrix less `shift`, which is all that `Lanczos.energies_of_blocks` needs. -/
theorem piece_inverse {V : ℕ → ℕ → ℝ} {region : Option (ℕ → ℕ → ℝ)} {tx ty shift : ℝ} (htx : 0 < tx) (hty : 0 < ty) (hw : ∀ i j, within i j → Inside (m + 1) ny region i j)
    (hV : ∀ i j, within i j → shift ≤ V i j) {point : Fin n → ℕ × ℕ} (inj : Function.Injective point) (all : ∀ p : ℕ × ℕ, within p.1 p.2 ↔ ∃ a, point a = p) :
    let A := pieceMatrix V region tx ty m ny point
    let S := (A - shift • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹
    (∀ (B : ℕ → ℕ → ℝ) a, inverse ny within (fun i j => diagonal (m + 1) ny V region tx ty i j - shift) tx ty m B (point a).1 (point a).2 = (S *ᵥ fun b => B (point b).1 (point b).2) a) ∧
      S.IsHermitian ∧ ∀ x, A *ᵥ (S *ᵥ x) - shift • (S *ᵥ x) = x := by
  intro A S
  set M := A - shift • (1 : Matrix (Fin n) (Fin n) ℝ) with hM
  have hin : ∀ a, within (point a).1 (point a).2 := fun a => (all (point a)).2 ⟨a, rfl⟩
  -- the sum over the grid is a sum over the points
  have total : ∀ (g : ℕ × ℕ → ℝ), (∀ p : ℕ × ℕ, ¬within p.1 p.2 → g p = 0) → ∑ i ∈ range (m + 1), ∑ j ∈ range ny, g (i, j) = ∑ b, g (point b) := fun g hg => by
    rw [← sum_product (f := g), ← sum_image (g := point) (f := g) (s := univ) fun a _ b _ h => inj h]
    symm
    refine sum_subset (fun p hp => ?_) fun p _ hp => hg p fun h => hp ?_
    · obtain ⟨a, _, rfl⟩ := mem_image.1 hp
      have := hw _ _ (hin a)
      exact mem_product.2 ⟨mem_range.2 this.2.2.2.1, mem_range.2 this.2.2.2.2⟩
    · obtain ⟨a, ha⟩ := (all p).1 h
      exact mem_image.2 ⟨a, mem_univ a, ha⟩
  have solved : ∀ B : ℕ → ℕ → ℝ, M *ᵥ (fun a => inverse ny within (fun i j => diagonal (m + 1) ny V region tx ty i j - shift) tx ty m B (point a).1 (point a).2)
      = fun b => B (point b).1 (point b).2 := fun B => funext fun a => by
    set z := inverse ny within (fun i j => diagonal (m + 1) ny V region tx ty i j - shift) tx ty m B with hz
    have h1 := solve2d_inverse htx hty hw hV B (hin a)
    rw [total (fun p => entry (fun i j => diagonal (m + 1) ny V region tx ty i j - shift) tx ty (point a) p * z p.1 p.2) fun p hp => by
      rw [show z p.1 p.2 = 0 from ofRows_out _ hp, mul_zero]] at h1
    rw [← h1, mulVec, dotProduct]
    refine sum_congr rfl fun b _ => ?_
    congr 1
    simp only [hM, A, pieceMatrix, entry, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h : a = b
    · subst h; simp
    · rw [ite_eq_right (fun h' => h (inj h')), ite_eq_right (fun h' => h (inj h')), ite_eq_right h, sub_zero]
  have unit : IsUnit M := by
    rw [← mulVec_surjective_iff_isUnit]
    intro v
    have h1 := solved fun i j => ∑ b, if point b = (i, j) then v b else 0
    refine ⟨_, h1.trans (funext fun b => ?_)⟩
    simp [inj.eq_iff]
  have inv := nonsing_inv_mul M ((isUnit_iff_isUnit_det M).1 unit)
  have inv' := mul_nonsing_inv M ((isUnit_iff_isUnit_det M).1 unit)
  refine ⟨fun B a => ?_, ?_, fun x => ?_⟩
  · have := congrArg (fun v => (M⁻¹ *ᵥ v) a) (solved B)
    simp only [mulVec_mulVec, inv, one_mulVec] at this
    exact this
  · refine IsHermitian.inv (IsHermitian.sub ?_ ?_)
    · ext a b
      rw [conjTranspose_apply, star_trivial]; exact entry_symmetric _ _ _ _ _
    · ext a b
      simp [Matrix.one_apply, eq_comm]
  · have h1 : M *ᵥ (S *ᵥ x) = x := by rw [mulVec_mulVec, inv', one_mulVec]
    rw [hM, sub_mulVec, smul_mulVec, one_mulVec] at h1
    exact h1

end onePiece

end QMKitChecks.Shapes
