/-
The one sign in front of a diagram in the lab is the sign that anticommuting fields give it.
-/
import QMKitChecks.Amplitudes

/-!
# One sign for each diagram

Fields of fermions anticommute. In `Trees.lean` that puts a sign at every vertex of a diagram: `sgn`, for sorting the fermions behind the lines that meet, and one more where a fermion's two
lines come in as (column, row) and not as (row, column). The code works with ordinary numbers, and puts one sign in front of each diagram: it writes down the two ends of each fermion line,
first the one where the arrow leaves, and asks whether that row is sorted by an odd number of swaps.

* `sign` : the function `sign` of `feynman.js`, written out for the trees of `Trees.lean`, with `walk` and `row` as there.
* `sign_eq` : it is the product of the signs at all vertices, the last one included. No factor is left over, so nothing can differ from diagram to diagram.
* `amplitude_code` : the sum over the code's list of diagrams, each worked out with ordinary numbers and multiplied by this one sign, is the amplitude of `Amplitudes.lean`, for which fields
  anticommute.
* `exchange` : two diagrams in which two outer fermions of the same kind have changed places have opposite signs. The examples are e⁻e⁻ → e⁻e⁻, e⁻e⁺ → e⁻e⁺ and e⁻e⁻ → e⁻e⁻e⁻e⁺.
* `mark_append`, `mark_sorted`, `cross_swap`, `mark_exchange` : the sign of a list, for two lists one after the other, for a sorted one, and for two entries that change places.
* `Yukawa.amplitude` : a small theory that meets all assumptions of `amplitude_code`.
-/

namespace QMKitChecks.Signs

open Finset Partitions Trees Amplitudes

variable {ι : Type*} [LinearOrder ι]

/-! ### The sign of a row of lines -/

/-- How many pairs of a row stand in the wrong order. -/
def crossed : List ι → ℕ
  | [] => 0
  | a :: l => l.countP (· < a) + crossed l

/-- −1 for a row that is sorted by an odd number of swaps. -/
def mark (l : List ι) : ℂ := (-1) ^ crossed l

/-- −1 for each pair in the wrong order with one from either row. -/
def cross (a b : List ι) : ℂ := (a.map fun x => (b.map fun y => if y < x then (-1 : ℂ) else 1).prod).prod

@[simp] theorem mark_nil : mark ([] : List ι) = 1 := by simp [mark, crossed]
@[simp] theorem mark_single (x : ι) : mark [x] = 1 := by simp [mark, crossed]
@[simp] theorem cross_nil_left (b : List ι) : cross [] b = 1 := by simp [cross]
@[simp] theorem cross_nil_right (a : List ι) : cross a [] = 1 := by simp [cross]
theorem cross_append_left (a b c : List ι) : cross (a ++ b) c = cross a c * cross b c := by simp [cross]
theorem cross_append_right (a b c : List ι) : cross a (b ++ c) = cross a b * cross a c := by simp [cross, List.prod_map_mul]
theorem cross_cons_left (x : ι) (a b : List ι) : cross (x :: a) b = cross [x] b * cross a b := by simp [cross]
theorem cross_cons_right (a : List ι) (x : ι) (b : List ι) : cross a (x :: b) = cross a [x] * cross a b := cross_append_right a [x] b

theorem cross_single (x : ι) (l : List ι) : cross [x] l = (-1) ^ l.countP (· < x) := by
  induction l with
  | nil => simp
  | cons y l ih => rw [cross_cons_right, ih, List.countP_cons]; by_cases h : y < x <;> simp [cross, h, pow_succ]

theorem mark_cons (x : ι) (l : List ι) : mark (x :: l) = cross [x] l * mark l := by rw [mark, crossed, pow_add, cross_single, mark]

/-- The sign of two rows, one after the other. -/
theorem mark_append (a b : List ι) : mark (a ++ b) = mark a * mark b * cross a b := by
  induction a with
  | nil => simp
  | cons x a ih => rw [List.cons_append, mark_cons, ih, mark_cons, cross_append_right, cross_cons_left x a b]; ring

theorem mark_sq (l : List ι) : mark l * mark l = 1 := by rw [mark, ← mul_pow]; norm_num

/-- A row in order has the sign +1. -/
theorem mark_sorted {l : List ι} (h : l.Pairwise (· ≤ ·)) : mark l = 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rw [mark_cons, ih h.2, cross_single, List.countP_eq_zero.2 (by simpa using h.1)]
    simp

/-- Two rows that change places. -/
theorem cross_swap {a b : List ι} (h : a.Disjoint b) : cross b a = (-1) ^ (a.length * b.length) * cross a b := by
  have single : ∀ (x : ι) (l : List ι), x ∉ l → cross l [x] = (-1) ^ l.length * cross [x] l := by
    intro x l hl
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.mem_cons, not_or] at hl
      rw [cross_cons_left, ih hl.2, cross_cons_right [x] y l, List.length_cons, pow_succ]
      rcases lt_or_gt_of_ne hl.1 with c | c <;> simp [cross, c, c.not_gt]
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.disjoint_cons_left] at h
    rw [cross_cons_right, cross_cons_left x a b, ih h.2, single x b h.1, List.length_cons, add_mul, one_mul, pow_add]
    ring

/-- A row of even length passes another at no cost. -/
theorem cross_even {a b : List ι} (h : a.Disjoint b) (e : Even a.length ∨ Even b.length) : cross b a = cross a b := by
  rw [cross_swap h, Even.neg_one_pow (by rcases e with e | e <;> simp [e]), one_mul]

/-- The same sign for sets of lines, from any rows that have their fermions. -/
theorem cross_eq_sgn {odd A B : Finset ι} {a b : List ι} (ha : a.Nodup) (hb : b.Nodup) (ea : ∀ x, x ∈ a ↔ x ∈ A ∩ odd) (eb : ∀ x, x ∈ b ↔ x ∈ B ∩ odd) :
    cross a b = sgn odd A B := by
  have ta : a.toFinset = A ∩ odd := by ext x; rw [List.mem_toFinset, ea]
  have tb : b.toFinset = B ∩ odd := by ext x; rw [List.mem_toFinset, eb]
  rw [sgn, ← ta, ← tb, List.prod_toFinset _ ha, cross]
  simp only [List.prod_toFinset _ hb]

/-! ### Fermion lines -/

/-- What a line is as it enters a vertex: a fermion whose arrow enters (a column, by a name without `~`), one whose arrow leaves (a row, a name with `~`), or a boson. -/
inductive Kind
  | column
  | row
  | boson
  deriving DecidableEq

/-- The fermions among the lines at a vertex. -/
def fermions (l : List Kind) : List Kind := l.filter (· ≠ .boson)

/-- What leaves a vertex: a fermion if one came in. -/
def out (l : List Kind) : Kind := match fermions l with
  | [a] => a
  | _ => .boson

/-- What can come into a vertex, as every vertex of the theory has no fermion or one arrow in and one out: at most one fermion, or two with the arrow of one entering and of the other leaving. -/
def fits (l : List Kind) : Bool := match fermions l with
  | [] | [_] | [.row, .column] | [.column, .row] => true
  | _ => false

/-- Whether these lines can be all that meet at a vertex. -/
def closes (l : List Kind) : Bool := match fermions l with
  | [] | [.row, .column] | [.column, .row] => true
  | _ => false

/-- What anticommuting waves bring if they stand as (column, row), where the rule of the vertex has (row, column). -/
def order (l : List Kind) : ℤ := if fermions l = [.column, .row] then -1 else 1

variable {K L : Type*} (outer : ι → Kind)

/-- The kind of the line that leaves a diagram, from those of its outer lines: `isFermion` and `endsWith("~")` of `node.code` in `feynman.js`. -/
def kind : Tree ι K L → Kind
  | .leaf i => outer i
  | .two _ a b => out [kind a, kind b]
  | .three _ a b c => out [kind a, kind b, kind c]

/-- Whether arrows run through at every vertex. The list `MEET` in the code has no others. -/
def runs : Tree ι K L → Bool
  | .leaf _ => true
  | .two _ a b => fits [kind outer a, kind outer b] && runs a && runs b
  | .three _ a b c => fits [kind outer a, kind outer b, kind outer c] && runs a && runs b && runs c

/-- One vertex in `walk`, the inner function of `sign` in `feynman.js`: `parts` are the lines that come in, each with its kind, the row `ends` that the walk along it gives and the outer
line at its far end. First come the fermions, then the rest; two fermions that meet are written down, first the one whose arrow leaves; one fermion alone goes on. -/
def visit (parts : List (Kind × List ι × Option ι)) : List ι × Option ι :=
  let f := parts.filter (·.1 ≠ .boson)
  let ends := f.flatMap (·.2.1) ++ (parts.filter (·.1 = .boson)).flatMap (·.2.1)
  match f with
  | [a, b] => (ends ++ if a.1 = .row then a.2.2.toList ++ b.2.2.toList else b.2.2.toList ++ a.2.2.toList, none)
  | a :: _ => (ends, a.2.2)
  | [] => (ends, none)

/-- `walk` of the code: the pairs of outer fermions behind a line, one after the other in a row, and the far end of the fermion line that leaves. -/
def walk : Tree ι K L → List ι × Option ι
  | .leaf i => ([], some i)
  | .two _ a b => visit [(kind outer a, walk a), (kind outer b, walk b)]
  | .three _ a b c => visit [(kind outer a, walk a), (kind outer b, walk b), (kind outer c, walk c)]

/-- `row` of the code: all pairs of a diagram, with that of the last line `n`, to which the diagram is attached. -/
def row (t : Tree ι K L) (n : ι) : List ι := (walk outer t).1 ++ match outer n with
  | .row => n :: (walk outer t).2.toList
  | .column => (walk outer t).2.toList ++ [n]
  | .boson => []

/-- `sign` of the code: −1 if an odd number of pairs in `row` stands in the wrong order. -/
def sign (t : Tree ι K L) (n : ι) : ℤ := if crossed (row outer t n) % 2 = 1 then -1 else 1

theorem sign_eq_mark (t : Tree ι K L) (n : ι) : (sign outer t n : ℂ) = mark (row outer t n) := by
  rw [sign, mark, neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (crossed (row outer t n)) with h | h <;> simp [h]

/-- The product of the signs that anticommuting fields bring at the vertices of a diagram: `sgn` as in `Tree.value`, and `order`. -/
def atVertices (odd : Finset ι) : Tree ι K L → ℂ
  | .leaf _ => 1
  | .two _ a b => sgn odd a.leaves b.leaves * order [kind outer a, kind outer b] * (atVertices odd a * atVertices odd b)
  | .three _ a b c => sgn odd a.leaves b.leaves * sgn odd a.leaves c.leaves * sgn odd b.leaves c.leaves * order [kind outer a, kind outer b, kind outer c]
      * (atVertices odd a * atVertices odd b * atVertices odd c)

/-! ### One vertex -/

/-- All fermions behind a line: the pairs, then the far end if the line is a fermion. -/
def tail (k : Kind) (f : Option ι) : List ι := if k = .boson then [] else f.toList
def word (k : Kind) (w : List ι × Option ι) : List ι := w.1 ++ tail k w.2

/-- What `walk` keeps up: pairs are pairs, a fermion line has a far end, no line is written twice. -/
structure Good (k : Kind) (w : List ι × Option ι) : Prop where
  pairs : Even w.1.length
  far : k ≠ .boson → ∃ i, w.2 = some i
  once : (word k w).Nodup

theorem visit_word {ka kb kc : Kind} {a b c : List ι × Option ι} (ha : Good ka a) (hb : Good kb b) (hc : Good kc c)
    (ab : (word ka a).Disjoint (word kb b)) (ac : (word ka a).Disjoint (word kc c)) (bc : (word kb b).Disjoint (word kc c)) (h : fits [ka, kb, kc]) :
    (word (out [ka, kb, kc]) (visit [(ka, a), (kb, b), (kc, c)])).Perm (word ka a ++ word kb b ++ word kc c)
    ∧ Good (out [ka, kb, kc]) (visit [(ka, a), (kb, b), (kc, c)])
    ∧ mark (word (out [ka, kb, kc]) (visit [(ka, a), (kb, b), (kc, c)])) = cross (word ka a) (word kb b) * cross (word ka a) (word kc c) * cross (word kb b) (word kc c)
        * order [ka, kb, kc] * (mark (word ka a) * mark (word kb b) * mark (word kc c)) := by
  have key : (word (out [ka, kb, kc]) (visit [(ka, a), (kb, b), (kc, c)])).Perm (word ka a ++ word kb b ++ word kc c) →
      (word (out [ka, kb, kc]) (visit [(ka, a), (kb, b), (kc, c)])).Nodup := fun p => p.nodup_iff.2 (by
    rw [List.nodup_append', List.nodup_append', List.disjoint_append_left]
    exact ⟨⟨ha.once, hb.once, ab⟩, hc.once, ac, bc⟩)
  suffices H : (word (out [ka, kb, kc]) (visit [(ka, a), (kb, b), (kc, c)])).Perm (word ka a ++ word kb b ++ word kc c)
      ∧ Even (visit [(ka, a), (kb, b), (kc, c)]).1.length ∧ (out [ka, kb, kc] ≠ .boson → ∃ i, (visit [(ka, a), (kb, b), (kc, c)]).2 = some i)
      ∧ mark (word (out [ka, kb, kc]) (visit [(ka, a), (kb, b), (kc, c)])) = cross (word ka a) (word kb b) * cross (word ka a) (word kc c) * cross (word kb b) (word kc c)
        * order [ka, kb, kc] * (mark (word ka a) * mark (word kb b) * mark (word kc c)) from ⟨H.1, ⟨H.2.1, H.2.2.1, key H.1⟩, H.2.2.2⟩
  clear key
  obtain ⟨ea, fa⟩ := a
  obtain ⟨eb, fb⟩ := b
  obtain ⟨ec, fc⟩ := c
  obtain ⟨pa, xa, na⟩ := ha
  obtain ⟨pb, xb, nb⟩ := hb
  obtain ⟨pc, xc, nc⟩ := hc
  simp only [word, List.nodup_append', List.disjoint_append_left, List.disjoint_append_right] at pa pb pc na nb nc ab ac bc
  have s1 := cross_even ab.1.1 (.inl pa)
  have s2 := cross_even ac.1.1 (.inl pa)
  have s3 := cross_even bc.1.1 (.inl pb)
  have t4 := cross_even ab.1.2.symm (.inl pb)
  have t7 := cross_even ac.1.2.symm (.inl pc)
  have t8 := cross_even bc.1.2.symm (.inl pc)
  have u1 := cross_swap ab.2.2
  have u2 := cross_swap ac.2.2
  have u3 := cross_swap bc.2.2
  rcases ka with _ | _ | _ <;> rcases kb with _ | _ | _ <;> rcases kc with _ | _ | _ <;> try exact absurd h (by decide)
  all_goals
    simp only [ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, false_implies, true_implies] at xa xb xc
    obtain ⟨xa, rfl⟩ := xa
    obtain ⟨xb, rfl⟩ := xb
    obtain ⟨xc, rfl⟩ := xc
    simp only [tail, reduceCtorEq, ite_true, ite_false, Option.toList_some, List.length_nil, List.length_singleton, mul_one, one_mul, mul_zero, pow_zero, pow_one]
      at s1 s2 s3 t4 t7 t8 u1 u2 u3 ⊢
    simp only [word, tail, visit, out, fermions, order, List.filter, List.flatMap, List.map, List.flatten, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true, decide_true, decide_false,
      ite_true, ite_false, Option.toList_some, List.append_eq, List.append_nil, List.nil_append, List.append_assoc, Int.cast_one, Int.cast_neg]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [List.perm_iff_count]; intro z; grind
    · simp [Nat.even_add, pa, pb, pc]
    · simp
    · simp only [mark_append, cross_append_left, cross_append_right, mark_single, s1, s2, s3, t4, t7, t8, u1, u2, u3,
        List.cons.injEq, reduceCtorEq, and_true, and_false, ite_false, Int.cast_one]
      ring

omit [LinearOrder ι] in
theorem good_none : Good (.boson : Kind) (([], none) : List ι × Option ι) := ⟨by simp, by simp, by simp [word, tail]⟩

omit [LinearOrder ι] in
theorem visit_pair (a b : Kind × List ι × Option ι) : visit [a, b] = visit [a, b, (.boson, [], none)] := by
  obtain ⟨_ | _ | _, a⟩ := a <;> obtain ⟨_ | _ | _, b⟩ := b <;> simp [visit]

/-! ### A whole diagram -/

variable {outer} {odd : Finset ι}

section Whole

variable (hodd : ∀ i, i ∈ odd ↔ outer i ≠ .boson)
include hodd

/-- What the code writes down for a diagram has each outer fermion once, and its sign is the product of the signs at the vertices. -/
theorem walk_word (t : Tree ι K L) (fair : t.Fair) (r : runs outer t) :
    Good (kind outer t) (walk outer t) ∧ (∀ x, x ∈ word (kind outer t) (walk outer t) ↔ x ∈ t.leaves ∩ odd) ∧ mark (word (kind outer t) (walk outer t)) = atVertices outer odd t := by
  have apart : ∀ {A B : Finset ι} {a b : List ι}, Disjoint A B → (∀ x, x ∈ a ↔ x ∈ A ∩ odd) → (∀ x, x ∈ b ↔ x ∈ B ∩ odd) → a.Disjoint b := fun h ha hb x xa xb =>
    Finset.disjoint_left.1 h (mem_inter.1 ((ha x).1 xa)).1 (mem_inter.1 ((hb x).1 xb)).1
  induction t with
  | leaf i =>
    refine ⟨⟨by simp [walk], fun _ => ⟨i, rfl⟩, ?_⟩, fun x => ?_, ?_⟩
    · simp only [word, tail, walk]; split_ifs <;> simp
    · have := hodd i
      by_cases h : outer i = .boson
      · simp only [word, tail, walk, kind, h, ite_true, Tree.leaves, mem_inter, Finset.mem_singleton, List.append_nil, List.not_mem_nil, false_iff, not_and]
        rintro rfl; tauto
      · simp only [word, tail, walk, kind, h, ite_false, Tree.leaves, mem_inter, Finset.mem_singleton, List.nil_append, Option.toList_some, List.mem_singleton]
        exact ⟨by rintro rfl; tauto, And.left⟩
    · simp only [word, tail, walk, atVertices]; split_ifs <;> simp
  | two k a b iha ihb =>
    obtain ⟨d, fa, fb⟩ := fair
    simp only [runs, Bool.and_eq_true] at r
    obtain ⟨ga, wa, ma⟩ := iha fa r.1.2
    obtain ⟨gb, wb, mb⟩ := ihb fb r.2
    have f3 : ∀ x y : Kind, fits [x, y, .boson] = fits [x, y] := by intro x y; cases x <;> cases y <;> rfl
    have o3 : ∀ x y : Kind, out [x, y, .boson] = out [x, y] := by intro x y; cases x <;> cases y <;> rfl
    have r3 : ∀ x y : Kind, order [x, y, .boson] = order [x, y] := by intro x y; cases x <;> cases y <;> rfl
    have no : ∀ l : List ι, l.Disjoint (word (.boson : Kind) (([], none) : List ι × Option ι)) := fun l => by simp [word, tail]
    have v := visit_word ga gb good_none (apart d wa wb) (no _) (no _) (by rw [f3]; exact r.1.1)
    rw [← visit_pair, o3, r3] at v
    refine ⟨v.2.1, fun x => ?_, ?_⟩
    · rw [kind, walk, v.1.mem_iff]
      simp only [List.mem_append, wa, wb, Tree.leaves, mem_inter, mem_union]
      simp only [word, tail, ite_true, List.append_nil, List.not_mem_nil, or_false, or_and_right]
    · rw [kind, walk, v.2.2, atVertices, ma, mb, cross_eq_sgn ga.once gb.once wa wb]
      simp [word, tail]
  | three l a b c iha ihb ihc =>
    obtain ⟨d1, d2, d3, fa, fb, fc⟩ := fair
    simp only [runs, Bool.and_eq_true] at r
    obtain ⟨ga, wa, ma⟩ := iha fa r.1.1.2
    obtain ⟨gb, wb, mb⟩ := ihb fb r.1.2
    obtain ⟨gc, wc, mc⟩ := ihc fc r.2
    have v := visit_word ga gb gc (apart d1 wa wb) (apart d2 wa wc) (apart d3 wb wc) r.1.1.1
    refine ⟨v.2.1, fun x => ?_, ?_⟩
    · rw [kind, walk, v.1.mem_iff]
      simp only [List.mem_append, wa, wb, wc, Tree.leaves, mem_inter, mem_union, or_and_right]
    · rw [kind, walk, v.2.2, atVertices, ma, mb, mc, cross_eq_sgn ga.once gb.once wa wb, cross_eq_sgn ga.once gc.once wa wc, cross_eq_sgn gb.once gc.once wb wc]

/-- The code's sign is the product of the signs of anticommuting fields at the vertices, with that for putting the last line first and that of the last meeting. There is no factor left
over, so none that could be another one for another diagram. -/
theorem sign_eq (t : Tree ι K L) (n : ι) (fair : t.Fair) (new : n ∉ t.leaves) (r : runs outer t) (c : closes [outer n, kind outer t]) :
    (sign outer t n : ℂ) = sgn odd {n} t.leaves * order [outer n, kind outer t] * atVertices outer odd t := by
  obtain ⟨g, w, m⟩ := walk_word hodd t fair r
  have hn := hodd n
  rw [sign_eq_mark, ← m, row]
  rcases e : outer n with _ | _ | _ <;> rcases e' : kind outer t with _ | _ | _ <;> rw [e, e'] at c <;> try exact absurd c (by decide)
  all_goals rw [e'] at g w
  · obtain ⟨x, hx⟩ := g.far (by decide)
    have s : sgn odd {n} t.leaves = cross [n] (word .row (walk outer t)) := (cross_eq_sgn (by simp) g.once (fun y => by simp [e] at hn; simp; rintro rfl; exact hn) w).symm
    have d : (word .row (walk outer t)).Disjoint [n] := by
      rw [List.disjoint_singleton]; exact fun h => new (mem_inter.1 ((w n).1 h)).1
    have p := g.pairs
    rw [s]
    simp only [word, tail, hx, Option.toList_some, reduceCtorEq, ite_false, List.disjoint_append_left] at d ⊢
    have q1 := cross_even d.1 (.inl p)
    have q2 := cross_swap d.2
    simp only [List.length_singleton, mul_one, pow_one] at q2
    simp only [mark_append, cross_append_right, mark_single, q1, q2, order, fermions]
    simp
    ring
  · obtain ⟨x, hx⟩ := g.far (by decide)
    have s : sgn odd {n} t.leaves = cross [n] (word .column (walk outer t)) := (cross_eq_sgn (by simp) g.once (fun y => by simp [e] at hn; simp; rintro rfl; exact hn) w).symm
    have d : (word .column (walk outer t)).Disjoint [n] := by
      rw [List.disjoint_singleton]; exact fun h => new (mem_inter.1 ((w n).1 h)).1
    have p := g.pairs
    rw [s]
    simp only [word, tail, hx, Option.toList_some, reduceCtorEq, ite_false, List.disjoint_append_left] at d ⊢
    have q1 := cross_even d.1 (.inl p)
    rw [List.append_cons, List.append_assoc]
    simp only [mark_append, cross_append_right, mark_single, q1, order, fermions]
    simp
    ring
  · have s : sgn odd {n} t.leaves = 1 := by
      have : ({n} : Finset ι) ∩ odd = ∅ := by simp [hn, e]
      simp [sgn, this]
    simp [s, word, tail, order, fermions]

/-- What the code writes down for a whole diagram: each outer fermion once. -/
theorem row_all (t : Tree ι K L) (n : ι) (fair : t.Fair) (new : n ∉ t.leaves) (r : runs outer t) (c : closes [outer n, kind outer t]) :
    (row outer t n).Nodup ∧ ∀ x, x ∈ row outer t n ↔ x ∈ insert n t.leaves ∩ odd := by
  obtain ⟨g, w, -⟩ := walk_word hodd t fair r
  have hn := hodd n
  have p : (row outer t n).Perm (word (kind outer t) (walk outer t) ++ if outer n = .boson then [] else [n]) := by
    rw [row, word, tail, List.perm_iff_count]
    intro z
    rcases e : outer n with _ | _ | _ <;> rcases e' : kind outer t with _ | _ | _ <;> rw [e, e'] at c <;> try exact absurd c (by decide)
    · grind
    · grind
    · grind
  constructor
  · rw [p.nodup_iff, List.nodup_append']
    refine ⟨g.once, by split_ifs <;> simp, ?_⟩
    split_ifs
    · simp
    · rw [List.disjoint_singleton, w]; exact fun h => new (mem_inter.1 h).1
  · intro x
    rw [p.mem_iff, List.mem_append, w, mem_inter, mem_inter, mem_insert]
    split_ifs with h
    · simp only [List.not_mem_nil, or_false]
      refine and_congr_left fun hx => ⟨.inr, ?_⟩
      rintro (rfl | h')
      · exact absurd h (hn.1 hx)
      · exact h'
    · rw [List.mem_singleton]
      constructor
      · rintro (h' | rfl)
        · exact ⟨.inr h'.1, h'.2⟩
        · exact ⟨.inl rfl, hn.2 h⟩
      · rintro ⟨rfl | h', hx⟩
        · exact .inr rfl
        · exact .inl ⟨h', hx⟩

end Whole

/-! ### Two like fermions change places -/

private theorem exchange_aux {i j : ι} {a b c : List ι} (h : (a ++ i :: (b ++ j :: c)).Nodup) : mark (a ++ j :: (b ++ i :: c)) = -mark (a ++ i :: (b ++ j :: c)) := by
  change (a ++ ([i] ++ (b ++ ([j] ++ c)))).Nodup at h
  change mark (a ++ ([j] ++ (b ++ ([i] ++ c)))) = -mark (a ++ ([i] ++ (b ++ ([j] ++ c))))
  simp only [List.nodup_append', List.disjoint_append_right] at h
  have s1 := cross_swap (a := [i]) (b := b) h.2.1.2.2.1
  have s2 := cross_swap (a := b) (b := [j]) h.2.1.2.1.2.2.1
  have s3 := cross_swap (a := [i]) (b := [j]) h.2.1.2.2.2.1
  simp only [List.length_singleton, one_mul, mul_one, pow_one] at s1 s2 s3
  simp only [mark_append, cross_append_right, mark_single, s1, s2, s3]
  have q : (-1 : ℂ) ^ b.length * (-1) ^ b.length = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(mark a * mark b * mark c * cross [i] c * cross [i] b * cross b c * cross b [j] * cross [i] [j] * cross [j] c * cross a [j] * cross a b * cross a [i] * cross a c)) * q

/-- Two lines of a row that change places change its sign. -/
theorem mark_exchange {l : List ι} (h : l.Nodup) {i j : ι} (hi : i ∈ l) (hj : j ∈ l) (ne : i ≠ j) : mark (l.map (Equiv.swap i j)) = -mark l := by
  have stay : ∀ a : List ι, i ∉ a → j ∉ a → a.map (Equiv.swap i j) = a := fun a h1 h2 =>
    (List.map_congr_left fun x hx => Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact h1 hx) (by rintro rfl; exact h2 hx)).trans (List.map_id' a)
  obtain ⟨a, d, rfl⟩ := List.append_of_mem hi
  have h0 := h
  rw [List.nodup_append', List.nodup_cons, List.disjoint_cons_right] at h
  rcases (by simpa [ne.symm] using hj : j ∈ a ∨ j ∈ d) with m | m
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem m
    simp only [List.append_assoc, List.cons_append] at h0 ⊢
    simp only [List.nodup_append', List.nodup_cons, List.disjoint_cons_right, List.mem_append, List.mem_cons, not_or] at h h0
    rw [List.map_append, List.map_cons, List.map_append, List.map_cons, Equiv.swap_apply_left, Equiv.swap_apply_right, stay a (by tauto) (by tauto), stay b (by tauto) (by tauto),
      stay d (by tauto) (by tauto), exchange_aux (by simp only [List.nodup_append', List.nodup_cons, List.disjoint_cons_right, List.mem_append, List.mem_cons, not_or]; tauto)]
  · obtain ⟨b, c, rfl⟩ := List.append_of_mem m
    simp only [List.nodup_append', List.nodup_cons, List.disjoint_cons_right, List.mem_append, List.mem_cons, not_or] at h
    rw [List.map_append, List.map_cons, List.map_append, List.map_cons, Equiv.swap_apply_left, Equiv.swap_apply_right, stay a (by tauto) (by tauto), stay b (by tauto) (by tauto),
      stay c (by tauto) (by tauto), exchange_aux h0]

/-- The same diagram with other outer lines. -/
def relabel (σ : ι → ι) : Tree ι K L → Tree ι K L
  | .leaf i => .leaf (σ i)
  | .two k a b => .two k (relabel σ a) (relabel σ b)
  | .three l a b c => .three l (relabel σ a) (relabel σ b) (relabel σ c)

omit [LinearOrder ι] in
theorem kind_relabel {σ : ι → ι} (h : ∀ i, outer (σ i) = outer i) (t : Tree ι K L) : kind outer (relabel σ t) = kind outer t := by
  induction t with
  | leaf i => exact h i
  | two k a b ha hb => rw [relabel, kind, kind, ha, hb]
  | three l a b c ha hb hc => rw [relabel, kind, kind, ha, hb, hc]

omit [LinearOrder ι] in
theorem walk_relabel {σ : ι → ι} (h : ∀ i, outer (σ i) = outer i) (t : Tree ι K L) : walk outer (relabel σ t) = ((walk outer t).1.map σ, (walk outer t).2.map σ) := by
  have two : ∀ a b c : Kind × List ι × Option ι, visit [(a.1, a.2.1.map σ, a.2.2.map σ), (b.1, b.2.1.map σ, b.2.2.map σ), (c.1, c.2.1.map σ, c.2.2.map σ)]
      = ((visit [a, b, c]).1.map σ, (visit [a, b, c]).2.map σ) := by
    rintro ⟨_ | _ | _, a, x⟩ ⟨_ | _ | _, b, y⟩ ⟨_ | _ | _, c, z⟩ <;> simp [visit, Option.toList_map]
  induction t with
  | leaf i => rfl
  | two k a b ha hb => rw [relabel, walk, walk, ha, hb, kind_relabel h, kind_relabel h, visit_pair, visit_pair]; exact two (_, _) (_, _) (_, [], none)
  | three l a b c ha hb hc => rw [relabel, walk, walk, ha, hb, hc, kind_relabel h, kind_relabel h, kind_relabel h]; exact two (_, _) (_, _) (_, _)

/-- Two diagrams that differ in that two outer fermions of the same kind have changed places come with opposite signs. -/
theorem exchange (hodd : ∀ i, i ∈ odd ↔ outer i ≠ .boson) (t : Tree ι K L) (n : ι) (fair : t.Fair) (new : n ∉ t.leaves) (r : runs outer t) (c : closes [outer n, kind outer t])
    {i j : ι} (hi : i ∈ insert n t.leaves) (hj : j ∈ insert n t.leaves) (ne : i ≠ j) (fermion : outer i ≠ .boson) (like : outer i = outer j) :
    sign outer (relabel (Equiv.swap i j) t) (Equiv.swap i j n) = -sign outer t n := by
  have same : ∀ x, outer (Equiv.swap i j x) = outer x := fun x => by
    rcases eq_or_ne x i with rfl | h1
    · rw [Equiv.swap_apply_left, like]
    · rcases eq_or_ne x j with rfl | h2
      · rw [Equiv.swap_apply_right, like]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  obtain ⟨once, mem⟩ := row_all hodd t n fair new r c
  have e : row outer (relabel (Equiv.swap i j) t) (Equiv.swap i j n) = (row outer t n).map (Equiv.swap i j) := by
    rw [row, row, walk_relabel same, same]
    rcases outer n with _ | _ | _ <;> cases (walk outer t).2 <;> simp
  have : (sign outer (relabel (Equiv.swap i j) t) (Equiv.swap i j n) : ℂ) = -sign outer t n := by
    rw [sign_eq_mark, sign_eq_mark, e]
    exact mark_exchange once ((mem i).2 (mem_inter.2 ⟨hi, (hodd i).2 fermion⟩)) ((mem j).2 (mem_inter.2 ⟨hj, (hodd j).2 (like ▸ fermion)⟩)) ne
  exact_mod_cast this

/-! ### Reactions of the lab

Outer lines are numbered as in the code, first those that come in, then those that go out, and an outgoing electron counts as a row. -/

/-- e⁻e⁻ → e⁻e⁻: two arrows that come in (0, 1) and two that leave (2, 3). -/
def moller : ℕ → Kind := fun i => if i < 2 then .column else .row

/-- With a photon between 0–2 and 1–3 the sign is one, with it between 1–2 and 0–3 the other. -/
example : sign moller (.two () (.two () (.leaf 0) (.leaf 2)) (.leaf 1) : Tree ℕ Unit Unit) 3 = -1 ∧ sign moller (.two () (.leaf 0) (.two () (.leaf 1) (.leaf 2)) : Tree ℕ Unit Unit) 3 = 1 := by
  decide

/-- e⁻e⁺ → e⁻e⁺: the arrow of 0 comes in, that of the positron 1 leaves, and so does that of 2, while that of 3 comes in. -/
def bhabha : ℕ → Kind := fun i => if i = 0 ∨ i = 3 then .column else .row

/-- The pair that meets and the pair that scatters have opposite signs. -/
example : sign bhabha (.two () (.two () (.leaf 0) (.leaf 1)) (.leaf 2) : Tree ℕ Unit Unit) 3 = -1 ∧ sign bhabha (.two () (.two () (.leaf 0) (.leaf 2)) (.leaf 1) : Tree ℕ Unit Unit) 3 = 1 := by
  decide

/-- e⁻e⁻ → e⁻e⁻e⁻e⁺, with three fermion lines: 0, 1 and the outgoing positron 5 have arrows that come in. -/
def trident : ℕ → Kind := fun i => if i < 2 ∨ i = 5 then .column else .row

/-- Two of its diagrams, in which the outgoing electrons 3 and 4 have changed places. -/
example : sign trident (.two () (.two () (.leaf 1) (.two () (.two () (.leaf 0) (.leaf 4)) (.leaf 3))) (.leaf 2) : Tree ℕ Unit Unit) 5 = 1
    ∧ sign trident (.two () (.two () (.leaf 1) (.two () (.two () (.leaf 0) (.leaf 3)) (.leaf 4))) (.leaf 2) : Tree ℕ Unit Unit) 5 = -1 := by
  decide

/-! ### Ordinary numbers with one sign, or anticommuting fields -/

section Values

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Fintype K] [Fintype L]

/-- The vertices as the code has them, `meet` and then `travel`: ordinary numbers go in, and a row and a column are multiplied as row times column whatever order the two lines come in.
`space` has the waves of each kind. What anticommuting waves make, `T`, is the same up to the sign `order`, and nothing where the arrows do not run through. -/
structure Plain (T : Meeting V K L) (space : Kind → Submodule ℂ V) where
  two : K → V → V → V
  three : L → V → V → V → V
  two_mem : ∀ k a b, ∀ x ∈ space a, ∀ y ∈ space b, fits [a, b] → two k x y ∈ space (out [a, b])
  three_mem : ∀ l a b c, ∀ x ∈ space a, ∀ y ∈ space b, ∀ z ∈ space c, fits [a, b, c] → three l x y z ∈ space (out [a, b, c])
  two_eq : ∀ k a b, ∀ x ∈ space a, ∀ y ∈ space b, T.two k x y = if fits [a, b] then (order [a, b] : ℂ) • two k x y else 0
  three_eq : ∀ l a b c, ∀ x ∈ space a, ∀ y ∈ space b, ∀ z ∈ space c, T.three l x y z = if fits [a, b, c] then (order [a, b, c] : ℂ) • three l x y z else 0

variable {T : Meeting V K L} {space : Kind → Submodule ℂ V}

/-- `lineOf` of the code: the wave that comes out of a diagram, worked out with ordinary numbers and without any sign for fermions. -/
def Plain.line (P : Plain T space) (w : ι → V) : Tree ι K L → V
  | .leaf i => w i
  | .two k a b => P.two k (P.line w a) (P.line w b)
  | .three l a b c => P.three l (P.line w a) (P.line w b) (P.line w c)

omit [LinearOrder ι] in
theorem line_mem (P : Plain T space) {w : ι → V} (hw : ∀ i, w i ∈ space (outer i)) (t : Tree ι K L) (r : runs outer t) : P.line w t ∈ space (kind outer t) := by
  induction t with
  | leaf i => exact hw i
  | two k a b ha hb =>
    simp only [runs, Bool.and_eq_true] at r
    exact P.two_mem k _ _ _ (ha r.1.2) _ (hb r.2) r.1.1
  | three l a b c ha hb hc =>
    simp only [runs, Bool.and_eq_true] at r
    exact P.three_mem l _ _ _ _ (ha r.1.1.2) _ (hb r.1.2) _ (hc r.2) r.1.1.1

/-- The value of a diagram with anticommuting fields is that with ordinary numbers times the signs at its vertices, and 0 where arrows do not run through. -/
theorem value_eq (P : Plain T space) {w : ι → V} (hw : ∀ i, w i ∈ space (outer i)) (t : Tree ι K L) :
    t.value T odd w = if runs outer t then atVertices outer odd t • P.line w t else 0 := by
  induction t with
  | leaf i => simp [Tree.value, runs, atVertices, Plain.line]
  | two k a b ha hb =>
    rw [Tree.value, ha, hb, runs, atVertices, Plain.line]
    by_cases ra : runs outer a <;> by_cases rb : runs outer b <;> simp only [ra, rb, ite_true, ite_false, Bool.and_true, Bool.and_false, map_zero, LinearMap.zero_apply, smul_zero, Bool.false_eq_true]
    rw [map_smul, map_smul, LinearMap.smul_apply, P.two_eq k _ _ _ (line_mem P hw a ra) _ (line_mem P hw b rb)]
    split_ifs
    · simp only [smul_smul]; congr 1; ring
    · simp
  | three l a b c ha hb hc =>
    rw [Tree.value, ha, hb, hc, runs, atVertices, Plain.line]
    by_cases ra : runs outer a <;> by_cases rb : runs outer b <;> by_cases rc : runs outer c <;>
      simp only [ra, rb, rc, ite_true, ite_false, Bool.and_true, Bool.and_false, map_zero, LinearMap.zero_apply, smul_zero, Bool.false_eq_true]
    rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      P.three_eq l _ _ _ _ (line_mem P hw a ra) _ (line_mem P hw b rb) _ (line_mem P hw c rc)]
    split_ifs
    · simp only [smul_smul]; congr 1; ring
    · simp

/-- The last vertex as `amplitudes` has it, `meet` without `travel`, closed with the last wave: the numbers for each vertex, added up, are what the action says about these waves, up to the
sign `order` of the three or four waves in the order last, first, second, third. -/
structure Ending (A : Action V) (space : Kind → Submodule ℂ V) (K L : Type*) [Fintype K] [Fintype L] where
  two : K → V → V → V → ℂ
  three : L → V → V → V → V → ℂ
  cubic_eq : ∀ d a b, ∀ χ ∈ space d, ∀ x ∈ space a, ∀ y ∈ space b, A.cubic χ x y = if closes [d, a, b] then (order [d, a, b] : ℂ) * ∑ k, two k x y χ else 0
  quartic_eq : ∀ d a b c, ∀ χ ∈ space d, ∀ x ∈ space a, ∀ y ∈ space b, ∀ z ∈ space c,
    A.quartic χ x y z = if closes [d, a, b, c] then (order [d, a, b, c] : ℂ) * ∑ l, three l x y z χ else 0

/-- A whole diagram with ordinary numbers: its last vertex closed with the wave of the line `n`. -/
def finish {A : Action V} (P : Plain T space) (E : Ending A space K L) (w : ι → V) (n : ι) : Tree ι K L → ℂ
  | .leaf _ => 0
  | .two k a b => E.two k (P.line w a) (P.line w b) (w n)
  | .three l a b c => E.three l (P.line w a) (P.line w b) (P.line w c) (w n)

/-- `diagrams` of the code: all trees of the lines but the last in which arrows run through, also at the last vertex, where the line that leaves is the last one. -/
def diagrams (outer : ι → Kind) (N : Finset ι) (n : ι) : Multiset (Tree ι K L) := (trees (N \ {n})).filter fun t => runs outer t ∧ closes [outer n, kind outer t]

theorem closes_two : ∀ d a b : Kind, closes [d, a, b] = (fits [a, b] && closes [d, out [a, b]]) := by
  intro d a b; cases d <;> cases a <;> cases b <;> rfl
theorem closes_three : ∀ d a b c : Kind, closes [d, a, b, c] = (fits [a, b, c] && closes [d, out [a, b, c]]) := by
  intro d a b c; cases d <;> cases a <;> cases b <;> cases c <;> rfl
theorem order_two : ∀ d a b : Kind, closes [d, a, b] → order [d, a, b] = order [d, out [a, b]] * order [a, b] := by
  intro d a b; cases d <;> cases a <;> cases b <;> decide
theorem order_three : ∀ d a b c : Kind, closes [d, a, b, c] → order [d, a, b, c] = order [d, out [a, b, c]] * order [a, b, c] := by
  intro d a b c; cases d <;> cases a <;> cases b <;> cases c <;> decide

section Sum

variable {A : Action V} (P : Plain T space) (E : Ending A space K L) {w : ι → V} (hw : ∀ i, w i ∈ space (outer i)) (hodd : ∀ i, i ∈ odd ↔ outer i ≠ .boson) (n : ι)
include hw hodd

theorem last_two (a b : Tree ι K L) (fair : Disjoint a.leaves b.leaves ∧ a.Fair ∧ b.Fair) (new : n ∉ a.leaves ∪ b.leaves) :
    (∑ k, if runs outer (.two k a b : Tree ι K L) ∧ closes [outer n, kind outer (.two k a b : Tree ι K L)] then sign outer (.two k a b) n * finish P E w n (.two k a b) else 0)
      = sgn odd {n} (a.leaves ∪ b.leaves) * (sgn odd a.leaves b.leaves * A.cubic (w n) (a.value T odd w) (b.value T odd w)) := by
  rw [value_eq P hw a, value_eq P hw b]
  by_cases ra : runs outer a; swap
  · simp [runs, ra]
  by_cases rb : runs outer b; swap
  · simp [runs, rb]
  rw [ite_eq_left ra, ite_eq_left rb, map_smul, map_smul, LinearMap.smul_apply, E.cubic_eq _ _ _ _ (hw n) _ (line_mem P hw a ra) _ (line_mem P hw b rb)]
  have cl := closes_two (outer n) (kind outer a) (kind outer b)
  by_cases c : closes [outer n, kind outer a, kind outer b]
  · have c' := c
    rw [cl, Bool.and_eq_true] at c'
    rw [ite_eq_left c, order_two _ _ _ c, mul_sum, smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have r : runs outer (.two k a b : Tree ι K L) := by simp only [runs, Bool.and_eq_true]; exact ⟨⟨c'.1, ra⟩, rb⟩
    rw [ite_eq_left ⟨r, c'.2⟩, sign_eq hodd (.two k a b) n fair new r c'.2, atVertices, kind, finish, Tree.leaves]
    push_cast
    ring
  · rw [ite_eq_right c, smul_zero, smul_zero, mul_zero, mul_zero]
    refine sum_eq_zero fun k _ => ite_eq_right ?_
    rintro ⟨r, c'⟩
    simp only [runs, Bool.and_eq_true] at r
    exact c (by rw [cl, Bool.and_eq_true]; exact ⟨r.1.1, c'⟩)

theorem last_three (a b c : Tree ι K L) (fair : Disjoint a.leaves b.leaves ∧ Disjoint a.leaves c.leaves ∧ Disjoint b.leaves c.leaves ∧ a.Fair ∧ b.Fair ∧ c.Fair)
    (new : n ∉ a.leaves ∪ b.leaves ∪ c.leaves) :
    (∑ l, if runs outer (.three l a b c : Tree ι K L) ∧ closes [outer n, kind outer (.three l a b c : Tree ι K L)] then sign outer (.three l a b c) n * finish P E w n (.three l a b c) else 0)
      = sgn odd {n} (a.leaves ∪ b.leaves ∪ c.leaves) * (sgn odd a.leaves b.leaves * sgn odd a.leaves c.leaves * sgn odd b.leaves c.leaves
        * A.quartic (w n) (a.value T odd w) (b.value T odd w) (c.value T odd w)) := by
  rw [value_eq P hw a, value_eq P hw b, value_eq P hw c]
  by_cases ra : runs outer a; swap
  · simp [runs, ra]
  by_cases rb : runs outer b; swap
  · simp [runs, rb]
  by_cases rc : runs outer c; swap
  · simp [runs, rc]
  rw [ite_eq_left ra, ite_eq_left rb, ite_eq_left rc, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    E.quartic_eq _ _ _ _ _ (hw n) _ (line_mem P hw a ra) _ (line_mem P hw b rb) _ (line_mem P hw c rc)]
  have cl := closes_three (outer n) (kind outer a) (kind outer b) (kind outer c)
  by_cases h : closes [outer n, kind outer a, kind outer b, kind outer c]
  · have h' := h
    rw [cl, Bool.and_eq_true] at h'
    rw [ite_eq_left h, order_three _ _ _ _ h, mul_sum, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    have r : runs outer (.three l a b c : Tree ι K L) := by simp only [runs, Bool.and_eq_true]; exact ⟨⟨⟨h'.1, ra⟩, rb⟩, rc⟩
    rw [ite_eq_left ⟨r, h'.2⟩, sign_eq hodd (.three l a b c) n fair new r h'.2, atVertices, kind, finish, Tree.leaves]
    push_cast
    ring
  · rw [ite_eq_right h, smul_zero, smul_zero, smul_zero, mul_zero, mul_zero]
    refine sum_eq_zero fun l _ => ite_eq_right ?_
    rintro ⟨r, h'⟩
    simp only [runs, Bool.and_eq_true] at r
    exact h (by rw [cl, Bool.and_eq_true]; exact ⟨r.1.1.1, h'⟩)

/-- What `amplitudes` of the code adds up is the amplitude: the sum over its list of diagrams, each worked out with ordinary numbers and with the one sign that `sign` gives it, is the part of
the action at the solution of the field equations, with fields that anticommute, that goes with all outer lines together. -/
theorem amplitude_code {N : Finset ι} (flips : ∀ i, T.flip (w i) = (-1 : ℂ) ^ count odd {i} • w i) (u : Undoes T w A odd N) (hn : n ∈ N) :
    together A odd N (total T odd w) = ((diagrams outer N n).map fun t => (sign outer t n : ℂ) * finish P E w n t).sum := by
  have pick : ∀ (m : Multiset (Tree ι K L)) (p : Tree ι K L → Prop) [DecidablePred p] (f : Tree ι K L → ℂ), ((m.filter p).map f).sum = (m.map fun t => if p t then f t else 0).sum := by
    intro m p _ f
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => by_cases h : p a <;> simp [h, ih]
  have pairs : ∀ (m m' : Multiset (Tree ι K L)) (f : V →ₗ[ℂ] V →ₗ[ℂ] ℂ), ((m ×ˢ m').map fun p => f (p.1.value T odd w) (p.2.value T odd w)).sum
      = f (m.map (Tree.value T odd w)).sum (m'.map (Tree.value T odd w)).sum := by
    intro m m' f
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp [Multiset.cons_product, ih, Multiset.map_map, map_multiset_sum]
  have triples : ∀ (m m' m'' : Multiset (Tree ι K L)) (f : V →ₗ[ℂ] V →ₗ[ℂ] V →ₗ[ℂ] ℂ),
      ((m ×ˢ (m' ×ˢ m'')).map fun p => f (p.1.value T odd w) (p.2.1.value T odd w) (p.2.2.value T odd w)).sum
      = f (m.map (Tree.value T odd w)).sum (m'.map (Tree.value T odd w)).sum (m''.map (Tree.value T odd w)).sum := by
    intro m m' m'' f
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp [Multiset.cons_product, ih, Multiset.map_map, pairs]
  rw [amplitude_trees flips u hn, diagrams, pick]
  have new : n ∉ N \ {n} := by simp
  generalize N \ {n} = S at new
  have good : ∀ {B : Finset ι} {t : Tree ι K L}, t ∈ trees B → t.Fair ∧ t.leaves = B := fun h => ⟨(mem_trees.1 h).1, (mem_trees.1 h).2.2⟩
  rw [trees_eq S, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, mul_add]
  have none : ((Multiset.map Tree.leaf (S.val.filter fun i => S = {i})).map fun t : Tree ι K L =>
      if runs outer t ∧ closes [outer n, kind outer t] then (sign outer t n : ℂ) * finish P E w n t else 0).sum = 0 := by
    rw [Multiset.map_map]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    simp [finish]
  rw [none, zero_add]
  congr 1
  · rw [Multiset.map_bind, Multiset.sum_bind, mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_map, Function.comp_def]
    rw [Multiset.sum_map_sum_map]
    have each : ∀ p ∈ (trees B ×ˢ trees (S \ B) : Multiset (Tree ι K L × Tree ι K L)), (∑ k, if runs outer (.two k p.1 p.2 : Tree ι K L) ∧ closes [outer n, kind outer (.two k p.1 p.2 : Tree ι K L)]
        then sign outer (.two k p.1 p.2) n * finish P E w n (.two k p.1 p.2) else 0) = sgn odd {n} S * (sgn odd B (S \ B) * A.cubic (w n) (p.1.value T odd w) (p.2.value T odd w)) := by
      intro p hp
      obtain ⟨h1, h2⟩ := Multiset.mem_product.1 hp
      obtain ⟨f1, l1⟩ := good h1
      obtain ⟨f2, l2⟩ := good h2
      have e : p.1.leaves ∪ p.2.leaves = S := by rw [l1, l2, union_sdiff_of_subset (firsts_sub hB)]
      have := last_two P E hw hodd n p.1 p.2 ⟨by rw [l1, l2]; exact disjoint_sdiff, f1, f2⟩ (by rwa [e])
      rw [e, l1, l2] at this
      exact this
    refine Eq.trans ?_ (congrArg Multiset.sum (Multiset.map_congr rfl each)).symm
    rw [Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, pairs, total, total]
  · rw [Multiset.map_bind, Multiset.sum_bind, mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [Multiset.map_bind, Multiset.sum_bind, mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Multiset.map_bind, Multiset.sum_bind]
    simp only [Multiset.map_map, Function.comp_def]
    rw [Multiset.sum_map_sum_map]
    have each : ∀ p ∈ (trees B ×ˢ (trees C ×ˢ trees ((S \ B) \ C)) : Multiset (Tree ι K L × Tree ι K L × Tree ι K L)),
        (∑ l, if runs outer (.three l p.1 p.2.1 p.2.2 : Tree ι K L) ∧ closes [outer n, kind outer (.three l p.1 p.2.1 p.2.2 : Tree ι K L)]
          then sign outer (.three l p.1 p.2.1 p.2.2) n * finish P E w n (.three l p.1 p.2.1 p.2.2) else 0)
        = sgn odd {n} S * (sgn odd B C * sgn odd B ((S \ B) \ C) * sgn odd C ((S \ B) \ C) * A.quartic (w n) (p.1.value T odd w) (p.2.1.value T odd w) (p.2.2.value T odd w)) := by
      intro p hp
      obtain ⟨h1, h2⟩ := Multiset.mem_product.1 hp
      obtain ⟨h2, h3⟩ := Multiset.mem_product.1 h2
      obtain ⟨f1, l1⟩ := good h1
      obtain ⟨f2, l2⟩ := good h2
      obtain ⟨f3, l3⟩ := good h3
      have sp := split_rest (firsts_sub hB) ((firsts_sub hC).trans sdiff_subset) (disjoint_sdiff.mono_right (firsts_sub hC))
      have e : p.1.leaves ∪ p.2.1.leaves ∪ p.2.2.leaves = S := by rw [l1, l2, l3]; exact sp.2.2.2
      have := last_three P E hw hodd n p.1 p.2.1 p.2.2 ⟨by rw [l1, l2]; exact sp.1, by rw [l1, l3]; exact sp.2.1, by rw [l2, l3]; exact sp.2.2.1, f1, f2, f3⟩ (by rwa [e])
      rw [e, l1, l2, l3] at this
      exact this
    refine Eq.trans ?_ (congrArg Multiset.sum (Multiset.map_congr rfl each)).symm
    rw [Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, triples, total, total, total]

end Sum

end Values

/-! ### The assumptions can be met

One fermion and one boson that meet, without spin and in one point: every wave is three numbers, what it has of a column, of a row and of the boson. -/

namespace Yukawa

noncomputable section

abbrev Wave := ℂ × ℂ × ℂ

/-- What a wave has of a column, of a row and of the boson. -/
def c : Wave →ₗ[ℂ] ℂ := .fst ℂ ℂ (ℂ × ℂ)
def r : Wave →ₗ[ℂ] ℂ := .fst ℂ ℂ ℂ ∘ₗ .snd ℂ ℂ (ℂ × ℂ)
def b : Wave →ₗ[ℂ] ℂ := .snd ℂ ℂ ℂ ∘ₗ .snd ℂ ℂ (ℂ × ℂ)
def flip : Wave →ₗ[ℂ] Wave := (-c).prod ((-r).prod b)

/-- A product of one number of each of two waves, as the wave `e`, and of three waves. -/
def pair (p q : Wave →ₗ[ℂ] ℂ) (e : Wave) : Wave →ₗ[ℂ] Wave →ₗ[ℂ] Wave := p.smulRight (q.smulRight e)
def triple (p q s : Wave →ₗ[ℂ] ℂ) : Wave →ₗ[ℂ] Wave →ₗ[ℂ] Wave →ₗ[ℂ] ℂ := p.smulRight (q.smulRight s)

theorem parts (m : ℕ) (x : Wave) (h : flip x = (-1 : ℂ) ^ m • x) : (Even m ∧ x.1 = 0 ∧ x.2.1 = 0) ∨ (Odd m ∧ x.2.2 = 0) := by
  have half : ∀ z : ℂ, -z = z → z = 0 := fun z h => by linear_combination (-1 / 2 : ℂ) * h
  rcases Nat.even_or_odd m with e | o
  · rw [e.neg_one_pow, one_smul] at h
    simp only [flip, c, r, b, Prod.ext_iff] at h
    exact .inl ⟨e, half _ (by simpa using h.1), half _ (by simpa using h.2.1)⟩
  · rw [o.neg_one_pow, neg_one_smul] at h
    simp only [flip, c, r, b, Prod.ext_iff] at h
    exact .inr ⟨o, half _ (by simpa using h.2.2.symm)⟩

/-- What anticommuting waves make where they meet. -/
def meeting : Meeting Wave Unit Empty where
  flip := flip
  two _ := -(pair c b (1, 0, 0) + pair b c (1, 0, 0) + pair r b (0, 1, 0) + pair b r (0, 1, 0) + pair r c (0, 0, 1) - pair c r (0, 0, 1))
  three := Empty.elim
  two_flip _ x y := by ext <;> simp [flip, pair, c, r, b] <;> ring
  three_flip l := l.elim
  two_swap m n x y hx hy := by
    rcases parts m x hx with ⟨e, h1, h2⟩ | ⟨o, h1⟩ <;> rcases parts n y hy with ⟨e', h3, h4⟩ | ⟨o', h3⟩
    · rw [(e.mul_right n).neg_one_pow]; ext <;> simp [pair, c, r, b, h1, h2, h3, h4]
    · rw [(e.mul_right n).neg_one_pow]; ext <;> simp [pair, c, r, b, h1, h2, h3] <;> ring
    · rw [(e'.mul_left m).neg_one_pow]; ext <;> simp [pair, c, r, b, h1, h3, h4] <;> ring
    · rw [(o.mul o').neg_one_pow]; ext <;> simp [pair, c, r, b, h1, h3]; ring
  three_swap m n x y z hx hy := by simp
  three_swap' m n x y z hx hy := by simp

/-- The free part and the one way to meet, for waves that anticommute. -/
def action : Action Wave where
  flip := flip
  K := r.smulRight c - c.smulRight r + b.smulRight b
  cubic := triple r c b + triple r b c + triple b r c - triple c r b - triple c b r - triple b c r
  quartic := 0
  K_swap m n x y hx hy := by
    rcases parts m x hx with ⟨e, h1, h2⟩ | ⟨o, h1⟩ <;> rcases parts n y hy with ⟨e', h3, h4⟩ | ⟨o', h3⟩
    · rw [(e.mul_right n).neg_one_pow]; simp [c, r, b, h1, h2, h3, h4]; ring
    · rw [(e.mul_right n).neg_one_pow]; simp [c, r, b, h1, h2, h3]
    · rw [(e'.mul_left m).neg_one_pow]; simp [c, r, b, h1, h3, h4]
    · rw [(o.mul o').neg_one_pow]; simp [c, r, b, h1, h3]; ring
  cubic_swap m n x y z hx hy := by
    rcases parts m x hx with ⟨e, h1, h2⟩ | ⟨o, h1⟩ <;> rcases parts n y hy with ⟨e', h3, h4⟩ | ⟨o', h3⟩
    · rw [(e.mul_right n).neg_one_pow]; simp [triple, c, r, b, h1, h2, h3, h4]
    · rw [(e.mul_right n).neg_one_pow]; simp [triple, c, r, b, h1, h2, h3]; ring
    · rw [(e'.mul_left m).neg_one_pow]; simp [triple, c, r, b, h1, h3, h4]; ring
    · rw [(o.mul o').neg_one_pow]; simp [triple, c, r, b, h1, h3]; ring
  cubic_swap' m n x y z hx hy := by
    rcases parts m y hx with ⟨e, h1, h2⟩ | ⟨o, h1⟩ <;> rcases parts n z hy with ⟨e', h3, h4⟩ | ⟨o', h3⟩
    · rw [(e.mul_right n).neg_one_pow]; simp [triple, c, r, b, h1, h2, h3, h4]
    · rw [(e.mul_right n).neg_one_pow]; simp [triple, c, r, b, h1, h2, h3]; ring
    · rw [(e'.mul_left m).neg_one_pow]; simp [triple, c, r, b, h1, h3, h4]; ring
    · rw [(o.mul o').neg_one_pow]; simp [triple, c, r, b, h1, h3]; ring
  quartic_swap := by simp
  quartic_swap' := by simp
  quartic_swap'' := by simp

/-- The waves of each kind. -/
def space : Kind → Submodule ℂ Wave
  | .column => LinearMap.ker r ⊓ LinearMap.ker b
  | .row => LinearMap.ker c ⊓ LinearMap.ker b
  | .boson => LinearMap.ker c ⊓ LinearMap.ker r

/-- The vertex and the propagator −1 with ordinary numbers. -/
def plain : Plain meeting space where
  two _ x y := -(c x * b y + b x * c y, r x * b y + b x * r y, r x * c y + c x * r y)
  three := Empty.elim
  two_mem _ k l x hx y hy h := by
    cases k <;> cases l <;> first | exact absurd h (by decide) |
      (simp only [space, Submodule.mem_inf, LinearMap.mem_ker] at hx hy; simp [space, out, fermions, hx.1, hx.2, hy.1, hy.2]; simp [c, r, b])
  three_mem l := l.elim
  two_eq _ k l x hx y hy := by
    cases k <;> cases l <;> simp only [space, Submodule.mem_inf, LinearMap.mem_ker] at hx hy <;>
      simp [meeting, pair, fits, fermions, order, hx.1, hx.2, hy.1, hy.2]; rfl
  three_eq l := l.elim

/-- The last vertex. -/
def ending : Ending action space Unit Empty where
  two _ x y z := r z * (c x * b y + b x * c y) + c z * (r x * b y + b x * r y) + b z * (r x * c y + c x * r y)
  three := Empty.elim
  cubic_eq d k l z hz x hx y hy := by
    cases d <;> cases k <;> cases l <;> simp only [space, Submodule.mem_inf, LinearMap.mem_ker] at hx hy hz <;> 
      simp [action, triple, closes, fermions, order, hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]
  quartic_eq d k l m := by simp [action]

theorem undoes {ι : Type*} [LinearOrder ι] (w : ι → Wave) (odd N : Finset ι) : Undoes meeting w action odd N where
  same := rfl
  two S _ _ _ B _ χ := by simp [meeting, action, pair, triple, c, r, b]; ring
  three S _ _ _ B _ C _ χ := by simp [action]

/-- So for any lines and any of these waves the diagrams with their one sign each add up to the amplitude, with nothing left to assume. -/
theorem amplitude {ι : Type*} [LinearOrder ι] [Fintype ι] (outer : ι → Kind) (w : ι → Wave) (hw : ∀ i, w i ∈ space (outer i)) (N : Finset ι) {n : ι} (hn : n ∈ N) :
    together action (univ.filter (outer · ≠ .boson)) N (total meeting (univ.filter (outer · ≠ .boson)) w)
      = ((diagrams outer N n).map fun t => (sign outer t n : ℂ) * finish plain ending w n t).sum := by
  have flips : ∀ i, meeting.flip (w i) = (-1 : ℂ) ^ count (univ.filter (outer · ≠ .boson)) {i} • w i := by
    intro i
    have h := hw i
    rw [count_single]
    cases e : outer i <;> rw [e] at h <;> simp only [space, Submodule.mem_inf, LinearMap.mem_ker, c, r, b] at h <;> obtain ⟨h1, h2⟩ := h <;>
      ext <;> simp_all [meeting, flip, c, r, b]
  exact amplitude_code plain ending hw (by simp) n flips (undoes w _ N) hn

end

end Yukawa

end QMKitChecks.Signs
