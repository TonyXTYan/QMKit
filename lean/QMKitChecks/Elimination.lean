/-
The two solvers that only `js/qmkit.js` has: `Ring`, for a line that closes on itself, and `factorise`, for the points of a flat box one by one.
-/
import QMKitChecks.Shapes
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-!
# Solving by elimination, place by place

`Ring` solves with the three-point stencil on a ring for the search for the condensate. `factorise` is a Cholesky decomposition that keeps each row from its first entry on, and
`solve2d.eigen` finds its states with it.

* `ring_solves` : where `ok` is true, what `Ring.solve` gives solves the equation with `d` on the diagonal and `−t` beside it and in the two corners.
* `ok_iff` : `ok` is true exactly where that matrix is positive, so the search for `shift` turns down no shift that would do and takes none that would not.
* `ring_ready` : it is true wherever `d` is above `2t` everywhere, as it is for the start of the search.
* `nothing_before` : no row of a piece has an entry before the place `from` that the code starts it at.
* `chol_square`, `root_positive` : for a positive matrix no root is taken of a number that is 0 or less, and the rows times themselves turned over are the matrix.
* `factorise_solves` : the way down and the way up again solve the equation.
* `box_solved` : for a piece of a box, less a `shift` no higher than `V` on it, that is always so.

Rounding is not here, nor what Lanczos makes of the solver, which is in `Lanczos.lean`.
-/

open Finset

namespace QMKitChecks.Elimination

/-! ### A ring -/

section ring
variable (d : ℕ → ℝ) (t : ℝ) (N : ℕ)

/-- `now`, `corner` and `last` at the start of turn `i` of the loop in the constructor, on a ring of `N + 1` places. -/
noncomputable def loop : ℕ → ℝ × ℝ × ℝ
  | 0 => (d 0, -t, d N)
  | i + 1 =>
    let c := (loop i).2.1 - (if i + 1 = N then t else 0)
    (d (i + 1) + t * (if i + 1 < N then -t / (loop i).1 else 0), t * (c / (loop i).1), (loop i).2.2 - c * c / (loop i).1)

/-- `corner` once the last turn has taken `t` off: what row `i` still has in the last column. -/
noncomputable def corner (i : ℕ) : ℝ := (loop d t N i).2.1 - if i + 1 = N then t else 0

/-- `side[i]`. -/
noncomputable def side (i : ℕ) : ℝ := if i + 1 < N then -t / (loop d t N i).1 else 0

/-- `end[i]`. -/
noncomputable def tail (i : ℕ) : ℝ := corner d t N i / (loop d t N i).1

/-- `pivot[i]`. Where the code breaks off because `now` is not above 0, it leaves 0 there, and `ok` is false either way. -/
noncomputable def pivot (i : ℕ) : ℝ := if i < N then (loop d t N i).1 else (loop d t N N).2.2

/-- `ok`. -/
def Ok : Prop := ∀ i ≤ N, 0 < pivot d t N i

/-- The first loop of `solve`, after `k` turns. -/
noncomputable def forth (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => b
  | i + 1 => fun j => forth b i j - (if j = i + 1 then side d t N i * forth b i i else 0) - if j = N then tail d t N i * forth b i i else 0

/-- The last loop of `solve`, over the places `k − 1` down to 0. -/
noncomputable def back : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, x => x
  | i + 1, x => back i fun j => if j = i then x i - (side d t N i * x (i + 1) + tail d t N i * x N) else x j

/-- `Ring.solve(b)`. -/
noncomputable def solve (b : ℕ → ℝ) : ℕ → ℝ := back d t N N fun i => forth d t N b N i / pivot d t N i

/-- Row `i` of the matrix times `x`: `d` on the diagonal and `−t` for the two neighbours on the ring. -/
def row (x : ℕ → ℝ) (i : ℕ) : ℝ := d i * x i - t * x (if i = N then 0 else i + 1) - t * x (if i = 0 then N else i - 1)

/-- `x·Mx` for that matrix. -/
def ringForm (x : ℕ → ℝ) : ℝ := ∑ i ∈ range (N + 1), d i * x i ^ 2 - 2 * t * (∑ i ∈ range N, x i * x (i + 1) + x N * x 0)

variable {d t N}

/-- What `ringForm` is. -/
theorem form_row (x : ℕ → ℝ) : ringForm d t N x = ∑ i ∈ range (N + 1), x i * row d t N x i := by
  have a : ∑ i ∈ range (N + 1), x i * x (if i = N then 0 else i + 1) = ∑ i ∈ range N, x i * x (i + 1) + x N * x 0 := by
    rw [sum_range_succ, ite_eq_left rfl]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.1 hi).ne]
  have b : ∑ i ∈ range (N + 1), x i * x (if i = 0 then N else i - 1) = ∑ i ∈ range N, x i * x (i + 1) + x N * x 0 := by
    rw [sum_range_succ', ite_eq_left rfl, mul_comm (x 0)]
    congr 1
    exact sum_congr rfl fun i _ => by rw [ite_eq_right (by omega), Nat.add_sub_cancel, mul_comm]
  have e : ∑ i ∈ range (N + 1), x i * row d t N x i = ∑ i ∈ range (N + 1), d i * x i ^ 2 - t * ∑ i ∈ range (N + 1), x i * x (if i = N then 0 else i + 1)
      - t * ∑ i ∈ range (N + 1), x i * x (if i = 0 then N else i - 1) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [row]; ring
  rw [e, a, b, ringForm]; ring

/-- The way down, one number after the other. -/
noncomputable def down (d : ℕ → ℝ) (t : ℝ) (N : ℕ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => b 0
  | i + 1 => b (i + 1) - side d t N i * down d t N b i

lemma forth_eq (b : ℕ → ℝ) {k : ℕ} (hk : k ≤ N) (hN : 0 < N) (j : ℕ) :
    forth d t N b k j = if j = N then b N - ∑ i ∈ range k, tail d t N i * down d t N b i else if j ≤ k then down d t N b j else b j := by
  induction k generalizing j with
  | zero =>
    rw [forth]
    by_cases h : j = N
    · rw [ite_eq_left h, h]; simp
    · rw [ite_eq_right h]; split_ifs with h2
      · have : j = 0 := by omega
        subst this; rfl
      · rfl
  | succ k ih =>
    have own : forth d t N b k k = down d t N b k := by rw [ih (by omega), ite_eq_right (by omega), ite_eq_left le_rfl]
    change forth d t N b k j - (if j = k + 1 then side d t N k * forth d t N b k k else 0) - (if j = N then tail d t N k * forth d t N b k k else 0) = _
    rw [own, ih (by omega)]
    by_cases h : j = N
    · subst h
      simp only [ite_true, sum_range_succ]
      by_cases h2 : j = k + 1
      · have : side d t j k = 0 := ite_eq_right (by omega)
        rw [ite_eq_left h2, this]; ring
      · rw [ite_eq_right h2]; ring
    · simp only [ite_eq_right h, sub_zero]
      by_cases h2 : j = k + 1
      · subst h2; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl, down]
      · rw [ite_eq_right h2, sub_zero]
        by_cases h3 : j ≤ k
        · rw [ite_eq_left h3, ite_eq_left (by omega)]
        · rw [ite_eq_right h3, ite_eq_right (by omega)]

lemma back_eq {k : ℕ} (hk : k ≤ N) (x : ℕ → ℝ) : (∀ j ≥ k, back d t N k x j = x j) ∧
    ∀ i < k, back d t N k x i = x i - side d t N i * back d t N k x (i + 1) - tail d t N i * back d t N k x N := by
  induction k generalizing x with
  | zero => exact ⟨fun j _ => rfl, fun i hi => by omega⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (by omega) fun j => if j = k then x k - (side d t N k * x (k + 1) + tail d t N k * x N) else x j
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · rw [back, a j (by omega), ite_eq_right (by omega)]
    · by_cases h : i = k
      · subst h
        rw [back, a i le_rfl, a (i + 1) (by omega), a N (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
        ring
      · rw [back, b i (by omega), ite_eq_right h]

/-- **`Ring.solve` solves the equation** wherever `ok` is true: with `d` on the diagonal and `−t` for the neighbours on the ring, the matrix times what it gives is `b`. -/
theorem ring_solves (hN : 0 < N) (ok : Ok d t N) (b : ℕ → ℝ) {i : ℕ} (hi : i ≤ N) : row d t N (solve d t N b) i = b i := by
  set x := solve d t N b with hx
  have z (j : ℕ) (hj : j < N) : forth d t N b N j = down d t N b j := by rw [forth_eq b le_rfl hN, ite_eq_right hj.ne, ite_eq_left hj.le]
  have zN : forth d t N b N N = b N - ∑ i ∈ range N, tail d t N i * down d t N b i := by rw [forth_eq b le_rfl hN, ite_eq_left rfl]
  obtain ⟨e1, e2⟩ := back_eq (d := d) (t := t) le_rfl fun i => forth d t N b N i / pivot d t N i
  have p (j : ℕ) (hj : j < N) : 0 < (loop d t N j).1 := by have := ok j hj.le; rwa [pivot, ite_eq_left hj] at this
  have pN : 0 < (loop d t N N).2.2 := by have := ok N le_rfl; rwa [pivot, ite_eq_right (lt_irrefl N)] at this
  -- each row of the triangle on the right
  have r (j : ℕ) (hj : j < N) : down d t N b j = (loop d t N j).1 * x j - (if j + 1 < N then t * x (j + 1) else 0) + corner d t N j * x N := by
    have h := e2 j hj
    rw [z j hj, pivot, ite_eq_left hj] at h
    have := (p j hj).ne'
    change x j = _ - side d t N j * x (j + 1) - tail d t N j * x N at h
    rw [h, side, tail]
    split_ifs <;> field_simp <;> ring
  have rN : (loop d t N N).2.2 * x N = b N - ∑ i ∈ range N, tail d t N i * down d t N b i := by
    have h := e1 N le_rfl
    change x N = _ at h
    rw [h, zN, pivot, ite_eq_right (lt_irrefl N)]
    field_simp
  have cs (j : ℕ) : corner d t N (j + 1) = t * tail d t N j - if j + 1 + 1 = N then t else 0 := rfl
  rcases Nat.eq_or_lt_of_le hi with rfl | hi
  · -- the last row
    have l (k : ℕ) : (loop d t i k).2.2 = d i - ∑ j ∈ range k, tail d t i j * corner d t i j := by
      induction k with
      | zero => simp [loop]
      | succ k ih => rw [sum_range_succ, ← sub_sub, ← ih]; change _ - corner d t i k * corner d t i k / _ = _; rw [tail]; ring
    have s (k : ℕ) (hk : k < i) : ∑ j ∈ range (k + 1), tail d t i j * down d t i b j
        = -t * x 0 - (if k + 1 = i then t * x k else t * tail d t i k * x (k + 1)) + (∑ j ∈ range (k + 1), tail d t i j * corner d t i j) * x i := by
      induction k with
      | zero =>
        have := (p 0 hk).ne'
        rw [sum_range_one, sum_range_one, r 0 hk]
        have c0 : corner d t i 0 = -t - if 0 + 1 = i then t else 0 := rfl
        have e : tail d t i 0 * (loop d t i 0).1 = corner d t i 0 := by rw [tail]; field_simp
        by_cases h : 0 + 1 = i
        · simp only [h, ite_true, lt_irrefl, ite_false] at c0 ⊢; linear_combination x 0 * e + x 0 * c0
        · rw [ite_eq_right h] at c0 ⊢; rw [ite_eq_left (by omega)]; linear_combination x 0 * e + x 0 * c0
      | succ k ih =>
        have := (p (k + 1) hk).ne'
        have ih := ih (by omega)
        rw [ite_eq_right (by omega)] at ih
        rw [sum_range_succ, ih, sum_range_succ _ (k + 1), r (k + 1) hk]
        have e : tail d t i (k + 1) * (loop d t i (k + 1)).1 = corner d t i (k + 1) := by rw [tail]; field_simp
        have c := cs k
        by_cases h : k + 1 + 1 = i
        · simp only [h, ite_true, lt_irrefl, ite_false] at c ⊢; linear_combination x (k + 1) * e + x (k + 1) * c
        · rw [ite_eq_right h] at c ⊢; rw [ite_eq_left (by omega)]; linear_combination x (k + 1) * e + x (k + 1) * c
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    have := s m (by omega)
    rw [ite_eq_left rfl] at this
    rw [l, this] at rN
    rw [row, ite_eq_left rfl, ite_eq_right (by omega), Nat.add_sub_cancel]
    linear_combination rN
  · cases i with
    | zero =>
      have h := r 0 hi
      have c0 : corner d t N 0 = -t - if 0 + 1 = N then t else 0 := rfl
      have l0 : (loop d t N 0).1 = d 0 := rfl
      have dn : down d t N b 0 = b 0 := rfl
      rw [row, ite_eq_left rfl, ite_eq_right (by omega), ← dn, h, c0, l0]
      by_cases h1 : 0 + 1 = N
      · subst h1; simp; ring
      · rw [ite_eq_right h1, ite_eq_left (by omega)]; ring
    | succ i =>
      have h := r (i + 1) hi
      have h0 := r i (by omega)
      have dn : down d t N b (i + 1) = b (i + 1) - side d t N i * down d t N b i := rfl
      have l1 : (loop d t N (i + 1)).1 = d (i + 1) + t * side d t N i := rfl
      have := (p i (by omega)).ne'
      have s1 : side d t N i * (loop d t N i).1 = -t := by rw [side, ite_eq_left hi]; field_simp
      have s2 : side d t N i * corner d t N i = -(t * tail d t N i) := by rw [side, ite_eq_left hi, tail]; ring
      rw [ite_eq_left hi] at h0
      rw [row, ite_eq_right hi.ne, ite_eq_right (by omega), Nat.add_sub_cancel, show b (i + 1) = down d t N b (i + 1) + side d t N i * down d t N b i by rw [dn]; ring, h, h0,
        cs, l1]
      by_cases h1 : i + 1 + 1 = N
      · subst h1; simp only [ite_true, lt_irrefl, ite_false]; linear_combination (-x i) * s1 - x (i + 1 + 1) * s2
      · rw [ite_eq_right h1, ite_eq_left (by omega)]; linear_combination (-x i) * s1 - x N * s2

/-- What row `j` of the triangle on the right makes of `x`. -/
noncomputable def left (d : ℕ → ℝ) (t : ℝ) (N : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ := x j + side d t N j * x (j + 1) + tail d t N j * x N

/-- The squares that `k` turns of the loop have split off, and what is left. -/
lemma split_off {k : ℕ} (hk : k < N) (h : ∀ j < k, (loop d t N j).1 ≠ 0) (x : ℕ → ℝ) : ringForm d t N x
    = ∑ j ∈ range k, (loop d t N j).1 * left d t N x j ^ 2 + (loop d t N k).1 * x k ^ 2 + 2 * (loop d t N k).2.1 * x k * x N + (loop d t N k).2.2 * x N ^ 2
      + ∑ j ∈ Ico (k + 1) N, d j * x j ^ 2 - 2 * t * ∑ j ∈ Ico k N, x j * x (j + 1) := by
  induction k with
  | zero =>
    rw [ringForm, sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot hk (fun j => d j * x j ^ 2)]
    simp only [loop, range_zero, sum_empty]; ring
  | succ k ih =>
    have h0 := h k (by omega)
    have l1 : (loop d t N (k + 1)).1 = d (k + 1) + t * side d t N k := rfl
    have l2 : (loop d t N (k + 1)).2.1 = t * tail d t N k := rfl
    have l3 : (loop d t N (k + 1)).2.2 = (loop d t N k).2.2 - corner d t N k * corner d t N k / (loop d t N k).1 := rfl
    have c : corner d t N k = (loop d t N k).2.1 := by rw [corner, ite_eq_right (by omega), sub_zero]
    rw [ih (by omega) fun j hj => h j (by omega), sum_range_succ, sum_eq_sum_Ico_succ_bot hk (fun j => d j * x j ^ 2),
      sum_eq_sum_Ico_succ_bot (by omega : k < N) (fun j => x j * x (j + 1)), l1, l2, l3, left, side, ite_eq_left hk, tail, c]
    field_simp; ring

lemma split_all (hN : 0 < N) (h : ∀ j < N, (loop d t N j).1 ≠ 0) (x : ℕ → ℝ) :
    ringForm d t N x = ∑ j ∈ range N, (loop d t N j).1 * left d t N x j ^ 2 + (loop d t N N).2.2 * x N ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have h0 := h m (by omega)
  have l3 : (loop d t (m + 1) (m + 1)).2.2 = (loop d t (m + 1) m).2.2 - corner d t (m + 1) m * corner d t (m + 1) m / (loop d t (m + 1) m).1 := rfl
  have c : corner d t (m + 1) m = (loop d t (m + 1) m).2.1 - t := by rw [corner, ite_eq_left rfl]
  rw [split_off (k := m) (by omega) fun j hj => h j (by omega), sum_range_succ, l3, left, side, ite_eq_right (lt_irrefl _), tail, c]
  rw [sum_eq_sum_Ico_succ_bot (Nat.lt_succ_self m) (fun j => x j * x (j + 1)), sum_eq_zero (s := Ico (m + 1) (m + 1)) (by simp), sum_eq_zero (s := Ico (m + 1) (m + 1)) (by simp)]
  field_simp; ring

/-- **`ok` says whether the matrix is positive**, no more and no less. So the loop that makes `shift` larger until `ok` is true ends at the first of its shifts that will do. -/
theorem ok_iff (hN : 0 < N) : Ok d t N ↔ ∀ x : ℕ → ℝ, (∃ i ≤ N, x i ≠ 0) → 0 < ringForm d t N x := by
  constructor
  · intro ok x hx
    have p (j : ℕ) (hj : j < N) : 0 < (loop d t N j).1 := by have := ok j hj.le; rwa [pivot, ite_eq_left hj] at this
    have pN : 0 < (loop d t N N).2.2 := by have := ok N le_rfl; rwa [pivot, ite_eq_right (lt_irrefl N)] at this
    rw [split_all hN (fun j hj => (p j hj).ne') x]
    have a : 0 ≤ ∑ j ∈ range N, (loop d t N j).1 * left d t N x j ^ 2 := sum_nonneg fun j hj => mul_nonneg (p j (mem_range.1 hj)).le (sq_nonneg _)
    have b : 0 ≤ (loop d t N N).2.2 * x N ^ 2 := by positivity
    refine lt_of_le_of_ne (by linarith) fun h => ?_
    have xN : x N = 0 := by have : (loop d t N N).2.2 * x N ^ 2 = 0 := by linarith
                            simpa [pN.ne'] using this
    have z := (sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (p j (mem_range.1 hj)).le (sq_nonneg _)).1 (by linarith : ∑ j ∈ range N, (loop d t N j).1 * left d t N x j ^ 2 = 0)
    have all (k : ℕ) : k ≤ N → x (N - k) = 0 := by
      induction k with
      | zero => exact fun _ => xN
      | succ k ih =>
        intro hk
        have q := z (N - (k + 1)) (mem_range.2 (by omega))
        have q : left d t N x (N - (k + 1)) = 0 := by simpa [(p (N - (k + 1)) (by omega)).ne'] using q
        rw [left, show N - (k + 1) + 1 = N - k by omega, ih (by omega), xN] at q
        simpa using q
    obtain ⟨i, hi, hx⟩ := hx
    exact hx (by have := all (N - i) (by omega); rwa [show N - (N - i) = i by omega] at this)
  · intro pos i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have p (j : ℕ) (hj : j < i) : (loop d t N j).1 ≠ 0 := by have := ih j hj (by omega); rw [pivot, ite_eq_left (by omega)] at this; exact this.ne'
      -- 1 at the place `i`, nothing after it, and before it what makes every square 0
      obtain ⟨e1, e2⟩ := back_eq (d := d) (t := t) hi fun j => if j = i then 1 else 0
      have := pos (back d t N i fun j => if j = i then 1 else 0) ⟨i, hi, by rw [e1 i le_rfl]; simp⟩
      have z (j : ℕ) (hj : j < i) : left d t N (back d t N i fun j => if j = i then 1 else 0) j = 0 := by rw [left, e2 j hj, ite_eq_right hj.ne]; ring
      rcases hi.eq_or_lt with rfl | hi'
      · rw [split_all hN p, sum_eq_zero fun j hj => by rw [z j (mem_range.1 hj)]; ring, e1 i le_rfl, ite_eq_left rfl] at this
        rw [pivot, ite_eq_right (lt_irrefl i)]; linarith
      · rw [split_off hi' p, sum_eq_zero fun j hj => by rw [z j (mem_range.1 hj)]; ring, e1 i le_rfl, ite_eq_left rfl, e1 N hi, ite_eq_right hi'.ne',
          sum_eq_zero fun j hj => by rw [e1 j (by have := mem_Ico.1 hj; omega), ite_eq_right (by have := mem_Ico.1 hj; omega)]; ring,
          sum_eq_zero fun j hj => by rw [e1 (j + 1) (by have := mem_Ico.1 hj; omega), ite_eq_right (by have := mem_Ico.1 hj; omega)]; ring] at this
        rw [pivot, ite_eq_left hi']; linarith

/-- **Where `d` is above `2t` everywhere, `ok` is true.** The search starts with `d = V + 2t + ` something above 0, for `V` from its lowest value up. -/
theorem ring_ready (hN : 0 < N) (ht : 0 ≤ t) (h : ∀ i ≤ N, 2 * t < d i) : Ok d t N := by
  refine (ok_iff hN).2 fun x ⟨i, hi, hx⟩ => ?_
  have e : ringForm d t N x = ∑ i ∈ range (N + 1), (d i - 2 * t) * x i ^ 2 + t * (∑ i ∈ range N, (x (i + 1) - x i) ^ 2 + (x 0 - x N) ^ 2) := by
    have a := sum_range_succ (fun i => x i ^ 2) N
    have b := sum_range_succ' (fun i => x i ^ 2) N
    have c : ∑ i ∈ range N, (x (i + 1) - x i) ^ 2 = ∑ i ∈ range N, x (i + 1) ^ 2 + ∑ i ∈ range N, x i ^ 2 - 2 * ∑ i ∈ range N, x i * x (i + 1) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    have f : ∑ i ∈ range (N + 1), (d i - 2 * t) * x i ^ 2 = ∑ i ∈ range (N + 1), d i * x i ^ 2 - 2 * t * ∑ i ∈ range (N + 1), x i ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [ringForm, c, f]; linear_combination t * a + t * b
  rw [e]
  have a : 0 < ∑ i ∈ range (N + 1), (d i - 2 * t) * x i ^ 2 := sum_pos' (fun j hj => mul_nonneg (by have := h j (by have := mem_range.1 hj; omega); linarith) (sq_nonneg _))
    ⟨i, mem_range.2 (by omega), mul_pos (by linarith [h i hi]) (by positivity)⟩
  have b : 0 ≤ ∑ i ∈ range N, (x (i + 1) - x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have := mul_nonneg ht (add_nonneg b (sq_nonneg (x 0 - x N)))
  linarith

end ring

/-! ### The points of a flat box, one by one -/

section points
variable (A : ℕ → ℕ → ℝ) (first : ℕ → ℕ)

/-- `L[at[p] + k]` in `factorise`, for the row `p` and the column `k`, once both loops are through it: 0 before the first place of a row, and on the diagonal one over the root. -/
noncomputable def L (p k : ℕ) : ℝ :=
  if hk : k < p then
    if first p ≤ k then (A p k - ∑ c ∈ (Ico (max (first p) (first k)) k).attach, L p c.1 * L k c.1) * L k k else 0
  else if k = p then 1 / √(A p p - ∑ c ∈ (Ico (first p) p).attach, L p c.1 * L p c.1) else 0
termination_by (p, k)
decreasing_by
  all_goals first
    | (have := (mem_Ico.1 c.2).2; simp [Prod.lex_def]; omega)
    | (simp [Prod.lex_def]; omega)

/-- `rest`: what stands under the root of row `p`. -/
noncomputable def rest (p : ℕ) : ℝ := A p p - ∑ c ∈ Ico (first p) p, L A first p c * L A first p c

lemma L_below {p k : ℕ} (h : k < p) (hf : first p ≤ k) : L A first p k = (A p k - ∑ c ∈ Ico (max (first p) (first k)) k, L A first p c * L A first k c) * L A first k k := by
  rw [L, dite_eq_left h, ite_eq_left hf, sum_attach _ fun c => L A first p c * L A first k c]

lemma L_before {p k : ℕ} (h : k < p) (hf : k < first p) : L A first p k = 0 := by
  rw [L, dite_eq_left h, ite_eq_right (by omega)]

lemma L_root (p : ℕ) : L A first p p = 1 / √(rest A first p) := by
  rw [L, dite_eq_right (lt_irrefl p), ite_eq_left rfl, sum_attach _ fun c => L A first p c * L A first p c, rest]

lemma L_above {p k : ℕ} (h : p < k) : L A first p k = 0 := by rw [L, dite_eq_right (by omega), ite_eq_right (by omega)]

/-- The rows as they are meant, with the root itself on the diagonal and not one over it. -/
noncomputable def T (p k : ℕ) : ℝ := if k = p then √(rest A first p) else L A first p k

/-- The first loop of the solver, for one of the four right-hand sides. -/
noncomputable def forward (b : ℕ → ℝ) (p : ℕ) : ℝ := (b p - ∑ k ∈ (Ico (first p) p).attach, L A first p k.1 * forward b k.1) * L A first p p
termination_by p
decreasing_by exact (mem_Ico.1 k.2).2

/-- The second loop, over the rows `n − 1` down to 0. Each takes what it has found out of the rows before it. -/
noncomputable def backward : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, x => x
  | p + 1, x => backward p fun j => if j = p then x p * L A first p p else if first p ≤ j ∧ j < p then x j - L A first p j * (x p * L A first p p) else x j

/-- What `factorise(piece, shift)(b)` gives for one right-hand side, for a matrix `A` that has the shift taken off already. -/
noncomputable def solved (n : ℕ) (b : ℕ → ℝ) : ℕ → ℝ := backward A first n (forward A first b)

variable {A first}

/-- What the code may leave out of its sums is 0. -/
lemma sum_whole {p k : ℕ} (f : ℕ → ℝ) (h : ∀ c < k, c < first p → f c = 0) : ∑ c ∈ Ico (first p) k, f c = ∑ c ∈ range k, f c := by
  refine sum_subset (fun c hc => mem_range.2 (mem_Ico.1 hc).2) fun c hc h' => h c (mem_range.1 hc) ?_
  by_contra h2; exact h' (mem_Ico.2 ⟨by omega, mem_range.1 hc⟩)

lemma forward_eq (b : ℕ → ℝ) (p : ℕ) : forward A first b p = (b p - ∑ k ∈ range p, L A first p k * forward A first b k) * L A first p p := by
  rw [forward, sum_attach _ fun k => L A first p k * forward A first b k, sum_whole]
  exact fun c hc hf => by rw [L_before A first hc hf, zero_mul]

lemma rest_eq (p : ℕ) : A p p = ∑ c ∈ range p, L A first p c * L A first p c + rest A first p := by
  rw [rest, sum_whole]
  · ring
  · exact fun c hc hf => by rw [L_before A first hc hf, zero_mul]

lemma below_eq {p k : ℕ} (h : k < p) (hA : ∀ k < first p, A p k = 0) (hr : 0 < rest A first k) :
    A p k = ∑ c ∈ range k, L A first p c * L A first k c + L A first p k * √(rest A first k) := by
  by_cases hf : first p ≤ k
  · have e : ∑ c ∈ Ico (max (first p) (first k)) k, L A first p c * L A first k c = ∑ c ∈ range k, L A first p c * L A first k c := by
      refine sum_subset (fun c hc => mem_range.2 (mem_Ico.1 hc).2) fun c hc h' => ?_
      have hc := mem_range.1 hc
      by_cases h1 : c < first p
      · rw [L_before A first (by omega) h1, zero_mul]
      · by_cases h2 : c < first k
        · rw [L_before A first hc h2, mul_zero]
        · exact absurd (mem_Ico.2 ⟨by omega, hc⟩) h'
    have : √(rest A first k) ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    rw [L_below A first h hf, e, L_root]; field_simp; ring
  · rw [hA k (by omega), L_before A first h (by omega), zero_mul, sum_eq_zero fun c hc => by rw [L_before A first (by have := mem_range.1 hc; omega)
      (by have := mem_range.1 hc; omega), zero_mul], zero_add]

/-- The rows times themselves turned over, as far as the roots before row `p` are good. -/
lemma square_upto {p : ℕ} (sym : ∀ i ≤ p, ∀ j ≤ p, A i j = A j i) (hA : ∀ i ≤ p, ∀ k < first i, A i k = 0) (hr : ∀ c < p, 0 < rest A first c) {i j : ℕ} (hi : i ≤ p) (hj : j ≤ p) :
    A i j = ∑ c ∈ range p, T A first i c * T A first j c + if i = p ∧ j = p then rest A first p else 0 := by
  -- it is enough to look below the diagonal and on it
  have main : ∀ {i j : ℕ}, i ≤ p → j ≤ i → A i j = ∑ c ∈ range p, T A first i c * T A first j c + if i = p ∧ j = p then rest A first p else 0 := by
    intro i j hi hji
    by_cases hjp : j = p
    · have : i = p := by omega
      subst this; subst hjp
      rw [rest_eq (A := A) (first := first) j, ite_eq_left ⟨rfl, rfl⟩]
      congr 1
      exact sum_congr rfl fun c hc => by rw [T, ite_eq_right (mem_range.1 hc).ne]
    · have hjp : j < p := by omega
      rw [ite_eq_right (by omega), add_zero, ← sum_subset (range_subset_range.2 (by omega : j + 1 ≤ p)) fun c _ hc => by
        rw [T, T, ite_eq_right (c := c = j) (by have := mt mem_range.2 hc; omega), L_above A first (p := j) (by have := mt mem_range.2 hc; omega), mul_zero],
        sum_range_succ]
      have e : ∑ c ∈ range j, T A first i c * T A first j c = ∑ c ∈ range j, L A first i c * L A first j c :=
        sum_congr rfl fun c hc => by have := mem_range.1 hc; rw [T, T, ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [e, T, T, ite_eq_left (rfl : j = j)]
      rcases hji.eq_or_lt with rfl | h
      · rw [ite_eq_left rfl, Real.mul_self_sqrt (hr j hjp).le, ← rest_eq]
      · rw [ite_eq_right h.ne, ← below_eq h (hA i hi) (hr j hjp)]
  rcases le_total j i with h | h
  · exact main hi h
  · rw [sym i hi j hj, main hj h]
    simp only [mul_comm, and_comm]

lemma backward_eq {k : ℕ} (hr : ∀ c < k, 0 < rest A first c) (x : ℕ → ℝ) : (∀ j ≥ k, backward A first k x j = x j) ∧
    ∀ j < k, √(rest A first j) * backward A first k x j + ∑ i ∈ Ico (j + 1) k, L A first i j * backward A first k x i = x j := by
  induction k generalizing x with
  | zero => exact ⟨fun j _ => rfl, fun j hj => by omega⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (fun c hc => hr c (by omega))
      fun j => if j = k then x k * L A first k k else if first k ≤ j ∧ j < k then x j - L A first k j * (x k * L A first k k) else x j
    have hk : backward A first (k + 1) x k = x k * L A first k k := by rw [backward, a k le_rfl, ite_eq_left rfl]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [backward, a j (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · rw [sum_Ico_succ_top (by omega), hk, ← add_assoc]
        have := b j h
        rw [ite_eq_right h.ne] at this
        rw [backward, this]
        split_ifs with h2
        · ring
        · rw [L_before A first h (by omega)]; ring
      · have : √(rest A first j) ≠ 0 := (Real.sqrt_pos.2 (hr j (by omega))).ne'
        rw [hk, L_root, Ico_self, sum_empty]; field_simp; ring

/-- `x·Ax` for the first `n` places. -/
def pointForm (A : ℕ → ℕ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range n, ∑ j ∈ range n, x i * A i j * x j

/-- A column of the rows times `x`. -/
lemma column {p c : ℕ} (hc : c < p) (x : ℕ → ℝ) : ∑ i ∈ range p, T A first i c * x i = √(rest A first c) * x c + ∑ i ∈ Ico (c + 1) p, L A first i c * x i := by
  rw [← sum_range_add_sum_Ico _ hc.le, sum_eq_zero fun i hi => ?_, zero_add, sum_eq_sum_Ico_succ_bot hc, T, ite_eq_left rfl]
  · congr 1
    exact sum_congr rfl fun i hi => by have := mem_Ico.1 hi; rw [T, ite_eq_right (by omega)]
  · have := mem_range.1 hi
    rw [T, ite_eq_right (by omega), L_above A first this, zero_mul]

variable {n : ℕ} (sym : ∀ i < n, ∀ j < n, A i j = A j i) (hA : ∀ i < n, ∀ k < first i, A i k = 0) (pos : ∀ x : ℕ → ℝ, (∃ i < n, x i ≠ 0) → 0 < pointForm A n x)
include sym hA pos

/-- **No root is taken of 0 or of anything below**, if the matrix is positive. -/
theorem root_positive {p : ℕ} (hp : p < n) : 0 < rest A first p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    have hr : ∀ c < p, 0 < rest A first c := fun c hc => ih c hc (by omega)
    obtain ⟨e1, e2⟩ := backward_eq hr fun j => if j = p then 1 else if j < p then -L A first p j else 0
    set x := backward A first p fun j => if j = p then 1 else if j < p then -L A first p j else 0
    have xp : x p = 1 := by rw [e1 p le_rfl, ite_eq_left rfl]
    have x0 : ∀ j, p < j → x j = 0 := fun j hj => by rw [e1 j hj.le, ite_eq_right hj.ne', ite_eq_right (by omega)]
    have f := pos x ⟨p, hp, by rw [xp]; exact one_ne_zero⟩
    have cut : pointForm A n x = ∑ i ∈ range (p + 1), ∑ j ∈ range (p + 1), x i * A i j * x j := by
      rw [pointForm]
      refine (sum_subset (range_subset_range.2 hp) fun i _ hi => sum_eq_zero fun j _ => ?_).symm.trans (sum_congr rfl fun i _ => (sum_subset
          (range_subset_range.2 hp) fun j _ hj => ?_).symm)
      · rw [x0 i (by have := mt mem_range.2 hi; omega)]; ring
      · rw [x0 j (by have := mt mem_range.2 hj; omega)]; ring
    have zero : ∀ c < p, ∑ i ∈ range (p + 1), T A first i c * x i = 0 := fun c hc => by
      have := e2 c hc
      rw [ite_eq_right hc.ne, ite_eq_left hc] at this
      rw [column (by omega), sum_Ico_succ_top (by omega), xp]; linear_combination this
    have whole : ∑ i ∈ range (p + 1), ∑ j ∈ range (p + 1), x i * A i j * x j
        = ∑ c ∈ range p, (∑ i ∈ range (p + 1), T A first i c * x i) * (∑ j ∈ range (p + 1), T A first j c * x j) + rest A first p := by
      have e : ∀ i ∈ range (p + 1), ∀ j ∈ range (p + 1), x i * A i j * x j
          = ∑ c ∈ range p, T A first i c * x i * (T A first j c * x j) + if i = p then if j = p then rest A first p else 0 else 0 := fun i hi j hj => by
        have hi := mem_range.1 hi; have hj := mem_range.1 hj
        rw [square_upto (p := p) (first := first) (fun i hi j hj => sym i (by omega) j (by omega)) (fun i hi => hA i (by omega)) hr (by omega : i ≤ p) (by omega
            : j ≤ p), mul_add, add_mul, mul_sum, sum_mul]
        congr 1
        · exact sum_congr rfl fun c _ => by ring
        · by_cases h1 : i = p <;> by_cases h2 : j = p
          · subst h1; subst h2; simp [xp]
          · simp [h2]
          · simp [h1]
          · simp [h1]
      rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => e i hi j hj]
      simp only [sum_add_distrib, sum_mul_sum]
      congr 1
      · symm
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm
      · simp [sum_ite_irrel]
    rw [cut, whole, sum_eq_zero fun c hc => by rw [zero c (mem_range.1 hc), zero_mul], zero_add] at f
    exact f

/-- **The rows are a root of the matrix**: times themselves turned over they give it back, with every entry that the code never looks at among them. -/
theorem chol_square {i j : ℕ} (hi : i < n) (hj : j < n) : A i j = ∑ c ∈ range n, T A first i c * T A first j c := by
  have hr : ∀ c < n, 0 < rest A first c := fun c hc => root_positive sym hA pos hc
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [square_upto (p := m) (first := first) (fun i hi j hj => sym i (by omega) j (by omega)) (fun i hi => hA i (by omega)) (fun c hc => hr c (by omega)) (by omega
      : i ≤ m) (by omega : j ≤ m),
    sum_range_succ]
  congr 1
  split_ifs with h
  · rw [h.1, h.2, T, ite_eq_left rfl, Real.mul_self_sqrt (hr m (by omega)).le]
  · by_cases h1 : i = m
    · rw [T, T, ite_eq_right (c := m = j) (by omega), L_above A first (p := j) (by omega), mul_zero]
    · rw [T, ite_eq_right (by omega), L_above A first (by omega), zero_mul]

/-- **What the solver gives solves the equation**, for each of its four right-hand sides. -/
theorem factorise_solves (b : ℕ → ℝ) {i : ℕ} (hi : i < n) : ∑ j ∈ range n, A i j * solved A first n b j = b i := by
  have hr : ∀ c < n, 0 < rest A first c := fun c hc => root_positive sym hA pos hc
  obtain ⟨-, e⟩ := backward_eq hr (forward A first b)
  have h1 : ∀ c ∈ range n, ∑ j ∈ range n, T A first j c * solved A first n b j = forward A first b c := fun c hc => by
    rw [column (mem_range.1 hc)]; exact e c (mem_range.1 hc)
  have h2 : ∑ j ∈ range n, A i j * solved A first n b j = ∑ c ∈ range n, T A first i c * forward A first b c := by
    rw [sum_congr rfl fun j hj => by rw [chol_square sym hA pos hi (mem_range.1 hj), sum_mul], sum_comm]
    exact sum_congr rfl fun c hc => by rw [← h1 c hc, mul_sum]; exact sum_congr rfl fun j _ => by ring
  have : √(rest A first i) ≠ 0 := (Real.sqrt_pos.2 (hr i hi)).ne'
  rw [h2, ← sum_subset (range_subset_range.2 hi) fun c _ hc => by
    have : i < c := by have := mt mem_range.2 hc; omega
    rw [T, ite_eq_right this.ne', L_above A first this, zero_mul], sum_range_succ, forward_eq b i, T, ite_eq_left rfl, L_root]
  have e : ∑ c ∈ range i, T A first i c * forward A first b c = ∑ c ∈ range i, L A first i c * forward A first b c :=
    sum_congr rfl fun c hc => by rw [T, ite_eq_right (mem_range.1 hc).ne]
  rw [e]; field_simp; ring

end points

/-! ### On a piece of a box -/

section box
open Shapes

/-- `from[p]`: the place of the neighbour a row before, or else of the one a column before, or else the point's own. -/
def start (down left : ℕ → Option ℕ) (p : ℕ) : ℕ := (down p).getD ((left p).getD p)

/-- The matrix that `factorise` fills in for a piece, less `shift`: each row up to its diagonal, and the same turned over. -/
def filled (diagonal : ℕ → ℝ) (down left : ℕ → Option ℕ) (far near shift : ℝ) (p k : ℕ) : ℝ :=
  if p = k then diagonal p - shift
  else if left (max p k) = some (min p k) then -near else if down (max p k) = some (min p k) then -far else 0

/-- **No row has anything before the place `from` that the code starts it at**, since the neighbour a row before has the lower place of the two. -/
theorem nothing_before {diagonal : ℕ → ℝ} {down left : ℕ → Option ℕ} {far near shift : ℝ} {p k : ℕ} (hd : ∀ a, down p = some a → a < p) (hl : ∀ b, left p = some b → b < p)
    (order : ∀ a b, down p = some a → left p = some b → a ≤ b) (hk : k < start down left p) : filled diagonal down left far near shift p k = 0 := by
  have kp : k < p := by
    cases h1 : down p with
    | some a => have := hd a h1; rw [start, h1, Option.getD_some] at hk; omega
    | none => cases h2 : left p with
      | some b => have := hl b h2; rw [start, h1, h2, Option.getD_none, Option.getD_some] at hk; omega
      | none => rw [start, h1, h2, Option.getD_none, Option.getD_none] at hk; exact hk
  rw [filled, ite_eq_right (by omega), max_eq_left kp.le, min_eq_right kp.le, ite_eq_right, ite_eq_right]
  · intro h1; rw [start, h1, Option.getD_some] at hk; omega
  · intro h2
    cases h1 : down p with
    | some a => have := order a k h1 h2; rw [start, h1, Option.getD_some] at hk; omega
    | none => rw [start, h1, h2, Option.getD_none, Option.getD_some] at hk; omega

variable {nx ny n : ℕ} {V : ℕ → ℕ → ℝ} {region : Option (ℕ → ℕ → ℝ)} {tx ty shift : ℝ} {point : ℕ → ℕ × ℕ} {down left : ℕ → Option ℕ}

/-- **On a piece of a box the solver is right**, less any `shift` that is nowhere above `V` on the piece. The piece has `n` points, in the order of their rows and then of their columns, as
`pieces` sorts them, and `down` and `left` are the places of the neighbours that `inside` holds for. A piece that is taller than wide has rows and columns the other way round. -/
theorem box_solved (htx : 0 < tx) (hty : 0 < ty) (inside : ∀ p < n, Inside nx ny region (point p).1 (point p).2) (hV : ∀ p < n, shift ≤ V (point p).1 (point p).2)
    (sorted : ∀ p k, p < k → k < n → (point p).1 < (point k).1 ∨ (point p).1 = (point k).1 ∧ (point p).2 < (point k).2)
    (hd : ∀ p < n, ∀ k, down p = some k ↔ k < n ∧ (point k).1 + 1 = (point p).1 ∧ (point k).2 = (point p).2)
    (hl : ∀ p < n, ∀ k, left p = some k ↔ k < n ∧ (point k).1 = (point p).1 ∧ (point k).2 + 1 = (point p).2) (b : ℕ → ℝ) {p : ℕ} (hp : p < n) :
    ∑ k ∈ range n, entry (fun i j => diagonal nx ny V region tx ty i j - shift) tx ty (point p) (point k)
      * solved (filled (fun p => diagonal nx ny V region tx ty (point p).1 (point p).2) down left tx ty shift) (start down left) n b k = b p := by
  set d := fun i j => diagonal nx ny V region tx ty i j - shift
  set A := filled (fun p => diagonal nx ny V region tx ty (point p).1 (point p).2) down left tx ty shift with hA
  have inj : ∀ p < n, ∀ k < n, point p = point k → p = k := fun p hp k hk h => by
    rcases lt_trichotomy p k with h1 | h1 | h1
    · have := sorted p k h1 hk; rw [h] at this; omega
    · exact h1
    · have := sorted k p h1 hp; rw [h] at this; omega
  have sym : ∀ p k, A p k = A k p := fun p k => by
    rw [hA, filled, filled, max_comm, min_comm]
    by_cases h : p = k
    · rw [h]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  -- the matrix of the code is the one of the grid
  have low : ∀ p < n, ∀ k < p, entry d tx ty (point p) (point k) = A p k := fun p hp k hk => by
    have o := sorted k p hk hp
    rw [hA, filled, ite_eq_right hk.ne', max_eq_left hk.le, min_eq_right hk.le, entry, ite_eq_right (fun h => hk.ne (inj p hp k (by omega) h).symm), zero_sub]
    have e1 : left p = some k ↔ (point p).1 = (point k).1 ∧ ((point p).2 + 1 = (point k).2 ∨ (point k).2 + 1 = (point p).2) :=
      (hl p hp k).trans ⟨fun h => ⟨h.2.1.symm, Or.inr h.2.2⟩, fun h => ⟨by omega, h.1.symm, by omega⟩⟩
    have e2 : down p = some k ↔ ((point p).1 + 1 = (point k).1 ∨ (point k).1 + 1 = (point p).1) ∧ (point p).2 = (point k).2 :=
      (hd p hp k).trans ⟨fun h => ⟨Or.inr h.2.1, h.2.2.symm⟩, fun h => ⟨by omega, by omega, h.2.symm⟩⟩
    simp only [e1, e2]
    split_ifs <;> first | omega | ring
  have same : ∀ p < n, ∀ k < n, entry d tx ty (point p) (point k) = A p k := fun p hp k hk => by
    rcases lt_trichotomy k p with h | rfl | h
    · exact low p hp k h
    · rw [hA, filled, ite_eq_left rfl, entry, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
    · rw [entry_symmetric, low k hk p h, sym]
  rw [sum_congr rfl fun k hk => by rw [same p hp k (mem_range.1 hk)]]
  refine factorise_solves (fun i _ j _ => sym i j) (fun i hi k hk => nothing_before (fun a ha => ?_) (fun a ha => ?_) (fun a a' ha ha' => ?_) hk) (fun x hx => ?_) b hp
  · have h := (hd i hi a).1 ha
    by_contra h'; rcases (not_lt.1 h').eq_or_lt with rfl | h'
    · omega
    · have := sorted i a h' h.1; omega
  · have h := (hl i hi a).1 ha
    by_contra h'; rcases (not_lt.1 h').eq_or_lt with rfl | h'
    · omega
    · have := sorted i a h' h.1; omega
  · have h := (hd i hi a).1 ha
    have h2 := (hl i hi a').1 ha'
    by_contra h'
    have := sorted a' a (by omega) h.1; omega
  · -- a wave on the grid out of the numbers on the points
    let y : ℕ → ℕ → ℝ := fun i j => ∑ k ∈ range n, if point k = (i, j) then x k else 0
    have at_ : ∀ k < n, y (point k).1 (point k).2 = x k := fun k hk => by
      change ∑ q ∈ range n, (if point q = point k then x q else 0) = x k
      rw [sum_eq_single k (fun q hq h => ite_eq_right fun h' => h (inj q (mem_range.1 hq) k hk h')) (fun h => absurd (mem_range.2 hk) h), ite_eq_left rfl]
    have none : ∀ i j, (∀ k < n, point k ≠ (i, j)) → y i j = 0 := fun i j h => sum_eq_zero fun k hk => ite_eq_right (h k (mem_range.1 hk))
    have total : ∀ (g : ℕ × ℕ → ℝ), (∀ p : ℕ × ℕ, (∀ k < n, point k ≠ p) → g p = 0) → ∑ i ∈ range nx, ∑ j ∈ range ny, g (i, j) = ∑ k ∈ range n, g (point k) := fun g hg => by
      rw [← sum_product (f := g), ← sum_image (g := point) (f := g) (s := range n) fun a ha b hb h => inj a (mem_range.1 ha) b (mem_range.1 hb) h]
      symm
      refine sum_subset (fun q hq => ?_) fun q _ hq => hg q fun k hk h => hq (mem_image.2 ⟨k, mem_range.2 hk, h⟩)
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
      have := inside a (mem_range.1 ha)
      exact mem_product.2 ⟨mem_range.2 this.2.2.2.1, mem_range.2 this.2.2.2.2⟩
    have e : form nx ny d tx ty y = pointForm A n x := by
      rw [form, total (fun p => ∑ i' ∈ range nx, ∑ j' ∈ range ny, y p.1 p.2 * entry d tx ty p (i', j') * y i' j') fun p h => by
        rw [none p.1 p.2 h]; simp, pointForm]
      refine sum_congr rfl fun i hi => ?_
      rw [total (fun p => y (point i).1 (point i).2 * entry d tx ty (point i) p * y p.1 p.2) fun p h => by rw [none p.1 p.2 h, mul_zero]]
      exact sum_congr rfl fun j hj => by rw [at_ i (mem_range.1 hi), at_ j (mem_range.1 hj), same i (mem_range.1 hi) j (mem_range.1 hj)]
    obtain ⟨i, hi, hx⟩ := hx
    rw [← e]
    refine above_shift htx hty (a := (point i).1) (b := (point i).2) (fun a c h => none a c fun k hk h' => h ?_) (fun a c h => ?_) (by rw [at_ i hi]; exact hx)
    · have := inside k hk; rwa [h'] at this
    · by_contra h2
      refine h (none a c fun k hk h' => h2 ?_)
      have := hV k hk; rwa [h'] at this

end box
end QMKitChecks.Elimination
