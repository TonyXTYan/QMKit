/-
The quantum Galton board: `walk`, `bins` and `binomial` in `demos/galton.js`.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A walk down the pegs

A way between two pegs is a pair: the peg (or bin) at which it arrives, and whether it goes right. The lab numbers it `2j` or `2j + 1`. Each peg lets a wave go on
with `on = √T` and turns it back with `i·back = i√(1 − T)`. Something notes at each row, with the chance `1 − kept`, which way the ball went.

* `ways_add` : a board that nobody watches adds up all its ways, each with one `on` for every peg that lets it pass and one `i·back` for every one that turns it.
* `pure_chances` : the chances are then the squares of these sums, whatever phases the board picks up from its pegs.
* `whole`, `unseen` : the chances of all bins always add up to 1, and the part that nobody noted has the weight `keptⁿ`.
* `watched_bins` : a board of half mirrors that is always watched is an ordinary one **from its second peg on**. At the first the two ways in still meet as waves.
* `bell`, `bell_only`, `first_peg` : so the bell curve comes out if the ball comes in from one side, or from both with the phase 0 or a half turn, and not otherwise:
  with the phase φ the first peg sends `(1 − sin φ)/2` to the left.
* `binomial_eq`, `binomial_spread` : the curve of `binomial` is `n` choose `k` over `2ⁿ`, and its variance is `n/4`.
-/

namespace QMKitChecks.Galton

open Finset ComplexConjugate

/-- The peg or bin that a way leads to, and whether it goes right. -/
abbrev Way := ℕ × Bool

/-- One row of pegs on amplitudes: `split` with `sign = 1`. -/
noncomputable def peg (on back : ℝ) (ψ : Way → ℂ) : Way → ℂ
  | (j, false) => on * ψ (j, false) + Complex.I * back * ψ (j, true)
  | (0, true) => 0
  | (j + 1, true) => on * ψ (j, true) + Complex.I * back * ψ (j, false)

/-- `U ρ U†`: the pegs on the columns, and then with the conjugate on the rows. -/
noncomputable def both (on back : ℝ) (ρ : Way → Way → ℂ) (x y : Way) : ℂ :=
  conj (peg on back (fun y => conj (peg on back (fun x => ρ x y) x)) y)

/-- One row of the board: the pegs, what is noted, and the phases of a rough board. -/
noncomputable def row (on back kept : ℝ) (f : Way → ℝ) (ρ : Way → Way → ℂ) (x y : Way) : ℂ :=
  Complex.exp (Complex.I * f x) * ((if x = y then 1 else (kept : ℂ)) * both on back ρ x y) * conj (Complex.exp (Complex.I * f y))

/-- The same for the part that nobody noted. -/
noncomputable def rowUnseen (on back kept : ℝ) (f : Way → ℝ) (a : Way → ℂ) (x : Way) : ℂ :=
  Complex.exp (Complex.I * f x) * ((√kept : ℝ) * peg on back a x)

/-- The two ways in, at the first peg. -/
def start (l r : ℂ) : Way → ℂ
  | (0, false) => l
  | (0, true) => r
  | _ => 0

/-- `walk`: the density matrix after some rows. -/
noncomputable def walk (on back kept : ℝ) (f : ℕ → Way → ℝ) (l r : ℂ) : ℕ → Way → Way → ℂ
  | 0 => fun x y => start l r x * conj (start l r y)
  | n + 1 => row on back kept (f n) (walk on back kept f l r n)

/-- `walk`: the amplitudes `a` after some rows. -/
noncomputable def seen (on back kept : ℝ) (f : ℕ → Way → ℝ) (l r : ℂ) : ℕ → Way → ℂ
  | 0 => start l r
  | n + 1 => rowUnseen on back kept (f n) (seen on back kept f l r n)

/-- `bins`. -/
noncomputable def bins (ρ : Way → Way → ℂ) (j : ℕ) : ℝ := (ρ (j, false) (j, false)).re + (ρ (j, true) (j, true)).re

variable {on back kept : ℝ} {f : ℕ → Way → ℝ} {l r : ℂ}

theorem own_conj (z : ℂ) : z * conj z = (‖z‖ : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem both_pure (a : Way → ℂ) (x y : Way) : both on back (fun x y => a x * conj (a y)) x y = peg on back a x * conj (peg on back a y) := by
  obtain ⟨j, s⟩ := x; obtain ⟨k, t⟩ := y
  cases s <;> cases t <;> cases j <;> cases k <;> simp [both, peg] <;> ring

/-- **A board that nobody watches has the chances of its amplitudes**, with any phases on the way. -/
theorem pure_chances (n : ℕ) (x y : Way) : walk on back 1 f l r n x y = seen on back 1 f l r n x * conj (seen on back 1 f l r n y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have e : walk on back 1 f l r n = fun x y => seen on back 1 f l r n x * conj (seen on back 1 f l r n y) := funext₂ ih
    simp only [walk, row, e, both_pure, seen, rowUnseen, Real.sqrt_one, Complex.ofReal_one, ite_self, one_mul, map_mul]
    ring

/-! ### The ways one by one -/

/-- What a ball picks up that goes the ways of a list, the last one first, and came in to the right or not. -/
noncomputable def picks (on back : ℝ) (first : Bool) : List Bool → ℂ
  | [] => 1
  | last :: rest => (if last = rest.headD first then (on : ℂ) else Complex.I * back) * picks on back first rest

/-- All the ways down `n` pegs that end going right or not with `j` steps to the right, each with what it picks up. -/
noncomputable def ways (on back : ℝ) (first : Bool) (n : ℕ) (x : Way) : ℂ :=
  ∑ w : Fin n → Bool, if (List.ofFn w).headD first = x.2 ∧ (List.ofFn w).count true = x.1 then picks on back first (List.ofFn w) else 0

theorem ways_succ (first : Bool) (n : ℕ) (x : Way) : ways on back first (n + 1) x = peg on back (ways on back first n) x := by
  rw [ways, ← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.headD_cons, picks]
  obtain ⟨j, s⟩ := x
  cases s with
  | false =>
    simp only [reduceCtorEq, false_and, ite_false, sum_const_zero, zero_add, peg, ways, mul_sum, true_and, ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hc : (List.ofFn w).count true = j <;> cases (List.ofFn w).headD first <;> simp [hc]
  | true =>
    cases j with
    | zero => simp [peg]
    | succ j =>
      simp only [reduceCtorEq, false_and, ite_false, sum_const_zero, add_zero, peg, ways, mul_sum, true_and, ← sum_add_distrib]
      refine sum_congr rfl fun w _ => ?_
      by_cases hc : (List.ofFn w).count true = j <;> cases (List.ofFn w).headD first <;> simp [hc]

theorem peg_add (ψ φ : Way → ℂ) (x : Way) (p q : ℂ) :
    peg on back (fun x => p * ψ x + q * φ x) x = p * peg on back ψ x + q * peg on back φ x := by
  obtain ⟨j, s⟩ := x; cases s <;> cases j <;> simp [peg] <;> ring

/-- **A board that nobody watches adds up all its ways**: those of the wave that came in going left, and those of the one that came in going right. -/
theorem ways_add (n : ℕ) (x : Way) : seen on back 1 (fun _ _ => 0) l r n x = l * ways on back false n x + r * ways on back true n x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨j, s⟩ := x
    cases s <;> cases j <;> simp [seen, start, ways, picks]
  | succ n ih =>
    have e : seen on back 1 (fun _ _ => 0) l r n = fun x => l * ways on back false n x + r * ways on back true n x := funext ih
    simp [seen, rowUnseen, e, peg_add, ways_succ]

/-! ### What adds up -/

/-- The chances of the first `n` pegs. -/
noncomputable def total (ρ : Way → Way → ℂ) (n : ℕ) : ℂ := ∑ j ∈ range n, (ρ (j, false) (j, false) + ρ (j, true) (j, true))

theorem row_diagonal (g : Way → ℝ) (ρ : Way → Way → ℂ) (x : Way) : row on back kept g ρ x x = both on back ρ x x := by
  have h : Complex.exp (Complex.I * g x) * conj (Complex.exp (Complex.I * g x)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]; simp
  rw [row, ite_eq_left rfl, one_mul]
  linear_combination both on back ρ x x * h

theorem both_total (h : on ^ 2 + back ^ 2 = 1) (ρ : Way → Way → ℂ) (n : ℕ) (hl : ρ (n, false) (n, false) = 0) (hr : ρ (n, true) (n, true) = 0)
    (hlr : ρ (n, false) (n, true) = 0) (hrl : ρ (n, true) (n, false) = 0) : total (both on back ρ) (n + 1) = total ρ n := by
  have hc : (on : ℂ) ^ 2 + (back : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hI := Complex.I_sq
  rw [total, sum_add_distrib, sum_range_succ, sum_range_succ']
  simp only [both, peg, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I, map_neg, map_zero, hl, hr, hlr, hrl, mul_zero, add_zero]
  rw [← sum_add_distrib, total]
  refine sum_congr rfl fun j _ => ?_
  linear_combination (ρ (j, false) (j, false) + ρ (j, true) (j, true)) * hc - (back : ℂ) ^ 2 * (ρ (j, false) (j, false) + ρ (j, true) (j, true)) * hI

theorem walk_ends (n : ℕ) (x y : Way) (h : n < x.1 ∨ n < y.1) : walk on back kept f l r n x y = 0 := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨j, s⟩ := x; obtain ⟨k, t⟩ := y
    cases j <;> cases k <;> simp_all [walk, start]
  | succ n ih =>
    have e (x y : Way) (h : n + 1 < x.1 ∨ n + 1 < y.1) : both on back (walk on back kept f l r n) x y = 0 := by
      obtain ⟨j, s⟩ := x; obtain ⟨k, t⟩ := y
      cases s <;> cases t <;> cases j <;> cases k <;> simp only [both, peg, map_zero, mul_zero, add_zero, map_add, map_mul] <;>
        simp only [] at h <;> (repeat rw [ih _ _ (by simp only []; omega)]) <;> simp
    rw [walk, row, e x y h]
    ring

/-- **The chances of all ways add up to what came in**, however often the ball is watched. -/
theorem whole (h : on ^ 2 + back ^ 2 = 1) (n : ℕ) : total (walk on back kept f l r n) (n + 1) = (‖l‖ ^ 2 + ‖r‖ ^ 2 : ℝ) := by
  induction n with
  | zero => simp [total, walk, start, own_conj]
  | succ n ih =>
    rw [← ih, ← both_total h (walk on back kept f l r n) (n + 1)]
    · exact sum_congr rfl fun j _ => by rw [walk, row_diagonal, row_diagonal]
    all_goals exact walk_ends _ _ _ (by simp)

theorem total_scaled (k : ℂ) (ρ : Way → Way → ℂ) (n : ℕ) : total (fun x y => k * ρ x y) n = k * total ρ n := by
  rw [total, total, mul_sum]; exact sum_congr rfl fun _ _ => by ring

/-- **The part that nobody ever noted has the weight `keptⁿ`** after `n` rows. -/
theorem unseen (h : on ^ 2 + back ^ 2 = 1) (hk : 0 ≤ kept) (n : ℕ) :
    ∑ j ∈ range (n + 1), (‖seen on back kept f l r n (j, false)‖ ^ 2 + ‖seen on back kept f l r n (j, true)‖ ^ 2) = kept ^ n * (‖l‖ ^ 2 + ‖r‖ ^ 2) := by
  have ends (n : ℕ) (x : Way) (hx : n < x.1) : seen on back kept f l r n x = 0 := by
    induction n generalizing x with
    | zero => obtain ⟨j, s⟩ := x; cases j <;> simp_all [seen, start]
    | succ n ih =>
      obtain ⟨j, s⟩ := x
      cases s <;> cases j <;> simp only [seen, rowUnseen, peg] <;> simp only [] at hx <;> (repeat rw [ih _ (by simp only []; omega)]) <;> simp
  have key (n : ℕ) : total (fun x y => seen on back kept f l r n x * conj (seen on back kept f l r n y)) (n + 1) =
      (kept : ℂ) ^ n * (‖l‖ ^ 2 + ‖r‖ ^ 2 : ℝ) := by
    induction n with
    | zero => simp [total, seen, start, own_conj]
    | succ n ih =>
      have hs : ((√kept : ℝ) : ℂ) * (√kept : ℝ) = kept := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hk]
      have e : total (fun x y => seen on back kept f l r (n + 1) x * conj (seen on back kept f l r (n + 1) y)) (n + 1 + 1) =
          total (fun x y => (kept : ℂ) * both on back (fun x y => seen on back kept f l r n x * conj (seen on back kept f l r n y)) x y) (n + 1 + 1) := by
        have one (x : Way) : seen on back kept f l r (n + 1) x * conj (seen on back kept f l r (n + 1) x) =
            kept * both on back (fun x y => seen on back kept f l r n x * conj (seen on back kept f l r n y)) x x := by
          have hx : Complex.exp (Complex.I * f n x) * conj (Complex.exp (Complex.I * f n x)) = 1 := by
            rw [← Complex.exp_conj, ← Complex.exp_add]; simp
          rw [both_pure, seen, rowUnseen, map_mul, map_mul, Complex.conj_ofReal]
          linear_combination (√kept : ℝ) * (√kept : ℝ) * (peg on back (seen on back kept f l r n) x * conj (peg on back (seen on back kept f l r n) x)) * hx +
            (peg on back (seen on back kept f l r n) x * conj (peg on back (seen on back kept f l r n) x)) * hs
        exact sum_congr rfl fun j _ => by simp only [one]
      rw [e, total_scaled, both_total h _ (n + 1), ih, pow_succ]
      · ring
      all_goals simp [ends n (n + 1, false) (Nat.lt_succ_self n), ends n (n + 1, true) (Nat.lt_succ_self n)]
  have := key n
  simp only [total, own_conj] at this
  exact_mod_cast this

/-! ### Always watched -/

/-- `binomial(n)`, 0 past its ends. -/
noncomputable def binomial : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n + 1, 0 => binomial n 0 / 2
  | n + 1, k + 1 => (binomial n k + binomial n (k + 1)) / 2

/-- **It is `n` choose `k` over `2ⁿ`.** -/
theorem binomial_eq (n k : ℕ) : binomial n k = n.choose k / 2 ^ n := by
  induction n generalizing k with
  | zero => cases k <;> simp [binomial]
  | succ n ih => cases k <;> simp [binomial, ih, Nat.choose_succ_succ, pow_succ] <;> ring

/-- The binomial moved on by a share of a whole peg: `left` of the balls start at the first peg of the second row, `right` at its second. -/
noncomputable def parted (left right : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => left * binomial n 0
  | k + 1 => left * binomial n (k + 1) + right * binomial n k

theorem watched_row (ρ : Way → Way → ℂ) (h : ∀ j, ρ (j, false) (j, true) = 0 ∧ ρ (j, true) (j, false) = 0) (g : Way → ℝ) (j : ℕ) :
    let ρ' := row √(1 / 2) √(1 / 2) 0 g ρ
    (ρ' (j, false) (j, false)).re = bins ρ j / 2 ∧ (ρ' (j + 1, true) (j + 1, true)).re = bins ρ j / 2 ∧ ρ' (0, true) (0, true) = 0 ∧
      ∀ j, ρ' (j, false) (j, true) = 0 ∧ ρ' (j, true) (j, false) = 0 := by
  have hs : ((√(1 / 2) : ℝ) : ℂ) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  have hI := Complex.I_sq
  have e : both √(1 / 2) √(1 / 2) ρ (j, false) (j, false) = ((1 / 2 : ℝ) : ℂ) * (ρ (j, false) (j, false) + ρ (j, true) (j, true)) ∧
      both √(1 / 2) √(1 / 2) ρ (j + 1, true) (j + 1, true) = ((1 / 2 : ℝ) : ℂ) * (ρ (j, false) (j, false) + ρ (j, true) (j, true)) := by
    obtain ⟨h1, h2⟩ := h j
    constructor <;> simp only [both, peg, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I, map_neg, h1, h2, mul_zero, add_zero, zero_add]
    · linear_combination (ρ (j, false) (j, false) - Complex.I ^ 2 * ρ (j, true) (j, true)) * hs - ((1 / 2 : ℝ) : ℂ) * ρ (j, true) (j, true) * hI
    · linear_combination (ρ (j, true) (j, true) - Complex.I ^ 2 * ρ (j, false) (j, false)) * hs - ((1 / 2 : ℝ) : ℂ) * ρ (j, false) (j, false) * hI
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · rw [row_diagonal, e.1, Complex.re_ofReal_mul, Complex.add_re, bins]; ring
  · rw [row_diagonal, e.2, Complex.re_ofReal_mul, Complex.add_re, bins]; ring
  · rw [row_diagonal]; simp [both, peg]
  · constructor <;> simp [row]

/-- **Always watched, a board of half mirrors is an ordinary one from its second peg on**: after the first row the ball goes either way at each peg, half and half. What
the first peg did with the two ways in stays. -/
theorem watched_bins (n k : ℕ) :
    bins (walk √(1 / 2) √(1 / 2) 0 f l r (n + 1)) k = parted (‖l + Complex.I * r‖ ^ 2 / 2) (‖r + Complex.I * l‖ ^ 2 / 2) n k := by
  have none (n j : ℕ) : walk √(1 / 2) √(1 / 2) 0 f l r (n + 1) (j, false) (j, true) = 0 ∧ walk √(1 / 2) √(1 / 2) 0 f l r (n + 1) (j, true) (j, false) = 0 := by
    constructor <;> simp [walk, row]
  induction n generalizing k with
  | zero =>
    have hs : ‖((√(1 / 2) : ℝ) : ℂ)‖ ^ 2 = 1 / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
    have e (x : Way) : (walk √(1 / 2) √(1 / 2) 0 f l r 1 x x).re = ‖peg √(1 / 2) √(1 / 2) (start l r) x‖ ^ 2 := by
      rw [walk, row_diagonal]
      show (both _ _ (fun x y => start l r x * conj (start l r y)) x x).re = _
      rw [both_pure, own_conj, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hl : (√(1 / 2) : ℝ) * l + Complex.I * (√(1 / 2) : ℝ) * r = (√(1 / 2) : ℝ) * (l + Complex.I * r) := by ring
    have hr : (√(1 / 2) : ℝ) * r + Complex.I * (√(1 / 2) : ℝ) * l = (√(1 / 2) : ℝ) * (r + Complex.I * l) := by ring
    rw [bins, zero_add, e, e]
    rcases k with _ | _ | k
    · simp only [peg, start, hl, Complex.norm_mul, mul_pow, hs, parted, binomial]; simp; ring
    · simp only [peg, start, hr, Complex.norm_mul, mul_pow, hs, parted, binomial]; simp; ring
    · simp [peg, start, parted, binomial]
  | succ n ih =>
    have hw := watched_row (walk √(1 / 2) √(1 / 2) 0 f l r (n + 1)) (none n) (f (n + 1))
    rw [bins, walk]
    rcases k with _ | k
    · rw [(hw 0).1, (hw 0).2.2.1, ih]; simp [parted, binomial]; ring
    · rw [(hw (k + 1)).1, (hw k).2.1, ih, ih]
      cases k <;> simp only [parted, binomial] <;> ring

/-- **The first peg**: a ball that comes in from both sides alike, with the phase `φ` between them, goes left with the chance `(1 − sin φ)/2`. -/
theorem first_peg (φ : ℝ) : ‖((√(1 / 2) : ℝ) : ℂ) + Complex.I * ((√(1 / 2) : ℝ) * Complex.exp (Complex.I * φ))‖ ^ 2 / 2 = (1 - Real.sin φ) / 2 ∧
    ‖(√(1 / 2) : ℝ) * Complex.exp (Complex.I * φ) + Complex.I * ((√(1 / 2) : ℝ) : ℂ)‖ ^ 2 / 2 = (1 + Real.sin φ) / 2 := by
  have hs : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have h1 := Real.sin_sq_add_cos_sq φ
  generalize √(1 / 2 : ℝ) = q at *
  constructor <;> rw [← Complex.normSq_eq_norm_sq, mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I, Complex.normSq_apply] <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · linear_combination 2 * (1 - Real.sin φ) * hs + q ^ 2 * h1
  · linear_combination 2 * (1 + Real.sin φ) * hs + q ^ 2 * h1

theorem parted_even (n k : ℕ) : parted (1 / 2) (1 / 2) n k = binomial (n + 1) k := by cases k <;> simp only [parted, binomial] <;> ring

/-- **The bell curve comes out of an always watched board of half mirrors** if the first peg parts the ball evenly, which it does for a ball from one side. -/
theorem bell (n k : ℕ) (hl : ‖l + Complex.I * r‖ ^ 2 = 1) (hr : ‖r + Complex.I * l‖ ^ 2 = 1) :
    bins (walk √(1 / 2) √(1 / 2) 0 f l r (n + 1)) k = binomial (n + 1) k := by
  rw [watched_bins, hl, hr, parted_even]

/-- **From both sides it does for no other phases than 0 and a half turn**: already the outermost bin says so. -/
theorem bell_only (n : ℕ) (φ : ℝ) :
    bins (walk √(1 / 2) √(1 / 2) 0 f (√(1 / 2) : ℝ) ((√(1 / 2) : ℝ) * Complex.exp (Complex.I * φ)) (n + 1)) 0 = (1 - Real.sin φ) * binomial (n + 1) 0 := by
  rw [watched_bins, (first_peg φ).1, (first_peg φ).2]
  simp only [parted, binomial]; ring

/-- The sum of the binomial, its mean and its mean square: the bell curve is `√n/2` bins wide. -/
theorem binomial_spread (n : ℕ) : ∑ k ∈ range (n + 1), binomial n k = 1 ∧ ∑ k ∈ range (n + 1), binomial n k * (k : ℝ) = (n : ℝ) / 2 ∧
    ∑ k ∈ range (n + 1), binomial n k * ((k : ℝ) - n / 2) ^ 2 = (n : ℝ) / 4 := by
  have out (n : ℕ) : binomial n (n + 1) = 0 := by rw [binomial_eq, Nat.choose_succ_self]; simp
  have go (g : ℕ → ℝ) (n : ℕ) : ∑ k ∈ range (n + 1 + 1), binomial (n + 1) k * g k =
      (∑ k ∈ range (n + 1), binomial n k * g k + ∑ k ∈ range (n + 1), binomial n k * g (k + 1)) / 2 := by
    have h : ∑ k ∈ range (n + 1), binomial n k * g k = ∑ k ∈ range (n + 1), binomial n (k + 1) * g (k + 1) + binomial n 0 * g 0 := by
      rw [← sum_range_succ' (fun k => binomial n k * g k), sum_range_succ _ (n + 1), out]; ring
    rw [sum_range_succ', h]
    have e (k : ℕ) : binomial (n + 1) (k + 1) * g (k + 1) = 1 / 2 * (binomial n k * g (k + 1)) + 1 / 2 * (binomial n (k + 1) * g (k + 1)) := by
      rw [binomial]; ring
    simp only [e]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, binomial]
    ring
  have all (n : ℕ) : ∑ k ∈ range (n + 1), binomial n k = 1 ∧ ∑ k ∈ range (n + 1), binomial n k * (k : ℝ) = (n : ℝ) / 2 ∧
      ∑ k ∈ range (n + 1), binomial n k * (k : ℝ) ^ 2 = (n : ℝ) / 4 + (n : ℝ) ^ 2 / 4 := by
    induction n with
    | zero => simp [binomial]
    | succ n ih =>
      obtain ⟨h0, h1, h2⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · have := go (fun _ => 1) n
        simp only [mul_one, h0] at this
        rw [this]; norm_num
      · rw [go (fun k => (k : ℝ))]
        simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, sum_add_distrib, h0, h1]; ring
      · rw [go (fun k => (k : ℝ) ^ 2)]
        simp only [Nat.cast_add, Nat.cast_one, add_sq, mul_add, mul_one, one_pow, sum_add_distrib, h0, h2,
          show ∀ k : ℕ, binomial n k * (2 * (k : ℝ)) = 2 * (binomial n k * (k : ℝ)) by intro; ring, ← mul_sum, h1]; ring
  obtain ⟨h0, h1, h2⟩ := all n
  refine ⟨h0, h1, ?_⟩
  have e (k : ℕ) : binomial n k * ((k : ℝ) - n / 2) ^ 2 = binomial n k * (k : ℝ) ^ 2 - n * (binomial n k * (k : ℝ)) + n ^ 2 / 4 * binomial n k := by ring
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h0, h1, h2]; ring

end QMKitChecks.Galton
