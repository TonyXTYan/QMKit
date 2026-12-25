/-
The states between hard walls of `demos/parts/billiard.js`: the rule that its walls are summed by, its waves, and how it reads off their wavenumbers.
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
/-!
# High states in a box

* `slope_eq`, `newton_step` : the recurrence of `gauss` gives the Legendre polynomial `P_n` and its slope, so each turn is Newton's step towards a zero of it.
* `gauss_exact` : with the `n` different zeros, the places and weights that `gauss` returns integrate every polynomial below the degree `2n` exactly from 0 to 1. The wall sums of the billiard and
  the integrals of the collapse lab rest on it.
* `wave_solves` : every plane wave that `near` adds up solves the Schrödinger equation of an empty box with the wavenumber `k`.
* `grows_right`, `change_right` : `grows` is the rate of a wave on the wall with `k`, and the matrix `D` is the rate of `F`.
* `off_right` : where what a sum has on the wall grows as the square of the way to its own wavenumber, `−2` over the rate is that way.
* `windows_cover` : the windows that `levels` goes through leave no `k` out.

Not here: that Newton's steps arrive at `n` different zeros from the starts of the code (they do in floating point for the numbers of points in use), how nearly the square law holds, the norm
by the wall (Rellich), that no state lies below the first window (Faber and Krahn), and the choice among states of two windows.
-/

open Finset Polynomial

namespace QMKitChecks.Billiard

/-! ### Gauss's rule -/

section legendre

/-- `p` in the inner loop of `gauss`, as a polynomial: `p ← ((2j − 1) x p − (j − 1) before)/j`, from 1. -/
noncomputable def P : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C (1 / (n + 2 : ℝ)) * (C (2 * n + 3 : ℝ) * X * P (n + 1) - C (n + 1 : ℝ) * P n)

lemma P_step (n : ℕ) : C (n + 2 : ℝ) * P (n + 2) = C (2 * n + 3 : ℝ) * X * P (n + 1) - C (n + 1 : ℝ) * P n := by
  have h : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [P, ← mul_assoc, ← C_mul, mul_one_div_cancel h, C_1, one_mul]

/-- The two rules for the slopes. -/
lemma slopes (n : ℕ) : derivative (P (n + 1)) = X * derivative (P n) + C (n + 1 : ℝ) * P n ∧ X * derivative (P (n + 1)) - derivative (P n) = C (n + 1 : ℝ) * P (n + 1) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    obtain ⟨a, b⟩ := ih
    have h : (C (n + 2 : ℝ) : ℝ[X]) ≠ 0 := C_ne_zero.2 (by positivity)
    have s := P_step n
    have d := congrArg derivative s
    simp only [derivative_sub, derivative_mul, derivative_C, derivative_X, zero_mul, zero_add, mul_one] at d
    simp only [C_add, C_mul, C_1, map_natCast, Nat.cast_add, Nat.cast_one, C_ofNat] at a b s d h ⊢
    have a' : derivative (P (n + 2)) = X * derivative (P (n + 1)) + ((n : ℝ[X]) + 1 + 1) * P (n + 1) := by
      refine mul_left_cancel₀ h ?_
      linear_combination d + ((n : ℝ[X]) + 1) * b
    refine ⟨a', ?_⟩
    linear_combination X * a' - s + X * b - a

/-- **The slope that the code works out** from the last two of the recurrence is that of `P_n`: `(x² − 1) P_n' = n (x P_n − P_{n−1})`. -/
theorem slope_eq (n : ℕ) : (X ^ 2 - 1) * derivative (P (n + 1)) = C (n + 1 : ℝ) * (X * P (n + 1) - P n) := by
  obtain ⟨a, b⟩ := slopes n
  linear_combination X * b - a

/-- `slope` in `gauss`, at `x`. -/
noncomputable def slope (n : ℕ) (x : ℝ) : ℝ := (n + 1 : ℝ) * (x * (P (n + 1)).eval x - (P n).eval x) / (x * x - 1)

/-- **Each turn is a step of Newton's**, with the true slope, wherever `x` is not at an end. It stands still only at a zero. -/
theorem newton_step (n : ℕ) {x : ℝ} (hx : x * x ≠ 1) : slope n x = (derivative (P (n + 1))).eval x := by
  have h := congrArg (eval x) (slope_eq n)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C] at h
  have : x * x - 1 ≠ 0 := sub_ne_zero.2 hx
  rw [slope, div_eq_iff this]; linear_combination (-1 : ℝ) * h

/-- At the ends it is 1 and ±1. -/
lemma ends (n : ℕ) : (P n).eval 1 = 1 ∧ (P n).eval (-1) = (-1) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [P]
    | 1 => simp [P]
    | n + 2 =>
      obtain ⟨a, b⟩ := ih n (by omega); obtain ⟨a', b'⟩ := ih (n + 1) (by omega)
      have h : (n : ℝ) + 2 ≠ 0 := by positivity
      constructor
      · simp only [P, eval_mul, eval_sub, eval_C, eval_X, a, a']; field_simp; ring
      · simp only [P, eval_mul, eval_sub, eval_C, eval_X, b, b']; field_simp; ring

lemma ends_sq (n : ℕ) : (P n).eval 1 ^ 2 = 1 ∧ (P n).eval (-1) ^ 2 = 1 := by
  rw [(ends n).1, (ends n).2, ← pow_mul, mul_comm, pow_mul]; norm_num

lemma degree_C_mul_le' (c : ℝ) (p : ℝ[X]) : (C c * p).degree ≤ p.degree := by
  by_cases h : c = 0
  · simp [h]
  · rw [degree_C_mul h]

lemma P_degree (n : ℕ) : (P n).degree = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [P]
    | 1 => simp [P]
    | n + 2 =>
      have h : (1 / (n + 2 : ℝ)) ≠ 0 := by positivity
      have h3 : (2 * n + 3 : ℝ) ≠ 0 := by positivity
      have top : (C (2 * n + 3 : ℝ) * X * P (n + 1)).degree = ((n + 2 : ℕ) : WithBot ℕ) := by
        rw [degree_mul, degree_mul, degree_C h3, degree_X, ih (n + 1) (by omega), zero_add]; norm_cast; ring
      have low : (C (n + 1 : ℝ) * P n).degree < (C (2 * n + 3 : ℝ) * X * P (n + 1)).degree := by
        rw [top]
        refine (degree_C_mul_le' _ _).trans_lt ?_
        rw [ih n (by omega)]; exact_mod_cast (by omega : n < n + 2)
      rw [P, degree_C_mul h, degree_sub_eq_left_of_degree_lt low, top]

/-- The integral from −1 to 1. -/
noncomputable def whole (p : ℝ[X]) : ℝ := ∫ x in (-1 : ℝ)..1, p.eval x

lemma whole_add (p q : ℝ[X]) : whole (p + q) = whole p + whole q := by
  simp only [whole, eval_add]; exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)

lemma whole_C (c : ℝ) (p : ℝ[X]) : whole (C c * p) = c * whole p := by simp only [whole, eval_mul, eval_C]; exact intervalIntegral.integral_const_mul _ _

lemma whole_sub (p q : ℝ[X]) : whole (p - q) = whole p - whole q := by
  have : p - q = p + C (-1) * q := by simp [sub_eq_add_neg]
  rw [this, whole_add, whole_C]; ring

lemma whole_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) : whole (∑ i ∈ s, f i) = ∑ i ∈ s, whole (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [whole]
  | insert a s h ih => rw [sum_insert h, sum_insert h, whole_add, ih]

lemma whole_slope (p : ℝ[X]) : whole (derivative p) = p.eval 1 - p.eval (-1) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x) ((derivative p).continuous.intervalIntegrable _ _)

/-- `((1 − x²) P_n')' = −n(n + 1) P_n`. -/
lemma bend (n : ℕ) : derivative ((1 - X ^ 2) * derivative (P (n + 1))) = -(C ((n + 1) * (n + 2) : ℝ) * P (n + 1)) := by
  have a := (slopes n).1
  have h : (1 - X ^ 2) * derivative (P (n + 1)) = C (n + 1 : ℝ) * (P n - X * P (n + 1)) := by linear_combination (-1 : ℝ[X]) * slope_eq n
  rw [h, derivative_C_mul, derivative_sub, derivative_mul, derivative_X]
  have b := (slopes n).2
  simp only [C_add, C_mul, C_1, map_natCast, C_ofNat] at a b ⊢
  linear_combination (-((n : ℝ[X]) + 1)) * b

/-- `P_n` has nothing of any lower power in it. -/
lemma none_of_power (n : ℕ) {k : ℕ} (hk : k < n + 1) : whole (P (n + 1) * X ^ k) = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    -- the rate of `(1 − x²)(P' x^k − P (x^k)')` has the integral 0
    have z : whole (derivative ((1 - X ^ 2) * derivative (P (n + 1)) * X ^ k - (1 - X ^ 2) * derivative (X ^ k) * P (n + 1))) = 0 := by rw [whole_slope]; simp
    have low : whole (C (k * (k - 1) : ℝ) * (P (n + 1) * X ^ (k - 2))) = 0 := by
      rw [whole_C]
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k <;> simp
      · rw [ih (k - 2) (by omega) (by omega), mul_zero]
    have pw : derivative ((1 - X ^ 2) * derivative (X ^ k : ℝ[X])) = C (k * (k - 1) : ℝ) * X ^ (k - 2) - C (k * (k + 1) : ℝ) * X ^ k := by
      match k with
      | 0 => simp
      | 1 => simp
      | k + 2 =>
        simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, C_mul, C_add, C_sub, C_1, map_natCast, Nat.cast_add, Nat.cast_ofNat, C_ofNat,
          derivative_natCast, derivative_ofNat, derivative_add, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, show k + 2 - 2 = k by omega, Nat.cast_one]
        ring
    have e : derivative ((1 - X ^ 2) * derivative (P (n + 1)) * X ^ k - (1 - X ^ 2) * derivative (X ^ k) * P (n + 1))
        = C (k * (k + 1) - (n + 1) * (n + 2) : ℝ) * (P (n + 1) * X ^ k) - C (k * (k - 1) : ℝ) * (P (n + 1) * X ^ (k - 2)) := by
      rw [derivative_sub, derivative_mul (f := (1 - X ^ 2) * derivative (P (n + 1))), derivative_mul (f := (1 - X ^ 2) * derivative (X ^ k)), bend, pw, C_sub]; ring
    rw [e, whole_sub, low, sub_zero, whole_C] at z
    refine (mul_eq_zero.1 z).resolve_left fun h => ?_
    have : (k : ℝ) < n + 1 := by exact_mod_cast hk
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- Nor of any polynomial of a lower degree. -/
lemma none_of (n : ℕ) {q : ℝ[X]} (hq : q.degree < (n + 1 : ℕ)) : whole (P (n + 1) * q) = 0 := by
  rw [as_sum_range_C_mul_X_pow q, mul_sum, whole_sum]
  refine sum_eq_zero fun k hk => ?_
  rw [show P (n + 1) * (C (q.coeff k) * X ^ k) = C (q.coeff k) * (P (n + 1) * X ^ k) by ring, whole_C]
  by_cases h : q = 0
  · simp [h]
  · rw [none_of_power n, mul_zero]
    have : q.natDegree < n + 1 := by rwa [degree_eq_natDegree h, Nat.cast_lt] at hq
    have := mem_range.1 hk; omega

/-- `P_n` without its zero `x`: its square has the integral `2/(1 − x²)`, and its value at `x` is the slope of `P_n` there. -/
lemma without {n : ℕ} {x : ℝ} (hx : (P (n + 1)).eval x = 0) : ∃ g : ℝ[X], P (n + 1) = (X - C x) * g ∧ g.degree < (n + 1 : ℕ) ∧ g.eval x = (derivative (P (n + 1))).eval x
    ∧ x * x ≠ 1 ∧ g.eval x ≠ 0 ∧ whole g = 2 / ((1 - x * x) * g.eval x) := by
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 hx
  have g0 : g ≠ 0 := fun h => by have := P_degree (n + 1); rw [hg, h, mul_zero, degree_zero] at this; exact WithBot.bot_ne_coe this
  have dg : g.degree < (n + 1 : ℕ) := by
    have := P_degree (n + 1)
    rw [hg, degree_mul, degree_X_sub_C, degree_eq_natDegree g0] at this
    rw [degree_eq_natDegree g0]
    have : 1 + g.natDegree = n + 1 := by exact_mod_cast this
    exact_mod_cast (by omega : g.natDegree < n + 1)
  have e1 := ends_sq (n + 1)
  have x1 : (1 - x) ≠ 0 := fun h => by have : x = 1 := by linarith
                                       rw [this] at hx; rw [hx] at e1; norm_num at e1
  have x2 : (1 + x) ≠ 0 := fun h => by have : x = -1 := by linarith
                                       rw [this] at hx; rw [hx] at e1; norm_num at e1
  have xx : x * x ≠ 1 := fun h => by have : (1 - x) * (1 + x) = 0 := by linear_combination (-1 : ℝ) * h
                                     exact (mul_ne_zero x1 x2) this
  have dP : derivative (P (n + 1)) = g + (X - C x) * derivative g := by conv_lhs => rw [hg]
                                                                        simp
  have gx : g.eval x = (derivative (P (n + 1))).eval x := by rw [dP]; simp
  -- the integral of the square, twice by parts
  have a := congrArg (eval 1) hg; have b := congrArg (eval (-1)) hg
  simp only [eval_mul, eval_sub, eval_X, eval_C] at a b
  have sq1 : whole (g * g) = 2 / (1 - x * x) := by
    have i1 : whole (g * derivative (P (n + 1))) = (P (n + 1)).eval 1 * g.eval 1 - (P (n + 1)).eval (-1) * g.eval (-1) := by
      have z := none_of n ((degree_derivative_le (p := g)).trans_lt dg)
      have s := whole_slope (P (n + 1) * g)
      rw [derivative_mul, whole_add, z, add_zero, eval_mul, eval_mul, mul_comm] at s; exact s
    have i2 : 2 * whole (g * derivative (P (n + 1))) - whole (g * g) = (P (n + 1)).eval 1 * g.eval 1 - (P (n + 1)).eval (-1) * g.eval (-1) := by
      have s := whole_slope (P (n + 1) * g)
      have : derivative (P (n + 1) * g) = C 2 * (g * derivative (P (n + 1))) - g * g := by rw [derivative_mul, dP, hg, C_ofNat]; ring
      rw [this, whole_sub, whole_C, eval_mul, eval_mul] at s; exact s
    have v : (P (n + 1)).eval 1 * g.eval 1 - (P (n + 1)).eval (-1) * g.eval (-1) = 2 / (1 - x * x) := by
      have h1 : (P (n + 1)).eval 1 * g.eval 1 = 1 / (1 - x) := by rw [eq_div_iff x1]; linear_combination e1.1 - (P (n + 1)).eval 1 * a
      have h2 : (P (n + 1)).eval (-1) * g.eval (-1) = -1 / (1 + x) := by rw [eq_div_iff x2]; linear_combination -e1.2 + (P (n + 1)).eval (-1) * b
      have : 1 - x * x ≠ 0 := fun h => xx (by linarith)
      rw [h1, h2, div_sub_div _ _ x1 x2, div_eq_div_iff (mul_ne_zero x1 x2) this]; ring
    linarith
  -- the square and its value at `x` times itself differ by `P_n` times something lower
  obtain ⟨h, hh⟩ := X_sub_C_dvd_sub_C_eval (a := x) (p := g)
  have dh : h.degree < (n + 1 : ℕ) := by
    by_cases h0 : h = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · have d : ((X - C x) * h).degree ≤ g.degree := by
        rw [← hh]; exact (degree_sub_le _ _).trans (max_le le_rfl (degree_C_le.trans (zero_le_degree_iff.2 g0)))
      refine lt_of_le_of_lt ?_ dg
      refine le_trans ?_ d
      rw [degree_mul, degree_X_sub_C, degree_eq_natDegree h0]; exact_mod_cast (by omega : h.natDegree ≤ 1 + h.natDegree)
  have sq2 : whole (g * g) = g.eval x * whole g := by
    have : g * g = C (g.eval x) * g + P (n + 1) * h := by rw [hg]; linear_combination g * hh
    rw [this, whole_add, whole_C, none_of n dh, add_zero]
  have o : 1 - x * x ≠ 0 := fun h => xx (by linarith)
  have gv : g.eval x ≠ 0 := fun h => by
    rw [sq2, h, zero_mul] at sq1; exact (div_ne_zero two_ne_zero o) sq1.symm
  refine ⟨g, hg, dg, gx, xx, gv, ?_⟩
  rw [sq2] at sq1
  field_simp at sq1 ⊢; linear_combination sq1

/-- **`gauss(n)` is Gauss's rule.** With the `n` zeros `x`, all different, that the turns arrive at, the places `(1 − x)/2` with the weights `1/((1 − x²) slope²)` give the integral from 0 to 1 of
every polynomial of a degree below `2n`, exactly. -/
theorem gauss_exact {n : ℕ} (x : Fin (n + 1) → ℝ) (different : Function.Injective x) (zero : ∀ i, (P (n + 1)).eval (x i) = 0) (p : ℝ[X]) (hp : p.degree < (2 * (n + 1) : ℕ)) :
    ∑ i, 1 / ((1 - x i * x i) * slope n (x i) * slope n (x i)) * p.eval ((1 - x i) / 2) = ∫ s in (0 : ℝ)..1, p.eval s := by
  -- over to −1 … 1
  set f : ℝ[X] := p.comp (C (1 / 2) - C (1 / 2) * X) with hf
  have ev (y : ℝ) : f.eval y = p.eval ((1 - y) / 2) := by rw [hf, eval_comp]; simp; congr 1; ring
  have over : ∫ s in (0 : ℝ)..1, p.eval s = whole f / 2 := by
    have h := intervalIntegral.integral_comp_sub_mul (a := (-1 : ℝ)) (b := 1) (fun s => p.eval s) (c := 1 / 2) (by norm_num) (1 / 2)
    have : whole f = ∫ y in (-1 : ℝ)..1, p.eval (1 / 2 - 1 / 2 * y) := by
      rw [whole]; congr 1; funext y; rw [ev]; congr 1; ring
    rw [this, h]; norm_num
  have df : f.degree < (2 * (n + 1) : ℕ) := by
    by_cases f0 : f = 0
    · rw [f0, degree_zero]; exact WithBot.bot_lt_coe _
    · have p0 : p ≠ 0 := fun h => f0 (by rw [hf, h, zero_comp])
      have l : (C (1 / 2 : ℝ) - C (1 / 2) * X).natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_C_mul_le _ _ |>.trans natDegree_X_le))
      have : f.natDegree ≤ p.natDegree := by
        rw [hf]; exact natDegree_comp_le.trans (by nlinarith)
      rw [degree_eq_natDegree p0, Nat.cast_lt] at hp
      rw [degree_eq_natDegree f0, Nat.cast_lt]; omega
  choose g hg dg gx xx gv wg using fun i => without (zero i)
  -- what is left of `f` once `P_n` is taken out of it
  have P0 : P (n + 1) ≠ 0 := fun h => by have := P_degree (n + 1); rw [h, degree_zero] at this; exact WithBot.bot_ne_coe this
  set r := f % P (n + 1) with hr
  set q := f / P (n + 1) with hq
  have split : f = P (n + 1) * q + r := (EuclideanDomain.div_add_mod f (P (n + 1))).symm
  have dr : r.degree < (n + 1 : ℕ) := by rw [← P_degree (n + 1)]; exact EuclideanDomain.mod_lt f P0
  have dq : q.degree < (n + 1 : ℕ) := by
    by_cases q0 : q = 0
    · rw [q0, degree_zero]; exact WithBot.bot_lt_coe _
    · by_contra h
      have top : (P (n + 1) * q).degree = (n + 1 : ℕ) + q.degree := by rw [degree_mul, P_degree]
      have : f.degree = (P (n + 1) * q).degree := by
        rw [split]
        refine degree_add_eq_left_of_degree_lt (dr.trans_le ?_)
        rw [top, degree_eq_natDegree q0]; exact_mod_cast Nat.le_add_right _ _
      rw [this, top, degree_eq_natDegree q0] at df
      rw [degree_eq_natDegree q0] at h
      have a : n + 1 + q.natDegree < 2 * (n + 1) := by exact_mod_cast df
      have b : ¬q.natDegree < n + 1 := fun h' => h (by exact_mod_cast h')
      omega
  have rx (i : Fin (n + 1)) : r.eval (x i) = f.eval (x i) := by
    have := congrArg (eval (x i)) split; rw [eval_add, eval_mul, zero i, zero_mul, zero_add] at this; exact this.symm
  have line : r = ∑ i, C (r.eval (x i) / (g i).eval (x i)) * g i := by
    refine eq_of_degrees_lt_of_eval_index_eq (v := x) univ different.injOn (by rwa [card_univ, Fintype.card_fin]) ?_ fun j _ => ?_
    · rw [card_univ, Fintype.card_fin]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i _ => (degree_C_mul_le' _ _).trans_lt (dg i))
    · rw [eval_finsetSum, sum_eq_single j]
      · rw [eval_mul, eval_C, div_mul_cancel₀ _ (gv j)]
      · intro i _ hij
        have h := congrArg (eval (x j)) (hg i)
        rw [zero j, eval_mul, eval_sub, eval_X, eval_C] at h
        rw [eval_mul, (mul_eq_zero.1 h.symm).resolve_left (sub_ne_zero.2 fun h => hij (different h.symm)), mul_zero]
      · exact fun h => absurd (mem_univ j) h
  rw [over, split, whole_add, none_of n dq, zero_add]
  conv_rhs => rw [line, whole_sum]
  rw [div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  have o : 1 - x i * x i ≠ 0 := fun h => xx i (by linarith)
  have g0 := gv i
  rw [whole_C, wg i, newton_step n (xx i), ← gx i, ← ev, rx]
  field_simp

end legendre

/-! ### Waves between walls -/

section waves
open Real

/-- `wave(parity, u)`. -/
noncomputable def wave (even : Bool) (u : ℝ) : ℝ := if even then cos u else sin u

/-- `slope(parity, u)`. -/
noncomputable def rise (even : Bool) (u : ℝ) : ℝ := if even then -sin u else cos u

lemma wave_rise (e : Bool) (u : ℝ) : HasDerivAt (wave e) (rise e u) u := by
  cases e
  · exact hasDerivAt_sin u
  · exact hasDerivAt_cos u

lemma rise_wave (e : Bool) (u : ℝ) : HasDerivAt (rise e) (-wave e u) u := by
  cases e
  · exact hasDerivAt_cos u
  · exact (hasDerivAt_sin u).neg

/-- One wave of the sum, `wave(px, k x a) wave(py, k y b)`. -/
noncomputable def plane (px py : Bool) (k a b x y : ℝ) : ℝ := wave px (k * x * a) * wave py (k * y * b)

/-- **Every wave of the sum solves `−Δψ = k²ψ`** if `a² + b² = 1`, as for the cosine and the sine of its direction. So a sum of them has the energy `k²/2` everywhere, and only the wall is left to
get right. -/
theorem wave_solves (px py : Bool) (k : ℝ) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) (x y : ℝ) : ∃ ux uy : ℝ → ℝ,
    (∀ x', HasDerivAt (fun x => plane px py k a b x y) (ux x') x') ∧ (∀ y', HasDerivAt (fun y => plane px py k a b x y) (uy y') y')
      ∧ ∃ uxx uyy, HasDerivAt ux uxx x ∧ HasDerivAt uy uyy y ∧ -(uxx + uyy) = k ^ 2 * plane px py k a b x y := by
  have line (c z : ℝ) : HasDerivAt (fun z => k * z * c) (k * c) z := by simpa using ((hasDerivAt_id z).const_mul k).mul_const c
  refine ⟨fun x' => rise px (k * x' * a) * (k * a) * wave py (k * y * b), fun y' => wave px (k * x * a) * (rise py (k * y' * b) * (k * b)),
    fun x' => ((wave_rise px _).comp x' (line a x')).mul_const _, fun y' => ((wave_rise py _).comp y' (line b y')).const_mul _,
    -wave px (k * x * a) * (k * a) * (k * a) * wave py (k * y * b), wave px (k * x * a) * (-wave py (k * y * b) * (k * b) * (k * b)),
    (((rise_wave px _).comp x (line a x)).mul_const _).mul_const _, (((rise_wave py _).comp y (line b y)).mul_const _).const_mul _, ?_⟩
  rw [plane]; linear_combination k ^ 2 * wave px (k * x * a) * wave py (k * y * b) * h

/-- `grows` without the weight: `(u·slope·wave + v·wave·slope)/k`, with `u = k x a` and `v = k y b`. -/
noncomputable def grows (px py : Bool) (k a b x y : ℝ) : ℝ :=
  1 / k * (k * x * a * rise px (k * x * a) * wave py (k * y * b) + k * y * b * wave px (k * x * a) * rise py (k * y * b))

/-- **`grows` is how fast a wave changes at a place of the wall as `k` grows**, which is the same as blowing everything up. -/
theorem grows_right (px py : Bool) {k : ℝ} (hk : k ≠ 0) (a b x y : ℝ) : HasDerivAt (fun k => plane px py k a b x y) (grows px py k a b x y) k := by
  have line (z c : ℝ) : HasDerivAt (fun k => k * z * c) (z * c) k := by simpa using ((hasDerivAt_id k).mul_const z).mul_const c
  convert ((wave_rise px _).comp k (line x a)).mul ((wave_rise py _).comp k (line y b)) using 1
  · rfl
  · simp only [grows, Function.comp]; field_simp

/-- **`D` is how fast `F` changes with `k`**: `F` is the sum over the wall, with the weights `w`, of two waves or sums of waves, and `D` has each of them once as it is and once as it grows. -/
theorem change_right {m : ℕ} (w : Fin m → ℝ) {A B : ℝ → Fin m → ℝ} {A' B' : Fin m → ℝ} {k : ℝ} (hA : ∀ q, HasDerivAt (A · q) (A' q) k) (hB : ∀ q, HasDerivAt (B · q) (B' q) k) :
    HasDerivAt (fun k => ∑ q, w q * (A k q * B k q)) (∑ q, w q * (A k q * B' q) + ∑ q, w q * (A' q * B k q)) k := by
  rw [← sum_add_distrib]
  convert HasDerivAt.fun_sum fun q (_ : q ∈ univ) => ((hA q).mul (hB q)).const_mul (w q) using 1
  exact sum_congr rfl fun q _ => by ring

/-- **`−2/value` is how far a state's own wavenumber is**: if what a sum has on the wall is `s(k' − own)²` near by, its rate over itself is `2/(k − own)`. `values[l]` is that quotient, because the
sum has 1 on the wall. -/
theorem off_right {s own k : ℝ} (hs : s ≠ 0) (hk : k ≠ own) : ∃ d, HasDerivAt (fun k => s * (k - own) ^ 2) d k ∧ k + -2 / (d / (s * (k - own) ^ 2)) = own := by
  refine ⟨s * (2 * (k - own)), ?_, ?_⟩
  · convert (((hasDerivAt_id k).sub_const own).pow 2).const_mul s using 1
    · rfl
    change s * (2 * (k - own)) = s * (((2 : ℕ) : ℝ) * (k - own) ^ 1 * 1); push_cast; ring
  · have : k - own ≠ 0 := sub_ne_zero.2 hk
    field_simp; ring

/-- The loop of `levels`: after `i` windows `k` is at the end of the last one, and `half i` is half of the next one's width. -/
noncomputable def edge (first : ℝ) (half : ℕ → ℝ) (i : ℕ) : ℝ := first + ∑ j ∈ range i, 2 * half j

/-- **The windows leave no `k` out.** Window `i` has its middle at `edge i + half i` and reaches 1.04 times `half i` to either side; with any widths above 0, every `k` from the first on is in one of
the first `n`, up to where they end. -/
theorem windows_cover {first : ℝ} {half : ℕ → ℝ} (h : ∀ i, 0 < half i) {n : ℕ} {k : ℝ} (h0 : first ≤ k) (h1 : k < edge first half n) :
    ∃ i < n, edge first half i + half i - 1.04 * half i ≤ k ∧ k < edge first half i + half i + 1.04 * half i := by
  induction n with
  | zero => simp [edge] at h1; linarith
  | succ n ih =>
    by_cases c : k < edge first half n
    · obtain ⟨i, hi, r⟩ := ih c; exact ⟨i, by omega, r⟩
    · have e : edge first half (n + 1) = edge first half n + 2 * half n := by rw [edge, edge, sum_range_succ]; ring
      have := h n
      exact ⟨n, by omega, by linarith [not_lt.1 c], by linarith⟩

end waves
end QMKitChecks.Billiard
