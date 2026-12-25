/-
The rule of Gauss and Legendre, `gauss` and `integral` in `demos/parts/feynman.js`.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# The rule of Gauss and Legendre

* `loop_eq`, `slope_code` : what `gauss` goes through for `n` points is Legendre's `Pₙ` and its slope.
* `equation`, `orthogonal` : Legendre's equation, and that `Pₙ` is orthogonal to every polynomial of lower degree.
* `zeros` : **`Pₙ` has `n` different zeros between −1 and 1 and no others**. That Newton's steps in the code find each of them is not proved.
* `exact`, `exact_between` : **with `n` points there and the weights `2/((1 − z²)Pₙ′(z)²)` every polynomial of degree up to `2n − 1` comes out exactly**, on any interval.
  `not_exact` : one power more and it does not.
* `weight_neg` : the code's points are `−z` with the weight at `z`, which is the same.

With its 16 points `crossSection` is exact, but for rounding, for an `|ℳ|²` that is a polynomial in cos θ of a degree up to 31, if there is no pole to step towards.
-/

namespace QMKitChecks.Quadrature

open Polynomial intervalIntegral

/-! ### Legendre's polynomials -/

/-- Legendre's polynomials by the recurrence that `gauss` runs: `j Pⱼ = (2j − 1) x Pⱼ₋₁ − (j − 1) Pⱼ₋₂`. -/
noncomputable def leg : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | n + 2 => C (1 / ((n : ℝ) + 2)) * (C (2 * (n : ℝ) + 3) * X * leg (n + 1) - C ((n : ℝ) + 1) * leg n)

/-- The inner loop of `gauss`: `[a, b] = [((2j − 1) z a − (j − 1) b)/j, a]` from `[1, 0]`. -/
noncomputable def loop (z : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | j + 1 => (((2 * ((j : ℝ) + 1) - 1) * z * (loop z j).1 - ((j : ℝ) + 1 - 1) * (loop z j).2) / ((j : ℝ) + 1), (loop z j).1)

theorem loop_eq (z : ℝ) (n : ℕ) : loop z (n + 1) = ((leg (n + 1)).eval z, (leg n).eval z) := by
  induction n with
  | zero => simp [loop, leg]; ring
  | succ n ih =>
    rw [loop, ih, leg]
    simp only [eval_mul, eval_C, eval_sub, eval_X, Prod.mk.injEq, and_true]
    push_cast
    field_simp
    ring

theorem leg_rec (n : ℕ) : C ((n : ℝ) + 2) * leg (n + 2) = C (2 * (n : ℝ) + 3) * X * leg (n + 1) - C ((n : ℝ) + 1) * leg n := by
  rw [leg, ← mul_assoc, ← C_mul, mul_one_div_cancel (by positivity), C_1, one_mul]

/-- Two relations between the slopes, from which everything else follows. -/
theorem leg_slopes (n : ℕ) : derivative (leg (n + 1)) = X * derivative (leg n) + C ((n : ℝ) + 1) * leg n ∧
    X * derivative (leg (n + 1)) - derivative (leg n) = C ((n : ℝ) + 1) * leg (n + 1) := by
  induction n with
  | zero => simp [leg]
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    have h := leg_rec n
    have hd := congrArg derivative h
    simp only [derivative_mul, derivative_C, derivative_X, derivative_sub, zero_mul, zero_add, mul_one] at hd
    have hne : C ((n : ℝ) + 2) ≠ 0 := C_ne_zero.2 (by positivity)
    have e1 : C ((n : ℝ) + 2) = C (n : ℝ) + 2 := by rw [C_add]; rfl
    have e2 : C (2 * (n : ℝ) + 3) = 2 * C (n : ℝ) + 3 := by rw [C_add, C_mul]; rfl
    have e3 : C ((n : ℝ) + 1) = C (n : ℝ) + 1 := by rw [C_add, C_1]
    have e4 : C (((n + 1 : ℕ) : ℝ) + 1) = C (n : ℝ) + 2 := by push_cast; rw [← e1]; congr 1; ring
    have A : derivative (leg (n + 1 + 1)) = X * derivative (leg (n + 1)) + C (((n + 1 : ℕ) : ℝ) + 1) * leg (n + 1) := by
      apply mul_left_cancel₀ hne
      rw [e4, e1]
      rw [e1, e2, e3] at hd
      rw [e3] at hB
      linear_combination hd + (C (n : ℝ) + 1) * hB
    refine ⟨A, ?_⟩
    rw [A, e4]
    rw [e1, e2, e3] at h
    rw [e3] at hA hB
    linear_combination X * hB - hA - h

/-- The slope in the code: `n (z Pₙ − Pₙ₋₁)/(z² − 1)`. -/
theorem slope (n : ℕ) : (X ^ 2 - 1) * derivative (leg (n + 1)) = C ((n : ℝ) + 1) * (X * leg (n + 1) - leg n) := by
  obtain ⟨hA, hB⟩ := leg_slopes n
  linear_combination X * hB - hA

theorem slope_code (n : ℕ) {z : ℝ} (hz : z ^ 2 ≠ 1) : ((n + 1 : ℕ) : ℝ) * (z * (loop z (n + 1)).1 - (loop z (n + 1)).2) / (z * z - 1) = (derivative (leg (n + 1))).eval z := by
  have h := congrArg (eval z) (slope n)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C] at h
  have : z * z - 1 ≠ 0 := fun h => hz (by linarith)
  rw [loop_eq, div_eq_iff this]
  push_cast
  linear_combination -h

/-- Legendre's equation. -/
theorem equation (n : ℕ) : derivative ((X ^ 2 - 1) * derivative (leg n)) = C ((n : ℝ) * (n + 1)) * leg n := by
  cases n with
  | zero => simp [leg]
  | succ n =>
    obtain ⟨-, hB⟩ := leg_slopes n
    rw [slope, derivative_C_mul, derivative_sub, derivative_mul, derivative_X, one_mul]
    have : C (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) = C ((n : ℝ) + 1) * (1 + C ((n : ℝ) + 1)) := by
      rw [← C_1, ← C_add, ← C_mul]; congr 1; push_cast; ring
    rw [this]
    linear_combination C ((n : ℝ) + 1) * hB

theorem leg_one (n : ℕ) : (leg n).eval 1 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [leg]
    | 1 => simp [leg]
    | n + 2 =>
      rw [leg]
      simp only [eval_mul, eval_C, eval_sub, eval_X, ih (n + 1) (by omega), ih n (by omega)]
      field_simp; ring

theorem leg_neg (n : ℕ) (x : ℝ) : (leg n).eval (-x) = (-1) ^ n * (leg n).eval x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [leg]
    | 1 => simp [leg]
    | n + 2 =>
      rw [leg]
      simp only [eval_mul, eval_C, eval_sub, eval_X, ih (n + 1) (by omega), ih n (by omega)]
      ring

theorem leg_degree (n : ℕ) : (leg n).natDegree = n ∧ 0 < (leg n).leadingCoeff := by
  have key : ∀ n, (leg n).natDegree ≤ n ∧ 0 < (leg n).coeff n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [leg]
      | 1 => simp [leg]
      | n + 2 =>
        obtain ⟨a1, a2⟩ := ih (n + 1) (by omega)
        obtain ⟨b1, -⟩ := ih n (by omega)
        constructor
        · rw [leg]
          refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans (by omega))))
          rw [mul_assoc]
          exact (natDegree_C_mul_le _ _).trans ((natDegree_mul_le).trans (by rw [natDegree_X]; omega))
        · rw [leg, coeff_C_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by omega : (leg n).natDegree < n + 2)]
          have := mul_pos (by positivity : (0 : ℝ) < 2 * n + 3) a2
          rw [mul_zero, sub_zero]; positivity
  obtain ⟨a, b⟩ := key n
  have : (leg n).natDegree = n := le_antisymm a (le_natDegree_of_ne_zero b.ne')
  exact ⟨this, by rwa [leadingCoeff, this]⟩

theorem leg_ne_zero (n : ℕ) : leg n ≠ 0 := leadingCoeff_ne_zero.1 (leg_degree n).2.ne'

/-! ### Integrals of polynomials -/

/-- `∫ q` from −1 to 1. -/
noncomputable def area : ℝ[X] →ₗ[ℝ] ℝ where
  toFun q := ∫ x in (-1 : ℝ)..1, q.eval x
  map_add' p q := by simp only [eval_add]; exact integral_add (p.continuous.intervalIntegrable _ _) (q.continuous.intervalIntegrable _ _)
  map_smul' c q := by simp

theorem area_eq (q : ℝ[X]) : area q = ∫ x in (-1 : ℝ)..1, q.eval x := rfl

theorem area_derivative (q : ℝ[X]) : area (derivative q) = q.eval 1 - q.eval (-1) := by
  rw [area_eq]
  exact integral_eq_sub_of_hasDerivAt (fun x _ => q.hasDerivAt x) (q.derivative.continuous.intervalIntegrable _ _)

theorem area_C_mul (c : ℝ) (q : ℝ[X]) : area (C c * q) = c * area q := by rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

private lemma area_mul_C (c : ℝ) (p q : ℝ[X]) : area (p * (C c * q)) = c * area (p * q) := by rw [mul_left_comm, area_C_mul]

private lemma area_parts (p q : ℝ[X]) : area (derivative ((X ^ 2 - 1) * derivative p) * q) = -area ((X ^ 2 - 1) * derivative p * derivative q) := by
  have h := area_derivative ((X ^ 2 - 1) * derivative p * q)
  rw [derivative_mul (f := (X ^ 2 - 1) * derivative p), map_add] at h
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, one_pow, neg_sq, sub_self, zero_mul] at h
  linarith

/-- **`Pₙ` is orthogonal to every polynomial of lower degree.** -/
theorem orthogonal {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) : area (leg n * q) = 0 := by
  have sym : ∀ p : ℝ[X], (n : ℝ) * (n + 1) * area (leg n * p) = area (leg n * derivative ((X ^ 2 - 1) * derivative p)) := by
    intro p
    have h1 := area_parts (leg n) p
    have h2 := area_parts p (leg n)
    rw [equation, mul_assoc, area_C_mul] at h1
    rw [h1, mul_comm (leg n), h2]
    congr 2; ring
  have pow : ∀ k, k < n → area (leg n * X ^ k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have h := sym (X ^ k)
      have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
      have gap : (n : ℝ) * (n + 1) - k * (k + 1) ≠ 0 := by
        have : (0 : ℝ) ≤ k := by positivity
        nlinarith
      match k with
      | 0 =>
        simp only [pow_zero, derivative_one, mul_zero, map_zero] at h
        simp only [pow_zero]
        rcases mul_eq_zero.1 h with h | h
        · exact absurd (by simpa using h) gap
        · exact h
      | 1 =>
        have e : derivative ((X ^ 2 - 1) * derivative (X ^ 1 : ℝ[X])) = C 2 * X ^ 1 := by simp [C_ofNat, one_add_one_eq_two]
        rw [e, area_mul_C] at h
        push_cast at gap
        exact (mul_eq_zero.1 (by linear_combination h : ((n : ℝ) * (n + 1) - 1 * (1 + 1)) * area (leg n * X ^ 1) = 0)).resolve_left gap
      | k + 2 =>
        have e : derivative ((X ^ 2 - 1) * derivative (X ^ (k + 2) : ℝ[X])) = C (((k : ℝ) + 2) * (k + 3)) * X ^ (k + 2) - C (((k : ℝ) + 2) * (k + 1)) * X ^ k := by
          have : (X ^ 2 - 1) * derivative (X ^ (k + 2) : ℝ[X]) = C ((k : ℝ) + 2) * (X ^ (k + 3) - X ^ (k + 1)) := by
            rw [derivative_X_pow]; push_cast; simp only [C_add, C_ofNat]; ring
          rw [this, derivative_C_mul, derivative_sub, derivative_X_pow, derivative_X_pow]
          simp only [Nat.add_sub_cancel, show k + 3 - 1 = k + 2 by omega, C_mul]
          push_cast; simp only [C_add, C_ofNat, C_1]; ring
        have i0 := ih k (by omega) (by omega)
        rw [e, mul_sub, map_sub, area_mul_C, area_mul_C, i0, mul_zero, sub_zero] at h
        push_cast at gap
        exact (mul_eq_zero.1 (by linear_combination h : ((n : ℝ) * (n + 1) - (k + 2) * (k + 2 + 1)) * area (leg n * X ^ (k + 2)) = 0)).resolve_left gap
  rw [q.as_sum_range_C_mul_X_pow, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [area_mul_C, pow k (by have := Finset.mem_range.1 hk; omega), mul_zero]

/-! ### The zeros -/

private lemma area_pos {q : ℝ[X]} (h0 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ q.eval x) (h1 : 0 < q.eval 1) : 0 < area q :=
  integral_pos (by norm_num) q.continuous.continuousOn (fun x hx => h0 x ⟨hx.1.le, hx.2⟩) ⟨1, by norm_num, h1⟩

/-- A zero of `Pₙ` is not a zero of its slope, else it would be one of `Pₙ₋₁` and so on down to `P₀ = 1`. -/
theorem simple_zero (n : ℕ) (x : ℝ) (h : (leg n).eval x = 0) : (derivative (leg n)).eval x ≠ 0 := by
  induction n with
  | zero => simp [leg] at h
  | succ n ih =>
    intro hd
    have s := congrArg (eval x) (slope n)
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C, h, hd, mul_zero, zero_sub] at s
    have hn : (leg n).eval x = 0 := by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      have := (mul_eq_zero.1 s.symm).resolve_left this
      linarith
    have hA := congrArg (eval x) (leg_slopes n).2
    simp only [eval_mul, eval_sub, eval_X, eval_C, h, hd, mul_zero, zero_sub] at hA
    exact ih hn (by linarith)

/-- **`Pₙ` has `n` different zeros between −1 and 1**, and no others: the points that Newton's steps in `gauss` look for are there. -/
theorem zeros (n : ℕ) : ∃ Z : Finset ℝ, Z.card = n ∧ (∀ x ∈ Z, x ∈ Set.Ioo (-1 : ℝ) 1) ∧ ∀ x, (leg n).eval x = 0 ↔ x ∈ Z := by
  classical
  let Z := (leg n).roots.toFinset.filter fun x => x ∈ Set.Ioo (-1 : ℝ) 1
  have memZ : ∀ x, x ∈ Z ↔ (leg n).eval x = 0 ∧ x ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro x
    simp only [Z, Finset.mem_filter, Multiset.mem_toFinset, mem_roots (leg_ne_zero n), IsRoot.def]
  let r := ∏ x ∈ Z, (X - C x)
  have hr : r.natDegree = Z.card := by rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_sub_C x)]; simp
  obtain ⟨h, hh⟩ : r ∣ leg n := by
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => (pairwise_coprime_X_sub_C Function.injective_id) hxy) fun x hx => dvd_iff_isRoot.2 ((memZ x).1 hx).1
  have nozero : ∀ y ∈ Set.Ioo (-1 : ℝ) 1, h.eval y ≠ 0 := by
    intro y hy h0
    have hP : (leg n).eval y = 0 := by rw [hh, eval_mul, h0, mul_zero]
    have hyZ := (memZ y).2 ⟨hP, hy⟩
    have hry : r.eval y = 0 := by
      simp only [r, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero hyZ (sub_self y)
    refine simple_zero n y hP ?_
    rw [hh, derivative_mul, eval_add, eval_mul, eval_mul, h0, hry, mul_zero, zero_mul, add_zero]
  have r1 : 0 < r.eval 1 := by
    simp only [r, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_pos fun x hx => by linarith [((memZ x).1 hx).2.2]
  have h1 : 0 < h.eval 1 := by
    have := leg_one n
    rw [hh, eval_mul] at this
    exact (mul_pos_iff_of_pos_left r1).1 (by linarith)
  have hpos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ h.eval x := by
    intro x hx
    by_contra hneg
    rw [not_le] at hneg
    rcases eq_or_lt_of_le hx.2 with e | e
    · rw [e] at hneg; linarith
    obtain ⟨y, hy, h0⟩ := intermediate_value_Ioo hx.2 h.continuous.continuousOn ⟨hneg, h1⟩
    exact nozero y ⟨by linarith [hx.1, hy.1], hy.2⟩ h0
  have card : Z.card = n := by
    rcases lt_or_ge Z.card n with lt | ge
    · exfalso
      have zero := orthogonal (n := n) (q := r) (by rw [hr]; exact lt)
      have pos : 0 < area (leg n * r) := by
        apply area_pos
        · intro x hx
          rw [hh, eval_mul, eval_mul, mul_right_comm]
          exact mul_nonneg (mul_self_nonneg _) (hpos x hx)
        · rw [eval_mul, leg_one, one_mul]; exact r1
      linarith
    · refine le_antisymm ?_ ge
      calc Z.card ≤ (leg n).roots.toFinset.card := Finset.card_filter_le _ _
        _ ≤ Multiset.card (leg n).roots := Multiset.toFinset_card_le _
        _ ≤ (leg n).natDegree := card_roots' _
        _ = n := (leg_degree n).1
  refine ⟨Z, card, fun x hx => ((memZ x).1 hx).2, fun x => ⟨fun hx => ?_, fun hx => ((memZ x).1 hx).1⟩⟩
  have sub : Z ⊆ (leg n).roots.toFinset := Finset.filter_subset _ _
  have eq : Z = (leg n).roots.toFinset := Finset.eq_of_subset_of_card_le sub (by
    rw [card]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (leg_degree n).1.le))
  rw [eq, Multiset.mem_toFinset, mem_roots (leg_ne_zero n)]
  exact hx

/-! ### The rule -/

/-- The weight in the code, `2/((1 − z²) slope²)`. -/
noncomputable def weight (n : ℕ) (z : ℝ) : ℝ := 2 / ((1 - z * z) * (derivative (leg n)).eval z * (derivative (leg n)).eval z)

/-- **The rule with `n` points is exact for every polynomial of degree up to `2n − 1`**, with the weights that the code gives them. The points are the `n` zeros of `Pₙ`. -/
theorem exact {n : ℕ} {Z : Finset ℝ} (card : Z.card = n) (zero : ∀ x ∈ Z, (leg n).eval x = 0) {q : ℝ[X]} (hq : q.natDegree < 2 * n) :
    ∑ x ∈ Z, weight n x * q.eval x = ∫ x in (-1 : ℝ)..1, q.eval x := by
  classical
  rw [← area_eq]
  let v : ℝ → ℝ := fun x => area (Lagrange.basis Z id x)
  have P0 := leg_ne_zero n
  have n0 : 0 < n := by omega
  -- exact with the areas under Lagrange's polynomials for weights
  have ex : ∀ q : ℝ[X], q.natDegree < 2 * n → area q = ∑ x ∈ Z, v x * q.eval x := by
    intro q hq
    have deg := EuclideanDomain.mod_lt q P0
    have hr : (q % leg n).degree < Z.card := by
      rw [card]
      refine lt_of_lt_of_eq deg ?_
      rw [degree_eq_natDegree P0, (leg_degree n).1]
    have h1 : q = leg n * (q / leg n) + q % leg n := (EuclideanDomain.div_add_mod q (leg n)).symm
    have hs : (q / leg n).natDegree < n := by
      rcases eq_or_ne (q / leg n) 0 with h0 | h0
      · rw [h0, natDegree_zero]; exact n0
      have hr' : (q % leg n).natDegree < 2 * n := by
        rcases eq_or_ne (q % leg n) 0 with h | h
        · rw [h, natDegree_zero]; omega
        · have := (natDegree_lt_iff_degree_lt h).2 hr
          omega
      have e : leg n * (q / leg n) = q - q % leg n := by linear_combination -h1
      have := natDegree_mul P0 h0
      rw [e, (leg_degree n).1] at this
      have := natDegree_sub_le q (q % leg n)
      omega
    have ev : ∀ x ∈ Z, (q % leg n).eval x = q.eval x := by
      intro x hx
      conv_rhs => rw [h1]
      rw [eval_add, eval_mul, zero x hx, zero_mul, zero_add]
    have lag := Lagrange.eq_interpolate (s := Z) (v := id) (f := q % leg n) Function.injective_id.injOn hr
    conv_lhs => rw [h1]
    rw [map_add, orthogonal hs, zero_add, lag, Lagrange.interpolate_apply, map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [area_C_mul, id, ev x hx, mul_comm]
  rw [ex q hq]
  refine Finset.sum_congr rfl fun x hx => ?_
  congr 1
  -- and these are the weights of the code
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.2 (zero x hx)
  have Q0 : Q ≠ 0 := by rintro rfl; simp at hQ; exact P0 hQ
  have dQ : Q.natDegree + 1 = n := by
    have := (leg_degree n).1
    rw [hQ, natDegree_mul (X_sub_C_ne_zero x) Q0, natDegree_X_sub_C] at this
    omega
  have hd : derivative (leg n) = Q + (X - C x) * derivative Q := by rw [hQ, derivative_mul]; simp
  have slopeQ : (derivative (leg n)).eval x = Q.eval x := by rw [hd]; simp
  have away : ∀ y ∈ Z, y ≠ x → Q.eval y = 0 := by
    intro y hy hne
    have := zero y hy
    rw [hQ, eval_mul] at this
    simp only [eval_sub, eval_X, eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  have pick : ∀ p : ℝ[X], p.natDegree < n → area (Q * p) = v x * (Q.eval x * p.eval x) := by
    intro p hp
    rw [ex (Q * p) (by have := natDegree_mul_le (p := Q) (q := p); omega), Finset.sum_eq_single_of_mem x hx]
    · rw [eval_mul]
    · intro y hy hne
      rw [eval_mul, away y hy hne, zero_mul, mul_zero]
  have a1 := pick Q (by omega)
  have a2 := pick (derivative (leg n)) (by have := natDegree_derivative_lt (p := leg n) (by rw [(leg_degree n).1]; omega); rw [(leg_degree n).1] at this; exact this)
  have a3 : area (derivative ((X - C x) * (Q * Q))) = 2 * area (Q * derivative (leg n)) - area (Q * Q) := by
    have : derivative ((X - C x) * (Q * Q)) = C 2 * (Q * derivative (leg n)) - Q * Q := by
      rw [hd, derivative_mul, derivative_mul]; simp [C_ofNat]; ring
    rw [this, map_sub, area_C_mul]
  have p1 := leg_one n
  have p2 : (leg n).eval (-1) ^ 2 = 1 := by rw [leg_neg, leg_one, mul_one, ← pow_mul, mul_comm, pow_mul]; simp
  rw [hQ, eval_mul] at p1 p2
  rw [area_derivative] at a3
  simp only [eval_mul, eval_sub, eval_X, eval_C] at a3 p1 p2
  have n1 : 1 - x ≠ 0 := by rintro h; rw [h, zero_mul] at p1; exact zero_ne_one p1
  have n2 : 1 + x ≠ 0 := by rintro h; rw [show -1 - x = 0 by linarith, zero_mul] at p2; norm_num at p2
  have key : v x * (Q.eval x * Q.eval x) * ((1 - x) * (1 + x)) = 2 := by
    rw [a1, a2, slopeQ] at a3
    linear_combination (-((1 - x) * (1 + x))) * a3 + (1 + x) * ((1 - x) * Q.eval 1 + 1) * p1 + (1 - x) * p2
  rw [weight, slopeQ]
  have q0 : Q.eval x ≠ 0 := by rintro h; rw [h] at key; norm_num at key
  have : 1 - x * x ≠ 0 := by rw [show 1 - x * x = (1 - x) * (1 + x) by ring]; exact mul_ne_zero n1 n2
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero this q0) q0)]
  linear_combination -key

/-- The points of the code are `−z`, with the weight at `z`: that is the same, because `Pₙ(−z) = ±Pₙ(z)`. -/
theorem weight_neg (n : ℕ) (z : ℝ) : weight n (-z) = weight n z := by
  have h : (leg n).comp (-X) = C ((-1) ^ n) * leg n := by
    apply Polynomial.funext
    intro x
    rw [eval_comp, eval_neg, eval_X, eval_C_mul, leg_neg]
  have hd := congrArg (eval z) (congrArg derivative h)
  rw [derivative_comp, derivative_C_mul] at hd
  simp only [derivative_neg, derivative_X, eval_mul, eval_neg, eval_one, eval_comp, eval_X, eval_C] at hd
  have hs : (derivative (leg n)).eval (-z) * (derivative (leg n)).eval (-z) = (derivative (leg n)).eval z * (derivative (leg n)).eval z := by
    have s : ((-1 : ℝ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination (-(derivative (leg n)).eval (-z) + (-1) ^ n * (derivative (leg n)).eval z) * hd + (derivative (leg n)).eval z ^ 2 * s
  rw [weight, weight, mul_assoc, hs, neg_mul_neg, mul_assoc]

/-- `integral(f, a, b, n)` : the same rule stretched to any interval. -/
theorem exact_between {n : ℕ} {Z : Finset ℝ} (card : Z.card = n) (zero : ∀ x ∈ Z, (leg n).eval x = 0) {q : ℝ[X]} (hq : q.natDegree < 2 * n) (a b : ℝ) :
    (b - a) / 2 * ∑ x ∈ Z, weight n x * q.eval ((a + b) / 2 + (b - a) / 2 * x) = ∫ x in a..b, q.eval x := by
  have h := exact card zero (q := q.comp (C ((a + b) / 2) + C ((b - a) / 2) * X)) (by
    refine lt_of_le_of_lt (natDegree_comp_le.trans (Nat.mul_le_mul_left _ (?_ : _ ≤ 1))) (by omega)
    rw [add_comm]; exact natDegree_linear_le)
  simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X] at h
  rw [h, ← smul_eq_mul, smul_integral_comp_add_mul (fun x => q.eval x)]
  congr 1 <;> ring

/-- With one power more it fails: `2n − 1` is the most. -/
theorem not_exact {n : ℕ} {Z : Finset ℝ} (zero : ∀ x ∈ Z, (leg n).eval x = 0) :
    ∑ x ∈ Z, weight n x * (leg n * leg n).eval x = 0 ∧ 0 < ∫ x in (-1 : ℝ)..1, (leg n * leg n).eval x := by
  constructor
  · exact Finset.sum_eq_zero fun x hx => by rw [eval_mul, zero x hx, zero_mul, mul_zero]
  · exact area_pos (fun x _ => by rw [eval_mul]; exact mul_self_nonneg _) (by rw [eval_mul, leg_one]; norm_num)

end QMKitChecks.Quadrature
