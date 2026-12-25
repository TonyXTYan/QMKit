/-
How the lab puts helium-3 atoms where they land: `fermions` in `demos/hanbury-brown-twiss.js`.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Atoms that keep out of each other's way

`n` plane waves are full, one atom in each. The lab never works out their joint wave, a determinant with `n!` terms. It puts one atom after the other: a place drawn
anywhere on the square has the vector `v` of all full waves there, whose length is `√n`. What the atoms before it have used up of that length is a sum over
orthonormal directions `e`, and the place is taken if that is below `n(1 − u)`, with `u` a random number. Then what is left of `v` becomes the next direction.

* `room_left` : what the atoms before have not used up is the square of the length of what is left of `v`.
* `square_root` : the product of these over all atoms is the square of the determinant.
* `mean_room` : after `k` atoms a place anywhere on the square is taken with the chance `(n − k)/n` on average.
* `slater` : **so the places come with the chance of the determinant**: `|det|²/n!`, against places drawn anywhere.
-/

namespace QMKitChecks.Fermions

open Finset Matrix ComplexConjugate

variable {n : ℕ}

/-- `⟨a, b⟩` as in the loop: `re = Σ a·b`, `im = Σ (a_re b_im − a_im b_re)`. -/
noncomputable def dot (a b : Fin n → ℂ) : ℂ := ∑ j, conj (a j) * b j

/-- The square of a length. -/
noncomputable def size (a : Fin n → ℂ) : ℝ := ∑ j, ‖a j‖ ^ 2

/-- What is left of the vector at the `k`-th atom without the directions `e` before it. -/
noncomputable def rest (e v : ℕ → Fin n → ℂ) (k : ℕ) (j : Fin n) : ℂ := v k j - ∑ i ∈ range k, dot (e i) (v k) * e i j

/-- `used`. -/
noncomputable def used (e v : ℕ → Fin n → ℂ) (k : ℕ) : ℝ := ∑ i ∈ range k, ‖dot (e i) (v k)‖ ^ 2

/-- The list `taken`: each direction is what was left, at length 1. -/
def Taken (e v : ℕ → Fin n → ℂ) : Prop := ∀ k < n, ∀ j, e k j = rest e v k j / (√(size (rest e v k)) : ℝ)

theorem conj_mul (z : ℂ) : conj z * z = (‖z‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem dot_self (a : Fin n → ℂ) : dot a a = (size a : ℂ) := by
  rw [dot, size]; push_cast; exact sum_congr rfl fun j _ => conj_mul _

theorem dot_conj (a b : Fin n → ℂ) : conj (dot a b) = dot b a := by
  simp only [dot, map_sum, map_mul, Complex.conj_conj, mul_comm]

/-- The product of any vector with what is left. -/
theorem dot_rest (a : Fin n → ℂ) (e v : ℕ → Fin n → ℂ) (k : ℕ) : dot a (rest e v k) = dot a (v k) - ∑ i ∈ range k, dot (e i) (v k) * dot a (e i) := by
  simp only [dot, rest, mul_sub, sum_sub_distrib, mul_sum (s := range k)]
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

variable {e v : ℕ → Fin n → ℂ}

theorem dot_direction (a : Fin n → ℂ) (h : Taken e v) {k : ℕ} (hk : k < n) : dot a (e k) = dot a (rest e v k) / (√(size (rest e v k)) : ℝ) := by
  simp only [dot, h k hk, div_eq_mul_inv, sum_mul, mul_assoc]

theorem size_nonneg (a : Fin n → ℂ) : 0 ≤ size a := sum_nonneg fun _ _ => sq_nonneg _

/-- The directions are orthonormal, as long as something was left each time. -/
theorem orthonormal (h : Taken e v) (hr : ∀ k < n, size (rest e v k) ≠ 0) : ∀ k < n, ∀ i ≤ k, dot (e i) (e k) = if i = k then 1 else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk i hi
    have hs : ((√(size (rest e v k)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne (size_nonneg _) (hr k hk).symm)).ne'
    have less (i : ℕ) (hi : i < k) : dot (e i) (rest e v k) = 0 := by
      have e1 (l : ℕ) (hl : l ∈ range k) : dot (e l) (v k) * dot (e i) (e l) = if l = i then dot (e i) (v k) else 0 := by
        have hl := mem_range.1 hl
        rcases le_or_gt i l with hil | hil
        · rw [ih l hl (hl.trans hk) i hil]
          by_cases hc : i = l
          · subst hc; simp
          · simp [hc, Ne.symm hc]
        · rw [show dot (e i) (e l) = conj (dot (e l) (e i)) from (dot_conj _ _).symm, ih i hi (hi.trans hk) l hil.le]; simp [hil.ne]
      rw [dot_rest, sum_congr rfl e1, sum_ite_eq' (range k) i, ite_eq_left (mem_range.2 hi), sub_self]
    rcases hi.lt_or_eq with hi | rfl
    · rw [dot_direction _ h hk, less i hi]; simp [hi.ne]
    · have own : dot (e i) (rest e v i) = (√(size (rest e v i)) : ℝ) := by
        rw [← dot_conj, dot_direction _ h hk, dot_self, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal, div_eq_iff hs]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (size_nonneg _)]
      rw [dot_direction _ h hk, own, div_self hs]; simp

/-- **What the atoms before have not used up** is the square of the length of what is left. -/
theorem room_left (h : Taken e v) (hr : ∀ k < n, size (rest e v k) ≠ 0) {k : ℕ} (hk : k < n) : size (v k) - used e v k = size (rest e v k) := by
  have e1 (i : ℕ) (hi : i ∈ range k) : dot (e i) (rest e v k) = 0 := by
    have hs : ((√(size (rest e v k)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne (size_nonneg _) (hr k hk).symm)).ne'
    have hi := mem_range.1 hi
    have := orthonormal h hr k hk i hi.le
    rw [dot_direction _ h hk, ite_eq_right hi.ne, div_eq_zero_iff] at this
    exact this.resolve_right hs
  have e2 : dot (rest e v k) (rest e v k) = dot (rest e v k) (v k) := by
    rw [dot_rest, sum_eq_zero fun i hi => by rw [← dot_conj (e i), e1 i hi]; simp, sub_zero]
  have e3 : dot (v k) (rest e v k) = (size (v k) : ℂ) - used e v k := by
    rw [dot_rest, dot_self, used]; push_cast
    exact congrArg _ (sum_congr rfl fun i _ => by rw [← dot_conj (e i) (v k), mul_comm, conj_mul])
  have := congrArg conj e2
  rw [dot_conj, dot_conj, e3, dot_self] at this
  exact_mod_cast this.symm

/-- **The product of what is left for each atom is the square of the determinant** of all waves at all places. -/
theorem square_root (h : Taken e v) (hr : ∀ k < n, size (rest e v k) ≠ 0) :
    ∏ k ∈ range n, (size (v k) - used e v k) = ‖(of fun k j : Fin n => v k j).det‖ ^ 2 := by
  let E : Matrix (Fin n) (Fin n) ℂ := of fun k j => e k j
  let L : Matrix (Fin n) (Fin n) ℂ := of fun k i => if i < k then dot (e i) (v k) else if i = k then ((√(size (rest e v k)) : ℝ) : ℂ) else 0
  have hE : E * Eᴴ = 1 := by
    ext a b
    have e1 : (E * Eᴴ) a b = dot (e b) (e a) := by
      rw [Matrix.mul_apply]; exact sum_congr rfl fun j _ => by simp [E, mul_comm]
    rw [e1, Matrix.one_apply]
    rcases le_total (b : ℕ) a with hab | hab
    · rw [orthonormal h hr a a.2 b hab]; simp [Fin.ext_iff, eq_comm]
    · rw [← dot_conj, orthonormal h hr b b.2 a hab]; by_cases hc : (a : ℕ) = b <;> simp [Fin.ext_iff, hc]
  have hV : (of fun k j : Fin n => v k j) = L * E := by
    ext k j
    have hs : ((√(size (rest e v k)) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (lt_of_le_of_ne (size_nonneg _) (hr k k.2).symm)).ne'
    have split : (L * E) k j = ∑ i ∈ range n, ((if i < k then dot (e i) (v k) * e i j else 0) + if i = k then ((√(size (rest e v k)) : ℝ) : ℂ) * e k j else 0) := by
      rw [Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range (fun i => (if i < k then dot (e i) (v k) * e i j else 0) +
        if i = k then ((√(size (rest e v k)) : ℝ) : ℂ) * e k j else 0)]
      refine sum_congr rfl fun i _ => ?_
      simp only [L, E, of_apply, Fin.lt_def, Fin.ext_iff]
      by_cases h1 : (i : ℕ) < k
      · simp [h1, h1.ne]
      · by_cases h2 : (i : ℕ) = k <;> simp [h2, h1]
    rw [split, sum_add_distrib, sum_ite_eq' (range n) (k : ℕ), ite_eq_left (mem_range.2 k.2), ← sum_filter, h k k.2, mul_div_cancel₀ _ hs, rest, of_apply]
    rw [show (range n).filter (· < (k : ℕ)) = range k by ext i; have := k.2; simp only [mem_filter, mem_range]; omega]
    ring
  have hL : L.det = ∏ k : Fin n, ((√(size (rest e v k)) : ℝ) : ℂ) := by
    rw [det_of_isLowerTriangular L fun a b hab => by
      have hab : a < b := hab
      simp [L, hab.not_gt, hab.ne']]
    exact prod_congr rfl fun k _ => by simp [L]
  have hd : ‖E.det‖ ^ 2 = 1 := by
    have := congrArg det hE
    rw [det_mul, det_conjTranspose, det_one, mul_comm] at this
    have h2 : (‖E.det‖ : ℂ) ^ 2 = 1 := by rw [← conj_mul]; exact this
    exact_mod_cast h2
  rw [hV, det_mul, Complex.norm_mul, mul_pow, hd, mul_one, hL, Complex.norm_prod, ← prod_pow,
    ← Fin.prod_univ_eq_prod_range (fun k => size (v k) - used e v k)]
  refine prod_congr rfl fun k _ => ?_
  rw [room_left h hr k.2, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (size_nonneg _)]

/-! ### A place anywhere -/

/-- `wave(x, y)`: the full waves at a place, `modes j` being the whole numbers of the `j`-th, on a square with this side. -/
noncomputable def wave (side : ℝ) (modes : Fin n → ℤ × ℤ) (x y : ℝ) (j : Fin n) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi / side * ((modes j).1 * x + (modes j).2 * y) : ℝ))

theorem wave_size (side : ℝ) (modes : Fin n → ℤ × ℤ) (x y : ℝ) : size (wave side modes x y) = n := by
  have e (r : ℝ) : ‖Complex.exp (Complex.I * r)‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  simp only [size, wave, e]; simp

theorem turns_cancel {side : ℝ} (hs : side ≠ 0) (m : ℤ) :
    ∫ x in (0 : ℝ)..side, Complex.exp (Complex.I * (2 * Real.pi / side * (m * x) : ℝ)) = if m = 0 then (side : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (2 * Real.pi * Complex.I * m / side : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have : (m : ℂ) ≠ 0 := by exact_mod_cast h
      have : (side : ℂ) ≠ 0 := by exact_mod_cast hs
      simp_all [Complex.I_ne_zero]
    have e : (fun x : ℝ => Complex.exp (Complex.I * (2 * Real.pi / side * (m * x) : ℝ))) = fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * m / side * x) := by
      ext x; congr 1; push_cast; ring
    rw [e, integral_exp_mul_complex hc]
    have : (2 * Real.pi * Complex.I * m / side : ℂ) * side = m * (2 * Real.pi * Complex.I) := by
      have : (side : ℂ) ≠ 0 := by exact_mod_cast hs
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]; simp

theorem waves_cross {side : ℝ} (hs : side ≠ 0) (a b : ℤ × ℤ) : ∫ x in (0 : ℝ)..side, ∫ y in (0 : ℝ)..side,
    Complex.exp (Complex.I * (2 * Real.pi / side * ((a.1 - b.1 : ℤ) * x) : ℝ)) * Complex.exp (Complex.I * (2 * Real.pi / side * ((a.2 - b.2 : ℤ) * y) : ℝ)) =
      if a = b then (side : ℂ) ^ 2 else 0 := by
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, turns_cancel hs, sub_eq_zero]
  by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2, Prod.ext_iff, sq]

/-- Over the whole square a direction of length 1 meets the waves with the mean 1. -/
theorem mean_dot {side : ℝ} (hs : side ≠ 0) {modes : Fin n → ℤ × ℤ} (hm : Function.Injective modes) (a : Fin n → ℂ) :
    ∫ x in (0 : ℝ)..side, ∫ y in (0 : ℝ)..side, ((‖dot a (wave side modes x y)‖ ^ 2 : ℝ) : ℂ) = side ^ 2 * size a := by
  have e (x y : ℝ) : ((‖dot a (wave side modes x y)‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, a i * conj (a j) *
      (Complex.exp (Complex.I * (2 * Real.pi / side * (((modes j).1 - (modes i).1 : ℤ) * x) : ℝ)) *
        Complex.exp (Complex.I * (2 * Real.pi / side * (((modes j).2 - (modes i).2 : ℤ) * y) : ℝ))) := by
    rw [Complex.ofReal_pow, ← conj_mul, dot, map_sum, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_conj, wave, wave, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add,
      show a i * Complex.exp (-Complex.I * ((2 * Real.pi / side * ((modes i).1 * x + (modes i).2 * y) : ℝ) : ℂ)) *
        (conj (a j) * Complex.exp (Complex.I * ((2 * Real.pi / side * ((modes j).1 * x + (modes j).2 * y) : ℝ) : ℂ))) =
        a i * conj (a j) * (Complex.exp (-Complex.I * ((2 * Real.pi / side * ((modes i).1 * x + (modes i).2 * y) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi / side * ((modes j).1 * x + (modes j).2 * y) : ℝ) : ℂ))) by ring, ← Complex.exp_add]
    congr 2; push_cast; ring
  have cont (i j : Fin n) (x : ℝ) : Continuous fun y : ℝ => a i * conj (a j) *
      (Complex.exp (Complex.I * (2 * Real.pi / side * (((modes j).1 - (modes i).1 : ℤ) * x) : ℝ)) *
        Complex.exp (Complex.I * (2 * Real.pi / side * (((modes j).2 - (modes i).2 : ℤ) * y) : ℝ))) := by fun_prop
  simp only [e]
  have inner (x : ℝ) : ∫ y in (0 : ℝ)..side, ∑ i, ∑ j, a i * conj (a j) *
      (Complex.exp (Complex.I * (2 * Real.pi / side * (((modes j).1 - (modes i).1 : ℤ) * x) : ℝ)) *
        Complex.exp (Complex.I * (2 * Real.pi / side * (((modes j).2 - (modes i).2 : ℤ) * y) : ℝ))) =
      ∑ i, ∑ j, a i * conj (a j) * (Complex.exp (Complex.I * (2 * Real.pi / side * (((modes j).1 - (modes i).1 : ℤ) * x) : ℝ)) *
        ∫ y in (0 : ℝ)..side, Complex.exp (Complex.I * (2 * Real.pi / side * (((modes j).2 - (modes i).2 : ℤ) * y) : ℝ))) := by
    rw [intervalIntegral.integral_finsetSum fun i _ => (continuous_finsetSum _ fun j _ => cont i j x).intervalIntegrable _ _]
    refine sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => (cont i j x).intervalIntegrable _ _]
    exact sum_congr rfl fun j _ => by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [inner]
  have cont2 (i j : Fin n) (c : ℂ) : Continuous fun x : ℝ => a i * conj (a j) *
      (Complex.exp (Complex.I * (2 * Real.pi / side * (((modes j).1 - (modes i).1 : ℤ) * x) : ℝ)) * c) := by fun_prop
  rw [intervalIntegral.integral_finsetSum fun i _ => (continuous_finsetSum _ fun j _ => cont2 i j _).intervalIntegrable _ _, size, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (cont2 i j _).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, turns_cancel hs, sub_eq_zero]
  rw [sum_eq_single i]
  · simp only [ite_true, Complex.ofReal_pow]; rw [mul_comm (a i), conj_mul]; ring
  · intro j _ hj
    have : ¬((modes j).1 = (modes i).1 ∧ (modes j).2 = (modes i).2) := fun h => hj (hm (Prod.ext h.1 h.2))
    by_cases h1 : (modes j).1 = (modes i).1 <;> by_cases h2 : (modes j).2 = (modes i).2 <;> simp_all
  · simp

/-- **How often a place is taken**: with `k` directions of length 1 used up, a place drawn anywhere on the square is taken with the chance `(n − k)/n`. At one
place the chance is that of a random number below `1 − used/n`. -/
theorem mean_room {side : ℝ} (hs : side ≠ 0) {modes : Fin n → ℤ × ℤ} (hm : Function.Injective modes) (e : ℕ → Fin n → ℂ) (k : ℕ)
    (he : ∀ i < k, size (e i) = 1) : (1 / (side : ℂ) ^ 2) * ∫ x in (0 : ℝ)..side, ∫ y in (0 : ℝ)..side,
      ((n - ∑ i ∈ range k, ‖dot (e i) (wave side modes x y)‖ ^ 2 : ℝ) : ℂ) = n - k := by
  have c1 (i : ℕ) (x : ℝ) : Continuous fun y : ℝ => ((‖dot (e i) (wave side modes x y)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dot, wave]; fun_prop
  have c2 (i : ℕ) : Continuous fun x : ℝ => ∫ y in (0 : ℝ)..side, ((‖dot (e i) (wave side modes x y)‖ ^ 2 : ℝ) : ℂ) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
    simp only [dot, wave, Function.uncurry_def]; fun_prop
  have hS : (side : ℂ) ≠ 0 := by exact_mod_cast hs
  have inner (x : ℝ) : ∫ y in (0 : ℝ)..side, ((n - ∑ i ∈ range k, ‖dot (e i) (wave side modes x y)‖ ^ 2 : ℝ) : ℂ) =
      side * n - ∑ i ∈ range k, ∫ y in (0 : ℝ)..side, ((‖dot (e i) (wave side modes x y)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_finsetSum fun i _ => (c1 i x).intervalIntegrable _ _]
    simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_natCast]
    rw [intervalIntegral.integral_sub (by simp) ((continuous_finsetSum _ fun i _ => c1 i x).intervalIntegrable _ _)]
    simp
  simp only [inner]
  rw [intervalIntegral.integral_sub (by simp) ((continuous_finsetSum _ fun i _ => c2 i).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum fun i _ => (c2 i).intervalIntegrable _ _, sum_congr rfl fun i hi => by rw [mean_dot hs hm, he i (mem_range.1 hi)]]
  simp
  field_simp

theorem falling (n : ℕ) : ∏ k ∈ range n, ((n : ℝ) - k) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ', Nat.factorial_succ]; push_cast; rw [← ih]; simp [mul_comm]

/-- **The places come with the chance of the determinant.** Each place is taken with the chance `1 − used/n`, which is `(n − used)/(n − k)` times what it is on
average, and the product of these over all atoms is `|det|²/n!`: the square of the wave of `n` fermions in these states, against places drawn anywhere. -/
theorem slater (side : ℝ) (modes : Fin n → ℤ × ℤ) (at_ : ℕ → ℝ × ℝ) (hv : ∀ k, v k = wave side modes (at_ k).1 (at_ k).2)
    (h : Taken e v) (hr : ∀ k < n, used e v k < n) :
    ∏ k ∈ range n, ((1 - used e v k / n) / ((n - k : ℝ) / n)) = ‖(of fun k j : Fin n => v k j).det‖ ^ 2 / n.factorial := by
  have size_v (k : ℕ) : size (v k) = n := by rw [hv, wave_size]
  have left : ∀ k < n, size (rest e v k) ≠ 0 := by
    intro k hk h0
    -- nothing left would mean that all of `v` had been used up
    have e2 : ∀ j, v k j = ∑ i ∈ range k, dot (e i) (v k) * e i j := by
      intro j
      have := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ‖rest e v k j‖).1 h0 j (mem_univ j)
      have : rest e v k j = 0 := by simpa using this
      rw [rest] at this; linear_combination this
    have e3 : (size (v k) : ℂ) = (used e v k : ℂ) := by
      rw [← dot_self]
      calc dot (v k) (v k) = ∑ i ∈ range k, dot (e i) (v k) * dot (v k) (e i) := by
            conv_lhs => rw [dot]
            rw [sum_congr rfl fun j _ => by rw [show conj (v k j) * v k j = conj (v k j) * ∑ i ∈ range k, dot (e i) (v k) * e i j by rw [← e2 j]]]
            simp only [mul_sum]; rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [dot, dot, mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by
            rw [used]; push_cast
            exact sum_congr rfl fun i _ => by rw [← dot_conj (e i) (v k), mul_comm, conj_mul]
    have : size (v k) = used e v k := by exact_mod_cast e3
    rw [size_v] at this
    exact absurd this (hr k hk).ne'
  rw [← square_root h left, ← falling, ← prod_div_distrib]
  refine prod_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have : (n : ℝ) - k ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hk.ne')
  rw [size_v]; field_simp

end QMKitChecks.Fermions
