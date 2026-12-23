/-
The discrete Fourier transform that QMKit's grids and split-step kernels are built on.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.BigOperators

/-!
# The unnormalised DFT, its inverse, and Parseval

`dft` is the sum that `fft` in `js/qmkit.js` documents, `X_m = Σ_j x_j e^{-2πi jm/n}`, which is also
NumPy's convention; `idft` carries the `1/n`. Nothing here is about *how* a fast transform gets the
sum (radix 2, radix 4 and Bluestein are not modelled).
-/

namespace QMKitChecks

open Complex Finset
open scoped Real ComplexConjugate

variable {n : ℕ}

/-- `X_m = Σ_j x_j e^{-2πi jm/n}`. -/
noncomputable def dft (x : Fin n → ℂ) (m : Fin n) : ℂ :=
  ∑ j : Fin n, x j * exp (-(2 * π * I * (j : ℕ) * (m : ℕ) / n))

/-- `x_j = (1/n) Σ_m X_m e^{2πi jm/n}`. -/
noncomputable def idft (X : Fin n → ℂ) (j : Fin n) : ℂ :=
  (1 / n : ℂ) * ∑ m : Fin n, X m * exp (2 * π * I * (j : ℕ) * (m : ℕ) / n)

/-- `Σ_j |x_j|²`, without the cell size. -/
noncomputable def sumSq {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ j, normSq (x j)

/-- `e^{2πi a/n}` only depends on `a` modulo `n`. -/
lemma exp_two_pi_congr (hn : n ≠ 0) {a b : ℤ} (h : (n : ℤ) ∣ a - b) :
    exp (2 * π * I * a / n) = exp (2 * π * I * b / n) := by
  obtain ⟨q, hq⟩ := h
  rw [exp_eq_exp_iff_exists_int]
  refine ⟨q, ?_⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have ha : (a : ℂ) = b + n * q := by
    have : a = b + n * q := by linarith
    exact_mod_cast this
  rw [ha]
  field_simp

/-- A full turn of roots of unity adds up to zero, unless they are all one. -/
lemma sum_roots (hn : n ≠ 0) (d : ℤ) :
    ∑ j : Fin n, exp (2 * π * I * (j : ℕ) * d / n) = if (n : ℤ) ∣ d then (n : ℂ) else 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hp : ∀ j : ℕ, exp (2 * π * I * j * d / n) = exp (2 * π * I * d / n) ^ j := by
    intro j
    rw [← exp_nat_mul]
    congr 1
    ring
  simp_rw [hp]
  rw [Fin.sum_univ_eq_sum_range (fun j => exp (2 * π * I * d / n) ^ j) n]
  split_ifs with h
  · have : exp (2 * π * I * d / n) = 1 := by
      have := exp_two_pi_congr (n := n) hn (a := d) (b := 0) (by simpa using h)
      simpa using this
    simp [this]
  · have hne : exp (2 * π * I * d / n) ≠ 1 := by
      intro h1
      rw [exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      apply h
      refine ⟨q, ?_⟩
      have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
      field_simp at hq
      exact_mod_cast hq
    have hpow : exp (2 * π * I * d / n) ^ n = 1 := by
      rw [← exp_nat_mul, exp_eq_one_iff]
      exact ⟨d, by field_simp⟩
    have := mul_neg_geom_sum (exp (2 * π * I * d / n)) n
    rw [hpow, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Two rows of the transform are orthogonal unless they are the same row. -/
lemma sum_rows (hn : n ≠ 0) (a b : Fin n) :
    ∑ j : Fin n, exp (2 * π * I * (j : ℕ) * (a : ℕ) / n) * exp (-(2 * π * I * (j : ℕ) * (b : ℕ) / n))
      = if a = b then (n : ℂ) else 0 := by
  have h : ∀ j : Fin n, exp (2 * π * I * (j : ℕ) * (a : ℕ) / n)
      * exp (-(2 * π * I * (j : ℕ) * (b : ℕ) / n))
      = exp (2 * π * I * (j : ℕ) * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) : ℤ) / n) := by
    intro j
    rw [← exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [sum_roots hn]
  have ha := a.isLt
  have hb := b.isLt
  congr 1
  rw [eq_iff_iff, Fin.ext_iff]
  constructor
  · rintro ⟨q, hq⟩
    have h1 : (n : ℤ) * q < n * 1 := by omega
    have h2 : (n : ℤ) * (-1) < n * q := by omega
    have hnpos : (0 : ℤ) < n := by omega
    have := lt_of_mul_lt_mul_left h1 hnpos.le
    have := lt_of_mul_lt_mul_left h2 hnpos.le
    have : q = 0 := by omega
    subst this
    omega
  · intro h
    simp [h]

/-- **Round trip.** `idft` undoes `dft`. -/
theorem idft_dft (x : Fin n → ℂ) : idft (dft x) = x := by
  funext j
  have hn : n ≠ 0 := (Fin.pos j).ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [idft, dft, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ i : Fin n, ∑ m : Fin n, x i * exp (-(2 * π * I * (i : ℕ) * (m : ℕ) / n))
      * exp (2 * π * I * (j : ℕ) * (m : ℕ) / n) = x i * if j = i then (n : ℂ) else 0 := by
    intro i
    rw [← sum_rows hn j i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_assoc, mul_comm (exp (-_))]
    congr 3 <;> ring_nf
  simp_rw [h]
  simp [mul_ite]
  field_simp

/-- **Round trip.** `dft` undoes `idft`. -/
theorem dft_idft (X : Fin n → ℂ) : dft (idft X) = X := by
  funext m
  have hn : n ≠ 0 := (Fin.pos m).ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [idft, dft, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ i : Fin n, ∑ j : Fin n, 1 / (n : ℂ) * (X i * exp (2 * π * I * (j : ℕ) * (i : ℕ) / n))
      * exp (-(2 * π * I * (j : ℕ) * (m : ℕ) / n))
      = 1 / n * X i * if i = m then (n : ℂ) else 0 := by
    intro i
    rw [← sum_rows hn i m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h]
  simp [mul_ite]
  field_simp

/-- The inverse as the code takes it: conjugate, transform forward, conjugate, divide by `n`. -/
theorem idft_eq_conj_dft_conj (X : Fin n → ℂ) (j : Fin n) :
    idft X j = conj (dft (fun m => conj (X m)) j) / n := by
  have h : ∑ m : Fin n, X m * exp (2 * π * I * (j : ℕ) * (m : ℕ) / n)
      = conj (dft (fun m => conj (X m)) j) := by
    simp only [dft, map_sum, map_mul, conj_conj]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← exp_conj]
    congr 2
    simp only [map_neg, map_div₀, map_mul, conj_I, conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [idft, h]
  ring

/-- **Parseval.** `Σ|X_m|² = n Σ|x_j|²`. -/
theorem sumSq_dft (x : Fin n → ℂ) : sumSq (dft x) = n * sumSq x := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [sumSq]
  have hn : n ≠ 0 := hpos.ne'
  have key : ∀ y : Fin n → ℂ, ((sumSq y : ℝ) : ℂ) = ∑ j, y j * conj (y j) := by
    intro y
    simp only [sumSq, ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_conj (y j)).symm
  have hc : ∀ i m : Fin n, conj (exp (-(2 * π * I * (i : ℕ) * (m : ℕ) / n)))
      = exp (2 * π * I * (i : ℕ) * (m : ℕ) / n) := by
    intro i m
    rw [← exp_conj]
    congr 1
    simp only [map_neg, map_div₀, map_mul, conj_I, conj_ofReal, map_natCast, map_ofNat]
    ring
  have : ((sumSq (dft x) : ℝ) : ℂ) = ((n * sumSq x : ℝ) : ℂ) := by
    push_cast
    rw [key, key]
    simp only [dft, map_sum, map_mul, hc, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have h : ∀ l : Fin n, ∑ m : Fin n, x i * exp (-(2 * π * I * (i : ℕ) * (m : ℕ) / n))
        * (conj (x l) * exp (2 * π * I * (l : ℕ) * (m : ℕ) / n))
        = x i * conj (x l) * if l = i then (n : ℂ) else 0 := by
      intro l
      rw [← sum_rows hn l i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [show 2 * π * I * ((m : ℕ) : ℂ) * ((l : ℕ) : ℂ) / n
          = 2 * π * I * ((l : ℕ) : ℂ) * ((m : ℕ) : ℂ) / n by ring,
        show 2 * π * I * ((m : ℕ) : ℂ) * ((i : ℕ) : ℂ) / n
          = 2 * π * I * ((i : ℕ) : ℂ) * ((m : ℕ) : ℂ) / n by ring]
      ring
    simp_rw [h]
    simp [mul_ite]
    ring
  exact_mod_cast this

/-- Parseval for the inverse. -/
theorem sumSq_idft (X : Fin n → ℂ) : n * sumSq (idft X) = sumSq X := by
  rw [← sumSq_dft, dft_idft]

end QMKitChecks

theorem broken_on_purpose : (1 : ℕ) = 2 := by sorry
