/-
The matrices of `scatter.piecewise`: what is reflected and what gets through adds up to 1.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Steps, wells and barriers in a row

`scatter.piecewise` takes `ψ` and `ψ'` across each region with a matrix, multiplies these, and reads `r` and `t` off the product. A wave of the size 1 comes from
the left with the wave number `k`, and what gets through has the wave number `kout`, which is imaginary if the energy is below the potential there.

* `region_det`, `region_real` : the matrix of a region has the determinant 1, and real entries even where the wave number is imaginary.
* `region_solves` : it carries a solution of `ψ'' = -q² ψ` along.
* `matching` : `r` and `t` of the code are the ones for which the wave and its slope have no jump anywhere, and there are no others (`matching_unique`). The code
  takes `t` from the determinant and not from the wave at the end.
* `den_ne` : nothing is divided by 0.
* `flux` : `R + T = 1`, for any number of regions, with `T = (kout / k) |t|²`.
* `all_back` : if nothing can get out on the right, `R = 1`.
-/

namespace QMKitChecks.Transfer

open Complex Matrix
open scoped ComplexConjugate

/-- `sin(q d) / q`, and `d` where `q` is 0. -/
noncomputable def sincD (q : ℂ) (d : ℝ) : ℂ := if q = 0 then d else sin (q * d) / q

/-- The matrix of a region of the width `d`, for `(ψ, ψ')`. -/
noncomputable def region (q : ℂ) (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![cos (q * d), sincD q d; -q * q * sincD q d, cos (q * d)]

/-- All regions between the first edge and the last, the first one on the right. -/
noncomputable def total : List (ℂ × ℝ) → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | (q, d) :: rest => total rest * region q d

lemma sincD_mul (q : ℂ) (d : ℝ) : q * sincD q d = sin (q * d) := by
  rw [sincD]; split_ifs with h
  · simp [h]
  · field_simp

theorem region_det (q : ℂ) (d : ℝ) : (region q d).det = 1 := by
  rw [region, det_fin_two_of]
  have h1 := sincD_mul q d
  have h2 := sin_sq_add_cos_sq (q * d)
  linear_combination h2 + (sin (q * d) + q * sincD q d) * h1

/-- If `q²` is real, as `2m(E - V)/ħ²` is, so are the entries. -/
theorem region_real {q : ℂ} (hq : conj (q ^ 2) = q ^ 2) (d : ℝ) (i j : Fin 2) : conj (region q d i j) = region q d i j := by
  rw [map_pow] at hq
  have h1 : conj (cos (q * d)) = cos (q * d) := by
    rw [← cos_conj, map_mul, conj_ofReal]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with h | h
    · rw [h]
    · rw [h, neg_mul, cos_neg]
  have h2 : conj (sincD q d) = sincD q d := by
    rw [sincD]; split_ifs with h0
    · exact conj_ofReal d
    · rw [map_div₀, ← sin_conj, map_mul, conj_ofReal]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with h | h
      · rw [h]
      · rw [h, neg_mul, sin_neg, neg_div_neg_eq]
  have h3 : conj (-q * q * sincD q d) = -q * q * sincD q d := by
    rw [map_mul, h2, show conj (-q * q) = -(conj q ^ 2) by simp; ring, hq]; ring
  fin_cases i <;> fin_cases j <;> simp only [region, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · exact h1
  · exact h2
  · exact h3
  · exact h1

/-- **A region carries a solution along**: the first number is `ψ` and the second its slope, and the slope of that is `-q² ψ`. -/
theorem region_solves (q : ℂ) (ψ ψ' : ℂ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => (region q u *ᵥ ![ψ, ψ']) 0) ((region q u *ᵥ ![ψ, ψ']) 1) u ∧
      HasDerivAt (fun u : ℝ => (region q u *ᵥ ![ψ, ψ']) 1) (-q ^ 2 * (region q u *ᵥ ![ψ, ψ']) 0) u ∧ region q 0 = 1 := by
  have d1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 u := by have := (hasDerivAt_id' u).ofReal_comp; rwa [ofReal_one] at this
  have du : HasDerivAt (fun u : ℝ => q * (u : ℂ)) q u := by have := d1.const_mul q; rwa [mul_one] at this
  have dc : HasDerivAt (fun u : ℝ => cos (q * u)) (-q * q * sincD q u) u := by
    refine (HasDerivAt.comp (h := fun u : ℝ => q * (u : ℂ)) (h₂ := Complex.cos) u (hasDerivAt_cos _) du).congr_deriv ?_
    rw [← sincD_mul]; ring
  have ds : HasDerivAt (fun u : ℝ => sincD q u) (cos (q * u)) u := by
    by_cases h : q = 0
    · simp only [sincD, h, ite_true, zero_mul, cos_zero]
      exact d1
    · simp only [sincD, h, ite_false]
      refine ((HasDerivAt.comp (h := fun u : ℝ => q * (u : ℂ)) (h₂ := Complex.sin) u (hasDerivAt_sin _) du).div_const q).congr_deriv ?_
      field_simp
  have e0 : ∀ u : ℝ, (region q u *ᵥ ![ψ, ψ']) 0 = cos (q * u) * ψ + sincD q u * ψ' := fun u => by simp [region, mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : ∀ u : ℝ, (region q u *ᵥ ![ψ, ψ']) 1 = -q * q * sincD q u * ψ + cos (q * u) * ψ' := fun u => by simp [region, mulVec, dotProduct, Fin.sum_univ_two]
  simp only [e0, e1]
  refine ⟨(dc.mul_const ψ).add (ds.mul_const ψ'), (((ds.const_mul (-q * q)).mul_const ψ).add (dc.mul_const ψ')).congr_deriv (by ring), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [region, sincD]

/-! ### The product -/

/-- All of them together have the determinant 1, and real entries. -/
theorem total_good {l : List (ℂ × ℝ)} (hl : ∀ e ∈ l, conj (e.1 ^ 2) = e.1 ^ 2) :
    (total l).det = 1 ∧ ∀ i j, conj (total l i j) = total l i j := by
  induction l with
  | nil => refine ⟨det_one, fun i j => ?_⟩; simp only [total, Matrix.one_apply]; split_ifs <;> simp
  | cons e rest ih =>
    obtain ⟨h1, h2⟩ := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    obtain ⟨q, d⟩ := e
    refine ⟨by rw [total, det_mul, h1, region_det, one_mul], fun i j => ?_⟩
    rw [total, Matrix.mul_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, h2, region_real (hl (q, d) List.mem_cons_self)]

/-- So it is four real numbers `a, b; c, d` with `ad - bc = 1`. -/
lemma total_entries {l : List (ℂ × ℝ)} (hl : ∀ e ∈ l, conj (e.1 ^ 2) = e.1 ^ 2) :
    ∃ a b c d : ℝ, total l = !![(a : ℂ), b; c, d] ∧ a * d - b * c = 1 := by
  obtain ⟨h1, h2⟩ := total_good hl
  choose r hr using fun i j => conj_eq_iff_real.mp (h2 i j)
  refine ⟨r 0 0, r 0 1, r 1 0, r 1 1, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [hr]
  · rw [det_fin_two, hr, hr, hr, hr] at h1
    exact_mod_cast h1

/-! ### What the code makes of it -/

section waves
variable (M : Matrix (Fin 2) (Fin 2) ℂ) (k : ℝ) (kout : ℂ)

/-- `num` and `den` in `Piecewise.solve`. -/
noncomputable def num : ℂ := M 1 0 + I * k * M 1 1 - I * kout * M 0 0 + kout * k * M 0 1
noncomputable def den : ℂ := I * kout * M 0 0 + kout * k * M 0 1 - M 1 0 + I * k * M 1 1

/-- The amplitudes of what comes back and of what gets through. -/
noncomputable def refl : ℂ := num M k kout / den M k kout
noncomputable def trans : ℂ := 2 * (I * k) / den M k kout

variable {M k kout}

/-- **The wave has no jump**, nor has its slope: `1 + r` and `ik(1 - r)` at the first edge become `t` and `i kout t` at the last. -/
theorem matching (hM : M.det = 1) (h : den M k kout ≠ 0) :
    M *ᵥ ![1 + refl M k kout, I * k * (1 - refl M k kout)] = ![trans M k kout, I * kout * trans M k kout] := by
  rw [det_fin_two] at hM
  have hI : I * I = -1 := I_mul_I
  ext i
  fin_cases i
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, cons_val_zero, cons_val_one, Fin.isValue]
    rw [refl, trans]; field_simp; rw [num, den]
    linear_combination 2 * I * k * hM + (2 * M 0 1 * k * kout * M 0 0) * hI
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, cons_val_zero, cons_val_one, Fin.isValue]
    rw [refl, trans]; field_simp; rw [num, den]
    linear_combination 2 * I * k * (I * kout) * hM + 2 * M 1 0 * M 0 1 * kout * k * hI

/-- No other `r` and `t` do that. -/
theorem matching_unique (hM : M.det = 1) (h : den M k kout ≠ 0) {r t : ℂ} (hrt : M *ᵥ ![1 + r, I * k * (1 - r)] = ![t, I * kout * t]) :
    r = refl M k kout ∧ t = trans M k kout := by
  have h0 := congrFun hrt 0
  have h1 := congrFun hrt 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, Fin.isValue] at h0 h1
  rw [det_fin_two] at hM
  have hr : r = refl M k kout := by
    rw [refl, eq_div_iff h, num, den]
    linear_combination I * kout * h0 - h1 + (r - 1) * kout * k * M 0 1 * I_mul_I
  refine ⟨hr, ?_⟩
  have := congrFun (matching (kout := kout) (k := k) (M := M) (by rw [det_fin_two]; exact hM) h) 0
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, Fin.isValue] at this
  rw [← h0, hr, this]

end waves

/-- **Nothing is divided by 0**, whether the wave can get out on the right or not. -/
theorem den_ne {l : List (ℂ × ℝ)} (hl : ∀ e ∈ l, conj (e.1 ^ 2) = e.1 ^ 2) {k : ℝ} (hk : 0 < k) {kout : ℂ}
    (ho : (∃ q : ℝ, 0 ≤ q ∧ kout = q) ∨ ∃ κ : ℝ, 0 ≤ κ ∧ kout = I * κ) : den (total l) k kout ≠ 0 := by
  obtain ⟨a, b, c, d, hM, hdet⟩ := total_entries hl
  intro h
  rw [den, hM] at h
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.isValue] at h
  rcases ho with ⟨q, hq, rfl⟩ | ⟨κ, hκ, rfl⟩
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    -- then the determinant would not be positive
    have h1 : c = q * k * b := by linarith
    have h2 : k * (a * d - b * c) = -(q * a ^ 2 + q * (k * b) ^ 2) := by rw [h1]; linear_combination a * him
    rw [hdet, mul_one] at h2
    have : 0 ≤ q * a ^ 2 + q * (k * b) ^ 2 := by positivity
    linarith
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    have h1 : c = -(κ * a) := by linarith
    have h2 : k * (d + κ * b) = 0 := by linarith
    have h3 : d = -(κ * b) := by have := (mul_eq_zero.mp h2).resolve_left hk.ne'; linarith
    rw [h1, h3] at hdet
    linarith

/-- **What comes back and what gets through add up to 1**, for any number of steps, wells and barriers. -/
theorem flux {l : List (ℂ × ℝ)} (hl : ∀ e ∈ l, conj (e.1 ^ 2) = e.1 ^ 2) {k q : ℝ} (hk : 0 < k) (hq : 0 ≤ q) :
    normSq (refl (total l) k q) + q / k * normSq (trans (total l) k q) = 1 := by
  have hd := den_ne hl hk (kout := q) (.inl ⟨q, hq, rfl⟩)
  obtain ⟨a, b, c, d, hM, hdet⟩ := total_entries hl
  have e1 : normSq (num (total l) k q) = (c + q * k * b) ^ 2 + (k * d - q * a) ^ 2 := by
    rw [num, hM]; simp [normSq_apply]; ring
  have e2 : normSq (den (total l) k q) = (q * k * b - c) ^ 2 + (q * a + k * d) ^ 2 := by
    rw [den, hM]; simp [normSq_apply]; ring
  have e3 : normSq (2 * (I * (k : ℂ))) = 4 * k ^ 2 := by simp [normSq_apply]; ring
  have hD : normSq (den (total l) k q) ≠ 0 := normSq_eq_zero.not.mpr hd
  rw [refl, trans, normSq_div, normSq_div, e3, e1]
  rw [e2] at hD ⊢
  field_simp
  linear_combination -4 * q * k * hdet

/-- **If nothing can get out on the right, all of it comes back.** -/
theorem all_back {l : List (ℂ × ℝ)} (hl : ∀ e ∈ l, conj (e.1 ^ 2) = e.1 ^ 2) {k κ : ℝ} (hk : 0 < k) (hκ : 0 ≤ κ) : normSq (refl (total l) k (I * κ)) = 1 := by
  have hd := den_ne hl hk (kout := I * κ) (.inr ⟨κ, hκ, rfl⟩)
  obtain ⟨a, b, c, d, hM, hdet⟩ := total_entries hl
  have hD : normSq (den (total l) k (I * κ)) ≠ 0 := normSq_eq_zero.not.mpr hd
  rw [refl, normSq_div, div_eq_one_iff_eq hD, num, den, hM]
  simp [normSq_apply]; ring

end QMKitChecks.Transfer
