/-
The largest value of a Bell test that a state of two spins allows, as `bell` in `demos/parts/gravity.js` works it out.
-/
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
/-!
# The Bell test

`bell` makes a table `T` of the nine means of `X`, `Y` and `Z` on either side, and gives twice the root of the two largest eigenvalues of `TᵀT` together.

* `bell_bound` : no four settings give a larger `S`.
* `bell_reached` : some give just that.

So the number is the largest `S` over all settings, for any table of means whatever. That a state has the mean `a·T b` for the settings `a` and `b` is how the table is made.
-/

namespace QMKitChecks.BellTest

open Matrix

/-! ### The Bell test -/

section bell
variable (T : Matrix (Fin 3) (Fin 3) ℝ)

/-- `S` for the settings `a`, `a'` of one side and `b`, `b'` of the other. -/
def S (a a' b b' : Fin 3 → ℝ) : ℝ := a ⬝ᵥ T *ᵥ b + a ⬝ᵥ T *ᵥ b' + a' ⬝ᵥ T *ᵥ b - a' ⬝ᵥ T *ᵥ b'

variable {T}

lemma dot_le {a v : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) : a ⬝ᵥ v ≤ √(v ⬝ᵥ v) := by
  refine Real.le_sqrt_of_sq_le ?_
  simp only [dotProduct, Fin.sum_univ_three] at *
  nlinarith [sq_nonneg (a 0 * v 1 - a 1 * v 0), sq_nonneg (a 0 * v 2 - a 2 * v 0), sq_nonneg (a 1 * v 2 - a 2 * v 1)]

/-- The length of `T v`, by the eigenvalues. -/
lemma long {Q : Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 3 → ℝ} (hT : Tᵀ * T = Qᵀ * diagonal u * Q) (v : Fin 3 → ℝ) : (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = ∑ i, u i * (Q *ᵥ v) i ^ 2 := by
  have e : (T *ᵥ v) ⬝ᵥ (T *ᵥ v) = v ⬝ᵥ (Tᵀ * T) *ᵥ v := by rw [← mulVec_mulVec, dotProduct_mulVec v, vecMul_transpose]
  rw [e, hT, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring

/-- Two directions at right angles have between them no more than the two largest eigenvalues. -/
lemma two_largest {u : Fin 3 → ℝ} (h1 : u 0 ≤ u 1) (h2 : u 1 ≤ u 2) (p m : Fin 3 → ℝ) (pm : p ⬝ᵥ m = 0) :
    (m ⬝ᵥ m) * ∑ i, u i * p i ^ 2 + (p ⬝ᵥ p) * ∑ i, u i * m i ^ 2 ≤ (p ⬝ᵥ p) * (m ⬝ᵥ m) * (u 2 + u 1) := by
  simp only [dotProduct, Fin.sum_univ_three] at pm ⊢
  generalize p 0 = p0 at *; generalize p 1 = p1 at *; generalize p 2 = p2 at *
  generalize m 0 = m0 at *; generalize m 1 = m1 at *; generalize m 2 = m2 at *
  generalize u 0 = u0 at *; generalize u 1 = u1 at *; generalize u 2 = u2 at *
  have e : (p0 * p0 + p1 * p1 + p2 * p2) * (m0 * m0 + m1 * m1 + m2 * m2) * (u2 + u1)
      - ((m0 * m0 + m1 * m1 + m2 * m2) * (u0 * p0 ^ 2 + u1 * p1 ^ 2 + u2 * p2 ^ 2) + (p0 * p0 + p1 * p1 + p2 * p2) * (u0 * m0 ^ 2 + u1 * m1 ^ 2 + u2 * m2 ^ 2))
      = (u1 - u0) * (p0 ^ 2 * (m0 * m0 + m1 * m1 + m2 * m2) + m0 ^ 2 * (p0 * p0 + p1 * p1 + p2 * p2)) + (u2 - u1) * (p0 * m1 - p1 * m0) ^ 2 := by
    linear_combination (u2 - u1) * (p0 * m0 + p1 * m1 - p2 * m2) * pm
  have a : 0 ≤ (u1 - u0) * (p0 ^ 2 * (m0 * m0 + m1 * m1 + m2 * m2) + m0 ^ 2 * (p0 * p0 + p1 * p1 + p2 * p2)) := by
    refine mul_nonneg (sub_nonneg.2 h1) ?_
    have := mul_self_nonneg m0; have := mul_self_nonneg m1; have := mul_self_nonneg m2; have := mul_self_nonneg p0; have := mul_self_nonneg p1; have := mul_self_nonneg p2
    positivity
  have b : 0 ≤ (u2 - u1) * (p0 * m1 - p1 * m0) ^ 2 := mul_nonneg (sub_nonneg.2 h2) (sq_nonneg _)
  linarith

/-- Two roots together, by Cauchy and Schwarz. -/
lemma two_roots {A B P M w : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (P0 : 0 ≤ P) (M0 : 0 ≤ M) (four : P + M = 4) (aP : A ≤ P * w) (bM : B ≤ M * w) (key : M * A + P * B ≤ P * M * w) :
    √A + √B ≤ 2 * √w := by
  have x2 := Real.sq_sqrt A0; have y2 := Real.sq_sqrt B0
  have x0 := Real.sqrt_nonneg A; have y0 := Real.sqrt_nonneg B
  generalize √A = x at *; generalize √B = y at *
  have goal : (x + y) ^ 2 ≤ 4 * w := by
    rcases P0.eq_or_lt with z | pos
    · subst z
      have : A = 0 := le_antisymm (by linarith) A0
      have x00 : x = 0 := by rw [this] at x2; exact pow_eq_zero_iff two_ne_zero |>.1 x2
      rw [x00, zero_add, y2, ← four]; linarith
    · rcases M0.eq_or_lt with z | mos
      · subst z
        have : B = 0 := le_antisymm (by linarith) B0
        have y00 : y = 0 := by rw [this] at y2; exact pow_eq_zero_iff two_ne_zero |>.1 y2
        rw [y00, add_zero, x2, ← four]; linarith
      · have h : P * M * (x + y) ^ 2 ≤ P * M * (4 * w) := by
          have : 4 * (M * A + P * B) - P * M * (x + y) ^ 2 = (M * x - P * y) ^ 2 := by rw [← four, ← x2, ← y2]; ring
          nlinarith [sq_nonneg (M * x - P * y)]
        exact le_of_mul_le_mul_left h (mul_pos pos mos)
  calc x + y ≤ √(4 * w) := Real.le_sqrt_of_sq_le goal
    _ = 2 * √w := by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **No settings give more than `bell`**: `u` are the eigenvalues of `TᵀT` in rising order and `Q` has its eigenvectors as rows, as `eigh` finds them, and `S` is at most twice the root of the two
largest together. -/
theorem bell_bound {Q : Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 3 → ℝ} (hQ : Qᵀ * Q = 1) (hT : Tᵀ * T = Qᵀ * diagonal u * Q) (h0 : 0 ≤ u 0) (h1 : u 0 ≤ u 1) (h2 : u 1 ≤ u 2)
    {a a' b b' : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) (ha' : a' ⬝ᵥ a' = 1) (hb : b ⬝ᵥ b = 1) (hb' : b' ⬝ᵥ b' = 1) : S T a a' b b' ≤ 2 * √(u 2 + u 1) := by
  have keep (v w : Fin 3 → ℝ) : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ w) = v ⬝ᵥ w := by rw [dotProduct_mulVec, vecMul_mulVec, hQ, vecMul_one]
  set p := Q *ᵥ (b + b') with hp
  set m := Q *ᵥ (b - b') with hm
  have pp : p ⬝ᵥ p = 2 + 2 * (b ⬝ᵥ b') := by rw [hp, keep]; simp only [add_dotProduct, dotProduct_add, hb, hb', dotProduct_comm b' b]; ring
  have mm : m ⬝ᵥ m = 2 - 2 * (b ⬝ᵥ b') := by rw [hm, keep]; simp only [sub_dotProduct, dotProduct_sub, hb, hb', dotProduct_comm b' b]; ring
  have pm : p ⬝ᵥ m = 0 := by rw [hp, hm, keep]; simp only [add_dotProduct, dotProduct_sub, hb, hb', dotProduct_comm b' b]; ring
  have lp := long hT (b + b'); have lm := long hT (b - b')
  rw [← hp] at lp; rw [← hm] at lm
  have s : S T a a' b b' ≤ √((T *ᵥ (b + b')) ⬝ᵥ (T *ᵥ (b + b'))) + √((T *ᵥ (b - b')) ⬝ᵥ (T *ᵥ (b - b'))) := by
    have e : S T a a' b b' = a ⬝ᵥ T *ᵥ (b + b') + a' ⬝ᵥ T *ᵥ (b - b') := by rw [S, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub]; ring
    rw [e]; exact add_le_add (dot_le ha) (dot_le ha')
  refine s.trans ?_
  rw [lp, lm]
  have key := two_largest h1 h2 p m pm
  have alone' (v : Fin 3 → ℝ) : ∑ i, u i * v i ^ 2 ≤ u 2 * (v ⬝ᵥ v) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [mul_nonneg (sub_nonneg.2 (h1.trans h2)) (sq_nonneg (v 0)), mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (v 1))]
  have up : ∀ i, 0 ≤ u i := fun i => by fin_cases i; exacts [h0, h0.trans h1, (h0.trans h1).trans h2]
  have pos (v : Fin 3 → ℝ) : 0 ≤ ∑ i, u i * v i ^ 2 := Finset.sum_nonneg fun i _ => mul_nonneg (up i) (sq_nonneg _)
  have self (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have w (P : ℝ) (hP : 0 ≤ P) : u 2 * P ≤ P * (u 2 + u 1) := by nlinarith [mul_nonneg hP (up 1)]
  exact two_roots (pos p) (pos m) (self p) (self m) (by rw [pp, mm]; ring) ((alone' p).trans (w _ (self p))) ((alone' m).trans (w _ (self m))) key

/-- A unit vector along any vector. -/
lemma along (v : Fin 3 → ℝ) : ∃ a : Fin 3 → ℝ, a ⬝ᵥ a = 1 ∧ a ⬝ᵥ v = √(v ⬝ᵥ v) := by
  by_cases h : v ⬝ᵥ v = 0
  · refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    have : v = 0 := _root_.dotProduct_self_eq_zero.1 h
    simp [this]
  · have p : 0 < v ⬝ᵥ v := lt_of_le_of_ne (by simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm h)
    have r := (Real.sqrt_pos.2 p).ne'
    have s := Real.mul_self_sqrt p.le
    refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; field_simp; rw [sq]; exact s.symm
    · rw [smul_dotProduct, smul_eq_mul, inv_mul_eq_div, div_eq_iff r]; exact s.symm

/-- **And some settings give just that**, so `bell` is the largest `S` there is. -/
theorem bell_reached {Q : Matrix (Fin 3) (Fin 3) ℝ} {u : Fin 3 → ℝ} (hQ : Q * Qᵀ = 1) (hT : Tᵀ * T = Qᵀ * diagonal u * Q) (h1 : 0 ≤ u 1) (h2 : 0 ≤ u 2) :
    ∃ a a' b b' : Fin 3 → ℝ, a ⬝ᵥ a = 1 ∧ a' ⬝ᵥ a' = 1 ∧ b ⬝ᵥ b = 1 ∧ b' ⬝ᵥ b' = 1 ∧ S T a a' b b' = 2 * √(u 2 + u 1) := by
  obtain ⟨a, ha, av⟩ := along (T *ᵥ Q 2)
  obtain ⟨a', ha', av'⟩ := along (T *ᵥ Q 1)
  have rows (i j : Fin 3) : Q i ⬝ᵥ Q j = if i = j then 1 else 0 := by
    have := congrFun (congrFun hQ i) j; rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have image (i : Fin 3) : Q *ᵥ Q i = Pi.single i 1 := by
    funext j; rw [mulVec, rows, Pi.single_apply]
  have len (i : Fin 3) : (T *ᵥ Q i) ⬝ᵥ (T *ᵥ Q i) = u i := by rw [long hT, image]; simp [Pi.single_apply]
  rw [len] at av av'
  -- how far to either side of the best direction
  obtain ⟨c, s, cs, cu, su⟩ : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ √(u 2) = c * √(u 2 + u 1) ∧ √(u 1) = s * √(u 2 + u 1) := by
    by_cases z : u 2 + u 1 = 0
    · have z1 : u 1 = 0 := by linarith
      have z2 : u 2 = 0 := by linarith
      exact ⟨1, 0, by norm_num, by simp [z1, z2], by simp [z1]⟩
    · have p : 0 < u 2 + u 1 := lt_of_le_of_ne (add_nonneg h2 h1) (Ne.symm z)
      have r := (Real.sqrt_pos.2 p).ne'
      refine ⟨√(u 2) / √(u 2 + u 1), √(u 1) / √(u 2 + u 1), ?_, by field_simp, by field_simp⟩
      rw [div_pow, div_pow, Real.sq_sqrt h2, Real.sq_sqrt h1, Real.sq_sqrt p.le, ← add_div, div_self z]
  have unit (t : ℝ) (ht : c ^ 2 + t ^ 2 = 1) : (c • Q 2 + t • Q 1) ⬝ᵥ (c • Q 2 + t • Q 1) = 1 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, rows, smul_eq_mul]
    simp only [show ¬((2 : Fin 3) = 1) by decide, show ¬((1 : Fin 3) = 2) by decide, ite_true, ite_false]; linear_combination ht
  refine ⟨a, a', c • Q 2 + s • Q 1, c • Q 2 + (-s) • Q 1, ha, ha', unit s cs, unit (-s) (by rw [neg_sq]; exact cs), ?_⟩
  have rr := Real.sq_sqrt (add_nonneg h2 h1)
  simp only [S, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, av, av']
  rw [cu, su]; linear_combination 2 * √(u 2 + u 1) * cs

end bell

end QMKitChecks.BellTest
