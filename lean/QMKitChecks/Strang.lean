/-
Error of the Strang splitting used by QMKit's `evolve1d` and `evolve2d`.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic.NoncommRing

/-!
# The Strang step is second order, with an explicit constant

One step of a split-step solver replaces `e^{t(A+B)}` by `e^{tA/2} e^{tB} e^{tA/2}`. For QMKit
`A = -iV/ħ` and `B = -iT/ħ`, both skew-adjoint, so every exponential here is unitary.

* `strang_error` : one step is wrong by at most
  `t³ (‖[A,[A,B]]‖/24 + ‖[B,[B,A]]‖/12)`.
* `strang_global_error` : `n` steps are wrong by at most `n` times that, so halving the step at a
  fixed total time divides the bound by four.

The setting is a real Banach algebra in which the three exponentials are contractions for every
real time (`Contractive`). `contractive_of_skewAdjoint` supplies that for skew-adjoint elements of
any C⋆-algebra, in particular for matrices. The operators are bounded: on a grid they always are,
in the continuum `T` is not.
-/

namespace QMKitChecks.Strang

open NormedSpace Set

section Growth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve that starts at zero and moves no faster than `C tᵏ` is within `C tᵏ⁺¹/(k+1)` of zero. -/
lemma norm_le_of_norm_deriv_le {f f' : ℝ → E} {C : ℝ} {k : ℕ} (h0 : f 0 = 0)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hb : ∀ t, 0 ≤ t → ‖f' t‖ ≤ C * t ^ k) {t : ℝ}
    (ht : 0 ≤ t) : ‖f t‖ ≤ C * t ^ (k + 1) / (k + 1) := by
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => C * s ^ (k + 1) / (k + 1)) (C * s ^ k) s := by
    intro s
    have h := ((hasDerivAt_pow (k + 1) s).const_mul C).div_const ((k : ℝ) + 1)
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    convert h using 1
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f) (f' := f') (a := 0) (b := t)
    (fun s _ => (hf s).continuousAt.continuousWithinAt) (fun s _ => (hf s).hasDerivWithinAt)
    (by simp [h0]) hB (fun s hs => hb s hs.1) ⟨ht, le_refl t⟩

end Growth

variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] [NormedAlgebra ℚ 𝔄] [CompleteSpace 𝔄]

/-- One Strang step: half of `A`, all of `B`, half of `A`. -/
noncomputable def strang (A B : 𝔄) (t : ℝ) : 𝔄 :=
  exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A)

/-- `e^{tX}` never lengthens anything, for `t` of either sign. -/
def Contractive (X : 𝔄) : Prop := ∀ t : ℝ, ‖exp (t • X)‖ ≤ 1

omit [CompleteSpace 𝔄] [NormedAlgebra ℚ 𝔄] in
lemma Contractive.neg {X : 𝔄} (h : Contractive X) : Contractive (-X) := by
  intro t
  have := h (-t)
  rwa [neg_smul, ← smul_neg] at this

omit [CompleteSpace 𝔄] [NormedAlgebra ℚ 𝔄] in
lemma Contractive.half {X : 𝔄} (h : Contractive X) : Contractive ((1 / 2 : ℝ) • X) := by
  intro t
  rw [smul_smul]
  exact h _

lemma exp_mul_exp_neg (X : 𝔄) (t : ℝ) : exp (t • X) * exp (t • (-X)) = 1 := by
  have h : Commute (t • X) (t • (-X)) := by
    rw [smul_neg]; exact (Commute.refl _).neg_right
  rw [← exp_add_of_commute h, smul_neg, add_neg_cancel, exp_zero]

lemma exp_neg_mul_exp (X : 𝔄) (t : ℝ) : exp (t • (-X)) * exp (t • X) = 1 := by
  simpa using exp_mul_exp_neg (-X) t

omit [CompleteSpace 𝔄] [NormedAlgebra ℚ 𝔄] in
/-- Conjugating by contractions does not increase the norm. -/
lemma norm_conj_le {X : 𝔄} (h : Contractive X) (Y : 𝔄) (t : ℝ) :
    ‖exp (t • X) * Y * exp (t • (-X))‖ ≤ ‖Y‖ := by
  calc ‖exp (t • X) * Y * exp (t • (-X))‖
      ≤ ‖exp (t • X)‖ * ‖Y‖ * ‖exp (t • (-X))‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖Y‖ * 1 := by
        gcongr
        · exact h t
        · exact h.neg t
    _ = ‖Y‖ := by ring

omit [NormedAlgebra ℚ 𝔄] in
/-- `d/dt e^{tX} Y e^{-tX} = e^{tX} [X, Y] e^{-tX}`. -/
lemma hasDerivAt_conj (X Y : 𝔄) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • X) * Y * exp (s • (-X)))
      (exp (t • X) * (X * Y - Y * X) * exp (t • (-X))) t := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).mul_const Y
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-X) t
  convert h1.mul h2 using 1
  noncomm_ring

/-- What is left over in the equation of motion of the step, with `a = A/2`. -/
private noncomputable def defect (a B : 𝔄) (t : ℝ) : 𝔄 :=
  B - exp (t • (-a)) * B * exp (t • (- -a)) + (exp (t • B) * a * exp (t • (-B)) - a)

omit [NormedAlgebra ℚ 𝔄] in
private lemma norm_defect_le {a B : 𝔄} (ha : Contractive a) (hB : Contractive B) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖defect a B t‖ ≤ (‖a * (a * B - B * a) - (a * B - B * a) * a‖
      + ‖B * (a * B - B * a) - (a * B - B * a) * B‖) * t ^ 2 / 2 := by
  set c := a * B - B * a with hc
  set K := ‖a * c - c * a‖ + ‖B * c - c * B‖ with hK
  -- the first derivative, and its own derivative
  let F₁ : ℝ → 𝔄 := fun s =>
    exp (s • (-a)) * c * exp (s • (- -a)) - exp (s • B) * c * exp (s • (-B))
  let F₂ : ℝ → 𝔄 := fun s =>
    exp (s • (-a)) * ((-a) * c - c * (-a)) * exp (s • (- -a))
      - exp (s • B) * (B * c - c * B) * exp (s • (-B))
  have hd : ∀ s, HasDerivAt (defect a B) (F₁ s) s := by
    intro s
    have h1 := (hasDerivAt_conj (-a) B s).const_sub B
    have h2 := (hasDerivAt_conj B a s).sub_const a
    refine (h1.add h2).congr_deriv ?_
    change _ = exp (s • (-a)) * (a * B - B * a) * exp (s • (- -a))
      - exp (s • B) * (a * B - B * a) * exp (s • (-B))
    noncomm_ring
  have hd' : ∀ s, HasDerivAt F₁ (F₂ s) s := fun s =>
    (hasDerivAt_conj (-a) c s).sub (hasDerivAt_conj B c s)
  have b2 : ∀ s : ℝ, 0 ≤ s → ‖F₂ s‖ ≤ K * s ^ 0 := by
    intro s _
    rw [pow_zero, mul_one]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_conj_le hB _ s))
    refine (norm_conj_le ha.neg _ s).trans (le_of_eq ?_)
    rw [show (-a) * c - c * (-a) = -(a * c - c * a) by noncomm_ring, norm_neg]
  have b1 : ∀ s : ℝ, 0 ≤ s → ‖F₁ s‖ ≤ K * s ^ 1 := by
    intro s hs
    have := norm_le_of_norm_deriv_le (f := F₁) (by simp [F₁]) hd' b2 hs
    simpa using this
  have := norm_le_of_norm_deriv_le (f := defect a B) (by simp [defect]) hd b1 ht
  convert this using 1
  norm_num

/-- **One Strang step.** With `[X, Y] = XY - YX`,
`‖e^{tA/2} e^{tB} e^{tA/2} - e^{t(A+B)}‖ ≤ t³ (‖[A,[A,B]]‖/24 + ‖[B,[A,B]]‖/12)`. -/
theorem strang_error {A B : 𝔄} (hA : Contractive A) (hB : Contractive B)
    (hAB : Contractive (A + B)) {t : ℝ} (ht : 0 ≤ t) :
    ‖strang A B t - exp (t • (A + B))‖ ≤
      t ^ 3 * (‖A * (A * B - B * A) - (A * B - B * A) * A‖ / 24
        + ‖B * (A * B - B * A) - (A * B - B * A) * B‖ / 12) := by
  set a : 𝔄 := (1 / 2 : ℝ) • A with ha'
  have ha : Contractive a := hA.half
  have hAa : A = a + a := by rw [ha', ← add_smul]; norm_num
  have hS : ∀ s : ℝ, strang A B s = exp (s • a) * exp (s • B) * exp (s • a) := by
    intro s
    rw [strang, ha', smul_smul, show s * (1 / 2) = s / 2 by ring]
  set L := A + B with hL
  -- the step seen from the exact motion
  let W : ℝ → 𝔄 := fun s => exp (s • (-L)) * (exp (s • a) * exp (s • B) * exp (s • a)) - 1
  let W' : ℝ → 𝔄 := fun s =>
    exp (s • (-L)) * (exp (s • a) * defect a B s * (exp (s • B) * exp (s • a)))
  have hW : ∀ s, HasDerivAt W (W' s) s := by
    intro s
    have e1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-L) s
    have e2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) a s
    have e3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) B s
    have e4 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) a s
    have h := (e1.mul ((e2.mul e3).mul e4)).sub_const 1
    refine h.congr_deriv ?_
    clear h e1 e2 e3 e4
    simp only [W', defect, neg_neg, Pi.mul_apply]
    have c1 : exp (s • a) * a = a * exp (s • a) :=
      (((Commute.refl a).smul_right s).exp_right).eq.symm
    have c2 : exp (s • B) * B = B * exp (s • B) :=
      (((Commute.refl B).smul_right s).exp_right).eq.symm
    have i1 : exp (s • a) * exp (s • (-a)) = 1 := exp_mul_exp_neg a s
    have i2 : exp (s • (-B)) * exp (s • B) = 1 := exp_neg_mul_exp B s
    generalize exp (s • a) = p at *
    generalize exp (s • (-a)) = p' at *
    generalize exp (s • B) = q at *
    generalize exp (s • (-B)) = q' at *
    generalize exp (s • (-L)) = u at *
    have key : p * (B - p' * B * p + (q * a * q' - a)) * (q * p)
        = p * B * q * p - B * (p * q * p) + p * q * a * p - p * a * q * p := by
      have x1 : p * (p' * B * p) * (q * p) = B * (p * q * p) := by
        rw [show p * (p' * B * p) * (q * p) = (p * p') * (B * p * q * p) by noncomm_ring, i1]
        noncomm_ring
      have x2 : p * (q * a * q') * (q * p) = p * q * a * p := by
        rw [show p * (q * a * q') * (q * p) = p * q * a * (q' * q) * p by noncomm_ring, i2]
        noncomm_ring
      calc p * (B - p' * B * p + (q * a * q' - a)) * (q * p)
          = p * B * (q * p) - p * (p' * B * p) * (q * p) + p * (q * a * q') * (q * p)
              - p * a * (q * p) := by noncomm_ring
        _ = _ := by rw [x1, x2]; noncomm_ring
    rw [key, hL, hAa]
    have e : p * a * q * p = a * p * q * p := by rw [c1]
    have z : p * B * q * p = p * (q * B) * p := by rw [c2]; noncomm_ring
    rw [z, ← sub_eq_zero]
    calc _ = u * (2 • (p * a * q * p) - 2 • (a * p * q * p)) := by noncomm_ring
      _ = 0 := by rw [e, sub_self, mul_zero]
  set K := ‖a * (a * B - B * a) - (a * B - B * a) * a‖
      + ‖B * (a * B - B * a) - (a * B - B * a) * B‖ with hK
  have hb : ∀ s : ℝ, 0 ≤ s → ‖W' s‖ ≤ K / 2 * s ^ 2 := by
    intro s hs
    have n1 : ‖exp (s • (-L))‖ ≤ 1 := hAB.neg s
    have n2 := ha s
    have n3 := hB s
    calc ‖W' s‖ ≤ ‖exp (s • (-L))‖ *
          (‖exp (s • a)‖ * ‖defect a B s‖ * (‖exp (s • B)‖ * ‖exp (s • a)‖)) := by
          refine (norm_mul_le _ _).trans ?_
          gcongr
          refine (norm_mul_le _ _).trans ?_
          gcongr
          · exact norm_mul_le _ _
          · exact norm_mul_le _ _
      _ ≤ 1 * (1 * ‖defect a B s‖ * (1 * 1)) := by gcongr
      _ = ‖defect a B s‖ := by ring
      _ ≤ K * s ^ 2 / 2 := norm_defect_le ha hB hs
      _ = K / 2 * s ^ 2 := by ring
  have hWt : ‖W t‖ ≤ K / 2 * t ^ 3 / 3 := by
    have := norm_le_of_norm_deriv_le (f := W) (by simp [W]) hW hb ht
    convert this using 1
    norm_num
  have back : strang A B t - exp (t • L) = exp (t • L) * W t := by
    rw [hS]
    simp only [W]
    rw [mul_sub, mul_one, ← mul_assoc, exp_mul_exp_neg, one_mul]
  have hc1 : a * (a * B - B * a) - (a * B - B * a) * a
      = (1 / 4 : ℝ) • (A * (A * B - B * A) - (A * B - B * A) * A) := by
    rw [ha']
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]
    norm_num
  have hc2 : B * (a * B - B * a) - (a * B - B * a) * B
      = (1 / 2 : ℝ) • (B * (A * B - B * A) - (A * B - B * A) * B) := by
    rw [ha']
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  calc ‖strang A B t - exp (t • L)‖ = ‖exp (t • L) * W t‖ := by rw [back]
    _ ≤ ‖exp (t • L)‖ * ‖W t‖ := norm_mul_le _ _
    _ ≤ 1 * (K / 2 * t ^ 3 / 3) := by
        gcongr
        exact hAB t
    _ = _ := by
        rw [hK, hc1, hc2, norm_smul, norm_smul]
        norm_num
        ring

omit [NormedAlgebra ℝ 𝔄] [NormedAlgebra ℚ 𝔄] [CompleteSpace 𝔄] in
/-- Errors of contractions add up, and no faster. -/
lemma norm_pow_sub_pow_le {S U : 𝔄} (hS : ‖S‖ ≤ 1) (hU : ‖U‖ ≤ 1) (n : ℕ) :
    ‖S ^ n - U ^ n‖ ≤ n * ‖S - U‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hSn : ‖S ^ n * (S - U)‖ ≤ ‖S - U‖ := by
      clear ih
      induction n with
      | zero => simp
      | succ m im =>
        rw [pow_succ', mul_assoc]
        calc ‖S * (S ^ m * (S - U))‖ ≤ ‖S‖ * ‖S ^ m * (S - U)‖ := norm_mul_le _ _
          _ ≤ 1 * ‖S - U‖ := by gcongr
          _ = ‖S - U‖ := one_mul _
    have : S ^ (n + 1) - U ^ (n + 1) = S ^ n * (S - U) + (S ^ n - U ^ n) * U := by
      rw [pow_succ, pow_succ]; noncomm_ring
    rw [this]
    calc ‖S ^ n * (S - U) + (S ^ n - U ^ n) * U‖
        ≤ ‖S - U‖ + ‖S ^ n - U ^ n‖ * ‖U‖ :=
          (norm_add_le _ _).trans (add_le_add hSn (norm_mul_le _ _))
      _ ≤ ‖S - U‖ + (n * ‖S - U‖) * 1 := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * ‖S - U‖ := by push_cast; ring

/-- **Many Strang steps.** After `n` steps of size `t` the error is at most `n` times that of one
step: at a fixed total time `n t` it falls as `t²`. -/
theorem strang_global_error {A B : 𝔄} (hA : Contractive A) (hB : Contractive B)
    (hAB : Contractive (A + B)) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ‖strang A B t ^ n - exp ((n * t) • (A + B))‖ ≤
      (n * t) * t ^ 2 * (‖A * (A * B - B * A) - (A * B - B * A) * A‖ / 24
        + ‖B * (A * B - B * A) - (A * B - B * A) * B‖ / 12) := by
  have hS : ‖strang A B t‖ ≤ 1 := by
    calc ‖strang A B t‖ ≤ ‖exp ((t / 2) • A)‖ * ‖exp (t • B)‖ * ‖exp ((t / 2) • A)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * 1 := by
          gcongr
          · exact hA _
          · exact hB _
          · exact hA _
      _ = 1 := by norm_num
  have hpow : exp ((n * t) • (A + B)) = exp (t • (A + B)) ^ n := by
    rw [← exp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [hpow]
  calc _ ≤ n * ‖strang A B t - exp (t • (A + B))‖ := norm_pow_sub_pow_le hS (hAB t) n
    _ ≤ n * (t ^ 3 * _) := by
        gcongr
        exact strang_error hA hB hAB ht
    _ = _ := by ring

/-- Skew-adjoint elements of a C⋆-algebra generate unitaries, so they are contractive. -/
lemma contractive_of_skewAdjoint [StarRing 𝔄] [CStarRing 𝔄] [StarModule ℝ 𝔄] {X : 𝔄}
    (h : star X = -X) : Contractive X := by
  intro t
  have hu : exp (t • X) ∈ unitary 𝔄 := by
    apply exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff, star_smul, h, star_trivial, smul_neg]
  rcases subsingleton_or_nontrivial 𝔄 with _ | _
  · rw [Subsingleton.elim (exp (t • X)) 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hu).le

end QMKitChecks.Strang
