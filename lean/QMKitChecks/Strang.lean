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

The setting is a real Banach algebra in which the three exponentials never lengthen anything, forward in time (`Contractive`). They may shorten it: so an
absorbing edge is allowed, whose exponential has no bound backward. `contractive_of_skewAdjoint` supplies that for skew-adjoint elements of
any C⋆-algebra, in particular for matrices. The operators are bounded: on a grid they always are,
in the continuum `T` is not.

* `strang_error_any` : one step of any two generators, with a factor `e^{t(‖A‖ + ‖B‖)}`.
* `split_error` : the same if `e^{tB}` in the middle is itself only known to within `δ`, as with a vector potential, where it is split once more.
-/

namespace QMKitChecks.Strang

open NormedSpace Set

variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] [NormedAlgebra ℚ 𝔄] [CompleteSpace 𝔄]

/-- One Strang step: half of `A`, all of `B`, half of `A`. -/
noncomputable def strang (A B : 𝔄) (t : ℝ) : 𝔄 :=
  exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A)

/-- `e^{tX}` never lengthens anything, for `t ≥ 0`. -/
def Contractive (X : 𝔄) : Prop := ∀ t : ℝ, 0 ≤ t → ‖exp (t • X)‖ ≤ 1

omit [CompleteSpace 𝔄] [NormedAlgebra ℚ 𝔄] in
lemma Contractive.half {X : 𝔄} (h : Contractive X) : Contractive ((1 / 2 : ℝ) • X) := by
  intro t ht
  rw [smul_smul]
  exact h _ (by positivity)

lemma exp_mul_exp_neg (X : 𝔄) (t : ℝ) : exp (t • X) * exp (t • (-X)) = 1 := by
  have h : Commute (t • X) (t • (-X)) := by
    rw [smul_neg]; exact (Commute.refl _).neg_right
  rw [← exp_add_of_commute h, smul_neg, add_neg_cancel, exp_zero]

omit [CompleteSpace 𝔄] [NormedAlgebra ℝ 𝔄] [NormedAlgebra ℚ 𝔄] in
/-- Two contractions round something make it no larger. -/
lemma norm_between {P Q : 𝔄} (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) (Y : 𝔄) : ‖P * Y * Q‖ ≤ ‖Y‖ := by
  calc ‖P * Y * Q‖ ≤ ‖P‖ * ‖Y‖ * ‖Q‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖Y‖ * 1 := by gcongr
    _ = ‖Y‖ := by ring

omit [NormedAlgebra ℚ 𝔄] in
/-- `d/dr e^{(s-r)X} Y e^{rX} = -e^{(s-r)X} [X, Y] e^{rX}`: only times forward, if `0 ≤ r ≤ s`. -/
lemma hasDerivAt_pass (X Y : 𝔄) (s r : ℝ) :
    HasDerivAt (fun r : ℝ => exp ((s - r) • X) * Y * exp (r • X)) (-(exp ((s - r) • X) * (X * Y - Y * X) * exp (r • X))) r := by
  have h1 := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) X (s - r)).scomp r ((hasDerivAt_id r).const_sub s)).mul_const Y
  have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X r
  refine (h1.mul h2).congr_deriv ?_
  simp only [Function.comp_apply, neg_smul, one_smul]
  noncomm_ring

omit [NormedAlgebra ℚ 𝔄] in
/-- And with the two factors the other way round. -/
lemma hasDerivAt_pass' (X Y : 𝔄) (s r : ℝ) :
    HasDerivAt (fun r : ℝ => exp (r • X) * Y * exp ((s - r) • X)) (exp (r • X) * (X * Y - Y * X) * exp ((s - r) • X)) r := by
  have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) X r).mul_const Y
  have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (s - r)).scomp r ((hasDerivAt_id r).const_sub s)
  refine (h1.mul h2).congr_deriv ?_
  simp only [Function.comp_apply, neg_smul, one_smul]
  noncomm_ring

/-- A curve that starts at zero and moves no faster than `C rᵏ` up to `t`. -/
lemma norm_le_upto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {C : ℝ} {k : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hf : ∀ r, HasDerivAt f (f' r) r) (hb : ∀ r, 0 ≤ r → r ≤ t → ‖f' r‖ ≤ C * r ^ k) : ‖f t - f 0‖ ≤ C * t ^ (k + 1) / (k + 1) := by
  have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => C * s ^ (k + 1) / (k + 1)) (C * s ^ k) s := by
    intro s
    have h := ((hasDerivAt_pow (k + 1) s).const_mul C).div_const ((k : ℝ) + 1)
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    convert h using 1
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun r => f r - f 0) (f' := f') (a := 0) (b := t)
    (fun s _ => ((hf s).sub_const _).continuousAt.continuousWithinAt) (fun s _ => ((hf s).sub_const _).hasDerivWithinAt)
    (by simp) hB (fun s hs => hb s hs.1 hs.2.le) ⟨ht, le_refl t⟩

omit [NormedAlgebra ℚ 𝔄] in
/-- `‖[e^{sX}, Y]‖ ≤ s ‖[X, Y]‖`. -/
lemma norm_comm_exp {X : 𝔄} (h : Contractive X) (Y : 𝔄) {s : ℝ} (hs : 0 ≤ s) : ‖exp (s • X) * Y - Y * exp (s • X)‖ ≤ s * ‖X * Y - Y * X‖ := by
  have := norm_le_upto (k := 0) (C := ‖X * Y - Y * X‖) hs (hasDerivAt_pass' X Y s) fun r h0 h1 => by
    rw [pow_zero, mul_one]; exact norm_between (h r h0) (h _ (by linarith)) _
  simp only [sub_self, zero_smul, exp_zero, mul_one, one_mul, sub_zero, zero_add, pow_one, Nat.cast_zero, div_one] at this
  rwa [mul_comm s]

/-- `[e^{sX}, Y] = s e^{sX} [X, Y]`, to within `s²/2 ‖[X, [X, Y]]‖`. -/
lemma norm_comm_exp_left {X : 𝔄} (h : Contractive X) (Y : 𝔄) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • X) * Y - Y * exp (s • X) - s • (exp (s • X) * (X * Y - Y * X))‖ ≤ s ^ 2 / 2 * ‖X * (X * Y - Y * X) - (X * Y - Y * X) * X‖ := by
  set c := X * Y - Y * X with hc
  have hd : ∀ r, HasDerivAt (fun r : ℝ => exp ((s - r) • X) * Y * exp (r • X) + r • (exp (s • X) * c))
      (exp ((s - r) • X) * (exp (r • X) * c - c * exp (r • X))) r := fun r => by
    refine ((hasDerivAt_pass X Y s r).add ((hasDerivAt_id r).smul_const (exp (s • X) * c))).congr_deriv ?_
    have : exp (s • X) = exp ((s - r) • X) * exp (r • X) := by
      rw [← exp_add_of_commute (((Commute.refl X).smul_left _).smul_right _), ← add_smul, sub_add_cancel]
    rw [one_smul, this, ← hc]; noncomm_ring
  have := norm_le_upto (k := 1) (C := ‖X * c - c * X‖) hs hd fun r h0 h1 => by
    calc _ ≤ ‖exp ((s - r) • X)‖ * ‖exp (r • X) * c - c * exp (r • X)‖ := norm_mul_le _ _
      _ ≤ 1 * (r * ‖X * c - c * X‖) := by gcongr; exacts [h _ (by linarith), norm_comm_exp h c h0]
      _ = _ := by ring
  simp only [sub_self, zero_smul, exp_zero, mul_one, one_mul, sub_zero, add_zero] at this
  rw [← norm_neg]
  refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
  · congr 1; abel
  · push_cast; ring

/-- `[e^{sX}, Y] = s [X, Y] e^{sX}`, to within the same. -/
lemma norm_comm_exp_right {X : 𝔄} (h : Contractive X) (Y : 𝔄) {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • X) * Y - Y * exp (s • X) - s • ((X * Y - Y * X) * exp (s • X))‖ ≤ s ^ 2 / 2 * ‖X * (X * Y - Y * X) - (X * Y - Y * X) * X‖ := by
  set c := X * Y - Y * X with hc
  have hd : ∀ r, HasDerivAt (fun r : ℝ => exp (r • X) * Y * exp ((s - r) • X) - r • (c * exp (s • X)))
      ((exp (r • X) * c - c * exp (r • X)) * exp ((s - r) • X)) r := fun r => by
    refine ((hasDerivAt_pass' X Y s r).sub ((hasDerivAt_id r).smul_const (c * exp (s • X)))).congr_deriv ?_
    have : exp (s • X) = exp (r • X) * exp ((s - r) • X) := by
      rw [← exp_add_of_commute (((Commute.refl X).smul_left _).smul_right _), ← add_smul, add_sub_cancel]
    rw [one_smul, this, ← hc]; noncomm_ring
  have := norm_le_upto (k := 1) (C := ‖X * c - c * X‖) hs hd fun r h0 h1 => by
    calc _ ≤ ‖exp (r • X) * c - c * exp (r • X)‖ * ‖exp ((s - r) • X)‖ := norm_mul_le _ _
      _ ≤ (r * ‖X * c - c * X‖) * 1 := by gcongr; exacts [norm_comm_exp h c h0, h _ (by linarith)]
      _ = _ := by ring
  simp only [sub_self, zero_smul, exp_zero, mul_one, one_mul, sub_zero] at this
  refine (le_of_eq ?_).trans (this.trans (le_of_eq ?_))
  · congr 1; abel
  · push_cast; ring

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
  set c := a * B - B * a with hc
  set K := ‖a * c - c * a‖ + ‖B * c - c * B‖ with hK
  -- what the step gets wrong at the time `s`
  let R : ℝ → 𝔄 := fun s => (exp (s • a) * B - B * exp (s • a)) * exp (s • B) * exp (s • a) + exp (s • a) * (exp (s • B) * a - a * exp (s • B)) * exp (s • a)
  -- the step up to `s`, and the exact motion from there on
  let W : ℝ → 𝔄 := fun s => exp ((t - s) • L) * (exp (s • a) * exp (s • B) * exp (s • a))
  have hW : ∀ s, HasDerivAt W (exp ((t - s) • L) * R s) s := by
    intro s
    have e1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    have e2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) a s
    have e3 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s
    have e4 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) a s
    refine (e1.mul ((e2.mul e3).mul e4)).congr_deriv ?_
    simp only [R, Function.comp_apply, neg_smul, one_smul, Pi.mul_apply]
    have c1 : exp (s • a) * a = a * exp (s • a) := (((Commute.refl a).smul_right s).exp_right).eq.symm
    clear e1 e2 e3 e4
    generalize exp ((t - s) • L) = u at *
    generalize exp (s • a) = p at *
    generalize exp (s • B) = q at *
    rw [hL, hAa, ← sub_eq_zero]
    calc _ = u * ((p * a - a * p) * q * p) := by noncomm_ring
      _ = 0 := by rw [c1, sub_self, zero_mul, zero_mul, mul_zero]
  have hb : ∀ s : ℝ, 0 ≤ s → s ≤ t → ‖exp ((t - s) • L) * R s‖ ≤ K / 2 * s ^ 2 := by
    intro s hs hst
    have n2 := ha s hs
    have n3 := hB s hs
    -- the terms of first order cancel
    have h1 := norm_comm_exp_left ha B hs
    have h2 := norm_comm_exp_right hB a hs
    rw [← hc] at h1
    rw [show B * a - a * B = -c by rw [hc]; abel, show B * -c - -c * B = -(B * c - c * B) by noncomm_ring, norm_neg] at h2
    have h3 : R s = (exp (s • a) * B - B * exp (s • a) - s • (exp (s • a) * c)) * (exp (s • B) * exp (s • a))
        + exp (s • a) * (exp (s • B) * a - a * exp (s • B) - s • (-c * exp (s • B))) * exp (s • a) := by
      simp only [R, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, smul_neg, mul_assoc]
      abel
    calc _ ≤ ‖exp ((t - s) • L)‖ * ‖R s‖ := norm_mul_le _ _
      _ ≤ 1 * ‖R s‖ := by gcongr; exact hAB _ (by linarith)
      _ = ‖R s‖ := one_mul _
      _ ≤ ‖exp (s • a) * B - B * exp (s • a) - s • (exp (s • a) * c)‖ * (‖exp (s • B)‖ * ‖exp (s • a)‖)
          + ‖exp (s • B) * a - a * exp (s • B) - s • (-c * exp (s • B))‖ := by
          rw [h3]
          exact (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)) (norm_between n2 n2 _))
      _ ≤ s ^ 2 / 2 * ‖a * c - c * a‖ * (1 * 1) + s ^ 2 / 2 * ‖B * c - c * B‖ := by gcongr
      _ = K / 2 * s ^ 2 := by rw [hK]; ring
  have hWt := norm_le_upto (k := 2) ht hW hb
  have back : W t - W 0 = strang A B t - exp (t • L) := by
    simp only [W, hS, sub_self, zero_smul, exp_zero, one_mul, mul_one, sub_zero]
  have hc1 : a * c - c * a
      = (1 / 4 : ℝ) • (A * (A * B - B * A) - (A * B - B * A) * A) := by
    rw [hc, ha']
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul]
    norm_num
  have hc2 : B * c - c * B
      = (1 / 2 : ℝ) • (B * (A * B - B * A) - (A * B - B * A) * B) := by
    rw [hc, ha']
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rw [← back]
  refine hWt.trans (le_of_eq ?_)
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

/-- **Many steps, with a map `S` in the middle** that is `e^{tB}` to within `δ`: the errors of the two splittings add up. -/
theorem split_error {A B S : 𝔄} (hA : Contractive A) (hB : Contractive B)
    (hAB : Contractive (A + B)) {t δ : ℝ} (ht : 0 ≤ t) (hS1 : ‖S‖ ≤ 1) (hS : ‖S - exp (t • B)‖ ≤ δ) (n : ℕ) :
    ‖(exp ((t / 2) • A) * S * exp ((t / 2) • A)) ^ n - exp ((n * t) • (A + B))‖ ≤
      n * (δ + t ^ 3 * (‖A * (A * B - B * A) - (A * B - B * A) * A‖ / 24
        + ‖B * (A * B - B * A) - (A * B - B * A) * B‖ / 12)) := by
  have h2 : 0 ≤ t / 2 := by positivity
  have hpow : exp ((n * t) • (A + B)) = exp (t • (A + B)) ^ n := by
    rw [← exp_nsmul, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [hpow]
  refine (norm_pow_sub_pow_le ((norm_between (hA _ h2) (hA _ h2) S).trans hS1) (hAB t ht) n).trans ?_
  gcongr
  calc _ = ‖exp ((t / 2) • A) * (S - exp (t • B)) * exp ((t / 2) • A) + (strang A B t - exp (t • (A + B)))‖ := by rw [strang]; congr 1; noncomm_ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_between (hA _ h2) (hA _ h2) _).trans hS) (strang_error hA hB hAB ht))

/-- **Many Strang steps.** After `n` steps of size `t` the error is at most `n` times that of one
step: at a fixed total time `n t` it falls as `t²`. -/
theorem strang_global_error {A B : 𝔄} (hA : Contractive A) (hB : Contractive B)
    (hAB : Contractive (A + B)) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ‖strang A B t ^ n - exp ((n * t) • (A + B))‖ ≤
      (n * t) * t ^ 2 * (‖A * (A * B - B * A) - (A * B - B * A) * A‖ / 24
        + ‖B * (A * B - B * A) - (A * B - B * A) * B‖ / 12) := by
  refine (split_error hA hB hAB ht (hB t ht) (δ := 0) (by simp) n).trans (le_of_eq ?_)
  ring

omit [NormedAlgebra ℚ 𝔄] in
/-- `‖e^X‖ ≤ e^{‖X‖}`. -/
lemma norm_exp_le [NormOneClass 𝔄] (X : 𝔄) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  have h := exp_series_hasSum_exp' (𝕂 := ℝ) X
  rw [Real.exp_eq_exp_ℝ, ← h.tsum_eq]
  refine tsum_of_norm_bounded (exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖) fun n => ?_
  rw [norm_smul, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_pow_le X n) (by positivity)

/-- What is too large by `‖X‖` at most can be made a contraction by a factor. -/
lemma contractive_shift [NormOneClass 𝔄] (X : 𝔄) : Contractive (X - ‖X‖ • 1) := by
  intro t ht
  have e : t • (X - ‖X‖ • (1 : 𝔄)) = t • X + algebraMap ℝ 𝔄 (-(t * ‖X‖)) := by
    rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, neg_smul]; abel
  rw [e, exp_add_of_commute (Algebra.commutes _ _).symm, ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ]
  calc _ ≤ ‖exp (t • X)‖ * ‖algebraMap ℝ 𝔄 (Real.exp (-(t * ‖X‖)))‖ := norm_mul_le _ _
    _ ≤ Real.exp (t * ‖X‖) * Real.exp (-(t * ‖X‖)) := by
        rw [norm_algebraMap', Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        refine (norm_exp_le _).trans (Real.exp_le_exp.mpr ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    _ = 1 := by rw [← Real.exp_add]; simp

/-- **One Strang step of any two generators**, which may make things longer: then the bound does too, by `e^{t(‖A‖ + ‖B‖)}`. -/
theorem strang_error_any [NormOneClass 𝔄] (A B : 𝔄) {t : ℝ} (ht : 0 ≤ t) :
    ‖strang A B t - exp (t • (A + B))‖ ≤ Real.exp (t * (‖A‖ + ‖B‖)) *
      (t ^ 3 * (‖A * (A * B - B * A) - (A * B - B * A) * A‖ / 24
        + ‖B * (A * B - B * A) - (A * B - B * A) * B‖ / 12)) := by
  have shift : ∀ (X : 𝔄) (c s : ℝ), exp (s • X) = Real.exp (s * c) • exp (s • (X - c • 1)) := fun X c s => by
    have e : s • X = s • (X - c • (1 : 𝔄)) + algebraMap ℝ 𝔄 (s * c) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul, sub_add_cancel]
    rw [e, exp_add_of_commute (Algebra.commutes _ _).symm, ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ, ← Algebra.commutes, ← Algebra.smul_def]
  set A' := A - ‖A‖ • (1 : 𝔄) with hA
  set B' := B - ‖B‖ • (1 : 𝔄) with hB
  have cA : Contractive A' := contractive_shift A
  have cB : Contractive B' := contractive_shift B
  have sum : A' + B' = A + B - (‖A‖ + ‖B‖) • (1 : 𝔄) := by rw [hA, hB, add_smul]; abel
  have cAB : Contractive (A' + B') := by
    intro s hs
    have h1 := contractive_shift (A + B) s hs
    have h2 := shift (A + B - (‖A‖ + ‖B‖) • (1 : 𝔄)) (‖A + B‖ - (‖A‖ + ‖B‖)) s
    rw [show A + B - (‖A‖ + ‖B‖) • (1 : 𝔄) - (‖A + B‖ - (‖A‖ + ‖B‖)) • 1 = A + B - ‖A + B‖ • 1 by rw [sub_smul]; abel] at h2
    rw [sum, h2, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h3 : Real.exp (s * (‖A + B‖ - (‖A‖ + ‖B‖))) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hs (by linarith [norm_add_le A B]))
    calc _ ≤ 1 * 1 := mul_le_mul h3 h1 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have h := strang_error cA cB cAB ht
  have c0 : A' * B' - B' * A' = A * B - B * A := by
    rw [hA, hB]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  have c1 : ∀ Y : 𝔄, A' * Y - Y * A' = A * Y - Y * A := fun Y => by
    rw [hA]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
  have c2 : ∀ Y : 𝔄, B' * Y - Y * B' = B * Y - Y * B := fun Y => by
    rw [hB]; simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
  rw [c0, c1, c2] at h
  have e : strang A B t - exp (t • (A + B)) = Real.exp (t * (‖A‖ + ‖B‖)) • (strang A' B' t - exp (t • (A' + B'))) := by
    have eA : exp ((t / 2) • A) = Real.exp (t / 2 * ‖A‖) • exp ((t / 2) • A') := shift A ‖A‖ _
    have eB : exp (t • B) = Real.exp (t * ‖B‖) • exp (t • B') := shift B ‖B‖ _
    have eAB : exp (t • (A + B)) = Real.exp (t * (‖A‖ + ‖B‖)) • exp (t • (A' + B')) := by rw [sum]; exact shift (A + B) (‖A‖ + ‖B‖) _
    clear_value A' B'
    rw [strang, eA, eB, eAB, smul_sub, strang]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add]
    congr 3; ring
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- Skew-adjoint elements of a C⋆-algebra generate unitaries, so they are contractive. -/
lemma contractive_of_skewAdjoint [StarRing 𝔄] [CStarRing 𝔄] [StarModule ℝ 𝔄] {X : 𝔄}
    (h : star X = -X) : Contractive X := by
  intro t _
  have hu : exp (t • X) ∈ unitary 𝔄 := by
    apply exp_mem_unitary_of_mem_skewAdjoint
    rw [skewAdjoint.mem_iff, star_smul, h, star_trivial, smul_neg]
  rcases subsingleton_or_nontrivial 𝔄 with _ | _
  · rw [Subsingleton.elim (exp (t • X)) 0, norm_zero]; exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary hu).le

end QMKitChecks.Strang
