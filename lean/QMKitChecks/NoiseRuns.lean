/-
The single qubits of the lab, whose average is the arrow: `Single` and `shakeOf` in `demos/parts/qubit-noise.js`, `docs/decoherence.md`.
-/
import QMKitChecks.Noise
import QMKitChecks.MeanStep
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Single qubits under random turns

* `turn_keeps` : a turn keeps the length of the arrow, so a pure state stays pure.
* `dephased_mean` : **the mean over turns about an axis by a normal angle of the variance `v`** leaves the part along the axis alone and `e^{-v/2}` of the part across.
* `shaken_mean` : **the mean over turns by a vector of three normal numbers of the variance `v`**, about that vector and by its length, is the arrow times
  `shrink v = (1 + 2(1 - v)e^{-v/2})/3`.
* `dephased_steps`, `shaken_steps` : so after `k` steps with luck of their own it is that factor to the power `k`.
* `exists_shake`, `four_steps` : for a share `a ≤ 1/10` lost in a step there is a `v` with `shrink v = e^{-a}`, and four of Newton's steps from `v = a`, as `shakeOf` takes
  them, miss it by less than `10⁻³⁰`. In the lab `a` is at most `2 · 12/240 = 1/10`.
* `quiet_chance`, `quiet_end` : in cold surroundings, the chance that no quantum has come after `k` steps, and that it goes to the chance of 0 at the start as `k` grows.
-/

namespace QMKitChecks.Noise

open MeasureTheory Filter Topology Set Monitor

/-! ### One turn -/

/-- `turn` of the lab: the arrow `r` about the axis `u` by an angle with the cosine `c` and the sine `s`. -/
def turn (u r : Fin 3 → ℝ) (c s : ℝ) : Fin 3 → ℝ :=
  ![r 0 * c + (u 1 * r 2 - u 2 * r 1) * s + u 0 * ((u 0 * r 0 + u 1 * r 1 + u 2 * r 2) * (1 - c)),
    r 1 * c + (u 2 * r 0 - u 0 * r 2) * s + u 1 * ((u 0 * r 0 + u 1 * r 1 + u 2 * r 2) * (1 - c)),
    r 2 * c + (u 0 * r 1 - u 1 * r 0) * s + u 2 * ((u 0 * r 0 + u 1 * r 1 + u 2 * r 2) * (1 - c))]

/-- **A turn keeps the length**, so a pure state stays pure. -/
theorem turn_keeps {u : Fin 3 → ℝ} (r : Fin 3 → ℝ) {c s : ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hc : c ^ 2 + s ^ 2 = 1) :
    turn u r c s 0 ^ 2 + turn u r c s 1 ^ 2 + turn u r c s 2 ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := by
  simp only [turn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (s ^ 2 * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) + (u 0 * r 0 + u 1 * r 1 + u 2 * r 2) ^ 2 * (1 - c) ^ 2) * hu
    + (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 - (u 0 * r 0 + u 1 * r 1 + u 2 * r 2) ^ 2) * hc

/-- The part of `r` along the axis. -/
def along (u r : Fin 3 → ℝ) : ℝ := u 0 * r 0 + u 1 * r 1 + u 2 * r 2

/-- What the turn adds that changes its sign with the axis. -/
def crossed (u r : Fin 3 → ℝ) : Fin 3 → ℝ := ![u 1 * r 2 - u 2 * r 1, u 2 * r 0 - u 0 * r 2, u 0 * r 1 - u 1 * r 0]

lemma turn_eq (u r : Fin 3 → ℝ) (c s : ℝ) (i : Fin 3) : turn u r c s i = r i * c + crossed u r i * s + u i * (along u r * (1 - c)) := by
  fin_cases i <;> rfl

/-! ### A normal angle about one axis -/

/-- `integral_add` asks for the sum in this form. -/
lemma plus {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x => f x + g x) μ := hf.add hg

section one
variable {v : ℝ} (hv : 0 < v)
include hv

lemma gauss_integrable : Integrable (gauss v) := by simpa using gauss_pow_integrable hv 0

lemma gauss_whole : ∫ w, gauss v w = 1 := by simpa [moment] using moment_zero hv

lemma gauss_mul_integrable {f : ℝ → ℝ} (hf : Continuous f) (h1 : ∀ w, |f w| ≤ 1) : Integrable fun w => gauss v w * f w :=
  (gauss_integrable hv).mul_bdd (c := 1) hf.aestronglyMeasurable (Eventually.of_forall h1)

lemma gauss_wave : ∫ w, gauss v w • Complex.exp (w * Complex.I) = Real.exp (-v / 2) := by
  have h := gauss_exp hv (𝔄 := ℂ) Complex.I
  simp only [← Complex.exp_eq_exp_ℂ] at h
  simp only [Complex.real_smul, Complex.I_mul_I] at h ⊢
  rw [h, Complex.ofReal_exp]
  congr 1; push_cast; ring

lemma gauss_wave_integrable : Integrable fun w : ℝ => gauss v w • Complex.exp (w * Complex.I) :=
  (gauss_integrable hv).smul_bdd 1 (by fun_prop) (Eventually.of_forall fun w => by rw [Complex.norm_exp_ofReal_mul_I])

/-- The mean cosine of a normal angle. -/
lemma gauss_cos : ∫ w, gauss v w * Real.cos w = Real.exp (-v / 2) := by
  have h := congrArg Complex.re (gauss_wave hv)
  rw [← RCLike.re_eq_complex_re, ← integral_re (gauss_wave_integrable hv)] at h
  rw [RCLike.re_eq_complex_re, Complex.ofReal_re] at h
  simpa [Complex.exp_ofReal_mul_I_re] using h

/-- And its mean sine. -/
lemma gauss_sin : ∫ w, gauss v w * Real.sin w = 0 := by
  have h := congrArg Complex.im (gauss_wave hv)
  rw [← RCLike.im_eq_complex_im, ← integral_im (gauss_wave_integrable hv)] at h
  rw [RCLike.im_eq_complex_im, Complex.ofReal_im] at h
  simpa [Complex.exp_ofReal_mul_I_im] using h

/-- **Dephasing, one qubit at a time.** The mean over turns about the axis `u` by a normal angle of the variance `v`. -/
theorem dephased_mean (u r : Fin 3 → ℝ) (i : Fin 3) :
    ∫ φ, gauss v φ * turn u r (Real.cos φ) (Real.sin φ) i = Real.exp (-v / 2) * r i + (1 - Real.exp (-v / 2)) * (along u r * u i) := by
  have hc := gauss_mul_integrable hv Real.continuous_cos Real.abs_cos_le_one
  have hs := gauss_mul_integrable hv Real.continuous_sin Real.abs_sin_le_one
  have e : ∀ φ, gauss v φ * turn u r (Real.cos φ) (Real.sin φ) i
      = (r i - along u r * u i) * (gauss v φ * Real.cos φ) + crossed u r i * (gauss v φ * Real.sin φ) + along u r * u i * gauss v φ := fun φ => by rw [turn_eq]; ring
  simp only [e]
  rw [integral_add (plus (hc.const_mul _) (hs.const_mul _)) ((gauss_integrable hv).const_mul _), integral_add (hc.const_mul _) (hs.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, gauss_cos hv, gauss_sin hv, gauss_whole hv]
  ring

/-- `∫ y² cos y` over the normal law, by parts. -/
lemma gauss_sq_cos : ∫ y, gauss v y * (y ^ 2 * Real.cos y) = v * (1 - v) * Real.exp (-v / 2) := by
  have b1 : ∀ n : ℕ, Integrable fun y => gauss v y * (y ^ n * Real.cos y) := fun n => by
    simpa only [mul_assoc] using (gauss_pow_integrable hv n).mul_bdd (c := 1) Real.continuous_cos.aestronglyMeasurable (Eventually.of_forall Real.abs_cos_le_one)
  have hd : ∀ y, HasDerivAt (fun y => gauss v y * (y * Real.cos y - v * Real.sin y))
      ((1 - v) * (gauss v y * (y ^ 0 * Real.cos y)) - 1 / v * (gauss v y * (y ^ 2 * Real.cos y))) y := fun y => by
    have h1 := (((hasDerivAt_pow 2 y).const_mul (-(1 / (2 * v)))).exp.const_mul (√(2 * Real.pi * v))⁻¹).mul
      (((hasDerivAt_id y).mul (Real.hasDerivAt_cos y)).sub ((Real.hasDerivAt_sin y).const_mul v))
    refine h1.congr_deriv ?_
    simp only [gauss, id_eq, Pi.sub_apply, Pi.mul_apply]
    push_cast; field_simp; ring
  have hi : Integrable fun y => gauss v y * (y * Real.cos y - v * Real.sin y) := by
    have := (b1 1).sub ((gauss_mul_integrable hv Real.continuous_sin Real.abs_sin_le_one).const_mul v)
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply, pow_one]; ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd (((b1 0).const_mul _).sub ((b1 2).const_mul _)) hi
  rw [integral_sub ((b1 0).const_mul _) ((b1 2).const_mul _), integral_const_mul, integral_const_mul] at h0
  simp only [pow_zero, one_mul, gauss_cos hv] at h0
  have h1 : 1 / v * ∫ y, gauss v y * (y ^ 2 * Real.cos y) = (1 - v) * Real.exp (-v / 2) := by linarith
  rw [one_div, inv_mul_eq_iff_eq_mul₀ hv.ne'] at h1
  rw [h1]; ring

end one

/-! ### Three normal numbers -/

/-- Three numbers, as a place in space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The law of three normal numbers of the variance `v` that know nothing of each other. -/
noncomputable def three (v : ℝ) (n : Space) : ℝ := gauss v (n 0) * gauss v (n 1) * gauss v (n 2)

/-- It goes by the length alone. -/
lemma three_eq (v : ℝ) (n : Space) : three v n = (√(2 * Real.pi * v))⁻¹ ^ 2 * gauss v ‖n‖ := by
  rw [three, gauss, gauss, gauss, gauss, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [show -(1 / (2 * v)) * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) = -(1 / (2 * v)) * n 0 ^ 2 + -(1 / (2 * v)) * n 1 ^ 2 + -(1 / (2 * v)) * n 2 ^ 2 by ring, Real.exp_add, Real.exp_add]
  ring

section whole
variable {v : ℝ} (hv : 0 < v)
include hv

lemma three_integrable : Integrable (three v) := by
  have h : Integrable (fun n : Space => (fun y => (√(2 * Real.pi * v))⁻¹ ^ 2 * gauss v y) ‖n‖) := by
    rw [integrable_fun_norm_addHaar volume (f := fun y => (√(2 * Real.pi * v))⁻¹ ^ 2 * gauss v y)]
    refine (((gauss_pow_integrable hv 2).const_mul ((√(2 * Real.pi * v))⁻¹ ^ 2)).integrableOn).congr (Eventually.of_forall fun y => ?_)
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, Nat.reduceSub]; ring
  exact h.congr (Eventually.of_forall fun n => (three_eq v n).symm)

lemma three_mul_integrable {f : Space → ℝ} (hf : Measurable f) {C : ℝ} (h1 : ∀ n, |f n| ≤ C) : Integrable fun n => three v n * f n :=
  (three_integrable hv).mul_bdd (c := C) hf.aestronglyMeasurable (Eventually.of_forall h1)

omit hv in
/-- A mean of what goes by the length alone, along one line. -/
lemma three_radial (f : ℝ → ℝ) (hf : ∀ y, f |y| = f y) :
    ∫ n, three v n * f ‖n‖ = 3 / 2 * (volume : Measure Space).real (Metric.ball 0 1) * (√(2 * Real.pi * v))⁻¹ ^ 2 * ∫ y, gauss v y * (y ^ 2 * f y) := by
  have h1 := integral_fun_norm_addHaar (volume : Measure Space) (fun y => (√(2 * Real.pi * v))⁻¹ ^ 2 * gauss v y * f y)
  have h2 := integral_comp_abs (f := fun y => gauss v y * (y ^ 2 * f y))
  have h3 : ∀ y : ℝ, gauss v |y| * (|y| ^ 2 * f |y|) = gauss v y * (y ^ 2 * f y) := fun y => by rw [hf, gauss, sq_abs, ← gauss]
  simp only [h3] at h2
  have h4 : ∀ y : ℝ, y ^ 2 • ((√(2 * Real.pi * v))⁻¹ ^ 2 * gauss v y * f y) = (√(2 * Real.pi * v))⁻¹ ^ 2 * (gauss v y * (y ^ 2 * f y)) := fun y => by rw [smul_eq_mul]; ring
  simp only [three_eq]
  rw [h1, h2]
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.reduceSub, h4]
  rw [integral_const_mul, nsmul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- They are somewhere. -/
lemma three_whole : ∫ n, three v n = 1 := by
  have hpos : (0 : ℝ) < 2 * Real.pi * v := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space) (b := 1 / (2 * v)) (by positivity)
  simp only [three_eq, gauss, ← mul_assoc]
  rw [integral_const_mul, h, finrank_euclideanSpace, Fintype.card_fin, show Real.pi / (1 / (2 * v)) = 2 * Real.pi * v by field_simp,
    show ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h2 : √(2 * Real.pi * v) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt hpos.le
  have h3 : √(2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  rw [show (2 * Real.pi * v) * √(2 * Real.pi * v) = √(2 * Real.pi * v) ^ 3 by rw [pow_succ, h2]]
  field_simp

/-- The mean cosine of the length. -/
lemma three_cos : ∫ n, three v n * Real.cos ‖n‖ = (1 - v) * Real.exp (-v / 2) := by
  have h1 := three_radial (v := v) (fun _ => 1) (fun _ => rfl)
  have h2 := three_radial (v := v) Real.cos (fun y => Real.cos_abs y)
  have h3 : ∫ y, gauss v y * y ^ 2 = v := by
    have := moment_next hv 0
    rw [moment_zero hv] at this
    simpa [moment] using this
  simp only [mul_one, three_whole hv, h3] at h1
  rw [h2, gauss_sq_cos hv]
  calc _ = (3 / 2 * (volume : Measure Space).real (Metric.ball 0 1) * (√(2 * Real.pi * v))⁻¹ ^ 2 * v) * ((1 - v) * Real.exp (-v / 2)) := by ring
    _ = _ := by rw [← h1, one_mul]

end whole

/-- What is left of the arrow after a turn by three normal numbers of the variance `v`. -/
noncomputable def shrink (v : ℝ) : ℝ := (1 + 2 * (1 - v) * Real.exp (-v / 2)) / 3

/-- The axis of a turn by the vector `n`. -/
noncomputable def axisOf (n : Space) : Fin 3 → ℝ := fun i => n i / ‖n‖

lemma axisOf_le (n : Space) (i : Fin 3) : |axisOf n i| ≤ 1 := by
  rw [axisOf, abs_div, abs_norm]
  exact div_le_one_of_le₀ (by simpa using EuclideanSpace.norm_eq n ▸ Real.abs_le_sqrt (by
    simpa using Finset.single_le_sum (f := fun j => n j ^ 2) (fun j _ => sq_nonneg (n j)) (Finset.mem_univ i))) (norm_nonneg _)

lemma axisOf_measurable (i : Fin 3) : Measurable fun n => axisOf n i := by unfold axisOf; fun_prop

section mean
variable {v : ℝ} (hv : 0 < v)
include hv

/-- The mean of two parts of the axis, weighed with what a turn takes. -/
noncomputable def pair (v : ℝ) (i j : Fin 3) : ℝ := ∫ n, three v n * (axisOf n i * axisOf n j * (1 - Real.cos ‖n‖))

omit hv in
lemma pair_measurable (i j : Fin 3) : Measurable fun n : Space => axisOf n i * axisOf n j * (1 - Real.cos ‖n‖) := by
  have := axisOf_measurable i; have := axisOf_measurable j; fun_prop

omit hv in
lemma pair_le (i j : Fin 3) (n : Space) : |axisOf n i * axisOf n j * (1 - Real.cos ‖n‖)| ≤ 2 := by
  rw [abs_mul, abs_mul]
  have h1 : |1 - Real.cos ‖n‖| ≤ 2 := by rw [abs_le]; constructor <;> linarith [Real.neg_one_le_cos ‖n‖, Real.cos_le_one ‖n‖]
  calc |axisOf n i| * |axisOf n j| * |1 - Real.cos ‖n‖| ≤ 1 * 1 * 2 := by gcongr <;> exact axisOf_le n _
    _ = 2 := by norm_num

omit hv in
/-- Two different parts: the mirror image with one of them turned round weighs the same. -/
lemma pair_ne {i j : Fin 3} (hij : i ≠ j) : pair v i j = 0 := by
  let F : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrRight 2 fun k => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hF : ∀ (n : Space) (k : Fin 3), F n k = if k = i then -n k else n k := fun n k => by
    simp only [F, LinearIsometryEquiv.piLpCongrRight_apply]; split_ifs <;> simp
  have h := F.measurePreserving.integral_comp F.toHomeomorph.measurableEmbedding fun n => three v n * (axisOf n i * axisOf n j * (1 - Real.cos ‖n‖))
  have e : ∀ n, three v (F n) * (axisOf (F n) i * axisOf (F n) j * (1 - Real.cos ‖F n‖)) = -(three v n * (axisOf n i * axisOf n j * (1 - Real.cos ‖n‖))) := fun n => by
    rw [three_eq, three_eq, axisOf, axisOf, axisOf, axisOf, F.norm_map, hF, hF, ite_eq_left rfl, ite_eq_right hij.symm]; ring
  simp only [e, integral_neg] at h
  change -pair v i j = pair v i j at h
  linarith

omit hv in
/-- No part of the axis is above another. -/
lemma pair_same (i j : Fin 3) : pair v i i = pair v j j := by
  let F : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have h := F.measurePreserving.integral_comp F.toHomeomorph.measurableEmbedding fun n => three v n * (axisOf n i * axisOf n i * (1 - Real.cos ‖n‖))
  have hF : ∀ n : Space, F n i = n j := fun n => by simp [F, LinearIsometryEquiv.piLpCongrLeft_apply]
  have e : ∀ n, three v (F n) * (axisOf (F n) i * axisOf (F n) i * (1 - Real.cos ‖F n‖)) = three v n * (axisOf n j * axisOf n j * (1 - Real.cos ‖n‖)) := fun n => by
    rw [three_eq, three_eq, axisOf, axisOf, F.norm_map, hF]
  simp only [e] at h
  exact h.symm

/-- Each has a third of the whole. -/
lemma pair_self (i : Fin 3) : pair v i i = (1 - (1 - v) * Real.exp (-v / 2)) / 3 := by
  have h : pair v 0 0 + pair v 1 1 + pair v 2 2 = 1 - (1 - v) * Real.exp (-v / 2) := by
    have hi := fun i => three_mul_integrable hv (pair_measurable i i) (pair_le i i)
    rw [pair, pair, pair, ← integral_add (hi 0) (hi 1), ← integral_add (plus (hi 0) (hi 1)) (hi 2), ← three_cos hv]
    conv_rhs => rw [← three_whole hv]
    rw [← integral_sub (three_integrable hv) (three_mul_integrable hv (by fun_prop) fun n => Real.abs_cos_le_one _)]
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    simp only [axisOf]
    by_cases hn : ‖n‖ = 0
    · simp [hn]
    · have := EuclideanSpace.norm_sq_eq n
      rw [Fin.sum_univ_three] at this
      simp only [Real.norm_eq_abs, sq_abs] at this
      field_simp
      rw [this]; ring
  rw [pair_same 1 0, pair_same 2 0] at h
  rw [pair_same i 0]; linarith

/-- **Depolarising, one qubit at a time.** The mean over turns by a vector of three normal numbers of the variance `v`, about that vector and by its length. -/
theorem shaken_mean (r : Fin 3 → ℝ) (i : Fin 3) : ∫ n : Space, three v n * turn (axisOf n) r (Real.cos ‖n‖) (Real.sin ‖n‖) i = shrink v * r i := by
  have hc := three_mul_integrable hv (f := fun n => Real.cos ‖n‖) (by fun_prop) fun n => Real.abs_cos_le_one _
  have hp := fun j => three_mul_integrable hv (pair_measurable i j) (pair_le i j)
  have hm := axisOf_measurable
  -- The part that changes its sign with `n`.
  have hx : Integrable fun n : Space => three v n * (crossed (axisOf n) r i * Real.sin ‖n‖) := by
    refine three_mul_integrable hv (C := 2 * (|r 0| + |r 1| + |r 2|)) ?_ fun n => ?_
    · have := hm 0; have := hm 1; have := hm 2
      fin_cases i <;> simp only [crossed, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
    · have key : ∀ p q x y : ℝ, |p| ≤ 1 → |q| ≤ 1 → |p * x - q * y| ≤ |x| + |y| := fun p q x y hp hq => by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        have := mul_le_mul_of_nonneg_right hp (abs_nonneg x); have := mul_le_mul_of_nonneg_right hq (abs_nonneg y)
        linarith
      have h1 : |crossed (axisOf n) r i| ≤ 2 * (|r 0| + |r 1| + |r 2|) := by
        have := abs_nonneg (r 0); have := abs_nonneg (r 1); have := abs_nonneg (r 2)
        fin_cases i <;> simp only [crossed, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
          refine (key _ _ _ _ (axisOf_le n _) (axisOf_le n _)).trans (by linarith)
      rw [abs_mul]
      calc _ ≤ 2 * (|r 0| + |r 1| + |r 2|) * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = _ := mul_one _
  have h0 : ∫ n : Space, three v n * (crossed (axisOf n) r i * Real.sin ‖n‖) = 0 := by
    have h := integral_neg_eq_self (fun n : Space => three v n * (crossed (axisOf n) r i * Real.sin ‖n‖)) volume
    have e : ∀ n : Space, three v (-n) * (crossed (axisOf (-n)) r i * Real.sin ‖-n‖) = -(three v n * (crossed (axisOf n) r i * Real.sin ‖n‖)) := fun n => by
      have ha : axisOf (-n) = -axisOf n := by funext k; simp [axisOf, neg_div]
      have hb : crossed (-axisOf n) r i = -crossed (axisOf n) r i := by fin_cases i <;> simp [crossed] <;> ring
      rw [three_eq, three_eq, norm_neg, ha, hb]; ring
    simp only [e, integral_neg] at h
    linarith
  have e : ∀ n : Space, three v n * turn (axisOf n) r (Real.cos ‖n‖) (Real.sin ‖n‖) i
      = r i * (three v n * Real.cos ‖n‖) + three v n * (crossed (axisOf n) r i * Real.sin ‖n‖)
        + (r 0 * (three v n * (axisOf n i * axisOf n 0 * (1 - Real.cos ‖n‖))) + r 1 * (three v n * (axisOf n i * axisOf n 1 * (1 - Real.cos ‖n‖)))
          + r 2 * (three v n * (axisOf n i * axisOf n 2 * (1 - Real.cos ‖n‖)))) := fun n => by rw [turn_eq, along]; ring
  simp only [e]
  rw [integral_add (plus (hc.const_mul _) hx) (plus (plus ((hp 0).const_mul _) ((hp 1).const_mul _)) ((hp 2).const_mul _)), integral_add (hc.const_mul _) hx,
    integral_add (plus ((hp 0).const_mul _) ((hp 1).const_mul _)) ((hp 2).const_mul _), integral_add ((hp 0).const_mul _) ((hp 1).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, h0, three_cos hv]
  change r i * _ + 0 + (r 0 * pair v i 0 + r 1 * pair v i 1 + r 2 * pair v i 2) = _
  have : r 0 * pair v i 0 + r 1 * pair v i 1 + r 2 * pair v i 2 = r i * pair v i i := by
    fin_cases i
    · simp [pair_ne (v := v) (show (0 : Fin 3) ≠ 1 by decide), pair_ne (v := v) (show (0 : Fin 3) ≠ 2 by decide)]
    · simp [pair_ne (v := v) (show (1 : Fin 3) ≠ 0 by decide), pair_ne (v := v) (show (1 : Fin 3) ≠ 2 by decide)]
    · simp [pair_ne (v := v) (show (2 : Fin 3) ≠ 0 by decide), pair_ne (v := v) (show (2 : Fin 3) ≠ 1 by decide)]
  rw [this, pair_self hv, shrink]; ring

/-! ### Many steps -/

/-- The mean of `φ` over `k` steps of dephasing about `u`, each with an angle of its own. -/
noncomputable def dephasedAfter (v : ℝ) (u : Fin 3 → ℝ) (φ : (Fin 3 → ℝ) → ℝ) : ℕ → (Fin 3 → ℝ) → ℝ
  | 0, r => φ r
  | k + 1, r => ∫ w, gauss v w * dephasedAfter v u φ k (turn u r (Real.cos w) (Real.sin w))

/-- The mean of `φ` over `k` steps of depolarising, each with a vector of its own. -/
noncomputable def shakenAfter (v : ℝ) (φ : (Fin 3 → ℝ) → ℝ) : ℕ → (Fin 3 → ℝ) → ℝ
  | 0, r => φ r
  | k + 1, r => ∫ n : Space, three v n * shakenAfter v φ k (turn (axisOf n) r (Real.cos ‖n‖) (Real.sin ‖n‖))

omit hv in
lemma turn_along {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (r : Fin 3 → ℝ) (c s : ℝ) : along u (turn u r c s) = along u r := by
  simp only [along, turn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination ((u 0 * r 0 + u 1 * r 1 + u 2 * r 2) * (1 - c)) * hu

/-- After `k` steps of dephasing `e^{-kv/2}` of the part across the axis is left. With `v = 2Γ dt` that is `e^{-Γt}`. -/
theorem dephased_steps {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (i : Fin 3) (k : ℕ) (r : Fin 3 → ℝ) :
    dephasedAfter v u (· i) k r = along u r * u i + Real.exp (-v / 2) ^ k * (r i - along u r * u i) := by
  induction k generalizing r with
  | zero => simp [dephasedAfter]
  | succ k ih =>
    have hm := dephased_mean hv u r i
    have ht : Integrable fun w => gauss v w * turn u r (Real.cos w) (Real.sin w) i := by
      have hc := gauss_mul_integrable hv Real.continuous_cos Real.abs_cos_le_one
      have hs := gauss_mul_integrable hv Real.continuous_sin Real.abs_sin_le_one
      refine (((hc.const_mul (r i - along u r * u i)).add (hs.const_mul (crossed u r i))).add ((gauss_integrable hv).const_mul (along u r * u i))).congr (Eventually.of_forall fun w => ?_)
      simp only [Pi.add_apply, turn_eq]; ring
    simp only [dephasedAfter, ih, turn_along hu]
    have e : ∀ w, gauss v w * (along u r * u i + Real.exp (-v / 2) ^ k * (turn u r (Real.cos w) (Real.sin w) i - along u r * u i))
        = (along u r * u i - Real.exp (-v / 2) ^ k * (along u r * u i)) * gauss v w + Real.exp (-v / 2) ^ k * (gauss v w * turn u r (Real.cos w) (Real.sin w) i) := fun w => by ring
    simp only [e]
    rw [integral_add ((gauss_integrable hv).const_mul _) (ht.const_mul _), integral_const_mul, integral_const_mul, hm, gauss_whole hv]
    ring

/-- After `k` steps of depolarising `(shrink v)^k` of the arrow is left. With `shrink v = e^{-Γ dt}` that is `e^{-Γt}`. -/
theorem shaken_steps (i : Fin 3) (k : ℕ) (r : Fin 3 → ℝ) : shakenAfter v (· i) k r = shrink v ^ k * r i := by
  induction k generalizing r with
  | zero => simp [shakenAfter]
  | succ k ih =>
    simp only [shakenAfter, ih]
    have e : ∀ n : Space, three v n * (shrink v ^ k * turn (axisOf n) r (Real.cos ‖n‖) (Real.sin ‖n‖) i)
        = shrink v ^ k * (three v n * turn (axisOf n) r (Real.cos ‖n‖) (Real.sin ‖n‖) i) := fun n => by ring
    simp only [e]
    rw [integral_const_mul, shaken_mean hv]; ring

end mean

/-! ### The variance for a share, `shakeOf` -/

lemma shrink_deriv (v : ℝ) : HasDerivAt shrink (-(Real.exp (-v / 2) * (1 - v / 3))) v := by
  have h1 : HasDerivAt (fun v : ℝ => -v / 2) (-1 / 2) v := by simpa using (hasDerivAt_id v).neg.div_const 2
  have h2 := ((((hasDerivAt_id v).const_sub 1).const_mul 2).mul h1.exp).const_add 1 |>.div_const 3
  refine h2.congr_deriv ?_
  simp only [id_eq]; ring

/-- It falls all the way to `v = 3`. -/
theorem shrink_anti : StrictAntiOn shrink (Icc 0 3) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun v _ => (shrink_deriv v).continuousAt.continuousWithinAt) fun v hv => ?_
  rw [interior_Icc] at hv
  rw [(shrink_deriv v).deriv, neg_lt_zero]
  exact mul_pos (Real.exp_pos _) (by linarith [hv.2])

lemma shrink_zero : shrink 0 = 1 := by norm_num [shrink]

/-- To first order it is `1 - v`, and never less as long as `v ≤ 1`. -/
lemma shrink_ge {v : ℝ} (h1 : v ≤ 1) : 1 - v ≤ shrink v := by
  have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-v / 2)) (sub_nonneg.2 h1)
  rw [shrink]; nlinarith [sq_nonneg v]

lemma exp_le_quad {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f := fun x : ℝ => 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hd : ∀ x, HasDerivAt f (-1 + x + Real.exp (-x)) x := fun x => by
    have h2 := (((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub (hasDerivAt_neg x).exp
    refine h2.congr_deriv ?_
    push_cast; ring
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x _ => by rw [(hd x).deriv]; linarith [Real.add_one_le_exp (-x)]
  have := hm (mem_Ici.2 le_rfl) hx hx
  simp only [f, neg_zero, Real.exp_zero] at this
  linarith

/-- A turn by the variance `a` itself takes a little more than the share `1 - e^{-a}`. -/
lemma shrink_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : shrink a ≤ Real.exp (-a) := by
  let f := fun a : ℝ => Real.exp (-a) - shrink a
  have hd : ∀ x, HasDerivAt f (Real.exp (-x / 2) * (1 - x / 3 - Real.exp (-x / 2))) x := fun x => by
    refine ((hasDerivAt_neg x).exp.sub (shrink_deriv x)).congr_deriv ?_
    rw [show -x = -x / 2 + -x / 2 by ring, Real.exp_add]; ring_nf
  have hm : MonotoneOn f (Icc 0 1) := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => by
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have h2 := exp_le_quad (x := x / 2) (by linarith [hx.1])
      rw [← neg_div] at h2
      exact mul_nonneg (Real.exp_pos _).le (by nlinarith [hx.1, hx.2])
  have := hm (left_mem_Icc.2 zero_le_one) ⟨h0, h1⟩ h0
  simp only [f, neg_zero, Real.exp_zero, shrink_zero] at this
  linarith

/-- **There is a variance for every share.** It is a little less than `a`. -/
theorem exists_shake {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : ∃ v, a - a ^ 2 / 2 ≤ v ∧ v ≤ a ∧ shrink v = Real.exp (-a) := by
  have hc : ContinuousOn shrink (Icc 0 a) := fun v _ => (shrink_deriv v).continuousAt.continuousWithinAt
  obtain ⟨v, hv, hq⟩ := intermediate_value_Icc' h0 hc ⟨shrink_le h0 h1, by rw [shrink_zero]; exact Real.exp_le_one_iff.2 (by linarith)⟩
  refine ⟨v, ?_, hv.2, hq⟩
  have := shrink_ge (hv.2.trans h1)
  linarith [exp_le_quad h0]

/-- One of Newton's steps, as `shakeOf` takes it. -/
noncomputable def newton (a v : ℝ) : ℝ := v + (shrink v - Real.exp (-a)) / (Real.exp (-v / 2) * (1 - v / 3))

/-- **Each step squares the error**, but for a factor of 2 at most. -/
lemma newton_error {a v w : ℝ} (hw : w ∈ Icc (-1 / 5 : ℝ) (1 / 5)) (hv : v ∈ Icc (-1 / 5 : ℝ) (1 / 5)) (h : shrink w = Real.exp (-a)) : |newton a v - w| ≤ 2 * (v - w) ^ 2 := by
  -- The slope, and how much it can change between the two.
  let g := fun x : ℝ => Real.exp (-x / 2) * (1 - x / 3)
  have hg : ∀ x, HasDerivAt g (-(Real.exp (-x / 2) * ((5 - x) / 6))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => -x / 2) (-1 / 2) x := by simpa using (hasDerivAt_id x).neg.div_const 2
    refine (h1.exp.mul (((hasDerivAt_id x).div_const 3).const_sub 1)).congr_deriv ?_
    simp only [id_eq]; ring
  have e1 : ∀ x ∈ Icc (-1 / 5 : ℝ) (1 / 5), 9 / 10 ≤ Real.exp (-x / 2) ∧ Real.exp (-x / 2) ≤ 10 / 9 := fun x hx => by
    refine ⟨by linarith [Real.add_one_le_exp (-x / 2), hx.2], ?_⟩
    have h2 := Real.add_one_le_exp (x / 2)
    rw [neg_div, Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [hx.1]
  have g1 : ∀ x ∈ Icc (-1 / 5 : ℝ) (1 / 5), |-(Real.exp (-x / 2) * ((5 - x) / 6))| ≤ 1 := fun x hx => by
    have ⟨_, h2⟩ := e1 x hx
    rw [abs_neg, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [hx.2]))]
    nlinarith [hx.1, hx.2, Real.exp_pos (-x / 2)]
  have g2 : 1 / 2 ≤ g v := by
    have ⟨h2, _⟩ := e1 v hv
    simp only [g]; nlinarith [hv.1, hv.2]
  have slope : ∀ x ∈ Icc (-1 / 5 : ℝ) (1 / 5), |g x - g v| ≤ |x - v| := fun x hx => by
    have := (convex_Icc (-1 / 5 : ℝ) (1 / 5)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (C := 1) (fun y _ => (hg y).hasDerivWithinAt) g1 hv hx
    simpa using this
  -- So the curve leaves its tangent by no more than the square of the way.
  have bend : |shrink w - shrink v + g v * (w - v)| ≤ |w - v| * |w - v| := by
    have hs : uIcc v w ⊆ Icc (-1 / 5 : ℝ) (1 / 5) := uIcc_subset_Icc hv hw
    have := (convex_uIcc v w).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => shrink x + g v * x) (f' := fun x => -(g x) + g v * 1) (C := |w - v|)
      (fun y _ => ((shrink_deriv y).add ((hasDerivAt_id y).const_mul (g v))).hasDerivWithinAt) (fun x hx => by
        rw [mul_one, Real.norm_eq_abs, neg_add_eq_sub, abs_sub_comm]
        exact (slope x (hs hx)).trans (abs_sub_left_of_mem_uIcc hx)) left_mem_uIcc right_mem_uIcc
    simp only [Real.norm_eq_abs] at this
    refine le_trans (le_of_eq ?_) this
    congr 1; ring
  have g0 : g v ≠ 0 := by linarith
  have key : newton a v - w = -(shrink w - shrink v + g v * (w - v)) / g v := by
    rw [newton, ← h]; change v + (shrink v - shrink w) / g v - w = _
    field_simp; ring
  rw [key, abs_div, abs_neg, abs_of_pos (by linarith : 0 < g v), div_le_iff₀ (by linarith)]
  rw [abs_mul_abs_self] at bend
  nlinarith [sq_nonneg (v - w)]

/-- **Four steps from `v = a`** come within `10⁻³⁰` of a variance that takes exactly the share `1 - e^{-a}`, far below what the numbers of a computer can tell. -/
theorem four_steps {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 10) : ∃ v, 0 ≤ v ∧ v ≤ a ∧ shrink v = Real.exp (-a) ∧ |(newton a)^[4] a - v| ≤ 1 / 10 ^ 30 := by
  obtain ⟨w, hw1, hw2, hw⟩ := exists_shake h0 (by linarith)
  have w0 : 0 ≤ w := by nlinarith
  have iw : w ∈ Icc (-1 / 5 : ℝ) (1 / 5) := ⟨by linarith, by linarith⟩
  have step : ∀ {v e : ℝ}, |v - w| ≤ e → e ≤ 1 / 100 → |newton a v - w| ≤ 2 * e ^ 2 := fun {v e} hv he => by
    have := abs_le.1 (hv.trans he)
    refine (newton_error iw ⟨by linarith, by linarith⟩ hw).trans ?_
    have := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at this; linarith
  have e0 : |a - w| ≤ 1 / 200 := by rw [abs_of_nonneg (by linarith)]; nlinarith
  have e1 := step e0 (by norm_num)
  have e2 := step e1 (by norm_num)
  have e3 := step e2 (by norm_num)
  have e4 := step e3 (by norm_num)
  refine ⟨w, w0, hw2, hw, ?_⟩
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
  exact e4.trans (by norm_num)

/-! ### Leaks -/

/-- A pure state for which none came in, in warm surroundings, is still pure too. -/
theorem leak_pure_warm {x y z l k : ℝ} (hr : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hk : k ^ 2 = 1 - l) (hu : 1 - l * ((1 + z) / 2) ≠ 0) :
    (x * k / (1 - l * ((1 + z) / 2))) ^ 2 + (y * k / (1 - l * ((1 + z) / 2))) ^ 2 + (((1 + z) / 2 * (1 - l) - (1 - z) / 2) / (1 - l * ((1 + z) / 2))) ^ 2 = 1 := by
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hu), mul_pow, mul_pow, hk]
  linear_combination (1 - l) * hr

/-- The chance of 1 in a cold qubit from which nothing has come in `k` steps: `p` at the start, and in each step a share `l` of it gets less likely. -/
noncomputable def quiet (p l : ℝ) : ℕ → ℝ
  | 0 => p
  | k + 1 => quiet p l k * (1 - l) / (1 - l * quiet p l k)

lemma quiet_eq {p l : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (hl : l ≤ 1) (k : ℕ) : quiet p l k = p * (1 - l) ^ k / (1 - p + p * (1 - l) ^ k) := by
  have pos : ∀ k : ℕ, 0 < 1 - p + p * (1 - l) ^ k := fun k => by have := mul_nonneg h0 (pow_nonneg (sub_nonneg.2 hl) k); linarith
  induction k with
  | zero => simp [quiet]
  | succ k ih =>
    have hk := pos k; have hk' := pos (k + 1)
    have e : 1 - l * (p * (1 - l) ^ k / (1 - p + p * (1 - l) ^ k)) = (1 - p + p * (1 - l) ^ (k + 1)) / (1 - p + p * (1 - l) ^ k) := by
      field_simp; ring
    rw [quiet, ih, e]
    field_simp; ring

/-- **The chance that nothing comes in any of `k` steps**, in cold surroundings, is what is left of 1, and all of 0. So `p(1 - (1 - l)^k)` have jumped. -/
theorem quiet_chance {p l : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (hl : l ≤ 1) (k : ℕ) : ∏ j ∈ Finset.range k, (1 - l * quiet p l j) = 1 - p + p * (1 - l) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : 1 - p + p * (1 - l) ^ k ≠ 0 := by have := mul_nonneg h0 (pow_nonneg (sub_nonneg.2 hl) k); linarith
    rw [Finset.prod_range_succ, ih, quiet_eq h0 h1 hl]
    field_simp; ring

/-- **So a share `p` of the qubits jumps in the limit of many steps**, if each takes some share `l > 0`, and the others get to 0 without it. -/
theorem quiet_end {p l : ℝ} (h0 : 0 ≤ p) (h1 : p < 1) (hl0 : 0 < l) (hl : l ≤ 1) :
    Tendsto (fun k => ∏ j ∈ Finset.range k, (1 - l * quiet p l j)) atTop (𝓝 (1 - p)) := by
  simp only [quiet_chance h0 h1 hl]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.2 hl) (by linarith : 1 - l < 1)).const_mul p |>.const_add (1 - p)

end QMKitChecks.Noise
