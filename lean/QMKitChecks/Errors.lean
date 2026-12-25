/-
Errors carried through a calculation: what `uncertainty.py` puts together, checked in exact arithmetic.
-/
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.QuadraticDiscriminant
/-!
# Errors carried through any calculation

* `normals_law` : the pairs that `_normals` makes of even numbers are two independent normal numbers (Box and Muller).
* `four_exact`, `five_exact` : the places `NEAR` and `FAR` and their weights give the mean over a normal distribution exactly for every polynomial up to the ninth power.
* `slope_exact` : the slope from four places is exact up to the fourth power.
* `root_exact`, `no_spread` : `_root` gives `L` with `L Lᵀ = cov`, and a column of zeros for a direction without spread. `never_refused` : a matrix that errors can have is
  not refused. `accepted_near` : one that is not refused is within `1e-5` of one that errors can have. `covariance_possible` : `covariance` gives such a matrix.
* `propagate_linear` : for straight lines the covariance is exactly `J cov Jᵀ`, and `sigma_error` is 0.
* `stray_exact`, `derivative_near` : `sigma_error` is the root mean square of `f` less its tangent, and the true mean and spread are no further off than it, for polynomials of
  the fourth order in which two inputs meet only as a product and independent errors (`independent_exact`), and for all of the second order with any errors (`quadratic_exact`).
* `samples_spread` : the samples `x + L z` have the covariance `L Lᵀ`.

Not here: the mean and spread of a finite number of samples, the shares `LOW` and `HIGH`, what is refused of odd input, and the rounding, for which `size` and `lost` stand in the code.
-/

open MeasureTheory ProbabilityTheory Real

namespace QMKitChecks.Errors

/-! ### Normal numbers from even ones -/

section box
open Set
open scoped ENNReal

/-- `r` in `_normals`. -/
noncomputable def radius (u : ℝ) : ℝ := √(-2 * log (1 - u))

/-- The two numbers that `_normals` makes of `u` and `v`. -/
noncomputable def normals (p : ℝ × ℝ) : ℝ × ℝ := (radius p.1 * cos (2 * π * p.2), radius p.1 * sin (2 * π * p.2))

lemma radius_measurable : Measurable radius := by unfold radius; fun_prop

lemma normals_measurable : Measurable normals := by
  have := radius_measurable
  unfold normals; fun_prop

/-- The mean over a whole turn, from `−π` or in shares of a turn from 0. -/
lemma whole_turn (r : ℝ) {f : ℝ × ℝ → ℝ≥0∞} : ∫⁻ θ in Ioo (-π) π, f (r * cos θ, r * sin θ)
    = ENNReal.ofReal (2 * π) * ∫⁻ v in Ico (0 : ℝ) 1, f (r * cos (2 * π * v), r * sin (2 * π * v)) := by
  have p : 0 < 2 * π := by positivity
  have h1 := (isAddFundamentalDomain_Ioc p (-π)).setLIntegral_eq (isAddFundamentalDomain_Ioc p 0) (fun θ => f (r * cos θ, r * sin θ)) fun g θ => by
    obtain ⟨_, k, rfl⟩ := g
    have e : (⟨(fun n : ℤ => n • (2 * π)) k, by exact ⟨k, rfl⟩⟩ : AddSubgroup.zmultiples (2 * π)) +ᵥ θ = θ + k * (2 * π) := by
      change k • (2 * π) + θ = _
      rw [zsmul_eq_mul]; ring
    rw [e, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  rw [show -π + 2 * π = π by ring, zero_add] at h1
  rw [restrict_Ioo_eq_restrict_Ioc, h1, ← restrict_Ico_eq_restrict_Ioc]
  have h2 := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ico (0 : ℝ) 1) (f := fun v => 2 * π * v) (f' := fun _ => 2 * π) measurableSet_Ico
    (fun v _ => by simpa using ((hasDerivAt_id v).const_mul (2 * π)).hasDerivWithinAt) (mul_right_injective₀ p.ne').injOn (fun θ => f (r * cos θ, r * sin θ))
  have h3 : (fun v => 2 * π * v) '' Ico (0 : ℝ) 1 = Ico 0 (2 * π) := by
    rw [image_mul_left_Ico p]; simp
  rw [h3] at h2
  rw [h2, abs_of_pos p, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The chance that the radius is less than `r`. -/
noncomputable def inside (r : ℝ) : ℝ := 1 - rexp (-(r ^ 2 / 2))

lemma inside_image : inside '' Ioi 0 = Ioo 0 1 := by
  ext u
  simp only [mem_image, mem_Ioi, mem_Ioo, inside]
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h : rexp (-(r ^ 2 / 2)) < 1 := exp_lt_one_iff.2 (by have := pow_pos hr 2; linarith)
    exact ⟨by linarith, by linarith [exp_pos (-(r ^ 2 / 2))]⟩
  · rintro ⟨h0, h1⟩
    have hl : log (1 - u) < 0 := log_neg (by linarith) (by linarith)
    refine ⟨radius u, sqrt_pos.2 (by linarith), ?_⟩
    rw [radius, sq_sqrt (by linarith), show -(-2 * log (1 - u) / 2) = log (1 - u) by ring, exp_log (by linarith)]; ring

lemma radius_inside {r : ℝ} (hr : 0 < r) : radius (inside r) = r := by
  rw [radius, inside, sub_sub_cancel, log_exp, show -2 * -(r ^ 2 / 2) = r ^ 2 by ring, sqrt_sq hr.le]

/-- The radius as the code makes it has the density `r·e^(−r²/2)`. -/
lemma even_radius (G : ℝ → ℝ≥0∞) : ∫⁻ u in Ico (0 : ℝ) 1, G (radius u) = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * rexp (-(r ^ 2 / 2))) * G r := by
  rw [restrict_Ico_eq_restrict_Ioc, ← restrict_Ioo_eq_restrict_Ioc, ← inside_image]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul (f' := fun r => r * rexp (-(r ^ 2 / 2))) measurableSet_Ioi (fun r _ => ?_) (fun r hr s hs h => ?_)]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [mem_Ioi] at hr
    simp only [radius_inside hr, abs_of_pos (mul_pos hr (exp_pos _))]
  · have := (((hasDerivAt_pow 2 r).div_const 2).neg.exp).const_sub 1
    refine (this.congr_deriv ?_).hasDerivWithinAt
    norm_num; ring
  · rw [← radius_inside hr, h, radius_inside hs]

/-- **Box and Muller's pairs are two independent normal numbers.** With `u` and `v` spread evenly from 0 to 1, `√(−2 ln(1−u))·cos 2πv` and `…·sin 2πv` have the
law of two independent numbers with the mean 0 and the spread 1. -/
theorem normals_law : Measure.map normals (volume.restrict (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1)) = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf normals_measurable, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (show Measurable fun p => f (normals p) from hf.comp normals_measurable).aemeasurable]
  simp only [normals]
  rw [even_radius fun r => ∫⁻ v in Ico (0 : ℝ) 1, f (r * cos (2 * π * v), r * sin (2 * π * v))]
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf, ← Measure.volume_eq_prod, ← lintegral_comp_polarCoord_symm]
  have ht : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π := rfl
  have m1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * ((2 * π)⁻¹ * rexp (-(p.1 ^ 2 / 2)))) * f (p.1 * cos p.2, p.1 * sin p.2) :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * ((2 * π)⁻¹ * rexp (-(p.1 ^ 2 / 2))))).mul (hf.comp (by fun_prop))
  have e : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • ((fun z : ℝ × ℝ => gaussianPDF 0 1 z.1 * gaussianPDF 0 1 z.2) * f) (polarCoord.symm p)
      = ENNReal.ofReal (p.1 * ((2 * π)⁻¹ * rexp (-(p.1 ^ 2 / 2)))) * f (p.1 * cos p.2, p.1 * sin p.2) := by
    rintro ⟨r, θ⟩ hp
    have hr : 0 < r := hp.1
    rw [polarCoord_symm_apply]
    simp only [Pi.mul_apply, gaussianPDF, smul_eq_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), ← ENNReal.ofReal_mul hr.le]
    congr 3
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [show ∀ a b c d : ℝ, a * b * (c * d) = a * c * (b * d) by intros; ring, ← exp_add, ← mul_inv, mul_self_sqrt (by positivity)]
    congr 2
    linear_combination (-(r ^ 2) / 2) * sin_sq_add_cos_sq θ
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e, ht, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ m1.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  simp only
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, whole_turn, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

end box

open Polynomial Finset

/-! ### The mean of a power, and five places -/

/-- The mean of `f` when its argument is a normal number, with the mean 0 and the spread 1. -/
noncomputable def mean (f : ℝ → ℝ) : ℝ := ∫ z, f z ∂gaussianReal 0 1

theorem density (f : ℝ → ℝ) : mean f = (√(2 * π))⁻¹ * ∫ z, f z * rexp (-(1 / 2) * z ^ 2) := by
  rw [mean, integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
  rw [show -z ^ 2 / 2 = -(1 / 2) * z ^ 2 by ring]; ring

theorem power_whole (n : ℕ) : Integrable fun z : ℝ => z ^ n * rexp (-(1 / 2) * z ^ 2) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := n) (by linarith [n.cast_nonneg (α := ℝ)])

theorem power_mean_zero : mean (fun z => z ^ 0) = 1 := by simp [mean]
theorem power_mean_one : mean (fun z => z ^ 1) = 0 := by simp [mean, integral_id_gaussianReal]

/-- Two powers up, the mean of a power grows by the lower power and 1. -/
theorem power_mean_step (n : ℕ) : mean (fun z => z ^ (n + 2)) = (n + 1) * mean fun z => z ^ n := by
  rw [density, density]
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun z : ℝ => z ^ (n + 1)) (u' := fun z => (n + 1) * z ^ n)
    (v := fun z => -rexp (-(1 / 2) * z ^ 2)) (v' := fun z => z * rexp (-(1 / 2) * z ^ 2))
    (fun z _ => by simpa using hasDerivAt_pow (n + 1) z)
    (fun z _ => by
      have := (((hasDerivAt_pow 2 z).const_mul (-(1 / 2))).exp).neg
      refine this.congr_deriv ?_
      norm_num; ring)
    ((power_whole (n + 2)).congr (ae_of_all _ fun z => by simp only [Pi.mul_apply]; ring))
    (((power_whole n).const_mul (-(n + 1))).congr (ae_of_all _ fun z => by simp only [Pi.mul_apply]; ring))
    ((power_whole (n + 1)).neg.congr (ae_of_all _ fun z => by simp only [Pi.mul_apply, Pi.neg_apply]; ring))
  have e1 : (fun z : ℝ => z ^ (n + 1) * (z * rexp (-(1 / 2) * z ^ 2))) = fun z => z ^ (n + 2) * rexp (-(1 / 2) * z ^ 2) := by funext z; ring
  have e2 : (fun z : ℝ => (n + 1) * z ^ n * -rexp (-(1 / 2) * z ^ 2)) = fun z => -((n + 1) * (z ^ n * rexp (-(1 / 2) * z ^ 2))) := by funext z; ring
  rw [e1, e2, integral_neg, integral_const_mul, neg_neg] at h
  rw [h]; ring

/-- The polynomials are among what has a mean. -/
theorem polynomial_whole (p : ℝ[X]) : Integrable (fun z => p.eval z) (gaussianReal 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    have h : Integrable (fun z : ℝ => ‖id z‖ ^ n) (gaussianReal 0 1) := (memLp_id_gaussianReal' (n : ENNReal) (by simp)).integrable_norm_pow'
    have h2 : Integrable (fun z : ℝ => z ^ n) (gaussianReal 0 1) :=
      h.mono' (continuous_pow n).aestronglyMeasurable (ae_of_all _ fun z => by rw [norm_pow]; rfl)
    exact h2.const_mul a

/-- `NEAR`, `FAR`, `W_NEAR` and `W_FAR` in `uncertainty.py`. -/
noncomputable def near : ℝ := √(5 - √10)
@[inherit_doc near] noncomputable def far : ℝ := √(5 + √10)
@[inherit_doc near] noncomputable def wNear : ℝ := (7 + 2 * √10) / 60
@[inherit_doc near] noncomputable def wFar : ℝ := (7 - 2 * √10) / 60

/-- The sum over the four places that the loop in `_derivative` takes. -/
noncomputable def four (f : ℝ → ℝ) : ℝ := wNear * f near + wNear * f (-near) + wFar * f far + wFar * f (-far)

theorem root_ten : √10 ^ 2 = 10 := sq_sqrt (by norm_num)
theorem root_ten_lt : √10 < 5 := by nlinarith [root_ten, sqrt_nonneg 10]
theorem near_sq : near ^ 2 = 5 - √10 := sq_sqrt (by linarith [root_ten_lt])
theorem far_sq : far ^ 2 = 5 + √10 := sq_sqrt (by positivity)
theorem near_pos : 0 < near := sqrt_pos.2 (by linarith [root_ten_lt])

/-- What is left of the weight for the place 0, where the code need not look, since `f` less its tangent is 0 there. -/
theorem rest_weight : 1 - (2 * wNear + 2 * wFar) = 8 / 15 := by unfold wNear wFar; ring

theorem four_power {n : ℕ} (h0 : n ≠ 0) (h : n ≤ 9) : four (fun z => z ^ n) = mean fun z => z ^ n := by
  have m2 := power_mean_step 0; have m3 := power_mean_step 1; have m4 := power_mean_step 2; have m5 := power_mean_step 3
  have m6 := power_mean_step 4; have m7 := power_mean_step 5; have m8 := power_mean_step 6; have m9 := power_mean_step 7
  simp only [power_mean_zero, power_mean_one, Nat.reduceAdd] at m2 m3
  rw [m2] at m4; rw [m3] at m5; rw [m4] at m6; rw [m5] at m7; rw [m6] at m8; rw [m7] at m9
  have r := root_ten
  have odd : ∀ k, four (fun z => z ^ (2 * k + 1)) = 0 := fun k => by simp only [four, (odd_two_mul_add_one k).neg_pow]; ring
  have even : ∀ k, four (fun z => z ^ (2 * k)) = 2 * wNear * (5 - √10) ^ k + 2 * wFar * (5 + √10) ^ k := fun k => by
    simp only [four, (even_two_mul k).neg_pow]; rw [pow_mul, pow_mul, near_sq, far_sq]; ring
  unfold wNear wFar at even
  interval_cases n
  · exact absurd rfl h0
  · rw [power_mean_one]; exact odd 0
  · rw [m2]; refine (even 1).trans ?_; linear_combination (-(2 : ℝ) / 15) * r
  · rw [m3]; refine (odd 1).trans (by norm_num)
  · rw [m4]; refine (even 2).trans ?_; linear_combination (-(13 : ℝ) / 15) * r
  · rw [m5]; refine (odd 2).trans (by norm_num)
  · rw [m6]; refine (even 3).trans ?_; linear_combination (-(2 : ℝ) / 15 * √10 ^ 2 - 13 / 3) * r
  · rw [m7]; refine (odd 3).trans (by norm_num)
  · rw [m8]; refine (even 4).trans ?_; linear_combination (-(11 : ℝ) / 5 * √10 ^ 2 - 56 / 3) * r
  · rw [m9]; refine (odd 4).trans (by norm_num)

theorem mean_add {p q : ℝ[X]} : mean (fun z => (p + q).eval z) = mean (fun z => p.eval z) + mean fun z => q.eval z := by
  simp only [mean, eval_add]; exact integral_add (polynomial_whole p) (polynomial_whole q)

theorem mean_const_mul (a : ℝ) (f : ℝ → ℝ) : mean (fun z => a * f z) = a * mean f := integral_const_mul _ _

/-- **Four places give the mean exactly.** For every polynomial up to the ninth power that is 0 at 0, the weighted sum of `_derivative` is its mean over
a normal distribution. -/
theorem four_exact {p : ℝ[X]} (h : p.natDegree ≤ 9) (h0 : p.eval 0 = 0) : four (fun z => p.eval z) = mean fun z => p.eval z := by
  have c0 : p.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, h0]
  have e : (fun z => p.eval z) = fun z => ∑ n ∈ range 10, p.coeff n * z ^ n := by
    funext z; exact eval_eq_sum_range' (by omega) z
  have m : mean (fun z => ∑ n ∈ range 10, p.coeff n * z ^ n) = ∑ n ∈ range 10, p.coeff n * mean fun z => z ^ n := by
    rw [mean, integral_finsetSum _ fun n _ => by simpa using (polynomial_whole (X ^ n)).const_mul (p.coeff n)]
    exact sum_congr rfl fun n _ => mean_const_mul _ _
  have f : four (fun z => ∑ n ∈ range 10, p.coeff n * z ^ n) = ∑ n ∈ range 10, p.coeff n * four fun z => z ^ n := by
    simp only [four, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun n _ => by ring
  rw [e, m, f]
  refine sum_congr rfl fun n hn => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [c0, zero_mul, zero_mul]
  · rw [four_power hn0 (by have := mem_range.1 hn; omega)]

/-- With the place 0, and what is left of the weight on it, five places give the mean of every polynomial up to the ninth power. -/
theorem five_exact {p : ℝ[X]} (h : p.natDegree ≤ 9) :
    four (fun z => p.eval z) + (1 - (2 * wNear + 2 * wFar)) * p.eval 0 = mean fun z => p.eval z := by
  have h1 := four_exact (p := p - C (p.eval 0)) ((natDegree_sub_C (p := p)).trans_le h) (by simp)
  have h2 := mean_add (p := p - C (p.eval 0)) (q := C (p.eval 0))
  rw [sub_add_cancel, ← h1] at h2
  have h3 : mean (fun z => (C (p.eval 0)).eval z) = p.eval 0 := by simp [mean]
  rw [h2, h3]
  simp only [four, eval_sub, eval_C]; ring

/-! ### The slope from four places -/

/-- `slope[i]` in `_derivative`, for `f` along one input: `σ` times the slope of `f` at `x`, from the four places `x ± σ/10` and `x ± 2σ/10`. -/
noncomputable def slope (f : ℝ → ℝ) (x σ : ℝ) : ℝ :=
  σ * (4 * (f (x + 1 * 0.1 * σ) - f (x + -1 * 0.1 * σ)) / (2 * (0.1 * σ)) - (f (x + 2 * 0.1 * σ) - f (x + -2 * 0.1 * σ)) / (2 * (2 * 0.1 * σ))) / 3

/-- **The slope is exact up to the fourth power.** -/
theorem slope_exact {p : ℝ[X]} (h : p.natDegree ≤ 4) (x : ℝ) {σ : ℝ} (hσ : σ ≠ 0) : slope (fun z => p.eval z) x σ = σ * p.derivative.eval x := by
  have e : ∀ z, p.eval z = ∑ n ∈ range 5, p.coeff n * z ^ n := fun z => eval_eq_sum_range' (by omega) z
  have d : p.derivative.eval x = ∑ n ∈ range 5, p.coeff n * (n * x ^ (n - 1)) := by
    conv_lhs => rw [as_sum_range' p 5 (by omega)]
    simp [eval_finsetSum, derivative_monomial, mul_assoc]
  simp only [slope, e, d, sum_range_succ, sum_range_zero]
  field_simp
  push_cast
  ring

/-! ### The triangle of a covariance matrix -/

section triangle
variable (n : ℕ) (cov : ℕ → ℕ → ℝ)

/-- `size` in `_root`: the error of each input. -/
noncomputable def size (i : ℕ) : ℝ := √(max (cov i i) 0)

/-- What the first `j` columns of `L` leave of the matrix. `left`, `rest` and `below` in `_root` are its entries `(j, j)`, `(i, j)` and `(i, i)`. -/
def rest (L : ℕ → ℕ → ℝ) (j i k : ℕ) : ℝ := cov i k - ∑ m ∈ range j, L i m * L k m

/-- The first branch in `_root`: the direction `j` counts as one with a spread of its own. -/
def Counts (L : ℕ → ℕ → ℝ) (j : ℕ) : Prop :=
  1e-10 * size cov j * size cov j < rest cov L j j j ∨ ((j + 1) * 1e-15 * size cov j ^ 2 < rest cov L j j j ∧
    ∀ i, j < i → i < n → rest cov L j i j ^ 2 / rest cov L j j j ≤ rest cov L j i i + 1e-10 * size cov i ^ 2)

/-- The second branch: the matrix is refused. -/
def Refused (L : ℕ → ℕ → ℝ) (j : ℕ) : Prop :=
  ¬Counts n cov L j ∧ (rest cov L j j j < -(1e-10 * size cov j * size cov j) ∨
    ∃ i, j < i ∧ i < n ∧ 1e-5 * size cov j * size cov i < |rest cov L j i j|)

open Classical in
/-- The column `j` of `L`, and zeros where the direction does not count. -/
noncomputable def column (L : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  if Counts n cov L j then if i = j then √(rest cov L j j j) else if j < i then rest cov L j i j / √(rest cov L j j j) else 0 else 0

/-- `L` in `_root` after `j` turns of its loop. -/
noncomputable def turns : ℕ → ℕ → ℕ → ℝ
  | 0 => fun _ _ => 0
  | j + 1 => fun i k => if k = j then column n cov (turns j) j i else turns j i k

/-- `_root(cov)`. -/
noncomputable def root : ℕ → ℕ → ℝ := turns n cov n

variable {n cov}

lemma turns_later {j m : ℕ} (h : j ≤ m) (i k : ℕ) (hk : k < j) : turns n cov m i k = turns n cov j i k := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => simp only [turns]; rw [ite_eq_right (by omega), ih]

lemma rest_turns {j : ℕ} (h : j ≤ n) : rest cov (turns n cov j) j = rest cov (root n cov) j := by
  funext i k
  rw [rest, rest]
  congr 1
  exact sum_congr rfl fun m hm => by rw [root, turns_later h _ _ (mem_range.1 hm), turns_later h _ _ (mem_range.1 hm)]

lemma counts_turns {j : ℕ} (h : j ≤ n) : Counts n cov (turns n cov j) j ↔ Counts n cov (root n cov) j := by simp only [Counts, rest_turns h]

lemma root_column {j : ℕ} (h : j < n) (i : ℕ) : root n cov i j = column n cov (root n cov) j i := by
  rw [root, turns_later (j := j + 1) h _ _ (by omega), turns]
  simp only [↓reduceIte]
  rw [← root, column, column, rest_turns h.le]
  by_cases hc : Counts n cov (root n cov) j
  · rw [ite_eq_left hc, ite_eq_left ((counts_turns h.le).2 hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt (counts_turns h.le).1 hc)]

lemma root_above {i j : ℕ} (hj : j < n) (h : i < j) : root n cov i j = 0 := by
  rw [root_column hj, column]
  split_ifs <;> first | rfl | omega

lemma rest_next (L : ℕ → ℕ → ℝ) (j i k : ℕ) : rest cov L (j + 1) i k = rest cov L j i k - L i j * L k j := by
  rw [rest, rest, sum_range_succ]; ring

/-- What `L Lᵀ` misses, on the diagonal and below it: nothing where the direction counts, and what was there where it does not. -/
lemma misses {i j : ℕ} (hj : j < n) :
    cov i j - ∑ m ∈ range n, root n cov i m * root n cov j m = rest cov (root n cov) j i j - root n cov i j * root n cov j j := by
  have h : ∑ m ∈ range n, root n cov i m * root n cov j m = ∑ m ∈ range (j + 1), root n cov i m * root n cov j m := by
    refine (sum_subset (range_mono hj) fun m hm hm' => ?_).symm
    rw [mem_range] at hm hm'
    rw [root_above hm (by omega : j < m), mul_zero]
  rw [h, sum_range_succ, rest]; ring

lemma kept {i j : ℕ} (hj : j < n) (hij : j ≤ i) (h : Counts n cov (root n cov) j) :
    rest cov (root n cov) j i j = root n cov i j * root n cov j j ∧ 0 < rest cov (root n cov) j j j := by
  have h0 : 0 < rest cov (root n cov) j j j := by
    rcases h with h | h
    · exact lt_of_le_of_lt (by unfold size; positivity) h
    · exact lt_of_le_of_lt (by unfold size; positivity) h.1
  refine ⟨?_, h0⟩
  rw [root_column hj, root_column hj, column, column, ite_eq_left h, ite_eq_left h, ite_eq_left rfl]
  split_ifs with h1 h2
  · subst h1; exact (mul_self_sqrt h0.le).symm
  · exact (div_mul_cancel₀ _ (sqrt_ne_zero'.2 h0)).symm
  · omega

lemma dropped {j : ℕ} (hj : j < n) (h : ¬Counts n cov (root n cov) j) (i : ℕ) : root n cov i j = 0 := by
  rw [root_column hj, column, ite_eq_right h]

lemma size_nonneg (i : ℕ) : 0 ≤ size cov i := sqrt_nonneg _

/-- **What is accepted is a covariance matrix, to a hundred thousandth.** If no turn of the loop refuses the matrix, `L Lᵀ` differs from it by at most
`1e-5` of the product of the two errors, and `L Lᵀ` is always a matrix that errors can have. -/
theorem accepted_near (h : ∀ j < n, ¬Refused n cov (root n cov) j) {i j : ℕ} (hi : i < n) (hij : j ≤ i) :
    |cov i j - ∑ m ∈ range n, root n cov i m * root n cov j m| ≤ 1e-5 * size cov j * size cov i := by
  have hj : j < n := by omega
  have p : 0 ≤ 1e-5 * size cov j * size cov i := by have := size_nonneg (cov := cov) i; have := size_nonneg (cov := cov) j; positivity
  rw [misses hj]
  by_cases hc : Counts n cov (root n cov) j
  · rw [(kept hj hij hc).1, sub_self, abs_zero]; exact p
  · rw [dropped hj hc, zero_mul, sub_zero]
    have hr := h j hj
    simp only [Refused, not_and, not_or, not_lt, not_exists] at hr
    obtain ⟨h1, h2⟩ := hr hc
    rcases hij.eq_or_lt with rfl | hlt
    · have h3 : rest cov (root n cov) j j j ≤ 1e-10 * size cov j * size cov j := not_lt.1 fun h' => hc (Or.inl h')
      have h4 : 0 ≤ size cov j * size cov j := mul_self_nonneg _
      rw [abs_le]
      constructor <;> linarith
    · exact h2 i hlt hi

/-- `∑ xᵢ Sᵢₖ xₖ` over the first `n` places: what the matrix gives for the spread squared of `∑ xᵢ·(input i)`. -/
def quad (n : ℕ) (S : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : ℝ := ∑ i ∈ range n, ∑ k ∈ range n, x i * S i k * x k

/-- **A matrix that errors can have**: symmetric, and no sum of the inputs has a negative spread squared. -/
def Possible (n : ℕ) (cov : ℕ → ℕ → ℝ) : Prop := (∀ i k, cov i k = cov k i) ∧ ∀ x, 0 ≤ quad n cov x

lemma quad_add {S : ℕ → ℕ → ℝ} (hS : ∀ i k, S i k = S k i) {j : ℕ} (hj : j < n) (x : ℕ → ℝ) (t : ℝ) :
    quad n S (fun i => x i + t * if i = j then 1 else 0) = quad n S x + 2 * t * ∑ i ∈ range n, x i * S i j + t ^ 2 * S j j := by
  have e : ∀ i k, (x i + t * if i = j then 1 else 0) * S i k * (x k + t * if k = j then 1 else 0)
      = x i * S i k * x k + (if k = j then t * (x i * S i k) else 0) + (if i = j then t * (S i k * x k) else 0)
        + (if i = j then if k = j then t ^ 2 * S i k else 0 else 0) := fun i k => by split_ifs <;> ring
  have o : ∀ f : ℕ → ℝ, (∑ i ∈ range n, if i = j then f i else 0) = f j := fun f => by simp [hj]
  simp only [quad, e, sum_add_distrib, o]
  have : ∀ (f : ℕ → ℕ → ℝ), (∑ i ∈ range n, ∑ k ∈ range n, if i = j then f i k else 0) = ∑ k ∈ range n, f j k := fun f => by
    rw [sum_comm]; exact sum_congr rfl fun k _ => o fun i => f i k
  rw [this, this, o, ← mul_sum, ← mul_sum]
  simp only [hS j, mul_comm (S _ j) (x _)]; ring

lemma quad_minus (S : ℕ → ℕ → ℝ) (c x : ℕ → ℝ) : quad n (fun i k => S i k - c i * c k) x = quad n S x - (∑ i ∈ range n, x i * c i) ^ 2 := by
  rw [quad, quad, sq, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring

lemma rest_symm (h : ∀ i k, cov i k = cov k i) (L : ℕ → ℕ → ℝ) (j i k : ℕ) : rest cov L j i k = rest cov L j k i := by
  rw [rest, rest, h]; congr 1; exact sum_congr rfl fun m _ => mul_comm _ _

/-- Whatever the columns took so far, the rest is still a matrix that errors can have, on the inputs still to come. -/
lemma rest_possible (h : Possible n cov) {j : ℕ} (hj : j ≤ n) : ∀ x : ℕ → ℝ, (∀ i < j, x i = 0) → 0 ≤ quad n (rest cov (root n cov) j) x := by
  induction j with
  | zero => intro x _; have := h.2 x; simpa [quad, rest] using this
  | succ j ih =>
    intro x hx
    have hj' : j < n := hj
    have e : rest cov (root n cov) (j + 1) = fun i k => rest cov (root n cov) j i k - root n cov i j * root n cov k j := by
      funext i k; exact rest_next _ _ _ _
    rw [e, quad_minus]
    by_cases hc : Counts n cov (root n cov) j
    · have h0 := (kept hj' le_rfl hc).2
      have hs : root n cov j j ^ 2 = rest cov (root n cov) j j j := by rw [(kept hj' le_rfl hc).1, sq]
      have hs0 : root n cov j j ≠ 0 := fun h => by rw [h] at hs; norm_num at hs; linarith
      set b := ∑ i ∈ range n, x i * rest cov (root n cov) j i j with hb
      have hb' : b = (∑ i ∈ range n, x i * root n cov i j) * root n cov j j := by
        rw [hb, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        by_cases hij : j ≤ i
        · rw [(kept hj' hij hc).1]; ring
        · rw [hx i (by omega)]; ring
      have := ih hj'.le (fun i => x i + -b / rest cov (root n cov) j j j * if i = j then 1 else 0) fun i hi => by
        simp only [hx i (by omega), ite_eq_right (show i ≠ j by omega)]; ring
      rw [quad_add (rest_symm h.1 _ _) hj', ← hb] at this
      refine this.trans_eq ?_
      rw [← hs, hb']; field_simp; ring
    · simp only [dropped hj' hc, mul_zero, sum_const_zero]
      have := ih hj'.le x fun i hi => hx i (by omega)
      simpa using this

lemma rest_diag (h : Possible n cov) {i j : ℕ} (hij : j ≤ i) (hi : i < n) : 0 ≤ rest cov (root n cov) j i i ∧ rest cov (root n cov) j i i ≤ size cov i ^ 2 := by
  constructor
  · have := rest_possible h (by omega : j ≤ n) (fun k => 0 + 1 * if k = i then 1 else 0) fun k hk => by simp; omega
    rw [quad_add (rest_symm h.1 _ _) hi] at this
    simpa [quad] using this
  · rw [size, sq_sqrt (le_max_right _ _)]
    refine le_max_of_le_left ?_
    rw [rest]
    have : 0 ≤ ∑ m ∈ range j, root n cov i m * root n cov i m := sum_nonneg fun m _ => mul_self_nonneg _
    linarith

lemma rest_beside (h : Possible n cov) {i j : ℕ} (hij : j < i) (hi : i < n) :
    rest cov (root n cov) j i j ^ 2 ≤ rest cov (root n cov) j i i * rest cov (root n cov) j j j := by
  have hj : j < n := by omega
  have q : ∀ s t : ℝ, 0 ≤ s ^ 2 * rest cov (root n cov) j i i + 2 * t * (s * rest cov (root n cov) j i j) + t ^ 2 * rest cov (root n cov) j j j := fun s t => by
    have := rest_possible h hj.le (fun k => (0 + s * if k = i then 1 else 0) + t * if k = j then 1 else 0) fun k hk => by
      simp only [ite_eq_right (show k ≠ i by omega), ite_eq_right (show k ≠ j by omega)]; ring
    rw [quad_add (rest_symm h.1 _ _) hj, quad_add (rest_symm h.1 _ _) hi] at this
    simpa [quad, hi] using this
  have a := (rest_diag h le_rfl hj).1
  have b := (rest_diag h hij.le hi).1
  rcases a.eq_or_lt with h0 | h0
  · -- nothing is left of the direction, so nothing goes with it
    by_cases hr : rest cov (root n cov) j i j = 0
    · rw [hr, ← h0]; norm_num
    have h1 := q 1 (-(rest cov (root n cov) j i i + 1) / rest cov (root n cov) j i j)
    have e := div_mul_cancel₀ (-(rest cov (root n cov) j i i + 1)) hr
    rw [← h0, one_pow, one_mul, one_mul, mul_zero, add_zero, mul_assoc, e] at h1
    linarith
  · have h1 := q (rest cov (root n cov) j j j) (-rest cov (root n cov) j i j)
    have h2 : 0 ≤ rest cov (root n cov) j j j * (rest cov (root n cov) j i i * rest cov (root n cov) j j j - rest cov (root n cov) j i j ^ 2) := by linarith
    linarith [nonneg_of_mul_nonneg_right h2 h0]

/-- Of a matrix that errors can have, a direction is only dropped where no more is left of it than the rounding. -/
lemma dropped_small (h : Possible n cov) {j : ℕ} (hc : ¬Counts n cov (root n cov) j) :
    rest cov (root n cov) j j j ≤ (j + 1) * 1e-15 * size cov j ^ 2 := by
  by_contra! h1
  refine hc (Or.inr ⟨h1, fun i hij hi => ?_⟩)
  have h0 : 0 < rest cov (root n cov) j j j := lt_of_le_of_lt (by have := size_nonneg (cov := cov) j; positivity) h1
  rw [div_le_iff₀ h0]
  have := rest_beside h hij hi
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1e-10 by norm_num) (mul_nonneg (sq_nonneg (size cov i)) h0.le)]

/-- **A matrix that errors can have is never refused**, for up to a hundred thousand inputs. -/
theorem never_refused (h : Possible n cov) (hn : n ≤ 100000) {j : ℕ} (hj : j < n) : ¬Refused n cov (root n cov) j := by
  rintro ⟨hc, h1 | ⟨i, hij, hi, h1⟩⟩
  · have := (rest_diag h le_rfl hj).1
    nlinarith [mul_self_nonneg (size cov j)]
  · have a := dropped_small h hc
    have b := rest_beside h hij hi
    have c := (rest_diag h hij.le hi).2
    have d := (rest_diag h le_rfl hj).1
    have hj' : ((j : ℝ) + 1) * 1e-15 ≤ 1e-10 := by
      have : (j : ℝ) + 1 ≤ 100000 := by exact_mod_cast (by omega : j + 1 ≤ 100000)
      nlinarith
    have e : rest cov (root n cov) j i j ^ 2 ≤ (1e-5 * size cov j * size cov i) ^ 2 := by
      calc _ ≤ size cov i ^ 2 * (1e-10 * size cov j ^ 2) :=
            b.trans (mul_le_mul c (a.trans (mul_le_mul_of_nonneg_right hj' (sq_nonneg _))) d (sq_nonneg _))
        _ = _ := by ring
    have p : 0 ≤ 1e-5 * size cov j * size cov i := by have := size_nonneg (cov := cov) i; have := size_nonneg (cov := cov) j; positivity
    exact absurd (abs_le_of_sq_le_sq e p) (not_le.2 h1)

/-- **`L Lᵀ` is the covariance matrix**, for every matrix that errors can have in which nothing is left of a direction, or more than the rounding. -/
theorem root_exact (h : Possible n cov) (h0 : ∀ j < n, rest cov (root n cov) j j j = 0 ∨ (j + 1) * 1e-15 * size cov j ^ 2 < rest cov (root n cov) j j j)
    {i j : ℕ} (hi : i < n) (hj : j < n) : ∑ m ∈ range n, root n cov i m * root n cov j m = cov i j := by
  wlog hij : j ≤ i generalizing i j
  · rw [h.1, ← this hj hi (by omega)]; exact sum_congr rfl fun m _ => mul_comm _ _
  suffices e : cov i j - ∑ m ∈ range n, root n cov i m * root n cov j m = 0 by linarith
  rw [misses hj]
  by_cases hc : Counts n cov (root n cov) j
  · rw [(kept hj hij hc).1, sub_self]
  · have h1 : rest cov (root n cov) j j j = 0 := (h0 j hj).resolve_right (not_lt.2 (dropped_small h hc))
    rw [dropped hj hc, zero_mul, sub_zero]
    rcases hij.eq_or_lt with rfl | hlt
    · exact h1
    · have := rest_beside h hlt hi
      rw [h1, mul_zero] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

/-- **A direction without spread gives a column of zeros.** -/
theorem no_spread {j : ℕ} (hj : j < n) (h : rest cov (root n cov) j j j = 0) (i : ℕ) : root n cov i j = 0 :=
  dropped hj (fun hc => (kept hj le_rfl hc).2.ne' h) i

/-- `covariance`: with a correlation matrix that numbers can have, the matrix `ρᵢⱼ σᵢ σⱼ` is one that errors can have. -/
theorem covariance_possible {ρ : ℕ → ℕ → ℝ} (h : Possible n ρ) (σ : ℕ → ℝ) : Possible n fun i k => ρ i k * (σ i * σ k) :=
  ⟨fun i k => by simp only [h.1 i k]; ring, fun x => (h.2 fun i => x i * σ i).trans_eq <| by
    simp only [quad]; exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring⟩

/-- What comes back from `L` can always be had. -/
theorem square_possible (L : ℕ → ℕ → ℝ) : Possible n fun i k => ∑ m ∈ range n, L i m * L k m := by
  refine ⟨fun i k => sum_congr rfl fun m _ => mul_comm _ _, fun x => ?_⟩
  have : quad n (fun i k => ∑ m ∈ range n, L i m * L k m) x = ∑ m ∈ range n, (∑ i ∈ range n, x i * L i m) ^ 2 := by
    simp only [quad, mul_sum, sum_mul, sq]
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring
  rw [this]; exact sum_nonneg fun _ _ => sq_nonneg _

end triangle

/-! ### Many normal numbers at once -/

section noise
variable {n : ℕ}

/-- `n` independent normal numbers. -/
noncomputable def noise (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (noise n) := by unfold noise; infer_instance

/-- One polynomial of each number, all multiplied. -/
noncomputable def times (h : Fin n → ℝ[X]) (z : Fin n → ℝ) : ℝ := ∏ i, (h i).eval (z i)

lemma times_whole (h : Fin n → ℝ[X]) : Integrable (times h) (noise n) :=
  Integrable.fintype_prod (f := fun i x => (h i).eval x) fun i => polynomial_whole (h i)

lemma times_mean (h : Fin n → ℝ[X]) : ∫ z, times h z ∂noise n = ∏ i, mean fun z => (h i).eval z :=
  integral_fintype_prod_eq_prod fun i (x : ℝ) => (h i).eval x

lemma times_mul (h h' : Fin n → ℝ[X]) (z : Fin n → ℝ) : times h z * times h' z = times (h * h') z := by
  simp only [times, Pi.mul_apply, eval_mul, prod_mul_distrib]

lemma times_single (j : Fin n) (p : ℝ[X]) (z : Fin n → ℝ) : times (Pi.mulSingle j p) z = p.eval (z j) := by
  rw [times, prod_eq_single j (fun i _ hi => by rw [Pi.mulSingle_eq_of_ne hi, eval_one]) (by simp), Pi.mulSingle_eq_same]

lemma mean_one : mean (fun z => (1 : ℝ[X]).eval z) = 1 := by simp [mean]
lemma mean_X : mean (fun z => (X : ℝ[X]).eval z) = 0 := by simpa using power_mean_one
lemma mean_XX : mean (fun z => (X * X : ℝ[X]).eval z) = 1 := by
  have := power_mean_step 0
  rw [power_mean_zero] at this
  simpa [sq] using this

variable {ι : Type*} [Fintype ι]

/-- A sum of such products. -/
noncomputable def sums (c : ι → ℝ) (h : ι → Fin n → ℝ[X]) (z : Fin n → ℝ) : ℝ := ∑ s, c s * times (h s) z

lemma sums_whole (c : ι → ℝ) (h : ι → Fin n → ℝ[X]) : Integrable (sums c h) (noise n) :=
  integrable_finsetSum _ fun s _ => (times_whole (h s)).const_mul (c s)

lemma sums_mean (c : ι → ℝ) (h : ι → Fin n → ℝ[X]) : ∫ z, sums c h z ∂noise n = ∑ s, c s * ∏ i, mean fun z => (h s i).eval z := by
  simp only [sums]
  rw [integral_finsetSum _ fun s _ => (times_whole (h s)).const_mul (c s)]
  exact sum_congr rfl fun s _ => by rw [integral_const_mul, times_mean]

lemma sums_mul {κ : Type*} [Fintype κ] (c : ι → ℝ) (h : ι → Fin n → ℝ[X]) (d : κ → ℝ) (k : κ → Fin n → ℝ[X]) (z : Fin n → ℝ) :
    sums c h z * sums d k z = sums (fun s : ι × κ => c s.1 * d s.2) (fun s => h s.1 * k s.2) z := by
  rw [sums, sums, sum_mul_sum, sums, Fintype.sum_prod_type]
  exact sum_congr rfl fun s _ => sum_congr rfl fun t _ => by rw [← times_mul]; ring

lemma sums_memLp (c : ι → ℝ) (h : ι → Fin n → ℝ[X]) : MemLp (sums c h) 2 (noise n) := by
  rw [memLp_two_iff_integrable_sq (sums_whole c h).aestronglyMeasurable]
  exact (sums_whole (fun s : ι × ι => c s.1 * c s.2) fun s => h s.1 * h s.2).congr (ae_of_all _ fun z => by simp only [sq, sums_mul])

lemma sums_mean_mul {κ : Type*} [Fintype κ] (c : ι → ℝ) (h : ι → Fin n → ℝ[X]) (d : κ → ℝ) (k : κ → Fin n → ℝ[X]) :
    ∫ z, sums c h z * sums d k z ∂noise n = ∑ s, ∑ t, c s * d t * ∏ i, mean fun z => (h s i * k t i).eval z := by
  simp only [sums_mul, sums_mean, Fintype.sum_prod_type, Pi.mul_apply]

/-- The spreads of two things differ by no more than the spread of their difference. -/
lemma spread_near {X Y : (Fin n → ℝ) → ℝ} (hX : MemLp X 2 (noise n)) (hY : MemLp Y 2 (noise n)) :
    |√Var[fun z => X z + Y z; noise n] - √Var[X; noise n]| ≤ √Var[Y; noise n] := by
  have q : ∀ t : ℝ, 0 ≤ Var[X; noise n] * (t * t) + 2 * cov[X, Y; noise n] * t + Var[Y; noise n] := fun t => by
    have := variance_nonneg (fun z => t * X z + Y z) (noise n)
    rw [variance_fun_add (hX.const_mul t) hY, variance_const_mul, covariance_const_mul_left] at this
    linarith
  have d := discrim_le_zero q
  have a := variance_nonneg X (noise n)
  have b := variance_nonneg Y (noise n)
  have e := variance_nonneg (fun z => X z + Y z) (noise n)
  rw [discrim] at d
  have v := variance_fun_add hX hY
  have c : |cov[X, Y; noise n]| ≤ √Var[X; noise n] * √Var[Y; noise n] := by
    rw [← sqrt_mul a]; exact abs_le_sqrt (by linarith)
  have sx := sq_sqrt a; have sy := sq_sqrt b; have sz := sq_sqrt e
  have := sqrt_nonneg Var[X; noise n]; have := sqrt_nonneg Var[Y; noise n]; have := sqrt_nonneg Var[fun z => X z + Y z; noise n]
  obtain ⟨c1, c2⟩ := abs_le.1 c
  rw [abs_le]
  constructor
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

end noise

/-! ### What `propagate` gives by derivatives -/

section derivatives
variable {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (L : Fin n → Fin n → ℝ)

/-- `slope` in `_derivative`: what a whole error in the input `i` changes, on the tangent, and 0 where there is no error. -/
noncomputable def slopes (σ : Fin n → ℝ) (i : Fin n) : ℝ := if σ i = 0 then 0 else slope (fun s => f (Function.update x i s)) (x i) (σ i)

/-- `along` in `_derivative`: what one step along each column of `L` changes, on the tangent. -/
noncomputable def along (σ : Fin n → ℝ) (j : Fin n) : ℝ := ∑ i, L i j * if 0 < σ i then slopes f x σ i / σ i else 0

/-- `sigma`: the root of the sum of the squares. -/
noncomputable def sigma (a : Fin n → ℝ) : ℝ := √(∑ j, a j ^ 2)

/-- `covariance` of two outputs. -/
def covariance (a b : Fin n → ℝ) : ℝ := ∑ j, a j * b j

/-- `off` in `_derivative`: how far `f` strays from its tangent, `z` along the column `j`. -/
def off (a : Fin n → ℝ) (j : Fin n) (z : ℝ) : ℝ := f (fun i => x i + z * L i j) - f x - z * a j

open Classical in
/-- `used`: the columns that are not 0. -/
noncomputable def used : Finset (Fin n) := {j | ∃ i, L i j ≠ 0}

/-- `shift`: how far the mean strays. -/
noncomputable def shift (a : Fin n → ℝ) : ℝ := ∑ j ∈ used L, four (off f x L a j)

/-- `square`: the spread squared of what strays, along each column and for each two of them. -/
noncomputable def square (a : Fin n → ℝ) : ℝ := ∑ j ∈ used L, (four (fun z => off f x L a j z ^ 2) - four (off f x L a j) ^ 2)
  + ∑ j ∈ used L, ∑ k ∈ used L, if j < k then ((f (fun i => x i + near * (L i j + L i k)) - f (fun i => x i + near * L i j)
    - f (fun i => x i + near * L i k) + f x) / near ^ 2) ^ 2 else 0

/-- `sigma_error`: `stray` in `_derivative`. -/
noncomputable def stray (a : Fin n → ℝ) : ℝ := √(max (square f x L a + shift f x L a ^ 2) 0)

variable {f x L}

/-- Along a column of zeros nothing changes, so it does not matter that the code leaves it out. -/
lemma unused {j : Fin n} (h : j ∉ used L) (i : Fin n) : L i j = 0 := by
  classical
  by_contra hi
  exact h (by simp only [used, mem_filter, mem_univ, true_and]; exact ⟨i, hi⟩)

lemma along_unused {σ : Fin n → ℝ} {j : Fin n} (h : j ∉ used L) : along f x L σ j = 0 := by simp [along, unused h]

lemma shift_all {a : Fin n → ℝ} (ha : ∀ j ∉ used L, a j = 0) : shift f x L a = ∑ j, four (off f x L a j) :=
  sum_subset (subset_univ _) fun j _ hj => by simp [four, off, unused hj, ha j hj]

lemma square_all {a : Fin n → ℝ} (ha : ∀ j ∉ used L, a j = 0) : square f x L a = ∑ j, (four (fun z => off f x L a j z ^ 2) - four (off f x L a j) ^ 2)
    + ∑ j, ∑ k, if j < k then ((f (fun i => x i + near * (L i j + L i k)) - f (fun i => x i + near * L i j)
      - f (fun i => x i + near * L i k) + f x) / near ^ 2) ^ 2 else 0 := by
  rw [square]
  congr 1
  · exact sum_subset (subset_univ _) fun j _ hj => by simp [four, off, unused hj, ha j hj]
  · refine (sum_congr rfl fun j _ => sum_subset (subset_univ _) fun k _ hk => ?_).trans (sum_subset (subset_univ _) fun j _ hj => sum_eq_zero fun k _ => ?_)
    · simp [unused hk]
    · simp [unused hj]

/-- **A straight line comes out exactly**: for `f` linear in its inputs, `along` is `J L`, for every triangle in which an input without an error has a row of zeros. -/
theorem along_linear {b : ℝ} {J σ : Fin n → ℝ} (hf : ∀ y, f y = b + ∑ i, J i * y i) (hσ : ∀ i, 0 ≤ σ i) (hL : ∀ i, σ i = 0 → ∀ j, L i j = 0) (j : Fin n) :
    along f x L σ j = ∑ i, J i * L i j := by
  refine sum_congr rfl fun i _ => ?_
  rcases (hσ i).eq_or_lt with h | h
  · rw [hL i h.symm]; ring
  · have e : (fun s => f (Function.update x i s)) = fun s => (C (b + ∑ k ∈ univ.erase i, J k * x k) + C (J i) * X : ℝ[X]).eval s := by
      funext s
      rw [hf, ← add_sum_erase _ _ (mem_univ i), Function.update_self]
      have : ∑ k ∈ univ.erase i, J k * Function.update x i s k = ∑ k ∈ univ.erase i, J k * x k :=
        sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
      simp only [this, eval_add, eval_C, eval_mul, eval_X]; ring
    rw [ite_eq_left h, slopes, ite_eq_right h.ne', e, slope_exact ((natDegree_linear_le).trans' (by rw [add_comm]) |>.trans (by norm_num)) _ h.ne']
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X, mul_one, zero_add, eval_C]
    field_simp

/-- **`J C Jᵀ`**: for linear outputs `f` and `g`, the covariance that comes out is the covariance matrix `C = L Lᵀ` between their slopes. -/
theorem covariance_linear {g : (Fin n → ℝ) → ℝ} {b b' : ℝ} {J J' σ : Fin n → ℝ} (hf : ∀ y, f y = b + ∑ i, J i * y i) (hg : ∀ y, g y = b' + ∑ i, J' i * y i)
    (hσ : ∀ i, 0 ≤ σ i) (hL : ∀ i, σ i = 0 → ∀ j, L i j = 0) {C : Fin n → Fin n → ℝ} (hC : ∀ i k, ∑ j, L i j * L k j = C i k) :
    covariance (along f x L σ) (along g x L σ) = ∑ i, ∑ k, J i * C i k * J' k := by
  simp only [covariance, along_linear hf hσ hL, along_linear hg hσ hL, ← hC, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- `sigma` is the root of the covariance of an output with itself. -/
theorem sigma_eq (a : Fin n → ℝ) : sigma a = √(covariance a a) := by simp only [sigma, covariance, sq]

/-- **Of a straight line nothing strays**: `sigma_error` is 0. -/
theorem stray_linear {b : ℝ} {J σ : Fin n → ℝ} (hf : ∀ y, f y = b + ∑ i, J i * y i) (hσ : ∀ i, 0 ≤ σ i) (hL : ∀ i, σ i = 0 → ∀ j, L i j = 0) :
    stray f x L (along f x L σ) = 0 := by
  have h1 : ∀ j z, off f x L (along f x L σ) j z = 0 := fun j z => by
    rw [off, along_linear hf hσ hL, hf, hf, mul_sum]
    simp only [mul_add, sum_add_distrib]
    rw [show ∀ p q r s t : ℝ, r = s → p + (q + r) - (p + q) - s = 0 by intros; subst_vars; ring]
    exact b
    exact sum_congr rfl fun i _ => by ring
  have h2 : ∀ j k, f (fun i => x i + near * (L i j + L i k)) - f (fun i => x i + near * L i j) - f (fun i => x i + near * L i k) + f x = 0 := fun j k => by
    simp only [hf, mul_add, sum_add_distrib]; ring
  simp [stray, square, shift, h1, h2, four]

/-- Where the errors take the inputs, `z` steps along the columns of `L`. -/
def moved (x : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (z : Fin n → ℝ) (i : Fin n) : ℝ := x i + ∑ j, L i j * z j

/-- What the tangent leaves out. -/
def strays (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (a z : Fin n → ℝ) : ℝ := f (moved x L z) - f x - ∑ j, a j * z j

/-- A function that, along the columns of `L`, is a sum of polynomials of one step each, up to the fourth power, and of products of two steps. -/
structure Meets (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (L : Fin n → Fin n → ℝ) (P : Fin n → ℝ[X]) (b : Fin n → Fin n → ℝ) : Prop where
  whole : ∀ z, f (moved x L z) = f x + ∑ j, (P j).eval (z j) + ∑ j, ∑ k, if j < k then b j k * (z j * z k) else 0
  zero : ∀ j, (P j).eval 0 = 0
  degree : ∀ j, (P j).natDegree ≤ 4

lemma moved_single (j : Fin n) (z : ℝ) : moved x L (Pi.single j z) = fun i => x i + z * L i j := by
  funext i; simp [moved, Pi.single_apply, mul_comm]

lemma moved_two {j k : Fin n} (z : ℝ) : moved x L (fun i => (Pi.single j z : Fin n → ℝ) i + (Pi.single k z : Fin n → ℝ) i) = fun i => x i + z * (L i j + L i k) := by
  funext i; simp only [moved, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]; ring

variable {P : Fin n → ℝ[X]} {b : Fin n → Fin n → ℝ}

lemma Meets.off (h : Meets f x L P b) (a : Fin n → ℝ) (j : Fin n) (z : ℝ) : off f x L a j z = (P j - C (a j) * X).eval z := by
  have h1 := h.whole (Pi.single j z)
  have h2 : ∑ k, (P k).eval ((Pi.single j z : Fin n → ℝ) k) = (P j).eval z := by
    rw [sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, h.zero]) (by simp), Pi.single_eq_same]
  have h3 : (∑ i, ∑ k, if i < k then b i k * ((Pi.single j z : Fin n → ℝ) i * (Pi.single j z : Fin n → ℝ) k) else 0) = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun k _ => by
      split_ifs with hik
      · by_cases hi : i = j
        · rw [Pi.single_eq_of_ne (by rw [← hi]; exact hik.ne' : k ≠ j)]; ring
        · rw [Pi.single_eq_of_ne hi]; ring
      · rfl
  rw [h2, h3, moved_single] at h1
  rw [Errors.off, h1]; simp only [eval_sub, eval_mul, eval_C, eval_X]; ring

lemma Meets.pair (h : Meets f x L P b) {j k : Fin n} (hjk : j < k) :
    (f (fun i => x i + near * (L i j + L i k)) - f (fun i => x i + near * L i j) - f (fun i => x i + near * L i k) + f x) / near ^ 2 = b j k := by
  have s := h.off 0
  simp only [Errors.off, Pi.zero_apply, mul_zero, sub_zero, C_0, zero_mul] at s
  have h1 := h.whole (fun i => (Pi.single j near : Fin n → ℝ) i + (Pi.single k near : Fin n → ℝ) i)
  have v : ∀ i, ((Pi.single j near : Fin n → ℝ) i + (Pi.single k near : Fin n → ℝ) i) = if i = j then near else if i = k then near else 0 := fun i => by
    simp only [Pi.single_apply]
    split_ifs with h2 h3 h3
    · exact absurd (h2.symm.trans h3) hjk.ne
    · ring
    · ring
    · ring
  have h2 : ∑ i, (P i).eval ((Pi.single j near : Fin n → ℝ) i + (Pi.single k near : Fin n → ℝ) i) = (P j).eval near + (P k).eval near := by
    rw [Fintype.sum_eq_add j k hjk.ne fun i hi => by rw [v, ite_eq_right hi.1, ite_eq_right hi.2, h.zero]]
    rw [v, v, ite_eq_left rfl, ite_eq_right hjk.ne', ite_eq_left rfl]
  have h3 : (∑ i, ∑ l, if i < l then b i l * (((Pi.single j near : Fin n → ℝ) i + (Pi.single k near : Fin n → ℝ) i) * ((Pi.single j near : Fin n → ℝ) l + (Pi.single k near : Fin n → ℝ) l)) else 0)
      = b j k * near ^ 2 := by
    simp only [v]
    rw [sum_eq_single j, sum_eq_single k]
    · simp only [hjk, hjk.ne', ite_true, ite_false]; ring
    · intro l _ hl
      by_cases h4 : l = j
      · subst h4; simp
      · simp [h4, hl]
    · simp
    · intro i _ hi
      refine sum_eq_zero fun l _ => ?_
      by_cases h4 : i = k
      · subst h4
        by_cases h5 : l = j
        · subst h5; simp [hjk.not_gt]
        · by_cases h6 : l = i
          · subst h6; simp
          · simp [h5, h6]
      · simp [h4, hi]
    · simp
  rw [h2, h3, moved_two] at h1
  have hn : near ^ 2 ≠ 0 := pow_ne_zero _ near_pos.ne'
  rw [h1, div_eq_iff hn]
  linarith [s j near, s k near]

/-- The parts of what strays, each a product of polynomials of one step. -/
noncomputable def parts (P : Fin n → ℝ[X]) (a : Fin n → ℝ) : Fin n ⊕ Fin n × Fin n → Fin n → ℝ[X]
  | .inl j => Pi.mulSingle j (P j - C (a j) * X)
  | .inr (j, k) => Pi.mulSingle j X * Pi.mulSingle k X

@[inherit_doc parts] noncomputable def shares (b : Fin n → Fin n → ℝ) : Fin n ⊕ Fin n × Fin n → ℝ
  | .inl _ => 1
  | .inr (j, k) => if j < k then b j k else 0

lemma Meets.strays (h : Meets f x L P b) (a : Fin n → ℝ) : strays f x L a = sums (shares b) (parts P a) := by
  funext z
  rw [Errors.strays, h.whole, sums, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [shares, parts, times_single, ← times_mul, eval_X, one_mul, eval_sub, eval_mul, eval_C, sum_sub_distrib, ite_mul, zero_mul]
  ring

lemma mean_single_mul (i : Fin n) (p : ℝ[X]) (h : Fin n → ℝ[X]) {l : Fin n} (hl : l ≠ i) (h0 : mean (fun z => (h l).eval z) = 0) :
    ∏ m, mean (fun z => ((Pi.mulSingle i p : Fin n → ℝ[X]) m * h m).eval z) = 0 :=
  prod_eq_zero (mem_univ l) (by rw [Pi.mulSingle_eq_of_ne hl, one_mul, h0])

lemma mean_two (i j : Fin n) (p q : ℝ[X]) : ∏ m, mean (fun z => ((Pi.mulSingle i p : Fin n → ℝ[X]) m * (Pi.mulSingle j q : Fin n → ℝ[X]) m).eval z)
    = if i = j then mean fun z => (p * q).eval z else (mean fun z => p.eval z) * mean fun z => q.eval z := by
  split_ifs with h
  · subst h
    rw [prod_eq_single i (fun m _ hm => by rw [Pi.mulSingle_eq_of_ne hm, Pi.mulSingle_eq_of_ne hm, one_mul, mean_one]) (by simp),
      Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Fintype.prod_eq_mul i j h fun m hm => by rw [Pi.mulSingle_eq_of_ne hm.1, Pi.mulSingle_eq_of_ne hm.2, one_mul, mean_one]]
    rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne (Ne.symm h), mul_one, one_mul]

/-- The factor of a product of two steps in one place: its mean is 0 where one of the two stands. -/
lemma pair_at {j k : Fin n} (h : j ≠ k) (l : Fin n) : mean (fun z => ((Pi.mulSingle j X * Pi.mulSingle k X : Fin n → ℝ[X]) l).eval z)
    = if l = j ∨ l = k then 0 else 1 := by
  rw [Pi.mul_apply]
  by_cases h1 : l = j
  · subst h1; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h, mul_one, mean_X, ite_eq_left (Or.inl rfl)]
  · by_cases h2 : l = k
    · subst h2; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h1, one_mul, mean_X, ite_eq_left (Or.inr rfl)]
    · rw [Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2, mul_one, mean_one, ite_eq_right (by tauto)]

lemma mean_single_pair (i : Fin n) (p : ℝ[X]) {j k : Fin n} (h : j < k) :
    ∏ m, mean (fun z => ((Pi.mulSingle i p : Fin n → ℝ[X]) m * (Pi.mulSingle j X * Pi.mulSingle k X : Fin n → ℝ[X]) m).eval z) = 0 := by
  by_cases h1 : j = i
  · exact mean_single_mul i p _ (l := k) (h1 ▸ h.ne') (by rw [pair_at h.ne, ite_eq_left (Or.inr rfl)])
  · exact mean_single_mul i p _ h1 (by rw [pair_at h.ne, ite_eq_left (Or.inl rfl)])

lemma mean_pair_pair {j k l m : Fin n} (h : j < k) (h' : l < m) :
    ∏ i, mean (fun z => ((Pi.mulSingle j X * Pi.mulSingle k X : Fin n → ℝ[X]) i * (Pi.mulSingle l X * Pi.mulSingle m X : Fin n → ℝ[X]) i).eval z)
      = if j = l ∧ k = m then 1 else 0 := by
  split_ifs with hs
  · obtain ⟨rfl, rfl⟩ := hs
    refine prod_eq_one fun i _ => ?_
    simp only [Pi.mul_apply]
    by_cases h1 : i = j
    · subst h1; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h.ne, mul_one, mean_XX]
    · by_cases h2 : i = k
      · subst h2; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h1, one_mul, mean_XX]
      · rw [Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2, mul_one, mul_one, mean_one]
  · -- one of the two places of the first pair is not in the second
    have : ∃ i, (i = j ∨ i = k) ∧ ¬(i = l ∨ i = m) := by
      by_contra! hc
      have h1 := hc j (Or.inl rfl)
      have h2 := hc k (Or.inr rfl)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact h.ne (h1.trans h2.symm)
      · exact hs ⟨h1, h2⟩
      · rw [h1, h2] at h; exact absurd h h'.not_gt
      · exact h.ne (h1.trans h2.symm)
    obtain ⟨i, h1, h2⟩ := this
    refine prod_eq_zero (mem_univ i) ?_
    simp only [not_or] at h2
    have h3 : (Pi.mulSingle l X * Pi.mulSingle m X : Fin n → ℝ[X]) i = 1 := by
      rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne h2.1, Pi.mulSingle_eq_of_ne h2.2, mul_one]
    rw [h3, mul_one, pair_at h.ne, ite_eq_left h1]

/-- The mean of what strays is `shift`. -/
lemma Meets.shift (h : Meets f x L P b) {a : Fin n → ℝ} (ha : ∀ j ∉ used L, a j = 0) : ∫ z, Errors.strays f x L a z ∂noise n = shift f x L a := by
  have hd : ∀ j, (P j - C (a j) * X).natDegree ≤ 9 := fun j =>
    (natDegree_sub_le _ _).trans (max_le ((h.degree j).trans (by norm_num)) ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))))
  rw [shift_all ha, h.strays, sums_mean, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∀ j k, shares b (.inr (j, k)) * ∏ i, mean (fun z => (parts P a (.inr (j, k)) i).eval z) = 0 := fun j k => by
    simp only [shares, parts]
    split_ifs with hjk
    · rw [prod_eq_zero (mem_univ j) (by rw [pair_at hjk.ne, ite_eq_left (Or.inl rfl)]), mul_zero]
    · rw [zero_mul]
  simp only [h1, sum_const_zero, add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [show Errors.off f x L a j = fun z => (P j - C (a j) * X).eval z from funext (h.off a j), four_exact (hd j) (by simp [h.zero])]
  simp only [shares, parts, one_mul]
  rw [prod_eq_single j (fun m _ hm => by rw [Pi.mulSingle_eq_of_ne hm, mean_one]) (by simp), Pi.mulSingle_eq_same]

/-- The mean square of what strays is `square + shift²`. -/
lemma Meets.square (h : Meets f x L P b) {a : Fin n → ℝ} (ha : ∀ j ∉ used L, a j = 0) :
    ∫ z, Errors.strays f x L a z ^ 2 ∂noise n = square f x L a + Errors.shift f x L a ^ 2 := by
  set Q : Fin n → ℝ[X] := fun j => P j - C (a j) * X with hQ
  have hd : ∀ j, (Q j).natDegree ≤ 4 := fun j =>
    (natDegree_sub_le _ _).trans (max_le (h.degree j) ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))))
  have h0 : ∀ j, (Q j).eval 0 = 0 := fun j => by simp [hQ, h.zero]
  have f1 : ∀ j, four (Errors.off f x L a j) = mean fun z => (Q j).eval z := fun j => by
    rw [show Errors.off f x L a j = fun z => (Q j).eval z from funext (h.off a j), four_exact ((hd j).trans (by norm_num)) (h0 j)]
  have f2 : ∀ j, four (fun z => Errors.off f x L a j z ^ 2) = mean fun z => (Q j * Q j).eval z := fun j => by
    rw [← four_exact (natDegree_mul_le.trans (by linarith [hd j])) (by rw [eval_mul, h0, mul_zero])]
    simp only [h.off a j, eval_mul, sq, hQ]
  have cross : ∀ i j k, shares b (.inr (j, k)) * ∏ m, mean (fun z => (parts P a (.inl i) m * parts P a (.inr (j, k)) m).eval z) = 0 := fun i j k => by
    simp only [shares, parts]
    split_ifs with hjk
    · rw [mean_single_pair i _ hjk, mul_zero]
    · rw [zero_mul]
  simp only [h.strays a, sq, sums_mean_mul]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, sum_add_distrib]
  have e1 : (∑ i, ∑ j, shares b (.inl i) * shares b (.inl j) * ∏ m, mean (fun z => (parts P a (.inl i) m * parts P a (.inl j) m).eval z))
      = ∑ i, ((mean fun z => (Q i * Q i).eval z) - (mean fun z => (Q i).eval z) ^ 2) + (∑ i, mean fun z => (Q i).eval z) ^ 2 := by
    rw [sq, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [shares, parts, mean_two, one_mul]
    have g : ∀ j, (if i = j then mean fun z => ((P i - C (a i) * X) * (P j - C (a j) * X)).eval z
        else (mean fun z => (P i - C (a i) * X).eval z) * mean fun z => (P j - C (a j) * X).eval z)
        = (if i = j then (mean fun z => (Q i * Q i).eval z) - (mean fun z => (Q i).eval z) ^ 2 else 0) + (mean fun z => (Q i).eval z) * mean fun z => (Q j).eval z := fun j => by
      split_ifs with hij
      · subst hij; ring
      · ring
    simp only [g, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have e2 : (∑ i, ∑ q : Fin n × Fin n, shares b (.inl i) * shares b (.inr q) * ∏ m, mean (fun z => (parts P a (.inl i) m * parts P a (.inr q) m).eval z)) = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun q _ => by rw [mul_assoc, cross i q.1 q.2, mul_zero]
  have e3 : (∑ q : Fin n × Fin n, ∑ i, shares b (.inr q) * shares b (.inl i) * ∏ m, mean (fun z => (parts P a (.inr q) m * parts P a (.inl i) m).eval z)) = 0 :=
    sum_eq_zero fun q _ => sum_eq_zero fun i _ => by
      have := cross i q.1 q.2
      simp only [mul_comm (parts P a (.inl i) _)] at this
      rw [mul_right_comm, this, zero_mul]
  have e4 : (∑ q : Fin n × Fin n, ∑ r : Fin n × Fin n, shares b (.inr q) * shares b (.inr r)
      * ∏ m, mean (fun z => (parts P a (.inr q) m * parts P a (.inr r) m).eval z)) = ∑ j, ∑ k, if j < k then b j k ^ 2 else 0 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [sum_eq_single (j, k)]
    · simp only [shares, parts]
      split_ifs with hjk
      · rw [mean_pair_pair hjk hjk, ite_eq_left ⟨rfl, rfl⟩]; ring
      · ring
    · rintro ⟨l, m⟩ - hne
      simp only [shares, parts]
      split_ifs with h1 h2
      · rw [mean_pair_pair h1 h2, ite_eq_right fun hs => hne (by rw [hs.1, hs.2]), mul_zero]
      all_goals ring
    · simp
  rw [e1, e2, e3, e4, square_all ha, shift_all ha]
  simp only [f1, f2]
  have e5 : (∑ j, ∑ k, if j < k then ((f (fun i => x i + near * (L i j + L i k)) - f (fun i => x i + near * L i j)
      - f (fun i => x i + near * L i k) + f x) / near ^ 2) ^ 2 else 0) = ∑ j, ∑ k, if j < k then b j k ^ 2 else 0 :=
    sum_congr rfl fun j _ => sum_congr rfl fun k _ => by split_ifs with hjk <;> [rw [h.pair hjk]; rfl]
  rw [e5]; ring

/-- **`sigma_error` is the root mean square of `f` less its tangent**, over the normal distribution of the errors, for functions of this kind. -/
theorem stray_exact (h : Meets f x L P b) {a : Fin n → ℝ} (ha : ∀ j ∉ used L, a j = 0) :
    stray f x L a = √(∫ z, (f (moved x L z) - f x - ∑ j, a j * z j) ^ 2 ∂noise n) := by
  have e := h.square ha
  rw [stray, ← e, max_eq_left (integral_nonneg fun _ => sq_nonneg _)]; rfl

lemma tangent_sums (a : Fin n → ℝ) : (fun z : Fin n → ℝ => ∑ j, a j * z j) = sums a fun j => Pi.mulSingle j X := by
  funext z; simp [sums, times_single]

lemma tangent_mean (a : Fin n → ℝ) : ∫ z, ∑ j, a j * z j ∂noise n = 0 := by
  rw [tangent_sums, sums_mean]
  exact sum_eq_zero fun j _ => by rw [prod_eq_zero (mem_univ j) (by rw [Pi.mulSingle_eq_same, mean_X]), mul_zero]

/-- What two sums of normal numbers have in common: with the rows of `L` for `a` and `a'`, so the samples `x + L z` spread as their covariance matrix `L Lᵀ` says. -/
theorem samples_spread (a a' : Fin n → ℝ) : ∫ z, (∑ j, a j * z j) * (∑ j, a' j * z j) ∂noise n = ∑ j, a j * a' j := by
  have e1 := tangent_sums a; have e2 := tangent_sums a'
  simp only [funext_iff] at e1 e2
  simp only [e1, e2, sums_mean_mul, mean_two, mean_XX, mean_X, mul_zero, mul_ite, mul_one, sum_ite_eq, mem_univ, ite_true]

/-- **How far off the derivative's results are at most**, where `sigma_error` is exact: the true mean of `f` is no further from `value`, and its true spread no
further from `sigma`, than `sigma_error`. -/
theorem derivative_near (h : Meets f x L P b) {a : Fin n → ℝ} (ha : ∀ j ∉ used L, a j = 0) :
    |∫ z, f (moved x L z) ∂noise n - f x| ≤ stray f x L a ∧ |√Var[fun z => f (moved x L z); noise n] - sigma a| ≤ stray f x L a := by
  set T : (Fin n → ℝ) → ℝ := fun z => ∑ j, a j * z j with hT
  set D := Errors.strays f x L a with hD
  have mT : MemLp T 2 (noise n) := by rw [hT, tangent_sums]; exact sums_memLp _ _
  have mD : MemLp D 2 (noise n) := by rw [hD, h.strays]; exact sums_memLp _ _
  have e : (fun z => f (moved x L z)) = fun z => f x + (T + D) z := by funext z; simp only [hT, hD, Errors.strays, Pi.add_apply]; ring
  have eT : ∫ z, T z ∂noise n = 0 := tangent_mean a
  have vT : Var[T; noise n] = ∑ j, a j ^ 2 := by
    rw [variance_eq_sub mT, eT]
    have := samples_spread a a
    simp only [← sq] at this
    simpa using this
  have vD := variance_eq_sub mD
  have s0 : stray f x L a = √(∫ z, D z ^ 2 ∂noise n) := stray_exact h ha
  have e2 : ∫ z, (D ^ 2) z ∂noise n = ∫ z, D z ^ 2 ∂noise n := rfl
  rw [e2] at vD
  constructor
  · rw [e, integral_add (integrable_const _) ((mT.integrable one_le_two).add (mD.integrable one_le_two)),
      integral_add' (mT.integrable one_le_two) (mD.integrable one_le_two), eT]
    simp only [integral_const, probReal_univ, one_smul, zero_add, add_sub_cancel_left]
    rw [s0]
    exact abs_le_sqrt (by linarith [variance_nonneg D (noise n)])
  · rw [e, variance_const_add (mT.add mD).aestronglyMeasurable, sigma, ← vT, s0]
    refine (spread_near mT mD).trans (sqrt_le_sqrt ?_)
    linarith [sq_nonneg (∫ z, D z ∂noise n)]

/-- **Independent errors**: with `L` the errors on the diagonal, that holds for every polynomial of the fourth order at most in which two inputs meet only as a product. -/
theorem independent_exact {c : ℝ} {p : Fin n → ℝ[X]} {B : Fin n → Fin n → ℝ} (hp : ∀ i, (p i).natDegree ≤ 4)
    (hf : ∀ y, f y = c + ∑ i, (p i).eval (y i) + ∑ i, ∑ k, if i < k then B i k * (y i * y k) else 0) (x σ : Fin n → ℝ) :
    ∃ P b, Meets f x (fun i j => if i = j then σ i else 0) P b := by
  refine ⟨fun j => (p j).comp (C (x j) + C (σ j) * X) - C ((p j).eval (x j))
      + C (σ j * ((∑ i, if i < j then B i j * x i else 0) + ∑ k, if j < k then B j k * x k else 0)) * X, fun j k => B j k * (σ j * σ k), fun z => ?_, fun j => by simp, fun j => ?_⟩
  · have m : ∀ i, moved x (fun i j => if i = j then σ i else 0) z i = x i + σ i * z i := fun i => by simp [moved]
    simp only [hf, m, eval_add, eval_sub, eval_comp, eval_mul, eval_C, eval_X, sum_add_distrib, sum_sub_distrib, mul_add, add_mul]
    have e1 : (∑ j, σ j * (∑ i, if i < j then B i j * x i else 0) * z j) = ∑ i, ∑ k, if i < k then B i k * (x i * (σ k * z k)) else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by split_ifs <;> ring
    have e2 : (∑ j, σ j * (∑ k, if j < k then B j k * x k else 0) * z j) = ∑ i, ∑ k, if i < k then B i k * (σ i * z i * x k) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum, sum_mul]; exact sum_congr rfl fun i _ => by split_ifs <;> ring
    have e3 : (∑ i, ∑ k, if i < k then B i k * (x i * x k) + B i k * (σ i * z i * x k) + (B i k * (x i * (σ k * z k)) + B i k * (σ i * z i * (σ k * z k))) else 0)
        = (∑ i, ∑ k, if i < k then B i k * (x i * x k) else 0) + (∑ i, ∑ k, if i < k then B i k * (σ i * z i * x k) else 0)
          + ((∑ i, ∑ k, if i < k then B i k * (x i * (σ k * z k)) else 0) + ∑ i, ∑ k, if i < k then B i k * (σ i * σ k) * (z i * z k) else 0) := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [e1, e2, e3]; ring
  · refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ (by simp))) ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))))
    rw [natDegree_comp]
    refine (Nat.mul_le_mul (hp j) (show natDegree (C (x j) + C (σ j) * X) ≤ 1 by rw [add_comm]; exact natDegree_linear_le)).trans (by norm_num)

/-- **Errors that go together**: with any triangle `L`, it holds for every polynomial of the second order. -/
theorem quadratic_exact {c : ℝ} {J : Fin n → ℝ} {B : Fin n → Fin n → ℝ} (hf : ∀ y, f y = c + ∑ i, J i * y i + ∑ i, ∑ k, B i k * (y i * y k))
    (x : Fin n → ℝ) (L : Fin n → Fin n → ℝ) : ∃ P b, Meets f x L P b := by
  set q : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun u v => ∑ i, ∑ k, B i k * (u i * v k) with hq
  set col : Fin n → Fin n → ℝ := fun j i => L i j with hcol
  have q1 : ∀ u v w, q (fun i => u i + v i) w = q u w + q v w := fun u v w => by simp only [hq, add_mul, mul_add, sum_add_distrib]
  have q2 : ∀ u v w, q u (fun i => v i + w i) = q u v + q u w := fun u v w => by simp only [hq, mul_add, sum_add_distrib]
  have s1 : ∀ (z : Fin n → ℝ) w, q (fun i => ∑ j, L i j * z j) w = ∑ j, z j * q (col j) w := fun z w => by
    simp only [hq, hcol, sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  have s2 : ∀ (z : Fin n → ℝ) w, q w (fun i => ∑ j, L i j * z j) = ∑ j, z j * q w (col j) := fun z w => by
    simp only [hq, hcol, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  refine ⟨fun j => C ((∑ i, J i * L i j) + q x (col j) + q (col j) x) * X + C (q (col j) (col j)) * X ^ 2,
    fun j k => q (col j) (col k) + q (col k) (col j), fun z => ?_, fun j => by simp, fun j => ?_⟩
  · have e0 : ∑ i, J i * moved x L z i = ∑ i, J i * x i + ∑ j, (∑ i, J i * L i j) * z j := by
      simp only [moved, mul_add, sum_add_distrib, mul_sum, sum_mul]
      congr 1; rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have e1 : (∑ i, ∑ k, B i k * (moved x L z i * moved x L z k)) = q x x + ∑ j, z j * q x (col j) + ∑ j, z j * q (col j) x + ∑ j, ∑ k, z j * (z k * q (col j) (col k)) := by
      change q (moved x L z) (moved x L z) = _
      rw [show moved x L z = fun i => x i + ∑ j, L i j * z j from rfl, q1, q2, q2, s1, s1, s2]
      simp only [s2, mul_sum]; ring
    have e2 : (∑ j, ∑ k, z j * (z k * q (col j) (col k))) = ∑ j, q (col j) (col j) * z j ^ 2
        + ∑ j, ∑ k, if j < k then (q (col j) (col k) + q (col k) (col j)) * (z j * z k) else 0 := by
      have t : ∀ j k, z j * (z k * q (col j) (col k)) = (if j = k then q (col j) (col j) * z j ^ 2 else 0)
          + (if j < k then q (col j) (col k) * (z j * z k) else 0) + (if k < j then q (col j) (col k) * (z j * z k) else 0) := fun j k => by
        rcases lt_trichotomy j k with h | h | h
        · simp [h, h.ne, h.not_gt]; ring
        · subst h; simp; ring
        · simp [h, h.ne', h.not_gt]; ring
      simp only [t, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
      rw [add_assoc]; congr 1
      rw [sum_comm (f := fun j k => if k < j then _ else _), ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hf, hf, e0, e1, e2]
    have e3 : (∑ i, ∑ k, B i k * (x i * x k)) = q x x := rfl
    have e4 : (∑ j, eval (z j) (C ((∑ i, J i * L i j) + q x (col j) + q (col j) x) * X + C (q (col j) (col j)) * X ^ 2))
        = ∑ j, (∑ i, J i * L i j) * z j + ∑ j, z j * q x (col j) + ∑ j, z j * q (col j) x + ∑ j, q (col j) (col j) * z j ^ 2 := by
      simp only [← sum_add_distrib, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      exact sum_congr rfl fun j _ => by ring
    rw [e3, e4]; ring
  · refine (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by norm_num))) ((natDegree_C_mul_le _ _).trans ?_))
    rw [natDegree_X_pow]; norm_num

end derivatives

/-! ### All of `propagate` for straight lines -/

/-- An input without an error has a row of zeros. -/
theorem row_zero {n : ℕ} {cov : ℕ → ℕ → ℝ} (h : Possible n cov) {i : ℕ} (hi : i < n) (h0 : size cov i = 0) (j : ℕ) (hj : j < n) : root n cov i j = 0 := by
  have h1 : cov i i ≤ 0 := by
    have := sqrt_eq_zero'.1 h0
    exact (le_max_left _ _).trans this
  have h2 := misses (cov := cov) (i := i) hi
  have h3 : 0 ≤ rest cov (root n cov) i i i - root n cov i i * root n cov i i := by
    by_cases hc : Counts n cov (root n cov) i
    · rw [(kept hi le_rfl hc).1, sub_self]
    · rw [dropped hi hc, zero_mul, sub_zero]; exact (rest_diag h le_rfl hi).1
  have h4 : ∑ m ∈ range n, root n cov i m * root n cov i m = 0 := le_antisymm (by linarith) (sum_nonneg fun m _ => mul_self_nonneg _)
  exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun m _ => mul_self_nonneg _).1 h4 j (mem_range.2 hj))

/-- **For straight lines `propagate` is exact**: from a covariance matrix `cov` that errors can have, two linear outputs get the covariance `J cov Jᵀ`, and the
`sigma_error` 0. As in `root_exact`, nothing or more than the rounding may be left of each direction. -/
theorem propagate_linear {n : ℕ} {cov : ℕ → ℕ → ℝ} (h : Possible n cov)
    (h0 : ∀ j < n, rest cov (root n cov) j j j = 0 ∨ (j + 1) * 1e-15 * size cov j ^ 2 < rest cov (root n cov) j j j)
    {f g : (Fin n → ℝ) → ℝ} {b b' : ℝ} {J J' : Fin n → ℝ} (hf : ∀ y, f y = b + ∑ i, J i * y i) (hg : ∀ y, g y = b' + ∑ i, J' i * y i) (x : Fin n → ℝ) :
    covariance (along f x (fun i j => root n cov i j) fun i => size cov i) (along g x (fun i j => root n cov i j) fun i => size cov i)
        = ∑ i : Fin n, ∑ k : Fin n, J i * cov i k * J' k ∧
      stray f x (fun i j => root n cov i j) (along f x (fun i j => root n cov i j) fun i => size cov i) = 0 := by
  have hσ : ∀ i : Fin n, 0 ≤ size cov i := fun i => size_nonneg _
  have hL : ∀ i : Fin n, size cov i = 0 → ∀ j : Fin n, root n cov i j = 0 := fun i hi j => row_zero h i.2 hi j j.2
  refine ⟨covariance_linear hf hg hσ hL fun i k => ?_, stray_linear hf hσ hL⟩
  rw [← root_exact h h0 i.2 k.2, sum_range]

end QMKitChecks.Errors
