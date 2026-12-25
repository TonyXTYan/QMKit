/-
Ghost imaging with pairs, as in QMKit's `ghost`: the joint density, the beam, the clicks behind an object, the ghost image and the number of Einstein, Podolsky and
Rosen.
-/
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# `Source` of `ghost.py`

A source is a sum of Gaussian parts in each plane, each with a weight, a variance `v` on either side and a covariance `c`, the same along x and y.

* `pair_normal` : what `joint` multiplies for one axis is the normal density of two numbers with the variances `v` and the covariance `c`.
* `pair_beam`, `pair_var`, `pair_cov` : summed over the partner it is the beam, and `v` and `c` are its variance and covariance.
* `beam_marginal` : `beam` is `joint` summed over where the partner is.
* `click_eq` : `click` is the integral of the beam over the rectangles.
* `image_eq` : `image` is the integral of `joint` over the rectangles for the first particle, with the partner at the place in the image.
* `entangled_product`, `classical_product`, `thermal_product` : `product` is `δ/(2 spread)` for entangled pairs, 1 for classical ones and more than 1 for thermal
light.
* `entangled_pure` : entangled pairs have the least uncertainty that there is, in the distance and in the middle of the pair alike.
* `thermal_bunched` : the joint density of thermal light is that of two beams on their own times `1 + exp(−d²/(2 g))`, with `d` the distance and `g` the grain.

The rectangles are summed as they come, so where two overlap the object counts twice, here as in the code. The function erf is its defining integral here, and
`math.erf` is taken at its word.
-/

namespace QMKitChecks.Ghost

open Real Finset MeasureTheory ProbabilityTheory

/-! ### One axis -/

/-- `_gauss`. -/
noncomputable def gauss (x var : ℝ) : ℝ := exp (-x * x / (2 * var)) / √(2 * π * var)

/-- What `joint` multiplies for one axis: the first at `a`, the second at `b`. -/
noncomputable def pair (v c a b : ℝ) : ℝ := gauss a v * gauss (b - c / v * a) (v - c ^ 2 / v)

lemma left_pos {v c : ℝ} (h : |c| < v) : 0 < v ∧ 0 < v - c ^ 2 / v := by
  have hv : 0 < v := (abs_nonneg c).trans_lt h
  refine ⟨hv, ?_⟩
  rw [sub_pos, div_lt_iff₀ hv, ← sq_abs c]
  nlinarith [abs_nonneg c]

/-- **It is the normal density with the variances `v`, `v` and the covariance `c`.** -/
theorem pair_normal {v c : ℝ} (h : |c| < v) (a b : ℝ) :
    pair v c a b = exp (-(v * a ^ 2 - 2 * c * a * b + v * b ^ 2) / (2 * (v ^ 2 - c ^ 2))) / (2 * π * √(v ^ 2 - c ^ 2)) := by
  obtain ⟨hv, hl⟩ := left_pos h
  have hd : 0 < v ^ 2 - c ^ 2 := by
    have : v ^ 2 - c ^ 2 = v * (v - c ^ 2 / v) := by field_simp
    rw [this]; positivity
  have e1 : v - c ^ 2 / v = (v ^ 2 - c ^ 2) / v := by field_simp
  rw [pair, gauss, gauss, div_mul_div_comm, ← exp_add, ← sqrt_mul (by positivity)]
  congr 1
  · congr 1; rw [e1]; field_simp; ring
  · rw [e1, show 2 * π * v * (2 * π * ((v ^ 2 - c ^ 2) / v)) = (2 * π) ^ 2 * (v ^ 2 - c ^ 2) by field_simp, sqrt_mul (by positivity), sqrt_sq (by positivity)]

/-- Either particle may be called the first. -/
theorem pair_swap {v c : ℝ} (h : |c| < v) (a b : ℝ) : pair v c a b = pair v c b a := by
  rw [pair_normal h, pair_normal h]; congr 3; ring

lemma gauss_pdf {v : ℝ} (hv : 0 < v) (m x : ℝ) : gauss (x - m) v = gaussianPDFReal m v.toNNReal x := by
  rw [gauss, gaussianPDFReal_def, div_eq_inv_mul, Real.coe_toNNReal v hv.le]
  congr 2
  ring

lemma gauss_one {v : ℝ} (hv : 0 < v) (m : ℝ) : Integrable (fun x => gauss (x - m) v) ∧ ∫ x, gauss (x - m) v = 1 := by
  simp_rw [gauss_pdf hv]
  exact ⟨integrable_gaussianPDFReal _ _, integral_gaussianPDFReal_eq_one _ (Real.toNNReal_pos.2 hv).ne'⟩

lemma gauss_mean {v : ℝ} (hv : 0 < v) (m : ℝ) : ∫ x, gauss (x - m) v * x = m := by
  simp_rw [gauss_pdf hv]
  have h := integral_gaussianReal_eq_integral_smul (μ := m) (v := v.toNNReal) (f := fun x : ℝ => x) (Real.toNNReal_pos.2 hv).ne'
  rw [integral_id_gaussianReal] at h
  exact h.symm

lemma gauss_var {v : ℝ} (hv : 0 < v) : ∫ x, gauss x v * x ^ 2 = v := by
  have hv' : v.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hv).ne'
  have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := v.toNNReal) (f := fun x : ℝ => x ^ 2) hv'
  have h2 := variance_of_integral_eq_zero (μ := gaussianReal 0 v.toNNReal) (X := id) aemeasurable_id (by simp only [id]; exact integral_id_gaussianReal)
  rw [variance_id_gaussianReal, Real.coe_toNNReal v hv.le] at h2
  simp only [id] at h2
  rw [h] at h2
  simp only [smul_eq_mul] at h2
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans h2.symm
  rw [← gauss_pdf hv, sub_zero]

/-- **Summed over the partner the pair density is the beam's.** -/
theorem pair_beam {v c : ℝ} (h : |c| < v) (a : ℝ) : ∫ b, pair v c a b = gauss a v := by
  simp only [pair]; rw [integral_const_mul, (gauss_one (left_pos h).2 _).2, mul_one]

/-- **`v` is the variance on either side.** -/
theorem pair_var {v c : ℝ} (h : |c| < v) : ∫ a, ∫ b, pair v c a b * a ^ 2 = v := by
  simp_rw [integral_mul_const, pair_beam h]; exact gauss_var (left_pos h).1

/-- **And `c` is the covariance.** -/
theorem pair_cov {v c : ℝ} (h : |c| < v) : ∫ a, ∫ b, pair v c a b * (a * b) = c := by
  obtain ⟨hv, hl⟩ := left_pos h
  have e : ∀ a, ∫ b, pair v c a b * (a * b) = gauss a v * a ^ 2 * (c / v) := fun a => by
    have : ∀ b, pair v c a b * (a * b) = gauss a v * a * (gauss (b - c / v * a) (v - c ^ 2 / v) * b) := fun b => by rw [pair]; ring
    simp_rw [this]
    rw [integral_const_mul, gauss_mean hl]; ring
  simp_rw [e]
  rw [integral_mul_const, gauss_var hv]; field_simp

/-! ### The error function -/

/-- erf. -/
noncomputable def erf (x : ℝ) : ℝ := 2 / √π * ∫ t in (0 : ℝ)..x, exp (-t ^ 2)

/-- Half the difference of two values of erf is the part of a Gaussian in between. -/
theorem erf_gauss {v : ℝ} (hv : 0 < v) (m x0 x1 : ℝ) : ∫ x in x0..x1, gauss (x - m) v = (erf ((x1 - m) / √(2 * v)) - erf ((x0 - m) / √(2 * v))) / 2 := by
  have hs : 0 < √(2 * v) := sqrt_pos.2 (by positivity)
  have hs2 : √(2 * v) ^ 2 = 2 * v := sq_sqrt (by positivity)
  have hc : Continuous fun t : ℝ => exp (-t ^ 2) := by fun_prop
  have e : ∀ x, gauss (x - m) v = (√(2 * v))⁻¹ * (√π)⁻¹ * exp (-((x - m) / √(2 * v)) ^ 2) := fun x => by
    rw [gauss, show 2 * π * v = 2 * v * π by ring, sqrt_mul (by positivity), div_pow, hs2, div_eq_inv_mul, mul_inv]
    congr 2; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  have h1 : ∫ x in x0..x1, exp (-((x - m) / √(2 * v)) ^ 2) = √(2 * v) * ∫ t in (x0 - m) / √(2 * v)..(x1 - m) / √(2 * v), exp (-t ^ 2) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => exp (-(x / √(2 * v)) ^ 2)) m, intervalIntegral.integral_comp_div (fun t => exp (-t ^ 2)) hs.ne',
        smul_eq_mul]
  rw [h1, erf, erf, ← mul_sub, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  field_simp

/-! ### A source -/

/-- The parts of a source in one plane. -/
structure Parts (ι : Type*) where
  weight : ι → ℝ
  var : ι → ℝ
  cov : ι → ℝ
  narrow : ∀ i, |cov i| < var i

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `joint`. -/
noncomputable def joint (s : Parts ι) (first second : ℝ × ℝ) : ℝ :=
  ∑ i, s.weight i * (pair (s.var i) (s.cov i) first.1 second.1 * pair (s.var i) (s.cov i) first.2 second.2)

/-- `beam`. -/
noncomputable def beam (s : Parts ι) (x y : ℝ) : ℝ := ∑ i, s.weight i * (gauss x (s.var i) * gauss y (s.var i))

/-- `click`, with the rectangles `[x0, x1, y0, y1]`. -/
noncomputable def click (s : Parts ι) (x0 x1 y0 y1 : κ → ℝ) : ℝ :=
  ∑ i, s.weight i * (∑ r, (erf (x1 r / √(2 * s.var i)) - erf (x0 r / √(2 * s.var i))) * (erf (y1 r / √(2 * s.var i)) - erf (y0 r / √(2 * s.var i)))) / 4

/-- `side`, inside `image`. -/
noncomputable def side (v c q lo hi : ℝ) : ℝ :=
  gauss q v * (erf ((hi - c / v * q) / √(2 * (v - c ^ 2 / v))) - erf ((lo - c / v * q) / √(2 * (v - c ^ 2 / v)))) / 2

/-- `image`. -/
noncomputable def image (s : Parts ι) (x0 x1 y0 y1 : κ → ℝ) (x y : ℝ) : ℝ :=
  ∑ i, s.weight i * ∑ r, side (s.var i) (s.cov i) x (x0 r) (x1 r) * side (s.var i) (s.cov i) y (y0 r) (y1 r)

lemma gauss_cont (v : ℝ) : Continuous fun x => gauss x v := by unfold gauss; fun_prop

lemma pair_cont (v c b : ℝ) : Continuous fun a => pair v c a b := by unfold pair gauss; fun_prop

/-- **The beam is the joint density summed over where the partner is.** -/
theorem beam_marginal (s : Parts ι) (x y : ℝ) : ∫ x', ∫ y', joint s (x, y) (x', y') = beam s x y := by
  have hi : ∀ i a, Integrable fun b => pair (s.var i) (s.cov i) a b := fun i a => (gauss_one (left_pos (s.narrow i)).2 _).1.const_mul _
  simp only [joint, beam]
  have h1 : ∀ x', ∫ y', ∑ i, s.weight i * (pair (s.var i) (s.cov i) x x' * pair (s.var i) (s.cov i) y y')
      = ∑ i, s.weight i * (pair (s.var i) (s.cov i) x x' * gauss y (s.var i)) := fun x' => by
    rw [integral_finsetSum _ fun i _ => ((hi i y).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, pair_beam (s.narrow i)]
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => ((hi i x).mul_const _).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_mul_const, pair_beam (s.narrow i)]

/-- Sums of products over a rectangle, for both theorems below. -/
private lemma over_rect (w : ι → ℝ) (f g : ι → ℝ → ℝ) (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) (x0 x1 y0 y1 : ℝ) :
    ∫ x in x0..x1, ∫ y in y0..y1, ∑ i, w i * (f i x * g i y) = ∑ i, w i * ((∫ x in x0..x1, f i x) * ∫ y in y0..y1, g i y) := by
  have h1 : ∀ x, ∫ y in y0..y1, ∑ i, w i * (f i x * g i y) = ∑ i, w i * (f i x * ∫ y in y0..y1, g i y) := fun x => by
    rw [intervalIntegral.integral_finsetSum (f := fun i y => w i * (f i x * g i y)) fun i _ => Continuous.intervalIntegrable (continuous_const.mul (continuous_const.mul (hg i))) _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum (f := fun i x => w i * (f i x * ∫ y in y0..y1,
      g i y)) fun i _ => Continuous.intervalIntegrable (continuous_const.mul ((hf i).mul continuous_const)) _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

/-- **`click` is the part of the beam that goes through the rectangles.** -/
theorem click_eq (s : Parts ι) (x0 x1 y0 y1 : κ → ℝ) : click s x0 x1 y0 y1 = ∑ r, ∫ x in x0 r..x1 r, ∫ y in y0 r..y1 r, beam s x y := by
  have h : ∀ i a b, ∫ x in a..b, gauss x (s.var i) = (erf (b / √(2 * s.var i)) - erf (a / √(2 * s.var i))) / 2 := fun i a b => by
    have := erf_gauss (left_pos (s.narrow i)).1 0 a b
    simpa only [sub_zero] using this
  simp only [beam]
  simp_rw [over_rect s.weight (fun i x => gauss x (s.var i)) (fun i x => gauss x (s.var i)) (fun i => gauss_cont _) (fun i => gauss_cont _), h]
  rw [Finset.sum_comm, click]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => by ring

lemma side_eq {v c : ℝ} (h : |c| < v) (q lo hi : ℝ) : side v c q lo hi = ∫ a in lo..hi, pair v c a q := by
  simp_rw [pair_swap h _ q, pair]
  rw [intervalIntegral.integral_const_mul, erf_gauss (left_pos h).2, side, mul_div_assoc]

/-- **`image` is the chance density of the pairs whose first particle goes through the object**, with the second at `(x, y)`. -/
theorem image_eq (s : Parts ι) (x0 x1 y0 y1 : κ → ℝ) (x y : ℝ) :
    image s x0 x1 y0 y1 x y = ∑ r, ∫ a in x0 r..x1 r, ∫ b in y0 r..y1 r, joint s (a, b) (x, y) := by
  simp only [joint]
  simp_rw [over_rect s.weight (fun i a => pair (s.var i) (s.cov i) a x) (fun i b => pair (s.var i) (s.cov i) b y) (fun i => pair_cont _ _ _)
      (fun i => pair_cont _ _ _)]
  rw [Finset.sum_comm, image]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by rw [side_eq (s.narrow i), side_eq (s.narrow i)]

/-! ### The number of Einstein, Podolsky and Rosen -/

/-- `product`: the spread of `x₁ − x₂` times that of `k₁ + k₂`, from the parts in the two planes. -/
noncomputable def product (position momentum : Parts ι) : ℝ :=
  √((∑ i, position.weight i * 2 * (position.var i - position.cov i)) * ∑ i, momentum.weight i * 2 * (momentum.var i + momentum.cov i))

private lemma small {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : |a - b| < a + b := by rw [abs_lt]; constructor <;> linarith

/-- `entangled`, in position and in momentum. -/
noncomputable def entangled (δ σ : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) : Parts Unit × Parts Unit :=
  (⟨fun _ => 1, fun _ => σ ^ 2 + δ ^ 2 / 4, fun _ => σ ^ 2 - δ ^ 2 / 4, fun _ => small (by positivity) (by positivity)⟩,
    ⟨fun _ => 1, fun _ => 1 / (16 * σ ^ 2) + 1 / (4 * δ ^ 2), fun _ => 1 / (16 * σ ^ 2) - 1 / (4 * δ ^ 2), fun _ => small (by positivity) (by positivity)⟩)

/-- `classical`. In momentum the two have nothing to do with each other. -/
noncomputable def classical (δ σ : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) : Parts Unit × Parts Unit :=
  (⟨fun _ => 1, fun _ => σ ^ 2 + δ ^ 2 / 4, fun _ => σ ^ 2 - δ ^ 2 / 4, fun _ => small (by positivity) (by positivity)⟩,
    ⟨fun _ => 1, fun _ => 1 / (2 * δ ^ 2), fun _ => 0, fun _ => by rw [abs_zero]; positivity⟩)

/-- The ratio `r` in `thermal`: the part of the pairs that are bunched, over the part that are not. -/
noncomputable def ratio (v g : ℝ) : ℝ := 2 * v * g / (2 * v + g) / (2 * v)

lemma ratio_eq {v g : ℝ} (hv : 0 < v) : ratio v g = g / (2 * v + g) := by unfold ratio; field_simp

/-- `parts`, inside `thermal`. -/
noncomputable def lit (v g : ℝ) (hv : 0 < v) (hg : 0 < g) : Parts (Fin 2) :=
  ⟨![1 / (1 + ratio v g), ratio v g / (1 + ratio v g)], ![v, v / 2 + 2 * v * g / (2 * v + g) / 4], ![0, v / 2 - 2 * v * g / (2 * v + g) / 4], fun i => by
    fin_cases i
    · simpa using hv
    · exact small (by positivity) (by positivity)⟩

/-- `thermal`. -/
noncomputable def thermal (δ σ : ℝ) (hδ : 0 < δ) (hσ : 0 < σ) : Parts (Fin 2) × Parts (Fin 2) :=
  (lit (σ ^ 2) (δ ^ 2) (by positivity) (by positivity), lit (1 / (4 * σ ^ 2) + 1 / (2 * δ ^ 2)) (δ ^ 2 * (1 / (4 * σ ^ 2) + 1 / (2 * δ ^ 2)) / σ ^ 2)
      (by positivity) (by positivity))

/-- **For entangled pairs it is `δ/(2 spread)`**, which can be as small as one likes. -/
theorem entangled_product {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) : product (entangled δ σ hδ hσ).1 (entangled δ σ hδ hσ).2 = δ / (2 * σ) := by
  simp only [product, entangled, Finset.univ_unique, Finset.sum_singleton]
  rw [show 1 * 2 * (σ ^ 2 + δ ^ 2 / 4 - (σ ^ 2 - δ ^ 2 / 4)) * (1 * 2 * (1 / (16 * σ ^ 2) + 1 / (4 * δ ^ 2) + (1 / (16 * σ ^ 2) - 1 / (4 * δ ^ 2)))) = (δ / (2 * σ)) ^ 2 by
    field_simp; ring]
  exact sqrt_sq (by positivity)

/-- **For classical pairs it is 1.** -/
theorem classical_product {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) : product (classical δ σ hδ hσ).1 (classical δ σ hδ hσ).2 = 1 := by
  simp only [product, classical, Finset.univ_unique, Finset.sum_singleton]
  rw [show 1 * 2 * (σ ^ 2 + δ ^ 2 / 4 - (σ ^ 2 - δ ^ 2 / 4)) * (1 * 2 * (1 / (2 * δ ^ 2) + 0)) = 1 by field_simp; ring, sqrt_one]

/-- **For thermal light it is more than 1.** -/
theorem thermal_product {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) : 1 < product (thermal δ σ hδ hσ).1 (thermal δ σ hδ hσ).2 := by
  rw [product, lt_sqrt (by norm_num)]
  simp only [thermal, lit, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ratio]
  have hd : 0 < δ ^ 2 := by positivity
  have hs : 0 < σ ^ 2 := by positivity
  generalize δ ^ 2 = d at *
  generalize σ ^ 2 = s at *
  have e : (1 / (1 + 2 * s * d / (2 * s + d) / (2 * s)) * 2 * (s - 0) + 2 * s * d / (2 * s + d) / (2 * s) / (1 + 2 * s * d / (2 * s + d) / (2 * s)) * 2
      * (s / 2 + 2 * s * d / (2 * s + d) / 4 - (s / 2 - 2 * s * d / (2 * s + d) / 4))) = 2 * s * ((2 * s + d) ^ 2 + d ^ 2) / ((2 * s + d) * (2 * s + 2 * d)) := by
    field_simp; ring
  set k := 1 / (4 * s) + 1 / (2 * d) with hk
  have hk0 : 0 < k := by positivity
  set g := d * k / s with hg
  have hg0 : 0 < g := by positivity
  have e2 : (1 / (1 + 2 * k * g / (2 * k + g) / (2 * k)) * 2 * (k + 0) + 2 * k * g / (2 * k + g) / (2 * k) / (1 + 2 * k * g / (2 * k + g) / (2 * k)) * 2
      * (k / 2 + 2 * k * g / (2 * k + g) / 4 + (k / 2 - 2 * k * g / (2 * k + g) / 4))) = 2 * k := by
    field_simp; ring
  rw [e, e2, hk, one_pow, ← sub_pos]
  have : 2 * s * ((2 * s + d) ^ 2 + d ^ 2) / ((2 * s + d) * (2 * s + 2 * d)) * (2 * (1 / (4 * s) + 1 / (2 * d))) - 1 = s * (2 * s + d) / (d * (s + d)) := by
    field_simp; ring
  rw [this]; positivity

/-- **Entangled pairs are as sharp as quantum mechanics allows.** The distance `x₁ − x₂` with `(k₁ − k₂)/2`, and the middle `(x₁ + x₂)/2` with `k₁ + k₂`, each have
the product 1/4 of their variances, which is the least there is. -/
theorem entangled_pure {δ σ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) :
    let p := (entangled δ σ hδ hσ).1; let k := (entangled δ σ hδ hσ).2
    2 * (p.var () - p.cov ()) * ((k.var () - k.cov ()) / 2) = 1 / 4 ∧ (p.var () + p.cov ()) / 2 * (2 * (k.var () + k.cov ())) = 1 / 4 := by
  simp only [entangled]
  constructor <;> field_simp <;> ring

omit [Fintype ι] [Fintype κ] in
/-- The two parts of thermal light hold all the pairs between them. -/
theorem thermal_whole {v g : ℝ} (hv : 0 < v) (hg : 0 < g) : (lit v g hv hg).weight 0 + (lit v g hv hg).weight 1 = 1 := by
  have : 0 < ratio v g := by unfold ratio; positivity
  simp only [lit, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp

private lemma bunched {v g : ℝ} (hv : 0 < v) (hg : 0 < g) (a b : ℝ) :
    pair (v / 2 + 2 * v * g / (2 * v + g) / 4) (v / 2 - 2 * v * g / (2 * v + g) / 4) a b * √(ratio v g) = gauss a v * gauss b v * exp (-(a - b) ^ 2 / (2 * g)) := by
  have hr : 0 < ratio v g := by unfold ratio; positivity
  have hs : 0 < √(ratio v g) := sqrt_pos.2 hr
  rw [pair_normal (small (by positivity) (by positivity))]
  have e : (v / 2 + 2 * v * g / (2 * v + g) / 4) ^ 2 - (v / 2 - 2 * v * g / (2 * v + g) / 4) ^ 2 = v ^ 2 * ratio v g := by unfold ratio; field_simp; ring
  rw [e, sqrt_mul (by positivity), sqrt_sq hv.le, gauss, gauss, div_mul_div_comm, ← exp_add, mul_self_sqrt (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← exp_add,
    div_eq_div_iff (by positivity) (by positivity)]
  have : -((v / 2 + 2 * v * g / (2 * v + g) / 4) * a ^ 2 - 2 * (v / 2 - 2 * v * g / (2 * v + g) / 4) * a * b + (v / 2 + 2 * v * g / (2 * v + g) / 4) * b ^ 2) / (2 * (v ^ 2 * ratio v g))
      = -a * a / (2 * v) + -b * b / (2 * v) + -(a - b) ^ 2 / (2 * g) := by
    rw [ratio_eq hv]; field_simp; ring
  rw [this]; ring

/-- **Thermal light comes in bunches.** Within a grain two particles are found together twice as often as far apart. -/
theorem thermal_bunched {v g : ℝ} (hv : 0 < v) (hg : 0 < g) (p q : ℝ × ℝ) : joint (lit v g hv hg) p q
    = gauss p.1 v * gauss p.2 v * (gauss q.1 v * gauss q.2 v) * (1 + exp (-((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / (2 * g))) / (1 + ratio v g) := by
  have hr : 0 < ratio v g := by unfold ratio; positivity
  have b1 := bunched hv hg p.1 q.1
  have b2 := bunched hv hg p.2 q.2
  have hs := mul_self_sqrt hr.le
  simp only [joint, lit, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : ∀ a b : ℝ, pair v 0 a b = gauss a v * gauss b v := fun a b => by simp [pair]
  rw [h0, h0, show -((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) / (2 * g) = -(p.1 - q.1) ^ 2 / (2 * g) + -(p.2 - q.2) ^ 2 / (2 * g) by ring, exp_add]
  generalize pair (v / 2 + 2 * v * g / (2 * v + g) / 4) (v / 2 - 2 * v * g / (2 * v + g) / 4) p.1 q.1 = A at *
  generalize pair (v / 2 + 2 * v * g / (2 * v + g) / 4) (v / 2 - 2 * v * g / (2 * v + g) / 4) p.2 q.2 = B at *
  have : ratio v g * (A * B) = gauss p.1 v * gauss q.1 v * exp (-(p.1 - q.1) ^ 2 / (2 * g)) * (gauss p.2 v * gauss q.2 v * exp (-(p.2 - q.2) ^ 2 / (2 * g))) := by
    rw [← b1, ← b2]
    linear_combination -(A * B) * hs
  have e : ∀ X Y : ℝ, 1 / (1 + ratio v g) * X + ratio v g / (1 + ratio v g) * Y = (X + ratio v g * Y) / (1 + ratio v g) := fun X Y => by field_simp
  rw [e, this]; congr 1; ring

end QMKitChecks.Ghost
