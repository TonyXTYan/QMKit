/-
How often two points of a ball lie `s` apart, and with it the loss of a solid ball in `demos/parts/collapse.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import QMKitChecks.BallSpace

/-!
# The loss of a solid ball

`Collapse.lean` has the loss of a body made of points, as a sum over its pairs. The lab has solid balls, and one integral over the distance `s` of two points
of the ball. This closes the gap.

* `mean_apart` : the mean of any `f` of the distance between two points of a ball of the radius `a`, evenly spread and independent, is `∫₀^{2a} p(s) f(s) ds`
  with the `p` of the code, `pairs`. And `pairs_whole` : it adds up to 1.
* `mean_pairs` : the same with the direction kept, for what also depends on the height of one point over the other along an axis.
* `loss_body` : the loss of any body, however its mass is spread, from the master equation. It is `loss_shifted` with integrals for the sums.
* `loss_ball` : **for a solid ball of the mass `m` and the radius `R` it is `λ m² share(R/r, Δ/r)`**, with `share` the integral that the lab works out.
* `share_close` : the branch of `share` for paths close together is the same number. `lnSinhc_large` : so is the lab's way to write `ln (sinh z / z)`.
* `share_point` : a ball below `10⁻⁴` of `r_C`, which the lab takes as a point, loses less than a point by a share of at most `3 · 10⁻⁸`.

`share` is the exact integral here. The lab adds it up at 20 or 10 points on each of some stretches, and leaves out where `s` or `s − d` is more than 13,
where the Gaussians are below `10⁻¹⁸`. That is tested against another integral, not proved.
-/

namespace QMKitChecks.Collapse

open MeasureTheory Real Set
open scoped ENNReal

/-! ### Integrals by height and distance -/

lemma lens_max (a s : ℝ) : lens a s = π * (4 * a + s) * max (2 * a - s) 0 ^ 2 / 12 := by
  unfold lens
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]; simp

lemma continuous_lens (a : ℝ) : Continuous (lens a) := by
  have : lens a = fun s => π * (4 * a + s) * max (2 * a - s) 0 ^ 2 / 12 := funext (lens_max a)
  rw [this]; fun_prop

/-- **An integral over space of what depends on the height along an axis and on the distance**: `2π s ds dh`, for heights from `−s` to `s`. -/
theorem space_integral {f : ℝ → ℝ → ℝ} (hf : Measurable fun p : ℝ × ℝ => f p.1 p.2) (hi : Integrable fun z : Space => f (z 0) ‖z‖) :
    ∫ z : Space, f (z 0) ‖z‖ = 2 * π * ∫ s in Ioi (0 : ℝ), s * ∫ h in Ioo (-s) s, f h s := by
  let F : ℝ × ℝ → ℝ := fun p => f p.1 √p.2
  have hF : Measurable F := hf.comp (measurable_fst.prodMk (continuous_sqrt.measurable.comp measurable_snd))
  have e : (fun z : Space => f (z 0) ‖z‖) = F ∘ along := by
    ext z; simp only [F, along, Function.comp_apply, Real.sqrt_sq (norm_nonneg z)]
  set R : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 < p.2} with hR
  have mR : MeasurableSet R := measurableSet_lt (by fun_prop) (by fun_prop)
  rw [e] at hi
  have hi2 : IntegrableOn F R := by
    have h := (along_volume.integrable_comp hF.aestronglyMeasurable).1 hi
    exact (integrable_smul_measure (by simpa using pi_pos) ENNReal.ofReal_ne_top).1 h
  have h1 : ∫ z : Space, f (z 0) ‖z‖ = π * ∫ p in R, F p := by
    have : ∫ z : Space, f (z 0) ‖z‖ = ∫ z, F (along z) := integral_congr_ae (Filter.Eventually.of_forall fun z => congrFun e z)
    rw [this, ← integral_map along_volume.measurable.aemeasurable (by rw [along_volume.map_eq]; exact hF.aestronglyMeasurable), along_volume.map_eq, integral_smul_measure,
      ENNReal.toReal_ofReal pi_nonneg, smul_eq_mul]
  have h2 : ∫ p in R, F p = ∫ v in Ioi (0 : ℝ), ∫ h in Ioo (-√v) √v, f h √v := by
    rw [← integral_indicator mR, Measure.volume_eq_prod, integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff mR).2 hi2),
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only
    by_cases hv : 0 < v
    · rw [indicator_of_mem (mem_Ioi.2 hv), ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
      simp only
      have : (h, v) ∈ R ↔ h ∈ Ioo (-√v) √v := by
        rw [hR, mem_ofPred_eq, mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg h), sq_abs]
      by_cases hh : h ∈ Ioo (-√v) √v
      · rw [indicator_of_mem (this.2 hh), indicator_of_mem hh]
      · rw [indicator_of_notMem (mt this.1 hh), indicator_of_notMem hh]
    · rw [indicator_of_notMem (by simpa using hv)]
      have : ∀ h, R.indicator F (h, v) = 0 := fun h => indicator_of_notMem (by
        rw [hR, mem_ofPred_eq, not_lt]; exact (not_lt.1 hv).trans (sq_nonneg _)) _
      simp [this]
  rw [h1, h2, ← integral_comp_rpow_Ioi_of_pos (g := fun v => ∫ h in Ioo (-√v) √v, f h √v) (p := 2) two_pos, mul_comm 2 π, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [smul_eq_mul]
  rw [rpow_two, Real.sqrt_sq (le_of_lt hs), show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]
  ring

/-! ### Two points in a ball -/

/-- **Two points of a ball** by what lies between them: each `z` counts as often as there are places for it. -/
theorem pairs_integral {a : ℝ} (ha : 0 < a) {g : Space → ℝ} (hg : Continuous g) :
    ∫ x in Metric.ball (0 : Space) a, ∫ y in Metric.ball (0 : Space) a, g (x - y) = ∫ z, lens a ‖z‖ * g z := by
  set B := Metric.ball (0 : Space) a with hB
  have mB : MeasurableSet B := measurableSet_ball
  let χ : Space → ℝ := B.indicator fun _ => 1
  have mχ : Measurable χ := measurable_const.indicator mB
  have h1 : ∫ x in B, ∫ y in B, g (x - y) = ∫ x, ∫ z, χ x * χ (x - z) * g z := by
    rw [← integral_indicator mB]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← integral_sub_left_eq_self (fun z => χ x * χ (x - z) * g z) volume x]
    simp only [sub_sub_cancel]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, ← integral_indicator mB]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ B <;> simp [χ, hx, hy]
    · rw [indicator_of_notMem hx]; simp [χ, hx]
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) (2 * a)).exists_bound_of_continuousOn hg.continuousOn
  have hint : Integrable (Function.uncurry fun x z : Space => χ x * χ (x - z) * g z) (volume.prod volume) := by
    have hb : Integrable ((B ×ˢ Metric.closedBall (0 : Space) (2 * a)).indicator fun _ : Space × Space => M) (volume.prod volume) := by
      refine (integrable_indicator_iff (mB.prod measurableSet_closedBall)).2 (integrableOn_const ?_)
      rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_ball_lt_top measure_closedBall_lt_top).ne
    refine hb.mono' (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) (Filter.Eventually.of_forall fun p => ?_)
    by_cases h : p.1 ∈ B ∧ p.1 - p.2 ∈ B
    · have h2 : p.2 ∈ Metric.closedBall (0 : Space) (2 * a) := by
        have e1 := mem_ball_zero_iff.1 h.1
        have e2 := mem_ball_zero_iff.1 h.2
        rw [mem_closedBall_zero_iff]
        calc ‖p.2‖ = ‖p.1 - (p.1 - p.2)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖p.1‖ + ‖p.1 - p.2‖ := norm_sub_le _ _
          _ ≤ 2 * a := by linarith
      rw [indicator_of_mem (mk_mem_prod h.1 h2)]
      simp only [Function.uncurry, χ, indicator_of_mem h.1, indicator_of_mem h.2, one_mul]
      exact hM _ h2
    · have : Function.uncurry (fun x z : Space => χ x * χ (x - z) * g z) p = 0 := by
        rcases not_and_or.1 h with h | h <;> simp [Function.uncurry, χ, h]
      rw [this, norm_zero]
      refine indicator_nonneg (fun q hq => ?_) p
      exact (norm_nonneg _).trans (hM _ hq.2)
  rw [h1, integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [integral_mul_const]
  congr 1
  have e : ∀ x, χ x * χ (x - z) = (B ∩ Metric.ball z a).indicator (fun _ => (1 : ℝ)) x := fun x => by
    have hz : x - z ∈ B ↔ x ∈ Metric.ball z a := by rw [hB, mem_ball_zero_iff, mem_ball_iff_norm]
    by_cases h1 : x ∈ B <;> by_cases h2 : x ∈ Metric.ball z a <;> simp [χ, h1, h2, hz]
  simp only [e]
  rw [show (fun _ : Space => (1 : ℝ)) = 1 from rfl, integral_indicator_one (mB.inter measurableSet_ball), measureReal_def, hB, lens_volume ha, ENNReal.toReal_ofReal]
  rw [lens_max]; have := pi_nonneg; positivity

/-- The volume of a ball. -/
noncomputable def whole (a : ℝ) : ℝ := 4 / 3 * π * a ^ 3

/-- `p` in `share` of `demos/parts/collapse.js`: how often two points of a ball of the radius `a` lie `s` apart. -/
noncomputable def pairs (a s : ℝ) : ℝ := 3 * (s / a) * (s / a) * (1 - 0.75 * (s / a) + (s / a) ^ 3 / 16) / a

lemma pairs_lens {a s : ℝ} (ha : 0 < a) (h : s ≤ 2 * a) : 4 * π * s ^ 2 * lens a s = whole a ^ 2 * pairs a s := by
  have := pi_pos
  rw [lens, ite_eq_left h, whole, pairs]
  field_simp; ring

/-- **Two points of a ball, evenly spread and independent.** For anything that depends on how far apart they are and on the height of one over the other along
an axis, the mean over all pairs is one integral over the distance `s`, with the weight `pairs`, of the mean over all directions. -/
theorem mean_pairs {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2) :
    (∫ x in Metric.ball (0 : Space) a, ∫ y in Metric.ball (0 : Space) a, f ((x - y) 0) ‖x - y‖) / whole a ^ 2
      = ∫ s in (0 : ℝ)..2 * a, pairs a s * (1 / 2 * ∫ c in (-1 : ℝ)..1, f (s * c) s) := by
  have hw : whole a ≠ 0 := by have := pi_pos; unfold whole; positivity
  have c0 : Continuous fun z : Space => z 0 := by fun_prop
  have cg : Continuous fun z : Space => f (z 0) ‖z‖ := hf.comp (c0.prodMk continuous_norm)
  rw [pairs_integral ha (g := fun z => f (z 0) ‖z‖) cg]
  have hi : Integrable fun z : Space => lens a ‖z‖ * f (z 0) ‖z‖ := by
    refine (((continuous_lens a).comp continuous_norm).mul cg).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * a)) fun z hz => ?_
    rw [mem_closedBall_zero_iff] at hz
    simp [lens, hz]
  rw [space_integral (f := fun h s => lens a s * f h s) ((((continuous_lens a).comp continuous_snd).mul hf).measurable) hi]
  have e1 : ∫ s in Ioi (0 : ℝ), s * ∫ h in Ioo (-s) s, lens a s * f h s = ∫ s in Ioc (0 : ℝ) (2 * a), s * ∫ h in Ioo (-s) s, lens a s * f h s := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioc_subset_Ioi_self (α := ℝ)) fun s hs => ?_
    have : ¬ s ≤ 2 * a := fun h => hs.2 ⟨hs.1, h⟩
    simp [lens, this]
  rw [e1, intervalIntegral.integral_of_le (by linarith), eq_comm, eq_div_iff (pow_ne_zero 2 hw), ← integral_mul_const, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hs0 : 0 < s := hs.1
  have e2 : ∫ h in Ioo (-s) s, lens a s * f h s = lens a s * (s * ∫ c in (-1 : ℝ)..1, f (s * c) s) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_mul_left (fun h => f h s) hs0.ne', smul_eq_mul]
    simp only [mul_neg, mul_one]
    field_simp
  rw [e2]
  linear_combination (-(1 / 2) * ∫ c in (-1 : ℝ)..1, f (s * c) s) * pairs_lens ha hs.2

/-- **How often two points of a ball lie `s` apart**: the mean of any `f` of their distance is the integral of `pairs · f` from 0 to the width of the ball. -/
theorem mean_apart {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in Metric.ball (0 : Space) a, ∫ y in Metric.ball (0 : Space) a, f ‖x - y‖) / whole a ^ 2 = ∫ s in (0 : ℝ)..2 * a, pairs a s * f s := by
  have h := mean_pairs ha (f := fun _ s => f s) (hf.comp continuous_snd)
  rw [h]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp
  left; ring

/-- `pairs` adds up to 1, as a chance has to. -/
theorem pairs_whole {a : ℝ} (ha : 0 < a) : ∫ s in (0 : ℝ)..2 * a, pairs a s = 1 := by
  have h := mean_apart ha (f := fun _ => 1) continuous_const
  simp only [mul_one] at h
  have hv : volume.real (Metric.ball (0 : Space) a) = whole a := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le, ENNReal.toReal_ofReal (by positivity), whole]; ring
  have hw : whole a ≠ 0 := by have := pi_pos; unfold whole; positivity
  rw [← h]
  simp only [setIntegral_const, smul_eq_mul, mul_one, hv]
  field_simp

/-! ### The loss of a ball -/

/-- How much of the noise two points share that are `z` apart, less what they share when one of them is moved by `D`: the bracket of the page's formula for
`Γ`. -/
noncomputable def split (r : ℝ) (D z : Space) : ℝ := exp (-(‖z‖ ^ 2 / (4 * r ^ 2))) - exp (-(‖z - D‖ ^ 2 / (4 * r ^ 2)))

/-- `other` in `share`, without the weight `p`. -/
noncomputable def other (s d : ℝ) : ℝ := (exp (-((s - d) ^ 2 / 4)) - exp (-((s + d) ^ 2 / 4))) / (s * d)

/-- `share` in `demos/parts/collapse.js` for paths that are not close, with `a` and `d` in units of `r_C`, as an exact integral over the whole width of the
ball. -/
noncomputable def share (a d : ℝ) : ℝ := ∫ s in (0 : ℝ)..2 * a, pairs a s * (exp (-(s ^ 2 / 4)) - other s d)

/-- Turning space changes nothing in an integral over it. -/
lemma turned (φ : Space ≃ₗᵢ[ℝ] Space) (g : Space → ℝ) : ∫ z, g (φ z) = ∫ z, g z :=
  φ.measurePreserving.integral_comp φ.toHomeomorph.measurableEmbedding g

/-- **The loss of a ball**, as a mean over all its pairs of points, is `share`, whatever the direction of `D`. -/
theorem ball_share {R r : ℝ} (hR : 0 < R) (hr : 0 < r) {D : Space} (hD : D ≠ 0) :
    (∫ x in Metric.ball (0 : Space) R, ∫ y in Metric.ball (0 : Space) R, split r D (x - y)) / whole R ^ 2 = share (R / r) (‖D‖ / r) := by
  set d := ‖D‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 hD
  obtain ⟨φ, hφ⟩ := turn D
  have cs : ∀ D : Space, Continuous (split r D) := fun D => by unfold split; fun_prop
  -- `D` along the axis
  have h1 : ∫ x in Metric.ball (0 : Space) R, ∫ y in Metric.ball (0 : Space) R, split r D (x - y)
      = ∫ x in Metric.ball (0 : Space) R, ∫ y in Metric.ball (0 : Space) R, split r (d • axis) (x - y) := by
    rw [pairs_integral hR (cs D), pairs_integral hR (cs _), ← turned φ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [split]
    have : ‖φ z - D‖ = ‖z - d • axis‖ := by nth_rewrite 1 [← hφ]; rw [← map_sub, φ.norm_map]
    rw [φ.norm_map, this]
  let f : ℝ → ℝ → ℝ := fun h s => exp (-(s ^ 2 / (4 * r ^ 2))) - exp (-((s ^ 2 - 2 * d * h + d ^ 2) / (4 * r ^ 2)))
  have h2 : ∀ z : Space, split r (d • axis) z = f (z 0) ‖z‖ := fun z => by simp only [split, f, norm_sub_axis]
  rw [h1]
  simp only [h2]
  rw [mean_pairs hR (f := f) (by fun_prop), share]
  -- in units of `r`
  have h3 := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2 * (R / r)) (fun s => pairs R s * (1 / 2 * ∫ c in (-1 : ℝ)..1, f (s * c) s)) hr.ne'
  rw [mul_zero, show r * (2 * (R / r)) = 2 * R by field_simp, smul_eq_mul] at h3
  rw [show ∫ s in (0 : ℝ)..2 * R, pairs R s * (1 / 2 * ∫ c in (-1 : ℝ)..1, f (s * c) s) = r * (r⁻¹ * ∫ s in (0 : ℝ)..2 * R, pairs R s * (1 / 2 * ∫ c in (-1 : ℝ)..1, f (s * c) s)) by
    field_simp, ← h3, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  have e1 : r * pairs R (r * s) = pairs (R / r) s := by unfold pairs; field_simp
  rw [← mul_assoc, e1]
  rcases eq_or_ne s 0 with rfl | hs
  · simp [pairs]
  congr 1
  have e2 : ∀ c, f (r * s * c) (r * s) = exp (-(s ^ 2 / 4)) - exp (-((s ^ 2 + (d / r) ^ 2 - 2 * s * (d / r) * c) / 4)) := fun c => by
    simp only [f]
    congr 3
    · field_simp
    · field_simp; ring
  simp only [e2]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), mul_sub,
    directions hs (div_pos hd0 hr).ne', other]
  simp
  ring

/-! ### The loss of any body, points or not -/

/-- `M z` for a body whose mass is spread as `μ` says. With `μ` a sum of points it is `mass`. -/
noncomputable def smear (r : ℝ) (μ : Measure Space) (D z : Space) : ℝ := ∫ x, blur r (x + D) z ∂μ

/-- The rate at which the coherence between such a body in one place and `D` away is lost, as the master equation has it. -/
noncomputable def lossOf (rate r : ℝ) (μ : Measure Space) (D : Space) : ℝ :=
  rate / (2 * √π ^ 3 * r ^ 3) * ∫ z, (smear r μ 0 z - smear r μ D z) ^ 2

/-- A cloud of numbers that are nowhere negative can be added up along `p` first and along `z` next, or the other way round, if what is added up along `z` has
a bound. -/
lemma either_way {μ : Measure (Space × Space)} [IsFiniteMeasure μ] {F : Space → Space × Space → ℝ} (cF : Continuous (Function.uncurry F)) (pos : ∀ z p, 0 ≤ F z p)
    (hi : ∀ p, Integrable fun z => F z p) {G : Space × Space → ℝ} (cG : Continuous G) (hz : ∀ p, ∫ z, F z p = G p) {C : ℝ} (hC : ∀ p, ‖G p‖ ≤ C) :
    Integrable (fun z => ∫ p, F z p ∂μ) ∧ ∫ z, ∫ p, F z p ∂μ = ∫ p, G p ∂μ := by
  have hint : Integrable (Function.uncurry F) ((volume : Measure Space).prod μ) := by
    rw [integrable_prod_iff' cF.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hi, ?_⟩
    have e : (fun p => ∫ z, ‖Function.uncurry F (z, p)‖) = G := by
      ext p; rw [← hz]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => norm_of_nonneg (pos z p))
    rw [e]
    exact (integrable_const C).mono' cG.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  refine ⟨hint.integral_prod_left, ?_⟩
  rw [integral_integral_swap hint]
  simp only [hz]

lemma smear_mul {r : ℝ} (hr : 0 < r) (μ : Measure Space) [IsFiniteMeasure μ] (D E : Space) :
    Integrable (fun z => smear r μ D z * smear r μ E z) ∧
    ∫ z, smear r μ D z * smear r μ E z = (√π * r) ^ 3 * ∫ p, exp (-(‖p.1 + D - (p.2 + E)‖ ^ 2 / (4 * r ^ 2))) ∂(μ.prod μ) := by
  have h : ∀ z, smear r μ D z * smear r μ E z = ∫ p : Space × Space, blur r (p.1 + D) z * blur r (p.2 + E) z ∂(μ.prod μ) := fun z => (integral_prod_mul _ _).symm
  simp only [h]
  rw [← integral_const_mul]
  refine either_way (μ := μ.prod μ) (F := fun z p => blur r (p.1 + D) z * blur r (p.2 + E) z) ?_ (fun z p => mul_nonneg (exp_pos _).le (exp_pos _).le)
    (fun p => integrable_blur hr _ _) (by fun_prop) (fun p => integral_blur hr _ _) (C := (√π * r) ^ 3) fun p => ?_
  · unfold Function.uncurry blur; fun_prop
  · rw [norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (by simp only [neg_nonpos]; positivity))

/-- **The loss of any body**, however its mass is spread: `λ ∫∫ (e^{−|x − y|²/4r²} − e^{−|x − y − D|²/4r²})`. It is `loss_shifted` with integrals for the
sums, so what the page writes for a solid body needs no limit of many small masses. -/
theorem loss_body (rate : ℝ) {r : ℝ} (hr : 0 < r) (μ : Measure Space) [IsFiniteMeasure μ] (D : Space) :
    lossOf rate r μ D = rate * ∫ x, ∫ y, split r D (x - y) ∂μ ∂μ := by
  obtain ⟨i1, e1⟩ := smear_mul hr μ 0 0
  obtain ⟨i2, e2⟩ := smear_mul hr μ D D
  obtain ⟨i3, e3⟩ := smear_mul hr μ 0 D
  have h : ∀ z, (smear r μ 0 z - smear r μ D z) ^ 2 = smear r μ 0 z * smear r μ 0 z + smear r μ D z * smear r μ D z - 2 * (smear r μ 0 z * smear r μ D z) := fun z => by ring
  rw [lossOf]
  simp only [h]
  have e0 := integral_sub (i1.add i2) (i3.const_mul 2)
  simp only [Pi.add_apply] at e0
  rw [e0, integral_add i1 i2, integral_const_mul, e1, e2, e3]
  have s1 : ∀ p : Space × Space, p.1 + D - (p.2 + D) = p.1 - p.2 := fun p => add_sub_add_right_eq_sub _ _ _
  have s2 : ∀ p : Space × Space, p.1 - (p.2 + D) = p.1 - p.2 - D := fun p => by rw [sub_sub]
  simp only [add_zero, s1, s2]
  have bound : ∀ D : Space, Integrable (fun p : Space × Space => exp (-(‖p.1 - p.2 - D‖ ^ 2 / (4 * r ^ 2)))) (μ.prod μ) := fun D =>
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun p => by
      rw [norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (by simp only [neg_nonpos]; positivity))
  have b0 := bound 0
  simp only [sub_zero] at b0
  have h2 : ∫ x, ∫ y, split r D (x - y) ∂μ ∂μ
      = (∫ p : Space × Space, exp (-(‖p.1 - p.2‖ ^ 2 / (4 * r ^ 2))) ∂(μ.prod μ)) - ∫ p : Space × Space, exp (-(‖p.1 - p.2 - D‖ ^ 2 / (4 * r ^ 2))) ∂(μ.prod μ) := by
    rw [← integral_sub b0 (bound D)]
    exact (integral_prod (fun p : Space × Space => split r D (p.1 - p.2)) (b0.sub (bound D))).symm
  rw [h2]
  have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp
  ring

/-- **The loss of a solid ball** of the mass `m` and the radius `R`: `λ m²` times `share`, from the master equation to the integral that the lab works out. -/
theorem loss_ball (rate : ℝ) {m R r : ℝ} (hm : 0 ≤ m) (hR : 0 < R) (hr : 0 < r) {D : Space} (hD : D ≠ 0) :
    lossOf rate r (ENNReal.ofReal (m / whole R) • volume.restrict (Metric.ball (0 : Space) R)) D = rate * (m ^ 2 * share (R / r) (‖D‖ / r)) := by
  have hw : 0 < whole R := by have := pi_pos; unfold whole; positivity
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space) R)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure (ENNReal.ofReal (m / whole R) • volume.restrict (Metric.ball (0 : Space) R)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  rw [loss_body rate hr, ← ball_share hR hr hD]
  simp only [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg hm hw.le)]
  rw [integral_const_mul]
  field_simp

/-! ### The same without a difference of near numbers -/

/-- `ln (sinh z / z)`. -/
noncomputable def lnSinhc (z : ℝ) : ℝ := log (sinh z / z)

/-- **The branch of `share` for paths close together** is the same number, with no difference of two that are nearly equal. -/
theorem share_close {a d : ℝ} (hd : 0 < d) (ha : 0 < a) :
    share a d = ∫ s in (0 : ℝ)..2 * a, -pairs a s * exp (-(s ^ 2 / 4)) * (exp (-(d ^ 2 / 4) + lnSinhc (s * d / 2)) - 1) := by
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le (by linarith)] at hs
  rcases eq_or_ne s 0 with rfl | h
  · simp [pairs]
  have hz : 0 < s * d / 2 := by have := lt_of_le_of_ne hs.1 h.symm; positivity
  rw [other, directions_close h hd.ne', exp_add, lnSinhc, exp_log (div_pos (sinh_pos_iff.2 hz) hz)]
  ring

/-- `lnSinhc` as the lab writes it for `z ≥ 0.02`. -/
theorem lnSinhc_large {z : ℝ} (hz : 0 < z) : z + log (-(exp (-2 * z) - 1) / (2 * z)) = lnSinhc z := by
  have h : 0 < -(exp (-2 * z) - 1) / (2 * z) := by
    have : exp (-2 * z) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
    exact div_pos (by linarith) (by linarith)
  rw [lnSinhc, ← log_exp z, ← log_mul (exp_pos _).ne' (by rw [log_exp]; exact h.ne'), log_exp]
  congr 1
  have : exp (-2 * z) * exp z = exp (-z) := by rw [← exp_add]; congr 1; ring
  have e : exp z * (-(exp (-2 * z) - 1) / (2 * z)) = (exp z - exp (-2 * z) * exp z) / (2 * z) := by ring
  rw [e, this, sinh_eq, div_div]

/-- **A ball far smaller than `r_C` counts as a point**, which is the lab's short cut for `a < 10⁻⁴`: `1 − e^{−d²/4}` is too much, never too little, and by a
share of at most `3a²`. -/
theorem share_point {a d : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) (hd : 0 < d) :
    share a d ≤ 1 - exp (-(d ^ 2 / 4)) ∧ (1 - 3 * a ^ 2) * (1 - exp (-(d ^ 2 / 4))) ≤ share a d := by
  set u := d ^ 2 / 4 with hu
  have hu0 : 0 < u := by positivity
  set c := 1 - exp (-u) with hc
  have hc0 : 0 < c := by have : exp (-u) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
                         linarith
  -- what stands beside the weight, between the two
  have key : ∀ s ∈ Ioc (0 : ℝ) (2 * a), exp (-(s ^ 2 / 4)) - other s d ≤ c ∧ (1 - 3 * a ^ 2) * c ≤ exp (-(s ^ 2 / 4)) - other s d := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s ^ 2 ≤ 4 * a ^ 2 := by nlinarith [hs.2]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    set z := s * d / 2 with hz
    have hz0 : 0 < z := by positivity
    set S := sinh z / z with hS
    have hE : exp (-(s ^ 2 / 4)) ≤ 1 := exp_le_one_iff.2 (by simp only [neg_nonpos]; positivity)
    have hE1 : 1 - s ^ 2 / 4 ≤ exp (-(s ^ 2 / 4)) := by have := add_one_le_exp (-(s ^ 2 / 4)); linarith
    have hE0 := exp_pos (-(s ^ 2 / 4))
    have hS1 : 1 ≤ S := (one_le_div hz0).2 (self_le_sinh_iff.2 hz0.le)
    have hS2 : S ≤ exp (z ^ 2 / 2) := by
      refine le_trans ?_ (cosh_le_exp_half_sq z)
      rw [hS, div_le_iff₀ hz0]
      have mono : MonotoneOn (fun x => cosh x * x - sinh x) (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop)) (Differentiable.differentiableOn (by fun_prop)) fun x hx => ?_
        rw [interior_Ici] at hx
        have h : HasDerivAt (fun x => cosh x * x - sinh x) (sinh x * x + cosh x * 1 - cosh x) x := ((hasDerivAt_cosh x).mul (hasDerivAt_id' x)).sub (hasDerivAt_sinh x)
        rw [h.deriv]
        have := mul_nonneg (sinh_nonneg_iff.2 (le_of_lt hx)) (le_of_lt hx)
        linarith
      have := mono (mem_Ici.2 le_rfl) (mem_Ici.2 hz0.le) hz0.le
      simp at this
      linarith
    -- `e^{−u} (S − 1) ≤ s²/2 · (1 − e^{−u})`
    have hw : z ^ 2 / 2 = s ^ 2 * u / 2 := by rw [hz, hu]; ring
    have h1 : exp (-u) * (S - 1) ≤ s ^ 2 / 2 * c := by
      have a1 : S - 1 ≤ s ^ 2 * u / 2 * exp (s ^ 2 * u / 2) := by
        have h2 := add_one_le_exp (-(s ^ 2 * u / 2))
        have h3 : exp (-(s ^ 2 * u / 2)) * exp (s ^ 2 * u / 2) = 1 := by rw [← exp_add]; simp
        rw [hw] at hS2
        nlinarith [mul_le_mul_of_nonneg_right h2 (exp_pos (s ^ 2 * u / 2)).le]
      have a2 : exp (s ^ 2 * u / 2) ≤ exp (u / 2) := exp_le_exp.2 (by nlinarith)
      have a3 : u ≤ exp (u / 2) - exp (-(u / 2)) := by
        have h := self_le_sinh_iff.2 (show 0 ≤ u / 2 by positivity)
        rw [sinh_eq] at h; linarith
      have a4 : exp (-u) * exp (u / 2) = exp (-(u / 2)) := by rw [← exp_add]; congr 1; ring
      have a5 : exp (-(u / 2)) * exp (u / 2) = 1 := by rw [← exp_add]; simp
      have a6 : exp (-(u / 2)) * exp (-(u / 2)) = exp (-u) := by rw [← exp_add]; congr 1; ring
      calc exp (-u) * (S - 1) ≤ exp (-u) * (s ^ 2 * u / 2 * exp (u / 2)) := by
            refine mul_le_mul_of_nonneg_left (a1.trans (mul_le_mul_of_nonneg_left a2 (by positivity))) (exp_pos _).le
        _ = s ^ 2 / 2 * (exp (-(u / 2)) * u) := by rw [← a4]; ring
        _ ≤ s ^ 2 / 2 * (exp (-(u / 2)) * (exp (u / 2) - exp (-(u / 2)))) := by gcongr
        _ = s ^ 2 / 2 * c := by rw [mul_sub, a5, a6]
    have e : exp (-(s ^ 2 / 4)) - other s d = exp (-(s ^ 2 / 4)) * (c - exp (-u) * (S - 1)) := by
      rw [other, directions_close hs0.ne' hd.ne', ← hz, ← hS, hc, ← hu]; ring
    rw [e]
    have h0 : 0 ≤ exp (-u) * (S - 1) := mul_nonneg (exp_pos _).le (by linarith)
    constructor
    · nlinarith [mul_nonneg hE0.le h0]
    · have b1 : (1 - s ^ 2 / 2) * c ≤ c - exp (-u) * (S - 1) := by linarith
      have b2 : 0 ≤ (1 - s ^ 2 / 2) * c := mul_nonneg (by linarith) hc0.le
      calc (1 - 3 * a ^ 2) * c ≤ (1 - s ^ 2 / 4) * ((1 - s ^ 2 / 2) * c) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (s ^ 2)]) hc0.le
        _ ≤ exp (-(s ^ 2 / 4)) * (c - exp (-u) * (S - 1)) := mul_le_mul hE1 b1 b2 hE0.le
  have hp : ∀ s ∈ Ioc (0 : ℝ) (2 * a), 0 ≤ pairs a s := fun s hs => by
    have h1 : 0 < whole a ^ 2 := by have := pi_pos; unfold whole; positivity
    have h2 := pairs_lens ha hs.2
    have h3 : 0 ≤ lens a s := by rw [lens_max]; have := hs.1; have := pi_pos; positivity
    have h4 : 0 ≤ whole a ^ 2 * pairs a s := by rw [← h2]; have := pi_pos; positivity
    exact nonneg_of_mul_nonneg_right h4 h1
  have cp : Continuous (pairs a) := by unfold pairs; fun_prop
  -- the code's other branch has no division by `s`, so what is added up is continuous but for one point
  have i1 : IntervalIntegrable (fun s => pairs a s * (exp (-(s ^ 2 / 4)) - other s d)) volume 0 (2 * a) := by
    have m : AEStronglyMeasurable (fun s => pairs a s * (exp (-(s ^ 2 / 4)) - other s d)) (volume.restrict (Ioc 0 (2 * a))) :=
      Measurable.aestronglyMeasurable (cp.measurable.mul (by unfold other; fun_prop))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    have b := (cp.mul (continuous_const (y := c))).integrableOn_Icc (μ := volume) (a := 0) (b := 2 * a) |>.mono_set Ioc_subset_Icc_self
    refine b.mono' m ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun s hs => ?_))
    obtain ⟨k1, k2⟩ := key s hs
    have k3 : 0 ≤ (1 - 3 * a ^ 2) * c := mul_nonneg (by nlinarith) hc0.le
    rw [norm_of_nonneg (mul_nonneg (hp s hs) (k3.trans k2))]
    exact mul_le_mul_of_nonneg_left k1 (hp s hs)
  have i2 : ∀ k, IntervalIntegrable (fun s => pairs a s * k) volume 0 (2 * a) := fun k => (cp.mul continuous_const).intervalIntegrable _ _
  have hk : ∀ k, ∫ s in (0 : ℝ)..2 * a, pairs a s * k = k := fun k => by rw [intervalIntegral.integral_mul_const, pairs_whole ha, one_mul]
  constructor
  · rw [← hk c, share]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) i1 (i2 c) fun s hs => ?_
    exact mul_le_mul_of_nonneg_left (key s ⟨hs.1, hs.2.le⟩).1 (hp s ⟨hs.1, hs.2.le⟩)
  · rw [← hk ((1 - 3 * a ^ 2) * c), share]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by linarith) (i2 _) i1 fun s hs => ?_
    exact mul_le_mul_of_nonneg_left (key s ⟨hs.1, hs.2.le⟩).2 (hp s ⟨hs.1, hs.2.le⟩)

end QMKitChecks.Collapse
