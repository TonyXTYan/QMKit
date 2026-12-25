/-
The Higgs into light and into gluons, by the loops of `demos/parts/rates.js`: `triangle`, `half`, `one`, `toPhotons`, `toGluons` and `runs`.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import QMKitChecks.HiggsDecays

/-!
# The Higgs into light and into gluons

* `triangle_re`, `triangle_im` : **`f(τ)` is `−½ ∫ ln(1 − 4τx(1−x)) dx/x`**, the arcsine below `τ = 1`, both at it, and the logarithm above it, where the real and the imaginary
  part are checked
  one by one. So the two branches fit together.
* `half_loop` : **`half` is `4 ∫∫ (1 − 4xy)/(1 − 4τxy) dy dx`**, the loop of a particle of spin ½, for `τ < 1`. `one_loop` : `one` in the same two integrals.
* `triangle_low`, `heavy` : `f = τ + τ²/3 + …`, and with that `half → 4/3` and `one → −7` for what is much heavier than the Higgs.
* `photons`, `gluons` : the numbers in front in `toPhotons` and `toGluons`, from the size of the amplitude. Gluons differ from photons only by `α_s` and `tr(T^aT^b) = ½δ^ab`.
* `mass_runs`, `runs_numbers` : where the powers and the first numbers in `runs` come from. The second numbers, 1.38921 and 1.50071, are taken from the literature.

Not proved: that the diagrams with a W give `one`, and what the strong force adds in the last bracket of `toGluons`.
-/

namespace QMKitChecks.HiggsLoops

open MeasureTheory Real Set Filter Topology

/-- `triangle(τ)`: real and imaginary part. -/
noncomputable def triangle (τ : ℝ) : ℝ × ℝ :=
  if τ ≤ 1 then (arcsin √τ ^ 2, 0)
  else
    let r := √(1 - 1 / τ)
    let l := log ((1 + r) / (1 - r))
    (-(l * l - π * π) / 4, l * π / 2)

/-- `half(τ)`: spin ½ in the loop. -/
noncomputable def half (τ : ℝ) : ℝ × ℝ := (2 * (τ + (τ - 1) * (triangle τ).1) / τ ^ 2, 2 * (τ - 1) * (triangle τ).2 / τ ^ 2)
/-- `one(τ)`: a W in the loop. -/
noncomputable def one (τ : ℝ) : ℝ × ℝ := (-(2 * τ * τ + 3 * τ + 3 * (2 * τ - 1) * (triangle τ).1) / τ ^ 2, -3 * (2 * τ - 1) * (triangle τ).2 / τ ^ 2)

/-! ### Below the threshold -/

private lemma quarter {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 / 4 :=
  ⟨mul_nonneg hx.1 (by linarith [hx.2]), by nlinarith [sq_nonneg (x - 1 / 2)]⟩

private lemma below {t x : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < 1 - 4 * t * (x * (1 - x)) := by
  obtain ⟨a, b⟩ := quarter hx
  nlinarith [mul_le_mul_of_nonneg_left b h0]

private lemma cont_den (t : ℝ) : Continuous fun x : ℝ => 1 - 4 * t * (x * (1 - x)) := by fun_prop

/-- `∫ dx/(1 − 4t x(1−x)) = arcsin √t/√(t(1−t))`. -/
private lemma arc {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ∫ x in (0 : ℝ)..1, 1 / (1 - 4 * t * (x * (1 - x))) = arcsin √t / (√t * √(1 - t)) := by
  have p0 : 0 < √t := sqrt_pos.2 h0
  have q0 : 0 < √(1 - t) := sqrt_pos.2 (by linarith)
  have p2 := sq_sqrt h0.le
  have q2 := sq_sqrt (by linarith : 0 ≤ 1 - t)
  have p1 : √t < 1 := by rw [sqrt_lt' one_pos]; simpa using h1
  have as : arcsin √t = arctan (√t / √(1 - t)) := by rw [arcsin_eq_arctan ⟨by linarith, p1⟩, p2]
  rw [as]
  generalize √t = p at *
  generalize √(1 - t) = q at *
  have d : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => arctan (p / q * (2 * x - 1)) / (2 * (p * q))) (1 / (1 - 4 * t * (x * (1 - x)))) x := by
    intro x _
    have e : HasDerivAt (fun x => p / q * (2 * x - 1)) (p / q * 2) x := by simpa using (((hasDerivAt_id x).const_mul 2).sub_const 1).const_mul (p / q)
    refine (e.arctan.div_const (2 * (p * q))).congr_deriv ?_
    have s : 1 - 4 * t * (x * (1 - x)) = q ^ 2 + p ^ 2 * (2 * x - 1) ^ 2 := by rw [q2, p2]; ring
    have s' : 1 + (p / q * (2 * x - 1)) ^ 2 = (q ^ 2 + p ^ 2 * (2 * x - 1) ^ 2) / q ^ 2 := by field_simp
    have : 0 < q ^ 2 + p ^ 2 * (2 * x - 1) ^ 2 := by positivity
    rw [s, s']; field_simp
  have c : ContinuousOn (fun x : ℝ => 1 / (1 - 4 * t * (x * (1 - x)))) (uIcc 0 1) := by
    refine continuousOn_const.div (cont_den t).continuousOn fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact (below h0.le h1 hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  rw [show p / q * (2 * 1 - 1) = p / q by ring, show p / q * (2 * 0 - 1) = -(p / q) by ring, arctan_neg]
  field_simp; ring

/-- The same with `4(1 − x)` on top, by looking at it from both ends. -/
private lemma arc_two {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ∫ x in (0 : ℝ)..1, 4 * (1 - x) / (1 - 4 * t * (x * (1 - x))) = 2 * (arcsin √t / (√t * √(1 - t))) := by
  have c : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable (fun x => f x / (1 - 4 * t * (x * (1 - x)))) volume 0 1 := by
    intro f hf
    refine (hf.continuousOn.div (cont_den t).continuousOn fun x hx => ?_).intervalIntegrable
    rw [uIcc_of_le zero_le_one] at hx
    exact (below h0.le h1 hx).ne'
  have flip : ∫ x in (0 : ℝ)..1, 4 * (1 - x) / (1 - 4 * t * (x * (1 - x))) = ∫ x in (0 : ℝ)..1, 4 * x / (1 - 4 * t * (x * (1 - x))) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun x : ℝ => 4 * x / (1 - 4 * t * (x * (1 - x)))) 1
    rw [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show (1 - x) * (1 - (1 - x)) = x * (1 - x) by ring]
  have both := intervalIntegral.integral_add (c (fun x => 4 * (1 - x)) (by fun_prop)) (c (fun x => 4 * x) (by fun_prop))
  have e : ∫ x in (0 : ℝ)..1, (4 * (1 - x) / (1 - 4 * t * (x * (1 - x))) + 4 * x / (1 - 4 * t * (x * (1 - x)))) = 4 * (arcsin √t / (√t * √(1 - t))) := by
    rw [← arc h0 h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  linarith

private lemma arc_square {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : ∫ t in (0 : ℝ)..τ, 2 * (arcsin √t / (√t * √(1 - t))) = 2 * arcsin √τ ^ 2 := by
  have c : ContinuousOn (fun t => 2 * arcsin √t ^ 2) (Icc 0 τ) := by fun_prop
  have d : ∀ t ∈ Ioo 0 τ, HasDerivAt (fun t => 2 * arcsin √t ^ 2) (2 * (arcsin √t / (√t * √(1 - t)))) t := by
    intro t ht
    have p0 : 0 < √t := sqrt_pos.2 ht.1
    have p1 : √t < 1 := by rw [sqrt_lt' one_pos]; simpa using ht.2.trans h1
    have := (((hasDerivAt_arcsin (by linarith) p1.ne).comp t (hasDerivAt_sqrt ht.1.ne')).pow 2).const_mul 2
    refine this.congr_deriv ?_
    rw [sq_sqrt ht.1.le]
    have : 0 < √(1 - t) := sqrt_pos.2 (by linarith [ht.2])
    simp only [Function.comp_apply]; push_cast; field_simp
  have nonneg : ∀ t ∈ Ioo 0 τ, 0 ≤ 2 * (arcsin √t / (√t * √(1 - t))) := fun t _ => by
    have := arcsin_nonneg.2 (sqrt_nonneg t)
    positivity
  have i : IntervalIntegrable (fun t => 2 * (arcsin √t / (√t * √(1 - t)))) volume 0 τ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h0.le]
    exact intervalIntegral.integrableOn_deriv_of_nonneg c d nonneg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0.le c d i]
  simp

/-- What is under the integral, from the slopes in `t`. -/
private lemma grow {τ x : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (hx : x ∈ Ioc (0 : ℝ) 1) : ∫ t in (0 : ℝ)..τ, 4 * (1 - x) / (1 - 4 * t * (x * (1 - x))) = -(log (1 - 4 * τ * (x * (1 - x))) / x) := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
  have pos : ∀ t ∈ uIcc 0 τ, 0 < 1 - 4 * t * (x * (1 - x)) := by
    intro t ht
    rw [uIcc_of_le h0.le] at ht
    exact below ht.1 (by linarith [ht.2]) hx'
  have d : ∀ t ∈ uIcc 0 τ, HasDerivAt (fun t => -(log (1 - 4 * t * (x * (1 - x))) / x)) (4 * (1 - x) / (1 - 4 * t * (x * (1 - x)))) t := by
    intro t ht
    have p := pos t ht
    have hx0 := hx.1
    have e : HasDerivAt (fun t => 1 - 4 * t * (x * (1 - x))) (-(4 * (x * (1 - x)))) t := by
      simpa using (((hasDerivAt_id t).const_mul 4).mul_const (x * (1 - x))).const_sub 1
    refine ((e.log p.ne').div_const x).neg.congr_deriv ?_
    field_simp
  have c : ContinuousOn (fun t => 4 * (1 - x) / (1 - 4 * t * (x * (1 - x)))) (uIcc 0 τ) :=
    continuousOn_const.div (by fun_prop : Continuous fun t : ℝ => 1 - 4 * t * (x * (1 - x))).continuousOn fun t ht => (pos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  simp

private lemma log_below {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : IntervalIntegrable (fun x => log (1 - 4 * τ * (x * (1 - x))) / x) volume 0 1 ∧
    ∫ x in (0 : ℝ)..1, log (1 - 4 * τ * (x * (1 - x))) / x = -(2 * arcsin √τ ^ 2) := by
  let g : ℝ → ℝ → ℝ := fun t x => 4 * (1 - x) / (1 - 4 * t * (x * (1 - x)))
  have cg : ContinuousOn (Function.uncurry g) (Icc 0 τ ×ˢ Icc 0 1) := by
    have c1 : Continuous fun q : ℝ × ℝ => 4 * (1 - q.2) := by fun_prop
    have c2 : Continuous fun q : ℝ × ℝ => 1 - 4 * q.1 * (q.2 * (1 - q.2)) := by fun_prop
    exact c1.continuousOn.div c2.continuousOn fun q hq => (below hq.1.1 (by linarith [hq.1.2]) hq.2).ne'
  have ig : Integrable (Function.uncurry g) ((volume.restrict (Ioc 0 τ)).prod (volume.restrict (Ioc 0 1))) := by
    rw [Measure.prod_restrict]
    exact (cg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have pt : ∀ x ∈ Ioc (0 : ℝ) 1, ∫ t in Ioc 0 τ, g t x = -(log (1 - 4 * τ * (x * (1 - x))) / x) := by
    intro x hx
    rw [← intervalIntegral.integral_of_le h0.le]; exact grow h0 h1 hx
  have i1 : IntegrableOn (fun x => -(log (1 - 4 * τ * (x * (1 - x))) / x)) (Ioc 0 1) :=
    (ig.integral_prod_right).congr ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => pt x hx))
  have i2 : IntervalIntegrable (fun x => log (1 - 4 * τ * (x * (1 - x))) / x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa using i1.neg
  refine ⟨i2, ?_⟩
  have sw := integral_integral_swap ig
  rw [setIntegral_congr_fun measurableSet_Ioc pt, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_neg] at sw
  rw [eq_neg_iff_add_eq_zero, ← arc_square h0 h1, intervalIntegral.integral_of_le h0.le]
  have : ∫ t in Ioc 0 τ, ∫ x in Ioc 0 1, g t x = ∫ t in Ioc 0 τ, 2 * (arcsin √t / (√t * √(1 - t))) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [← arc_two ht.1 (by linarith [ht.2]), intervalIntegral.integral_of_le zero_le_one]
  linarith

/-! ### On and above it -/

/-- `ln|1 − t|/t` can be summed over, through both places where it is not regular. -/
private lemma dilog_integrable {u : ℝ} (hu : 0 ≤ u) : IntervalIntegrable (fun t => log (1 - t) / t) volume 0 u := by
  have m : Measurable fun t : ℝ => log (1 - t) / t := by fun_prop
  have first : IntervalIntegrable (fun t => log (1 - t) / t) volume 0 (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    refine Measure.integrableOn_of_bounded (M := 2) (by simp) m.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have l1 : log (1 - t) ≤ 0 := log_nonpos h1.le (by linarith [ht.1])
    have l2 : 1 - (1 - t)⁻¹ ≤ log (1 - t) := one_sub_inv_le_log_of_pos h1
    have l3 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      rw [inv_le_comm₀ h1 (by linarith [ht.1]), inv_le_comm₀ (by linarith [ht.1]) h1, inv_le_iff_one_le_mul₀ h1]
      nlinarith [ht.1, ht.2]
    rw [norm_eq_abs, abs_div, abs_of_pos ht.1, abs_of_nonpos l1, div_le_iff₀ ht.1]
    linarith
  have second : ∀ v, 0 < v → IntervalIntegrable (fun t => log (1 - t) / t) volume (1 / 2) v := by
    intro v hv
    have h : IntervalIntegrable (fun t => log (1 - t)) volume (1 / 2) v := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 1 - 1 / 2) (b := 1 - v)).comp_sub_left 1
      simpa using this
    have c : ContinuousOn (fun t : ℝ => 1 / t) (uIcc (1 / 2) v) := continuousOn_const.div continuousOn_id fun t ht => by
      have : 0 < t := lt_of_lt_of_le (lt_min (by norm_num) hv) ht.1
      exact this.ne'
    exact (h.mul_continuousOn c).congr (fun t _ => by ring)
  rcases eq_or_lt_of_le hu with h | h
  · rw [← h]
  · exact first.trans (second u h)

/-- `∫ ln|1 − t| dt/t` from 0 to `u`, minus the real part of the dilogarithm. -/
private noncomputable def dilog (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, log (1 - t) / t

private lemma dilog_deriv {u : ℝ} (hu : 0 < u) (h1 : u ≠ 1) : HasDerivAt dilog (log (1 - u) / u) u := by
  have m : Measurable fun t : ℝ => log (1 - t) / t := by fun_prop
  refine intervalIntegral.integral_hasDerivAt_right (dilog_integrable hu.le) m.stronglyMeasurable.stronglyMeasurableAtFilter ?_
  exact ((continuousAt_const.sub continuousAt_id).log (sub_ne_zero.2 h1.symm)).div continuousAt_id hu.ne'

private lemma dilog_scale {u : ℝ} (hu : u ≠ 0) : ∫ x in (0 : ℝ)..1, log (1 - u * x) / x = dilog u := by
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun t => log (1 - t) / t) hu
  rw [mul_zero, mul_one, smul_eq_mul] at this
  rw [dilog, eq_comm, ← mul_right_inj' (inv_ne_zero hu), ← this, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · field_simp

private lemma dilog_scale_integrable {u : ℝ} (hu : 0 < u) : IntervalIntegrable (fun x => log (1 - u * x) / x) volume 0 1 := by
  have := (dilog_integrable hu.le).comp_mul_left (c := u)
  rw [zero_div, div_self hu.ne'] at this
  refine (this.const_mul u).congr fun x _ => ?_
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · field_simp

/-- Of two places `1/u + 1/v = 1` the sum is known up to a constant. -/
private lemma dilog_pair {u : ℝ} (hu : 1 < u) : dilog u + dilog (u / (u - 1)) = log (u - 1) ^ 2 / 2 + 2 * dilog 2 := by
  have d : ∀ w ∈ Ioi (1 : ℝ), HasDerivAt (fun w => dilog w + dilog (w / (w - 1)) - log (w - 1) ^ 2 / 2) 0 w := by
    intro w hw
    have hw : 1 < w := hw
    have w1 : w - 1 ≠ 0 := by linarith
    have p : 0 < w / (w - 1) := div_pos (by linarith) (by linarith)
    have n : w / (w - 1) ≠ 1 := by rw [ne_eq, div_eq_one_iff_eq w1]; linarith
    have e : HasDerivAt (fun w => w / (w - 1)) (-1 / (w - 1) ^ 2) w := by
      refine ((hasDerivAt_id w).div ((hasDerivAt_id w).sub_const 1) w1).congr_deriv ?_
      simp only [id]; ring
    have d1 := dilog_deriv (by linarith : 0 < w) hw.ne'
    have d2 := (dilog_deriv p n).comp w e
    have d3 := ((((hasDerivAt_id w).sub_const 1).log w1).pow 2).div_const 2
    refine ((d1.add d2).sub d3).congr_deriv ?_
    have l1 : log (1 - w) = log (w - 1) := by rw [← log_neg_eq_log]; congr 1; ring
    have l2 : log (1 - w / (w - 1)) = -log (w - 1) := by
      rw [show 1 - w / (w - 1) = -(w - 1)⁻¹ by field_simp; ring, log_neg_eq_log, log_inv]
    simp only [id]
    rw [l1, l2]
    have : w ≠ 0 := by linarith
    push_cast; field_simp; ring
  have c := (convex_Ioi (1 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (fun w hw => (d w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      rw [fderivWithin_eq_fderiv ((isOpen_Ioi.uniqueDiffOn) w hw) (d w hw).differentiableAt]
      ext; simp [(d w hw).hasFDerivAt.fderiv]) hu (by norm_num : (2 : ℝ) ∈ Ioi 1)
  norm_num at c
  linarith

/-- `∫₀² ln|1 − t| dt/t = −π²/4`, from the triangle below the threshold as `τ` goes up to 1. -/
private lemma dilog_two : 2 * dilog 2 = -(π ^ 2 / 2) := by
  have at1 : ∫ x in (0 : ℝ)..1, log (1 - 4 * 1 * (x * (1 - x))) / x = 2 * dilog 2 := by
    rw [← dilog_scale two_ne_zero, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show 1 - 4 * 1 * (x * (1 - x)) = (1 - 2 * x) ^ 2 by ring, log_pow]; push_cast; ring
  have lim1 : Tendsto (fun τ => ∫ x in (0 : ℝ)..1, log (1 - 4 * τ * (x * (1 - x))) / x) (𝓝[<] 1) (𝓝 (∫ x in (0 : ℝ)..1, log (1 - 4 * 1 * (x * (1 - x))) / x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => ‖2 * (log (1 - 2 * x) / x)‖) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun τ => (by fun_prop : Measurable fun x => log (1 - 4 * τ * (x * (1 - x))) / x).aestronglyMeasurable
    · have near : ∀ᶠ τ in 𝓝[<] (1 : ℝ), 0 < τ := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
      filter_upwards [near, self_mem_nhdsWithin] with τ h0 h1
      have half : ({1 / 2} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 ((Set.finite_singleton _).measure_zero _)
      filter_upwards [half] with x hne hx
      rw [uIoc_of_le zero_le_one] at hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
      obtain ⟨q0, q1⟩ := quarter hx'
      have hne : x ≠ 1 / 2 := hne
      have s0 : 0 < (1 - 2 * x) ^ 2 := by
        have : 1 - 2 * x ≠ 0 := fun h => hne (by linarith)
        positivity
      have s1 : (1 - 2 * x) ^ 2 ≤ 1 - 4 * τ * (x * (1 - x)) := by nlinarith [mul_nonneg q0 (by linarith [mem_Iio.1 h1] : 0 ≤ 1 - τ)]
      have s2 : 1 - 4 * τ * (x * (1 - x)) ≤ 1 := by nlinarith [mul_nonneg h0.le q0]
      have l1 := log_le_log s0 s1
      have l2 := log_nonpos (s0.le.trans s1) s2
      have e : 2 * (log (1 - 2 * x) / x) = log ((1 - 2 * x) ^ 2) / x := by rw [log_pow]; push_cast; ring
      rw [e, norm_eq_abs, norm_eq_abs, abs_div, abs_div]
      refine div_le_div_of_nonneg_right ?_ (abs_nonneg x)
      rw [abs_of_nonpos l2, abs_of_nonpos (l1.trans l2)]
      linarith
    · exact ((dilog_scale_integrable two_pos).const_mul 2).norm
    · have half : ({1 / 2} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 ((Set.finite_singleton _).measure_zero _)
      filter_upwards [half] with x hne _
      have hne : x ≠ 1 / 2 := hne
      have n0 : 1 - 4 * 1 * (x * (1 - x)) ≠ 0 := by
        rw [show 1 - 4 * 1 * (x * (1 - x)) = (1 - 2 * x) ^ 2 by ring]
        exact pow_ne_zero 2 fun h => hne (by linarith)
      have c : ContinuousAt (fun τ : ℝ => log (1 - 4 * τ * (x * (1 - x))) / x) 1 :=
        ((by fun_prop : ContinuousAt (fun τ : ℝ => 1 - 4 * τ * (x * (1 - x))) 1).log n0).div_const x
      exact c.tendsto.mono_left nhdsWithin_le_nhds
  have lim2 : Tendsto (fun τ : ℝ => -(2 * arcsin √τ ^ 2)) (𝓝[<] 1) (𝓝 (-(2 * arcsin √1 ^ 2))) :=
    ((by fun_prop : Continuous fun τ : ℝ => -(2 * arcsin √τ ^ 2)).tendsto 1).mono_left nhdsWithin_le_nhds
  have eq : (fun τ => ∫ x in (0 : ℝ)..1, log (1 - 4 * τ * (x * (1 - x))) / x) =ᶠ[𝓝[<] 1] fun τ => -(2 * arcsin √τ ^ 2) := by
    have near : ∀ᶠ τ in 𝓝[<] (1 : ℝ), 0 < τ := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [near, self_mem_nhdsWithin] with τ h0 h1 using (log_below h0 h1).2
  have := tendsto_nhds_unique (lim1.congr' eq) lim2
  rw [at1, sqrt_one, arcsin_one] at this
  rw [this]; ring

/-- **`f(τ)` is what the loop gives**: `−½ ∫ ln(1 − 4τ x(1−x)) dx/x`, below the threshold, on it and above it. Lean's `log` is that of the size, so above it this is the real part. -/
theorem triangle_re {τ : ℝ} (h0 : 0 < τ) : (triangle τ).1 = -(1 / 2) * ∫ x in (0 : ℝ)..1, log (1 - 4 * τ * (x * (1 - x))) / x := by
  rcases lt_trichotomy τ 1 with h | h | h
  · rw [triangle, ite_eq_left h.le, (log_below h0 h).2]; ring
  · have e : ∫ x in (0 : ℝ)..1, log (1 - 4 * 1 * (x * (1 - x))) / x = 2 * dilog 2 := by
      rw [← dilog_scale two_ne_zero, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [show 1 - 4 * 1 * (x * (1 - x)) = (1 - 2 * x) ^ 2 by ring, log_pow]; push_cast; ring
    rw [h, e, dilog_two, triangle, ite_eq_left le_rfl, sqrt_one, arcsin_one]; ring
  · obtain ⟨r, hr⟩ : ∃ r, r = √(1 - 1 / τ) := ⟨_, rfl⟩
    have i : 1 / τ < 1 := by rw [div_lt_one h0]; exact h
    have r0 : 0 < r := by rw [hr]; exact sqrt_pos.2 (by linarith)
    have r2 : r ^ 2 = 1 - 1 / τ := by rw [hr]; exact sq_sqrt (by linarith)
    have r1 : r < 1 := by have : 0 < 1 / τ := by positivity
                          nlinarith
    have a0 : 0 < 1 - r := by linarith
    have b0 : 0 < 1 + r := by linarith
    have hτ : τ * ((1 - r) * (1 + r)) = 1 := by
      have : (1 - r) * (1 + r) = 1 / τ := by linarith
      rw [this]; field_simp
    have u0 : 0 < 2 / (1 - r) := by positivity
    have v0 : 0 < 2 / (1 + r) := by positivity
    have u1 : 1 < 2 / (1 - r) := by rw [lt_div_iff₀ a0]; linarith
    have uv : 2 / (1 - r) / (2 / (1 - r) - 1) = 2 / (1 + r) := by
      have : 2 / (1 - r) - 1 = (1 + r) / (1 - r) := by field_simp; ring
      rw [this]; field_simp
    have split : ∫ x in (0 : ℝ)..1, log (1 - 4 * τ * (x * (1 - x))) / x = dilog (2 / (1 - r)) + dilog (2 / (1 + r)) := by
      rw [← dilog_scale u0.ne', ← dilog_scale v0.ne', ← intervalIntegral.integral_add (dilog_scale_integrable u0) (dilog_scale_integrable v0)]
      refine intervalIntegral.integral_congr_ae ?_
      have : ({(1 - r) / 2, (1 + r) / 2} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 ((Set.toFinite _).measure_zero _)
      filter_upwards [this] with x hx _
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hx
      have n1 : 1 - 2 / (1 - r) * x ≠ 0 := by
        intro h; apply hx.1; field_simp at h; linarith
      have n2 : 1 - 2 / (1 + r) * x ≠ 0 := by
        intro h; apply hx.2; field_simp at h; linarith
      rw [← add_div, ← log_mul n1 n2]
      congr 2
      field_simp
      linear_combination (-4 * x * (1 - x)) * hτ
    have pair := dilog_pair u1
    rw [uv, dilog_two, show 2 / (1 - r) - 1 = (1 + r) / (1 - r) by field_simp; ring] at pair
    rw [split, pair, triangle, ite_eq_right (not_le.2 h)]
    simp only [← hr]
    ring

/-- **Above the threshold** `τ = 1` the loop can fall apart. Where `1 − 4τ x(1−x)` is below 0 its logarithm has `−iπ`, for `x` from `(1−r)/2` to `(1+r)/2`, and that gives the
imaginary
part `(π/2) ∫ dx/x`. -/
theorem triangle_im {τ : ℝ} (h : 1 < τ) : (∀ x, 1 - 4 * τ * (x * (1 - x)) < 0 ↔ x ∈ Ioo ((1 - √(1 - 1 / τ)) / 2) ((1 + √(1 - 1 / τ)) / 2)) ∧
    (triangle τ).2 = π / 2 * ∫ x in ((1 - √(1 - 1 / τ)) / 2)..((1 + √(1 - 1 / τ)) / 2), 1 / x := by
  have h0 : 0 < τ := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - 1 / τ) := ⟨_, rfl⟩
  have i : 1 / τ < 1 := by rw [div_lt_one h0]; exact h
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.2 (by linarith)
  have r2 : r ^ 2 = 1 - 1 / τ := by rw [hr]; exact sq_sqrt (by linarith)
  have p : 0 < 1 / τ := by positivity
  have r1 : r < 1 := by nlinarith
  rw [← hr]
  constructor
  · intro x
    have e : 1 - 4 * τ * (x * (1 - x)) = 4 * τ * ((x - (1 - r) / 2) * (x - (1 + r) / 2)) := by
      have : (x - (1 - r) / 2) * (x - (1 + r) / 2) = x ^ 2 - x + (1 - r ^ 2) / 4 := by ring
      rw [this, r2]; field_simp; ring
    rw [e]
    constructor
    · intro hn
      have hn : (x - (1 - r) / 2) * (x - (1 + r) / 2) < 0 := by
        by_contra hc
        have := mul_nonneg (by positivity : 0 ≤ 4 * τ) (not_lt.1 hc)
        linarith
      constructor
      · by_contra hc; nlinarith [mul_nonneg (by linarith [not_lt.1 hc] : 0 ≤ (1 - r) / 2 - x) (by linarith [not_lt.1 hc] : 0 ≤ (1 + r) / 2 - x)]
      · by_contra hc; nlinarith [mul_nonneg (by linarith [not_lt.1 hc] : 0 ≤ x - (1 - r) / 2) (by linarith [not_lt.1 hc] : 0 ≤ x - (1 + r) / 2)]
    · rintro ⟨a, b⟩
      exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  · rw [integral_one_div_of_pos (by linarith) (by linarith), triangle, ite_eq_right (not_le.2 h)]
    simp only [← hr]
    rw [show (1 + r) / 2 / ((1 - r) / 2) = (1 + r) / (1 - r) by field_simp]
    ring

/-! ### The amplitudes of the loops -/

private lemma inner_one {τ x : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (hx : x ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun y => 1 / (1 - 4 * τ * (x * y))) volume 0 (1 - x) ∧ ∫ y in (0 : ℝ)..(1 - x), 1 / (1 - 4 * τ * (x * y)) = -(log (1 - 4 * τ * (x * (1 - x))) / x) / (4 * τ) := by
  have pos : ∀ y ∈ uIcc 0 (1 - x), 0 < 1 - 4 * τ * (x * y) := by
    intro y hy
    rw [uIcc_of_le (by linarith [hx.2])] at hy
    have := below h0.le h1 (x := x) ⟨hx.1.le, hx.2⟩
    have : x * y ≤ x * (1 - x) := mul_le_mul_of_nonneg_left hy.2 hx.1.le
    nlinarith
  have d : ∀ y ∈ uIcc 0 (1 - x), HasDerivAt (fun y => -(log (1 - 4 * τ * (x * y)) / x) / (4 * τ)) (1 / (1 - 4 * τ * (x * y))) y := by
    intro y hy
    have p := pos y hy
    have hx0 := hx.1
    have e : HasDerivAt (fun y => 1 - 4 * τ * (x * y)) (-(4 * τ * x)) y := by
      simpa using (((hasDerivAt_id y).const_mul x).const_mul (4 * τ)).const_sub 1
    refine (((e.log p.ne').div_const x).neg.div_const (4 * τ)).congr_deriv ?_
    field_simp
  have c : ContinuousOn (fun y => 1 / (1 - 4 * τ * (x * y))) (uIcc 0 (1 - x)) :=
    continuousOn_const.div (by fun_prop : Continuous fun y : ℝ => 1 - 4 * τ * (x * y)).continuousOn fun y hy => (pos y hy).ne'
  refine ⟨c.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable]
  simp

/-- The plain triangle over Feynman's two parameters is `f(τ)/(2τ)`. -/
theorem plain {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), 1 / (1 - 4 * τ * (x * y)) = (triangle τ).1 / (2 * τ) := by
  have e : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), 1 / (1 - 4 * τ * (x * y)) = ∫ x in (0 : ℝ)..1, -(1 / (4 * τ)) * (log (1 - 4 * τ * (x * (1 - x))) / x) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [(inner_one h0 h1 hx).2]; ring
  rw [e, intervalIntegral.integral_const_mul, triangle_re h0]
  field_simp; ring

/-- The one with the numerator that a particle of spin ½ brings. -/
theorem spinor {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), (1 - 4 * (x * y)) / (1 - 4 * τ * (x * y)) = (τ + (τ - 1) * (triangle τ).1) / (2 * τ ^ 2) := by
  have e : ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), (1 - 4 * (x * y)) / (1 - 4 * τ * (x * y))
      = ∫ x in (0 : ℝ)..1, ((1 - x) / τ + -((1 - 1 / τ) / (4 * τ)) * (log (1 - 4 * τ * (x * (1 - x))) / x)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    obtain ⟨i, v⟩ := inner_one h0 h1 hx
    have k : ∫ y in (0 : ℝ)..(1 - x), (1 - 4 * (x * y)) / (1 - 4 * τ * (x * y)) = ∫ y in (0 : ℝ)..(1 - x), (1 / τ + (1 - 1 / τ) * (1 / (1 - 4 * τ * (x * y)))) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith [hx.2])] at hy
      have b := below h0.le h1 (x := x) ⟨hx.1.le, hx.2⟩
      have : x * y ≤ x * (1 - x) := mul_le_mul_of_nonneg_left hy.2 hx.1.le
      have : 1 - 4 * τ * (x * y) ≠ 0 := by nlinarith
      rw [mul_one_div, div_add_div _ _ h0.ne' this, div_eq_div_iff this (mul_ne_zero h0.ne' this)]
      field_simp; ring
    rw [k, intervalIntegral.integral_add (by simp) (i.const_mul _), intervalIntegral.integral_const_mul, v, intervalIntegral.integral_const, smul_eq_mul]
    field_simp; ring
  have lin : ∫ x in (0 : ℝ)..1, (1 - x) / τ = 1 / (2 * τ) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (by simp) (by simp)]
    simp; field_simp; norm_num
  rw [e, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) ((log_below h0 h1).1.const_mul _), intervalIntegral.integral_const_mul, lin, triangle_re h0]
  field_simp; ring

/-- **`half` is the loop of a particle of spin ½**: `4 ∫∫ (1 − 4xy)/(1 − 4τxy)`. -/
theorem half_loop {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : half τ = (4 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), (1 - 4 * (x * y)) / (1 - 4 * τ * (x * y)), 0) := by
  rw [spinor h0 h1, half]
  have : (triangle τ).2 = 0 := by rw [triangle, ite_eq_left h1.le]
  rw [this]
  ext
  · simp only []; field_simp; ring
  · simp

/-- `one` from the same two integrals: `−2 − 6 ∫∫ (1 − 4xy)/(1 − 4τxy) − 6 ∫∫ 1/(1 − 4τxy)`. That a W gives these is not proved here. -/
theorem one_loop {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : (one τ).1 = -2 - 6 * (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), (1 - 4 * (x * y)) / (1 - 4 * τ * (x * y)))
    - 6 * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), 1 / (1 - 4 * τ * (x * y)) := by
  rw [spinor h0 h1, plain h0 h1, one]
  field_simp; ring

/-- For a heavy particle `f = τ + τ²/3 + …`, with what is left out. -/
theorem triangle_low {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) : |(triangle τ).1 - (τ + τ ^ 2 / 3)| ≤ 8 / 15 * τ ^ 3 / (1 - τ) := by
  have i := (log_below h0 h1).1
  have i1 : IntervalIntegrable (fun x : ℝ => 4 * τ * (1 - x) + 8 * τ ^ 2 * (x * (1 - x) ^ 2)) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have v1 : ∫ x in (0 : ℝ)..1, (4 * τ * (1 - x) + 8 * τ ^ 2 * (x * (1 - x) ^ 2)) = 2 * (τ + τ ^ 2 / 3) := by
    have d : ∀ x : ℝ, HasDerivAt (fun x => 4 * τ * (x - x ^ 2 / 2) + 8 * τ ^ 2 * (x ^ 2 / 2 - 2 * x ^ 3 / 3 + x ^ 4 / 4)) (4 * τ * (1 - x) + 8 * τ ^ 2 * (x * (1 - x) ^ 2)) x := fun x =>
      ((((hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)).const_mul (4 * τ)).add ((((((hasDerivAt_pow 2 x).div_const 2).sub
        (((hasDerivAt_pow 3 x).const_mul 2).div_const 3)).add ((hasDerivAt_pow 4 x).div_const 4))).const_mul (8 * τ ^ 2))).congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) i1]; ring
  have i2 : IntervalIntegrable (fun x : ℝ => 64 * τ ^ 3 / (1 - τ) * (x ^ 2 * (1 - x) ^ 3)) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
  have v2 : ∫ x in (0 : ℝ)..1, 64 * τ ^ 3 / (1 - τ) * (x ^ 2 * (1 - x) ^ 3) = 64 * τ ^ 3 / (1 - τ) * (1 / 60) := by
    have d : ∀ x : ℝ, HasDerivAt (fun x => 64 * τ ^ 3 / (1 - τ) * (x ^ 3 / 3 - 3 * x ^ 4 / 4 + 3 * x ^ 5 / 5 - x ^ 6 / 6)) (64 * τ ^ 3 / (1 - τ) * (x ^ 2 * (1 - x) ^ 3)) x := fun x =>
      (((((hasDerivAt_pow 3 x).div_const 3).sub (((hasDerivAt_pow 4 x).const_mul 3).div_const 4)).add (((hasDerivAt_pow 5 x).const_mul 3).div_const 5)).sub
        ((hasDerivAt_pow 6 x).div_const 6)).const_mul (64 * τ ^ 3 / (1 - τ)) |>.congr_deriv (by push_cast; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) i2]; ring
  have key : (triangle τ).1 - (τ + τ ^ 2 / 3) = -(1 / 2) * ∫ x in (0 : ℝ)..1, (log (1 - 4 * τ * (x * (1 - x))) / x + (4 * τ * (1 - x) + 8 * τ ^ 2 * (x * (1 - x) ^ 2))) := by
    rw [intervalIntegral.integral_add i i1, v1, triangle_re h0]; ring
  have bound : |∫ x in (0 : ℝ)..1, (log (1 - 4 * τ * (x * (1 - x))) / x + (4 * τ * (1 - x) + 8 * τ ^ 2 * (x * (1 - x) ^ 2)))| ≤ 64 * τ ^ 3 / (1 - τ) * (1 / 60) := by
    rw [← v2, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun x hx => ?_) i2
    obtain ⟨q0, q1⟩ := quarter ⟨hx.1.le, hx.2⟩
    obtain ⟨u, hu⟩ : ∃ u, u = 4 * τ * (x * (1 - x)) := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; positivity
    have u1 : u ≤ τ := by rw [hu]; nlinarith
    have ser := abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_nonneg u0]; linarith) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one, abs_of_nonneg u0] at ser
    have hx0 := hx.1
    have e : log (1 - 4 * τ * (x * (1 - x))) / x + (4 * τ * (1 - x) + 8 * τ ^ 2 * (x * (1 - x) ^ 2))
        = (u ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) + u ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) + log (1 - u)) / x := by
      rw [hu]; push_cast; field_simp; ring
    rw [e, norm_eq_abs, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
    refine ser.trans ?_
    calc u ^ (2 + 1) / (1 - u) ≤ u ^ 3 / (1 - τ) := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
      _ = _ := by rw [hu]; ring
  rw [key, abs_mul]
  have : |(-(1 / 2) : ℝ)| = 1 / 2 := by norm_num
  rw [this]
  have e : 8 / 15 * τ ^ 3 / (1 - τ) = 1 / 2 * (64 * τ ^ 3 / (1 - τ) * (1 / 60)) := by ring
  rw [e]
  linarith

private lemma low_error {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1 / 2) : |(triangle τ).1 - (τ + τ ^ 2 / 3)| ≤ 16 / 15 * τ ^ 3 := by
  refine (triangle_low h0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 < τ ^ 3 := by positivity
  nlinarith

private lemma from_error {F : ℝ → ℝ} {L C : ℝ} (h : ∀ τ, 0 < τ → τ < 1 / 2 → |F τ - L| ≤ C * τ) : Tendsto F (𝓝[>] 0) (𝓝 L) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have c : Tendsto (fun τ : ℝ => C * τ) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun τ : ℝ => C * τ).tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ c
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with τ a b using h τ a b

/-- **For very heavy ones** `half` tends to 4/3 and `one` to −7. Such a particle does not drop out, because its mass is how strongly it meets the Higgs. -/
theorem heavy : Tendsto (fun τ => (half τ).1) (𝓝[>] 0) (𝓝 (4 / 3)) ∧ Tendsto (fun τ => (one τ).1) (𝓝[>] 0) (𝓝 (-7)) := by
  constructor
  · refine from_error (C := 4) fun τ h0 h1 => ?_
    have e := low_error h0 h1
    obtain ⟨d, hd⟩ : ∃ d, d = (triangle τ).1 - (τ + τ ^ 2 / 3) := ⟨_, rfl⟩
    have k : (half τ).1 - 4 / 3 = 2 * τ / 3 + 2 * (τ - 1) * (d / τ ^ 2) := by rw [hd, half]; field_simp; ring
    rw [← hd] at e
    have e2 : |d / τ ^ 2| ≤ 16 / 15 * τ := by rw [abs_div, abs_of_pos (by positivity : 0 < τ ^ 2), div_le_iff₀ (by positivity)]; linarith
    rw [k]
    have := abs_le.1 e2
    rw [abs_le]; constructor <;> nlinarith
  · refine from_error (C := 6) fun τ h0 h1 => ?_
    have e := low_error h0 h1
    obtain ⟨d, hd⟩ : ∃ d, d = (triangle τ).1 - (τ + τ ^ 2 / 3) := ⟨_, rfl⟩
    have k : (one τ).1 - -7 = -2 * τ - 3 * (2 * τ - 1) * (d / τ ^ 2) := by rw [hd, one]; field_simp; ring
    rw [← hd] at e
    have e2 : |d / τ ^ 2| ≤ 16 / 15 * τ := by rw [abs_div, abs_of_pos (by positivity : 0 < τ ^ 2), div_le_iff₀ (by positivity)]; linarith
    rw [k]
    have := abs_le.1 e2
    rw [abs_le]; constructor <;> nlinarith

/-! ### The rates -/

open QMKitChecks.Kinematics QMKitChecks.Reactions QMKitChecks.HiggsDecays

private lemma light {M : ℝ} (hM : 0 < M) : momentum M 0 0 = M / 2 := by
  have h := energies_add (E := M) le_rfl le_rfl (by simpa using hM)
  have := momentum_nonneg le_rfl le_rfl M
  simp only [energy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sqrt_sq this] at h
  linarith

/-- `toPhotons` for a sum `A = re + i im` over what goes round. -/
noncomputable def toPhotons (G α M re im : ℝ) : ℝ := G * α ^ 2 * M ^ 3 / (128 * √2 * π ^ 3) * (re * re + im * im)

/-- **Into two photons.** With `|ℳ| = α M² |A|/(4π v)` for each of the two choices of helicities that keep the spin 0, and two photons that are alike. -/
theorem photons {G M : ℝ} (hG : 0 < G) (hM : 0 < M) (α re im : ℝ) :
    widthTwo M 0 0 (2 * ((α * M ^ 2 / (4 * π * vev G)) ^ 2 * (re ^ 2 + im ^ 2))) 2 = toPhotons G α M re im := by
  have hv := vev_sq hG
  have v0 := vev_pos hG
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have e : (α * M ^ 2 / (4 * π * vev G)) ^ 2 = α ^ 2 * M ^ 4 / (16 * π ^ 2) * (√2 * G) := by rw [← hv]; field_simp; ring
  rw [widthTwo, light hM, e, toPhotons]
  field_simp; rw [hs]; ring

/-- `toGluons` without its last bracket, for a strength `a = α_s/π` and `A` the sum of `half` over the quarks. The code puts the 3/4 to each `half`. -/
noncomputable def toGluons (G a M re im : ℝ) : ℝ := G * (a * π) ^ 2 * M ^ 3 / (36 * √2 * π ^ 3) * ((0.75 * re) * (0.75 * re) + (0.75 * im) * (0.75 * im))

/-- **Into two gluons**: the same with `α_s` for `α`, and `tr(T^a T^b) = ½ δ^ab` in place of `N Q²`, summed over the eight colours of each. -/
theorem gluons {G M : ℝ} (hG : 0 < G) (hM : 0 < M) (a re im : ℝ) :
    widthTwo M 0 0 (∑ b : Fin 8, ∑ c : Fin 8, 2 * ((a * π * M ^ 2 / (4 * π * vev G) * (if b = c then 1 / 2 else 0)) ^ 2 * (re ^ 2 + im ^ 2))) 2 = toGluons G a M re im := by
  have colour : ∑ b : Fin 8, ∑ c : Fin 8, 2 * ((a * π * M ^ 2 / (4 * π * vev G) * (if b = c then 1 / 2 else 0)) ^ 2 * (re ^ 2 + im ^ 2))
      = 2 * (2 * ((a * π * M ^ 2 / (4 * π * vev G)) ^ 2 * (re ^ 2 + im ^ 2))) := by
    have : ∀ b c : Fin 8, 2 * ((a * π * M ^ 2 / (4 * π * vev G) * (if b = c then 1 / 2 else 0)) ^ 2 * (re ^ 2 + im ^ 2))
        = if b = c then (1 / 2) * ((a * π * M ^ 2 / (4 * π * vev G)) ^ 2 * (re ^ 2 + im ^ 2)) else 0 := by
      intro b c; split_ifs <;> ring
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have p := photons hG hM (a * π) re im
  rw [colour]
  have : widthTwo M 0 0 (2 * (2 * ((a * π * M ^ 2 / (4 * π * vev G)) ^ 2 * (re ^ 2 + im ^ 2)))) 2 = 2 * widthTwo M 0 0 (2 * ((a * π * M ^ 2 / (4 * π * vev G)) ^ 2 * (re ^ 2 + im ^ 2))) 2 := by
    rw [widthTwo, widthTwo]; ring
  rw [this, p, toPhotons, toGluons]
  ring

/-! ### The mass that a quark shows -/

/-- **The start of `runs`.** With `a = α_s/π` running as `da/dL = −β₀a² − β₁a³` in `L = ln μ²`, a mass `m = C a^(1/β₀) (1 + x₁a)` with `x₁ = γ₁/β₀ − β₁/β₀²` runs as
`dm/dL = −m (a + γ₁a²)`, up to a term in `a³`. -/
theorem mass_runs {β₀ β₁ γ₁ C : ℝ} (hβ : β₀ ≠ 0) {a : ℝ → ℝ} {L : ℝ} (pos : 0 < a L) (ha : HasDerivAt a (-β₀ * a L ^ 2 - β₁ * a L ^ 3) L)
    (h1 : 1 + (γ₁ / β₀ - β₁ / β₀ ^ 2) * a L ≠ 0) :
    HasDerivAt (fun L => C * a L ^ (1 / β₀) * (1 + (γ₁ / β₀ - β₁ / β₀ ^ 2) * a L))
      (-(C * a L ^ (1 / β₀) * (1 + (γ₁ / β₀ - β₁ / β₀ ^ 2) * a L)) * (a L + γ₁ * a L ^ 2
        - (γ₁ / β₀ - β₁ / β₀ ^ 2) * ((γ₁ / β₀ - β₁ / β₀ ^ 2) * β₀ - β₁) * a L ^ 3 / (1 + (γ₁ / β₀ - β₁ / β₀ ^ 2) * a L))) L := by
  have d1 := (ha.rpow_const (p := 1 / β₀) (Or.inl pos.ne')).const_mul C
  have d2 := (ha.const_mul (γ₁ / β₀ - β₁ / β₀ ^ 2)).const_add 1
  refine (d1.mul d2).congr_deriv ?_
  rw [rpow_sub_one pos.ne']
  obtain ⟨x, hx⟩ : ∃ x, x = γ₁ / β₀ - β₁ / β₀ ^ 2 := ⟨_, rfl⟩
  have g : γ₁ = β₀ * x + β₁ / β₀ := by rw [hx]; field_simp; ring
  rw [← hx] at h1 ⊢
  rw [g]
  generalize a L ^ (1 / β₀) = P
  generalize a L = A at *
  obtain ⟨D, hD⟩ : ∃ D, D = 1 + x * A := ⟨_, rfl⟩
  rw [← hD] at h1 ⊢
  have key : C * ((-β₀ * A ^ 2 - β₁ * A ^ 3) * (1 / β₀) * (P / A)) * D + C * P * (x * (-β₀ * A ^ 2 - β₁ * A ^ 3))
      = -(C * P) * (A + (β₀ * x + β₁ / β₀) * A ^ 2) * D + C * P * (x * (x * β₀ - β₁) * A ^ 3) := by
    rw [hD]; field_simp; ring
  rw [key]; field_simp; ring

/-- The numbers of the code: `1/β₀` is 12/25 for four quarks and 12/23 for five, and the first correction is 1.01413 and 1.17549, from the usual `β₀ = (33 − 2n)/12`,
`β₁ = (102 − 38n/3)/16`, `γ₁ = (202/3 − 20n/9)/16`. -/
theorem runs_numbers :
    let b0 := fun n : ℝ => (33 - 2 * n) / 12
    let b1 := fun n : ℝ => (102 - 38 * n / 3) / 16
    let g1 := fun n : ℝ => (202 / 3 - 20 * n / 9) / 16
    1 / b0 4 = 12 / 25 ∧ 1 / b0 5 = 12 / 23 ∧ |g1 4 / b0 4 - b1 4 / b0 4 ^ 2 - 1.01413| < 5e-6 ∧ |g1 5 / b0 5 - b1 5 / b0 5 ^ 2 - 1.17549| < 5e-6 := by
  norm_num [abs_lt]

end QMKitChecks.HiggsLoops
