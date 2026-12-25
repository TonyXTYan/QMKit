/-
Two balls that overlap, and integrals over space of what only depends on the distance from a point and the height along an axis.
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import QMKitChecks.Collapse

/-!
# Two balls that overlap

For `BallPairs.lean`, which has the loss of a solid ball.

* `along_volume` : with the height `h` along an axis and the square `v` of the distance from the middle for coordinates, the volume of space is `π` times the
  area `dh dv`, where `h² < v`.
* `lens_volume` : two balls of the radius `a` with their middles `s` apart share the volume `π (4a + s) (2a − s)²/12`, and nothing once `s > 2a`.
-/

namespace QMKitChecks.Collapse

open MeasureTheory Real Set
open scoped ENNReal

/-- The plane: the square of the distance from the middle is spread evenly, `π` for each unit. -/
theorem plane_even : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2) volume (ENNReal.ofReal π • volume.restrict (Ioi 0)) := by
  have hm : Measurable fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2 := by fun_prop
  refine ⟨hm, ?_⟩
  symm
  have : IsLocallyFiniteMeasure (ENNReal.ofReal π • volume.restrict (Ioi (0 : ℝ))) := inferInstanceAs (IsLocallyFiniteMeasure (Real.toNNReal π • volume.restrict (Ioi (0 : ℝ))))
  refine Real.measure_ext_Ioo_rat fun a b => ?_
  rw [Measure.map_apply hm measurableSet_Ioo, smul_apply, Measure.restrict_apply measurableSet_Ioo, smul_eq_mul]
  rcases le_or_gt (b : ℝ) a with hab | hab
  · simp [Ioo_eq_empty_of_le hab]
  rcases le_or_gt (b : ℝ) 0 with hb | hb
  · have e : (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2) ⁻¹' Ioo (a : ℝ) b = ∅ := by
      ext v; simp only [mem_preimage, mem_Ioo, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _; exact hb.trans (sq_nonneg _)
    rw [e, Ioo_inter_Ioi, Ioo_eq_empty_of_le (hb.trans (le_max_right _ _))]
    simp
  have hball : ∀ r : ℝ, 0 ≤ r → {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 ≤ r} = Metric.closedBall 0 √r := fun r hr => by
    ext v; simp only [mem_ofPred_eq, mem_closedBall_zero_iff]; exact (Real.le_sqrt (norm_nonneg _) hr).symm
  have hball' : ∀ r : ℝ, 0 ≤ r → {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ^ 2 < r} = Metric.ball 0 √r := fun r hr => by
    ext v; simp only [mem_ofPred_eq, mem_ball_zero_iff]; exact (Real.lt_sqrt (norm_nonneg _)).symm
  have hsq : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal √r ^ 2 = ENNReal.ofReal r := fun r hr => by
    rw [← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt hr]
  rcases le_or_gt 0 (a : ℝ) with ha | ha
  · have e : (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2) ⁻¹' Ioo (a : ℝ) b = Metric.ball 0 √b \ Metric.closedBall 0 √a := by
      rw [← hball' _ hb.le, ← hball _ ha]; ext v; simp [and_comm]
    rw [e, measure_sdiff (Metric.closedBall_subset_ball (Real.sqrt_lt_sqrt ha hab)) measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne,
      EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_closedBall_fin_two, hsq _ hb.le, hsq _ ha, Ioo_inter_Ioi, max_eq_left ha, Real.volume_Ioo,
      ENNReal.ofReal_sub _ ha, mul_comm, ENNReal.sub_mul (fun _ _ => ENNReal.ofReal_ne_top)]
  · have e : (fun v : EuclideanSpace ℝ (Fin 2) => ‖v‖ ^ 2) ⁻¹' Ioo (a : ℝ) b = Metric.ball 0 √b := by
      rw [← hball' _ hb.le]; ext v
      simp only [mem_preimage, mem_Ioo, mem_ofPred_eq, and_iff_right_iff_imp]
      intro _; exact ha.trans_le (sq_nonneg _)
    rw [e, EuclideanSpace.volume_ball_fin_two, hsq _ hb.le, Ioo_inter_Ioi, max_eq_right ha.le, Real.volume_Ioo, sub_zero, mul_comm]

/-- The height of a point along the first axis, and the square of its distance from the middle. -/
noncomputable def along (z : Space) : ℝ × ℝ := (z 0, ‖z‖ ^ 2)

/-- **Space, seen by height and distance**: with the square of the distance for a coordinate, volume is `π` times an area. -/
theorem along_volume : MeasurePreserving along volume (ENNReal.ofReal π • volume.restrict {p : ℝ × ℝ | p.1 ^ 2 < p.2}) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp (PiLp.volume_preserving_ofLp (Fin 3))
  have h2 := ((MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 2))).comp h1
  have h3 := ((MeasurePreserving.id (volume : Measure ℝ)).prod plane_even).comp h2
  have shear : MeasurePreserving (fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2)) (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun a c => a ^ 2 + c) (by fun_prop) (Filter.Eventually.of_forall fun a => map_add_left_eq_self volume (a ^ 2))
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 < p.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h4 := (shear.restrict_preimage hs).smul_measure (ENNReal.ofReal π)
  have e : (volume : Measure ℝ).prod (ENNReal.ofReal π • (volume : Measure ℝ).restrict (Ioi 0))
      = ENNReal.ofReal π • (volume.prod volume).restrict ((fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2)) ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 < p.2}) := by
    have : ((fun p : ℝ × ℝ => (p.1, p.1 ^ 2 + p.2)) ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 < p.2}) = univ ×ˢ Ioi 0 := by ext p; simp
    rw [this, ← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_smul_right]
  rw [e] at h3
  have h5 := h4.comp h3
  convert h5 using 1
  ext z
  · rfl
  · simp only [along, Function.comp_apply, Prod.map, id]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rfl

/-- The first axis. -/
noncomputable def axis : Space := EuclideanSpace.single 0 1

lemma norm_axis : ‖axis‖ = 1 := by simp [axis]

/-- How far a point is from another on the axis, by its height and distance. -/
lemma norm_sub_axis (s : ℝ) (z : Space) : ‖z - s • axis‖ ^ 2 = ‖z‖ ^ 2 - 2 * s * z 0 + s ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, axis, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, norm_eq_abs, sq_abs, Fin.sum_univ_three]
  simp
  ring

/-- The volume of what two balls of the radius `a` share when their middles are `s` apart. -/
noncomputable def lens (a s : ℝ) : ℝ := if s ≤ 2 * a then π * (4 * a + s) * (2 * a - s) ^ 2 / 12 else 0

/-- The same as the two caps that it is made of: slices across the axis are discs. -/
lemma caps {a s : ℝ} (hs : 0 ≤ s) (h : s ≤ 2 * a) :
    ∫ u in Ioo (s - a) a, (min (a ^ 2) (a ^ 2 - s ^ 2 + 2 * s * u) - u ^ 2) = (4 * a + s) * (2 * a - s) ^ 2 / 12 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have c : Continuous fun u : ℝ => min (a ^ 2) (a ^ 2 - s ^ 2 + 2 * s * u) - u ^ 2 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (s - a) (s / 2)) (c.intervalIntegrable (s / 2) a)]
  have h1 : ∫ u in (s - a)..s / 2, (min (a ^ 2) (a ^ 2 - s ^ 2 + 2 * s * u) - u ^ 2) = ∫ u in (s - a)..s / 2, (a ^ 2 - s ^ 2 + 2 * s * u - u ^ 2) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [min_eq_right (by nlinarith [hu.2])]
  have h2 : ∫ u in s / 2..a, (min (a ^ 2) (a ^ 2 - s ^ 2 + 2 * s * u) - u ^ 2) = ∫ u in s / 2..a, (a ^ 2 - u ^ 2) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (by linarith)] at hu
    rw [min_eq_left (by nlinarith [hu.1])]
  have d1 : ∀ u ∈ uIcc (s - a) (s / 2), HasDerivAt (fun u => (a ^ 2 - s ^ 2) * u + s * u ^ 2 - u ^ 3 / 3) (a ^ 2 - s ^ 2 + 2 * s * u - u ^ 2) u := fun u _ => by
    refine ((((hasDerivAt_id u).const_mul (a ^ 2 - s ^ 2)).add (((hasDerivAt_id u).pow 2).const_mul s)).sub (((hasDerivAt_id u).pow 3).div_const 3)).congr_deriv ?_
    simp; ring
  have d2 : ∀ u ∈ uIcc (s / 2) a, HasDerivAt (fun u => a ^ 2 * u - u ^ 3 / 3) (a ^ 2 - u ^ 2) u := fun u _ => by
    refine (((hasDerivAt_id u).const_mul (a ^ 2)).sub (((hasDerivAt_id u).pow 3).div_const 3)).congr_deriv ?_
    simp
  rw [h1, h2, intervalIntegral.integral_eq_sub_of_hasDerivAt d1 (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt d2 (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- What two balls share, when the second is moved along the axis. -/
lemma lens_axis {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) : volume (Metric.ball (0 : Space) a ∩ Metric.ball (s • axis) a) = ENNReal.ofReal (lens a s) := by
  set E : Set (ℝ × ℝ) := {p | p.2 < min (a ^ 2) (a ^ 2 - s ^ 2 + 2 * s * p.1)} with hE
  have mE : MeasurableSet E := measurableSet_lt (by fun_prop) (by fun_prop)
  have e : Metric.ball (0 : Space) a ∩ Metric.ball (s • axis) a = along ⁻¹' E := by
    ext z
    rw [mem_inter_iff, mem_ball_zero_iff, mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg z) ha.le, ← sq_lt_sq₀ (norm_nonneg (z - _)) ha.le, norm_sub_axis]
    simp only [hE, along, mem_preimage, mem_ofPred_eq, lt_min_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  rw [e, along_volume.measure_preimage mE.nullMeasurableSet, smul_apply, Measure.restrict_apply mE, smul_eq_mul]
  rcases le_or_gt s (2 * a) with h | h
  · have r : E ∩ {p : ℝ × ℝ | p.1 ^ 2 < p.2} = regionBetween (fun u => u ^ 2) (fun u => min (a ^ 2) (a ^ 2 - s ^ 2 + 2 * s * u)) (Ioo (s - a) a) := by
      ext p
      simp only [hE, regionBetween, mem_inter_iff, mem_ofPred_eq, mem_Ioo, lt_min_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have h4 := abs_lt_of_sq_lt_sq (h3.trans h1) ha.le
        have h5 := abs_lt_of_sq_lt_sq (show (p.1 - s) ^ 2 < a ^ 2 by nlinarith) ha.le
        rw [abs_lt] at h4 h5
        exact ⟨⟨by linarith, h4.2⟩, h3, h1, h2⟩
      · rintro ⟨_, h3, h1, h2⟩; exact ⟨⟨h1, h2⟩, h3⟩
    have i1 : IntegrableOn (fun u : ℝ => u ^ 2) (Ioo (s - a) a) := ((by fun_prop : Continuous fun u : ℝ => u ^ 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have i2 : IntegrableOn (fun u : ℝ => min (a ^ 2) (a ^ 2 - s ^ 2 + 2 * s * u)) (Ioo (s - a) a) :=
      ((by fun_prop : Continuous fun u : ℝ => min (a ^ 2) (a ^ 2 - s ^ 2 + 2 * s * u)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [r, Measure.volume_eq_prod, volume_regionBetween_eq_integral i1 i2 measurableSet_Ioo fun u hu => le_min ?_ ?_, ← ENNReal.ofReal_mul pi_nonneg]
    · simp only [Pi.sub_apply]
      rw [caps hs h, lens, ite_eq_left h]
      congr 1; ring
    · nlinarith [hu.1, hu.2]
    · nlinarith [hu.1, hu.2]
  · have r : E ∩ {p : ℝ × ℝ | p.1 ^ 2 < p.2} = ∅ := by
      ext p
      simp only [hE, mem_inter_iff, mem_ofPred_eq, lt_min_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 := abs_lt_of_sq_lt_sq (h3.trans h1) ha.le
      have h5 := abs_lt_of_sq_lt_sq (show (p.1 - s) ^ 2 < a ^ 2 by nlinarith) ha.le
      rw [abs_lt] at h4 h5
      linarith
    rw [r, measure_empty, mul_zero, lens, ite_eq_right (not_le.2 h), ENNReal.ofReal_zero]

/-- Any direction can be turned into the axis. -/
lemma turn (z : Space) : ∃ φ : Space ≃ₗᵢ[ℝ] Space, φ (‖z‖ • axis) = z :=
  ⟨_, Submodule.reflection_sub (by rw [norm_smul, norm_axis, norm_norm, mul_one])⟩

/-- **What two balls share**, by the distance between their middles. -/
theorem lens_volume {a : ℝ} (ha : 0 < a) (z : Space) : volume (Metric.ball (0 : Space) a ∩ Metric.ball z a) = ENNReal.ofReal (lens a ‖z‖) := by
  obtain ⟨φ, hφ⟩ := turn z
  rw [← lens_axis ha (norm_nonneg z), ← φ.measurePreserving.measure_preimage ((Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet.nullMeasurableSet)]
  congr 1
  ext x
  have e : ‖φ x - z‖ = ‖x - ‖z‖ • axis‖ := by nth_rewrite 1 [← hφ]; rw [← map_sub, φ.norm_map]
  rw [mem_preimage, mem_inter_iff, mem_inter_iff, mem_ball_zero_iff, mem_ball_zero_iff, mem_ball_iff_norm, mem_ball_iff_norm, e, φ.norm_map]

end QMKitChecks.Collapse
