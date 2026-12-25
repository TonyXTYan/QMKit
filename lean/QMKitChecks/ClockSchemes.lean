/-
The photon, the falling clock and the twins of `demos/parts/clock-schemes.js`: from the pulse, the fall and the kicks to the lab's formulas.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import QMKitChecks.Clock
import QMKitChecks.Collapse

/-!
# A late pulse, a clock that falls and two that travel

* `late_pulse` : two pulses of the same Gaussian shape, one late by `δ`, overlap by `e^{−(δ/w)²}` times the phase `2πνδ` of the light, as `photon` has it. The
  width `w` is the whole width of the pulse's intensity where that is `1/e` of its top (`pulse_width`), and not its half width, its spread or the width of the
  field.
* `arrival_alone` : a look at the moment of arrival alone tells the two pulses apart by `erf (δ/w)`, which is 0.84 at `δ = w`.
* `falling_lead`, `falling_total` : two paths fall side by side a constant `gap` apart, and are then brought together. From `dτ/dt = 1 + g z/c² − v²/2c²`
  along both, a clock that was started at `start` on both gains `g · gap/c² · (t − start)` until the lasers close the paths. The closing takes back `g ·
  gap/c² · (end − apex)`, however fast it is. So `(apex − start)` is what stays, and the time of the last pulse drops out.
* `falling_zero` : that is nothing exactly if the clock starts at the top of its flight.
* `twin_lead`, `twin_meet`, `twin_home` : the twins' `moving`, with its remainder and its size, is the time that path 1 has travelled more than path 0, so
  `lead` is what their proper times say. If both travel in turn they are of the same age when they meet, after four legs.
* `slowing` : `β²/2` in place of the exact `1 − √(1 − β²)` is too little, by at most `β⁴/2`.

The redshift and the slowing are to first order in `1/c²`, and the field is uniform, as in the papers. The kicks take no time. What the light itself does to
the phase of an atom is not in it: only the clock's.
-/

namespace QMKitChecks.Clock

open Complex MeasureTheory
open scoped ComplexConjugate

/-! ### A photon in two fibres -/

/-- A pulse of light of the frequency `ν`, whose top is there at the time 0. Its intensity adds up to 1. -/
noncomputable def pulse (w ν t : ℝ) : ℂ := √(2 / (√Real.pi * w)) * cexp (-(2 * t ^ 2 / w ^ 2) - 2 * Real.pi * ν * t * I)

/-- The intensity, `|pulse|²`. -/
noncomputable def bright (w t : ℝ) : ℝ := 2 / (√Real.pi * w) * Real.exp (-(2 * t / w) ^ 2)

theorem pulse_bright {w : ℝ} (hw : 0 < w) (ν t : ℝ) : normSq (pulse w ν t) = bright w t := by
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  rw [pulse, normSq_mul, normSq_ofReal, Real.mul_self_sqrt (by positivity), normSq_eq_norm_sq, norm_exp, ← Real.exp_nat_mul, bright]
  congr 2
  have : (-(2 * (t : ℂ) ^ 2 / (w : ℂ) ^ 2) - 2 * Real.pi * ν * t * I) = ((-(2 * t ^ 2 / w ^ 2) : ℝ) : ℂ) - ((2 * Real.pi * ν * t : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, sub_re, ofReal_re, re_ofReal_mul, I_re]
  push_cast; field_simp; ring

/-- **Which width `w` is**: at half of it before the top and after, the intensity is `1/e` of what it is at the top. -/
theorem pulse_width {w : ℝ} (hw : 0 < w) : bright w (w / 2) = bright w 0 * Real.exp (-1) ∧ bright w (-(w / 2)) = bright w 0 * Real.exp (-1) := by
  constructor <;> (simp only [bright]; field_simp; norm_num)

/-- **What a late pulse has in common with one in time.** The size is the `v` of `photon`, and the angle its `TURN * LIGHT * dilation * t`, with `δ = dilation
* t`. -/
theorem late_pulse {w : ℝ} (hw : 0 < w) (ν δ : ℝ) :
    ∫ t : ℝ, conj (pulse w ν t) * pulse w ν (t - δ) = Real.exp (-(δ / w) ^ 2) * Real.cos (2 * Real.pi * ν * δ) + Real.exp (-(δ / w) ^ 2) * Real.sin (2 * Real.pi * ν * δ) * I := by
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hwc : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
  have e : ∀ t : ℝ, conj (pulse w ν t) * pulse w ν (t - δ)
      = ((2 / (√Real.pi * w) : ℝ) : ℂ) * cexp (-(δ / w) ^ 2 + 2 * Real.pi * ν * δ * I) * ((Real.exp (-(4 / w ^ 2) * (t - δ / 2) ^ 2) : ℝ) : ℂ) := by
    intro t
    rw [pulse, pulse, map_mul, conj_ofReal, ← exp_conj]
    have c : conj (-(2 * (t : ℂ) ^ 2 / (w : ℂ) ^ 2) - 2 * Real.pi * ν * t * I) = -(2 * (t : ℂ) ^ 2 / (w : ℂ) ^ 2) + 2 * Real.pi * ν * t * I := by
      simp only [map_sub, map_neg, map_div₀, map_mul, map_pow, conj_ofReal, conj_I, map_ofNat]; ring
    rw [c, show ∀ a b d : ℂ, a * b * (a * d) = a * a * (b * d) from fun a b d => by ring, ← ofReal_mul, Real.mul_self_sqrt (by positivity), ← Complex.exp_add, ofReal_exp,
      mul_assoc ((2 / (√Real.pi * w) : ℝ) : ℂ), ← Complex.exp_add]
    congr 2
    push_cast; field_simp; ring
  simp only [e]
  have hr : ∫ t : ℝ, ((Real.exp (-(4 / w ^ 2) * (t - δ / 2) ^ 2) : ℝ) : ℂ) = ((∫ t : ℝ, Real.exp (-(4 / w ^ 2) * (t - δ / 2) ^ 2) : ℝ) : ℂ) := integral_ofReal
  rw [integral_const_mul, hr, integral_sub_right_eq_self (fun t : ℝ => Real.exp (-(4 / w ^ 2) * t ^ 2)), integral_gaussian]
  have h : √(Real.pi / (4 / w ^ 2)) = √Real.pi * w / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have := Real.mul_self_sqrt Real.pi_pos.le
    field_simp
    nlinarith
  rw [h, mul_right_comm, ← ofReal_mul, show 2 / (√Real.pi * w) * (√Real.pi * w / 2) = 1 by field_simp, ofReal_one, one_mul, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * ν * δ * I = ((2 * Real.pi * ν * δ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
  push_cast; ring

theorem integrable_bright {w : ℝ} (hw : 0 < w) : Integrable (bright w) := by
  have h := (integrable_exp_neg_mul_sq (show 0 < 4 / w ^ 2 by positivity)).const_mul (2 / (√Real.pi * w))
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [bright]; congr 2; field_simp; ring

/-- **The moment of arrival alone** tells a pulse from one that is late by `δ` less well, by `erf (δ/w)`: that is half the difference between the two
intensities, all added up. -/
theorem arrival_alone {w δ : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ) : 1 / 2 * ∫ t, |bright w t - bright w (t - δ)| = Collapse.erf (δ / w) := by
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have i1 := integrable_bright hw
  have i2 := i1.comp_sub_right δ
  have cb : Continuous (bright w) := by unfold bright; fun_prop
  -- the first is the brighter one until halfway between the two tops, and then the other
  have less : ∀ a b, b ^ 2 ≤ a ^ 2 → bright w a ≤ bright w b := fun a b h => by
    unfold bright
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
    rw [div_pow, div_pow]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h1 : ∫ t in Set.Iic (δ / 2), |bright w t - bright w (t - δ)| = ∫ t in Set.Iic (δ / 2), (bright w t - bright w (t - δ)) :=
    setIntegral_congr_fun measurableSet_Iic fun t ht => abs_of_nonneg (sub_nonneg.2 (less _ _ (by have := Set.mem_Iic.1 ht; nlinarith)))
  have h2 : ∫ t in Set.Ioi (δ / 2), |bright w t - bright w (t - δ)| = -∫ t in Set.Ioi (δ / 2), (bright w t - bright w (t - δ)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => abs_of_nonpos (sub_nonpos.2 (less _ _ (by have := Set.mem_Ioi.1 ht; nlinarith)))
  have h3 := intervalIntegral.integral_Iic_add_Ioi (i1.sub i2).integrableOn (i1.sub i2).integrableOn (b := δ / 2)
  have h4 := intervalIntegral.integral_Iic_add_Ioi (i1.sub i2).abs.integrableOn (i1.sub i2).abs.integrableOn (b := δ / 2)
  simp only [Pi.sub_apply] at h3 h4
  have h5 : ∫ t, (bright w t - bright w (t - δ)) = 0 := by
    rw [integral_sub i1 i2, integral_sub_right_eq_self (bright w), sub_self]
  have h6 : ∫ t in Set.Iic (δ / 2), bright w (t - δ) = ∫ t in Set.Iic (-(δ / 2)), bright w t := by
    have := (measurePreserving_sub_right volume δ).setIntegral_preimage_emb (MeasurableEquiv.subRight δ).measurableEmbedding (bright w) (Set.Iic (-(δ / 2)))
    rw [← this]
    congr 2
    ext t
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  have h7 : ∫ t in Set.Iic (δ / 2), (bright w t - bright w (t - δ)) = ∫ t in -(δ / 2)..δ / 2, bright w t := by
    rw [integral_sub i1.integrableOn i2.integrableOn, h6, intervalIntegral.integral_Iic_sub_Iic i1.integrableOn i1.integrableOn]
  have h8 : ∫ t in -(δ / 2)..δ / 2, bright w t = 2 * ∫ t in (0 : ℝ)..δ / 2, bright w t := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := δ / 2) (bright w)
    have e : ∀ t, bright w (-t) = bright w t := fun t => le_antisymm (less _ _ (by simp)) (less _ _ (by simp))
    simp only [e, neg_zero] at h
    rw [← intervalIntegral.integral_add_adjacent_intervals (cb.intervalIntegrable (-(δ / 2)) 0) (cb.intervalIntegrable 0 (δ / 2)), ← h]
    ring
  have h9 : ∫ t in (0 : ℝ)..δ / 2, bright w t = 1 / √Real.pi * ∫ t in (0 : ℝ)..δ / w, Real.exp (-t ^ 2) := by
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := δ / 2) (fun t => Real.exp (-t ^ 2)) (show 2 / w ≠ 0 by positivity)
    rw [mul_zero, show 2 / w * (δ / 2) = δ / w by ring, smul_eq_mul] at h
    simp only [bright]
    rw [intervalIntegral.integral_const_mul]
    have e : ∀ t : ℝ, 2 * t / w = 2 / w * t := fun t => by ring
    simp only [e]
    rw [h]; field_simp
  rw [Collapse.erf]
  rw [h1, h2] at h4
  rw [← h4]
  have : ∫ t in Set.Ioi (δ / 2), (bright w t - bright w (t - δ)) = -∫ t in Set.Iic (δ / 2), (bright w t - bright w (t - δ)) := by linarith
  rw [this, h7, h8, h9]
  ring

/-! ### Falling, and started on the way -/

/-- How much faster than far away and at rest a clock runs at the height `z` with the speed `v`, `dτ/dt − 1`, to first order in `1/c²`. -/
noncomputable def pace (g C z v : ℝ) : ℝ := (g * z - v ^ 2 / 2) / C ^ 2

/-- The fall that both paths share, with its top at the time `apex`. -/
noncomputable def fall (g top apex t : ℝ) : ℝ := top - g * (t - apex) ^ 2 / 2

/-- How much a clock on the upper path gains on one on the lower path from `a` to `b` while the paths are `gap` apart and fall with the same speed. -/
noncomputable def side (g C gap top apex a b : ℝ) : ℝ :=
  ∫ t in a..b, (pace g C (fall g top apex t + gap / 2) (-g * (t - apex)) - pace g C (fall g top apex t - gap / 2) (-g * (t - apex)))

/-- And while lasers close them: at the time `last` the upper path gets a kick of `w/2` down and the lower one of `w/2` up, and they meet `gap / w` later. -/
noncomputable def closing (g C gap top apex last w : ℝ) : ℝ :=
  ∫ t in last..last + gap / w, (pace g C (fall g top apex t + (gap / 2 - w / 2 * (t - last))) (-g * (t - apex) - w / 2)
    - pace g C (fall g top apex t - (gap / 2 - w / 2 * (t - last))) (-g * (t - apex) + w / 2))

/-- The speeds are those of the paths: `fall` has the slope `−g (t − apex)`, and at the end the two are at one place. -/
theorem fall_speed (g top apex t : ℝ) : HasDerivAt (fall g top apex) (-g * (t - apex)) t := by
  have := ((((hasDerivAt_id t).sub_const apex).pow 2).const_mul g).div_const 2 |>.const_sub top
  refine this.congr_deriv ?_
  simp; ring

theorem closed (gap last : ℝ) {w : ℝ} (hw : w ≠ 0) : gap / 2 - w / 2 * (last + gap / w - last) = 0 := by field_simp; ring

/-- Side by side, the upper clock gains evenly: `left` of `falling`, over the clock's frequency. -/
theorem falling_lead (g C gap top apex start t : ℝ) : side g C gap top apex start t = g * gap / C ^ 2 * (t - start) := by
  have e : ∀ t, pace g C (fall g top apex t + gap / 2) (-g * (t - apex)) - pace g C (fall g top apex t - gap / 2) (-g * (t - apex)) = g * gap / C ^ 2 := fun t => by
    unfold pace; ring
  simp only [side, e, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **What the lasers take back** is what a clock started at the top would have gained from there on, however fast they close the paths. -/
theorem falling_closing (g C gap top apex last : ℝ) {w : ℝ} (hw : w ≠ 0) : closing g C gap top apex last w = -(g * gap / C ^ 2 * (last - apex)) := by
  have e : ∀ t, pace g C (fall g top apex t + (gap / 2 - w / 2 * (t - last))) (-g * (t - apex) - w / 2)
      - pace g C (fall g top apex t - (gap / 2 - w / 2 * (t - last))) (-g * (t - apex) + w / 2) = g / C ^ 2 * (gap + w * (last + apex) - 2 * w * t) := fun t => by
    unfold pace; ring
  have h : ∀ t ∈ Set.uIcc last (last + gap / w), HasDerivAt (fun t => g / C ^ 2 * ((gap + w * (last + apex)) * t - w * t ^ 2)) (g / C ^ 2 * (gap + w * (last + apex) - 2 * w * t)) t := by
    intro t _
    refine ((((hasDerivAt_id t).const_mul (gap + w * (last + apex))).sub (((hasDerivAt_id t).pow 2).const_mul w)).const_mul (g / C ^ 2)).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, mul_one]; ring
  simp only [closing, e]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

/-- **What stays**, once the paths are one: `total` of `falling`, over the clock's frequency. The time `last` of the last pulse is no longer in it. -/
theorem falling_total (g C gap top apex start last : ℝ) {w : ℝ} (hw : w ≠ 0) :
    side g C gap top apex start last + closing g C gap top apex last w = g * gap / C ^ 2 * (apex - start) := by
  rw [falling_lead, falling_closing _ _ _ _ _ _ hw]; ring

/-- **It is nothing exactly if the clock starts at the top.** -/
theorem falling_zero {g C gap : ℝ} (hg : g ≠ 0) (hC : C ≠ 0) (hgap : gap ≠ 0) (top apex start last : ℝ) {w : ℝ} (hw : w ≠ 0) :
    side g C gap top apex start last + closing g C gap top apex last w = 0 ↔ start = apex := by
  rw [falling_total _ _ _ _ _ _ _ hw, mul_eq_zero, sub_eq_zero, eq_comm (a := apex)]
  exact or_iff_right (by positivity)

/-! ### One twin travels, or both in turn -/

/-- Away, back, away and back, with the speed `v` and legs of the length `T`. -/
noncomputable def trip (v T t : ℝ) : ℝ := if t < T then v else if t < 2 * T then -v else if t < 3 * T then v else -v

/-- The speeds on path 1 and on path 0. If only one travels, path 0 stays. If both do, path 1 has the first two legs and path 0 the last two. -/
noncomputable def path1 (one : Bool) (v T t : ℝ) : ℝ := if one then trip v T t else if t < 2 * T then trip v T t else 0
@[inherit_doc path1] noncomputable def path0 (one : Bool) (v T t : ℝ) : ℝ := if one then 0 else if t < 2 * T then 0 else trip v T t

/-- `moving` in `twin`. JavaScript's remainder `t % (4 leg)` of a number that isn't negative is what is left after taking away whole times `4 leg`. -/
noncomputable def moving (one : Bool) (T t : ℝ) : ℝ := if one then t else 2 * T - |t - 4 * T * ⌊t / (4 * T)⌋ - 2 * T|

theorem trip_sq (v T t : ℝ) : trip v T t ^ 2 = v ^ 2 := by unfold trip; split_ifs <;> ring

/-- One second on path 1 is this much longer than one on path 0, in units of `v²/2c²`. -/
theorem pace_twin (one : Bool) (C v T t : ℝ) :
    pace 0 C 0 (path1 one v T t) - pace 0 C 0 (path0 one v T t) = -(v ^ 2 / (2 * C ^ 2)) * (if one then 1 else if t < 2 * T then 1 else -1) := by
  unfold pace path1 path0
  cases one
  · by_cases h : t < 2 * T
    · simp only [h, ite_true, Bool.false_eq_true, ite_false, trip_sq]; ring
    · simp only [h, Bool.false_eq_true, ite_false, trip_sq]; ring
  · simp only [ite_true, trip_sq]; ring

/-- The steps up and then down add up to `moving`. -/
theorem moving_eq (one : Bool) {T t : ℝ} (hT : 0 < T) (h0 : 0 ≤ t) (h1 : t ≤ 4 * T) :
    ∫ u in (0 : ℝ)..t, (if one then (1 : ℝ) else if u < 2 * T then 1 else -1) = moving one T t := by
  cases one
  · simp only [Bool.false_eq_true, ite_false, moving]
    have up : ∀ b, 0 ≤ b → b ≤ 2 * T → ∫ u in (0 : ℝ)..b, (if u < 2 * T then (1 : ℝ) else -1) = b := fun b hb0 hb => by
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (1 : ℝ)) hb0 fun u hu => ite_eq_left (hu.2.trans_le hb)]
      simp
    rcases le_total t (2 * T) with h | h
    · have hf : ⌊t / (4 * T)⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
      rw [up t h0 h, hf, abs_of_nonpos (by push_cast; linarith)]
      push_cast; ring
    · have h2 : ∫ u in (2 * T)..t, (if u < 2 * T then (1 : ℝ) else -1) = -(t - 2 * T) := by
        rw [intervalIntegral.integral_congr (g := fun _ => (-1 : ℝ)) fun u hu => ite_eq_right (by rw [Set.uIcc_of_le h] at hu; exact not_lt.2 hu.1)]
        simp
      have down : Antitone fun u : ℝ => if u < 2 * T then (1 : ℝ) else -1 := fun a b hab => by
        simp only
        split_ifs <;> linarith
      rw [← intervalIntegral.integral_add_adjacent_intervals down.intervalIntegrable down.intervalIntegrable, up _ (by linarith) le_rfl, h2]
      rcases h1.eq_or_lt with rfl | h3
      · have hf : ⌊4 * T / (4 * T)⌋ = 1 := by rw [div_self (by positivity)]; exact Int.floor_one
        rw [hf, abs_of_nonpos (by push_cast; linarith)]; push_cast; ring
      · have hf : ⌊t / (4 * T)⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by positivity, by rw [div_lt_one (by positivity)]; exact h3⟩
        rw [hf, abs_of_nonneg (by push_cast; linarith)]; push_cast; ring
  · simp [moving]

/-- **How far the travelling clock is behind**: `lead` of `twin`, over the clock's frequency, from the start to the end. -/
theorem twin_lead (one : Bool) (C v : ℝ) {T t : ℝ} (hT : 0 < T) (h0 : 0 ≤ t) (h1 : t ≤ 4 * T) :
    ∫ u in (0 : ℝ)..t, (pace 0 C 0 (path1 one v T u) - pace 0 C 0 (path0 one v T u)) = -((v / C) ^ 2 / 2 * moving one T t) := by
  simp only [pace_twin, intervalIntegral.integral_const_mul, moving_eq one hT h0 h1]
  rw [div_pow]; ring

/-- One stretch of a trip on which the speed is the same. -/
lemma leg {f : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Set.Ioo a b, f t = k) : IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t = k * (b - a) := by
  refine ⟨(intervalIntegrable_const (c := k)).congr_uIoo fun t ht => (h t (by rwa [Set.uIoo_of_le hab] at ht)).symm, ?_⟩
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => k) hab h]
  simp; ring

/-- After four legs both are at the same place, whoever travels. -/
theorem twin_meet (one : Bool) (v : ℝ) {T : ℝ} (hT : 0 < T) : ∫ t in (0 : ℝ)..4 * T, path1 one v T t = ∫ t in (0 : ℝ)..4 * T, path0 one v T t := by
  have four : ∀ (f : ℝ → ℝ) (a b c d : ℝ), (∀ t ∈ Set.Ioo 0 T, f t = a) → (∀ t ∈ Set.Ioo T (2 * T), f t = b) → (∀ t ∈ Set.Ioo (2 * T) (3 * T), f t = c) →
      (∀ t ∈ Set.Ioo (3 * T) (4 * T), f t = d) → ∫ t in (0 : ℝ)..4 * T, f t = (a + b + c + d) * T := by
    intro f a b c d ha hb hc hd
    obtain ⟨i1, e1⟩ := leg (by linarith) ha
    obtain ⟨i2, e2⟩ := leg (by linarith) hb
    obtain ⟨i3, e3⟩ := leg (by linarith) hc
    obtain ⟨i4, e4⟩ := leg (by linarith) hd
    rw [← intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4, ← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, e3, e4]
    ring
  have t1 : ∀ t ∈ Set.Ioo 0 T, trip v T t = v := fun t ht => by rw [trip, ite_eq_left ht.2]
  have t2 : ∀ t ∈ Set.Ioo T (2 * T), trip v T t = -v := fun t ht => by rw [trip, ite_eq_right (not_lt.2 ht.1.le), ite_eq_left ht.2]
  have t3 : ∀ t ∈ Set.Ioo (2 * T) (3 * T), trip v T t = v := fun t ht => by
    rw [trip, ite_eq_right (by linarith [ht.1]), ite_eq_right (not_lt.2 ht.1.le), ite_eq_left ht.2]
  have t4 : ∀ t ∈ Set.Ioo (3 * T) (4 * T), trip v T t = -v := fun t ht => by
    rw [trip, ite_eq_right (by linarith [ht.1]), ite_eq_right (by linarith [ht.1]), ite_eq_right (not_lt.2 ht.1.le)]
  cases one
  · rw [four (path1 false v T) v (-v) 0 0, four (path0 false v T) 0 0 v (-v)]
    · ring
    all_goals intro t ht; simp only [path0, path1, Bool.false_eq_true, ite_false]
    · rw [ite_eq_left (by linarith [ht.2])]
    · rw [ite_eq_left ht.2]
    · rw [ite_eq_right (not_lt.2 ht.1.le), t3 t ht]
    · rw [ite_eq_right (by linarith [ht.1]), t4 t ht]
    · rw [ite_eq_left (by linarith [ht.2]), t1 t ht]
    · rw [ite_eq_left ht.2, t2 t ht]
    · rw [ite_eq_right (not_lt.2 ht.1.le)]
    · rw [ite_eq_right (by linarith [ht.1])]
  · simp only [path1, path0, ite_true]
    rw [four _ v (-v) v (-v) t1 t2 t3 t4]
    simp

/-- **At home again** after four legs: one twin has travelled for all of them, and if both did, in turn, there is no difference. -/
theorem twin_home {T : ℝ} (hT : 0 < T) : moving true T (4 * T) = 4 * T ∧ moving false T (4 * T) = 0 := by
  refine ⟨by simp [moving], ?_⟩
  rw [moving, div_self (by positivity), Int.floor_one]
  simp only [Bool.false_eq_true, ite_false, Int.cast_one]
  rw [abs_of_nonpos (by linarith)]; ring

/-- **The slowing to first order**, `β²/2` of a second for each second, against the exact one. -/
theorem slowing {β : ℝ} (h : β ^ 2 ≤ 1) : 0 ≤ (1 - √(1 - β ^ 2)) - β ^ 2 / 2 ∧ (1 - √(1 - β ^ 2)) - β ^ 2 / 2 ≤ β ^ 4 / 2 := by
  have hq := Real.sq_sqrt (show 0 ≤ 1 - β ^ 2 by linarith)
  have hq0 := Real.sqrt_nonneg (1 - β ^ 2)
  set q := √(1 - β ^ 2)
  have e : β ^ 2 = 1 - q ^ 2 := by linarith
  have e4 : β ^ 4 = (1 - q ^ 2) ^ 2 := by rw [← e]; ring
  rw [e4, e]
  constructor
  · nlinarith [sq_nonneg (1 - q)]
  · nlinarith [mul_nonneg (sq_nonneg (1 - q)) hq0, mul_nonneg (sq_nonneg (1 - q)) (sq_nonneg q)]

end QMKitChecks.Clock
