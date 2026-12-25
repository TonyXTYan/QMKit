/-
The charge that runs and pairs from e⁻e⁺, by formula: `loop`, `hadronic`, `alphaAt`, `pairs` and `hadrons` of `demos/parts/rates.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The charge that runs, and pairs from e⁻e⁺

`bubble` is the known integral that one loop leaves, `(2α/π) ∫ x(1−x) ln|1 − x(1−x)q²/m²| dx`. That the diagram gives this integral is not proved.

* `closed_eq` : **both closed forms in `loop` are this integral**, for every `q²` but 0. Above `4m²` it is the real part.
* `series`, `loop_eq` : what the code returns for small `|q²|/m²` is off by less than `α (q²/m²)³/(300π)`, and everywhere else it is exact.
* `bubble_mono`, `bubble_low`, `bubble_high` : it grows with `Q`, starts as `αQ²/(15πm²)` and tends to `(α/3π)(ln(Q²/m²) − 5/3)`.
* `two_signs` : far above the mass it does not matter that `running` takes `|q²|` for `q²`.
* `chains` : all chains of loops, one after the other, add up to `α/(1 − ΣΔα)`.
* `hadronic_ends`, `steady` : the part of the quarks is 0.02750 at the `Z`, and the logarithm in it is what a steady rate gives.
* `amplitude`, `four_hands`, `sphere` : `pairs` is `s` times photon plus `Z`, squared, for four choices of hands, over all directions.
* `pairs_photon`, `ratio`, `steps_of_R` : without the `Z` it is `4πα²Q²N/(3s)`, so that `R = N ΣQ²` at lowest order.
-/

namespace QMKitChecks.Loops

open MeasureTheory Real Set Filter Topology intervalIntegral

/-! ### One loop -/

/-- The integral over Feynman's parameter that one loop of a fermion of the mass `m` leaves, on shell: `(2α/π) ∫ x(1−x) ln|1 − x(1−x) q²/m²| dx`, positive for `q² < 0`.
Lean's `log` is that of the size of its argument, so above `q² = 4m²` this is the real part. -/
noncomputable def bubble (α q2 m : ℝ) : ℝ := 2 * α / π * ∫ x in (0 : ℝ)..1, x * (1 - x) * log (1 - x * (1 - x) * q2 / m ^ 2)

/-- The two closed forms in `loop`, with `z = 4m²/q²`. -/
noncomputable def closed (α z : ℝ) : ℝ :=
  if 1 < z then α / (3 * π) * (-5 / 3 - z + (2 + z) * √(z - 1) * arctan (1 / √(z - 1)))
  else α / (3 * π) * (-5 / 3 - z + (1 + z / 2) * √(1 - z) * log |(√(1 - z) + 1) / (√(1 - z) - 1)|)

/-- `loop(q2, m)` in the code. -/
noncomputable def loop (α q2 m : ℝ) : ℝ :=
  if q2 = 0 then 0
  else if 400 < |4 * m * m / q2| then -α * q2 / (15 * π * m * m) * (1 + 3 * q2 / (28 * m * m))
  else closed α (4 * m * m / q2)

private lemma log_primitive (r y : ℝ) (h : y ≠ r) :
    HasDerivAt (fun y => (y - r) * log (y - r) * (1 - (y ^ 2 + y * r + r ^ 2) / 3) - (y - y ^ 3 / 9 - r * y ^ 2 / 6 - r ^ 2 * y / 3)) ((1 - y ^ 2) * log (y - r)) y := by
  have h0 : y - r ≠ 0 := sub_ne_zero.2 h
  have d1 : HasDerivAt (fun y => y - r) 1 y := (hasDerivAt_id y).sub_const r
  have d2 := d1.mul (d1.log h0)
  have d3 : HasDerivAt (fun y => 1 - (y ^ 2 + y * r + r ^ 2) / 3) (-(2 * y + r) / 3) y := by
    refine (((((hasDerivAt_pow 2 y).add ((hasDerivAt_id y).mul_const r)).add_const (r ^ 2)).div_const 3).const_sub 1).congr_deriv ?_
    push_cast; ring
  have d4 : HasDerivAt (fun y => y - y ^ 3 / 9 - r * y ^ 2 / 6 - r ^ 2 * y / 3) (1 - y ^ 2 / 3 - r * y / 3 - r ^ 2 / 3) y := by
    refine ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 9)).sub (((hasDerivAt_pow 2 y).const_mul r).div_const 6)).sub
      (((hasDerivAt_id y).const_mul (r ^ 2)).div_const 3)).congr_deriv ?_
    push_cast; ring
  refine ((d2.mul d3).sub d4).congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp; ring

private lemma log_integrable (r a b : ℝ) : IntervalIntegrable (fun y => (1 - y ^ 2) * log (y - r)) volume a b := by
  have h : IntervalIntegrable (fun y => log (y - r)) volume a b := by simpa using (intervalIntegrable_log' (a := a - r) (b := b - r)).comp_sub_right r
  exact h.continuousOn_mul (by fun_prop)

/-- `∫ (1 − y²) ln|y − r| dy` from −1 to 1, whether or not `r` is in between. -/
private lemma log_integral (r : ℝ) : ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * log (y - r)
    = (2 - 3 * r + r ^ 3) / 3 * log (1 - r) + (2 + 3 * r - r ^ 3) / 3 * log (1 + r) - 16 / 9 + 2 * r ^ 2 / 3 := by
  have cont : Continuous fun y => (y - r) * log (y - r) * (1 - (y ^ 2 + y * r + r ^ 2) / 3) - (y - y ^ 3 / 9 - r * y ^ 2 / 6 - r ^ 2 * y / 3) := by
    have : Continuous fun y : ℝ => (y - r) * log (y - r) := Real.continuous_mul_log.comp (by fun_prop : Continuous fun y : ℝ => y - r)
    fun_prop
  rw [MeasureTheory.integral_eq_of_hasDerivAt_off_countable _ _ (countable_singleton r) cont.continuousOn (fun y hy => log_primitive r y hy.2) (log_integrable r _ _)]
  rw [show (-1 : ℝ) - r = -(1 + r) by ring, log_neg_eq_log]
  ring

/-- **The closed form is the integral**, for either sign of `q²`: with a logarithm for `q² < 0` and for `q² ≥ 4m²`, where it is the real part, and with an arctangent in between. -/
theorem closed_eq (α : ℝ) {q2 m : ℝ} (hq : q2 ≠ 0) (hm : m ≠ 0) : closed α (4 * m * m / q2) = bubble α q2 m := by
  obtain ⟨z, hz⟩ : ∃ z, z = 4 * m * m / q2 := ⟨_, rfl⟩
  have z0 : z ≠ 0 := by rw [hz]; positivity
  have T : ∀ x : ℝ, 1 - x * (1 - x) * q2 / m ^ 2 = ((2 * x - 1) ^ 2 - (1 - z)) / z := by
    intro x; rw [hz]; field_simp; ring
  have half : ∫ x in (0 : ℝ)..1, x * (1 - x) * log (1 - x * (1 - x) * q2 / m ^ 2) = 1 / 8 * ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * log ((y ^ 2 - (1 - z)) / z) := by
    have := intervalIntegral.integral_comp_mul_sub (a := 0) (b := 1) (fun y => (1 - y ^ 2) * log ((y ^ 2 - (1 - z)) / z)) (two_ne_zero) 1
    rw [show (2 : ℝ) * 0 - 1 = -1 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num, smul_eq_mul] at this
    rw [show (1 : ℝ) / 8 * ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * log ((y ^ 2 - (1 - z)) / z) = 1 / 4 * (2⁻¹ * ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * log ((y ^ 2 - (1 - z)) / z)) by ring,
      ← this, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [T]; ring
  have flat : ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * log z = 4 / 3 * log z := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp) (by simp), integral_pow]; norm_num
  rw [← hz, closed, bubble, half]
  split_ifs with h
  · -- no real pair yet
    obtain ⟨r, hr⟩ : ∃ r, r = √(z - 1) := ⟨_, rfl⟩
    have r0 : 0 < r := by rw [hr]; exact sqrt_pos.2 (by linarith)
    have r2 : r ^ 2 = z - 1 := by rw [hr]; exact sq_sqrt (by linarith)
    have d : ∀ y ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun y => (y - y ^ 3 / 3) * log (r ^ 2 + y ^ 2) + 2 / 9 * y ^ 3 - 2 * (1 + r ^ 2 / 3) * y + 2 * (1 + r ^ 2 / 3) * r * arctan (y / r))
        ((1 - y ^ 2) * log (r ^ 2 + y ^ 2)) y := by
      intro y _
      have p : 0 < r ^ 2 + y ^ 2 := by positivity
      have d1 : HasDerivAt (fun y => y - y ^ 3 / 3) (1 - y ^ 2) y := by
        refine ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 3)).congr_deriv ?_
        push_cast; ring
      have d2 : HasDerivAt (fun y => r ^ 2 + y ^ 2) (2 * y) y := by simpa using (hasDerivAt_pow 2 y).const_add (r ^ 2)
      have d3 := ((hasDerivAt_id y).div_const r).arctan
      refine ((((d1.mul (d2.log p.ne')).add ((hasDerivAt_pow 3 y).const_mul (2 / 9))).sub ((hasDerivAt_id y).const_mul (2 * (1 + r ^ 2 / 3)))).add
        (d3.const_mul (2 * (1 + r ^ 2 / 3) * r))).congr_deriv ?_
      simp only [id]
      have : 1 + (y / r) ^ 2 = (r ^ 2 + y ^ 2) / r ^ 2 := by field_simp
      rw [this]
      push_cast; field_simp; ring
    have i : IntervalIntegrable (fun y => (1 - y ^ 2) * log (r ^ 2 + y ^ 2)) volume (-1) 1 :=
      (Continuous.mul (by fun_prop) (Continuous.log (by fun_prop) fun y => by positivity)).intervalIntegrable _ _
    have e : ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * log ((y ^ 2 - (1 - z)) / z) = (∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * log (r ^ 2 + y ^ 2)) - 4 / 3 * log z := by
      rw [← flat, ← intervalIntegral.integral_sub i (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [show y ^ 2 - (1 - z) = r ^ 2 + y ^ 2 by rw [r2]; ring, log_div (by positivity) z0]; ring
    rw [e, integral_eq_sub_of_hasDerivAt d i, ← hr]
    rw [show (-1 : ℝ) / r = -(1 / r) by ring, arctan_neg, show r ^ 2 + (-1 : ℝ) ^ 2 = z by rw [r2]; ring, show r ^ 2 + (1 : ℝ) ^ 2 = z by rw [r2]; ring]
    have : z = r ^ 2 + 1 := by linarith
    rw [this]; field_simp; ring
  · obtain ⟨r, hr⟩ : ∃ r, r = √(1 - z) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; exact sqrt_nonneg _
    have r2 : r ^ 2 = 1 - z := by rw [hr]; exact sq_sqrt (by linarith)
    have r1 : 1 - r ≠ 0 := by
      intro h; apply z0
      have : r = 1 := by linarith
      rw [this] at r2; linarith
    have r3 : 1 + r ≠ 0 := by positivity
    have e : ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * log ((y ^ 2 - (1 - z)) / z)
        = ((∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * log (y - r)) + ∫ y in (-1 : ℝ)..1, (1 - y ^ 2) * log (y - -r)) - 4 / 3 * log z := by
      rw [← flat, ← intervalIntegral.integral_add (log_integrable _ _ _) (log_integrable _ _ _),
        ← intervalIntegral.integral_sub ((log_integrable _ _ _).add (log_integrable _ _ _)) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr_ae ?_
      have : ({r, -r} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 ((Set.toFinite _).measure_zero _)
      filter_upwards [this] with y hy _
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
      have h1 : y - r ≠ 0 := sub_ne_zero.2 hy.1
      have h2 : y - -r ≠ 0 := sub_ne_zero.2 hy.2
      rw [← r2, show y ^ 2 - r ^ 2 = (y - r) * (y - -r) by ring, log_div (mul_ne_zero h1 h2) z0, log_mul h1 h2]; ring
    have lz : log z = log (1 - r) + log (1 + r) := by
      rw [← log_mul r1 r3]; congr 1; linarith
    rw [e, log_integral, log_integral, ← hr, log_abs, log_div (by linarith [r3] : r + 1 ≠ 0) (by intro h; apply r1; linarith), lz,
      show r - 1 = -(1 - r) by ring, log_neg_eq_log, show z = 1 - r ^ 2 by linarith, add_comm r 1, sub_neg_eq_add, ← sub_eq_add_neg 1 r]
    field_simp; ring

private lemma beta2 : ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ 2 = 1 / 30 := by
  have d : ∀ x : ℝ, HasDerivAt (fun x => x ^ 3 / 3 - x ^ 4 / 2 + x ^ 5 / 5) ((x * (1 - x)) ^ 2) x := fun x =>
    ((((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 4 x).div_const 2)).add ((hasDerivAt_pow 5 x).div_const 5)).congr_deriv (by push_cast; ring)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x) (Continuous.intervalIntegrable (by fun_prop) _ _)]; norm_num

private lemma beta3 : ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ 3 = 1 / 140 := by
  have d : ∀ x : ℝ, HasDerivAt (fun x => x ^ 4 / 4 - 3 * x ^ 5 / 5 + x ^ 6 / 2 - x ^ 7 / 7) ((x * (1 - x)) ^ 3) x := fun x =>
    (((((hasDerivAt_pow 4 x).div_const 4).sub (((hasDerivAt_pow 5 x).const_mul 3).div_const 5)).add ((hasDerivAt_pow 6 x).div_const 2)).sub
      ((hasDerivAt_pow 7 x).div_const 7)).congr_deriv (by push_cast; ring)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x) (Continuous.intervalIntegrable (by fun_prop) _ _)]; norm_num

private lemma beta4 : ∫ x in (0 : ℝ)..1, (x * (1 - x)) ^ 4 = 1 / 630 := by
  have d : ∀ x : ℝ, HasDerivAt (fun x => x ^ 5 / 5 - 2 * x ^ 6 / 3 + 6 * x ^ 7 / 7 - x ^ 8 / 2 + x ^ 9 / 9) ((x * (1 - x)) ^ 4) x := fun x =>
    ((((((hasDerivAt_pow 5 x).div_const 5).sub (((hasDerivAt_pow 6 x).const_mul 2).div_const 3)).add (((hasDerivAt_pow 7 x).const_mul 6).div_const 7)).sub
      ((hasDerivAt_pow 8 x).div_const 2)).add ((hasDerivAt_pow 9 x).div_const 9)).congr_deriv (by push_cast; ring)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x) (Continuous.intervalIntegrable (by fun_prop) _ _)]; norm_num

/-- `x(1 − x)` is at most a quarter. -/
private lemma quarter {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ x * (1 - x) ∧ x * (1 - x) ≤ 1 / 4 :=
  ⟨mul_nonneg hx.1 (by linarith [hx.2]), by nlinarith [sq_nonneg (x - 1 / 2)]⟩

/-- Below the least energy of a real pair the logarithm is never at 0. -/
private lemma cont_below {T : ℝ} (hT : T < 4) : ContinuousOn (fun x : ℝ => x * (1 - x) * log (1 - x * (1 - x) * T)) (Icc 0 1) := by
  have c1 : ContinuousOn (fun x : ℝ => x * (1 - x)) (Icc 0 1) := by fun_prop
  have c2 : ContinuousOn (fun x : ℝ => 1 - x * (1 - x) * T) (Icc 0 1) := by fun_prop
  refine c1.mul (c2.log fun x hx => ?_)
  obtain ⟨h0, h1⟩ := quarter hx
  have : x * (1 - x) * T < 1 := by
    rcases le_or_gt T 0 with h | h
    · nlinarith
    · nlinarith
  linarith

private lemma integrable_below {T : ℝ} (hT : T < 4) : IntervalIntegrable (fun x : ℝ => x * (1 - x) * log (1 - x * (1 - x) * T)) volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact cont_below hT)

private lemma bubble_T (α : ℝ) (q2 m : ℝ) : bubble α q2 m = 2 * α / π * ∫ x in (0 : ℝ)..1, x * (1 - x) * log (1 - x * (1 - x) * (q2 / m ^ 2)) := by
  simp only [bubble, mul_div_assoc]

/-- **Little energy**: the start of the series that the code uses for `|q²| < m²/100`, with what it leaves out. -/
theorem series {α : ℝ} (hα : 0 ≤ α) {q2 m : ℝ} (hm : m ≠ 0) (small : |q2| / m ^ 2 ≤ 1 / 100) :
    |bubble α q2 m - -α * q2 / (15 * π * m * m) * (1 + 3 * q2 / (28 * m * m))| ≤ α / (300 * π) * (|q2| / m ^ 2) ^ 3 := by
  obtain ⟨T, hT⟩ : ∃ T, T = q2 / m ^ 2 := ⟨_, rfl⟩
  have aT : |q2| / m ^ 2 = |T| := by rw [hT, abs_div, abs_of_pos (by positivity : 0 < m ^ 2)]
  have e : -α * q2 / (15 * π * m * m) * (1 + 3 * q2 / (28 * m * m)) = 2 * α / π * (-T * (1 / 30) - T ^ 2 / 2 * (1 / 140)) := by
    rw [hT]; field_simp; ring
  rw [aT] at small ⊢
  rw [e, bubble_T, ← hT, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * α / π)]
  have hint := integrable_below (T := T) (by linarith [(abs_le.1 small).2])
  have bound : |(∫ x in (0 : ℝ)..1, x * (1 - x) * log (1 - x * (1 - x) * T)) - (-T * (1 / 30) - T ^ 2 / 2 * (1 / 140))| ≤ 400 / 399 * |T| ^ 3 * (1 / 630) := by
    have i2 : IntervalIntegrable (fun x : ℝ => -T * (x * (1 - x)) ^ 2) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
    have i4 : IntervalIntegrable (fun x : ℝ => 400 / 399 * |T| ^ 3 * (x * (1 - x)) ^ 4) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
    have i3 : IntervalIntegrable (fun x : ℝ => T ^ 2 / 2 * (x * (1 - x)) ^ 3) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← beta2, ← beta3, ← beta4, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub i2 i3, ← intervalIntegral.integral_sub hint (i2.sub i3), ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one (Eventually.of_forall fun x hx => ?_) i4
    obtain ⟨h0, h1⟩ := quarter ⟨hx.1.le, hx.2⟩
    have hu : |x * (1 - x) * T| ≤ 1 / 400 := by
      rw [abs_mul, abs_of_nonneg h0]
      calc _ ≤ 1 / 4 * (1 / 100) := mul_le_mul h1 small (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    have ser := abs_log_sub_add_sum_range_le (x := x * (1 - x) * T) (by linarith) 2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at ser
    have tail : |x * (1 - x) * T| ^ (2 + 1) / (1 - |x * (1 - x) * T|) ≤ 400 / 399 * |x * (1 - x) * T| ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ |x * (1 - x) * T| ^ 3 := by positivity
      nlinarith
    rw [show x * (1 - x) * log (1 - x * (1 - x) * T) - (-T * (x * (1 - x)) ^ 2 - T ^ 2 / 2 * (x * (1 - x)) ^ 3)
        = x * (1 - x) * ((x * (1 - x) * T) ^ (0 + 1) / (((0 : ℕ) : ℝ) + 1) + (x * (1 - x) * T) ^ (1 + 1) / (((1 : ℕ) : ℝ) + 1) + log (1 - x * (1 - x) * T)) by push_cast; ring,
      norm_eq_abs, abs_mul, abs_of_nonneg h0]
    calc _ ≤ x * (1 - x) * (400 / 399 * |x * (1 - x) * T| ^ 3) := mul_le_mul_of_nonneg_left (ser.trans tail) h0
      _ = _ := by rw [abs_mul, abs_of_nonneg h0]; ring
  refine (mul_le_mul_of_nonneg_left bound (by positivity)).trans ?_
  have : 0 ≤ α / π * |T| ^ 3 := by positivity
  have e1 : 2 * α / π * (400 / 399 * |T| ^ 3 * (1 / 630)) = 2 * 400 / 399 / 630 * (α / π * |T| ^ 3) := by ring
  have e2 : α / (300 * π) * |T| ^ 3 = 1 / 300 * (α / π * |T| ^ 3) := by field_simp
  rw [e1, e2]
  nlinarith

/-- **What the code returns is the integral**: exactly from `m²/100` on, and below that to the last of its digits, `α (q²/m²)³/(300π)` at most. -/
theorem loop_eq {α : ℝ} (hα : 0 ≤ α) (q2 : ℝ) {m : ℝ} (hm : m ≠ 0) :
    (q2 = 0 ∨ |4 * m * m / q2| ≤ 400 → loop α q2 m = bubble α q2 m) ∧ |loop α q2 m - bubble α q2 m| ≤ α / (300 * π) * (min (|q2| / m ^ 2) (1 / 100)) ^ 3 := by
  have right : 0 ≤ α / (300 * π) * (min (|q2| / m ^ 2) (1 / 100)) ^ 3 := by positivity
  rcases eq_or_ne q2 0 with h0 | h0
  · have : loop α q2 m = bubble α q2 m := by simp [loop, bubble, h0]
    exact ⟨fun _ => this, by rw [this, sub_self, abs_zero]; exact right⟩
  rcases le_or_gt |4 * m * m / q2| 400 with h | h
  · have : loop α q2 m = bubble α q2 m := by rw [loop, ite_eq_right h0, ite_eq_right (not_lt.2 h), closed_eq α h0 hm]
    exact ⟨fun _ => this, by rw [this, sub_self, abs_zero]; exact right⟩
  · refine ⟨fun hh => absurd h (not_lt.2 (hh.resolve_left h0)), ?_⟩
    have a : 0 < |q2| := abs_pos.2 h0
    have small : |q2| / m ^ 2 ≤ 1 / 100 := by
      rw [abs_div, lt_div_iff₀ a, abs_of_pos (by have := mul_self_pos.2 hm; linarith : 0 < 4 * m * m)] at h
      rw [div_le_iff₀ (by positivity)]; nlinarith
    rw [loop, ite_eq_right h0, ite_eq_left h, abs_sub_comm, min_eq_left small]
    exact series hα hm small

/-- It grows with `Q`: nearer to the charge, less of it is hidden. -/
theorem bubble_mono {α m : ℝ} (hα : 0 < α) (hm : m ≠ 0) : StrictMonoOn (fun Q => bubble α (-Q ^ 2) m) (Ici 0) := by
  intro P hP Q hQ h
  have hP : 0 ≤ P := hP
  simp only [bubble_T]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  have neg : ∀ R : ℝ, -R ^ 2 / m ^ 2 < 4 := fun R => by
    have : -R ^ 2 / m ^ 2 = -(R ^ 2 / m ^ 2) := by ring
    have : 0 ≤ R ^ 2 / m ^ 2 := by positivity
    linarith
  have step : P ^ 2 / m ^ 2 < Q ^ 2 / m ^ 2 := div_lt_div_of_pos_right (by nlinarith) (by positivity)
  have p0 : 0 ≤ P ^ 2 / m ^ 2 := by positivity
  have e : ∀ R x : ℝ, 1 - x * (1 - x) * (-R ^ 2 / m ^ 2) = 1 + x * (1 - x) * (R ^ 2 / m ^ 2) := fun R x => by ring
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt one_pos (cont_below (neg P)) (cont_below (neg Q)) ?_ ⟨1 / 2, by norm_num, ?_⟩
  · intro x hx
    have h0 := (quarter ⟨hx.1.le, hx.2⟩).1
    rw [e, e]
    exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by nlinarith)) h0
  · rw [e, e]
    exact mul_lt_mul_of_pos_left (log_lt_log (by positivity) (by nlinarith)) (by norm_num)

/-- For little `q²` it tends to `−α q²/(15π m²)`, so `α Q²/(15π m²)` in scattering. -/
theorem bubble_low {α m : ℝ} (hα : 0 ≤ α) (hm : m ≠ 0) : Tendsto (fun q2 => bubble α q2 m / q2) (𝓝[≠] 0) (𝓝 (-α / (15 * π * m ^ 2))) := by
  have main : Tendsto (fun q2 : ℝ => -α / (15 * π * m ^ 2) * (1 + 3 * q2 / (28 * m * m))) (𝓝[≠] 0) (𝓝 (-α / (15 * π * m ^ 2))) := by
    have : Continuous fun q2 : ℝ => -α / (15 * π * m ^ 2) * (1 + 3 * q2 / (28 * m * m)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have rest : Tendsto (fun q2 : ℝ => α / (300 * π) * (|q2| ^ 2 / m ^ 6)) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun q2 : ℝ => α / (300 * π) * (|q2| ^ 2 / m ^ 6) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have diff : Tendsto (fun q2 => bubble α q2 m / q2 - -α / (15 * π * m ^ 2) * (1 + 3 * q2 / (28 * m * m))) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ rest
    have near : ∀ᶠ q2 in 𝓝[≠] (0 : ℝ), |q2| < m ^ 2 / 100 :=
      nhdsWithin_le_nhds ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const (by positivity))
    filter_upwards [near, self_mem_nhdsWithin] with q2 h h0
    have h0 : q2 ≠ 0 := h0
    have a : 0 < |q2| := abs_pos.2 h0
    have s := series hα hm (q2 := q2) (by rw [div_le_iff₀ (by positivity)]; linarith)
    have e : bubble α q2 m / q2 - -α / (15 * π * m ^ 2) * (1 + 3 * q2 / (28 * m * m))
        = (bubble α q2 m - -α * q2 / (15 * π * m * m) * (1 + 3 * q2 / (28 * m * m))) / q2 := by field_simp
    rw [e, norm_eq_abs, abs_div, div_le_iff₀ a]
    refine s.trans (le_of_eq ?_)
    field_simp
  simpa using diff.add main

private lemma closed_high (α : ℝ) : Tendsto (fun z => closed α z - α / (3 * π) * (log (4 / |z|) - 5 / 3)) (𝓝[≠] 0) (𝓝 0) := by
  have c : Tendsto (fun z : ℝ => α / (3 * π) * (-z + 2 * ((1 + z / 2) * √(1 - z) * log (1 + √(1 - z)) - log 2)
      + z * log z * ((3 * z + z ^ 2) / 4 / ((1 + z / 2) * √(1 - z) + 1)))) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun z : ℝ => α / (3 * π) * (-z + 2 * ((1 + z / 2) * √(1 - z) * log (1 + √(1 - z)) - log 2)
        + z * log z * ((3 * z + z ^ 2) / 4 / ((1 + z / 2) * √(1 - z) + 1)))) 0 := by
      have c1 : ContinuousAt (fun z : ℝ => (1 + z / 2) * √(1 - z)) 0 := by fun_prop
      have c2 : ContinuousAt (fun z : ℝ => log (1 + √(1 - z))) 0 := ContinuousAt.log (by fun_prop) (by simp)
      have c3 : ContinuousAt (fun z : ℝ => z * log z) 0 := Real.continuous_mul_log.continuousAt
      have c4 : ContinuousAt (fun z : ℝ => (3 * z + z ^ 2) / 4 / ((1 + z / 2) * √(1 - z) + 1)) 0 := by
        have n : ContinuousAt (fun z : ℝ => (3 * z + z ^ 2) / 4) 0 := by fun_prop
        exact n.div (c1.add continuousAt_const) (by norm_num)
      exact continuousAt_const.mul ((continuousAt_id.neg.add (continuousAt_const.mul ((c1.mul c2).sub continuousAt_const))).add (c3.mul c4))
    have := h.tendsto
    simpa [one_add_one_eq_two] using this
  refine (c.mono_left nhdsWithin_le_nhds).congr' ?_
  have near : ∀ᶠ z in 𝓝[≠] (0 : ℝ), |z| < 1 := nhdsWithin_le_nhds ((continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually_lt_const one_pos)
  filter_upwards [near, self_mem_nhdsWithin] with z h h0
  have h0 : z ≠ 0 := h0
  have hz := abs_lt.1 h
  obtain ⟨r, hr⟩ : ∃ r, r = √(1 - z) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.2 (by linarith)
  have r2 : r ^ 2 = 1 - z := by rw [hr]; exact sq_sqrt (by linarith)
  have r1 : r - 1 ≠ 0 := by
    intro h; apply h0
    have : r = 1 := by linarith
    rw [this] at r2; linarith
  have lz : log z = log (r - 1) + log (1 + r) := by
    rw [← log_mul r1 (by positivity), ← log_neg_eq_log]; congr 1; linarith
  have den : (1 + z / 2) * r + 1 ≠ 0 := by
    have : 0 < 1 + z / 2 := by linarith
    positivity
  have l4 : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  rw [closed, ite_eq_right (not_lt.2 (by linarith : z ≤ 1)), ← hr, log_abs, log_div (by positivity) r1, log_div (by norm_num) (abs_ne_zero.2 h0), log_abs,
    l4, add_comm r 1]
  have k : z * ((3 * z + z ^ 2) / 4 / ((1 + z / 2) * r + 1)) = 1 - (1 + z / 2) * r := by
    rw [← mul_div_assoc, div_eq_iff den]
    linear_combination (1 + z / 2) ^ 2 * r2
  have k2 : z * log z * ((3 * z + z ^ 2) / 4 / ((1 + z / 2) * r + 1)) = log z * (1 - (1 + z / 2) * r) := by rw [← k]; ring
  rw [k2]
  have : log (r - 1) = log z - log (1 + r) := by linarith
  rw [this]
  ring

/-- **High energy**: `Δα` tends to `(α/3π)(ln(|q²|/m²) − 5/3)`, for scattering and, in its real part, for a pair that comes from `e⁻e⁺`. -/
theorem bubble_high (α : ℝ) {m : ℝ} (hm : m ≠ 0) (l : Filter ℝ) (far : Tendsto (fun q2 : ℝ => |q2|) l atTop) :
    Tendsto (fun q2 => bubble α q2 m - α / (3 * π) * (log (|q2| / m ^ 2) - 5 / 3)) l (𝓝 0) := by
  have z0 : Tendsto (fun q2 : ℝ => 4 * m * m / q2) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [tendsto_zero_iff_abs_tendsto_zero]
      have := (tendsto_const_nhds (x := |4 * m * m|)).div_atTop far
      exact this.congr fun q2 => (abs_div _ _).symm
    · filter_upwards [far.eventually_gt_atTop 0] with q2 h
      have : q2 ≠ 0 := abs_pos.1 h
      simp only [mem_compl_iff, mem_singleton_iff]
      positivity
  refine ((closed_high α).comp z0).congr' ?_
  filter_upwards [far.eventually_gt_atTop 0] with q2 h
  have : q2 ≠ 0 := abs_pos.1 h
  simp only [Function.comp_apply]
  rw [closed_eq α this hm, abs_div, abs_of_pos (by have := mul_self_pos.2 hm; linarith : 0 < 4 * m * m)]
  congr 4; field_simp

/-- `running` takes the strength at `|q²|` also where `q² > 0`. Far above the mass that changes nothing: the real part is the same. -/
theorem two_signs (α : ℝ) {m : ℝ} (hm : m ≠ 0) : Tendsto (fun s => bubble α s m - bubble α (-s) m) atTop (𝓝 0) := by
  have h1 := bubble_high α hm atTop tendsto_abs_atTop_atTop
  have h2 := bubble_high α hm atBot tendsto_abs_atBot_atTop
  have h2 := h2.comp tendsto_neg_atTop_atBot
  have := h1.sub h2
  rw [sub_zero] at this
  refine this.congr fun s => ?_
  simp only [Function.comp_apply, abs_neg]; ring

/-! ### Many loops -/

/-- `alphaAt` in the code: `α/(1 − ΣΔα)` over the kinds that are on. -/
noncomputable def alphaAt {ι : Type*} (α : ℝ) (on : Finset ι) (shift : ι → ℝ) : ℝ := α / (1 - ∑ i ∈ on, shift i)

/-- **The photon's line with any number of loops in a row, each of any kind**: all the chains together add up to `alphaAt`. -/
theorem chains {ι : Type*} [Fintype ι] (α : ℝ) (on : Finset ι) (shift : ι → ℝ) (small : |∑ i ∈ on, shift i| < 1) :
    HasSum (fun n : ℕ => α * ∑ kinds ∈ Fintype.piFinset (fun _ : Fin n => on), ∏ k, shift (kinds k)) (alphaAt α on shift) := by
  classical
  have h := (hasSum_geometric_of_abs_lt_one small).mul_left α
  rw [alphaAt, div_eq_mul_inv]
  refine h.congr_fun fun n => ?_
  congr 1
  rw [← Finset.prod_univ_sum]
  simp

/-! ### What hadrons add -/

/-- `far(at, q)`. -/
noncomputable def far (at' q : ℝ) : ℝ := q * q / (q * q + at' * at')

/-- `hadronic(Q)`: a stretch of the measured `e⁻e⁺ → hadrons` at each place of the list, and a steady rate above `from`. The shares are those at the `Z`. -/
noncomputable def hadronic (list : List (ℝ × ℝ)) (above share MZ Q : ℝ) : ℝ :=
  (list.map fun p => p.2 * far p.1 Q / far p.1 MZ).sum + share * log (1 + (Q / above) ^ 2) / log (1 + (MZ / above) ^ 2)

/-- The numbers of the code. -/
noncomputable def hadrons : List (ℝ × ℝ) := [(0.77, 0.00349), (2.6, 0.00184), (1.5, 0.00156), (3.2, 0.00371), (5.9, 0.00183), (9.2, 0.00304)]

/-- At the `Z` it is the sum of the shares, 0.02750, and at rest nothing. -/
theorem hadronic_ends {MZ : ℝ} (hZ : 0 < MZ) : hadronic hadrons 12 0.01203 MZ MZ = 0.02750 ∧ hadronic hadrons 12 0.01203 MZ 0 = 0 := by
  have f : ∀ a : ℝ, far a MZ ≠ 0 := fun a => by
    have : 0 < MZ * MZ + a * a := by nlinarith [mul_self_nonneg a, mul_pos hZ hZ]
    exact div_ne_zero (mul_pos hZ hZ).ne' this.ne'
  have p : 0 < (MZ / 12) ^ 2 := by positivity
  have l : log (1 + (MZ / 12) ^ 2) ≠ 0 := (log_pos (by linarith)).ne'
  constructor
  · simp only [hadronic, hadrons, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mul_div_assoc, div_self (f _), div_self l]
    norm_num
  · simp [hadronic, hadrons, far]

/-- Both shapes come from the dispersion integral `Q² ∫ R(s) ds/(s (s + Q²))` over the measured rate `R`. A rate that is all at one place `s = a²` gives `far`, by itself; and a
steady one
from `s₀` on gives the logarithm. -/
theorem steady {s₀ Q : ℝ} (h₀ : 0 < s₀) : IntegrableOn (fun s => Q ^ 2 / (s * (s + Q ^ 2))) (Ioi s₀) ∧ ∫ s in Ioi s₀, Q ^ 2 / (s * (s + Q ^ 2)) = log (1 + Q ^ 2 / s₀) := by
  have d : ∀ s ∈ Ici s₀, HasDerivAt (fun s => -log (1 + Q ^ 2 / s)) (Q ^ 2 / (s * (s + Q ^ 2))) s := by
    intro s hs
    have p : 0 < s := lt_of_lt_of_le h₀ hs
    have h1 : HasDerivAt (fun s => 1 + Q ^ 2 / s) (-(Q ^ 2) / s ^ 2) s := by
      refine ((hasDerivAt_inv p.ne').const_mul (Q ^ 2) |>.const_add 1).congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [div_eq_mul_inv])
      field_simp
    refine (h1.log (by positivity)).neg.congr_deriv ?_
    field_simp
  have lim : Tendsto (fun s => -log (1 + Q ^ 2 / s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => 1 + Q ^ 2 / s) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := Q ^ 2)).div_atTop tendsto_id |>.const_add 1
    simpa using (h1.log one_ne_zero).neg
  have pos : ∀ s ∈ Ioi s₀, 0 ≤ Q ^ 2 / (s * (s + Q ^ 2)) := fun s hs => by
    have : 0 < s := lt_trans h₀ hs
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' d pos lim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' d pos lim]
  ring

/-! ### Pairs from e⁻e⁺ -/

/-- `near(T₃, Q)`: how strongly the `Z` takes the two hands, left first. -/
def near (T₃ Q s2 : ℝ) : Fin 2 → ℝ := ![T₃ - Q * s2, -Q * s2]

/-- The sum in `pairs` over the four choices of hands, `e2 = e²` and `gz2 = (g/cos θ)²`. -/
noncomputable def handsSum (e2 gz2 s MZ width T₃ Q s2 : ℝ) : ℝ :=
  let a := s - MZ * MZ
  let b := MZ * width
  let re := s * a / (a * a + b * b)
  let im := -s * b / (a * a + b * b)
  ∑ i, ∑ j, ((-e2 * Q + gz2 * near (-1 / 2) (-1) s2 i * near T₃ Q s2 j * re) ^ 2 + (gz2 * near (-1 / 2) (-1) s2 i * near T₃ Q s2 j * im) ^ 2)

/-- `pairs`, in GeV⁻². -/
noncomputable def pairs (e2 gz2 s MZ width colours T₃ Q s2 : ℝ) : ℝ := colours * handsSum e2 gz2 s MZ width T₃ Q s2 / (48 * π * s)

/-- What is squared is `s` times photon and `Z`: `e²Q_eQ_f/s + (g/cos θ)² l r/(s − m_Z² + i m_Z Γ)`, with `Q_e = −1`. -/
theorem amplitude {s a b : ℝ} (h : a * a + b * b ≠ 0) (e2 Q G : ℝ) :
    (-e2 * Q + G * (s * a / (a * a + b * b))) ^ 2 + (G * (-s * b / (a * a + b * b))) ^ 2
      = Complex.normSq (e2 * (-1 : ℂ) * Q + s * G / ((a : ℂ) + b * Complex.I)) := by
  have hc : (a : ℂ) + b * Complex.I ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    exact h (by rw [h1, h2]; ring)
  have h' : ((a : ℂ) * a + b * b) ≠ 0 := by exact_mod_cast h
  have turn : (s : ℂ) * G / ((a : ℂ) + b * Complex.I) = s * G * (a - b * Complex.I) / ((a : ℂ) * a + b * b) := by
    rw [div_eq_div_iff hc h']
    linear_combination (s * G * (b : ℂ) ^ 2) * Complex.I_sq
  have : (e2 * (-1 : ℂ) * Q + s * G / ((a : ℂ) + b * Complex.I)) = ((-e2 * Q + G * (s * a / (a * a + b * b)) : ℝ) : ℂ) + ((G * (-s * b / (a * a + b * b)) : ℝ) : ℂ) * Complex.I := by
    rw [turn]; push_cast; ring
  rw [this, Complex.normSq_add_mul_I]

/-- Over all directions, `∫ (1 + cos²θ) dΩ = 16π/3`, and the same for each hand's `(1 ± cos θ)²`. -/
theorem sphere : 2 * π * ∫ c in (-1 : ℝ)..1, (1 + c ^ 2) = 16 * π / 3 ∧ 2 * π * ∫ c in (-1 : ℝ)..1, (1 + c) ^ 2 = 16 * π / 3 ∧ 2 * π * ∫ c in (-1 : ℝ)..1, (1 - c) ^ 2 = 16 * π / 3 := by
  have d0 : ∀ c : ℝ, HasDerivAt (fun c => c + c ^ 3 / 3) (1 + c ^ 2) c := fun c => ((hasDerivAt_id c).add ((hasDerivAt_pow 3 c).div_const 3)).congr_deriv (by push_cast; ring)
  have d1 : ∀ c : ℝ, HasDerivAt (fun c => c + c ^ 2 + c ^ 3 / 3) ((1 + c) ^ 2) c := fun c =>
    (((hasDerivAt_id c).add (hasDerivAt_pow 2 c)).add ((hasDerivAt_pow 3 c).div_const 3)).congr_deriv (by push_cast; ring)
  have d2 : ∀ c : ℝ, HasDerivAt (fun c => c - c ^ 2 + c ^ 3 / 3) ((1 - c) ^ 2) c := fun c =>
    (((hasDerivAt_id c).sub (hasDerivAt_pow 2 c)).add ((hasDerivAt_pow 3 c).div_const 3)).congr_deriv (by push_cast; ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_eq_sub_of_hasDerivAt (fun c _ => d0 c) (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
  · rw [integral_eq_sub_of_hasDerivAt (fun c _ => d1 c) (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
  · rw [integral_eq_sub_of_hasDerivAt (fun c _ => d2 c) (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring

/-- **From the four hands to `σ`.** Without masses `|ℳ|²` of like hands is `|A|²(1 + cos θ)²` and of unlike ones `|A|²(1 − cos θ)²`. Averaged over the four choices of the two that
come
in, times `1/(64π² s)`, and summed over all directions, that is `Σ|A|²/(48π s)` as in `pairs`. -/
theorem four_hands (A : Fin 2 → Fin 2 → ℝ) (colours s : ℝ) :
    2 * π * ∫ c in (-1 : ℝ)..1, colours * (1 / 4 * ∑ i, ∑ j, A i j * (if i = j then (1 + c) ^ 2 else (1 - c) ^ 2)) / (64 * π ^ 2 * s)
      = colours * (∑ i, ∑ j, A i j) / (48 * π * s) := by
  obtain ⟨-, h1, h2⟩ := sphere
  have e : ∀ c : ℝ, colours * (1 / 4 * ∑ i, ∑ j, A i j * (if i = j then (1 + c) ^ 2 else (1 - c) ^ 2)) / (64 * π ^ 2 * s)
      = colours * (A 0 0 + A 1 1) / (256 * π ^ 2 * s) * (1 + c) ^ 2 + colours * (A 0 1 + A 1 0) / (256 * π ^ 2 * s) * (1 - c) ^ 2 := by
    intro c
    simp only [Fin.sum_univ_two, Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add, mul_left_comm (2 * π), mul_left_comm (2 * π), h1, h2]
  simp only [Fin.sum_univ_two]
  field_simp; ring

/-- **Without the `Z`**: `σ = 4πα²Q²N/(3s)`. -/
theorem pairs_photon (α : ℝ) {s : ℝ} (hs : s ≠ 0) (MZ width N T₃ Q s2 : ℝ) : pairs (4 * π * α) 0 s MZ width N T₃ Q s2 = 4 * π * α ^ 2 * Q ^ 2 * N / (3 * s) := by
  simp only [pairs, handsSum, Fin.sum_univ_two]
  field_simp; ring

/-- **`R` at lowest order**: for each pair of muons there are `N Q²` of a quark. -/
theorem ratio {α s : ℝ} (hα : α ≠ 0) (hs : s ≠ 0) (MZ width N T₃ Q s2 : ℝ) :
    pairs (4 * π * α) 0 s MZ width N T₃ Q s2 / pairs (4 * π * α) 0 s MZ width 1 (-1 / 2) (-1) s2 = N * Q ^ 2 := by
  rw [pairs_photon α hs, pairs_photon α hs]
  field_simp

/-- With three colours that is 2 for u, d and s, then 10/3 with c, 11/3 with b and 5 with t. -/
theorem steps_of_R : (3 : ℝ) * (2 / 3) ^ 2 + 3 * (-1 / 3) ^ 2 + 3 * (-1 / 3) ^ 2 = 2 ∧ (2 : ℝ) + 3 * (2 / 3) ^ 2 = 10 / 3 ∧ (10 / 3 : ℝ) + 3 * (-1 / 3) ^ 2 = 11 / 3
    ∧ (11 / 3 : ℝ) + 3 * (2 / 3) ^ 2 = 5 := by norm_num

end QMKitChecks.Loops
