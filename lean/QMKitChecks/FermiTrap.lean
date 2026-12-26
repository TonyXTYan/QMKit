/-
A trapped gas of fermions of one spin state, as in QMKit's `fermi`: Fermi's integrals from polylogarithms, the chemical potential, the energy and the pictures.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import QMKitChecks.Polylog
import QMKitChecks.Statistics

/-!
# `fermi.py`

`f2`, `f3` and `f4` are `integral` of the orders 2, 3 and 4 as the code works them out: from `Li_s` below 0, and through what `F(u)` and `F(−u)` add up to above it. `t` is
the temperature over the Fermi temperature, and energies are over the Fermi energy.

* `dual` : `−Li_s(−z) = Li_s(z) − 2^{1−s} Li_s(z²)`, so the code needs the polylogarithm between 0 and 1 only.
* `f2_deriv`, `f3_deriv`, `f4_deriv` : each is the slope of the next, the first being that of `log(1 + e^u)`, also at 0, where the two formulas meet. With `f2_start` and
  the like, that each goes to 0 on the left, this says that they are Fermi's integrals. `f1_is`, `f2_is`, `f3_is`, `f4_is` : written out, each is a sum over energies of the one before,
  down to Fermi's own mean number.
* `f1_lt_f2`, `f2_lt_f3`, `f3_lt_f4`, `f3_lt_exp` : they rise with the order, and stay below the classical `e^u`.
* `level_root` : for every `t > 0` the equation for the chemical potential has one root, and it lies between the ends at which `bisect` starts: the classical value and 1.
* `energy_gt_classical`, `energy_gt_floor` : the mean energy is above both `3kT` and three quarters of the Fermi energy, at every temperature above 0.
* `column_adds`, `column_cold_adds` : the pictures add up to the atoms.
* `states_below` : the number of levels of a round trap up to the energy `n`, one by one. `energy_cold` : filled up to an energy, they hold three quarters of it on average.
-/

namespace QMKitChecks.FermiTrap

open Real Finset Filter Topology MeasureTheory Polylog

/-! ### Fermi's integrals -/

/-- **From alternating signs to two sums without.** -/
theorem dual {s : ℕ} (hs : 2 ≤ s) {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : -li s (-z) = li s z - 2 / 2 ^ s * li s (z ^ 2) := by
  have a := summable_li hs (z := z) (by rwa [abs_of_nonneg h0])
  have b := summable_li hs (z := -z) (by rwa [abs_neg, abs_of_nonneg h0])
  have c := summable_li hs (z := z ^ 2) (by rw [abs_of_nonneg (by positivity)]; exact pow_le_one₀ h0 h1)
  have hodd : ∀ j : ℕ, z ^ (2 * j + 1 + 1) / (((2 * j + 1 : ℕ) : ℝ) + 1) ^ s + (-z) ^ (2 * j + 1 + 1) / (((2 * j + 1 : ℕ) : ℝ) + 1) ^ s
      = 2 / 2 ^ s * ((z ^ 2) ^ (j + 1) / ((j : ℝ) + 1) ^ s) := fun j => by
    rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul, pow_mul (-z), neg_sq]
    push_cast
    rw [show (2 * (j : ℝ) + 1 + 1) = 2 * (j + 1) by ring, mul_pow]
    field_simp; ring
  have heven : ∀ j : ℕ, z ^ (2 * j + 1) / (((2 * j : ℕ) : ℝ) + 1) ^ s + (-z) ^ (2 * j + 1) / (((2 * j : ℕ) : ℝ) + 1) ^ s = 0 := fun j => by
    rw [pow_succ, pow_mul, pow_succ (-z), pow_mul (-z), neg_sq]; ring
  have h := (a.add b)
  have hsum : li s z + li s (-z) = 2 / 2 ^ s * li s (z ^ 2) := by
    simp only [li]
    rw [← a.tsum_add b, ← tsum_mul_left]
    have he : HasSum (fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) ^ s + (-z) ^ (k + 1) / ((k : ℝ) + 1) ^ s)
        (0 + ∑' j : ℕ, 2 / 2 ^ s * ((z ^ 2) ^ (j + 1) / ((j : ℝ) + 1) ^ s)) := by
      refine HasSum.even_add_odd ?_ ?_
      · simp only [heven]; exact hasSum_zero
      · simp only [hodd]; exact (c.mul_left _).hasSum
    rw [he.tsum_eq, zero_add]
  linarith

/-- `_below` at `z = e^u`, for `u ≤ 0`. -/
noncomputable def below (s : ℕ) (u : ℝ) : ℝ := li s (exp u) - 2 / 2 ^ s * li s (exp (2 * u))

lemma below_code (s : ℕ) (u : ℝ) : below s u = li s (exp u) - 2 / 2 ^ s * li s (exp u ^ 2) := by rw [below, ← exp_nat_mul]; norm_num

lemma below_deriv (s : ℕ) {u : ℝ} (hu : u < 0) : HasDerivAt (below (s + 1)) (below s u) u := by
  have a := li_deriv s hu
  have b := (li_deriv s (u := 2 * u) (by linarith)).comp u ((hasDerivAt_id u).const_mul 2)
  refine (a.sub (b.const_mul (2 / 2 ^ (s + 1)))).congr_deriv ?_
  rw [below, pow_succ]; field_simp

lemma below_one {u : ℝ} (hu : u < 0) : below 1 u = log (1 + exp u) := by
  have h1 : exp u < 1 := exp_lt_one_iff.2 hu
  have h0 := exp_pos u
  rw [below, li_one hu, li_one (by linarith : 2 * u < 0), show exp (2 * u) = exp u ^ 2 by rw [← exp_nat_mul]; norm_num,
    show 1 - exp u ^ 2 = (1 - exp u) * (1 + exp u) by ring, log_mul (by linarith) (by linarith)]
  norm_num

lemma below_cont {s : ℕ} (hs : 2 ≤ s) : Continuous fun u => below s (min u 0) := by
  have key : ∀ c : ℝ, 0 < c → Continuous fun u : ℝ => li s (exp (c * min u 0)) := fun c hc =>
    (li_cont hs).comp_continuous (by fun_prop) fun u => ⟨(exp_pos _).le, exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hc.le (min_le_right _ _))⟩
  have a := key 1 one_pos
  simp only [one_mul] at a
  exact a.sub ((key 2 two_pos).const_mul _)

lemma below_start {s : ℕ} (hs : 2 ≤ s) : Tendsto (below s) atBot (𝓝 0) := by
  have key : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => li s (exp (c * u))) atBot (𝓝 0) := fun c hc => by
    have h := (li_cont hs) 0 ⟨le_rfl, zero_le_one⟩
    rw [ContinuousWithinAt, show li s 0 = 0 by simp [li]] at h
    refine h.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hc), ?_⟩)
    filter_upwards [eventually_le_atBot 0] with u hu
    exact ⟨(exp_pos _).le, exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hc.le hu)⟩
  have a := key 1 one_pos
  simp only [one_mul] at a
  have h := a.sub ((key 2 two_pos).const_mul (2 / 2 ^ s))
  rw [mul_zero, sub_zero] at h
  exact h

/-- `integral(1, u)`, which the code does not need. -/
noncomputable def f1 (u : ℝ) : ℝ := log (1 + exp u)
/-- Its slope, Fermi's mean number at `x = −u`. -/
noncomputable def f0 (u : ℝ) : ℝ := exp u / (1 + exp u)
/-- `integral(2, u)`. -/
noncomputable def f2 (u : ℝ) : ℝ := if u ≤ 0 then below 2 u else π ^ 2 / 6 + u ^ 2 / 2 - below 2 (-u)
/-- `integral(3, u)`. -/
noncomputable def f3 (u : ℝ) : ℝ := if u ≤ 0 then below 3 u else u * (π ^ 2 / 6 + u ^ 2 / 6) + below 3 (-u)
/-- `integral(4, u)`. -/
noncomputable def f4 (u : ℝ) : ℝ := if u ≤ 0 then below 4 u else 7 / 10 * (π ^ 2 / 6) ^ 2 + u ^ 2 / 2 * (π ^ 2 / 6 + u ^ 2 / 12) - below 4 (-u)

/-- Two formulas that meet at 0 have the slope there that both have next to it. -/
private lemma joined {a b g : ℝ → ℝ} (ha : Continuous fun u => a (min u 0)) (hb : Continuous fun u => b (max u 0)) (h0 : a 0 = b 0) (da : ∀ u < 0, HasDerivAt a (g u) u)
    (db : ∀ u, 0 < u → HasDerivAt b (g u) u) (hg : ContinuousAt g 0) (u : ℝ) : HasDerivAt (fun u => if u ≤ 0 then a u else b u) (g u) u := by
  have off : ∀ y : ℝ, y ≠ 0 → HasDerivAt (fun u => if u ≤ 0 then a u else b u) (g y) y := fun y hy => by
    rcases lt_or_gt_of_ne hy with h | h
    · refine (da y h).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with v hv
      rw [ite_eq_left (le_of_lt hv)]
    · refine (db y h).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with v hv
      rw [ite_eq_right (not_le.2 hv)]
  by_cases hu : u = 0
  · subst hu
    have e : (fun u => if u ≤ 0 then a u else b u) = fun u => if u ≤ 0 then a (min u 0) else b (max u 0) := by
      funext v
      split_ifs with h
      · rw [min_eq_left h]
      · rw [max_eq_left (not_le.1 h).le]
    refine hasDerivAt_of_hasDerivAt_of_ne off ?_ hg
    rw [e]
    exact (Continuous.if_le ha hb continuous_id continuous_const fun v hv => by rw [id] at hv; rw [hv, min_self, max_self, h0]).continuousAt
  · exact off u hu

lemma f1_deriv (u : ℝ) : HasDerivAt f1 (f0 u) u := ((hasDerivAt_exp u).const_add 1).log (by positivity)

private lemma turned_cont {s : ℕ} (hs : 2 ≤ s) : Continuous fun u : ℝ => below s (-max u 0) := by
  have h := (below_cont hs).comp continuous_neg
  refine h.congr fun u => ?_
  rw [Function.comp_apply, ← min_neg_neg, neg_zero]
private lemma turned_deriv (s : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (fun u => below (s + 1) (-u)) (-below s (-u)) u := by
  exact ((below_deriv s (u := -u) (by linarith)).comp u (hasDerivAt_neg u)).congr_deriv (by ring)

private lemma below_zero (s : ℕ) : below s 0 = (1 - 2 / 2 ^ s) * li s 1 := by rw [below, mul_zero, exp_zero]; ring

/-- **The slope of order 2 is `log(1 + e^u)`**, everywhere. -/
theorem f2_deriv (u : ℝ) : HasDerivAt f2 (f1 u) u := by
  refine joined (a := below 2) (b := fun u => π ^ 2 / 6 + u ^ 2 / 2 - below 2 (-u)) (below_cont le_rfl) ?_ ?_ (fun u hu => ?_) (fun u hu => ?_) (f1_deriv 0).continuousAt u
  · have := turned_cont (s := 2) le_rfl
    fun_prop
  · have := li_two_one
    simp only [neg_zero, below_zero]; rw [this]; ring
  · rw [f1, ← below_one hu]; exact below_deriv 1 hu
  · refine ((((hasDerivAt_pow 2 u).div_const 2).const_add (π ^ 2 / 6)).sub (turned_deriv 1 hu)).congr_deriv ?_
    rw [below_one (by linarith), f1, exp_neg]
    have h := exp_pos u
    have : (1 : ℝ) + (exp u)⁻¹ = (1 + exp u) / exp u := by field_simp; ring
    rw [this, log_div (by positivity) h.ne', log_exp]; norm_num
/-- **That of order 3 is order 2.** -/
theorem f3_deriv (u : ℝ) : HasDerivAt f3 (f2 u) u := by
  refine joined (a := below 3) (b := fun u => u * (π ^ 2 / 6 + u ^ 2 / 6) + below 3 (-u)) (below_cont (by norm_num)) ?_ ?_ (fun u hu => ?_) (fun u hu => ?_)
    (f2_deriv 0).continuousAt u
  · have := turned_cont (s := 3) (by norm_num)
    fun_prop
  · simp
  · rw [f2, ite_eq_left hu.le]; exact below_deriv 2 hu
  · refine (((hasDerivAt_id u).mul (((hasDerivAt_pow 2 u).div_const 6).const_add (π ^ 2 / 6))).add (turned_deriv 2 hu)).congr_deriv ?_
    rw [f2, ite_eq_right (not_le.2 hu)]; simp only [id]; norm_num; ring
/-- **And that of order 4 is order 3.** -/
theorem f4_deriv (u : ℝ) : HasDerivAt f4 (f3 u) u := by
  refine joined (a := below 4) (b := fun u => 7 / 10 * (π ^ 2 / 6) ^ 2 + u ^ 2 / 2 * (π ^ 2 / 6 + u ^ 2 / 12) - below 4 (-u)) (below_cont (by norm_num)) ?_ ?_
    (fun u hu => ?_) (fun u hu => ?_) (f3_deriv 0).continuousAt u
  · have := turned_cont (s := 4) (by norm_num)
    fun_prop
  · have h : li 4 1 = π ^ 4 / 90 := by
      have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
      simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h
      rw [li]; simpa using h.tsum_eq
    simp only [neg_zero, below_zero]; rw [h]; ring
  · rw [f3, ite_eq_left hu.le]; exact below_deriv 3 hu
  · refine ((((((hasDerivAt_pow 2 u).div_const 2).mul (((hasDerivAt_pow 2 u).div_const 12).const_add (π ^ 2 / 6)))).const_add (7 / 10 * (π ^ 2 / 6) ^ 2)).sub
      (turned_deriv 3 hu)).congr_deriv ?_
    rw [f3, ite_eq_right (not_le.2 hu)]; norm_num; ring

lemma f1_start : Tendsto f1 atBot (𝓝 0) := by
  have h := ((tendsto_exp_atBot.const_add 1).log (by norm_num : (1 : ℝ) + 0 ≠ 0))
  rwa [add_zero, log_one] at h
private lemma start {s : ℕ} (hs : 2 ≤ s) {f : ℝ → ℝ} (h : ∀ u ≤ 0, f u = below s u) : Tendsto f atBot (𝓝 0) :=
  (below_start hs).congr' (by filter_upwards [eventually_le_atBot 0] with u hu using (h u hu).symm)
theorem f2_start : Tendsto f2 atBot (𝓝 0) := start (s := 2) le_rfl fun u hu => by rw [f2, ite_eq_left hu]
theorem f3_start : Tendsto f3 atBot (𝓝 0) := start (s := 3) (by norm_num) fun u hu => by rw [f3, ite_eq_left hu]
theorem f4_start : Tendsto f4 atBot (𝓝 0) := start (s := 4) (by norm_num) fun u hu => by rw [f4, ite_eq_left hu]

/-! ### Bounds -/

/-- What starts from 0 far on the left and only rises is above 0. -/
lemma rises {f f' : ℝ → ℝ} (h : ∀ u, HasDerivAt f (f' u) u) (hp : ∀ u, 0 < f' u) (h0 : Tendsto f atBot (𝓝 0)) (u : ℝ) : 0 < f u := by
  have hm : StrictMono f := strictMono_of_hasDerivAt_pos h hp
  exact (hm.monotone.le_of_tendsto h0 (u - 1)).trans_lt (hm (by linarith))

lemma f0_pos (u : ℝ) : 0 < f0 u := by unfold f0; positivity
lemma f0_lt_one (u : ℝ) : f0 u < 1 := by
  have := exp_pos u
  rw [f0, div_lt_one (by linarith)]; linarith
lemma f1_pos (u : ℝ) : 0 < f1 u := log_pos (by linarith [exp_pos u])
theorem f2_pos (u : ℝ) : 0 < f2 u := rises f2_deriv f1_pos f2_start u
theorem f3_pos (u : ℝ) : 0 < f3 u := rises f3_deriv f2_pos f3_start u
theorem f4_pos (u : ℝ) : 0 < f4 u := rises f4_deriv f3_pos f4_start u

lemma f0_lt_f1 (u : ℝ) : f0 u < f1 u := by
  have h := exp_pos u
  have hp : 0 < 1 + exp u := by linarith
  have := log_lt_sub_one_of_pos (inv_pos.2 hp) (by rw [ne_eq, inv_eq_one]; linarith)
  rw [log_inv] at this
  have e : f0 u = 1 - (1 + exp u)⁻¹ := by rw [f0]; field_simp; ring
  rw [f1, e]; linarith
theorem f1_lt_f2 (u : ℝ) : f1 u < f2 u := sub_pos.1 (rises (f := fun u => f2 u - f1 u) (fun u => (f2_deriv u).sub (f1_deriv u)) (fun u => sub_pos.2 (f0_lt_f1 u)) (by simpa using f2_start.sub f1_start) u)
theorem f2_lt_f3 (u : ℝ) : f2 u < f3 u := sub_pos.1 (rises (f := fun u => f3 u - f2 u) (fun u => (f3_deriv u).sub (f2_deriv u)) (fun u => sub_pos.2 (f1_lt_f2 u)) (by simpa using f3_start.sub f2_start) u)
theorem f3_lt_f4 (u : ℝ) : f3 u < f4 u := sub_pos.1 (rises (f := fun u => f4 u - f3 u) (fun u => (f4_deriv u).sub (f3_deriv u)) (fun u => sub_pos.2 (f2_lt_f3 u)) (by simpa using f4_start.sub f3_start) u)

/-- **Fermi's integral is below the classical one.** -/
theorem f3_lt_exp (u : ℝ) : f3 u < exp u := by
  have a : ∀ u, 0 < exp u - f1 u := fun u => by
    have h := exp_pos u
    have := log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + exp u) (by linarith)
    rw [f1]; linarith
  have b := rises (f := fun u => exp u - f2 u) (fun u => (hasDerivAt_exp u).sub (f2_deriv u)) a (by simpa using tendsto_exp_atBot.sub f2_start)
  exact sub_pos.1 (rises (f := fun u => exp u - f3 u) (fun u => (hasDerivAt_exp u).sub (f3_deriv u)) b (by simpa using tendsto_exp_atBot.sub f3_start) u)

lemma f3_mono : StrictMono f3 := strictMono_of_hasDerivAt_pos f3_deriv f2_pos

/-! ### Written out as integrals -/

private lemma summed {f f' : ℝ → ℝ} (h : ∀ u, HasDerivAt f (f' u) u) (hp : ∀ u, 0 < f' u) (h0 : Tendsto f atBot (𝓝 0)) (u : ℝ) : f u = ∫ x in Set.Ioi (0 : ℝ), f' (u - x) := by
  have hd : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun x => -f (u - x)) (f' (u - x)) x := fun x _ => by
    exact (((h (u - x)).comp x ((hasDerivAt_id x).const_sub u)).neg).congr_deriv (by ring)
  have hl : Tendsto (fun x => -f (u - x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => u - x) atTop atBot := by simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop u tendsto_neg_atTop_atBot
    have h2 := (h0.comp h1).neg
    rw [neg_zero] at h2
    exact h2
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => (hp _).le) hl]; simp

/-- **Order 1 is the sum of Fermi's mean number over all energies `x`**, one level for each. -/
theorem f1_is (u : ℝ) : f1 u = ∫ x in Set.Ioi (0 : ℝ), Statistics.fermi (x - u) := by
  rw [summed f1_deriv f0_pos f1_start u]
  congr 1; funext x
  rw [f0, Statistics.fermi, show x - u = -(u - x) by ring, exp_neg]
  have := exp_pos (u - x); field_simp
theorem f2_is (u : ℝ) : f2 u = ∫ x in Set.Ioi (0 : ℝ), f1 (u - x) := summed f2_deriv f1_pos f2_start u
/-- **And order 3 that over three energies**, as a trap in three directions has them. -/
theorem f3_is (u : ℝ) : f3 u = ∫ x in Set.Ioi (0 : ℝ), ∫ y in Set.Ioi (0 : ℝ), ∫ z in Set.Ioi (0 : ℝ), Statistics.fermi (x + y + z - u) := by
  rw [summed f3_deriv f2_pos f3_start u]
  congr 1; funext x
  rw [f2_is]
  congr 1; funext y
  rw [f1_is]
  congr 1; funext z
  congr 1; ring
theorem f4_is (u : ℝ) : f4 u = ∫ x in Set.Ioi (0 : ℝ), f3 (u - x) := summed f4_deriv f3_pos f4_start u

/-! ### The chemical potential -/

/-- **One chemical potential for each temperature**, between the two ends from which the code halves: that of a classical gas, `−t log(6t³)`, and the Fermi energy, 1. -/
theorem level_root {t : ℝ} (ht : 0 < t) : ∃ x, -t * log (6 * t ^ 3) < x ∧ x < 1 ∧ 6 * t ^ 3 * f3 (x / t) = 1 ∧ ∀ y, 6 * t ^ 3 * f3 (y / t) = 1 → y = x := by
  have hc : 0 < 6 * t ^ 3 := by positivity
  have hm : StrictMono fun x => 6 * t ^ 3 * f3 (x / t) := fun x y h => mul_lt_mul_of_pos_left (f3_mono (div_lt_div_of_pos_right h ht)) hc
  have hcont : Continuous fun x => 6 * t ^ 3 * f3 (x / t) := by
    have : Continuous f3 := continuous_iff_continuousAt.2 fun u => (f3_deriv u).continuousAt
    exact (this.comp (continuous_id.div_const t)).const_mul _
  have hlo : 6 * t ^ 3 * f3 (-t * log (6 * t ^ 3) / t) < 1 := by
    have h := f3_lt_exp (-t * log (6 * t ^ 3) / t)
    rw [show -t * log (6 * t ^ 3) / t = -log (6 * t ^ 3) by field_simp, exp_neg, exp_log hc] at h
    rw [show -t * log (6 * t ^ 3) / t = -log (6 * t ^ 3) by field_simp]
    calc 6 * t ^ 3 * f3 (-log (6 * t ^ 3)) < 6 * t ^ 3 * (6 * t ^ 3)⁻¹ := mul_lt_mul_of_pos_left h hc
      _ = 1 := mul_inv_cancel₀ hc.ne'
  have hhi : 1 < 6 * t ^ 3 * f3 (1 / t) := by
    have h1 : 0 < 1 / t := by positivity
    have h2 : 0 < below 3 (-(1 / t)) := by
      have := f3_pos (-(1 / t))
      rwa [f3, ite_eq_left (by linarith)] at this
    rw [f3, ite_eq_right (not_le.2 h1)]
    have e : 6 * t ^ 3 * (1 / t * (π ^ 2 / 6 + (1 / t) ^ 2 / 6) + below 3 (-(1 / t))) = 1 + π ^ 2 * t ^ 2 + 6 * t ^ 3 * below 3 (-(1 / t)) := by field_simp; ring
    rw [e]
    have := pi_pos
    have : 0 < π ^ 2 * t ^ 2 := by positivity
    have := mul_pos hc h2
    linarith
  have hle : -t * log (6 * t ^ 3) < 1 := hm.lt_iff_lt.1 (hlo.trans hhi)
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo hle.le hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨x, hx.1, hx.2, he, fun y hy => hm.injective (hy.trans he.symm)⟩

/-! ### The energy -/

/-- `energy` over the Fermi energy, at the chemical potential `x`. -/
noncomputable def energy (t x : ℝ) : ℝ := 18 * t ^ 4 * f4 (x / t)

/-- It is `3kT·F₄/F₃`. -/
theorem energy_eq {t x : ℝ} (h : 6 * t ^ 3 * f3 (x / t) = 1) : energy t x = 3 * t * (f4 (x / t) / f3 (x / t)) := by
  have hp := f3_pos (x / t)
  rw [energy, eq_comm, mul_div_assoc', div_eq_iff hp.ne']
  linear_combination -(3 * t * f4 (x / t)) * h

/-- **A fermion in the trap has more energy than an atom of an ordinary gas**, at every temperature. -/
theorem energy_gt_classical {t x : ℝ} (ht : 0 < t) (h : 6 * t ^ 3 * f3 (x / t) = 1) : 3 * t < energy t x := by
  rw [energy_eq h]
  have := (one_lt_div (f3_pos (x / t))).2 (f3_lt_f4 (x / t))
  nlinarith

private lemma half (u : ℝ) : 0 < 2 * f2 u - f1 u ^ 2 := by
  refine rises (f := fun u => 2 * f2 u - f1 u ^ 2) (f' := fun u => 2 * f1 u - 2 * f1 u * f0 u) (fun u => (((f2_deriv u).const_mul 2).sub ((f1_deriv u).pow 2)).congr_deriv (by norm_num)) (fun u => ?_)
    (by simpa using (f2_start.const_mul 2).sub (f1_start.pow 2)) u
  nlinarith [f1_pos u, f0_lt_one u]
private lemma third (u : ℝ) : 0 < 3 * f3 u - f1 u * f2 u := by
  refine rises (f := fun u => 3 * f3 u - f1 u * f2 u) (f' := fun u => 3 * f2 u - (f0 u * f2 u + f1 u * f1 u)) (fun u => ((f3_deriv u).const_mul 3).sub ((f1_deriv u).mul (f2_deriv u))) (fun u => ?_)
    (by simpa using (f3_start.const_mul 3).sub (f1_start.mul f2_start)) u
  nlinarith [f2_pos u, f0_lt_one u, half u]
private lemma fifth (u : ℝ) : 0 < 16 * f4 u - 2 * f2 u ^ 2 - f1 u * f3 u := by
  refine rises (f := fun u => 16 * f4 u - 2 * f2 u ^ 2 - f1 u * f3 u) (f' := fun u => 16 * f3 u - 2 * (2 * f2 u * f1 u) - (f0 u * f3 u + f1 u * f2 u))
    (fun u => ((((f4_deriv u).const_mul 16).sub (((f2_deriv u).pow 2).const_mul 2)).sub ((f1_deriv u).mul (f3_deriv u))).congr_deriv (by norm_num)) (fun u => ?_)
    (by simpa using ((f4_start.const_mul 16).sub ((f2_start.pow 2).const_mul 2)).sub (f1_start.mul f3_start)) u
  nlinarith [f3_pos u, f0_lt_one u, third u]
private lemma sixth (u : ℝ) : 0 < 8 * f4 u ^ 2 - f3 u ^ 2 * f2 u := by
  refine rises (f := fun u => 8 * f4 u ^ 2 - f3 u ^ 2 * f2 u) (f' := fun u => f3 u * (16 * f4 u - 2 * f2 u ^ 2 - f1 u * f3 u))
    (fun u => ((((f4_deriv u).pow 2).const_mul 8).sub (((f3_deriv u).pow 2).mul (f2_deriv u))).congr_deriv (by norm_num; ring))
    (fun u => mul_pos (f3_pos u) (fifth u)) (by simpa using ((f4_start.pow 2).const_mul 8).sub ((f3_start.pow 2).mul f2_start)) u
/-- What the floor of the energy comes to, without the temperature. -/
theorem floor_free (u : ℝ) : 3 * f3 u ^ 4 < 32 * f4 u ^ 3 := by
  refine sub_pos.1 (rises (f := fun u => 32 * f4 u ^ 3 - 3 * f3 u ^ 4) (f' := fun u => 12 * f3 u * (8 * f4 u ^ 2 - f3 u ^ 2 * f2 u))
    (fun u => ((((f4_deriv u).pow 3).const_mul 32).sub (((f3_deriv u).pow 4).const_mul 3)).congr_deriv (by norm_num; ring))
    (fun u => mul_pos (by linarith [f3_pos u]) (sixth u)) (by simpa using ((f4_start.pow 3).const_mul 32).sub ((f3_start.pow 4).const_mul 3)) u)

/-- **And never less than three quarters of the Fermi energy**, however cold it is. This is what holds the cloud open. -/
theorem energy_gt_floor {t x : ℝ} (ht : 0 < t) (h : 6 * t ^ 3 * f3 (x / t) = 1) : 3 / 4 < energy t x := by
  have hf := floor_free (x / t)
  have h4 := f4_pos (x / t)
  have he : 0 < energy t x := by unfold energy; positivity
  refine lt_of_pow_lt_pow_left₀ 3 he.le ?_
  have e1 : energy t x ^ 3 = 5832 * t ^ 12 * f4 (x / t) ^ 3 := by rw [energy]; ring
  have e2 : 1296 * t ^ 12 * f3 (x / t) ^ 4 = 1 := by
    have : (6 * t ^ 3 * f3 (x / t)) ^ 4 = 1 := by rw [h, one_pow]
    linear_combination this
  rw [e1]
  have := mul_lt_mul_of_pos_left hf (by positivity : 0 < t ^ 12)
  nlinarith

/-! ### The pictures -/

/-- A round picture `g(r²)` over the plane, from an antiderivative of `g` that goes to 0. -/
private lemma round {g G : ℝ → ℝ} (h : ∀ r, 0 < r → HasDerivAt (fun r => G (r ^ 2)) (r * g (r ^ 2)) r) (hc : ContinuousWithinAt (fun r => G (r ^ 2)) (Set.Ici 0) 0)
    (hp : ∀ s, 0 ≤ s → 0 ≤ g s) (h0 : Tendsto (fun r => G (r ^ 2)) atTop (𝓝 0)) : ∫ p : ℝ × ℝ, g (p.1 ^ 2 + p.2 ^ 2) = 2 * π * -G 0 := by
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have e : ∀ p : ℝ × ℝ, p.1 • g ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = (p.1 * g (p.1 ^ 2)) * 1 := fun p => by
    rw [polarCoord_symm_apply]; simp only
    rw [show (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 * (sin p.2 ^ 2 + cos p.2 ^ 2) by ring, sin_sq_add_cos_sq, mul_one, mul_one, smul_eq_mul]
  simp_rw [e]
  rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ => r * g (r ^ 2)) (fun _ => (1 : ℝ)),
    integral_Ioi_of_hasDerivAt_of_nonneg hc (fun r hr => h r hr) (fun r hr => mul_nonneg (le_of_lt hr) (hp _ (sq_nonneg r))) h0]
  have h2 : ∫ _ in Set.Ioo (-π) π, (1 : ℝ) = 2 * π := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [pi_pos])]; simp; ring
  rw [h2]; norm_num; ring

/-- The same, stretched to the radii `a` and `b`, where the integral is not 0. -/
private lemma oval {g : ℝ → ℝ} {I a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : ∫ p : ℝ × ℝ, g (p.1 ^ 2 + p.2 ^ 2) = I) (hI : I ≠ 0) :
    ∫ x, ∫ y, g ((x / a) ^ 2 + (y / b) ^ 2) = a * b * I := by
  have hi : Integrable fun p : ℝ × ℝ => g (p.1 ^ 2 + p.2 ^ 2) := by
    by_contra hn; exact hI (h ▸ integral_undef hn)
  have h1 : ∀ x : ℝ, ∫ y, g ((x / a) ^ 2 + (y / b) ^ 2) = b * ∫ y, g ((x / a) ^ 2 + y ^ 2) := fun x => by
    rw [Measure.integral_comp_div (fun y => g ((x / a) ^ 2 + y ^ 2)) b, abs_of_pos hb, smul_eq_mul]
  simp_rw [h1]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => ∫ y, g (x ^ 2 + y ^ 2)) a, abs_of_pos ha, smul_eq_mul]
  rw [Measure.volume_eq_prod] at hi h
  rw [integral_prod _ hi] at h
  simp only at h
  rw [h]; ring

/-- `column` at `t > 0`, with the Fermi radii `a` and `b` and the chemical potential `x`. -/
noncomputable def column (N a b t x : ℝ) (p q : ℝ) : ℝ := 2 * t ^ 2 * (3 * N / (π * a * b)) * f2 ((x - ((p / a) ^ 2 + (q / b) ^ 2)) / t)
/-- `column` at `t = 0`. -/
noncomputable def cold (N a b : ℝ) (p q : ℝ) : ℝ := 3 * N / (π * a * b) * max (1 - ((p / a) ^ 2 + (q / b) ^ 2)) 0 ^ 2

/-- **The picture of the cloud adds up to its atoms**, at the chemical potential that the code finds. -/
theorem column_adds {N a b t x : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (h : 6 * t ^ 3 * f3 (x / t) = 1) : ∫ p, ∫ q, column N a b t x p q = N := by
  have hr := round (g := fun s => f2 ((x - s) / t)) (G := fun s => -(t / 2) * f3 ((x - s) / t)) (fun r _ => ?_) ?_ (fun s _ => (f2_pos _).le) ?_
  · have hp := pi_pos
    have e : 2 * π * -(-(t / 2) * f3 ((x - 0) / t)) = π * t * f3 (x / t) := by rw [sub_zero]; ring
    rw [e] at hr
    have hI : π * t * f3 (x / t) ≠ 0 := by have := f3_pos (x / t); positivity
    have ho := oval (g := fun s => f2 ((x - s) / t)) ha hb hr hI
    have h1 : ∫ p, ∫ q, column N a b t x p q = 2 * t ^ 2 * (3 * N / (π * a * b)) * ∫ p, ∫ q, f2 ((x - ((p / a) ^ 2 + (q / b) ^ 2)) / t) := by
      simp only [column, integral_const_mul]
    rw [h1, ho]
    have h2 : 2 * t ^ 2 * (3 * N / (π * a * b)) * (a * b * (π * t * f3 (x / t))) = N * (6 * t ^ 3 * f3 (x / t)) := by field_simp; ring
    rw [h2, h, mul_one]
  · have h1 : HasDerivAt (fun r : ℝ => (x - r ^ 2) / t) (-(2 * r) / t) r := by simpa using ((hasDerivAt_pow 2 r).const_sub x).div_const t
    refine (((f3_deriv _).comp r h1).const_mul (-(t / 2))).congr_deriv ?_
    field_simp
  · have : Continuous f3 := continuous_iff_continuousAt.2 fun u => (f3_deriv u).continuousAt
    exact (by fun_prop : Continuous fun r : ℝ => -(t / 2) * f3 ((x - r ^ 2) / t)).continuousWithinAt
  · have h1 : Tendsto (fun r : ℝ => (x - r ^ 2) / t) atTop atBot :=
      (tendsto_atBot_add_const_left _ x (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))).atBot_div_const ht
    simpa using (f3_start.comp h1).const_mul (-(t / 2))

private lemma cube (s : ℝ) : HasDerivAt (fun s : ℝ => max s 0 ^ 3) (3 * max s 0 ^ 2) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · rw [max_eq_right h.le]
    refine ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    filter_upwards [Iio_mem_nhds h] with v hv
    rw [max_eq_right (le_of_lt hv)]; norm_num
  · subst h
    have h0 : 3 * max (0 : ℝ) 0 ^ 2 = 0 := by rw [max_self]; norm_num
    rw [h0, hasDerivAt_iff_isLittleO_nhds_zero]
    have hb : (fun h : ℝ => max (0 + h) 0 ^ 3 - max (0 : ℝ) 0 ^ 3 - h • (0 : ℝ)) =O[𝓝 0] fun h : ℝ => h ^ 3 := by
      refine Asymptotics.isBigO_of_le _ fun h => ?_
      rw [zero_add, max_self, smul_zero, sub_zero, zero_pow three_ne_zero, sub_zero, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 3
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self h) (abs_nonneg h)
    refine hb.trans_isLittleO ?_
    simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 1 < 3)
  · rw [max_eq_left h.le]
    refine (hasDerivAt_pow 3 s).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with v hv
    rw [max_eq_left (le_of_lt hv)]

/-- **And at absolute zero.** -/
theorem column_cold_adds {N a b : ℝ} (ha : 0 < a) (hb : 0 < b) : ∫ p, ∫ q, cold N a b p q = N := by
  have hr := round (g := fun s => max (1 - s) 0 ^ 2) (G := fun s => -(1 / 6) * max (1 - s) 0 ^ 3) (fun r _ => ?_) ?_ (fun s _ => by positivity) ?_
  · have hp := pi_pos
    have e : 2 * π * -(-(1 / 6) * max (1 - (0 : ℝ)) 0 ^ 3) = π / 3 := by rw [sub_zero, max_eq_left zero_le_one]; ring
    rw [e] at hr
    have ho := oval (g := fun s => max (1 - s) 0 ^ 2) ha hb hr (by positivity)
    have h1 : ∫ p, ∫ q, cold N a b p q = 3 * N / (π * a * b) * ∫ p, ∫ q, max (1 - ((p / a) ^ 2 + (q / b) ^ 2)) 0 ^ 2 := by
      simp only [cold, integral_const_mul]
    rw [h1, ho]; field_simp
  · have h1 : HasDerivAt (fun r : ℝ => 1 - r ^ 2) (-(2 * r)) r := by simpa using (hasDerivAt_pow 2 r).const_sub 1
    refine (((cube (1 - r ^ 2)).comp r h1).const_mul (-(1 / 6))).congr_deriv ?_
    ring
  · exact (by fun_prop : Continuous fun r : ℝ => -(1 / 6 : ℝ) * max (1 - r ^ 2) 0 ^ 3).continuousWithinAt
  · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [max_eq_right (by nlinarith)]; norm_num

/-! ### The levels of the trap -/

/-- **In a round trap, up to the energy `n`, there are `(n + 1)(n + 2)(n + 3)/6` levels**: for each `k ≤ n` the ways to write it as a sum of three numbers, `k − i + 1` of them with the
first number `i`. So about `n³/6`, which is where `E_F = ħω(6N)^{1/3}` comes from. -/
theorem states_below (n : ℕ) : 6 * ∑ k ∈ range (n + 1), ∑ i ∈ range (k + 1), (k - i + 1) = (n + 1) * (n + 2) * (n + 3) := by
  have h : ∀ k : ℕ, 2 * ∑ i ∈ range (k + 1), (k - i + 1) = (k + 1) * (k + 2) := fun k => by
    have := sum_range_reflect (fun i => i + 1) (k + 1)
    simp only [Nat.add_sub_cancel] at this
    have e : ∑ i ∈ range (k + 1), (k - i + 1) = ∑ i ∈ range (k + 1), (i + 1) := by
      rw [← this]
    rw [e]
    clear this e
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, mul_add, ih]; ring
  induction n with
  | zero => rfl
  | succ n ih =>
    have := h (n + 1)
    rw [sum_range_succ, mul_add, ih]
    nlinarith

/-- **Filled up to `E`, they hold `¾E` each**: `E²/2` levels for each energy. -/
theorem energy_cold {E : ℝ} (hE : 0 < E) : (∫ e in (0 : ℝ)..E, e * (e ^ 2 / 2)) / ∫ e in (0 : ℝ)..E, e ^ 2 / 2 = 3 / 4 * E := by
  have h : ∀ e : ℝ, e * (e ^ 2 / 2) = e ^ 3 / 2 := fun e => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_div, integral_pow, integral_pow]
  norm_num
  field_simp

end QMKitChecks.FermiTrap
