/-
The error function and `ln (sinh z / z)` as `demos/parts/collapse.js` adds them up.
-/
import Mathlib.Analysis.SpecificLimits.Normed
import QMKitChecks.BallPairs

/-!
# Two sums of the collapse lab

* `erf_sum` : the loop in `erf` adds up to the error function. All its terms have one sign, so nothing cancels.
* `erf_ends`, `erf_stop` : it ends, and what is missing where it stops is a share of at most `(N + 1/2) · 10⁻¹⁷` after `N` terms, in exact arithmetic.
* `erf_far` : from 6 on the lab gives 1, which is too much by `2 · 10⁻¹⁷` at most.
* `lnSinhc_small` : below `z = 0.02` the lab takes two terms of `ln (sinh z / z)`, which are off by less than `z⁶/100`.

`erfcx`, which only the limit from heat uses, is not here.
-/

namespace QMKitChecks.Collapse

open MeasureTheory Real Set

/-- **For `z < 0.02`** the lab takes two terms of the series: they are off by less than `z⁶/100`, which is `10⁻¹²` at most. -/
theorem lnSinhc_small {z : ℝ} (hz : 0 < z) (h : z ≤ 1 / 5) : |lnSinhc z - (z * z / 6 - z ^ 4 / 180)| ≤ z ^ 6 / 100 := by
  have b1 := exp_bound (x := z) (by rw [abs_of_pos hz]; linarith) (n := 7) (by norm_num)
  have b2 := exp_bound (x := -z) (by rw [abs_neg, abs_of_pos hz]; linarith) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg, abs_of_pos hz] at b1 b2
  norm_num at b1 b2
  set q := z ^ 2 with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 / 25 := by rw [hq]; nlinarith
  set u := sinh z / z - 1 with hu
  -- three terms of `sinh z / z`
  have hu1 : |u - (q / 6 + q ^ 2 / 120)| ≤ q ^ 3 / 4000 := by
    have e : u - (q / 6 + q ^ 2 / 120) = (sinh z - (z + z ^ 3 / 6 + z ^ 5 / 120)) / z := by rw [hu, hq]; field_simp; ring
    rw [e, abs_div, abs_of_pos hz, div_le_iff₀ hz, sinh_eq]
    have e7 : q ^ 3 / 4000 * z = z ^ 7 / 4000 := by rw [hq]; ring
    have h7 : 0 < z ^ 7 := by positivity
    rw [abs_le] at b1 b2 ⊢
    rw [e7]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  rw [abs_le] at hu1
  have hq3 : q ^ 3 ≤ q / 625 := by nlinarith [mul_pos hq0 hq0]
  have hq2 : q ^ 2 ≤ q / 25 := by nlinarith
  have hu0 : 0 ≤ u := by nlinarith [hu1.1, sq_nonneg q]
  have hu2 : u ≤ q / 5 := by linarith [hu1.2]
  -- two terms of the logarithm
  have hl := abs_log_sub_add_sum_range_le (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; linarith) 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_nonneg hu0] at hl
  norm_num at hl
  have hl2 : u ^ 3 / (1 - u) ≤ q ^ 3 / 124 := by
    rw [div_le_iff₀ (by linarith)]
    have h3 : u ^ 3 ≤ (q / 5) ^ 3 := pow_le_pow_left₀ hu0 hu2 3
    nlinarith [pow_pos hq0 3]
  have el : lnSinhc z = log (1 + u) := by rw [lnSinhc, hu]; congr 1; ring
  have e6 : z ^ 6 / 100 = q ^ 3 / 100 := by rw [hq]; ring
  have e4 : z * z / 6 - z ^ 4 / 180 = q / 6 - q ^ 2 / 180 := by rw [hq]; ring
  rw [el, e6, e4]
  have hq32 : q ^ 3 ≤ q ^ 2 / 25 := by nlinarith [mul_pos hq0 hq0]
  set e := u - q / 6 with he
  have he1 : |e| ≤ q ^ 2 / 110 := by rw [abs_le]; constructor <;> linarith [hu1.1, hu1.2, pow_pos hq0 2]
  have hue : u ^ 2 = q ^ 2 / 36 + q * e / 3 + e ^ 2 := by rw [he]; ring
  have hqe : |q * e| ≤ q ^ 3 / 110 := by
    rw [abs_mul, abs_of_pos hq0]; nlinarith [mul_le_mul_of_nonneg_left he1 hq0.le]
  have hee : e ^ 2 ≤ q ^ 3 / 100000 := by
    have h1 : e ^ 2 ≤ (q ^ 2 / 110) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he1 2
    nlinarith [pow_pos hq0 3]
  have hee0 := sq_nonneg e
  rw [abs_le] at hl hqe ⊢
  have hq30 := pow_pos hq0 3
  constructor <;> linarith [hl.1, hl.2, hu1.1, hu1.2, hqe.1, hqe.2]

/-! ### The error function -/

/-- The terms of the loop in `erf` of the lab: the first is `a`, and the `n`-th is the one before it times `2a²/(2n + 1)`. -/
noncomputable def term (a : ℝ) : ℕ → ℝ
  | 0 => a
  | n + 1 => term a n * ((2 * a * a) / (2 * (n + 1 : ℕ) + 1))

/-- What the loop has added up when it has the terms from 0 to `N`. -/
noncomputable def sumTo (a : ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.range (N + 1), term a n

/-- What the lab gives back if it stops there. -/
noncomputable def erfCode (a : ℝ) (N : ℕ) : ℝ := 2 / √π * exp (-a * a) * sumTo a N

lemma term_nonneg {a : ℝ} (ha : 0 ≤ a) : ∀ n, 0 ≤ term a n
  | 0 => ha
  | n + 1 => mul_nonneg (term_nonneg ha n) (by positivity)

lemma hasDerivAt_term (n : ℕ) (a : ℝ) : HasDerivAt (fun x => term x (n + 1)) (2 * a * term a n) a := by
  have key : ∀ n, ∃ k : ℝ, ∀ x, term x n = k * x ^ (2 * n + 1) := fun n => by
    induction n with
    | zero => exact ⟨1, fun x => by simp [term]⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k * (2 / (2 * (n + 1 : ℕ) + 1)), fun x => ?_⟩
      rw [term, hk]; ring
  obtain ⟨k, hk⟩ := key n
  have e : (fun x => term x (n + 1)) = fun x => k * (2 / (2 * (n + 1 : ℕ) + 1)) * x ^ (2 * n + 3) := by
    ext x; rw [term, hk]; ring
  rw [e, hk]
  refine ((hasDerivAt_pow (2 * n + 3) a).const_mul _).congr_deriv ?_
  push_cast
  have : (2 * ((n : ℝ) + 1) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma continuous_term (n : ℕ) : Continuous fun a => term a n := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => simp only [term]; fun_prop

/-- What is missing after the `N`-th term is one integral, whose integrand is nowhere negative. -/
lemma erf_rest (a : ℝ) (N : ℕ) : (∫ t in (0 : ℝ)..a, exp (-t ^ 2)) - exp (-a ^ 2) * sumTo a N = ∫ t in (0 : ℝ)..a, 2 * t * term t N * exp (-t ^ 2) := by
  have hs : ∀ N t, HasDerivAt (fun x => sumTo x N) (1 + 2 * t * (sumTo t N - term t N)) t := fun N t => by
    induction N with
    | zero => simpa [sumTo, term] using hasDerivAt_id' t
    | succ N ih =>
      have e : (fun x => sumTo x (N + 1)) = fun x => sumTo x N + term x (N + 1) := by ext x; rw [sumTo, Finset.sum_range_succ, ← sumTo]
      have e' : sumTo t (N + 1) = sumTo t N + term t (N + 1) := congrFun e t
      rw [e, e']
      refine (ih.add (hasDerivAt_term N t)).congr_deriv ?_
      ring
  have hd : ∀ t ∈ uIcc 0 a, HasDerivAt (fun x => exp (-x ^ 2) * sumTo x N) (exp (-t ^ 2) - 2 * t * term t N * exp (-t ^ 2)) t := fun t _ => by
    have h1 : HasDerivAt (fun x : ℝ => exp (-x ^ 2)) (exp (-t ^ 2) * (-(2 * t))) t := by
      have := ((hasDerivAt_pow 2 t).neg).exp
      simpa using this
    refine (h1.mul (hs N t)).congr_deriv ?_
    ring
  have ct := continuous_term N
  have i1 : IntervalIntegrable (fun t => exp (-t ^ 2)) volume 0 a := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun t => 2 * t * term t N * exp (-t ^ 2)) volume 0 a := Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (i1.sub i2)
  rw [intervalIntegral.integral_sub i1 i2] at h
  have h0 : ∀ N, sumTo 0 N = 0 := fun N => Finset.sum_eq_zero fun n _ => by cases n <;> simp [term]
  rw [h0, mul_zero, sub_zero] at h
  linarith

/-- After `N` terms the sum is too small by no more than the last term. -/
lemma erf_between {a : ℝ} (ha : 0 ≤ a) (N : ℕ) :
    0 ≤ (∫ t in (0 : ℝ)..a, exp (-t ^ 2)) - exp (-a ^ 2) * sumTo a N ∧ (∫ t in (0 : ℝ)..a, exp (-t ^ 2)) - exp (-a ^ 2) * sumTo a N ≤ term a N := by
  have grows : ∀ n, ∀ t ∈ Icc 0 a, term t n ≤ term a n := fun n t ht => by
    induction n with
    | zero => exact ht.2
    | succ n ih =>
      refine mul_le_mul ih ?_ (by have := ht.1; positivity) (term_nonneg ha n)
      have h := mul_le_mul ht.2 ht.2 ht.1 ha
      exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have ct := continuous_term N
  rw [erf_rest]
  refine ⟨intervalIntegral.integral_nonneg ha fun t ht => by have := ht.1; have := term_nonneg ht.1 N; positivity, ?_⟩
  have h1 : ∫ t in (0 : ℝ)..a, 2 * t * term t N * exp (-t ^ 2) ≤ ∫ t in (0 : ℝ)..a, term a N * (2 * t * exp (-t ^ 2)) := by
    refine intervalIntegral.integral_mono_on ha (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
    have := mul_le_mul_of_nonneg_right (grows N t ht) (show 0 ≤ 2 * t * exp (-t ^ 2) by have := ht.1; positivity)
    linarith
  have hd : ∀ t ∈ uIcc 0 a, HasDerivAt (fun x => -exp (-x ^ 2)) (2 * t * exp (-t ^ 2)) t := fun t _ => by
    have := ((hasDerivAt_pow 2 t).neg).exp.neg
    refine this.congr_deriv ?_
    simp; ring
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)] at h1
  have h2 := exp_pos (-a ^ 2)
  have h3 := term_nonneg ha N
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, exp_zero] at h1
  nlinarith

/-- **The loop of `erf` adds up to the error function.** -/
theorem erf_sum {a : ℝ} (ha : 0 ≤ a) : HasSum (term a) (exp (a ^ 2) * ∫ t in (0 : ℝ)..a, exp (-t ^ 2)) := by
  have small : ∀ n, term a n ≤ a * ((a ^ 2) ^ n / n.factorial) := fun n => by
    induction n with
    | zero => simp [term]
    | succ n ih =>
      have h1 : (2 * a * a) / (2 * (n + 1 : ℕ) + 1) ≤ a ^ 2 / (n + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; nlinarith [sq_nonneg a]
      calc term a (n + 1) ≤ a * ((a ^ 2) ^ n / n.factorial) * (a ^ 2 / (n + 1)) := mul_le_mul ih h1 (by positivity) (by positivity)
        _ = _ := by rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have t0 : Filter.Tendsto (term a) Filter.atTop (nhds 0) := by
    refine squeeze_zero (term_nonneg ha) small ?_
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (a ^ 2)).const_mul a
  have t1 : Filter.Tendsto (fun N => exp (-a ^ 2) * sumTo a N) Filter.atTop (nhds (∫ t in (0 : ℝ)..a, exp (-t ^ 2))) := by
    have h := squeeze_zero (fun N => (erf_between ha N).1) (fun N => (erf_between ha N).2) t0
    have := h.const_sub (∫ t in (0 : ℝ)..a, exp (-t ^ 2))
    simpa using this
  rw [hasSum_iff_tendsto_nat_of_nonneg (term_nonneg ha), ← Filter.tendsto_add_atTop_iff_nat 1]
  refine (t1.const_mul (exp (a ^ 2))).congr fun N => ?_
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, sumTo]

/-- The loop does end, however small `ε` is. -/
theorem erf_ends {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ N, term a N ≤ ε * sumTo a N := by
  obtain ⟨N, hN⟩ := ((erf_sum ha.le).summable.tendsto_atTop_zero.eventually (gt_mem_nhds (mul_pos hε ha))).exists
  refine ⟨N, hN.le.trans (mul_le_mul_of_nonneg_left ?_ hε.le)⟩
  exact Finset.single_le_sum (f := term a) (fun n _ => term_nonneg ha.le n) (Finset.mem_range.2 N.succ_pos)

/-- **Where it stops is far enough.** The loop ends at the first term that is no more than the share `ε` of the sum. Then what it gives is below the error
function, by a share of at most `(N + 1/2) ε` of itself. In the lab `ε` is `10⁻¹⁷` and `N` stays below 100 for `a < 6`. -/
theorem erf_stop {a ε : ℝ} (ha : 0 < a) {N : ℕ} (hN : ε * (N + 1) < 1) (h : term a N ≤ ε * sumTo a N) :
    0 ≤ erf a - erfCode a N ∧ erf a - erfCode a N ≤ (N + 1 / 2) * ε * erfCode a N := by
  have pos : ∀ n, 0 < term a n := fun n => by
    induction n with
    | zero => exact ha
    | succ n ih => rw [term]; positivity
  -- the terms go down by now
  have down : 2 * a * a < 2 * N + 1 := by
    by_contra! hc
    have up : ∀ n ≤ N, term a n ≤ term a N := fun n hn => by
      have step : ∀ m, n ≤ m → m ≤ N → term a n ≤ term a m := fun m hm => by
        induction m, hm using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ m hm ih =>
          intro hm1
          have hm2 : ((m + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hm1
          refine (ih (by omega)).trans ?_
          rw [term]
          exact le_mul_of_one_le_right (pos m).le ((one_le_div (by positivity)).2 (by linarith))
      exact step N hn le_rfl
    have : sumTo a N ≤ (N + 1) * term a N := by
      have := Finset.sum_le_card_nsmul (Finset.range (N + 1)) (term a) (term a N) fun n hn => up n (by simpa [Nat.lt_succ_iff] using hn)
      simpa [sumTo] using this
    have h3 := pos N
    have hε : 0 < ε := by
      by_contra! he
      have : 0 ≤ sumTo a N := Finset.sum_nonneg fun n _ => (pos n).le
      nlinarith
    nlinarith
  set ρ : ℝ := (2 * N + 1) / (2 * N + 3) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; linarith
  have tail : ∀ k, term a (k + (N + 1)) ≤ term a N * ρ * ρ ^ k := fun k => by
    have step : ∀ n, N ≤ n → term a (n + 1) ≤ term a n * ρ := fun n hn => by
      rw [term]
      refine mul_le_mul_of_nonneg_left ?_ (pos n).le
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [hρ, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast
      nlinarith [mul_pos ha ha]
    induction k with
    | zero => simpa using step N le_rfl
    | succ k ih =>
      rw [show k + 1 + (N + 1) = (k + (N + 1)) + 1 by ring]
      refine (step _ (by omega)).trans ?_
      calc _ ≤ term a N * ρ * ρ ^ k * ρ := mul_le_mul_of_nonneg_right ih hρ0
        _ = _ := by ring
  have hs := (hasSum_nat_add_iff' (N + 1)).2 (erf_sum ha.le)
  have hg := (hasSum_geometric_of_lt_one hρ0 hρ1).mul_left (term a N * ρ)
  have hle := hasSum_le tail hs hg
  have hge := hs.nonneg fun k => (pos _).le
  have e1 : term a N * ρ * (1 - ρ)⁻¹ = term a N * (N + 1 / 2) := by rw [hρ]; field_simp; ring
  rw [e1] at hle
  rw [← sumTo] at hle hge
  have e2 : erf a - erfCode a N = 2 / √π * exp (-a * a) * (exp (a ^ 2) * (∫ t in (0 : ℝ)..a, exp (-t ^ 2)) - sumTo a N) := by
    rw [erf, erfCode, mul_sub, ← mul_assoc, mul_assoc (2 / √π) (exp _) (exp _), ← exp_add, show -a * a + a ^ 2 = 0 by ring, exp_zero, mul_one]
  rw [e2]
  have hc : 0 ≤ 2 / √π * exp (-a * a) := by positivity
  refine ⟨mul_nonneg hc hge, ?_⟩
  rw [erfCode, show (N + 1 / 2) * ε * (2 / √π * exp (-a * a) * sumTo a N) = 2 / √π * exp (-a * a) * ((N + 1 / 2) * (ε * sumTo a N)) by ring]
  refine mul_le_mul_of_nonneg_left (hle.trans ?_) hc
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **Beyond 6 the lab takes 1**: that is too much by at most `e^{−a²}/(√π a)`, which is `2·10⁻¹⁷` there. -/
theorem erf_far {a : ℝ} (ha : 0 < a) : 0 ≤ 1 - erf a ∧ 1 - erf a ≤ exp (-a ^ 2) / (√π * a) := by
  have hp : 0 < √π := sqrt_pos.2 pi_pos
  have ig : Integrable fun t : ℝ => exp (-t ^ 2) := by simpa using integrable_exp_neg_mul_sq (one_pos)
  have h0 : ∫ t in Ioi (0 : ℝ), exp (-t ^ 2) = √π / 2 := by simpa using integral_gaussian_Ioi 1
  have h1 : (∫ t in (0 : ℝ)..a, exp (-t ^ 2)) + ∫ t in Ioi a, exp (-t ^ 2) = √π / 2 := by
    rw [← h0, intervalIntegral.integral_interval_add_Ioi ig.integrableOn ig.integrableOn]
  have h2 : 0 ≤ ∫ t in Ioi a, exp (-t ^ 2) := setIntegral_nonneg measurableSet_Ioi fun t _ => (exp_pos _).le
  have hd : ∀ t ∈ Ici a, HasDerivAt (fun x => -(exp (-x ^ 2) / (2 * a))) (t / a * exp (-t ^ 2)) t := fun t _ => by
    have := (((hasDerivAt_pow 2 t).neg).exp.div_const (2 * a)).neg
    refine this.congr_deriv ?_
    simp; field_simp
  have hlim : Filter.Tendsto (fun x : ℝ => -(exp (-x ^ 2) / (2 * a))) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun x : ℝ => exp (-x ^ 2)) Filter.atTop (nhds 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_pow_atTop two_ne_zero)
    simpa using (this.div_const (2 * a)).neg
  have hnn : ∀ t ∈ Ioi a, 0 ≤ t / a * exp (-t ^ 2) := fun t ht => by have := ha.trans ht; positivity
  have i2 := integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim
  have h3 := integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim
  have h4 : ∫ t in Ioi a, exp (-t ^ 2) ≤ ∫ t in Ioi a, t / a * exp (-t ^ 2) :=
    setIntegral_mono_on ig.integrableOn i2 measurableSet_Ioi fun t ht => le_mul_of_one_le_left (exp_pos _).le ((one_le_div ha).2 (le_of_lt ht))
  have e : 1 - erf a = 2 / √π * ∫ t in Ioi a, exp (-t ^ 2) := by
    rw [erf, eq_sub_of_add_eq h1]; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  calc 2 / √π * ∫ t in Ioi a, exp (-t ^ 2) ≤ 2 / √π * (exp (-a ^ 2) / (2 * a)) := by
        refine mul_le_mul_of_nonneg_left (h4.trans_eq ?_) (by positivity)
        rw [h3]; ring
    _ = _ := by field_simp

end QMKitChecks.Collapse
