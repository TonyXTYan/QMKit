/-
The two series in `python/qmkit/zeno.py` and `js/qmkit.js` that keep the digits of a slow decay, and a decay that is watched.
-/
import QMKitChecks.Decay
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A decay that is watched, and how its logarithm is worked out

`watched` and `watched_rate` need the logarithm of a chance that is 1 to nearly all its digits. So the code works out the logarithm itself, from two sums that
each stop by a rule.

* `fraction_run`, `log_run` : wherever they stop, the loops of `_fraction` and `_log_tail` are off by at most half of the last term that they added. They stop
  once that is `1e-17` of the sum. So they give `(1 − e^{−x})/x − 1` and `log(1 + y) − y`.
* `log_survival_eq` : `_log_survival` is the logarithm of `survival`, on both of its ways.
* `watched_eq` : `watched(t, n)` is `survival(t/n)ⁿ`, and `watched_rate_eq` : what looks a time `τ` apart leave after `n` of them is `e^{−watched_rate(τ)·nτ}`.
* `watched_ge`, `watched_to_one` : `n` looks up to `t` leave at least `1 − (t/zeno_time)²/n`, and so watching all the time stops the decay.
-/

namespace QMKitChecks.Decay

open Complex Filter Topology Finset

/-! ### The two loops -/

/-- If each term is at most a third of the one before, a sum that stops is off by at most half of its last term. -/
theorem stop_early {u : ℕ → ℂ} {S : ℂ} (h : HasSum u S) (hu : ∀ n, ‖u (n + 1)‖ ≤ ‖u n‖ * (1 / 3)) (k : ℕ) : ‖∑ i ∈ range (k + 1), u i - S‖ ≤ ‖u k‖ / 2 := by
  have h1 : ∀ n, ‖u (k + 1 + n)‖ ≤ ‖u k‖ / 3 * (1 / 3) ^ n := by
    intro n
    induction n with
    | zero => simpa [div_eq_mul_inv] using hu k
    | succ n ih =>
      calc ‖u (k + 1 + (n + 1))‖ ≤ ‖u (k + 1 + n)‖ * (1 / 3) := hu _
        _ ≤ ‖u k‖ / 3 * (1 / 3) ^ n * (1 / 3) := by gcongr
        _ = _ := by rw [pow_succ]; ring
  have h2 : Tendsto (fun n => ∑ i ∈ range (k + 1 + n), u i) atTop (𝓝 S) := by
    have := (tendsto_add_atTop_iff_nat (k + 1)).2 h.tendsto_sum_nat
    simpa [add_comm] using this
  have h3 := dist_le_of_le_geometric_of_tendsto₀ (1 / 3) (‖u k‖ / 3) (by norm_num) (f := fun n => ∑ i ∈ range (k + 1 + n), u i) (fun n => by
    rw [dist_eq_norm, ← add_assoc, sum_range_succ, sub_add_cancel_left, norm_neg]; exact h1 n) h2
  rw [dist_eq_norm, add_zero] at h3
  refine h3.trans (le_of_eq ?_)
  ring

/-- The loop of `_fraction` for `|x| ≤ 1`, the pair `(term, total)` after `n` rounds: `k` starts from 2 and goes up before it is used. -/
noncomputable def fractionRun (x : ℂ) : ℕ → ℂ × ℂ
  | 0 => (-x / 2, -x / 2)
  | n + 1 => let term := (fractionRun x n).1 * (-x / (n + 3 : ℕ)); (term, (fractionRun x n).2 + term)

theorem fraction_term (x : ℂ) (n : ℕ) : (fractionRun x n).1 = (-x) ^ (n + 1) / (n + 2).factorial := by
  induction n with
  | zero => simp [fractionRun]
  | succ n ih =>
    simp only [fractionRun, ih]
    have h : ((n + 1 + 2).factorial : ℂ) = (n + 3 : ℕ) * (n + 2).factorial := by exact_mod_cast Nat.factorial_succ (n + 2)
    rw [h, pow_succ _ (n + 1), div_mul_div_comm, mul_comm ((n + 3 : ℕ) : ℂ)]

theorem fraction_total (x : ℂ) (n : ℕ) : (fractionRun x n).2 = ∑ i ∈ range (n + 1), (-x) ^ (i + 1) / (i + 2).factorial := by
  induction n with
  | zero => simp [fractionRun]
  | succ n ih => rw [sum_range_succ, ← ih, ← fraction_term]; rfl

/-- **The loop of `_fraction`** gives `(1 − e^{−x})/x − 1`, to half of the last term that it added, wherever it stops. -/
theorem fraction_run {x : ℂ} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖(fractionRun x n).2 - (fraction x - 1)‖ ≤ ‖(fractionRun x n).1‖ / 2 := by
  have hs : HasSum (fun i => (-x) ^ (i + 1) / (i + 2).factorial) (fraction x - 1) := by
    by_cases h0 : x = 0
    · subst h0; simp [fraction]
    · have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-x)
      rw [← Complex.exp_eq_exp_ℂ] at h
      have h1 := (hasSum_nat_add_iff' 2).2 h
      have h2 := h1.mul_left (-x)⁻¹
      have e : (-x)⁻¹ * (exp (-x) - ∑ i ∈ range 2, (-x) ^ i / (i.factorial : ℂ)) = fraction x - 1 := by
        rw [fraction, ite_eq_right h0]; simp [sum_range_succ]; field_simp; ring
      rw [e] at h2
      refine h2.congr_fun fun i => ?_
      rw [pow_succ' _ (i + 1), mul_div_assoc, inv_mul_cancel_left₀ (neg_ne_zero.2 h0)]
  rw [fraction_total, fraction_term]
  refine stop_early hs (fun i => ?_) n
  rw [← fraction_term, ← fraction_term]
  simp only [fractionRun]
  rw [norm_mul, norm_div, norm_neg, Complex.norm_natCast]
  have h3 : (3 : ℝ) ≤ (i + 3 : ℕ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one hx (by norm_num) h3) (norm_nonneg _)

/-- The loop of `_log_tail`, the three `(power, term, total)` after `n` rounds. -/
noncomputable def logRun (y : ℂ) : ℕ → ℂ × ℂ × ℂ
  | 0 => (-y * y, -y * y / 2, -y * y / 2)
  | n + 1 => let power := (logRun y n).1 * -y; (power, power / (n + 3 : ℕ), (logRun y n).2.2 + power / (n + 3 : ℕ))

theorem log_term (y : ℂ) (n : ℕ) : (logRun y n).1 = (-1) ^ (n + 3) * y ^ (n + 2) ∧ (logRun y n).2.1 = (-1) ^ (n + 3) * y ^ (n + 2) / (n + 2 : ℕ) := by
  have h : (logRun y n).1 = (-1) ^ (n + 3) * y ^ (n + 2) := by
    induction n with
    | zero => simp [logRun]; ring
    | succ n ih => simp only [logRun, ih]; ring
  refine ⟨h, ?_⟩
  cases n with
  | zero => simp [logRun]; ring
  | succ n => rw [← h]; rfl

theorem log_total (y : ℂ) (n : ℕ) : (logRun y n).2.2 = ∑ i ∈ range (n + 1), (-1) ^ (i + 3) * y ^ (i + 2) / (i + 2 : ℕ) := by
  induction n with
  | zero => simp [logRun]; ring
  | succ n ih => rw [sum_range_succ, ← ih, ← (log_term y (n + 1)).2]; rfl

/-- **The loop of `_log_tail`** gives `log(1 + y) − y` in the same way, for the `y` that it is used for. -/
theorem log_run {y : ℂ} (hy : ‖y‖ ≤ 0.3) (n : ℕ) : ‖(logRun y n).2.2 - (log (1 + y) - y)‖ ≤ ‖(logRun y n).2.1‖ / 2 := by
  have hs : HasSum (fun i : ℕ => (-1) ^ (i + 3) * y ^ (i + 2) / ((i + 2 : ℕ) : ℂ)) (log (1 + y) - y) := by
    have h := (hasSum_nat_add_iff' 2).2 (hasSum_taylorSeries_log (z := y) (by linarith))
    simpa [sum_range_succ] using h
  rw [log_total, (log_term y n).2]
  refine stop_early hs (fun i => ?_) n
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  rw [show i + 1 + 2 = i + 2 + 1 from rfl, pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
  have : ((i + 2 + 1 : ℕ) : ℝ)⁻¹ ≤ ((i + 2 : ℕ) : ℝ)⁻¹ := inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ _)
  gcongr
  linarith

/-! ### Watched -/

/-- `_log_survival(t)`, where it is not the logarithm of 0, with what its two sums stand for in their place. -/
noncomputable def logSurvival (μ d : ℂ) (pull t : ℝ) : ℝ :=
  let at_ := slow μ d pull * t
  let y := at_ * fraction (d * t)
  2 * (if 0.3 < max ‖at_‖ ‖y‖ then log (1 + y) - at_ else at_ * (fraction (d * t) - 1) + (log (1 + y) - y)).re

/-- `watched(t, n)`. Where `_log_survival` is `−∞`, `math.exp` of it is 0. -/
noncomputable def watched (μ d : ℂ) (pull t : ℝ) (n : ℕ) : ℝ :=
  if slow μ d pull * (t / n : ℝ) * fraction (d * (t / n : ℝ)) = -1 then 0 else Real.exp (n * logSurvival μ d pull (t / n))

/-- `watched_rate(interval)`. -/
noncomputable def watchedRate (μ d : ℂ) (pull interval : ℝ) : ℝ := -logSurvival μ d pull interval / interval

/-- **`_log_survival` is the logarithm of `survival`**, which is 0 only where the code asks for it. -/
theorem log_survival_eq (μ d : ℂ) (pull t : ℝ) :
    (slow μ d pull * t * fraction (d * t) = -1 ↔ survival μ d pull t = 0) ∧ (survival μ d pull t ≠ 0 → logSurvival μ d pull t =
      Real.log (survival μ d pull t)) := by
  have h0 : survival μ d pull t = 0 ↔ 1 + slow μ d pull * t * fraction (d * t) = 0 := by
    rw [survival, sq_eq_zero_iff, norm_eq_zero, amplitude, mul_eq_zero, or_iff_right (exp_ne_zero _)]
  refine ⟨by rw [h0, add_comm, add_eq_zero_iff_eq_neg], fun h => ?_⟩
  have h1 : 1 + slow μ d pull * t * fraction (d * t) ≠ 0 := fun e => h (h0.2 e)
  have h2 : logSurvival μ d pull t = 2 * (log (1 + slow μ d pull * t * fraction (d * t)) - slow μ d pull * t).re := by
    rw [logSurvival]; split
    · rfl
    · congr 2; ring
  rw [h2, survival, Real.log_pow, amplitude, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (exp_ne_zero _)) (norm_ne_zero_iff.2 h1), norm_exp, Real.log_exp,
    sub_re, log_re, neg_re]
  push_cast; ring

/-- **`watched(t, n)` is the chance to be found at each of `n` looks**, each of which starts the decay anew. -/
theorem watched_eq (μ d : ℂ) (pull t : ℝ) {n : ℕ} (hn : 0 < n) : watched μ d pull t n = survival μ d pull (t / n) ^ n := by
  obtain ⟨h1, h2⟩ := log_survival_eq μ d pull (t / n)
  rw [watched]
  split
  · rename_i h; rw [h1.1 h, zero_pow hn.ne']
  · rename_i h
    have h3 : survival μ d pull (t / n) ≠ 0 := fun e => h (h1.2 e)
    have h4 : 0 < survival μ d pull (t / n) := lt_of_le_of_ne (by rw [survival]; positivity) h3.symm
    rw [h2 h3, Real.exp_nat_mul, Real.exp_log h4]

/-- **Looks a time `τ` apart give a decay with the rate `watched_rate(τ)`.** -/
theorem watched_rate_eq (μ d : ℂ) {pull τ : ℝ} (hτ : 0 < τ) (h : survival μ d pull τ ≠ 0) (n : ℕ) :
    survival μ d pull τ ^ n = Real.exp (-watchedRate μ d pull τ * (n * τ)) := by
  have h4 : 0 < survival μ d pull τ := lt_of_le_of_ne (by rw [survival]; positivity) h.symm
  rw [watchedRate, (log_survival_eq μ d pull τ).2 h, show -(-Real.log (survival μ d pull τ) / τ) * (n * τ) = n * Real.log (survival μ d pull τ) by field_simp,
    Real.exp_nat_mul, Real.exp_log h4]

/-- **How little is left to decay**: `n` looks up to `t` leave at least `1 − (t/zeno_time)²/n`. -/
theorem watched_ge {μ d : ℂ} {rate width : ℝ} (hr : 0 < rate) (hw : 0 < width) (hμ : 0 ≤ μ.re) (hd : d ^ 2 = μ ^ 2 - 2 * (rate * width : ℝ)) {t : ℝ} (ht : 0 ≤
    t) {n : ℕ}
    (hn : 0 < n) : 1 - (t / zenoTime rate width) ^ 2 / n ≤ watched μ d (rate * width) t n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := survival_ge hr hw hμ hd (t := t / n) (by positivity)
  have h0 : 0 ≤ survival μ d (rate * width) (t / n) := sq_nonneg _
  have h2 := one_add_mul_le_pow (a := survival μ d (rate * width) (t / n) - 1) (by linarith) n
  rw [watched_eq _ _ _ _ hn]
  rw [add_sub_cancel] at h2
  have h3 := mul_le_mul_of_nonneg_left h1 hn'.le
  have e : (n : ℝ) * (t / n / zenoTime rate width) ^ 2 = (t / zenoTime rate width) ^ 2 / n := by field_simp
  nlinarith

/-- **Watched all the time, the atom does not decay.** -/
theorem watched_to_one {μ d : ℂ} {rate width : ℝ} (hr : 0 < rate) (hw : 0 < width) (hμ : 0 ≤ μ.re) (hd : d ^ 2 = μ ^ 2 - 2 * (rate *
    width : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => watched μ d (rate * width) t n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 - (t / zenoTime rate width) ^ 2 / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn using watched_ge hr hw hμ hd ht hn
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [watched_eq _ _ _ _ hn]
    exact pow_le_one₀ (by rw [survival]; positivity) (survival_le (by positivity) hμ hd (by positivity))

end QMKitChecks.Decay
