/-
The polylogarithms `Li₂`, `Li₃` and `Li₄` of QMKit's `condensate`: the series away from 1 and the expansion near it.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.NumberTheory.ZetaValues

/-!
# `_li` of `condensate.py`

`Li_s(z) = Σ zᵏ/kˢ` over `k = 1, 2, …`. The code adds it up as it stands for `z < 0.5`, and from there on takes a power series in `u = ln z` with a term `u ln(−u)`
besides.

* `loop_error` : below 0.5 the loop stops when what it has left out is less than `2·10⁻¹⁸ z`.
* `li_two_near`, `li_three_near` : from 0.5 to 1 the expansions of the code are within `10⁻¹⁵` and `2·10⁻¹⁵` of `Li₂` and `Li₃`. So the coefficients of the code are
right, all of them.
* `li_four_near` : and the third table within `2·10⁻¹⁵` of `Li₄`, which `fermi` needs.
* `li_mono` : `Li_s` increases with `z`, and `li_cont` : it has no jump up to `z = 1`. `Trap.lean` needs that for `fugacity`.

`ζ(2)` is `π²/6` in the code and here. `ζ(3)` stands for the sum itself here, and that `1.2020569031595942` is that sum to rounding is not proved.
-/

namespace QMKitChecks.Polylog

open Real Finset Filter Topology

/-- `Li_s(z)`, as a sum from the first term on. -/
noncomputable def li (s : ℕ) (z : ℝ) : ℝ := ∑' k : ℕ, z ^ (k + 1) / ((k : ℝ) + 1) ^ s

lemma summable_li {s : ℕ} (hs : 2 ≤ s) {z : ℝ} (hz : |z| ≤ 1) : Summable fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) ^ s := by
  have h1 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ s := by
    have := (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ s) 1).2 (Real.summable_one_div_nat_pow.2 (by omega))
    simpa using this
  refine Summable.of_norm_bounded h1 fun k => ?_
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ s)]
  gcongr
  exact pow_le_one₀ (abs_nonneg z) hz

lemma summable_li' (s : ℕ) {z : ℝ} (hz : |z| < 1) : Summable fun k : ℕ => z ^ (k + 1) / ((k : ℝ) + 1) ^ s := by
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg z) hz).mul_left |z|) fun k => ?_
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ s), pow_succ, mul_comm]
  exact div_le_self (by positivity) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]))

/-! ### The loop below 0.5 -/

/-- The loop: `power` is `zᵏ`, and it stops when that is `10⁻¹⁸ z` or less, or at 80 terms. The first argument only says for how many rounds to go on, and 80 are
enough. -/
noncomputable def loop (s : ℕ) (z : ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, out, _ => out
  | n + 1, out, k => if 1 / 10 ^ 18 * z < z ^ k ∧ k < 80 then loop s z n (out + z ^ k / (k : ℝ) ^ s) (k + 1) else out

private lemma loop_ends (s : ℕ) (z : ℝ) : ∀ (n k : ℕ), 1 ≤ k → 81 ≤ n + k → ∃ K, k ≤ K ∧ (z ^ K ≤ 1 / 10 ^ 18 * z ∨ 80 ≤ K) ∧
    loop s z n (∑ j ∈ range (k - 1), z ^ (j + 1) / ((j : ℝ) + 1) ^ s) k = ∑ j ∈ range (K - 1), z ^ (j + 1) / ((j : ℝ) + 1) ^ s := by
  intro n
  induction n with
  | zero => intro k hk h; exact ⟨k, le_rfl, Or.inr (by omega), rfl⟩
  | succ n ih =>
    intro k hk h
    by_cases hc : 1 / 10 ^ 18 * z < z ^ k ∧ k < 80
    · obtain ⟨K, h1, h2, h3⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨K, by omega, h2, ?_⟩
      rw [loop, ite_eq_left hc, ← h3]
      congr 1
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Finset.sum_range_succ]; push_cast; rfl
    · refine ⟨k, le_rfl, ?_, by rw [loop, ite_eq_right hc]⟩
      rw [not_and_or, not_lt, not_lt] at hc; exact hc

/-- **The loop leaves out less than `2·10⁻¹⁸ z`.** -/
theorem loop_error {s : ℕ} {z : ℝ} (h0 : 0 < z) (h1 : z < 1 / 2) : |li s z - loop s z 80 0 1| ≤ 2 / 10 ^ 18 * z := by
  obtain ⟨K, hK, hend, hl⟩ := loop_ends s z 80 1 le_rfl (by norm_num)
  rw [Nat.sub_self, Finset.sum_range_zero] at hl
  have hS := summable_li' s (z := z) (by rw [abs_of_pos h0]; linarith)
  have hsplit := hS.sum_add_tsum_nat_add (K - 1)
  have hg := (summable_geometric_of_lt_one h0.le (by linarith : z < 1))
  have ht0 : 0 ≤ ∑' k : ℕ, z ^ (k + (K - 1) + 1) / (((k + (K - 1) : ℕ) : ℝ) + 1) ^ s := tsum_nonneg fun k => by positivity
  have ht : ∑' k : ℕ, z ^ (k + (K - 1) + 1) / (((k + (K - 1) : ℕ) : ℝ) + 1) ^ s ≤ z ^ K * (1 - z)⁻¹ := by
    rw [← tsum_geometric_of_lt_one h0.le (by linarith), ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff (K - 1)).2 hS) (hg.mul_left _)
    rw [show k + (K - 1) + 1 = K + k by omega, pow_add]
    exact div_le_self (by positivity) (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (k + (K - 1))]))
  have hzK : z ^ K ≤ 1 / 10 ^ 18 * z := by
    rcases hend with h | h
    · exact h
    · calc z ^ K = z ^ (K - 1) * z := by rw [← pow_succ]; congr 1; omega
        _ ≤ (1 / 2) ^ 79 * z := by
          gcongr
          calc z ^ (K - 1) ≤ (1 / 2) ^ (K - 1) := by gcongr
            _ ≤ (1 / 2) ^ 79 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ ≤ _ := by gcongr; norm_num
  have hinv : (1 - z)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hli : li s z - loop s z 80 0 1 = ∑' k : ℕ, z ^ (k + (K - 1) + 1) / (((k + (K - 1) : ℕ) : ℝ) + 1) ^ s := by
    rw [hl, li, ← hsplit]; ring
  rw [hli, abs_of_nonneg ht0]
  calc _ ≤ z ^ K * (1 - z)⁻¹ := ht
    _ ≤ (1 / 10 ^ 18 * z) * 2 := by gcongr; · exact inv_nonneg.2 (by linarith)
    _ = _ := by ring

/-! ### As functions of `z` and of `u = ln z` -/

theorem li_mono {s : ℕ} (hs : 2 ≤ s) {y z : ℝ} (h0 : 0 ≤ y) (h : y < z) (h1 : z ≤ 1) : li s y < li s z := by
  have hy : |y| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
  have hz : |z| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; exact h1
  refine (summable_li hs hy).tsum_lt_tsum (i := 0) (fun k => ?_) ?_ (summable_li hs hz)
  · gcongr
  · simpa using h

theorem li_cont {s : ℕ} (hs : 2 ≤ s) : ContinuousOn (li s) (Set.Icc 0 1) := by
  have h1 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ s := by simpa using summable_li hs (z := 1) (by norm_num)
  refine continuousOn_tsum (fun k => by fun_prop) h1 fun k z hz => ?_
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz.1, abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ s)]
  gcongr
  exact pow_le_one₀ hz.1 hz.2

lemma li_two_one : li 2 1 = π ^ 2 / 6 := by
  have h := hasSum_zeta_two
  have h2 := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h2
  rw [li, ← h2.tsum_eq]
  exact tsum_congr fun k => by push_cast; rw [one_pow]

/-- The slope over `u` is the polylogarithm of the order below. -/
lemma li_deriv (s : ℕ) {u : ℝ} (hu : u < 0) : HasDerivAt (fun u => li (s + 1) (exp u)) (li s (exp u)) u := by
  have hu2 : u ∈ Set.Iio (u / 2) := by simp only [Set.mem_Iio]; linarith
  have hr : |exp (u / 2)| < 1 := by rw [abs_of_pos (exp_pos _), exp_lt_one_iff]; linarith
  refine hasDerivAt_tsum_of_isPreconnected (summable_li' s hr) isOpen_Iio isPreconnected_Iio (g := fun (k : ℕ) u => exp u ^ (k + 1) / ((k : ℝ) + 1) ^ (s + 1))
    (g' := fun (k : ℕ) u => exp u ^ (k + 1) / ((k : ℝ) + 1) ^ s) (fun k v _ => ?_) (fun k v hv => ?_) hu2 (summable_li' (s + 1) ?_) hu2
  · refine (((hasDerivAt_exp v).fun_pow (k + 1)).div_const _).congr_deriv ?_
    have : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast; simp only [pow_succ]; field_simp
  · rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < ((k : ℝ) + 1) ^ s)]
    gcongr; exact hv.le
  · rw [abs_of_pos (exp_pos _), exp_lt_one_iff]; exact hu

lemma li_one {u : ℝ} (hu : u < 0) : li 1 (exp u) = -log (1 - exp u) := by
  have h := hasSum_pow_div_log_of_abs_lt_one (x := exp u) (by rw [abs_of_pos (exp_pos _), exp_lt_one_iff]; exact hu)
  rw [← h.tsum_eq, li]; simp

/-- Up to `z = 1` nothing jumps. -/
lemma li_to_one {s : ℕ} (hs : 2 ≤ s) : Tendsto (fun u => li s (exp u)) (𝓝[<] 0) (𝓝 (li s 1)) := by
  have h1 := li_cont hs 1 (Set.right_mem_Icc.2 zero_le_one)
  refine h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto exp (𝓝 0) (𝓝 (exp 0)) := continuous_exp.tendsto 0
    rw [exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact ⟨(exp_pos u).le, (exp_lt_one_iff.2 hu).le⟩

/-- What is 0 at 0 and has a slope of `C|u|ⁿ` at most is no larger than `C|u|ⁿ⁺¹/(n + 1)`. -/
private lemma from_zero {f f' : ℝ → ℝ} {C a : ℝ} {n : ℕ} (hd : ∀ v, a ≤ v → v < 0 → HasDerivAt f (f' v) v) (hb : ∀ v, a ≤ v → v < 0 → |f' v| ≤ C * (-v) ^ n)
    (h0 : Tendsto f (𝓝[<] 0) (𝓝 0)) {u : ℝ} (ha : a ≤ u) (hu : u < 0) : |f u| ≤ C * (-u) ^ (n + 1) / (n + 1) := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hB : ∀ v : ℝ, HasDerivAt (fun v : ℝ => C * (-v) ^ (n + 1) / (n + 1)) (-(C * (-v) ^ n)) v := fun v => by
    refine ((((hasDerivAt_id v).fun_neg.fun_pow (n + 1)).const_mul C).div_const ((n : ℝ) + 1)).congr_deriv ?_
    simp only [id, Nat.add_sub_cancel]; push_cast; field_simp
  have hB0 : Tendsto (fun v : ℝ => C * (-v) ^ (n + 1) / (n + 1)) (𝓝[<] 0) (𝓝 0) := by
    have : Tendsto (fun v : ℝ => C * (-v) ^ (n + 1) / (n + 1)) (𝓝 0) (𝓝 (C * (-0) ^ (n + 1) / (n + 1))) := Continuous.tendsto (by fun_prop) 0
    simp only [neg_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have key : ∀ (g g' : ℝ → ℝ), (∀ v, a ≤ v → v < 0 → HasDerivAt g (g' v) v) → (∀ v, a ≤ v → v < 0 → 0 ≤ g' v) → Tendsto g (𝓝[<] 0) (𝓝 0) → g u ≤ 0 := by
    intro g g' hg hg' hg0
    have hm : MonotoneOn g (Set.Ico u 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico u 0) (fun v hv => (hg v (ha.trans hv.1) hv.2).continuousAt.continuousWithinAt) (fun v hv => ?_) fun v hv => ?_
      all_goals rw [interior_Ico] at hv
      · exact (hg v (ha.trans hv.1.le) hv.2).differentiableAt.differentiableWithinAt
      · rw [(hg v (ha.trans hv.1.le) hv.2).deriv]; exact hg' v (ha.trans hv.1.le) hv.2
    refine ge_of_tendsto hg0 ?_
    filter_upwards [Ioo_mem_nhdsLT hu] with v hv
    exact hm ⟨le_rfl, hu⟩ ⟨hv.1.le, hv.2⟩ hv.1.le
  rw [abs_le]
  constructor
  · have := key (fun v => -f v - C * (-v) ^ (n + 1) / (n + 1)) (fun v => -f' v + C * (-v) ^ n)
      (fun v h1 h2 => ((hd v h1 h2).fun_neg.fun_sub (hB v)).congr_deriv (by ring))
      (fun v h1 h2 => by linarith [(abs_le.1 (hb v h1 h2)).2]) (by simpa using h0.neg.sub hB0)
    linarith
  · have := key (fun v => f v - C * (-v) ^ (n + 1) / (n + 1)) (fun v => f' v + C * (-v) ^ n) (fun v h1 h2 => ((hd v h1 h2).fun_sub (hB v)).congr_deriv (by ring))
      (fun v h1 h2 => by linarith [(abs_le.1 (hb v h1 h2)).1]) (by simpa using h0.sub hB0)
    linarith

/-! ### Near 1 -/

/-- `_LI2` and `_LI3`. -/
noncomputable def series2 (u : ℝ) : ℝ :=
  -1 / 4 * u ^ 2 + -1 / 72 * u ^ 3 + 1 / 14400 * u ^ 5 + -1 / 1270080 * u ^ 7 + 1 / 87091200 * u ^ 9 + -1 / 5269017600 * u ^ 11 + 691 / 32760 / 6227020800 * u ^ 13
noncomputable def series3 (u : ℝ) : ℝ :=
  -1 / 12 * u ^ 3 + -1 / 288 * u ^ 4 + 1 / 86400 * u ^ 6 + -1 / 10160640 * u ^ 8 + 1 / 870912000 * u ^ 10 + -1 / 63228211200 * u ^ 12

/-- What `_li` returns for `z ≥ 0.5`, with `u = ln z`. -/
noncomputable def near2 (u : ℝ) : ℝ := π ^ 2 / 6 + u * (1 - log (-u)) + series2 u
noncomputable def near3 (u : ℝ) : ℝ := li 3 1 + π ^ 2 / 6 * u + u * u / 2 * (3 / 2 - log (-u)) + series3 u

private lemma horner {u a b B r : ℝ} (hu : |u| ≤ r) (hb : |b| ≤ B) : |a + u * b| ≤ |a| + r * B := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have : |u| * |b| ≤ r * B := mul_le_mul hu hb (abs_nonneg _) ((abs_nonneg _).trans hu)
  linarith

/-- The series of `1/u − 1/(1 − e^{−u})`, as far as the code takes it: the second slope of `series2`. -/
private noncomputable def bend2 (u : ℝ) : ℝ :=
  -1 / 2 + -1 / 12 * u + 1 / 720 * u ^ 3 + -1 / 30240 * u ^ 5 + 1 / 1209600 * u ^ 7 + -1 / 47900160 * u ^ 9 + 691 / 1307674368000 * u ^ 11

/-- What is left when that series is multiplied by the bottom, with the powers of `u` that all terms have taken out. -/
private noncomputable def left (u : ℝ) : ℝ :=
  1 / 74724249600 + u * (1 / 149448499200 + u * (1189 / 627683696640000 + u * (1457 / 3766102179840000 + u * (97 / 1520925880320000 + u * (2773 / 316352583106560000
    + u * (97 / 93211028951040000 + u * (11477 / 104396352425164800000 + u * (61 / 5799797356953600000 + u * (2263 / 2505512458203955200000 + u * (17 / 246755014823116800000
    + u * (2309 / 456003267393119846400000 + u * (691 / 1710012252724199424000000 + u * (691 / 27360196043587190784000000)))))))))))))

private lemma left_small {u : ℝ} (hu : |u| ≤ 7 / 10) : |left u| ≤ 192 / 10 ^ 13 := by
  have b13 : |(691 / 27360196043587190784000000 : ℝ)| ≤ 1 / 10 ^ 20 := by norm_num [abs_of_pos]
  have h := horner (a := (1 / 74724249600 : ℝ)) hu (horner (a := (1 / 149448499200 : ℝ)) hu (horner (a := (1189 / 627683696640000 : ℝ)) hu (horner (a := (1457 / 3766102179840000 : ℝ)) hu
    (horner (a := (97 / 1520925880320000 : ℝ)) hu (horner (a := (2773 / 316352583106560000 : ℝ)) hu (horner (a := (97 / 93211028951040000 : ℝ)) hu (horner (a := (11477 / 104396352425164800000 : ℝ)) hu
    (horner (a := (61 / 5799797356953600000 : ℝ)) hu (horner (a := (2263 / 2505512458203955200000 : ℝ)) hu (horner (a := (17 / 246755014823116800000 : ℝ)) hu
    (horner (a := (2309 / 456003267393119846400000 : ℝ)) hu (horner (a := (691 / 1710012252724199424000000 : ℝ)) hu b13))))))))))))
  refine h.trans ?_
  norm_num [abs_of_pos]

private lemma bend2_small {u : ℝ} (hu : |u| ≤ 7 / 10) : |bend2 u| ≤ 6 / 10 := by
  have b : |(691 / 1307674368000 : ℝ)| ≤ 1 / 10 ^ 9 := by norm_num [abs_of_pos]
  have h := horner (a := (-1 / 2 : ℝ)) hu (horner (a := (-1 / 12 : ℝ)) hu (horner (a := (0 : ℝ)) hu (horner (a := (1 / 720 : ℝ)) hu (horner (a := (0 : ℝ)) hu (horner (a := (-1 / 30240 : ℝ)) hu
    (horner (a := (0 : ℝ)) hu (horner (a := (1 / 1209600 : ℝ)) hu (horner (a := (0 : ℝ)) hu (horner (a := (-1 / 47900160 : ℝ)) hu (horner (a := (0 : ℝ)) hu b))))))))))
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · unfold bend2; congr 1; ring
  · norm_num [abs_of_pos, abs_of_neg]

private lemma exp_powers {u : ℝ} (h1 : -(7 / 10) ≤ u) (h2 : u < 0) : ∃ r, |r| ≤ (-u) ^ 17 * (18 / (355687428096000 * 17))
    ∧ exp u = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
    + u ^ 5 / 120 + u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880 + u ^ 10 / 3628800 + u ^ 11 / 39916800 + u ^ 12 / 479001600 + u ^ 13 / 6227020800
    + u ^ 14 / 87178291200 + u ^ 15 / 1307674368000 + u ^ 16 / 20922789888000 + r := by
  have hu1 : |u| ≤ 1 := by rw [abs_of_neg h2]; linarith
  have h := exp_bound hu1 (n := 17) (by norm_num)
  refine ⟨exp u - ∑ m ∈ range 17, u ^ m / m.factorial, ?_, ?_⟩
  · rw [abs_of_neg h2] at h
    refine h.trans (le_of_eq ?_)
    norm_num [Nat.factorial]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring

private lemma bottom {u : ℝ} (h1 : -(7 / 10) ≤ u) (h2 : u < 0) : 54 / 100 * (-u) ≤ 1 - exp u := by
  have hu1 : |u| ≤ 1 := by rw [abs_of_neg h2]; linarith
  have h := exp_bound hu1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have h3 := (abs_le.1 h).2
  rw [abs_of_neg h2] at h3
  nlinarith [mul_nonneg (neg_nonneg.2 h2.le) (show 0 ≤ u + 7 / 10 by linarith), mul_nonneg (mul_nonneg (neg_nonneg.2 h2.le) (neg_nonneg.2 h2.le))
      (show 0 ≤ u + 7 / 10 by linarith)]

private lemma product_eq {u E r : ℝ} (hE : E = 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24
    + u ^ 5 / 120 + u ^ 6 / 720 + u ^ 7 / 5040 + u ^ 8 / 40320 + u ^ 9 / 362880 + u ^ 10 / 3628800 + u ^ 11 / 39916800 + u ^ 12 / 479001600 + u ^ 13 / 6227020800
    + u ^ 14 / 87178291200 + u ^ 15 / 1307674368000 + u ^ 16 / 20922789888000 + r) :
    u * E + (1 - E) * (1 - u * bend2 u) = u ^ 15 * left u + r * (u - (1 - u * bend2 u)) := by rw [hE]; unfold bend2 left; ring

private lemma curve_small {u : ℝ} (h1 : -(7 / 10) ≤ u) (h2 : u < 0) : |exp u / (1 - exp u) + 1 / u - bend2 u| ≤ 4 / 10 ^ 11 * (-u) ^ 13 := by
  have hu : |u| ≤ 7 / 10 := by rw [abs_of_neg h2]; linarith
  have hE1 : exp u < 1 := exp_lt_one_iff.2 h2
  have hbot := bottom h1 h2
  have hSb := left_small hu
  have hqb := bend2_small hu
  obtain ⟨r, hr, hEr⟩ := exp_powers h1 h2
  have key := product_eq hEr
  generalize left u = S at key hSb
  generalize bend2 u = q at *
  clear hEr
  generalize exp u = E at *
  have hfac : |u - (1 - u * q)| ≤ 3 := by
    have : |u * q| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg u, abs_nonneg q]
    have p := abs_le.1 hu; have p' := abs_le.1 this
    rw [abs_le]; constructor <;> linarith
  have p15 : 0 ≤ (-u) ^ 15 := pow_nonneg (by linarith) _
  have p13 : 0 ≤ (-u) ^ 13 := pow_nonneg (by linarith) _
  have htop : |u * E + (1 - E) * (1 - u * q)| ≤ 193 / 10 ^ 13 * (-u) ^ 15 := by
    rw [key]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_neg h2]
    have p17 : (-u) ^ 17 ≤ (-u) ^ 15 := pow_le_pow_of_le_one (by linarith) (by linarith) (by norm_num)
    have e1 : (-u) ^ 15 * |S| ≤ (-u) ^ 15 * (192 / 10 ^ 13) := by gcongr
    have e2 : |r| * |u - (1 - u * q)| ≤ (-u) ^ 15 * (18 / (355687428096000 * 17)) * 3 := by
      refine mul_le_mul (hr.trans ?_) hfac (abs_nonneg _) (by positivity)
      gcongr
    refine (add_le_add e1 e2).trans ?_
    linarith
  have hne : u * (1 - E) ≠ 0 := mul_ne_zero h2.ne (by linarith)
  have hform : E / (1 - E) + 1 / u - q = (u * E + (1 - E) * (1 - u * q)) / (u * (1 - E)) := by
    have : 1 - E ≠ 0 := by linarith
    have := h2.ne
    field_simp; ring
  rw [hform, abs_div, div_le_iff₀ (abs_pos.2 hne), abs_mul, abs_of_neg h2, abs_of_pos (by linarith : 0 < 1 - E)]
  refine htop.trans ?_
  have e : (-u) ^ 15 = (-u) ^ 13 * ((-u) * (-u)) := by ring
  rw [e]
  have h3 : (-u) * (54 / 100 * (-u)) ≤ (-u) * (1 - E) := mul_le_mul_of_nonneg_left hbot (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 p13
  have h5 := mul_nonneg p13 (mul_self_nonneg (-u))
  generalize (-u) ^ 13 = P at *
  generalize hw : (-u) * (1 - E) = w at *
  have h6 : P * (-u * (54 / 100 * -u)) = 54 / 100 * (P * (-u * -u)) := by ring
  rw [h6] at h4
  have h7 : 4 / 10 ^ 11 * P * w = 4 / 10 ^ 11 * (P * w) := by ring
  rw [h7]
  linarith

/-- The first slope: `ln((1 − e^u)/(−u))` tends to 0 at `u = 0`. -/
private lemma slope_zero : Tendsto (fun u => -log (1 - exp u) + log (-u)) (𝓝[<] 0) (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => (exp u - 1) / u) (𝓝[<] 0) (𝓝 1) := by
    have h := (hasDerivAt_exp 0).tendsto_slope
    rw [exp_zero] at h
    refine (h.mono_left (nhdsWithin_mono 0 fun u hu => (ne_of_lt hu))).congr fun u => ?_
    rw [slope_def_field, exp_zero, sub_zero]
  have h2 := (continuousAt_log one_ne_zero).tendsto.comp h1
  rw [log_one] at h2
  have h3 := h2.neg
  rw [neg_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : u < 0 := hu
  have hE : exp u < 1 := exp_lt_one_iff.2 hu'
  rw [Function.comp_apply, show (exp u - 1) / u = (1 - exp u) / (-u) by rw [div_neg, ← neg_div, neg_sub], log_div (by linarith) (by linarith)]; ring

private lemma u_log : Tendsto (fun u : ℝ => u * log (-u)) (𝓝[<] 0) (𝓝 0) := by
  have h : Tendsto (fun u : ℝ => u * log u) (𝓝 0) (𝓝 (0 * log 0)) := continuous_mul_log.tendsto 0
  rw [zero_mul] at h
  simp only [log_neg_eq_log]
  exact h.mono_left nhdsWithin_le_nhds

private lemma two_error {u : ℝ} (h1 : -(7 / 10) ≤ u) (h2 : u < 0) : |li 2 (exp u) - near2 u| ≤ 4 / 10 ^ 11 / 14 * (-u) ^ 15 / 15 := by
  have hlog : ∀ v : ℝ, v < 0 → HasDerivAt (fun v => log (-v)) (1 / v) v := fun v hv => by
    simp only [log_neg_eq_log]; simpa using hasDerivAt_log hv.ne
  let p : ℝ → ℝ := fun v => -1 / 2 * v + -1 / 24 * v ^ 2 + 1 / 2880 * v ^ 4 + -1 / 181440 * v ^ 6 + 1 / 9676800 * v ^ 8 + -1 / 479001600 * v ^ 10 + 691 / 32760 / 479001600 * v ^ 12
  have hp : ∀ v, HasDerivAt series2 (p v) v := fun v => by
    have h := fun n : ℕ => hasDerivAt_pow n v
    have := (((((((h 2).const_mul (-1 / 4)).fun_add ((h 3).const_mul (-1 / 72))).fun_add ((h 5).const_mul (1 / 14400))).fun_add ((h 7).const_mul (-1 / 1270080))).fun_add
      ((h 9).const_mul (1 / 87091200))).fun_add ((h 11).const_mul (-1 / 5269017600))).fun_add ((h 13).const_mul (691 / 32760 / 6227020800))
    refine this.congr_deriv ?_
    simp only [p]; norm_num; ring
  have hg : ∀ v, -(7 / 10) ≤ v → v < 0 → |-log (1 - exp v) + log (-v) - p v| ≤ 4 / 10 ^ 11 * (-v) ^ (13 + 1) / ((13 : ℕ) + 1) := by
    intro v h3 h4
    refine from_zero (f := fun v => -log (1 - exp v) + log (-v) - p v) (f' := fun v => exp v / (1 - exp v) + 1 / v - bend2 v) (a := -(7 / 10))
      (fun w _ hw => ?_) (fun w h5 h6 => curve_small h5 h6) ?_ h3 h4
    · have hE : 1 - exp w ≠ 0 := by linarith [exp_lt_one_iff.2 hw]
      have d1 := (((hasDerivAt_exp w).const_sub 1).log hE).fun_neg
      have h := fun n : ℕ => hasDerivAt_pow n w
      have d2 : HasDerivAt p (bend2 w) w := by
        have := (((((((hasDerivAt_id w).const_mul (-1 / 2)).fun_add ((h 2).const_mul (-1 / 24))).fun_add ((h 4).const_mul (1 / 2880))).fun_add ((h 6).const_mul (-1 / 181440))).fun_add
          ((h 8).const_mul (1 / 9676800))).fun_add ((h 10).const_mul (-1 / 479001600))).fun_add ((h 12).const_mul (691 / 32760 / 479001600))
        refine this.congr_deriv ?_
        unfold bend2; norm_num; ring
      refine ((d1.fun_add (hlog w hw)).fun_sub d2).congr_deriv ?_
      rw [neg_div, neg_neg]
    · have hp0 : Tendsto p (𝓝[<] 0) (𝓝 0) := by
        have : Tendsto p (𝓝 0) (𝓝 (p 0)) := Continuous.tendsto (by simp only [p]; fun_prop) 0
        rw [show p 0 = 0 by simp only [p]; norm_num] at this
        exact this.mono_left nhdsWithin_le_nhds
      simpa using slope_zero.sub hp0
  have := from_zero (f := fun v => li 2 (exp v) - near2 v) (f' := fun v => -log (1 - exp v) + log (-v) - p v) (a := -(7 / 10)) (C := 4 / 10 ^ 11 / 14) (n := 14)
      (fun w _ hw => ?_)
    (fun w h5 h6 => (hg w h5 h6).trans (le_of_eq (by norm_num; ring))) ?_ h1 h2
  · refine this.trans (le_of_eq (by norm_num))
  · have d1 := li_deriv 1 hw
    rw [li_one hw] at d1
    have d2 := ((hasDerivAt_id w).fun_mul ((hlog w hw).const_sub 1)).const_add (π ^ 2 / 6)
    refine (d1.fun_sub (d2.fun_add (hp w))).congr_deriv ?_
    have := hw.ne
    simp only [id]; field_simp; ring
  · have h3 := li_to_one (s := 2) le_rfl
    rw [li_two_one] at h3
    have hs : Tendsto series2 (𝓝[<] 0) (𝓝 0) := by
      have : Tendsto series2 (𝓝 0) (𝓝 (series2 0)) := Continuous.tendsto (by unfold series2; fun_prop) 0
      simp only [series2] at this; norm_num at this
      exact this.mono_left nhdsWithin_le_nhds
    have hu : Tendsto (fun u : ℝ => u) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto near2 (𝓝[<] 0) (𝓝 (π ^ 2 / 6)) := by
      have := ((hu.sub u_log).const_add (π ^ 2 / 6)).add hs
      simp only [sub_self, add_zero] at this
      exact this.congr fun u => by unfold near2; ring
    simpa using h3.sub h4

private lemma log_ge {z : ℝ} (h : 1 / 2 ≤ z) : -(7 / 10) ≤ log z := by
  have h1 := log_le_log (by norm_num) h
  rw [one_div, log_inv] at h1
  linarith [log_two_lt_d9]

/-- **From 0.5 to 1 the code is within `10⁻¹⁵` of `Li₂`.** At `z = 1`, where `u = 0`, it returns `π²/6`, which is `li_two_one`. -/
theorem li_two_near {z : ℝ} (h1 : 1 / 2 ≤ z) (h2 : z < 1) : |li 2 z - near2 (log z)| ≤ 1 / 10 ^ 15 := by
  have hz : 0 < z := by linarith
  have hu := log_neg hz h2
  have ha := log_ge h1
  have h := two_error ha hu
  rw [exp_log hz] at h
  have hp : (-log z) ^ 15 ≤ (7 / 10) ^ 15 := pow_le_pow_left₀ (by linarith) (by linarith) _
  refine h.trans ?_
  calc 4 / 10 ^ 11 / 14 * (-log z) ^ 15 / 15 ≤ 4 / 10 ^ 11 / 14 * (7 / 10) ^ 15 / 15 := by gcongr
    _ ≤ _ := by norm_num

/-- **And within `2·10⁻¹⁵` of `Li₃`**, but for the last digits of `ζ(3)`. -/
theorem li_three_near {z : ℝ} (h1 : 1 / 2 ≤ z) (h2 : z < 1) : |li 3 z - near3 (log z)| ≤ 2 / 10 ^ 15 := by
  have hz : 0 < z := by linarith
  have hu := log_neg hz h2
  have ha := log_ge h1
  have hlog : ∀ v : ℝ, v < 0 → HasDerivAt (fun v => log (-v)) (1 / v) v := fun v hv => by
    simp only [log_neg_eq_log]; simpa using hasDerivAt_log hv.ne
  have := from_zero (f := fun v => li 3 (exp v) - near3 v) (f' := fun v => li 2 (exp v) - near2 v + 691 / 32760 / 6227020800 * v ^ 13) (a := -(7 / 10))
      (C := 36 / 10 ^ 13) (n := 13)
    (fun w _ hw => ?_) (fun w h5 h6 => ?_) ?_ ha hu
  · rw [exp_log hz] at this
    have hp : (-log z) ^ (13 + 1) ≤ (7 / 10) ^ (13 + 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
    refine this.trans ?_
    calc 36 / 10 ^ 13 * (-log z) ^ (13 + 1) / ((13 : ℕ) + 1) ≤ 36 / 10 ^ 13 * (7 / 10) ^ (13 + 1) / ((13 : ℕ) + 1) := by gcongr
      _ ≤ _ := by norm_num
  · have d1 := li_deriv 2 hw
    have h := fun n : ℕ => hasDerivAt_pow n w
    have d3 : HasDerivAt series3 (-1 / 4 * w ^ 2 + -1 / 72 * w ^ 3 + 1 / 14400 * w ^ 5 + -1 / 1270080 * w ^ 7 + 1 / 87091200 * w ^ 9 + -1 / 5269017600 * w ^ 11) w := by
      have := ((((((h 3).const_mul (-1 / 12)).fun_add ((h 4).const_mul (-1 / 288))).fun_add ((h 6).const_mul (1 / 86400))).fun_add ((h 8).const_mul (-1 / 10160640))).fun_add
        ((h 10).const_mul (1 / 870912000))).fun_add ((h 12).const_mul (-1 / 63228211200))
      refine this.congr_deriv ?_
      norm_num; ring
    have d2 := ((((hasDerivAt_id w).const_mul (π ^ 2 / 6)).const_add (li 3 1)).fun_add ((((hasDerivAt_id w).fun_mul (hasDerivAt_id w)).div_const 2).fun_mul ((hlog w hw).const_sub (3 / 2)))).fun_add d3
    refine (d1.fun_sub d2).congr_deriv ?_
    have := hw.ne
    simp only [id, near2, series2]; field_simp; ring
  · refine (abs_add_le _ _).trans ?_
    have h3 := two_error h5 h6
    rw [abs_mul, abs_pow, abs_of_neg h6, abs_of_pos (by norm_num : (0 : ℝ) < 691 / 32760 / 6227020800)]
    have p13 : 0 ≤ (-w) ^ 13 := pow_nonneg (by linarith) _
    have p15 : (-w) ^ 15 ≤ (-w) ^ 13 := pow_le_pow_of_le_one (by linarith) (by linarith) (by norm_num)
    nlinarith
  · have h3 := li_to_one (s := 3) (by norm_num)
    have hs : Tendsto series3 (𝓝[<] 0) (𝓝 0) := by
      have : Tendsto series3 (𝓝 0) (𝓝 (series3 0)) := Continuous.tendsto (by unfold series3; fun_prop) 0
      simp only [series3] at this; norm_num at this
      exact this.mono_left nhdsWithin_le_nhds
    have hu : Tendsto (fun u : ℝ => u) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto near3 (𝓝[<] 0) (𝓝 (li 3 1)) := by
      have := (((hu.const_mul (π ^ 2 / 6)).const_add (li 3 1)).add (((hu.mul hu).const_mul (3 / 4)).sub ((hu.mul u_log).div_const 2))).add hs
      simp only [mul_zero, add_zero, zero_div, sub_self] at this
      exact this.congr fun u => by unfold near3; ring
    simpa using h3.sub h4

/-- `_LI4`. -/
noncomputable def series4 (u : ℝ) : ℝ :=
  -1 / 48 * u ^ 4 + -1 / 1440 * u ^ 5 + 1 / 604800 * u ^ 7 + -1 / 91445760 * u ^ 9 + 1 / 9580032000 * u ^ 11 + -1 / 821966745600 * u ^ 13
/-- What `_li` returns of order 4 for `z ≥ 0.5`. -/
noncomputable def near4 (u : ℝ) : ℝ := li 4 1 + li 3 1 * u + π ^ 2 / 6 * u * u / 2 + u ^ 3 / 6 * (11 / 6 - log (-u)) + series4 u

/-- **And within `2·10⁻¹⁵` of `Li₄`**, but for the last digits of `ζ(3)` and `ζ(4)`. -/
theorem li_four_near {z : ℝ} (h1 : 1 / 2 ≤ z) (h2 : z < 1) : |li 4 z - near4 (log z)| ≤ 2 / 10 ^ 15 := by
  have hz : 0 < z := by linarith
  have hu := log_neg hz h2
  have ha := log_ge h1
  have hlog : ∀ v : ℝ, v < 0 → HasDerivAt (fun v => log (-v)) (1 / v) v := fun v hv => by
    simp only [log_neg_eq_log]; simpa using hasDerivAt_log hv.ne
  have := from_zero (f := fun v => li 4 (exp v) - near4 v) (f' := fun v => li 3 (exp v) - near3 v) (a := log z) (C := 2 / 10 ^ 15) (n := 0)
    (fun w _ hw => ?_) (fun w h5 h6 => ?_) ?_ le_rfl hu
  · rw [exp_log hz] at this
    refine this.trans ?_
    norm_num; linarith
  · have d1 := li_deriv 3 hw
    have h := fun n : ℕ => hasDerivAt_pow n w
    have d3 : HasDerivAt series4 (series3 w) w := by
      have := ((((((h 4).const_mul (-1 / 48)).fun_add ((h 5).const_mul (-1 / 1440))).fun_add ((h 7).const_mul (1 / 604800))).fun_add ((h 9).const_mul (-1 / 91445760))).fun_add
        ((h 11).const_mul (1 / 9580032000))).fun_add ((h 13).const_mul (-1 / 821966745600))
      refine this.congr_deriv ?_
      unfold series3; norm_num; ring
    have d2 := ((((((hasDerivAt_id w).const_mul (li 3 1)).const_add (li 4 1)).fun_add ((((hasDerivAt_id w).const_mul (π ^ 2 / 6)).fun_mul (hasDerivAt_id w)).div_const 2)).fun_add
      (((h 3).div_const 6).fun_mul ((hlog w hw).const_sub (11 / 6))))).fun_add d3
    refine (d1.fun_sub d2).congr_deriv ?_
    have := hw.ne
    simp only [id, near3]; field_simp; ring
  · have h3 := li_three_near (z := exp w) (h1.trans ((log_le_iff_le_exp hz).1 h5)) (exp_lt_one_iff.2 h6)
    rw [log_exp] at h3
    simpa using h3
  · have h3 := li_to_one (s := 4) (by norm_num)
    have hs : Tendsto series4 (𝓝[<] 0) (𝓝 0) := by
      have : Tendsto series4 (𝓝 0) (𝓝 (series4 0)) := Continuous.tendsto (by unfold series4; fun_prop) 0
      simp only [series4] at this; norm_num at this
      exact this.mono_left nhdsWithin_le_nhds
    have hu : Tendsto (fun u : ℝ => u) (𝓝[<] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto near4 (𝓝[<] 0) (𝓝 (li 4 1)) := by
      have := (((hu.const_mul (li 3 1)).const_add (li 4 1)).add (((hu.mul hu).const_mul (π ^ 2 / 12)).add (((hu.mul (hu.mul hu)).const_mul (11 / 36)).sub
        (((hu.mul hu).mul u_log).div_const 6)))).add hs
      simp only [mul_zero, add_zero, zero_div, sub_self] at this
      exact this.congr fun u => by unfold near4; ring
    simpa using h3.sub h4

end QMKitChecks.Polylog
