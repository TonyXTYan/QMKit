/-
The laser amplifier, `demos/parts/amplify.js`: what a pulse of a few photons grows to and how much that scatters, why no amplifier is without noise, and what a strong pulse finds.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# An amplifier, photon by photon

With `n` photons in one mode, lifted atoms add one at the rate `a (n + 1)` and greedy ones take one at the rate `b n`. `turns a b f n` is how fast the mean of `f` changes.

* `turns_one`, `turns_mean`, `turns_square` : for `1`, `n` and `n²`, which gives the two equations of the guide.
* `mean_right`, `mean_start`; `spread_right`, `spread_start` : the mean `G n₀ + S` and the spread of the guide solve them, from `n₀` photons at the start.
* `even_right` : where as many atoms give as take, the mean grows by `a` for each length.
* `figure_least`, `figure_plain` : the noise figure `(1 + 2S)/G` is at least `2 − 1/G`, and just that without greedy atoms. `keeps` : what has to be added to an amplified amplitude for its commutator.

**Strong light.** Fluence is counted in units of `1/Q`, and the way in units in which weak light grows by `e` for each.

* `frantz`, `frantz_start` : with `strong u L = ln(1 + e^L (e^u − 1))` each stretch adds as many photons as atoms fall in it, `1 − e^(−strong)`. That is Frantz and Nodvik's formula, `emptied`.
* `frantz_weak` : weak light grows by `e^L`. `frantz_most` : no pulse gets more than all that there was.

**Atoms that go both ways.** `both_ways`, `both_ways_half` : after `k` tries an atom has changed its level with the chance `(1 − (1 − 2q)^k)/2`, `met` in the code, and that never passes a half.
-/

namespace QMKitChecks.LaserAmplifier

open Real

/-- How fast the mean of `f n` changes while there are `n` photons. -/
def turns (a b : ℝ) (f : ℝ → ℝ) (n : ℝ) : ℝ := a * (n + 1) * (f (n + 1) - f n) + b * n * (f (n - 1) - f n)

theorem turns_one (a b n : ℝ) : turns a b (fun _ => 1) n = 0 := by simp [turns]
theorem turns_mean (a b n : ℝ) : turns a b (fun m => m) n = (a - b) * n + a := by simp only [turns]; ring
theorem turns_square (a b n : ℝ) : turns a b (fun m => m ^ 2) n = 2 * (a - b) * n ^ 2 + (3 * a + b) * n + a := by simp only [turns]; ring

noncomputable def grown (a b z : ℝ) : ℝ := exp ((a - b) * z)
/-- The photons that atoms add by themselves. -/
noncomputable def own (a b z : ℝ) : ℝ := a / (a - b) * (grown a b z - 1)
noncomputable def mean (a b n₀ z : ℝ) : ℝ := grown a b z * n₀ + own a b z
noncomputable def spread (a b n₀ z : ℝ) : ℝ := n₀ * grown a b z * (grown a b z - 1) * ((a + b) / (a - b)) + own a b z * (own a b z + 1)

theorem grown_slope (a b z : ℝ) : HasDerivAt (grown a b) ((a - b) * grown a b z) z := by
  have h := ((hasDerivAt_id z).const_mul (a - b)).exp
  exact h.congr_deriv (by simp only [grown, id]; ring)
theorem own_slope {a b : ℝ} (h : a ≠ b) (z : ℝ) : HasDerivAt (own a b) (a * grown a b z) z := by
  have hd := sub_ne_zero.2 h
  exact (((grown_slope a b z).sub_const 1).const_mul (a / (a - b))).congr_deriv (by field_simp)

theorem mean_start (a b n₀ : ℝ) : mean a b n₀ 0 = n₀ := by simp [mean, own, grown]
theorem mean_right {a b : ℝ} (h : a ≠ b) (n₀ z : ℝ) : HasDerivAt (mean a b n₀) ((a - b) * mean a b n₀ z + a) z := by
  have hd := sub_ne_zero.2 h
  refine (((grown_slope a b z).mul_const n₀).add (own_slope h z)).congr_deriv ?_
  simp only [mean, own]; field_simp; ring

theorem spread_start (a b n₀ : ℝ) : spread a b n₀ 0 = 0 := by simp [spread, own, grown]
/-- The mean square is the spread and the square of the mean together, and it changes as `turns_square` has it. -/
theorem spread_right {a b : ℝ} (h : a ≠ b) (n₀ z : ℝ) :
    HasDerivAt (fun y => spread a b n₀ y + mean a b n₀ y ^ 2) (2 * (a - b) * (spread a b n₀ z + mean a b n₀ z ^ 2) + (3 * a + b) * mean a b n₀ z + a) z := by
  have hd := sub_ne_zero.2 h
  have g := grown_slope a b z
  have s := own_slope h z
  have one := (((g.const_mul n₀).mul (g.sub_const 1)).mul_const ((a + b) / (a - b))).add (s.mul (s.add_const 1))
  refine (one.add ((mean_right h n₀ z).pow 2)).congr_deriv ?_
  simp only [spread, mean, own]
  push_cast
  field_simp
  ring

theorem even_right (a n₀ z : ℝ) : HasDerivAt (fun y => n₀ + a * y) ((a - a) * (n₀ + a * z) + a) z := by
  exact (((hasDerivAt_id z).const_mul a).const_add n₀).congr_deriv (by ring)

/-- The noise figure is never below `2 − 1/G`. -/
theorem figure_least {a b G : ℝ} (hb : 0 ≤ b) (hab : b < a) (hG : 1 ≤ G) : 2 - 1 / G ≤ (1 + 2 * (a / (a - b) * (G - 1))) / G := by
  have hd : 0 < a - b := sub_pos.2 hab
  have hG0 : 0 < G := by linarith
  have h1 : 1 ≤ a / (a - b) := by rw [le_div_iff₀ hd]; linarith
  rw [le_div_iff₀ hG0, sub_mul, one_div_mul_cancel hG0.ne']
  nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hG)]
theorem figure_plain {a G : ℝ} (ha : a ≠ 0) (hG : G ≠ 0) : (1 + 2 * (a / (a - 0) * (G - 1))) / G = 2 - 1 / G := by
  rw [sub_zero, div_self ha]; field_simp; ring
theorem keeps {G : ℝ} (hG : 1 ≤ G) : √G ^ 2 - √(G - 1) ^ 2 = 1 := by
  rw [sq_sqrt (by linarith), sq_sqrt (by linarith)]; ring

/-! ## Strong light -/

noncomputable def strong (u L : ℝ) : ℝ := log (1 + exp L * (exp u - 1))

theorem strong_inside {u : ℝ} (hu : 0 ≤ u) (L : ℝ) : 1 ≤ 1 + exp L * (exp u - 1) := by
  have := mul_nonneg (exp_pos L).le (sub_nonneg.2 (one_le_exp hu)); linarith

theorem frantz_start (u : ℝ) : strong u 0 = u := by simp [strong]
theorem frantz {u : ℝ} (hu : 0 ≤ u) (L : ℝ) : HasDerivAt (strong u) (1 - exp (-strong u L)) L := by
  have hp : 0 < 1 + exp L * (exp u - 1) := by linarith [strong_inside hu L]
  have h := (((hasDerivAt_exp L).mul_const (exp u - 1)).const_add 1).log hp.ne'
  refine h.congr_deriv ?_
  rw [strong, exp_neg, exp_log hp]
  field_simp
  ring
theorem frantz_weak (L : ℝ) : HasDerivAt (fun u => strong u L) (exp L) 0 := by
  have h := ((((hasDerivAt_exp (0 : ℝ)).sub_const 1).const_mul (exp L)).const_add 1).log (by simp : (1 : ℝ) + exp L * (exp 0 - 1) ≠ 0)
  exact h.congr_deriv (by simp)
theorem frantz_most {u L : ℝ} (hu : 0 ≤ u) (hL : 0 ≤ L) : strong u L ≤ u + L := by
  rw [strong, log_le_iff_le_exp (by linarith [strong_inside hu L]), add_comm u L, exp_add]
  nlinarith [one_le_exp hL]

/-! ## Atoms that go both ways -/

noncomputable def changed (q : ℝ) (k : ℕ) : ℝ := (1 - (1 - 2 * q) ^ k) / 2

theorem both_ways (q : ℝ) (k : ℕ) : changed q 0 = 0 ∧ changed q (k + 1) = changed q k * (1 - q) + (1 - changed q k) * q := by
  constructor <;> simp only [changed]
  · simp
  · rw [pow_succ]; ring
theorem both_ways_half {q : ℝ} (h1 : q ≤ 1 / 2) (k : ℕ) : changed q k ≤ 1 / 2 := by
  have : 0 ≤ (1 - 2 * q) ^ k := pow_nonneg (by linarith) k
  rw [changed]; linarith

end QMKitChecks.LaserAmplifier
