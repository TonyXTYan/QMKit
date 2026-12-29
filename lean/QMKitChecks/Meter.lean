/-
A double well that is read by light: the formulas behind `demos/parts/meter.js` and `demos/parts/meter-run.js`, as docs/measurement.md states them.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Light that reads a spin

Atoms are at a value `m` of what is read. A pulse of strength `φ` and amplitude `α` meets them.

* `push_overlap` : what a push leaves of the coherence between `m` and `n`, for light with a Gaussian wave of variance `v` along what is read.
* `turn_overlap` : what a phase shift leaves of it, for coherent light: `exp (α² (e^{iθ} - 1))` with `θ = φ (m - n)`, summed over all numbers of photons.
* `folds` : two values whose phases add up to half a turn give **the same reading**.
* `limit_jump`, `limit_drift` : the closed form of the continuous limit solves its equation `dψ = -½|L|² ψ dt + L ψ dY`, by Itô's rule `(dY)² = dt`.
* `kalman_bayes` : a step of the filter is Bayes' rule for a Gaussian guess, up to a factor that `m` is not in. `kalman_variance` : after `n` steps its variance is `1/(1/V + n g²)`.
* `pull` : with `V` for the variance of the atoms and `S` for that of the light's noise, a reading moves a Gaussian guess by the share `V/(V + S)` of the way, the square of the
  correlation, and takes the same share off its variance. `estimates_narrow` : the spread of the estimates falls towards the light's own noise and never below it.
* `two_mode` : the repulsion in two wells is `χ Jz²` and a constant.
* `bend_le` : over a run of `K` pulses, the reading's bend away from a straight line comes to **no more than `S^{3/2} m³ / (3 K α²)`** times the noise of the whole record.
  `bend_gone` : so it goes to 0 with more photons in all.
-/

namespace QMKitChecks.Meter

open Real MeasureTheory Filter Topology

/-! ### What a pulse leaves of a coherence -/

/-- The wave of light along what is read, once atoms at the place `a` have pushed it there. -/
noncomputable def wave (v a y : ℝ) : ℝ := (2 * π * v) ^ (-(1 / 4) : ℝ) * exp (-(y - a) ^ 2 / (4 * v))

/-- **After a push the coherence between two values that moved the light to `a` and to `b` is worn by `exp (-(a - b)²/(8v))`.** -/
theorem push_overlap {v : ℝ} (hv : 0 < v) (a b : ℝ) : ∫ y, wave v a y * wave v b y = exp (-(a - b) ^ 2 / (8 * v)) := by
  have hp : 0 < 2 * π * v := by positivity
  have key : ∀ y, wave v a y * wave v b y
      = ((2 * π * v) ^ (-(1 / 2) : ℝ) * exp (-(a - b) ^ 2 / (8 * v))) * exp (-(1 / (2 * v)) * (y - (a + b) / 2) ^ 2) := by
    intro y
    have h : (2 * π * v) ^ (-(1 / 2) : ℝ) = (2 * π * v) ^ (-(1 / 4) : ℝ) * (2 * π * v) ^ (-(1 / 4) : ℝ) := by
      rw [← rpow_add hp]; norm_num
    unfold wave
    rw [h]
    have e : exp (-(y - a) ^ 2 / (4 * v)) * exp (-(y - b) ^ 2 / (4 * v))
        = exp (-(a - b) ^ 2 / (8 * v)) * exp (-(1 / (2 * v)) * (y - (a + b) / 2) ^ 2) := by
      rw [← exp_add, ← exp_add]
      congr 1
      field_simp
      ring
    calc _ = ((2 * π * v) ^ (-(1 / 4) : ℝ) * (2 * π * v) ^ (-(1 / 4) : ℝ)) * (exp (-(y - a) ^ 2 / (4 * v)) * exp (-(y - b) ^ 2 / (4 * v))) := by ring
      _ = _ := by rw [e]; ring
  simp_rw [key]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => exp (-(1 / (2 * v)) * y ^ 2)) ((a + b) / 2), integral_gaussian]
  have : π / (1 / (2 * v)) = 2 * π * v := by field_simp
  rw [this, sqrt_eq_rpow, rpow_neg hp.le]
  have : (2 * π * v) ^ (1 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos hp _).ne'
  field_simp

/-- **A phase shift leaves `exp (α² (e^{iθ} - 1))`**: each number of photons `k` has the chance `e^{-α²} α^{2k}/k!` and turned the two apart by `kθ`. -/
theorem turn_overlap (a θ : ℝ) :
    HasSum (fun k : ℕ => (exp (-a ^ 2) * a ^ (2 * k) / k.factorial : ℝ) * Complex.exp (k * (θ * Complex.I)))
      (Complex.exp (a ^ 2 * (Complex.exp (θ * Complex.I) - 1))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((a : ℂ) ^ 2 * Complex.exp (θ * Complex.I))).mul_left (Complex.exp (-(a : ℂ) ^ 2))
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.exp_add] at h
  convert h using 1
  · funext k
    rw [Complex.exp_nat_mul]
    push_cast
    rw [mul_pow, pow_mul]
    ring
  · congr 1
    ring

/-- **The phase folds over.** Coherent light reads `√2 α sin (φ m)`, and this is the same for `m` and `n` with `φ (m + n) = π`. -/
theorem folds {φ m n : ℝ} (h : φ * (m + n) = π) (a : ℝ) : √2 * a * sin (φ * m) = √2 * a * sin (φ * n) := by
  have : φ * n = π - φ * m := by linarith
  rw [this, sin_pi_sub]

/-! ### The continuous limit -/

/-- The amplitude at a value whose jump is `L`, once the current has added up to `Y` in the time `t`. -/
noncomputable def limit (L : ℂ) (t Y : ℝ) : ℂ := Complex.exp (L * Y - (Complex.normSq L + L ^ 2) * t / 2)

/-- What the current does: `∂ψ/∂Y = L ψ`. -/
theorem limit_jump (L : ℂ) (t Y : ℝ) : HasDerivAt (fun y : ℝ => limit L t y) (L * limit L t Y) Y := by
  have h : HasDerivAt (fun y : ℝ => L * (y : ℂ) - (Complex.normSq L + L ^ 2) * t / 2) L Y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := Y)).const_mul L).sub_const ((Complex.normSq L + L ^ 2) * t / 2)
  simpa [limit, mul_comm] using h.cexp

/-- **And what is left for the time by Itô's rule: `∂ψ/∂t + ½ ∂²ψ/∂Y² = -½ |L|² ψ`.** The second derivative is `L² ψ`, by `limit_jump` twice. -/
theorem limit_drift (L : ℂ) (t Y : ℝ) :
    HasDerivAt (fun s : ℝ => limit L s Y) (-(Complex.normSq L / 2) * limit L t Y - L ^ 2 * limit L t Y / 2) t := by
  have h : HasDerivAt (fun s : ℝ => L * (Y : ℂ) - (Complex.normSq L + L ^ 2) * s / 2) (-((Complex.normSq L + L ^ 2) / 2)) t := by
    have := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.normSq L + L ^ 2)).div_const 2).const_sub (L * (Y : ℂ))
    simpa using this
  refine h.cexp.congr_deriv ?_
  unfold limit
  ring

/-! ### Kalman's filter -/

/-- The variance after one more reading `z = g m + noise` of variance 1. -/
noncomputable def sharper (g v : ℝ) : ℝ := 1 / (1 / v + g ^ 2)

/-- **A step of the filter is Bayes' rule**: guess and reading together are the new guess, times what `m` is not in. -/
theorem kalman_bayes {v : ℝ} (hv : 0 < v) (g z c : ℝ) : ∃ k, ∀ m : ℝ,
    exp (-(m - c) ^ 2 / (2 * v)) * exp (-(z - g * m) ^ 2 / 2)
      = k * exp (-(m - sharper g v * (c / v + g * z)) ^ 2 / (2 * sharper g v)) := by
  have hd : 0 < 1 / v + g ^ 2 := by positivity
  refine ⟨exp (-c ^ 2 / (2 * v) - z ^ 2 / 2 + (c / v + g * z) ^ 2 * sharper g v / 2), fun m => ?_⟩
  rw [← exp_add, ← exp_add]
  congr 1
  have e : sharper g v = v / (1 + g ^ 2 * v) := by unfold sharper; field_simp
  have : 0 < 1 + g ^ 2 * v := by positivity
  rw [e]
  field_simp
  ring

/-- **How far a reading pulls the state.** An estimate `J` with noise of variance `S` moves a guess `c` of variance `V` by the share `V/(V + S)` of the way to `J`, and the variance
loses the same share. -/
theorem pull {V S : ℝ} (hV : 0 < V) (hS : 0 < S) (J c : ℝ) : ∃ k, ∀ m : ℝ,
    exp (-(m - c) ^ 2 / (2 * V)) * exp (-(J - m) ^ 2 / (2 * S))
      = k * exp (-(m - (c + V / (V + S) * (J - c))) ^ 2 / (2 * ((1 - V / (V + S)) * V))) := by
  have h : 0 < V + S := by positivity
  refine ⟨exp (-(J - c) ^ 2 / (2 * (V + S))), fun m => ?_⟩
  have e : (1 - V / (V + S)) * V = S * V / (V + S) := by field_simp; ring
  rw [← exp_add, ← exp_add, e]
  congr 1
  field_simp
  ring

/-- Estimates are spread by the atoms and the light together: less with each reading, and never less than the light alone. -/
theorem estimates_narrow {V S : ℝ} (hV : 0 < V) (hS : 0 < S) :
    S < (1 - V / (V + S)) * V + S ∧ (1 - V / (V + S)) * V + S < V + S := by
  have h : 0 < V + S := by positivity
  have e : (1 - V / (V + S)) * V = S * V / (V + S) := by field_simp; ring
  rw [e]
  refine ⟨by have : 0 < S * V / (V + S) := by positivity
             linarith, ?_⟩
  have : S * V / (V + S) < V := by rw [div_lt_iff₀ h]; nlinarith [mul_pos hV hV]
  linarith

/-- With `l` atoms in one well and `r` in the other, the repulsion within each is `χ Jz²` for `Jz = (l - r)/2`, and what depends on the number of all atoms alone. -/
theorem two_mode (χ l r : ℝ) : χ / 2 * (l ^ 2 + r ^ 2) = χ * ((l - r) / 2) ^ 2 + χ * (l + r) ^ 2 / 4 := by ring

/-- After `n` steps the variance is `1/(1/V + n g²)`, whatever was read. -/
theorem kalman_variance (v g : ℝ) (n : ℕ) : (sharper g)^[n] v = 1 / (1 / v + n * g ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, sharper]
    push_cast
    congr 1
    rw [one_div_one_div]
    ring

/-! ### How far a run is from the straight line -/

/-- How far the mean of a record of `K` readings, each of variance 1/2, is off the line, in units of its own noise `√(1/(2K))`. -/
noncomputable def bend (K a φ m : ℝ) : ℝ := (√2 * a * (φ * m) - √2 * a * sin (φ * m)) * √(2 * K)

/-- **With `K α² φ² = S` in the whole run the bend is at most `S^{3/2} m³ / (3 K α²)`.** -/
theorem bend_le {K a φ m S : ℝ} (hK : 0 < K) (ha : 0 < a) (hφ : 0 ≤ φ) (hm : 0 ≤ m) (hS : K * a ^ 2 * φ ^ 2 = S) :
    bend K a φ m ≤ S * √S * m ^ 3 / (3 * (K * a ^ 2)) := by
  have hx : 0 ≤ φ * m := mul_nonneg hφ hm
  have h := sin_ge_sub_cube hx
  have hs : √S = √K * (a * φ) := by
    rw [← hS, show K * a ^ 2 * φ ^ 2 = K * (a * φ) ^ 2 by ring, sqrt_mul hK.le, sqrt_sq (mul_nonneg ha.le hφ)]
  have h2 : √2 * √(2 * K) = 2 * √K := by
    rw [sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, mul_self_sqrt (by norm_num)]
  have e : bend K a φ m = 2 * √K * a * (φ * m - sin (φ * m)) := by
    unfold bend
    calc _ = (√2 * √(2 * K)) * a * (φ * m - sin (φ * m)) := by ring
      _ = _ := by rw [h2]
  have r : S * √S * m ^ 3 / (3 * (K * a ^ 2)) = 2 * √K * a * ((φ * m) ^ 3 / 6) := by
    rw [hs, ← hS]
    field_simp
    ring
  rw [e, r]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- So for a strength `S` that is shared out over ever more photons `P = K α²` it vanishes. -/
theorem bend_gone (S m : ℝ) : Tendsto (fun P : ℝ => S * √S * m ^ 3 / (3 * P)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))

end QMKitChecks.Meter
