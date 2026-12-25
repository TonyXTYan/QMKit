/-
States and pictures that several labs share: `demos/parts/phase-space.js`, and the colours and the lines in `demos/parts/spectra.js`.
-/
import QMKitChecks.Fock
import QMKitChecks.Oscillator
import QMKitChecks.SpinTwist
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# States and pictures for the labs

* `levels_at` : `levelsAt` gives the levels of the oscillator, which `Oscillator.lean` shows to be right.
* `coherent_is` : `oscillator.coherent` is the state of `fock.coherent`, for `α = size·e^{i·angle}`.
* `squeezed_dark`, `squeezed_whole` : `oscillator.squeezed` is the state of norm 1 that `a·cosh r + a†·sinh r` takes to 0, and `bright_steady` :
  `oscillator.bright` is the one that it takes to `size·eʳ` times itself.
* `spin_norm`, `spin_points` : `spinState.coherent` has norm 1, and is the state of `n` spins that all point along `theta` and `phi`.
* `aboutX_is` : `spinState.aboutX` is `e^{−i·angle·Jx}`.
* `husimi_is` : `husimi` is the chance to find every spin pointing along a direction, and `picture_is` : `of` adds up half as many terms as the trace of the
  state with the turned kernel has, and gets the same.
* `rule_exact` : the weights of `meanOver` from pole to pole are exact for `cos lθ` up to the 62nd.
* `light_shows` : `light` gives a colour that a screen can show, with the brightness that was asked for.
* `darkness_grows`, `apart_zero` : how dark a line is drawn, and what it means that a fingerprint is nowhere apart from a spectrum.

Not here: the Wigner function over the plane, whose table is drawn with a cubic through four rings; the lines of hydrogen, which are the library's levels and
matrix elements times constants; and what is data: wavelengths and strengths from NIST, the refraction of air, the curves of the eye, and the portrait.
-/

namespace QMKitChecks.LabWaves

open Finset Real
open scoped ComplexConjugate

/-- A number given by its length and its angle. -/
lemma polar (w t : ℝ) : (⟨w * cos t, w * sin t⟩ : ℂ) = w * Complex.exp ((t : ℝ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-! ### The oscillator -/

/-- `before` and `now` in `levelsAt`, at the start of turn `i`. -/
noncomputable def levelRun (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, π ^ (-0.25 : ℝ) * exp (-x * x / 2))
  | i + 1 => ((levelRun x i).2, √(2 / (i + 1)) * x * (levelRun x i).2 - √(i / (i + 1)) * (levelRun x i).1)

/-- **`levelsAt`** is the wave of each level at `x`, in units of `x₀`: `Harmonic.psi` of the library. -/
theorem levels_at (x : ℝ) (i : ℕ) : (levelRun x i).2 = Oscillator.psi 1 i x := by
  have h : levelRun x i = (π ^ (-0.25 : ℝ) * exp (-x * x / 2) * (Oscillator.loop x i).1, π ^ (-0.25 : ℝ) * exp (-x * x / 2) * (Oscillator.loop x i).2) := by
    induction i with
    | zero => simp [levelRun, Oscillator.loop]
    | succ i ih => rw [levelRun, ih, Oscillator.loop]; simp only [Prod.mk.injEq, true_and]; ring
  rw [h, Oscillator.psi, div_one, mul_one, mul_one, show (-(1 / 4) : ℝ) = -0.25 by norm_num, show -(1 / 2) * x * x = -x * x / 2 by ring]; ring

/-- `now` in `oscillator.coherent`. -/
noncomputable def coherentRun (size : ℝ) : ℕ → ℝ
  | 0 => exp (-size * size / 2)
  | i + 1 => coherentRun size i * (size / √(i + 1))

/-- **`oscillator.coherent(n, size, angle)`** has the amplitudes of `|α⟩` with `α = size·e^{i·angle}`. -/
theorem coherent_is {size : ℝ} (hs : 0 ≤ size) (angle : ℝ) (i : ℕ) :
    (⟨coherentRun size i * cos (i * angle), coherentRun size i * sin (i * angle)⟩ : ℂ) = Fock.coherent (size * Complex.exp (angle * Complex.I)) i := by
  have h : coherentRun size i = exp (-size ^ 2 / 2) * size ^ i / √(i.factorial) := by
    induction i with
    | zero => simp [coherentRun, sq]
    | succ i ih =>
      rw [coherentRun, ih, Nat.factorial_succ, Nat.cast_mul, sqrt_mul (by positivity)]
      push_cast; have : √(i.factorial : ℝ) ≠ 0 := by positivity
      field_simp; ring
  have hn : ‖(size * Complex.exp (angle * Complex.I) : ℂ)‖ = size := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      norm_of_nonneg hs]
  have e : (⟨coherentRun size i * cos (i * angle),
      coherentRun size i * sin (i * angle)⟩ : ℂ) = coherentRun size i * Complex.exp ((i * angle : ℝ) * Complex.I) := polar _ _
  rw [e, h, Fock.coherent_eq, hn, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  rw [show (i : ℂ) * (angle * Complex.I) = i * angle * Complex.I by ring]; ring

/-- `now` in `oscillator.squeezed`, after `m` turns, which go up by two levels each. -/
noncomputable def squeezedRun (r : ℝ) : ℕ → ℝ
  | 0 => 1 / √(cosh r)
  | m + 1 => squeezedRun r m * (-tanh r * √((2 * m + 1) / (2 * m + 2)))

/-- The amplitude of the level `i`: the odd ones stay 0. -/
noncomputable def squeezed (r : ℝ) (i : ℕ) : ℝ := if i % 2 = 0 then squeezedRun r (i / 2) else 0

/-- **`oscillator.squeezed`** is what `b = a·cosh r + a†·sinh r` takes to 0. In places and momenta `b` is `(eʳx + i·e⁻ʳp)/√2`, so this is the vacuum with `x`
less noisy by the factor `e⁻ʳ`. -/
theorem squeezed_dark (r : ℝ) (i : ℕ) : cosh r * (√(i + 1) * squeezed r (i + 1)) + sinh r * (√i * squeezed r (i - 1)) = 0 := by
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [squeezed]
    · rw [squeezed, squeezed, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · have e1 : squeezed r (2 * m + 1 + 1) = squeezedRun r (m + 1) := by rw [squeezed, ite_eq_left (by omega), show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    have e2 : squeezed r (2 * m + 1 - 1) = squeezedRun r m := by rw [squeezed, ite_eq_left (by omega), show (2 * m + 1 - 1) / 2 = m by omega]
    have hc : cosh r ≠ 0 := (cosh_pos r).ne'
    have hs : √((2 * m + 1 : ℕ) + 1 : ℝ) * √((2 * m + 1) / (2 * m + 2)) = √((2 * m + 1 : ℕ) : ℝ) := by
      rw [← sqrt_mul (by positivity)]; congr 1; push_cast; field_simp; ring
    rw [e1, e2, squeezedRun, ← hs, tanh_eq_sinh_div_cosh]; field_simp; ring

/-- **It has norm 1** if all levels are there. The code leaves out those above the first `n`. -/
theorem squeezed_whole (r : ℝ) : HasSum (fun m => squeezedRun r m ^ 2) 1 := by
  have hc := cosh_pos r
  have hx : tanh r ^ 2 = 1 - 1 / cosh r ^ 2 := by rw [tanh_eq_sinh_div_cosh, div_pow, sinh_sq]; field_simp
  have hx1 : tanh r ^ 2 < 1 := by rw [hx]; linarith [show 0 < 1 / cosh r ^ 2 by positivity]
  let b : ℕ → ℝ := fun n => Ring.choose ((1 / 2 : ℝ) + n - 1) n
  have b0 : b 0 = 1 := by simp [b]
  have b1 : ∀ n, b (n + 1) = b n * ((2 * n + 1) / (2 * n + 2)) := fun n => by
    have h : ∀ n : ℕ, (n.factorial : ℝ) * b n = (ascPochhammer ℝ n).eval (1 / 2) := fun n => by
      have := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) n
      rwa [Ring.multichoose_eq, nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at this
    have h1 := h (n + 1)
    rw [ascPochhammer_succ_eval, ← h n, Nat.factorial_succ] at h1
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    push_cast at h1
    field_simp at h1 ⊢
    linear_combination h1
  have e : ∀ m, squeezedRun r m ^ 2 = 1 / cosh r * (b m * (tanh r ^ 2) ^ m) := fun m => by
    induction m with
    | zero => rw [squeezedRun, b0, div_pow, sq_sqrt hc.le]; ring
    | succ m ih => rw [squeezedRun, mul_pow, ih, mul_pow, sq_sqrt (by positivity), b1]; ring
  have s := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum (y := tanh r ^ 2) (by
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm,
        norm_of_nonneg (sq_nonneg _)]; exact_mod_cast hx1)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul] at s
  have hv : 1 / (1 - tanh r ^ 2) ^ (1 / 2 : ℝ) = cosh r := by
    rw [hx, sub_sub_cancel, ← sqrt_eq_rpow, sqrt_div zero_le_one, sqrt_one, sqrt_sq hc.le, one_div_one_div]
  rw [hv] at s
  have := s.mul_left (1 / cosh r)
  rw [one_div_mul_cancel hc.ne'] at this
  exact this.congr_fun e

/-- `oscillator.bright`: each amplitude from the two before. -/
noncomputable def brightRun (size r : ℝ) : ℕ → ℝ
  | 0 => exp (-size * size * (1 + tanh r) / 2)
  | 1 => (size * (cosh r + sinh r) * exp (-size * size * (1 + tanh r) / 2) - sinh r * √0 * 0) / (cosh r * √(0 + 1))
  | i + 2 => (size * (cosh r + sinh r) * brightRun size r (i + 1) - sinh r * √(i + 1) * brightRun size r i) / (cosh r * √(i + 1 + 1))

/-- **`oscillator.bright`** is what `b` takes to `size·eʳ` times itself. In places and momenta that is `x = √2·size` and `p = 0` in the middle, as for
coherent light of this `size`, with the noise of the squeezed vacuum round it. -/
theorem bright_steady (size r : ℝ) (i : ℕ) :
    cosh r * (√(i + 1) * brightRun size r (i + 1)) + sinh r * (√i * if i = 0 then 0 else brightRun size r (i - 1)) = size * exp r * brightRun size r i := by
  have hc : cosh r ≠ 0 := (cosh_pos r).ne'
  rw [← cosh_add_sinh]
  match i with
  | 0 => simp [brightRun]; field_simp
  | i + 1 =>
    have : √((i : ℝ) + 1 + 1) ≠ 0 := by positivity
    rw [ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel, brightRun]; push_cast; field_simp; ring

/-! ### Spins that all point one way -/

section Spins
open Twist

/-- `ways` in `spinState.coherent`. -/
noncomputable def ways (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => ways n k * (((n : ℝ) - k) / (k + 1))

lemma ways_eq {n k : ℕ} (h : k ≤ n) : ways n k = n.choose k := by
  induction k with
  | zero => simp [ways]
  | succ k ih =>
    have := Nat.choose_succ_right_eq n k
    have h1 : ((n.choose (k + 1) : ℕ) : ℝ) * (k + 1) = n.choose k * (n - k) := by rw [← Nat.cast_sub (by omega)]; exact_mod_cast this
    rw [ways, ih (by omega), ← mul_div_assoc, ← h1]; field_simp

/-- The size of the amplitude of `k` spins down. -/
noncomputable def weight (n : ℕ) (θ : ℝ) (k : ℕ) : ℝ := √(ways n k) * cos (θ / 2) ^ (n - k) * sin (θ / 2) ^ k

/-- `spinState.coherent(n, theta, phi)`. -/
noncomputable def spins (n : ℕ) (θ φ : ℝ) (k : ℕ) : ℂ := ⟨weight n θ k * cos (k * φ), weight n θ k * sin (k * φ)⟩

lemma spins_eq (n : ℕ) (θ φ : ℝ) (k : ℕ) : spins n θ φ k = weight n θ k * Complex.exp ((k * φ : ℝ) * Complex.I) := polar _ _

/-- It has norm 1. -/
theorem spin_norm (n : ℕ) (θ φ : ℝ) : ∑ k ∈ range (n + 1), ‖spins n θ φ k‖ ^ 2 = 1 := by
  have h : ∀ k ∈ range (n + 1), ‖spins n θ φ k‖ ^ 2 = (sin (θ / 2) ^ 2) ^ k * (cos (θ / 2) ^ 2) ^ (n - k) * n.choose k := fun k hk => by
    have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [spins_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs, sq_abs, weight, mul_pow, mul_pow,
        sq_sqrt (by rw [ways_eq hk']; positivity), ways_eq hk']
    ring
  rw [sum_congr rfl h, ← add_pow, sin_sq_add_cos_sq, one_pow]

lemma weight_up {n k : ℕ} (h : k < n) (θ : ℝ) : ladder n k * weight n θ (k + 1) * cos (θ / 2) = (n - k) * weight n θ k * sin (θ / 2) := by
  have hnk : (0 : ℝ) < n - k := sub_pos.2 (by exact_mod_cast h)
  have hw : 0 ≤ ways n k := by rw [ways_eq h.le]; positivity
  have h1 : ladder n k * √(ways n (k + 1)) = (n - k) * √(ways n k) := by
    rw [ladder, ways, ← sqrt_mul (by positivity), show (k + 1) * (n - k) * (ways n k * ((n - k) / (k + 1))) = ((n : ℝ) - k) ^ 2 * ways n k by field_simp,
        sqrt_mul (by positivity),
      sqrt_sq hnk.le]
  have h2 : cos (θ / 2) ^ (n - k) = cos (θ / 2) ^ (n - (k + 1)) * cos (θ / 2) := by rw [← pow_succ]; congr 1; omega
  rw [weight, weight, h2]
  linear_combination (cos (θ / 2) ^ (n - (k + 1)) * sin (θ / 2) ^ (k + 1) * cos (θ / 2)) * h1

lemma weight_down {n k : ℕ} (h : k < n) (θ : ℝ) : ladder n k * weight n θ k * sin (θ / 2) = (k + 1) * weight n θ (k + 1) * cos (θ / 2) := by
  have hnk : (0 : ℝ) < n - k := sub_pos.2 (by exact_mod_cast h)
  have hw : 0 ≤ ways n (k + 1) := by rw [ways_eq h]; positivity
  have e : ways n k = ways n (k + 1) * ((k + 1) / (n - k)) := by rw [ways]; field_simp
  have h1 : ladder n k * √(ways n k) = (k + 1) * √(ways n (k + 1)) := by
    rw [ladder, e, ← sqrt_mul (by positivity),
        show (k + 1) * (n - k) * (ways n (k + 1) * ((k + 1) / (n - k))) = ((k : ℝ) + 1) ^ 2 * ways n (k + 1) by field_simp, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]
  have h2 : cos (θ / 2) ^ (n - k) = cos (θ / 2) ^ (n - (k + 1)) * cos (θ / 2) := by rw [← pow_succ]; congr 1; omega
  rw [weight, weight, h2]
  linear_combination (cos (θ / 2) ^ (n - (k + 1)) * sin (θ / 2) ^ (k + 1) * cos (θ / 2)) * h1

lemma up_spins {n k : ℕ} (hk : k ≤ n) (θ φ : ℝ) : ∃ u : ℝ, Complex.exp (-(φ * Complex.I)) * upward n (spins n θ φ) k = u * Complex.exp ((k * φ : ℝ) * Complex.I) ∧
    u * cos (θ / 2) = (n - k) * weight n θ k * sin (θ / 2) := by
  rcases hk.lt_or_eq with h | rfl
  · refine ⟨ladder n k * weight n θ (k + 1), ?_, weight_up h θ⟩
    rw [upward, ite_eq_left h, spins_eq, show ((((k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I = φ * Complex.I + (k * φ : ℝ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_neg]
    have := Complex.exp_ne_zero (φ * Complex.I)
    push_cast; field_simp
  · exact ⟨0, by rw [upward, ite_eq_right (lt_irrefl _)]; simp, by ring⟩

lemma down_spins {n k : ℕ} (hk : k ≤ n) (θ φ : ℝ) : ∃ d : ℝ, Complex.exp (φ * Complex.I) * downward n (spins n θ φ) k = d * Complex.exp
    ((k * φ : ℝ) * Complex.I) ∧
    d * sin (θ / 2) = k * weight n θ k * cos (θ / 2) := by
  match k with
  | 0 => exact ⟨0, by rw [downward, ite_eq_left rfl]; simp, by simp⟩
  | k + 1 =>
    refine ⟨ladder n k * weight n θ k, ?_, by rw [weight_down hk θ]; push_cast; ring⟩
    rw [downward, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, spins_eq,
      show ((((k + 1 : ℕ) : ℝ) * φ : ℝ) : ℂ) * Complex.I = φ * Complex.I + (k * φ : ℝ) * Complex.I by push_cast; ring, Complex.exp_add]
    push_cast; ring

/-- **`spinState.coherent` points along `theta`, `phi`**: the spin along that direction has its greatest value `n/2` in it, with no spread. -/
theorem spin_points (n : ℕ) (θ φ : ℝ) {k : ℕ} (hk : k ≤ n) :
    ((sin θ * cos φ : ℝ) : ℂ) * turned n (spins n θ φ) 0 k + ((sin θ * sin φ : ℝ) : ℂ) * turned n (spins n θ φ) 1 k + ((cos θ : ℝ) : ℂ) * turned n (spins n θ φ) 2 k
      = n / 2 * spins n θ φ k := by
  obtain ⟨u, h1, h2⟩ := up_spins hk θ φ
  obtain ⟨d, h3, h4⟩ := down_spins hk θ φ
  have e1 : ((sin θ * cos φ : ℝ) : ℂ) * turned n (spins n θ φ) 0 k + ((sin θ * sin φ : ℝ) : ℂ) * turned n (spins n θ φ) 1 k
      = (sin θ / 2 : ℝ) * (Complex.exp (-(φ * Complex.I)) * upward n (spins n θ φ) k + Complex.exp (φ * Complex.I) * downward n (spins n θ φ) k) := by
    rw [turned_x, turned_y, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, div_eq_mul_inv _ (2 * Complex.I), mul_inv, Complex.inv_I]
    push_cast; ring
  have hs : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by rw [← sin_two_mul]; congr 1; ring
  have hc : cos θ = cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2 := by rw [← cos_two_mul']; congr 1; ring
  have key : sin θ / 2 * (u + d) + cos θ * height n k * weight n θ k = n / 2 * weight n θ k := by
    rw [hs, hc, height]
    linear_combination sin (θ / 2) * h2 + cos (θ / 2) * h4 + (n / 2 * weight n θ k) * sin_sq_add_cos_sq (θ / 2)
  rw [e1, h1, h3, turned_z, spins_eq, ← add_mul, ← Complex.ofReal_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← add_mul,
    ← Complex.ofReal_add, key]
  push_cast; ring

/-- The first column of the matrix that `spin.rotation` grows: a state with all spins up, turned. -/
theorem first_column (c s : ℝ) {n a : ℕ} (h : a ≤ n) : Spin.grown c s n a 0 = √(n.choose a) * c ^ (n - a) * s ^ a := by
  induction n generalizing a with
  | zero => obtain rfl : a = 0 := by omega
            simp [Spin.grown]
  | succ n ih =>
    have hN : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hr := mul_self_sqrt hN.le
    have hr0 : √((n + 1 : ℕ) : ℝ) ≠ 0 := (sqrt_pos.2 hN).ne'
    -- both parts, with what is outside left out
    have p1 : (if a < n + 1 ∧ 0 < n + 1 then c * (√(((n + 1 : ℕ) : ℝ) - a) * √(((n + 1 : ℕ) : ℝ) - (0 : ℕ))) * Spin.grown c s n a 0 else 0)
        = (((n + 1 : ℕ) : ℝ) - a) * (√((n + 1).choose a) * c ^ (n + 1 - a) * s ^ a) := by
      rcases h.lt_or_eq with h' | rfl
      · have h0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) - a := sub_nonneg.2 (by exact_mod_cast h)
        have hC : ((n + 1).choose a : ℝ) * (((n + 1 : ℕ) : ℝ) - a) = ((n + 1 : ℕ) : ℝ) * n.choose a := by
          rw [← Nat.cast_sub h]; exact_mod_cast (Nat.choose_mul_succ_eq n a).symm.trans (mul_comm _ _)
        have hq : √(((n + 1 : ℕ) : ℝ) - a) * √((n + 1 : ℕ) : ℝ) * √(n.choose a) = (((n + 1 : ℕ) : ℝ) - a) * √((n + 1).choose a) := by
          rw [← sqrt_mul h0, ← sqrt_mul (by positivity), mul_assoc, ← hC, show (((n + 1 : ℕ) : ℝ) - a) * (((n + 1).choose a : ℝ) * (((n + 1 : ℕ) : ℝ) - a))
            = (((n + 1 : ℕ) : ℝ) - a) ^ 2 * (n + 1).choose a by ring, sqrt_mul (sq_nonneg _), sqrt_sq h0]
        rw [ite_eq_left ⟨h', Nat.succ_pos n⟩, ih (by omega), Nat.cast_zero, sub_zero, show n + 1 - a = n - a + 1 by omega, pow_succ]
        linear_combination (c * c ^ (n - a) * s ^ a) * hq
      · rw [ite_eq_right (fun e => lt_irrefl _ e.1), sub_self, zero_mul]
    have p2 : (if (1 ≤ a ∧ a ≤ n + 1) ∧ 0 < n + 1 then s * (√(a : ℝ) * √(((n + 1 : ℕ) : ℝ) - (0 : ℕ))) * Spin.grown c s n (a - 1) 0 else 0)
        = a * (√((n + 1).choose a) * c ^ (n + 1 - a) * s ^ a) := by
      match a with
      | 0 => simp
      | a + 1 =>
        have hC : ((n + 1).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * n.choose a := by exact_mod_cast (Nat.add_one_mul_choose_eq n a).symm
        have hq : √((a + 1 : ℕ) : ℝ) * √((n + 1 : ℕ) : ℝ) * √(n.choose a) = ((a + 1 : ℕ) : ℝ) * √((n + 1).choose (a + 1)) := by
          rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity), mul_assoc, ← hC, show ((a + 1 : ℕ) : ℝ) * (((n + 1).choose (a + 1) : ℝ) * ((a + 1 : ℕ) : ℝ))
            = ((a + 1 : ℕ) : ℝ) ^ 2 * (n + 1).choose (a + 1) by ring, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
        rw [ite_eq_left ⟨⟨by omega, h⟩, Nat.succ_pos n⟩, Nat.add_sub_cancel, ih (by omega), Nat.cast_zero, sub_zero, show n + 1 - (a + 1) = n - a by omega,
            pow_succ]
        linear_combination (s * c ^ (n - a) * s ^ a) * hq
    rw [Spin.grown, Spin.grow, p1, p2, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero, add_zero, ← add_mul, sub_add_cancel,
        mul_div_cancel_left₀ _ hN.ne']

/-- `husimi` at the polar angle `θ` and round the axis by `φ`: `a² + b²`, with the first column of the turned matrix. -/
noncomputable def husimi (n : ℕ) (θ φ : ℝ) (ψ : ℕ → ℂ) : ℝ :=
  (∑ k ∈ range (n + 1), Spin.grown (cos (θ / 2)) (sin (θ / 2)) n k 0 * ((ψ k).re * cos (k * φ) + (ψ k).im * sin (k * φ))) ^ 2 +
    (∑ k ∈ range (n + 1), Spin.grown (cos (θ / 2)) (sin (θ / 2)) n k 0 * ((ψ k).im * cos (k * φ) - (ψ k).re * sin (k * φ))) ^ 2

/-- **`husimi`** is the chance to find every spin pointing along `θ`, `φ`: `|⟨θφ|ψ⟩|²` with the state of `spinState.coherent`. -/
theorem husimi_is (n : ℕ) (θ φ : ℝ) (ψ : ℕ → ℂ) : husimi n θ φ ψ = ‖∑ k ∈ range (n + 1), conj (spins n θ φ k) * ψ k‖ ^ 2 := by
  have h : ∀ k ∈ range (n + 1), Spin.grown (cos (θ / 2)) (sin (θ / 2)) n k 0 = weight n θ k := fun k hk => by
    have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
    rw [first_column _ _ hk', weight, ways_eq hk']
  have e1 : (∑ k ∈ range (n + 1), conj (spins n θ φ k) * ψ k).re
      = ∑ k ∈ range (n + 1), Spin.grown (cos (θ / 2)) (sin (θ / 2)) n k 0 * ((ψ k).re * cos (k * φ) + (ψ k).im * sin (k * φ)) := by
    rw [Complex.re_sum]; exact sum_congr rfl fun k hk => by rw [h k hk]; simp [spins]; ring
  have e2 : (∑ k ∈ range (n + 1), conj (spins n θ φ k) * ψ k).im
      = ∑ k ∈ range (n + 1), Spin.grown (cos (θ / 2)) (sin (θ / 2)) n k 0 * ((ψ k).im * cos (k * φ) - (ψ k).re * sin (k * φ)) := by
    rw [Complex.im_sum]; exact sum_congr rfl fun k hk => by rw [h k hk]; simp [spins]; ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, e1, e2, husimi, sq, sq]

open Matrix in
/-- What `turn` in `aboutX` multiplies by: `iᵏ`, from the table `quarter`, or its conjugate. -/
noncomputable def quarters (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := diagonal fun k => Complex.I ^ (k : ℕ)

open Matrix in
/-- **`spinState.aboutX(ψ, angle)`**, which is `(−i)ᵏ`, the matrix of `spin.rotation` and `iᵏ`, is `e^{−i·angle·Jx}ψ`. -/
theorem aboutX_is (n : ℕ) (θ : ℝ) :
    (quarters n)ᴴ * Spin.cplx (Spin.turn n θ) * quarters n = NormedSpace.exp ((-(Complex.I * θ)) • Spin.Jx n) := by
  have h1 : (quarters n)ᴴ * quarters n = 1 := by
    rw [quarters, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    simp only [Pi.star_apply, Complex.star_def, map_pow, Complex.conj_I]
    rw [← mul_pow]; simp
  have h2 : quarters n * (quarters n)ᴴ = 1 := mul_eq_one_comm.1 h1
  have hJ : (quarters n)ᴴ * Spin.Jy n * quarters n = Spin.Jx n := by
    ext a b
    rw [quarters, diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    simp only [Pi.star_apply, Complex.star_def, map_pow, Complex.conj_I, Spin.Jy, Spin.Jx, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply,
        Matrix.add_apply, smul_eq_mul, Spin.up, Spin.down, of_apply]
    by_cases c1 : (b : ℕ) = a + 1
    · have c2 : ¬(a : ℕ) = b + 1 := by omega
      have h3 : (-Complex.I) ^ (a : ℕ) * Complex.I ^ (a : ℕ) = 1 := by rw [← mul_pow]; simp
      simp only [ite_eq_left c1, ite_eq_right c2, zero_sub, add_zero]
      rw [c1, pow_succ]
      push_cast
      linear_combination (-Complex.I ^ 2 * Spin.beside n a) * h3 - (Spin.beside n a : ℂ) * Complex.I_sq
    · by_cases c2 : (a : ℕ) = b + 1
      · have h3 : (-Complex.I) ^ (b : ℕ) * Complex.I ^ (b : ℕ) = 1 := by rw [← mul_pow]; simp
        simp only [ite_eq_right c1, ite_eq_left c2, sub_zero, zero_add]
        rw [c2, pow_succ]
        linear_combination (-Complex.I ^ 2 * Spin.beside n b) * h3 - (Spin.beside n b : ℂ) * Complex.I_sq
      · simp only [ite_eq_right c1, ite_eq_right c2]; simp
  have hinv : (quarters n)⁻¹ = (quarters n)ᴴ := inv_eq_left_inv h1
  have hu : IsUnit (quarters n) := IsUnit.of_mul_eq_one _ h2
  rw [Spin.rotation_eq, ← hinv, ← Matrix.exp_conj' _ _ hu, hinv, mul_smul_comm, smul_mul_assoc, hJ]

end Spins

/-! ### Pictures on the sphere -/

/-- `of` in `SpinMap` at one place: `parts[q]` holds what stands `q` places beside the diagonal, of the kernel times the state, and each `q > 0` counts twice.
-/
noncomputable def picture (size : ℕ) (K : ℕ → ℕ → ℝ) (ρ : ℕ → ℕ → ℂ) (φ : ℝ) : ℝ :=
  ∑ q ∈ range size, (if q = 0 then 1 else 2) *
    ((∑ b ∈ range (size - q), K b (b + q) * (ρ b (b + q)).re) * cos (q * φ) - (∑ b ∈ range (size - q), K b (b + q) * (ρ b (b + q)).im) * sin (q * φ))

/-- A table that is its own adjoint: the diagonal and twice the real parts above it are all of it. -/
lemma half_sum {f : ℕ → ℕ → ℂ} (swap : ∀ a b, f b a = conj (f a b)) (size : ℕ) :
    ((∑ q ∈ range size, (if q = 0 then 1 else 2) * ∑ b ∈ range (size - q), (f b (b + q)).re : ℝ) : ℂ) = ∑ a ∈ range size, ∑ b ∈ range size, f a b := by
  induction size with
  | zero => simp
  | succ m ih =>
    have grow : ∑ q ∈ range (m + 1), (if q = 0 then (1 : ℝ) else 2) * ∑ b ∈ range (m + 1 - q), (f b (b + q)).re
        = ∑ q ∈ range m, (if q = 0 then (1 : ℝ) else 2) * ∑ b ∈ range (m - q), (f b (b + q)).re + ((f m m).re + 2 * ∑ a ∈ range m, (f a m).re) := by
      have h1 : ∀ q ∈ range (m + 1), (if q = 0 then (1 : ℝ) else 2) * ∑ b ∈ range (m + 1 - q), (f b (b + q)).re
          = (if q = 0 then 1 else 2) * ∑ b ∈ range (m - q), (f b (b + q)).re + (if q = 0 then 1 else 2) * (f (m - q) m).re := fun q hq => by
        have hq' := Nat.lt_succ_iff.1 (mem_range.1 hq)
        rw [show m + 1 - q = m - q + 1 by omega, sum_range_succ, Nat.sub_add_cancel hq', mul_add]
      have h2 : ∑ q ∈ range m, (if q + 1 = 0 then (1 : ℝ) else 2) * (f (m - (q + 1)) m).re = 2 * ∑ a ∈ range m, (f a m).re := by
        rw [← sum_range_reflect (fun a => (f a m).re), mul_sum]
        exact sum_congr rfl fun q _ => by rw [ite_eq_right (Nat.succ_ne_zero q), show m - (q + 1) = m - 1 - q by omega]
      rw [sum_congr rfl h1, sum_add_distrib, sum_range_succ (fun q => (if q = 0 then (1 : ℝ) else 2) * ∑ b ∈ range (m - q), (f b (b + q)).re), Nat.sub_self,
          range_zero, sum_empty,
        mul_zero, add_zero, sum_range_succ' (fun q => (if q = 0 then (1 : ℝ) else 2) * (f (m - q) m).re), h2, ite_eq_left rfl, one_mul, Nat.sub_zero, add_comm (2 * _)]
    have real : ((f m m).re : ℂ) = f m m := Complex.conj_eq_iff_re.1 (swap m m).symm
    have h2 : ∑ a ∈ range m, f a m + ∑ b ∈ range m, f m b = 2 * ((∑ a ∈ range m, (f a m).re : ℝ) : ℂ) := by
      rw [← sum_add_distrib, Complex.ofReal_sum, mul_sum]
      exact sum_congr rfl fun a _ => by rw [swap a m, Complex.add_conj]; push_cast; rfl
    rw [grow, sum_range_succ, sum_congr rfl fun a _ => sum_range_succ (fun b => f a b) m, sum_add_distrib, sum_range_succ (fun b => f m b), ← ih,
        Complex.ofReal_add,
      Complex.ofReal_add ((f m m).re), Complex.ofReal_mul, real, Complex.ofReal_ofNat]
    linear_combination -h2

/-- **`of` is the trace** of the state with the kernel that is turned round the axis, `Σ ρ(a, b) K(b, a) e^{i(b − a)φ}`, for a real symmetric kernel and any
state that is its own adjoint: half of the terms are enough. With `K = d Δ dᵀ` from `spin.rotation` and `spin.kernel` that is `Tr ρ RΔR†` with `R =
e^{−iφJz}e^{−iθJy}`. -/
theorem picture_is (size : ℕ) {K : ℕ → ℕ → ℝ} (hK : ∀ a b, K a b = K b a) {ρ : ℕ → ℕ → ℂ} (hρ : ∀ a b, ρ b a = conj (ρ a b)) (φ : ℝ) :
    (picture size K ρ φ : ℂ) = ∑ a ∈ range size, ∑ b ∈ range size, ρ a b * K b a * Complex.exp (((((b : ℝ) - a) * φ : ℝ) : ℂ) * Complex.I) := by
  rw [← half_sum (f := fun a b => ρ a b * K b a * Complex.exp (((((b : ℝ) - a) * φ : ℝ) : ℂ) * Complex.I))]
  · congr 1
    refine sum_congr rfl fun q _ => ?_
    have re : ∀ b, (ρ b (b + q) * K (b + q) b * Complex.exp (((((b + q : ℕ) : ℝ) - b) * φ : ℝ) * Complex.I)).re
        = K b (b + q) * (ρ b (b + q)).re * cos (q * φ) - K b (b + q) * (ρ b (b + q)).im * sin (q * φ) := fun b => by
      rw [show (((b + q : ℕ) : ℝ) - b) * φ = q * φ by push_cast; ring, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          hK (b + q) b, Complex.re_mul_ofReal,
        Complex.im_mul_ofReal]; ring
    simp only [re, sum_sub_distrib, sum_mul]
  · intro a b
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, hρ a b, hK a b]
    congr 2; push_cast; ring

/-! ### The mean over the ball -/

section Rule

/-- `Σ cos(mπi/N)` over half a round. -/
lemma cos_sum {N m : ℕ} (h0 : 0 < m) (h1 : m < 2 * N) : ∑ i ∈ range N, cos (m * (π * i / N)) = (1 - (-1) ^ m) / 2 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set x := (m : ℝ) * π / N with hx
  have hs : sin (x / 2) ≠ 0 := by
    refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    have : (m : ℝ) < 2 * N := by exact_mod_cast h1
    rw [hx, div_div, div_lt_iff₀ (by positivity)]; nlinarith [pi_pos]
  have tele : ∀ n : ℕ, 2 * sin (x / 2) * ∑ i ∈ range n, cos (m * (π * i / N)) = sin ((n - 1 / 2) * x) + sin (x / 2) := fun n => by
    induction n with
    | zero => rw [range_zero, sum_empty, Nat.cast_zero, show (0 - 1 / 2) * x = -(x / 2) by ring, sin_neg]; ring
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, show (m : ℝ) * (π * n / N) = n * x by rw [hx]; ring, show ((n + 1 : ℕ) - 1 / 2 : ℝ) * x = n * x + x / 2 by push_cast; ring,
        show ((n : ℝ) - 1 / 2) * x = n * x - x / 2 by ring, sin_add, sin_sub]; ring
  have := tele N
  rw [show ((N : ℝ) - 1 / 2) * x = m * π - x / 2 by rw [hx]; field_simp, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi] at this
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hs) ?_
  linear_combination this

/-- The waves that are 0 at both poles have nothing in common on the points between them. -/
lemma sine_sum {N k p : ℕ} (hk : 0 < k) (hk' : k < N) (hp : 0 < p) (hp' : p < N) :
    ∑ i ∈ range N, sin (k * (π * i / N)) * sin (p * (π * i / N)) = if k = p then (N : ℝ) / 2 else 0 := by
  have h : ∀ {k p : ℕ}, p ≤ k → 0 < p → k < N → ∑ i ∈ range N, sin (k * (π * i / N)) * sin (p * (π * i / N)) = if k = p then (N : ℝ) / 2 else 0 := fun {k p} hle hp hk' => by
    have e : ∀ i ∈ range N, sin (k * (π * i / N)) * sin (p * (π * i / N)) = (cos ((k - p : ℕ) * (π * i / N)) - cos ((k + p : ℕ) * (π * i / N))) / 2 := fun i _ => by
      push_cast [Nat.cast_sub hle]; rw [sub_mul, add_mul, cos_sub, cos_add]; ring
    rw [sum_congr rfl e, ← sum_div, sum_sub_distrib, cos_sum (by omega : 0 < k + p) (by omega)]
    by_cases hkp : k = p
    · subst hkp; rw [ite_eq_left rfl, Nat.sub_self, ← two_mul, pow_mul]; simp
    · rw [ite_eq_right hkp, cos_sum (by omega) (by omega)]
      have : (-1 : ℝ) ^ (k + p) = (-1) ^ (k - p) := by rw [show k + p = k - p + 2 * p by omega, pow_add, pow_mul]; simp
      rw [this]; ring
  rcases le_total p k with hle | hle
  · exact h hle hp hk'
  · rw [show (if k = p then (N : ℝ) / 2 else 0) = if p = k then (N : ℝ) / 2 else 0 by simp only [eq_comm], ← h hle hk hp']
    exact sum_congr rfl fun _ _ => mul_comm _ _

/-- `RULE[i]`, for `N + 1` rows from pole to pole. -/
noncomputable def rule (N i : ℕ) : ℝ := 4 * (∑ k ∈ (range N).filter fun k => k % 2 = 1, sin (k * (π * i / N)) / k) * sin (π * i / N) / N

/-- What `cos lθ` has over the sphere, before the round by `2π`. -/
lemma band (l : ℕ) (hl : l % 2 = 0) : ∫ θ in (0 : ℝ)..π, cos (l * θ) * sin θ = 1 / (l + 1) - 1 / ((l : ℝ) - 1) := by
  have h1 : (l : ℝ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : l ≠ 1)
  have h2 : (l : ℝ) + 1 ≠ 0 := by positivity
  have hd : ∀ θ ∈ Set.uIcc 0 π, HasDerivAt (fun θ => cos ((l - 1) * θ) / (2 * (l - 1)) - cos ((l + 1) * θ) / (2 * (l + 1))) (cos (l * θ) * sin θ) θ := fun θ _ => by
    have d : ∀ c : ℝ, HasDerivAt (fun θ => cos (c * θ)) (-sin (c * θ) * c) θ := fun c => by simpa using ((hasDerivAt_id θ).const_mul c).cos
    refine (((d (l - 1)).div_const _).sub ((d (l + 1)).div_const _)).congr_deriv ?_
    rw [sub_mul, add_mul, one_mul, sin_sub, sin_add]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  obtain ⟨m, rfl⟩ : ∃ m, l = 2 * m := ⟨l / 2, by omega⟩
  have c : cos (((2 * m : ℕ) : ℝ) * π) = 1 := by rw [cos_nat_mul_pi, pow_mul]; simp
  rw [sub_mul, add_mul, one_mul, cos_sub, cos_add, c, cos_pi, sin_pi]; simp only [mul_zero, cos_zero]
  field_simp; ring

/-- **The weights from pole to pole**: with them the sum over the rows is `∫₀^π cos(lθ) sin θ dθ` without error, for every even `l` that turns less than the
grid can hold, and 0 for odd ones, whose integral is 0 by symmetry. So `meanOver` is exact along the poles for every polynomial in `cos θ` of a degree up to
`N − 2`, which is 62 in the lab. -/
theorem rule_exact {N l : ℕ} (hN : N % 2 = 0) (hl : l + 2 ≤ N) :
    ∑ i ∈ range N, rule N i * cos (l * (π * i / N)) = if l % 2 = 0 then ∫ θ in (0 : ℝ)..π, cos (l * θ) * sin θ else 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have two : ∀ i ∈ range N, rule N i * cos (l * (π * i / N))
      = ∑ k ∈ (range N).filter fun k => k % 2 = 1, 2 / (N * k) * (sin (k * (π * i / N)) * (sin ((l + 1 : ℕ) * (π * i / N)) - sin ((l - 1 : ℝ) * (π * i / N)))) := fun i _ => by
    have : sin ((l + 1 : ℕ) * (π * i / N)) - sin ((l - 1 : ℝ) * (π * i / N)) = 2 * sin (π * i / N) * cos (l * (π * i / N)) := by
      push_cast; rw [add_mul, sub_mul, one_mul, sin_add, sin_sub]; ring
    rw [this, rule, mul_sum, sum_mul, sum_div, sum_mul]
    refine sum_congr rfl fun k _ => ?_
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [sum_congr rfl two, sum_comm]
  have one : ∀ k ∈ (range N).filter fun k => k % 2 = 1, ∑ i ∈ range N, 2 / (N * k) * (sin (k * (π * i / N)) * (sin ((l + 1 : ℕ) * (π * i / N)) - sin ((l - 1 : ℝ) * (π * i / N))))
      = (if k = l + 1 then 1 / (k : ℝ) else 0) - (if l = 0 then -(if k = 1 then 1 else 0) else if k = l - 1 then 1 / (k : ℝ) else 0) := fun k hk => by
    obtain ⟨hk1, hk2⟩ := mem_filter.1 hk
    have hk1 := mem_range.1 hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    rw [← mul_sum]
    simp only [mul_sub]
    rw [sum_sub_distrib, sine_sum (by omega) hk1 (by omega) (by omega), mul_sub]
    congr 1
    · split_ifs
      · field_simp
      · ring
    · by_cases l0 : l = 0
      · subst l0
        have : ∀ i ∈ range N, sin (k * (π * i / N)) * sin ((((0 : ℕ) : ℝ) - 1) * (π * i / N)) = -(sin (k * (π * i / N)) * sin ((1 : ℕ) * (π * i / N))) := fun i _ => by
          rw [Nat.cast_zero, zero_sub, neg_one_mul, sin_neg, Nat.cast_one, one_mul]; ring
        rw [sum_congr rfl this, sum_neg_distrib, sine_sum (by omega) hk1 one_pos (by omega), ite_eq_left rfl]
        split_ifs with h
        · subst h; push_cast; field_simp
        · ring
      · rw [ite_eq_right l0]
        by_cases l1 : l = 1
        · subst l1; simp; omega
        · have : ((l : ℝ) - 1) = ((l - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
          rw [this, sine_sum (by omega) hk1 (by omega) (by omega)]
          split_ifs
          · field_simp
          · ring
  rw [sum_congr rfl one, sum_sub_distrib]
  by_cases he : l % 2 = 0
  · rw [ite_eq_left he, band l he, sum_ite_eq' _ (l + 1), ite_eq_left (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩)]
    congr 1
    · push_cast; rfl
    · by_cases l0 : l = 0
      · subst l0
        have m1 : 1 ∈ (range N).filter fun k => k % 2 = 1 := mem_filter.2 ⟨mem_range.2 (by omega), rfl⟩
        simp only [ite_true]
        rw [sum_neg_distrib, sum_ite_eq' _ 1, ite_eq_left m1]; norm_num
      · simp only [ite_eq_right l0]
        rw [sum_ite_eq' _ (l - 1), ite_eq_left (mem_filter.2 ⟨mem_range.2 (by omega), by omega⟩), Nat.cast_sub (by omega), Nat.cast_one]
  · rw [ite_eq_right he, sum_eq_zero, sum_eq_zero, sub_zero]
    · intro k hk; rw [ite_eq_right (by omega), ite_eq_right]; have := (mem_filter.1 hk).2; omega
    · intro k hk; rw [ite_eq_right]; have := (mem_filter.1 hk).2; omega

end Rule

/-! ### Colours and lines -/

/-- `bright` in `spectra.js`: how bright a colour of red, green and blue light is. -/
noncomputable def bright (c : Fin 3 → ℝ) : ℝ := 0.2126 * c 0 + 0.7152 * c 1 + 0.0722 * c 2

/-- The last lines of `light`, from the colour `c` that the eye's curves give and the brightness `level`. -/
noncomputable def shown (c : Fin 3 → ℝ) (level : ℝ) : Fin 3 → ℝ :=
  let under := min (min (c 0) (min (c 1) (c 2))) 0
  let lifted := fun i => c i - under
  let k := level / bright lifted
  let scaled := fun i => lifted i * k
  let over := max (scaled 0) (max (scaled 1) (scaled 2))
  if 1 < over then fun i => level + (scaled i - level) * (1 - level) / (over - level) else scaled

/-- **`light` gives a colour that a screen can show**, from 0 to 1 in each part, and always as bright as `level` asks, though it mixes in white twice. -/
theorem light_shows (c : Fin 3 → ℝ) {level : ℝ} (h0 : 0 < level) (h1 : level < 1) (hc : 0 < bright fun i => c i - min (min (c 0) (min (c 1) (c 2))) 0) :
    (∀ i, 0 ≤ shown c level i ∧ shown c level i ≤ 1) ∧ bright (shown c level) = level := by
  set under := min (min (c 0) (min (c 1) (c 2))) 0 with hu
  have hlift : ∀ i, 0 ≤ c i - under := fun i => by
    rw [sub_nonneg]; refine (min_le_left _ _).trans ?_
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set k := level / bright fun i => c i - under with hk
  have hk0 : 0 < k := div_pos h0 hc
  set v : Fin 3 → ℝ := fun i => (c i - under) * k with hv
  have v0 : ∀ i, 0 ≤ v i := fun i => mul_nonneg (hlift i) hk0.le
  have vb : bright v = level := by
    have : bright v = (bright fun i => c i - under) * k := by simp only [bright, hv]; ring
    rw [this, hk, mul_div_cancel₀ _ hc.ne']
  set over := max (v 0) (max (v 1) (v 2)) with ho
  have vo : ∀ i, v i ≤ over := fun i => by
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have e : shown c level = if 1 < over then fun i => level + (v i - level) * (1 - level) / (over - level) else v := rfl
  rw [e]
  split_ifs with h
  · have hd : 0 < over - level := by linarith
    have r1 : (1 - level) / (over - level) ≤ 1 := by rw [div_le_one hd]; linarith
    have r0 : 0 < (1 - level) / (over - level) := div_pos (by linarith) hd
    have hr : (over - level) * ((1 - level) / (over - level)) = 1 - level := mul_div_cancel₀ _ hd.ne'
    simp only [mul_div_assoc]
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · nlinarith [v0 i, mul_nonneg (v0 i) r0.le]
    · nlinarith [mul_le_mul_of_nonneg_right (sub_le_sub_right (vo i) level) r0.le]
    · simp only [bright] at vb ⊢
      linear_combination ((1 - level) / (over - level)) * vb
  · exact ⟨fun i => ⟨v0 i, (vo i).trans (not_lt.1 h)⟩, vb⟩

/-- `darkness(thick)`. -/
noncomputable def darkness (thick : ℝ) : ℝ := if thick < 2 then 0 else 0.4 + 0.6 * min ((thick - 2) / 3) 1

/-- A line that is drawn is drawn from 0.4 to 1, and a thicker layer never makes it lighter. -/
theorem darkness_grows {s t : ℝ} (h : s ≤ t) : darkness s ≤ darkness t ∧ (darkness s = 0 ∨ 0.4 ≤ darkness s) ∧ darkness s ≤ 1 := by
  have one : ∀ t, darkness t ≤ 1 := fun t => by
    rw [darkness]; split_ifs
    · norm_num
    · linarith [min_le_right ((t - 2) / 3) 1]
  have low : ∀ t, 2 ≤ t → 0.4 ≤ darkness t := fun t ht => by
    rw [darkness, ite_eq_right (not_lt.2 ht)]
    have : 0 ≤ min ((t - 2) / 3) 1 := le_min (by linarith) zero_le_one
    linarith
  refine ⟨?_, ?_, one s⟩
  · by_cases hs : s < 2
    · rw [darkness, ite_eq_left hs, darkness]; split_ifs with ht
      · exact le_rfl
      · have := low t (not_lt.1 ht); rw [darkness, ite_eq_right ht] at this; linarith
    · have ht : ¬t < 2 := fun h' => hs (h.trans_lt h')
      rw [darkness, darkness, ite_eq_right hs, ite_eq_right ht]
      have : (s - 2) / 3 ≤ (t - 2) / 3 := by gcongr
      have := min_le_min_right 1 this
      linarith
  · by_cases hs : s < 2
    · left; rw [darkness, ite_eq_left hs]
    · right; exact low s (not_lt.1 hs)

/-- `apart`: the largest, over the lines `P` of a fingerprint, of the distance to the nearest line of the spectrum `S`. -/
noncomputable def apart (P S : Finset ℝ) (hP : P.Nonempty) (hS : S.Nonempty) : ℝ := P.sup' hP fun x => S.inf' hS fun y => |y - x|

/-- **It is within `d`** exactly if every line of the fingerprint has one of the spectrum as near as that. So it is 0 exactly if all of them are there. -/
theorem apart_zero {P S : Finset ℝ} (hP : P.Nonempty) (hS : S.Nonempty) (d : ℝ) :
    (apart P S hP hS ≤ d ↔ ∀ x ∈ P, ∃ y ∈ S, |y - x| ≤ d) ∧ (apart P S hP hS = 0 ↔ P ⊆ S) := by
  have h : ∀ d, apart P S hP hS ≤ d ↔ ∀ x ∈ P, ∃ y ∈ S, |y - x| ≤ d := fun d => by simp [apart, sup'_le_iff, inf'_le_iff]
  refine ⟨h d, ?_⟩
  have h0 : 0 ≤ apart P S hP hS := by
    obtain ⟨x, hx⟩ := hP
    exact (le_inf' hS _ fun y _ => abs_nonneg (y - x)).trans (le_sup' (fun x => S.inf' hS fun y => |y - x|) hx)
  rw [← h0.ge_iff_eq', h 0]
  constructor
  · intro H x hx
    obtain ⟨y, hy, hxy⟩ := H x hx
    rwa [← sub_eq_zero.1 (abs_nonpos_iff.1 hxy)]
  · exact fun H x hx => ⟨x, H hx, by simp⟩

end QMKitChecks.LabWaves
