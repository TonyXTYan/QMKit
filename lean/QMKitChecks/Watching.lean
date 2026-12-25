/-
A driven atom that is looked at again and again: `driven` and `population` in `python/qmkit/zeno.py` and in `js/qmkit.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# An atom that is watched stays where it is

A pulse that would turn the atom by `angle` in all is cut into `n` equal pieces, and after each somebody looks whether the atom is still in its first state. The
atom is followed here as it is: two amplitudes that each piece turns and each look projects, or a density matrix whose coherence each look takes away.

* `driven_eq` : what `driven` gives is the chance that every one of the `n` looks finds the first state.
* `population_eq` : what `population` gives is the chance to find it at the last look, whatever the others said.
* `driven_ge`, `driven_to_one`, `population_to_one` : `driven` is at least `1 − angle²/4n`, so both go to 1 as the looks get more.
* `driven_mono`, `population_mono` : up to a half turn, one more look never makes it less likely that the atom stays, for either.
-/

namespace QMKitChecks.Watching

open Real Matrix Filter Topology

/-- `driven(n, angle)`. -/
noncomputable def driven (n : ℕ) (angle : ℝ) : ℝ := cos (angle / (2 * n)) ^ (2 * n)

/-- `population(n, angle)`. -/
noncomputable def population (n : ℕ) (angle : ℝ) : ℝ := (1 + cos (angle / n) ^ n) / 2

/-! ### The atom itself -/

/-- A pulse on resonance that turns the atom by `θ`: `e^{−iθσ_x/2}`. -/
noncomputable def pulse (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![cos (θ / 2), -Complex.I * sin (θ / 2); -Complex.I * sin (θ / 2), cos (θ / 2)]

/-- A look that finds the first state keeps the first amplitude only. -/
def found : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- A look whose answer nobody keeps: the coherences go, the chances stay. -/
def looked (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![ρ 0 0, 0; 0, ρ 1 1]

theorem stay_amplitude (θ : ℝ) (n : ℕ) : (found * pulse θ) ^ n *ᵥ ![1, 0] = ![(cos (θ / 2) : ℂ) ^ n, 0] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]
    ext i; fin_cases i <;> simp [found, pulse, mulVec, dotProduct, Fin.sum_univ_two, pow_succ']

/-- **`driven` is the chance to be found in the first state at every look**: the weight of what is left after `n` pieces of the pulse and `n` looks. -/
theorem driven_eq (n : ℕ) (angle : ℝ) : driven n angle = ∑ i, ‖((found * pulse (angle / n)) ^ n *ᵥ ![1, 0]) i‖ ^ 2 := by
  rw [stay_amplitude, Fin.sum_univ_two]
  simp only [cons_val_zero, cons_val_one, norm_zero, norm_pow, Complex.norm_real, norm_eq_abs]
  rw [← pow_mul, mul_comm n 2, pow_mul, sq_abs, ← pow_mul, driven, show angle / n / 2 = angle / (2 * n) by rw [div_div, mul_comm]]
  simp

/-- One piece of the pulse and one look, on the density matrix. -/
noncomputable def round (θ : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := looked (pulse θ * ρ * (pulse θ)ᴴ)

/-- The two chances after one round, from those before it. -/
theorem round_chances (θ p q : ℝ) : round θ !![(p : ℂ), 0; 0, (q : ℂ)] =
    !![((cos (θ / 2) ^ 2 * p + sin (θ / 2) ^ 2 * q : ℝ) : ℂ), 0; 0, ((sin (θ / 2) ^ 2 * p + cos (θ / 2) ^ 2 * q : ℝ) : ℂ)] := by
  have hI := Complex.I_sq
  ext i j; fin_cases i <;> fin_cases j
  · simp [round, looked, pulse, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (-(sin (θ / 2) : ℂ) ^ 2 * q) * hI
  · simp [round, looked]
  · simp [round, looked]
  · simp [round, looked, pulse, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (-(sin (θ / 2) : ℂ) ^ 2 * p) * hI

theorem rounds (θ : ℝ) (n : ℕ) :
    (round θ)^[n] !![1, 0; 0, 0] = !![(((1 + cos θ ^ n) / 2 : ℝ) : ℂ), 0; 0, (((1 - cos θ ^ n) / 2 : ℝ) : ℂ)] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    have hc : cos θ = cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2 := by rw [← cos_two_mul']; ring_nf
    have h1 := sin_sq_add_cos_sq (θ / 2)
    rw [Function.iterate_succ_apply', ih, round_chances, pow_succ (cos θ),
      show cos (θ / 2) ^ 2 * ((1 + cos θ ^ n) / 2) + sin (θ / 2) ^ 2 * ((1 - cos θ ^ n) / 2) = (1 + cos θ ^ n * cos θ) / 2 by
        linear_combination (1 / 2) * h1 - cos θ ^ n / 2 * hc,
      show sin (θ / 2) ^ 2 * ((1 + cos θ ^ n) / 2) + cos (θ / 2) ^ 2 * ((1 - cos θ ^ n) / 2) = (1 - cos θ ^ n * cos θ) / 2 by
        linear_combination (1 / 2) * h1 + cos θ ^ n / 2 * hc]

/-- **`population` is the chance to be found in the first state at the last look**, after `n` rounds of a piece of the pulse and a look whose answer is not
kept. -/
theorem population_eq (n : ℕ) (angle : ℝ) : (population n angle : ℂ) = (round (angle / n))^[n] !![1, 0; 0, 0] 0 0 := by
  rw [rounds]; simp [population]

/-! ### More looks -/

/-- **How little is lost**: `n` looks leave at least `1 − angle²/4n`. -/
theorem driven_ge {n : ℕ} (hn : 0 < n) (angle : ℝ) : 1 - angle ^ 2 / (4 * n) ≤ driven n angle := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : sin (angle / (2 * n)) ^ 2 ≤ (angle / (2 * n)) ^ 2 := by
    rw [sq_le_sq]; exact abs_sin_le_abs
  have h2 := one_add_mul_le_pow (a := -sin (angle / (2 * n)) ^ 2) (by nlinarith [sin_sq_le_one (angle / (2 * n))]) n
  rw [driven, pow_mul, cos_sq', sub_eq_add_neg 1 (sin _ ^ 2)]
  refine le_trans ?_ h2
  have h3 := mul_le_mul_of_nonneg_left h1 hn'.le
  have e : (n : ℝ) * (angle / (2 * n)) ^ 2 = angle ^ 2 / (4 * n) := by field_simp; ring
  linarith

theorem driven_le (n : ℕ) (angle : ℝ) : driven n angle ≤ 1 := by
  rw [driven, pow_mul]; exact pow_le_one₀ (sq_nonneg _) (cos_sq_le_one _)

/-- **Watched all the time, the atom never leaves.** -/
theorem driven_to_one (angle : ℝ) : Tendsto (fun n => driven n angle) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => 1 - angle ^ 2 / 4 / (n : ℝ)) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ (Eventually.of_forall fun n => driven_le n angle)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_div]; exact driven_ge hn angle

/-- The last look alone finds the first state at least as often as all together do. -/
theorem driven_le_population (n : ℕ) (angle : ℝ) : driven n angle ≤ population n angle := by
  have hc : cos (angle / n) = 2 * cos (angle / (2 * n)) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; ring
  have h1 : (0 : ℝ) ≤ cos (angle / (2 * n)) ^ 2 := sq_nonneg _
  have h2 := cos_sq_le_one (angle / (2 * n))
  rw [driven, population, hc, pow_mul]
  clear hc
  generalize cos (angle / (2 * n)) ^ 2 = c at *
  -- The chance after one more round is `c` times the one before, and something on top for the atom that comes back.
  induction n with
  | zero => simp
  | succ n ih =>
    have h5 : (2 * c - 1) ^ n ≤ 1 := (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩))
    have h6 := mul_le_mul_of_nonneg_left ih h1
    have h7 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h5)
    rw [pow_succ', pow_succ']; linarith

theorem population_to_one (angle : ℝ) : Tendsto (fun n => population n angle) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (driven_to_one angle) tendsto_const_nhds (fun n => driven_le_population n angle) fun n => by
    have h : cos (angle / n) ^ n ≤ 1 := (le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))
    show population n angle ≤ 1
    rw [population]; linarith

/-- Cut once more, a turn keeps more: the cosine lies above its chord, and an arithmetic mean above the geometric one. -/
theorem cos_cut {n : ℕ} (hn : 0 < n) {y : ℝ} (h : |y / n| ≤ π / 2) : cos (y / n) ^ n ≤ cos (y / (n + 1 : ℕ)) ^ (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hc : 0 ≤ cos (y / n) := cos_nonneg_of_neg_pi_div_two_le_of_le h1 h2
  have ht : (0 : ℝ) ≤ n / (n + 1) := by positivity
  have hs : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have hts : (n : ℝ) / (n + 1) + 1 / (n + 1) = 1 := by field_simp
  have h3 := strictConcaveOn_cos_Icc.concaveOn.2 (show y / n ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨h1, h2⟩)
    (show (0 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by linarith [pi_pos], by linarith [pi_pos]⟩) ht hs hts
  simp only [smul_eq_mul, mul_zero, add_zero, cos_zero, mul_one] at h3
  have h4 := geom_mean_le_arith_mean2_weighted ht hs hc zero_le_one hts
  rw [one_rpow, mul_one, mul_one] at h4
  have e : (n : ℝ) / (n + 1) * (y / n) = y / (n + 1 : ℕ) := by push_cast; field_simp
  rw [e] at h3
  have h5 : (cos (y / n) ^ ((n : ℝ) / (n + 1))) ^ (n + 1) = cos (y / n) ^ n := by
    rw [← rpow_natCast, ← rpow_mul hc, ← rpow_natCast]; congr 1; push_cast; field_simp
  rw [← h5]
  exact pow_le_pow_left₀ (rpow_nonneg hc _) (h4.trans h3) _

/-- **One more look never makes it less likely that every look finds the atom**, as long as the pulse is a half turn at most. -/
theorem driven_mono {n : ℕ} (hn : 0 < n) {angle : ℝ} (h : |angle| ≤ π) : driven n angle ≤ driven (n + 1) angle := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : |angle / 2 / n| ≤ π / 2 := by
    rw [abs_div, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (by linarith : (0 : ℝ) < n)]
    exact (div_le_self (by positivity) hn').trans (by linarith)
  have h2 := cos_cut hn h1
  have h3 : 0 ≤ cos (angle / 2 / n) := cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 h1).1 (abs_le.1 h1).2
  have e (m : ℕ) : driven m angle = (cos (angle / 2 / m) ^ m) ^ 2 := by rw [driven, div_div, ← pow_mul, mul_comm m 2]
  rw [e, e]
  exact pow_le_pow_left₀ (pow_nonneg h3 _) h2 2

/-- **Nor that the last look does.** -/
theorem population_mono {n : ℕ} (hn : 0 < n) {angle : ℝ} (h : |angle| ≤ π) : population n angle ≤ population (n + 1) angle := by
  rw [population, population]
  suffices cos (angle / n) ^ n ≤ cos (angle / (n + 1 : ℕ)) ^ (n + 1) by linarith
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · refine cos_cut hn ?_
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h1
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < n)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) two_pos h2).trans (by linarith)
  · -- One look or two: `cos θ = 2 cos²(θ/2) − 1`.
    obtain rfl : n = 1 := by omega
    have h2 : cos (angle / (1 : ℕ)) = 2 * cos (angle / (1 + 1 : ℕ)) ^ 2 - 1 := by rw [← cos_two_mul]; congr 1; push_cast; ring
    have h3 := cos_sq_le_one (angle / (1 + 1 : ℕ))
    rw [pow_one, h2]; linarith

end QMKitChecks.Watching
