/-
An atom and light that trade a quantum: `mix`, `#turn`, `#draw` and `revival` in `demos/jaynes-cummings.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The pair at any time, and when it comes back

With nothing lost, an excited atom with `k` photons only ever trades places with an atom at rest and `k + 1`. The lab turns the two rows, and then the two columns, of the pair's
density matrix by one small matrix. The coupling is 1, `Δ` is the detuning, and energies are counted from the middle of each pair.

* `turn_start`, `turn_moves` : that matrix solves the Schrödinger equation of the two states, from 1 on, and `turn_keeps` : it is unitary.
* `alone_moves` : what has nothing to trade with, the atom at rest in the dark, only turns its phase, at the same count of energies.
* `curve_right` : the line of the chart is the chance of the excited state that this matrix gives, for any state of the two.
* `revival_near` : at the time `π√(4(n + 1) + Δ²)` the swings with `n` photons and with one more, or one less, are one whole turn apart but for a share `1/(4(n + 1) + Δ²)` of a turn,
  or `1/(4n + Δ²)`. A cat that only has every other number is back after half of it: `revival_cat`.
-/

namespace QMKitChecks.Swings

open Matrix ComplexConjugate

/-- `rabiOf`, in units of the coupling: how fast the pair with `k` photons swings. -/
noncomputable def rate (Δ : ℝ) (k : ℕ) : ℝ := √(Δ ^ 2 + 4 * (k + 1))

theorem rate_sq (Δ : ℝ) (k : ℕ) : rate Δ k ^ 2 = Δ ^ 2 + 4 * (k + 1) := Real.sq_sqrt (by positivity)

theorem rate_pos (Δ : ℝ) (k : ℕ) : 0 < rate Δ k := Real.sqrt_pos.2 (by positivity)

/-- `mix` with the numbers that `#turn` gives it: the excited atom first. `A = c + i·s`, `B = i·beta`, and the second row has `B` and `A*`. -/
noncomputable def turn (Δ : ℝ) (k : ℕ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c := Real.cos (rate Δ k * t / 2)
  let s := Real.sin (rate Δ k * t / 2) * Δ / rate Δ k
  let beta := -2 * Real.sin (rate Δ k * t / 2) * √(k + 1) / rate Δ k
  !![(c : ℂ) + Complex.I * s, Complex.I * beta; Complex.I * beta, (c : ℂ) - Complex.I * s]

/-- The two states' energies and what couples them, over `ħg`. -/
noncomputable def energy (Δ : ℝ) (k : ℕ) : Matrix (Fin 2) (Fin 2) ℂ := !![-(Δ : ℂ) / 2, (√(k + 1) : ℝ); (√(k + 1) : ℝ), (Δ : ℂ) / 2]

theorem turn_start (Δ : ℝ) (k : ℕ) : turn Δ k 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turn]

/-- **The rows and columns are turned as the Schrödinger equation has it**: `i dU/dt = H U`, entry by entry. -/
theorem turn_moves (Δ : ℝ) (k : ℕ) (t : ℝ) (i j : Fin 2) : HasDerivAt (fun t => turn Δ k t i j) (-Complex.I * (energy Δ k * turn Δ k t) i j) t := by
  have hr := rate_pos Δ k
  have hr2 := rate_sq Δ k
  have hq : √((k : ℝ) + 1) ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  set r := rate Δ k with hrdef
  set q := √((k : ℝ) + 1)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h0 : HasDerivAt (fun t : ℝ => r * t / 2) (r / 2) t := by simpa using ((hasDerivAt_id t).const_mul r).div_const 2
  have hc := (h0.cos).ofReal_comp
  have hs := (h0.sin).ofReal_comp
  have hI := Complex.I_sq
  have e2 : (r : ℂ) ^ 2 = (Δ : ℂ) ^ 2 + 4 * (q : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, hr2, ← hq]; push_cast; ring
  have a (z : ℂ) : HasDerivAt (fun t : ℝ => (Real.cos (r * t / 2) : ℂ) + z * (Real.sin (r * t / 2) : ℂ)) (-(Real.sin (r * t / 2) : ℂ) * (r / 2) + z * ((Real.cos (r * t / 2) : ℂ) * (r / 2))) t := by
    refine (hc.add (hs.const_mul z)).congr_deriv ?_
    push_cast; ring
  have b (z : ℂ) : HasDerivAt (fun t : ℝ => z * (Real.sin (r * t / 2) : ℂ)) (z * ((Real.cos (r * t / 2) : ℂ) * (r / 2))) t := by
    refine (hs.const_mul z).congr_deriv ?_
    push_cast; ring
  fin_cases i <;> fin_cases j
  · refine ((a (Complex.I * Δ / r)).congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
    · simp [turn, ← hrdef, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    · simp [turn, energy, Matrix.mul_apply, Fin.sum_univ_two, ← hrdef, -Complex.ofReal_cos, -Complex.ofReal_sin]
      field_simp
      linear_combination (-(Real.sin (r * t / 2) : ℂ)) * e2 - (Real.sin (r * t / 2) : ℂ) * (Δ ^ 2 + 4 * q ^ 2) * hI
  · refine ((b (Complex.I * (-2 * q / r))).congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
    · simp [turn, ← hrdef, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    · simp [turn, energy, Matrix.mul_apply, Fin.sum_univ_two, ← hrdef, -Complex.ofReal_cos, -Complex.ofReal_sin]
      field_simp; ring
  · refine ((b (Complex.I * (-2 * q / r))).congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
    · simp [turn, ← hrdef, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    · simp [turn, energy, Matrix.mul_apply, Fin.sum_univ_two, ← hrdef, -Complex.ofReal_cos, -Complex.ofReal_sin]
      field_simp; ring
  · refine ((a (-(Complex.I * Δ / r))).congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
    · simp [turn, ← hrdef, -Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    · simp [turn, energy, Matrix.mul_apply, Fin.sum_univ_two, ← hrdef, -Complex.ofReal_cos, -Complex.ofReal_sin]
      field_simp
      linear_combination (-(Real.sin (r * t / 2) : ℂ)) * e2 - (Real.sin (r * t / 2) : ℂ) * (Δ ^ 2 + 4 * q ^ 2) * hI

/-- **It is unitary**, so nothing is lost. -/
theorem turn_keeps (Δ : ℝ) (k : ℕ) (t : ℝ) : (turn Δ k t).conjTranspose * turn Δ k t = 1 := by
  have hr0 : (rate Δ k : ℂ) ≠ 0 := by exact_mod_cast (rate_pos Δ k).ne'
  have hq : √((k : ℝ) + 1) ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  have e2 : (rate Δ k : ℂ) ^ 2 = (Δ : ℂ) ^ 2 + 4 * ((√((k : ℝ) + 1) : ℝ) : ℂ) ^ 2 := by
    have hq' : ((√((k : ℝ) + 1) : ℝ) : ℂ) ^ 2 = k + 1 := by exact_mod_cast hq
    rw [← Complex.ofReal_pow, rate_sq, hq']; push_cast; ring
  have c2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  have e1 : (Real.sin (rate Δ k * t / 2) : ℂ) ^ 2 + (Real.cos (rate Δ k * t / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq _
  have hI := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, Matrix.mul_apply, Fin.sum_univ_two, c2, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    generalize (Real.sin (rate Δ k * t / 2) : ℂ) = S at * <;> generalize (Real.cos (rate Δ k * t / 2) : ℂ) = C at * <;> field_simp
  · linear_combination (rate Δ k : ℂ) ^ 2 * e1 - S ^ 2 * e2 - S ^ 2 * (Δ ^ 2 + 4 * ((√((k : ℝ) + 1) : ℝ) : ℂ) ^ 2) * hI
  · ring
  · ring
  · linear_combination (rate Δ k : ℂ) ^ 2 * e1 - S ^ 2 * e2 - S ^ 2 * (Δ ^ 2 + 4 * ((√((k : ℝ) + 1) : ℝ) : ℂ) ^ 2) * hI

/-- **What has nothing to trade with**: `mix` with `[cos(Δt/2), sin(Δt/2), 0]` gives the atom at rest in the dark the phase of the energy `Δ/2`, as in every other pair. -/
theorem alone_moves (Δ t : ℝ) : HasDerivAt (fun t : ℝ => (Real.cos (Δ * t / 2) : ℂ) - Complex.I * (Real.sin (Δ * t / 2) : ℂ))
    (-Complex.I * (Δ / 2) * ((Real.cos (Δ * t / 2) : ℂ) - Complex.I * (Real.sin (Δ * t / 2) : ℂ))) t := by
  have h0 : HasDerivAt (fun t : ℝ => Δ * t / 2) (Δ / 2) t := by simpa using ((hasDerivAt_id t).const_mul Δ).div_const 2
  refine ((h0.cos).ofReal_comp.sub ((h0.sin).ofReal_comp.const_mul Complex.I)).congr_deriv ?_
  push_cast
  linear_combination (-(Δ : ℂ) / 2 * (Complex.sin (Δ * t / 2))) * Complex.I_sq

/-- One pair's part of the chart, as `#draw` has it: `up` and `down` are the chances at the start and `x + iy` what the density matrix has between the two. -/
noncomputable def curve (Δ : ℝ) (k : ℕ) (up down x y t : ℝ) : ℝ :=
  let d := Δ / rate Δ k
  let b := 2 * √(k + 1) / rate Δ k
  let c := Real.cos (rate Δ k / 2 * t)
  let s := Real.sin (rate Δ k / 2 * t)
  up * c * c + (up * d * d + down * b * b - 2 * d * b * x) * s * s + -2 * b * y * s * c

/-- **The line of the chart is the chance to find the atom excited**, from the turned density matrix. -/
theorem curve_right (Δ : ℝ) (k : ℕ) (up down x y t : ℝ) :
    (turn Δ k t * !![(up : ℂ), x + Complex.I * y; x - Complex.I * y, (down : ℂ)] * (turn Δ k t).conjTranspose) 0 0 = curve Δ k up down x y t := by
  have hI := Complex.I_sq
  have c2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  rw [curve]
  simp only [show rate Δ k / 2 * t = rate Δ k * t / 2 by ring]
  simp [turn, Matrix.mul_apply, Fin.sum_univ_two, c2, -Complex.ofReal_cos, -Complex.ofReal_sin]
  generalize (Real.sin (rate Δ k * t / 2) : ℂ) = S at *
  generalize (Real.cos (rate Δ k * t / 2) : ℂ) = C at *
  generalize ((√((k : ℝ) + 1) : ℝ) : ℂ) = q at *
  generalize (rate Δ k : ℂ) = r at *
  simp only [div_eq_mul_inv]
  generalize r⁻¹ = w at *
  ring_nf
  simp only [hI]
  ring

/-- `revival`, for `n` photons on average. -/
noncomputable def revival (Δ : ℝ) (n : ℕ) : ℝ := Real.pi * √(4 * (n + 1) + Δ * Δ)

theorem revival_rate (Δ : ℝ) (n : ℕ) : revival Δ n = Real.pi * rate Δ n := by rw [revival, rate]; congr 2; ring

theorem rate_gap (Δ : ℝ) (n : ℕ) : (rate Δ (n + 1) - rate Δ n) * (rate Δ (n + 1) + rate Δ n) = 4 := by
  have h1 := rate_sq Δ (n + 1); have h2 := rate_sq Δ n
  push_cast at h1
  linear_combination h1 - h2

theorem rate_grows (Δ : ℝ) (n : ℕ) : rate Δ n < rate Δ (n + 1) := by
  have h := rate_gap Δ n; have := rate_pos Δ n; have := rate_pos Δ (n + 1)
  by_contra hc
  nlinarith

/-- **At the revival the neighbours are one whole turn apart**, `2π`, but for a small share of a turn: the swing with one photon more lags by at most `2π/Ω²`, with
`Ω² = 4(n + 1) + Δ²`, and the one with one less leads by at most `2π/Ω'²`, with its own `Ω'² = 4n + Δ²`. So the more photons, the sharper the revival. -/
theorem revival_near (Δ : ℝ) (n : ℕ) :
    2 * Real.pi - 2 * Real.pi / rate Δ n ^ 2 ≤ (rate Δ (n + 1) - rate Δ n) * revival Δ n ∧ (rate Δ (n + 1) - rate Δ n) * revival Δ n ≤ 2 * Real.pi ∧
      2 * Real.pi ≤ (rate Δ (n + 1) - rate Δ n) * revival Δ (n + 1) ∧ (rate Δ (n + 1) - rate Δ n) * revival Δ (n + 1) ≤ 2 * Real.pi + 2 * Real.pi / rate Δ n ^ 2 := by
  have hp := Real.pi_pos
  have hg := rate_gap Δ n
  have h0 := rate_pos Δ n
  have hm := rate_grows Δ n
  rw [revival_rate, revival_rate]
  set a := rate Δ n
  set b := rate Δ (n + 1)
  -- the gap itself is at most 2/a
  have hd : (b - a) * a ≤ 2 := by nlinarith
  have hd2 : (b - a) ^ 2 * a ^ 2 ≤ 4 := by nlinarith [mul_pos (sub_pos.2 hm) h0]
  have e1 : (b - a) * a = 2 - (b - a) ^ 2 / 2 := by linear_combination hg / 2
  have e2 : (b - a) * b = 2 + (b - a) ^ 2 / 2 := by linear_combination hg / 2
  have small : (b - a) ^ 2 / 2 ≤ 2 / a ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2 : 2 * Real.pi / a ^ 2 = Real.pi * (2 / a ^ 2) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2]; nlinarith [mul_le_mul_of_nonneg_left small hp.le]
  · nlinarith [mul_nonneg hp.le (sq_nonneg (b - a))]
  · nlinarith [mul_nonneg hp.le (sq_nonneg (b - a))]
  · rw [h2]; nlinarith [mul_le_mul_of_nonneg_left small hp.le]

/-- **A cat with only every other number comes back in half the time**: two steps of the number are a whole turn then, within the same bounds. -/
theorem revival_cat (Δ : ℝ) (n : ℕ) :
    2 * Real.pi - 2 * Real.pi / rate Δ n ^ 2 ≤ (rate Δ (n + 2) - rate Δ n) * (revival Δ (n + 1) / 2) ∧
      (rate Δ (n + 2) - rate Δ n) * (revival Δ (n + 1) / 2) ≤ 2 * Real.pi + 2 * Real.pi / rate Δ n ^ 2 := by
  obtain ⟨-, -, h1, h2⟩ := revival_near Δ n
  obtain ⟨h3, h4, -, -⟩ := revival_near Δ (n + 1)
  have hp := Real.pi_pos
  have h0 := rate_pos Δ n
  have hm := rate_grows Δ n
  have h5 : 2 * Real.pi / rate Δ (n + 1) ^ 2 ≤ 2 * Real.pi / rate Δ n ^ 2 := by gcongr
  have h6 : 0 ≤ 2 * Real.pi / rate Δ n ^ 2 := by positivity
  constructor <;> nlinarith

end QMKitChecks.Swings
