/-
Grover's search with other turns than half ones, and with steps that go wrong: `Turned` and `slipping` in `demos/grover.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A search that never misses

Each step turns the phase of the right places by `φ` and not by half a turn, and then that of all that differs from the even start by `−φ`. The lab follows two numbers,
the part `rest` on the wrong places and the part `marked` on the right ones.

* `places_right` : the two numbers are what such steps do to a state with one amplitude for each of `N` places.
* `length_kept` : no chance is lost.
* `rest_right`, `success_right` : with `sin β = √(M/N) · sin(φ/2)` **the part on the wrong places after `k` steps is `√(1 − M/N) · cos((2k + 1)β)/cos β`**. So the search
  goes as with half turns, but with the smaller angle `β`.
* `never_misses` : and if `(2k + 1)β` is a quarter turn, `k` steps find a right place for certain.
* `slips` : if each step has the chance `slip` to leave all places alike and without phase, the chance to be right is `(1 − slip)ᵏ` of what it was, and `M/N` for the rest.
-/

namespace QMKitChecks.Turned

open Finset ComplexConjugate

/-! ### The two numbers -/

/-- `#turned` with both turns: `c` and `s` are the cosine and the sine of `angle`, and `f = e^{iφ}`. -/
noncomputable def step (c s : ℝ) (f : ℂ) (ψ : ℂ × ℂ) : ℂ × ℂ :=
  let m := f * ψ.2
  let even := c * ψ.1 + s * m
  (c * even + conj f * (ψ.1 - c * even), s * even + conj f * (m - s * even))

/-- `states[k]`. -/
noncomputable def run (c s : ℝ) (f : ℂ) : ℕ → ℂ × ℂ
  | 0 => (c, s)
  | k + 1 => step c s f (run c s f k)

variable {c s : ℝ} {f : ℂ}

theorem length_step (h : c ^ 2 + s ^ 2 = 1) (hf : f * conj f = 1) (ψ : ℂ × ℂ) :
    ‖(step c s f ψ).1‖ ^ 2 + ‖(step c s f ψ).2‖ ^ 2 = ‖ψ.1‖ ^ 2 + ‖ψ.2‖ ^ 2 := by
  have hz (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_add, hz, hz, hz, hz]
  simp only [step, map_add, map_mul, map_sub, Complex.conj_conj, Complex.conj_ofReal]
  generalize conj f = g at *
  generalize conj ψ.1 = u at *
  generalize conj ψ.2 = v at *
  linear_combination ((c * ψ.1 + s * (f * ψ.2)) * (c * u + s * (g * v)) * (1 + f * g - f - g)) * h' +
    (ψ.1 * u + f * ψ.2 * (g * v) - (c * ψ.1 + s * (f * ψ.2)) * (c * u + s * (g * v)) + ψ.2 * v) * hf

/-- **No chance is lost** on the way. -/
theorem length_kept (h : c ^ 2 + s ^ 2 = 1) (hf : f * conj f = 1) (k : ℕ) : ‖(run c s f k).1‖ ^ 2 + ‖(run c s f k).2‖ ^ 2 = 1 := by
  induction k with
  | zero => simp only [run, Complex.norm_real, Real.norm_eq_abs, sq_abs]; exact h
  | succ k ih => rw [run, length_step h hf, ih]

/-- Two steps on, the part on the wrong places goes by the trace of one step. -/
theorem two_steps (h : c ^ 2 + s ^ 2 = 1) (hf : f * conj f = 1) (ψ : ℂ × ℂ) :
    (step c s f (step c s f ψ)).1 = (2 - s ^ 2 * (2 - f - conj f)) * (step c s f ψ).1 - ψ.1 := by
  have h' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  simp only [step]
  generalize conj f = g at *
  obtain ⟨r, m⟩ := ψ
  linear_combination (c ^ 2 * g ^ 2 * r - 2 * c ^ 2 * g * r + c ^ 2 * r + c * f * g ^ 2 * m * s - 2 * c * f * g * m * s + c * f * m * s + f * g ^ 2 * r * s ^ 2 -
      f * g * r * s ^ 2 - g ^ 2 * r - g * r * s ^ 2 + 2 * g * r + r * s ^ 2 - r) * h' +
    (c * f * g * m * s ^ 3 - c * f * g * m * s - c * f * m * s ^ 3 + c * f * m * s - g * r * s ^ 4 + g * r * s ^ 2 + r * s ^ 4 - 2 * r * s ^ 2) * hf

/-! ### How far a step goes -/

/-- The angle that goes with a turn of the phases by `φ`: `sin β = s · sin(φ/2)`. The lab's `each`, `2 asin(sin 2θ · sin(φ/2))`, is a little more than the `2β` of a step. -/
noncomputable def angle (s φ : ℝ) : ℝ := Real.arcsin (s * Real.sin (φ / 2))

/-- **What is left on the wrong places after `k` steps**: `c · cos((2k + 1)β)/cos β`, a real number. -/
theorem rest_right (hc : 0 < c) (hs : 0 ≤ s) (h : c ^ 2 + s ^ 2 = 1) (φ : ℝ) (k : ℕ) :
    (run c s (Complex.exp (φ * Complex.I)) k).1 = ((c * Real.cos ((2 * k + 1 : ℕ) * angle s φ) / Real.cos (angle s φ) : ℝ) : ℂ) := by
  set f := Complex.exp (φ * Complex.I) with hf0
  set β := angle s φ with hβ
  have hs1 : s < 1 := by nlinarith
  have hsin : Real.sin β = s * Real.sin (φ / 2) := by
    have h1 := Real.neg_one_le_sin (φ / 2); have h2 := Real.sin_le_one (φ / 2)
    exact Real.sin_arcsin (by nlinarith) (by nlinarith)
  have hcos : Real.cos β ≠ 0 := by
    intro h0
    have h1 := Real.sin_sq_add_cos_sq β
    have h2 := Real.sin_sq_le_one (φ / 2)
    rw [h0, hsin] at h1
    nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_left h2 (sq_nonneg s)]
  have hconj : conj f = Complex.exp (-(φ * Complex.I)) := by rw [hf0, ← Complex.exp_conj]; simp
  have hf : f * conj f = 1 := by rw [hconj, hf0, ← Complex.exp_add]; simp
  have hsum : f + conj f = ((2 * Real.cos φ : ℝ) : ℂ) := by rw [Complex.add_conj, hf0, Complex.exp_ofReal_mul_I_re]
  have trace : (2 - (s : ℂ) ^ 2 * (2 - f - conj f)) = ((2 * Real.cos (2 * β) : ℝ) : ℂ) := by
    have e1 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have := Real.cos_two_mul' (φ / 2); rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this; linear_combination this + Real.sin_sq_add_cos_sq (φ / 2)
    have e2 : Real.cos (2 * β) = 1 - 2 * Real.sin β ^ 2 := by linear_combination Real.cos_two_mul' β + Real.sin_sq_add_cos_sq β
    rw [show (2 - f - conj f : ℂ) = 2 - (f + conj f) by ring, hsum, e1, e2, hsin]; push_cast; ring
  have key : ∀ k, (run c s f k).1 = ((c * Real.cos ((2 * k + 1 : ℕ) * β) / Real.cos β : ℝ) : ℂ) ∧
      (run c s f (k + 1)).1 = ((c * Real.cos ((2 * (k + 1) + 1 : ℕ) * β) / Real.cos β : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp only [run]; norm_num [hcos]
      · have h' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
        have e3 : Real.cos ((2 * (0 + 1) + 1 : ℕ) * β) = Real.cos β * (2 * Real.cos (2 * β) - 1) := by
          rw [show ((2 * (0 + 1) + 1 : ℕ) : ℝ) * β = 3 * β by push_cast; ring, Real.cos_three_mul, Real.cos_two_mul]; ring
        have e4 : c * (Real.cos β * (2 * Real.cos (2 * β) - 1)) / Real.cos β = c * (2 * Real.cos (2 * β) - 1) := by field_simp
        rw [e3, e4, run, run]
        simp only [step]
        push_cast at trace ⊢
        linear_combination (c : ℂ) * trace + (c * (1 - conj f)) * h' - (c : ℂ) * s ^ 2 * hf
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e5 : Real.cos ((2 * (k + 1 + 1) + 1 : ℕ) * β) = 2 * Real.cos (2 * β) * Real.cos ((2 * (k + 1) + 1 : ℕ) * β) - Real.cos ((2 * k + 1 : ℕ) * β) := by
        have a : ((2 * (k + 1 + 1) + 1 : ℕ) : ℝ) * β = (2 * (k + 1) + 1 : ℕ) * β + 2 * β := by push_cast; ring
        have b : ((2 * k + 1 : ℕ) : ℝ) * β = (2 * (k + 1) + 1 : ℕ) * β - 2 * β := by push_cast; ring
        rw [a, b, Real.cos_add, Real.cos_sub]; ring
      have e6 := two_steps h hf (run c s f k)
      rw [trace, show step c s f (run c s f k) = run c s f (k + 1) from rfl, ih.1, ih.2] at e6
      rw [run, e6, e5]; push_cast; ring
  exact (key k).1

/-- **The chance to be right after `k` steps.** `success` is the square of the part on the right places. -/
theorem success_right (hc : 0 < c) (hs : 0 ≤ s) (h : c ^ 2 + s ^ 2 = 1) (φ : ℝ) (k : ℕ) :
    ‖(run c s (Complex.exp (φ * Complex.I)) k).2‖ ^ 2 = 1 - c ^ 2 * Real.cos ((2 * k + 1 : ℕ) * angle s φ) ^ 2 / Real.cos (angle s φ) ^ 2 := by
  have hf : Complex.exp (φ * Complex.I) * conj (Complex.exp (φ * Complex.I)) = 1 := by rw [← Complex.exp_conj, ← Complex.exp_add]; simp
  have := length_kept h hf k
  rw [rest_right hc hs h, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow] at this
  linarith

/-- **At the angle where a whole number of steps fits, the search never misses.** For one right place of 16 that is `φ = 125.7°` with 3 steps, the lab's preset. -/
theorem never_misses (hc : 0 < c) (hs : 0 ≤ s) (h : c ^ 2 + s ^ 2 = 1) (φ : ℝ) (k : ℕ) (fits : (2 * k + 1 : ℕ) * angle s φ = Real.pi / 2) :
    ‖(run c s (Complex.exp (φ * Complex.I)) k).2‖ ^ 2 = 1 := by
  rw [success_right hc hs h, fits]; simp

/-! ### The places themselves -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One amplitude for each place, from the two numbers: `amplitudes`. -/
noncomputable def spread (marks : Finset ι) (ψ : ℂ × ℂ) (i : ι) : ℂ :=
  if i ∈ marks then ψ.2 / (√(#marks : ℝ) : ℝ) else ψ.1 / (√((Fintype.card ι : ℝ) - #marks) : ℝ)

/-- A step on all places: the right ones get the phase `φ`, and then what differs from the mean the phase `−φ`. -/
noncomputable def search (marks : Finset ι) (f : ℂ) (v : ι → ℂ) (i : ι) : ℂ :=
  let w := fun i => if i ∈ marks then f * v i else v i
  let mean := (∑ i, w i) / Fintype.card ι
  mean + conj f * (w i - mean)

/-- **The two numbers are what the steps do to all places**, for `c = √(1 − M/N)` and `s = √(M/N)`. -/
theorem places_right (marks : Finset ι) (h0 : 0 < #marks) (h1 : #marks < Fintype.card ι) (f : ℂ) (ψ : ℂ × ℂ) :
    search marks f (spread marks ψ) = spread marks (step √(((Fintype.card ι : ℝ) - #marks) / Fintype.card ι) √((#marks : ℝ) / Fintype.card ι) f ψ) := by
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  set M : ℝ := (#marks : ℝ) with hM
  have hM0 : 0 < M := by rw [hM]; exact_mod_cast h0
  have hR0 : 0 < N - M := by rw [hM, hN, sub_pos]; exact_mod_cast h1
  have hN0 : 0 < N := by linarith
  have a2 : ((√M : ℝ) : ℂ) ^ 2 = M := by rw [← Complex.ofReal_pow, Real.sq_sqrt hM0.le]
  have b2 : ((√(N - M) : ℝ) : ℂ) ^ 2 = N - M := by rw [← Complex.ofReal_pow, Real.sq_sqrt hR0.le]; push_cast; rfl
  have n2 : ((√N : ℝ) : ℂ) ^ 2 = N := by rw [← Complex.ofReal_pow, Real.sq_sqrt hN0.le]
  have a0 : ((√M : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hM0).ne'
  have b0 : ((√(N - M) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hR0).ne'
  have n0 : ((√N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hN0).ne'
  have hsum : (∑ i, if i ∈ marks then f * spread marks ψ i else spread marks ψ i) = (√M : ℝ) * (f * ψ.2) + (√(N - M) : ℝ) * ψ.1 := by
    have e (i : ι) : (if i ∈ marks then f * spread marks ψ i else spread marks ψ i) =
        if i ∈ marks then f * (ψ.2 / (√M : ℝ)) else ψ.1 / (√(N - M) : ℝ) := by by_cases h : i ∈ marks <;> simp [spread, h, hN, hM]
    have card : (#(univ.filter fun i => i ∉ marks) : ℂ) = N - M := by
      have := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => i ∈ marks)
      rw [filter_mem_eq_inter, univ_inter, card_univ] at this
      have : ((#marks + #(univ.filter fun i => i ∉ marks) : ℕ) : ℂ) = (Fintype.card ι : ℕ) := by rw [this]
      rw [hN, hM]; push_cast at this ⊢; linear_combination this
    simp only [e]
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card, filter_mem_eq_inter, univ_inter, show ((#marks : ℕ) : ℂ) = M by rw [hM]; push_cast; rfl, ← b2, ← a2]
    field_simp
  have hc : ((√((N - M) / N) : ℝ) : ℂ) = (√(N - M) : ℝ) / (√N : ℝ) := by rw [Real.sqrt_div hR0.le]; push_cast; rfl
  have hs : ((√(M / N) : ℝ) : ℂ) = (√M : ℝ) / (√N : ℝ) := by rw [Real.sqrt_div hM0.le]; push_cast; rfl
  funext i
  have hcard : ((Fintype.card ι : ℕ) : ℂ) = (√N : ℝ) ^ 2 := by rw [n2, hN]; push_cast; rfl
  have v : search marks f (spread marks ψ) i = ((√M : ℝ) * (f * ψ.2) + (√(N - M) : ℝ) * ψ.1) / (√N : ℝ) ^ 2 +
      conj f * ((if i ∈ marks then f * spread marks ψ i else spread marks ψ i) - ((√M : ℝ) * (f * ψ.2) + (√(N - M) : ℝ) * ψ.1) / (√N : ℝ) ^ 2) := by
    simp only [search]; rw [hsum, hcard]
  rw [v]
  by_cases h : i ∈ marks
  · simp only [ite_eq_left h, spread, step, hc, hs, ← hM, ← hN]
    field_simp
    ring
  · simp only [ite_eq_right h, spread, step, hc, hs, ← hM, ← hN]
    field_simp
    ring

/-! ### Steps that go wrong -/

/-- The density matrix after `k` steps of which each, with the chance `slip`, leaves all places alike and without phase. -/
noncomputable def slipped (U ρ : Matrix ι ι ℂ) (slip : ℝ) : ℕ → Matrix ι ι ℂ
  | 0 => ρ
  | k + 1 => ((1 - slip : ℝ) : ℂ) • (U * slipped U ρ slip k * U.conjTranspose) + ((slip / Fintype.card ι : ℝ) : ℂ) • 1

/-- **`slipping` has the chance to be right**: `(1 − slip)ᵏ` of the runs went as if nothing had happened, and all others find any place, right ones with `M/N`. The steps change
nothing about a mixture of all places. -/
theorem slips {U : Matrix ι ι ℂ} (hU : U * U.conjTranspose = 1) (ρ : Matrix ι ι ℂ) (slip : ℝ) (marks : Finset ι) (k : ℕ) :
    ∑ i ∈ marks, slipped U ρ slip k i i = ((1 - slip : ℝ) : ℂ) ^ k * ∑ i ∈ marks, (U ^ k * ρ * (U ^ k).conjTranspose) i i +
      (1 - ((1 - slip : ℝ) : ℂ) ^ k) * ((#marks : ℂ) / Fintype.card ι) := by
  have key : slipped U ρ slip k = ((1 - slip : ℝ) : ℂ) ^ k • (U ^ k * ρ * (U ^ k).conjTranspose) +
      ((1 - ((1 - slip : ℝ) : ℂ) ^ k) * (1 / Fintype.card ι)) • 1 := by
    induction k with
    | zero => simp [slipped]
    | succ k ih =>
      have e : U * (U ^ k * ρ * (U ^ k).conjTranspose) * U.conjTranspose = U ^ (k + 1) * ρ * (U ^ (k + 1)).conjTranspose := by
        rw [pow_succ' U k, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [slipped, ih, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU,
        smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
      congr 2
      · rw [pow_succ']
      · push_cast; ring
  rw [key]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

end QMKitChecks.Turned
