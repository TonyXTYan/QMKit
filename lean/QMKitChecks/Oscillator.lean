/-
The recurrence in `Harmonic.psi` gives the states of the oscillator: they solve its equation, are normalised and orthogonal, and have the matrix elements that
`x_matrix` gives.
-/
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The oscillator's recurrence

`Harmonic.psi` in `python/qmkit/wells.py` carries two neighbours from one level to the next, starting from 0 and 1, and puts in the Gaussian at the end. `loop` is
that, and `psi` the
wave that comes out, with `x0 = √(ħ/mω)`. The code also moves the size of its numbers into an exponent on the way, which changes nothing in exact arithmetic and is
left out here.

* `solves` : `psi` solves `-(ħ²/2m) ψ'' + ½mω²x² ψ = ħω(n + ½) ψ` everywhere, for every `n`.
* `overlap` : the states are normalised, and any two are orthogonal.
* `position` : `∫ ψᵢ x ψⱼ dx` is what `x_matrix` returns.

That there are no other levels, and the spreads, are theorems of physlib (see `docs/proofs.md`).
-/

open Real MeasureTheory

namespace QMKitChecks.Oscillator

/-! ### What the code computes -/

/-- `prev` and `cur` after `n` turns of the loop in `Harmonic.psi`. Turn `n + 1` has `j = n + 1`. -/
noncomputable def loop (ξ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | n + 1 => ((loop ξ n).2, √(2 / (n + 1)) * ξ * (loop ξ n).2 - √(n / (n + 1)) * (loop ξ n).1)

/-- `Harmonic.psi`, with `x0 = √(ħ/mω)`. -/
noncomputable def psi (x0 : ℝ) (n : ℕ) (x : ℝ) : ℝ := (π * x0 * x0) ^ (-(1 / 4) : ℝ) * ((loop (x / x0) n).2 * exp (-(1 / 2) * (x / x0) * (x / x0)))

/-- `Harmonic.energy`. -/
noncomputable def energy (hbar ω : ℝ) (n : ℕ) : ℝ := hbar * ω * (n + 1 / 2)

/-- `Harmonic.x_matrix`. -/
noncomputable def xMatrix (x0 : ℝ) (i j : ℕ) : ℝ := if |(i : ℤ) - j| = 1 then x0 * √((max i j : ℕ) / 2) else 0

/-! ### The recurrence in a form that is easy to use -/

/-- `√(n/2)`, the matrix element of `x/x0` between the levels `n - 1` and `n`. -/
noncomputable def link (n : ℕ) : ℝ := √(n / 2)

lemma link_sq (n : ℕ) : link n * link n = n / 2 := mul_self_sqrt (by positivity)

lemma link_zero : link 0 = 0 := by simp [link]

lemma link_pos (n : ℕ) : 0 < link (n + 1) := sqrt_pos.2 (by positivity)

/-- One turn of the loop, read backwards: `ξ` times a state is a sum of its two neighbours. -/
lemma climb (ξ : ℝ) (n : ℕ) : ξ * (loop ξ n).2 = link (n + 1) * (loop ξ (n + 1)).2 + link n * (loop ξ n).1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : link (n + 1) * √(2 / (n + 1)) = 1 := by
    rw [link, ← sqrt_mul (by positivity)]
    push_cast
    rw [show ((n : ℝ) + 1) / 2 * (2 / (n + 1)) = 1 by field_simp, sqrt_one]
  have h2 : link (n + 1) * √(n / (n + 1)) = link n := by
    rw [link, link, ← sqrt_mul (by positivity)]
    push_cast
    congr 1; field_simp
  rw [loop]
  linear_combination (-ξ * (loop ξ n).2) * h1 + (loop ξ n).1 * h2

/-- The slope of a member is its lower neighbour, times `√(2n)`. -/
lemma slope (n : ℕ) : ∀ ξ, HasDerivAt (fun ξ => (loop ξ n).2) (2 * link n * (loop ξ n).1) ξ
    ∧ HasDerivAt (fun ξ => 2 * link n * (loop ξ n).1) (4 * link n * ξ * (loop ξ n).1 - 2 * n * (loop ξ n).2) ξ := by
  induction n with
  | zero => intro ξ; simp only [loop, link_zero, mul_zero, zero_mul, Nat.cast_zero, sub_zero, hasDerivAt_const, and_self]
  | succ n ih =>
    intro ξ
    obtain ⟨h1, h2⟩ := ih ξ
    have hl := (link_pos n).ne'
    have s0 := link_sq n
    have s1 := link_sq (n + 1)
    push_cast at s1
    have hc := climb ξ n
    constructor
    · have e : (fun ξ => (loop ξ (n + 1)).2) = fun ξ => (link (n + 1))⁻¹ * (ξ * (loop ξ n).2 - 1 / 2 * (2 * link n * (loop ξ n).1)) := by
        funext ξ
        have := climb ξ n
        field_simp
        linear_combination -this
      rw [e]
      refine ((((hasDerivAt_id' ξ).fun_mul h1).fun_sub (h2.const_mul (1 / 2))).const_mul (link (n + 1))⁻¹).congr_deriv ?_
      simp only [loop]
      field_simp
      linear_combination -4 * (loop ξ n).2 * s1
    · refine (h1.const_mul (2 * link (n + 1))).congr_deriv ?_
      change _ = 4 * link (n + 1) * ξ * (loop ξ n).2 - 2 * ((n + 1 : ℕ) : ℝ) * (loop ξ (n + 1)).2
      push_cast
      linear_combination (-4 * link (n + 1)) * hc - 4 * (loop ξ (n + 1)).2 * s1

/-! ### The equation -/

/-- The wave without its constant, as a function of `ξ = x/x0`. -/
noncomputable def wave (n : ℕ) (ξ : ℝ) : ℝ := (loop ξ n).2 * exp (-(1 / 2) * ξ * ξ)

/-- Its slope. -/
noncomputable def waveSlope (n : ℕ) (ξ : ℝ) : ℝ := (2 * link n * (loop ξ n).1 - ξ * (loop ξ n).2) * exp (-(1 / 2) * ξ * ξ)

lemma gauss_slope (ξ : ℝ) : HasDerivAt (fun ξ => exp (-(1 / 2) * ξ * ξ)) (-ξ * exp (-(1 / 2) * ξ * ξ)) ξ := by
  exact (((hasDerivAt_id' ξ).const_mul (-(1 / 2) : ℝ)).fun_mul (hasDerivAt_id' ξ)).exp.congr_deriv (by ring)

lemma wave_slope (n : ℕ) (ξ : ℝ) : HasDerivAt (wave n) (waveSlope n ξ) ξ := by
  exact ((slope n ξ).1.fun_mul (gauss_slope ξ)).congr_deriv (by rw [waveSlope]; ring)

lemma wave_curve (n : ℕ) (ξ : ℝ) : HasDerivAt (waveSlope n) ((ξ * ξ - (2 * n + 1)) * wave n ξ) ξ := by
  exact (((slope n ξ).2.fun_sub ((hasDerivAt_id' ξ).fun_mul (slope n ξ).1)).fun_mul (gauss_slope ξ)).congr_deriv (by rw [wave]; ring)

/-- **The recurrence gives a state of the oscillator.** `psi` has a slope everywhere, the slope has a slope too, and that is `(2m/ħ²)(½mω²x² - E) ψ` with the `E` of
`energy`.
That is the Schrödinger equation, for every level `n`. -/
theorem solves {m hbar ω : ℝ} (hm : 0 < m) (hh : 0 < hbar) (hω : 0 < ω) (n : ℕ) : ∃ slope : ℝ → ℝ, ∀ x,
    HasDerivAt (psi √(hbar / (m * ω)) n) (slope x) x
    ∧ HasDerivAt slope (2 * m / hbar ^ 2 * (1 / 2 * m * ω ^ 2 * x ^ 2 - energy hbar ω n) * psi √(hbar / (m * ω)) n x) x := by
  set x0 := √(hbar / (m * ω)) with hx
  have hq : x0 ^ 2 = hbar / (m * ω) := sq_sqrt (by positivity)
  have h0 : 0 < x0 := sqrt_pos.2 (by positivity)
  set c := (π * x0 * x0) ^ (-(1 / 4) : ℝ)
  have hd (x : ℝ) : HasDerivAt (fun x => x / x0) (1 / x0) x := (hasDerivAt_id x).div_const x0
  have h1 (x : ℝ) : HasDerivAt (fun x => wave n (x / x0)) (waveSlope n (x / x0) * (1 / x0)) x :=
    HasDerivAt.comp (h := fun x => x / x0) x (wave_slope n (x / x0)) (hd x)
  refine ⟨fun x => c * (waveSlope n (x / x0) * (1 / x0)), fun x => ⟨(h1 x).const_mul c, ?_⟩⟩
  refine (HasDerivAt.const_mul c ((HasDerivAt.comp (h := fun x => x / x0) x (wave_curve n (x / x0)) (hd x)).mul_const (1 / x0))).congr_deriv ?_
  have hw : psi x0 n x = c * wave n (x / x0) := rfl
  rw [hw, energy]
  have e : 1 / x0 * (1 / x0) = m * ω / hbar := by
    rw [show 1 / x0 * (1 / x0) = 1 / x0 ^ 2 by field_simp, hq]; field_simp
  have e2 : x / x0 * (x / x0) = x ^ 2 * (m * ω / hbar) := by rw [← e]; ring
  rw [e2, show c * ((x ^ 2 * (m * ω / hbar) - (2 * n + 1)) * wave n (x / x0) * (1 / x0) * (1 / x0))
    = (1 / x0 * (1 / x0)) * (c * ((x ^ 2 * (m * ω / hbar) - (2 * n + 1)) * wave n (x / x0))) by ring, e]
  field_simp

/-! ### The integrals -/

/-- A function that is a polynomial. -/
def Poly (f : ℝ → ℝ) : Prop := ∃ P : Polynomial ℝ, ∀ x, f x = P.eval x

lemma Poly.mul {f g : ℝ → ℝ} (hf : Poly f) (hg : Poly g) : Poly fun x => f x * g x := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun x => by simp [hP, hQ]⟩

lemma Poly.sub {f g : ℝ → ℝ} (hf : Poly f) (hg : Poly g) : Poly fun x => f x - g x := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P - Q, fun x => by simp [hP, hQ]⟩

lemma Poly.const (c : ℝ) : Poly fun _ => c := ⟨.C c, by simp⟩

lemma Poly.id : Poly fun x => x := ⟨.X, by simp⟩

lemma loop_poly (n : ℕ) : Poly (fun ξ => (loop ξ n).1) ∧ Poly fun ξ => (loop ξ n).2 := by
  induction n with
  | zero => exact ⟨.const 0, .const 1⟩
  | succ n ih => exact ⟨ih.2, (((Poly.const _).mul .id).mul ih.2).sub ((Poly.const _).mul ih.1)⟩

/-- A polynomial times the Gaussian of a density can be integrated over the whole line. -/
lemma Poly.integrable {f : ℝ → ℝ} (hf : Poly f) : Integrable fun x => f x * (exp (-(1 / 2) * x * x) * exp (-(1 / 2) * x * x)) := by
  obtain ⟨P, hP⟩ := hf
  have e (x : ℝ) : exp (-(1 / 2) * x * x) * exp (-(1 / 2) * x * x) = exp (-1 * x ^ 2) := by rw [← exp_add]; ring_nf
  simp_rw [e, hP, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ => ?_
  have := (integrable_rpow_mul_exp_neg_mul_sq one_pos (s := (i : ℝ)) (by linarith [i.cast_nonneg (α := ℝ)])).const_mul (P.coeff i)
  simpa [rpow_natCast, mul_assoc] using this

lemma wave_mul (f : ℝ → ℝ) (i j : ℕ) (ξ : ℝ) :
    f ξ * (wave i ξ * wave j ξ) = f ξ * ((loop ξ i).2 * (loop ξ j).2) * (exp (-(1 / 2) * ξ * ξ) * exp (-(1 / 2) * ξ * ξ)) := by
  rw [wave, wave]; ring

lemma wave_int {f : ℝ → ℝ} (hf : Poly f) (i j : ℕ) : Integrable fun ξ => f ξ * (wave i ξ * wave j ξ) := by
  simp_rw [wave_mul f]
  exact (hf.mul ((loop_poly i).2.mul (loop_poly j).2)).integrable

lemma wave_int' (i j : ℕ) : Integrable fun ξ => wave i ξ * wave j ξ := by simpa using wave_int (.const 1) i j

/-- States of different energy are orthogonal, because `ψᵢ'ψⱼ - ψᵢψⱼ'` is 0 at both ends. -/
lemma apart {i j : ℕ} (h : i ≠ j) : ∫ ξ, wave i ξ * wave j ξ = 0 := by
  have hd (ξ : ℝ) : HasDerivAt (fun ξ => waveSlope i ξ * wave j ξ - wave i ξ * waveSlope j ξ) (2 * ((j : ℝ) - i) * (wave i ξ * wave j ξ)) ξ := by
    convert ((wave_curve i ξ).mul (wave_slope j ξ)).sub ((wave_slope i ξ).mul (wave_curve j ξ)) using 1
    ring
  have hp (i : ℕ) : Poly fun ξ => 2 * link i * (loop ξ i).1 - ξ * (loop ξ i).2 := ((Poly.const _).mul (loop_poly i).1).sub (Poly.id.mul (loop_poly i).2)
  have hi : Integrable fun ξ => waveSlope i ξ * wave j ξ - wave i ξ * waveSlope j ξ := by
    convert (((hp i).mul (loop_poly j).2).sub ((loop_poly i).2.mul (hp j))).integrable using 2 with ξ
    rw [wave, wave, waveSlope, waveSlope]; ring
  have := integral_eq_zero_of_hasDerivAt_of_integrable hd ((wave_int' i j).const_mul _) hi
  rw [integral_const_mul] at this
  have hn : (j : ℝ) - i ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h.symm)
  simpa [hn] using this

/-- `prev` is the wave below, or 0. Either way, it is orthogonal to `wave j` unless `j` is the one below. -/
lemma below (n j : ℕ) : ∫ ξ, wave j ξ * ((loop ξ n).1 * exp (-(1 / 2) * ξ * ξ)) = if j + 1 = n then ∫ ξ, wave j ξ * wave j ξ else 0 := by
  cases n with
  | zero => simp [loop]
  | succ n =>
    have : ∀ ξ, (loop ξ (n + 1)).1 * exp (-(1 / 2) * ξ * ξ) = wave n ξ := fun _ => rfl
    simp_rw [this]
    split_ifs with h
    · rw [show j = n by omega]
    · exact apart (by omega)

lemma below_int (n j : ℕ) : Integrable fun ξ => wave j ξ * ((loop ξ n).1 * exp (-(1 / 2) * ξ * ξ)) := by
  convert ((loop_poly j).2.mul (loop_poly n).1).integrable using 2 with ξ
  rw [wave]; ring

/-- `ξ` between two waves, from the recurrence. -/
lemma ladder (i j : ℕ) : ∫ ξ, ξ * (wave i ξ * wave j ξ)
    = link (j + 1) * (∫ ξ, wave i ξ * wave (j + 1) ξ) + link j * (if i + 1 = j then ∫ ξ, wave i ξ * wave i ξ else 0) := by
  rw [← below, ← integral_const_mul, ← integral_const_mul, ← integral_add ((wave_int' _ _).const_mul _) ((below_int _ _).const_mul _)]
  congr 1 with ξ
  rw [wave, wave, wave]
  linear_combination ((loop ξ i).2 * exp (-(1 / 2) * ξ * ξ) * exp (-(1 / 2) * ξ * ξ)) * climb ξ j

/-- Every wave has the same norm as the lowest, `√π`. -/
lemma size (n : ℕ) : ∫ ξ, wave n ξ * wave n ξ = √π := by
  induction n with
  | zero =>
    have e (ξ : ℝ) : wave 0 ξ * wave 0 ξ = exp (-1 * ξ ^ 2) := by
      simp only [wave, loop, one_mul]
      rw [← exp_add]; ring_nf
    simp_rw [e, integral_gaussian, div_one]
  | succ n ih =>
    have h1 := ladder (n + 1) n
    have h2 := ladder n (n + 1)
    have hc : ∫ ξ, ξ * (wave (n + 1) ξ * wave n ξ) = ∫ ξ, ξ * (wave n ξ * wave (n + 1) ξ) := by simp_rw [mul_comm (wave (n + 1) _)]
    rw [ite_eq_right (by omega), mul_zero, add_zero] at h1
    rw [ite_eq_left rfl, apart (by omega : n ≠ n + 1 + 1), mul_zero, zero_add, ih] at h2
    exact mul_left_cancel₀ (link_pos n).ne' (h1.symm.trans (hc.trans h2))

lemma gram (i j : ℕ) : ∫ ξ, wave i ξ * wave j ξ = if i = j then √π else 0 := by
  split_ifs with h
  · rw [h, size]
  · exact apart h

/-- From `x` to `ξ`, with the constant in front of both waves. -/
lemma rescale {x0 : ℝ} (h0 : 0 < x0) (f : ℝ → ℝ) (i j : ℕ) :
    ∫ x, psi x0 i x * f (x / x0) * psi x0 j x = (√π)⁻¹ * ∫ ξ, f ξ * (wave i ξ * wave j ξ) := by
  have hc : (π * x0 * x0) ^ (-(1 / 4) : ℝ) * (π * x0 * x0) ^ (-(1 / 4) : ℝ) * x0 = (√π)⁻¹ := by
    rw [← rpow_add (by positivity), show (-(1 / 4) + -(1 / 4) : ℝ) = -(1 / 2) by norm_num, rpow_neg (by positivity), ← sqrt_eq_rpow, mul_assoc,
      sqrt_mul (by positivity), sqrt_mul_self h0.le]
    field_simp
  have e (x : ℝ) : psi x0 i x * f (x / x0) * psi x0 j x
      = (π * x0 * x0) ^ (-(1 / 4) : ℝ) * (π * x0 * x0) ^ (-(1 / 4) : ℝ) * (fun ξ => f ξ * (wave i ξ * wave j ξ)) (x / x0) := by
    simp only [psi, wave]; ring
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_div (fun ξ => f ξ * (wave i ξ * wave j ξ)) x0, abs_of_pos h0, smul_eq_mul, ← hc]
  ring

/-- **The states are normalised, and any two are orthogonal.** -/
theorem overlap {x0 : ℝ} (h0 : 0 < x0) (i j : ℕ) : ∫ x, psi x0 i x * psi x0 j x = if i = j then 1 else 0 := by
  have h := rescale h0 (fun _ => 1) i j
  simp only [mul_one, one_mul, gram] at h
  rw [h]
  split_ifs
  · exact inv_mul_cancel₀ (sqrt_pos.2 pi_pos).ne'
  · simp

/-- A state times itself, or times another, can be integrated, so these integrals are not 0 for want of a value. -/
theorem overlap_integrable {x0 : ℝ} (h0 : 0 < x0) (i j : ℕ) : Integrable fun x => psi x0 i x * psi x0 j x := by
  have := ((wave_int' i j).comp_div h0.ne').const_mul ((π * x0 * x0) ^ (-(1 / 4) : ℝ) * (π * x0 * x0) ^ (-(1 / 4) : ℝ))
  convert this using 2 with x
  simp only [psi, wave]; ring

/-- **The matrix elements of the position are those of `x_matrix`:** `x0 √(max(i, j)/2)` between neighbours, and 0 for every other pair, a state with itself
included. -/
theorem position {x0 : ℝ} (h0 : 0 < x0) (i j : ℕ) : ∫ x, psi x0 i x * x * psi x0 j x = xMatrix x0 i j := by
  have h := rescale h0 (fun ξ => ξ) i j
  have e : ∫ x, psi x0 i x * x * psi x0 j x = x0 * ∫ x, psi x0 i x * (x / x0) * psi x0 j x := by
    rw [← integral_const_mul]
    congr 1 with x
    field_simp
  have hp : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  rw [e, h, ladder, gram, gram, xMatrix, ite_eq_left rfl]
  by_cases h1 : i = j + 1
  · have : |(i : ℤ) - j| = 1 := by rw [h1]; simp
    rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left this, h1, max_eq_left (by omega), link]
    field_simp
    ring
  · by_cases h2 : i + 1 = j
    · have : |(i : ℤ) - j| = 1 := by rw [← h2]; simp
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left this, max_eq_right (by omega), show √((j : ℝ) / 2) = link j from rfl]
      field_simp
      ring
    · have : ¬|(i : ℤ) - j| = 1 := by rw [abs_eq one_pos.le]; omega
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right this]
      ring

/-- These integrals have a value too. -/
theorem position_integrable {x0 : ℝ} (h0 : 0 < x0) (i j : ℕ) : Integrable fun x => psi x0 i x * x * psi x0 j x := by
  have := ((wave_int .id i j).comp_div h0.ne').const_mul ((π * x0 * x0) ^ (-(1 / 4) : ℝ) * (π * x0 * x0) ^ (-(1 / 4) : ℝ) * x0)
  convert this using 2 with x
  simp only [psi, wave]
  field_simp

end QMKitChecks.Oscillator
