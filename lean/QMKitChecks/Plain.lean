/-
Short formulas of the library that no other file has: parts of `hom`, `hbt`, `density`, `qubit`, `matrix` and `bell`, in Python and in `js/qmkit.js`.
-/
import QMKitChecks.Meeting
import QMKitChecks.Density
import QMKitChecks.Frames
import QMKitChecks.Teleport
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Short formulas, from what they stand for

* `classical_eq` : `hom.classical` from two light pulses on a beam splitter, with every phase between them equally likely.
* `filling_top` : `hbt.filling` is the most that any state holds in a gas that has flown out of a Gaussian source.
* `expect_trace`, `expect_pure`, `expect_real` : both forms of `density.expect` are `Tr ρA`, and it is real where it should be.
* `bloch_state`, `p1_bloch`, `bloch_length` : the arrow of `qubit.bloch` says all about the state, and `p1` is the chance of state 1.
* `drive_solves`, `bloch_turns`, `rabi_eq` : `rotate` is what the Schrödinger equation does to the arrow, with the signs and halves of the Hamiltonian in
  `spec/api.md`, and `rabi` follows.
* `kron_vector`, `kron_first`, `kron_second` : `matrix.kron` puts the first system where `density` looks for it.
* `singlet_chance`, `singlet_correlation` : `bell.probabilities` and `bell.correlation` from the singlet itself.
* `chsh_most`, `chsh_reached` : at any four settings `chsh` of them is `2√2` times the visibility at most, and that much at the usual ones.
-/

namespace QMKitChecks.Plain

open Complex MeasureTheory Finset
open scoped ComplexConjugate

/-! ### Light on a beam splitter -/

section Light
variable {ι : Type*} [Fintype ι]

/-- `hom.classical`. -/
def classical (overlap R : ℝ) : ℝ := 1 - 2 * R * (1 - R) * overlap

/-- The energy at the output `p` for two pulses of the shapes `φ` and `χ`, one from each side, with the phase `θ` between them. -/
noncomputable def energy (R : ℝ) (φ χ : ι → ℂ) (p : Bool) (θ : ℝ) : ℝ :=
  ∑ i, normSq (Meeting.splitter R false p * φ i + Meeting.splitter R true p * (exp (θ * I) * χ i))

/-- What the pulses do to each other at the outputs: as much as comes more to one comes less to the other. -/
lemma energy_eq {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) {φ χ : ι → ℂ} (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) (hχ : ∑ i, ‖χ i‖ ^ 2 = 1) (θ : ℝ) :
    let z := I * ∑ i, conj (φ i) * χ i
    energy R φ χ false θ = 1 + 2 * √R * √(1 - R) * (z.re * Real.cos θ - z.im * Real.sin θ) ∧
      energy R φ χ true θ = 1 - 2 * √R * √(1 - R) * (z.re * Real.cos θ - z.im * Real.sin θ) := by
  intro z
  have hr := Real.mul_self_sqrt h0
  have ht := Real.mul_self_sqrt (sub_nonneg.2 h1)
  have hz : (z * exp (θ * I)).re = z.re * Real.cos θ - z.im * Real.sin θ := by rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  have he : normSq (exp (θ * I)) = 1 := by rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have hs : z * exp (θ * I) = ∑ i, I * (conj (φ i) * (exp (θ * I) * χ i)) := by
    simp only [z]; rw [mul_assoc, sum_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [← hz, hs, re_sum]
  simp only [energy]
  generalize exp (θ * I) = e at *
  have hφ' : ∑ i, normSq (φ i) = 1 := by simpa only [normSq_eq_norm_sq] using hφ
  have hχ' : ∑ i, normSq (e * χ i) = 1 := by simp only [normSq_mul, he, one_mul]; simpa only [normSq_eq_norm_sq] using hχ
  constructor
  · have : ∀ i, normSq (Meeting.splitter R false false * φ i + Meeting.splitter R true false * (e * χ i))
        = R * normSq (φ i) + (1 - R) * normSq (e * χ i) + 2 * √R * √(1 - R) * (I * (conj (φ i) * (e * χ i))).re := fun i => by
      generalize e * χ i = w
      simp only [Meeting.splitter, ite_true, Bool.true_eq_false, ite_false, normSq_apply, add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
          conj_re, conj_im]
      linear_combination ((φ i).re ^ 2 + (φ i).im ^ 2) * hr + (w.re ^ 2 + w.im ^ 2) * ht
    rw [sum_congr rfl fun i _ => this i, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hφ', hχ']; ring
  · have : ∀ i, normSq (Meeting.splitter R false true * φ i + Meeting.splitter R true true * (e * χ i))
        = (1 - R) * normSq (φ i) + R * normSq (e * χ i) - 2 * √R * √(1 - R) * (I * (conj (φ i) * (e * χ i))).re := fun i => by
      generalize e * χ i = w
      simp only [Meeting.splitter, ite_true, Bool.false_eq_true, ite_false, normSq_apply, add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
          conj_re, conj_im]
      linear_combination ((φ i).re ^ 2 + (φ i).im ^ 2) * ht + (w.re ^ 2 + w.im ^ 2) * hr
    rw [sum_congr rfl fun i _ => this i, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hφ', hχ']; ring

/-- **`hom.classical`**: the mean of the product of the two energies over all phases between the pulses. For pulses that do not meet it is 1, so this is also
the ratio to those. -/
theorem classical_eq {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) {φ χ : ι → ℂ} (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) (hχ : ∑ i, ‖χ i‖ ^ 2 = 1) :
    1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, energy R φ χ true θ * energy R φ χ false θ = classical (Meeting.alike φ χ) R := by
  have h := fun θ => energy_eq h0 h1 hφ hχ θ
  set z := I * ∑ i, conj (φ i) * χ i with hz
  have ha : Meeting.alike φ χ = z.re ^ 2 + z.im ^ 2 := by
    rw [Meeting.alike, ← normSq_eq_norm_sq]
    have : normSq z = normSq (∑ i, conj (φ i) * χ i) := by rw [hz, normSq_mul, normSq_I, one_mul]
    rw [← this, normSq_apply]; ring
  have hrt : (√R * √(1 - R)) ^ 2 = R * (1 - R) := by rw [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt (sub_nonneg.2 h1)]
  have e : ∀ θ : ℝ, energy R φ χ true θ * energy R φ χ false θ
      = 1 - 4 * (R * (1 - R)) * (z.re ^ 2 * Real.cos θ ^ 2 + z.im ^ 2 * Real.sin θ ^ 2 - 2 * z.re * z.im * (Real.sin θ * Real.cos θ)) := fun θ => by
    rw [(h θ).1, (h θ).2, ← hrt]; ring
  simp only [e]
  have i1 : IntervalIntegrable (fun θ : ℝ => z.re ^ 2 * Real.cos θ ^ 2) volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun θ : ℝ => z.im ^ 2 * Real.sin θ ^ 2) volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  have i3 : IntervalIntegrable (fun θ : ℝ => 2 * z.re * z.im * (Real.sin θ * Real.cos θ)) volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_sub (by simp) (((i1.add i2).sub i3).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (i1.add i2) i3,
    intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁, ha, classical]
  simp
  field_simp
  ring

end Light

/-! ### How full the fullest state is -/

/-- `hbt.filling`. -/
noncomputable def filling (density length : ℝ) (axes : ℕ) : ℝ := density * (√(2 * Real.pi) * length) ^ axes

/-- **`filling` is the most that any state holds.** Atoms from a Gaussian source of the width `size` that are `r` away after the time `t` have flown with `p =
m(r − x)/t`, so where they came from spreads their momenta by `m·size/t`. A state has the room `2πħ` in phase space along each axis, so it holds the density
times `2πħ` times the share of the momenta there, for each axis. That is `filling` at the mean momentum, and less elsewhere. -/
theorem filling_top {density size t m hbar : ℝ} (hn : 0 ≤ density) (hs : 0 < size) (ht : 0 < t) (hm : 0 < m) (hh : 0 < hbar) (axes : ℕ) (p : Fin axes → ℝ) :
    density * ∏ a, (2 * Real.pi * hbar * Meeting.bell (m * size / t) (p a)) ≤ filling density (Meeting.length size t m hbar) axes ∧
      density * ∏ _a : Fin axes, (2 * Real.pi * hbar * Meeting.bell (m * size / t) 0) = filling density (Meeting.length size t m hbar) axes := by
  have top : 2 * Real.pi * hbar * Meeting.bell (m * size / t) 0 = √(2 * Real.pi) * Meeting.length size t m hbar := by
    have h2 := Real.mul_self_sqrt (by positivity : 0 ≤ 2 * Real.pi)
    have h3 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [Meeting.bell, Meeting.length, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero]
    nth_rw 1 [← h2]; field_simp
  have le : ∀ q, Meeting.bell (m * size / t) q ≤ Meeting.bell (m * size / t) 0 := fun q => by
    rw [Meeting.bell, Meeting.bell]
    have : 0 ≤ q ^ 2 / (2 * (m * size / t) ^ 2) := by positivity
    have h1 : Real.exp (-(q ^ 2 / (2 * (m * size / t) ^ 2))) ≤ Real.exp (-(0 ^ 2 / (2 * (m * size / t) ^ 2))) := Real.exp_le_exp.2 (by simpa using this)
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have e : density * ∏ _a : Fin axes, (2 * Real.pi * hbar * Meeting.bell (m * size / t) 0) = filling density (Meeting.length size t m hbar) axes := by
    rw [prod_const, card_univ, Fintype.card_fin, top, filling]
  refine ⟨?_, e⟩
  rw [← e]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun a _ => ?_) fun a _ => ?_) hn
  · rw [Meeting.bell]; positivity
  · exact mul_le_mul_of_nonneg_left (le _) (by positivity)

/-! ### Means in a state -/

section Expect
open Matrix
variable {n : ℕ}

/-- `expect(rho, A)` of a matrix: `np.sum(rho * A.T)`. -/
noncomputable def expect (ρ A : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i, ∑ j, ρ i j * Aᵀ i j

/-- `expect(psi, A)` of a state: `np.vdot(psi, A @ psi)`. -/
noncomputable def expectState (ψ : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ := ∑ i, conj (ψ i) * (A *ᵥ ψ) i

/-- It is the trace of the product, and not of the product with a transpose. -/
theorem expect_trace (ρ A : Matrix (Fin n) (Fin n) ℂ) : expect ρ A = (ρ * A).trace := by
  simp only [expect, trace, Matrix.diag, Matrix.mul_apply, transpose_apply]

/-- **Both forms agree**: a state has the same mean as its `pure`. -/
theorem expect_pure (ψ : ℕ → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) : expect (Density.block n (Density.pure ψ)) A = expectState (fun i : Fin n => ψ i) A := by
  simp only [expect, expectState, Density.block, Density.pure, of_apply, transpose_apply, mulVec, dotProduct, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- For what can be measured it is real. -/
theorem expect_real {ρ A : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hA : A.IsHermitian) : (expect ρ A).im = 0 := by
  rw [← conj_eq_iff_im, expect_trace, ← star_def, ← trace_conjTranspose, conjTranspose_mul, hρ.eq, hA.eq, trace_mul_comm]

end Expect

/-! ### The arrow of a qubit -/

/-- `bloch(c0, c1)`. -/
noncomputable def bloch (c₀ c₁ : ℂ) : ℝ × ℝ × ℝ :=
  let total := ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2
  let w := conj c₀ * c₁
  (2 * w.re / total, 2 * w.im / total, (‖c₀‖ ^ 2 - ‖c₁‖ ^ 2) / total)

/-- **The arrow is the state**: `(1 + v·σ)/2` is its density matrix over its trace. -/
theorem bloch_state {c₀ c₁ : ℂ} (h : 0 < ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) : let v := bloch c₀ c₁
    Teleport.qubit ![v.1, v.2.1, v.2.2] = ((1 / (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) : ℝ) : ℂ) • !![c₀ * conj c₀, c₀ * conj c₁; c₁ * conj c₀, c₁ * conj c₁] := by
  intro v
  have h' : ((‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have n0 : ((‖c₀‖ ^ 2 : ℝ) : ℂ) = c₀ * conj c₀ := by rw [mul_conj, normSq_eq_norm_sq]
  have n1 : ((‖c₁‖ ^ 2 : ℝ) : ℂ) = c₁ * conj c₁ := by rw [mul_conj, normSq_eq_norm_sq]
  have w0 : ((conj c₀ * c₁).re : ℂ) - (conj c₀ * c₁).im * I = c₀ * conj c₁ := Complex.ext (by simp) (by simp; ring)
  have w1 : ((conj c₀ * c₁).re : ℂ) + (conj c₀ * c₁).im * I = c₁ * conj c₀ := by rw [re_add_im]; ring
  have hT : ((‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 : ℝ) : ℂ) = c₀ * conj c₀ + c₁ * conj c₁ := by rw [ofReal_add, n0, n1]
  simp only [v, bloch, Teleport.qubit]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val,
    Matrix.cons_val_fin_one, Matrix.smul_apply, smul_eq_mul, ofReal_div, ofReal_sub, n0, n1, ofReal_mul, ofReal_ofNat, ofReal_one]
  · field_simp; rw [hT]; ring
  · rw [← w0]; field_simp
  · rw [← w1]; field_simp
  · field_simp; rw [hT]; ring

/-- `p1` of it is the chance of state 1, -/
theorem p1_bloch {c₀ c₁ : ℂ} (h : 0 < ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) : Frames.p1 (bloch c₀ c₁) = ‖c₁‖ ^ 2 / (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) := by
  rw [Frames.p1, bloch]; field_simp; ring

/-- and it has the length 1. -/
theorem bloch_length {c₀ c₁ : ℂ} (h : 0 < ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) : (bloch c₀ c₁).1 ^ 2 + (bloch c₀ c₁).2.1 ^ 2 + (bloch c₀ c₁).2.2 ^ 2 = 1 := by
  simp only [bloch, div_pow]
  rw [← add_div, ← add_div, div_eq_one_iff_eq (by positivity)]
  simp only [← normSq_eq_norm_sq, normSq_apply, mul_re, mul_im, conj_re, conj_im]
  ring

/-- The state after the time `t`: `(cos(wt/2) − i sin(wt/2)·n·σ)ψ`, with `w = √(omega² + delta²)` and `n = (omega cos φ, omega sin φ, delta)/w`. -/
noncomputable def drive (ω δ φ : ℝ) (c₀ c₁ : ℂ) (t : ℝ) : ℂ × ℂ :=
  let w := √(ω ^ 2 + δ ^ 2)
  (Real.cos (w * t / 2) * c₀ - I * Real.sin (w * t / 2) * ((δ / w : ℝ) * c₀ + ((ω * Real.cos φ / w : ℝ) - I * (ω * Real.sin φ / w : ℝ)) * c₁),
    Real.cos (w * t / 2) * c₁ - I * Real.sin (w * t / 2) * (((ω * Real.cos φ / w : ℝ) + I * (ω * Real.sin φ / w : ℝ)) * c₀ - (δ / w : ℝ) * c₁))

/-- It solves `i ∂ψ/∂t = ½(delta σ_z + omega(cos φ σ_x + sin φ σ_y))ψ`, the Hamiltonian of `spec/api.md` over `ħ`, and starts as `c₀`, `c₁`. -/
theorem drive_solves {ω δ : ℝ} (h : 0 < ω ^ 2 + δ ^ 2) (φ : ℝ) (c₀ c₁ : ℂ) (t : ℝ) :
    drive ω δ φ c₀ c₁ 0 = (c₀, c₁) ∧
      HasDerivAt (fun t => (drive ω δ φ c₀ c₁ t).1)
        (-I / 2 * (δ * (drive ω δ φ c₀ c₁ t).1 + ω * ((Real.cos φ : ℝ) - I * (Real.sin φ : ℝ)) * (drive ω δ φ c₀ c₁ t).2)) t ∧
      HasDerivAt (fun t => (drive ω δ φ c₀ c₁ t).2)
        (-I / 2 * (ω * ((Real.cos φ : ℝ) + I * (Real.sin φ : ℝ)) * (drive ω δ φ c₀ c₁ t).1 - δ * (drive ω δ φ c₀ c₁ t).2)) t := by
  have hw : √(ω ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hw2 : ((√(ω ^ 2 + δ ^ 2) : ℝ) : ℂ) ^ 2 = ω ^ 2 + δ ^ 2 := by exact_mod_cast Real.sq_sqrt h.le
  have hcs : ((Real.cos φ : ℝ) : ℂ) ^ 2 + ((Real.sin φ : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq φ
  refine ⟨by simp [drive], ?_⟩
  simp only [drive]
  set w := √(ω ^ 2 + δ ^ 2)
  have hwc : (w : ℂ) * (w : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (by exact_mod_cast hw)
  have d1 : HasDerivAt (fun t : ℝ => w * t / 2) (w / 2) t := by simpa using ((hasDerivAt_id t).const_mul w).div_const 2
  have dc := d1.cos.ofReal_comp
  have ds := d1.sin.ofReal_comp
  have hPQ : (((Real.cos φ : ℝ) : ℂ) - I * (Real.sin φ : ℝ)) * ((Real.cos φ : ℝ) + I * (Real.sin φ : ℝ)) = 1 := by linear_combination hcs - (Real.sin φ : ℂ) ^ 2 * I_sq
  constructor
  · refine ((dc.mul_const c₀).fun_sub ((ds.const_mul I).mul_const _)).congr_deriv ?_
    simp only [ofReal_mul, ofReal_div, ofReal_neg, ofReal_ofNat, div_eq_mul_inv (_ : ℂ) (w : ℂ)]
    generalize ((Real.cos (w * t / 2) : ℝ) : ℂ) = C
    generalize ((Real.sin (w * t / 2) : ℝ) : ℂ) = S
    generalize ((Real.cos φ : ℝ) : ℂ) = a at *
    generalize ((Real.sin φ : ℝ) : ℂ) = b at *
    generalize (w : ℂ)⁻¹ = u at *
    linear_combination (-I / 2 * C * (δ * c₀ + ω * (a - I * b) * c₁) + S * c₀ * w / 2) * hwc - S * c₀ * u / 2 * hw2 + S * c₀ * u * ω ^ 2 / 2 * hPQ
      - S * u * (δ ^ 2 + ω ^ 2 * ((a - I * b) * (a + I * b))) * c₀ / 2 * I_sq
  · refine ((dc.mul_const c₁).fun_sub ((ds.const_mul I).mul_const _)).congr_deriv ?_
    simp only [ofReal_mul, ofReal_div, ofReal_neg, ofReal_ofNat, div_eq_mul_inv (_ : ℂ) (w : ℂ)]
    generalize ((Real.cos (w * t / 2) : ℝ) : ℂ) = C
    generalize ((Real.sin (w * t / 2) : ℝ) : ℂ) = S
    generalize ((Real.cos φ : ℝ) : ℂ) = a at *
    generalize ((Real.sin φ : ℝ) : ℂ) = b at *
    generalize (w : ℂ)⁻¹ = u at *
    linear_combination (-I / 2 * C * (ω * (a + I * b) * c₀ - δ * c₁) + S * c₁ * w / 2) * hwc - S * c₁ * u / 2 * hw2 + S * c₁ * u * ω ^ 2 / 2 * hPQ
      - S * u * (δ ^ 2 + ω ^ 2 * ((a - I * b) * (a + I * b))) * c₁ / 2 * I_sq

/-- One turn in numbers: `n` of the length 1, and `C` and `S` for the cosine and the sine of half the angle. -/
lemma one_turn {x y z C S : ℝ} (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hc : C ^ 2 + S ^ 2 = 1) (c₀ c₁ : ℂ) :
    let d₀ : ℂ := C * c₀ - I * S * (z * c₀ + (x - I * y) * c₁)
    let d₁ : ℂ := C * c₁ - I * S * ((x + I * y) * c₀ - z * c₁)
    let X := 2 * (conj c₀ * c₁).re
    let Y := 2 * (conj c₀ * c₁).im
    let Z := ‖c₀‖ ^ 2 - ‖c₁‖ ^ 2
    let D := (x * X + y * Y + z * Z) * (2 * S ^ 2)
    ‖d₀‖ ^ 2 + ‖d₁‖ ^ 2 = ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 ∧ 2 * (conj d₀ * d₁).re = X * (C ^ 2 - S ^ 2) + (y * Z - z * Y) * (2 * S * C) + x * D ∧
      2 * (conj d₀ * d₁).im = Y * (C ^ 2 - S ^ 2) + (z * X - x * Z) * (2 * S * C) + y * D ∧ ‖d₀‖ ^ 2 - ‖d₁‖ ^ 2 = Z * (C ^ 2 - S ^ 2) + (x * Y - y * X) * (2 * S * C) + z * D := by
  intro d₀ d₁ X Y Z D
  have a0 : d₀.re = C * c₀.re + S * (z * c₀.im + x * c₁.im - y * c₁.re) := by
    simp only [d₀, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have b0 : d₀.im = C * c₀.im - S * (z * c₀.re + x * c₁.re + y * c₁.im) := by
    simp only [d₀, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have a1 : d₁.re = C * c₁.re + S * (x * c₀.im + y * c₀.re - z * c₁.im) := by
    simp only [d₁, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  have b1 : d₁.im = C * c₁.im - S * (x * c₀.re - y * c₀.im - z * c₁.re) := by
    simp only [d₁, sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  simp only [D, X, Y, Z, ← normSq_eq_norm_sq, normSq_apply, mul_re, mul_im, conj_re, conj_im, a0, b0, a1, b1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination S ^ 2 * (c₀.re ^ 2 + c₀.im ^ 2 + c₁.re ^ 2 + c₁.im ^ 2) * hn + (c₀.re ^ 2 + c₀.im ^ 2 + c₁.re ^ 2 + c₁.im ^ 2) * hc
  · linear_combination (-S ^ 2 * (2 * (c₀.re * c₁.re + c₀.im * c₁.im))) * hn
  · linear_combination (-S ^ 2 * (2 * (c₀.re * c₁.im - c₀.im * c₁.re))) * hn
  · linear_combination (-S ^ 2 * (c₀.re ^ 2 + c₀.im ^ 2 - c₁.re ^ 2 - c₁.im ^ 2)) * hn

/-- **`rotate` is the motion of the arrow**: turning the arrow of a state gives the arrow of the state that the equation leads to. -/
theorem bloch_turns (ω δ φ : ℝ) (c₀ c₁ : ℂ) (t : ℝ) :
    bloch (drive ω δ φ c₀ c₁ t).1 (drive ω δ φ c₀ c₁ t).2 = Frames.rotate (bloch c₀ c₁) ω δ φ t := by
  by_cases hw : √(ω ^ 2 + δ ^ 2) = 0
  · simp [drive, Frames.rotate, hw]
  · have h2 := Real.sq_sqrt (by positivity : 0 ≤ ω ^ 2 + δ ^ 2)
    simp only [Frames.rotate, ite_eq_right hw, drive]
    generalize √(ω ^ 2 + δ ^ 2) = w at *
    have hn : (ω * Real.cos φ / w) ^ 2 + (ω * Real.sin φ / w) ^ 2 + (δ / w) ^ 2 = 1 := by
      field_simp; linear_combination ω ^ 2 * Real.cos_sq_add_sin_sq φ - h2
    have h4 : Real.cos (w * t) = Real.cos (w * t / 2) ^ 2 - Real.sin (w * t / 2) ^ 2 := by rw [← Real.cos_two_mul']; congr 1; ring
    have h5 : Real.sin (w * t) = 2 * Real.sin (w * t / 2) * Real.cos (w * t / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
    have hc := Real.cos_sq_add_sin_sq (w * t / 2)
    have h6 : 1 - (Real.cos (w * t / 2) ^ 2 - Real.sin (w * t / 2) ^ 2) = 2 * Real.sin (w * t / 2) ^ 2 := by linarith
    obtain ⟨k0, k1, k2, k3⟩ := one_turn hn hc c₀ c₁
    simp only [bloch]
    rw [k0, k1, k2, k3, h4, h5, h6]
    generalize ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 = T
    ext <;> simp only <;> ring

/-- `rabi(omega, delta, t)`. -/
noncomputable def rabi (ω δ t : ℝ) : ℝ := let w := √(ω ^ 2 + δ ^ 2); if w = 0 then 0 else (ω / w * Real.sin (w * t / 2)) ^ 2

/-- **`rabi`** is `p1` of the arrow that starts at the north pole, whatever the phase of the drive. -/
theorem rabi_eq (ω δ φ t : ℝ) : rabi ω δ t = Frames.p1 (Frames.rotate (0, 0, 1) ω δ φ t) := by
  rw [rabi, Frames.rotate, Frames.p1]
  by_cases hw : √(ω ^ 2 + δ ^ 2) = 0
  · simp [hw]
  · have h2 := Real.sq_sqrt (by positivity : 0 ≤ ω ^ 2 + δ ^ 2)
    simp only [ite_eq_right hw]
    generalize √(ω ^ 2 + δ ^ 2) = w at *
    have h3 : (ω / w) ^ 2 + (δ / w) ^ 2 = 1 := by field_simp; linarith
    have h4 : Real.cos (w * t) = 1 - 2 * Real.sin (w * t / 2) ^ 2 := by
      rw [show w * t = 2 * (w * t / 2) by ring, Real.cos_two_mul, Real.cos_sq']; ring_nf
    rw [h4, mul_pow]
    linear_combination (Real.sin (w * t / 2) ^ 2) * h3

/-! ### Two systems -/

section Kron
open Matrix

/-- `matrix.kron(A, B)` at the row `i` and the column `j`, for a `B` of the size `p`: what `np.kron` has there, and the loop of `js/qmkit.js`. -/
def kron (p : ℕ) (A B : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := A (i / p) (j / p) * B (i % p) (j % p)

/-- A state of two systems, one state for each: the first system slowest. -/
def both (p : ℕ) (u v : ℕ → ℂ) (i : ℕ) : ℂ := u (i / p) * v (i % p)

/-- **`kron` acts on each system by itself.** -/
theorem kron_vector (n : ℕ) {p : ℕ} (hp : 0 < p) (A B : ℕ → ℕ → ℂ) (u v : ℕ → ℂ) (i : ℕ) :
    ∑ j ∈ range (n * p), kron p A B i j * both p u v j = both p (fun i => ∑ j ∈ range n, A i j * u j) (fun i => ∑ j ∈ range p, B i j * v j) i := by
  rw [← Density.sum_blocks n p, both, sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
  have hb' := mem_range.1 hb
  have h1 : (a * p + b) / p = a := by rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hb', zero_add]
  have h2 : (a * p + b) % p = b := by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb']
  simp only [kron, both, h1, h2]; ring

lemma list_sum (p : ℕ) (f : ℕ → ℂ) : ((List.range p).map f).sum = ∑ k ∈ range p, f k := by
  induction p with
  | zero => simp
  | succ p ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

lemma flat_one (l : List ℕ) (f : ℕ → ℕ) : l.flatMap (fun i => [f i]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl

lemma two_places (n p : ℕ) : Density.places [n, p] [0] = (List.range n).map (· * p) ∧ Density.places [n, p] [1] = List.range p := by
  constructor <;> simp [Density.places, Density.step, flat_one]

lemma split_at {p b : ℕ} (hp : 0 < p) (hb : b < p) (a : ℕ) : (a * p + b) / p = a ∧ (a * p + b) % p = b :=
  ⟨by rw [add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hb, zero_add], by rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]⟩

/-- **`density` finds the first system first**: what `partial_trace` with `dims = [n, p]` keeps of `kron(A, B)` for `keep = [0]` is `A` times the trace of
`B`, -/
theorem kron_first {n p : ℕ} (A B : ℕ → ℕ → ℂ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    Density.partialTrace (kron p A B) [n, p] [0] i j = A i j * ∑ k ∈ range p, B k k := by
  have ho : Density.others [n, p] [0] = [1] := by simp [Density.others, List.range_succ]
  rw [Density.partialTrace, ho, (two_places n p).1, (two_places n p).2]
  have e : ∀ {i}, i < n → ((List.range n).map (· * p)).getD i 0 = i * p := fun {i} h => by simp [List.getD, h]
  rw [e hi, e hj, list_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  have hp : 0 < p := by omega
  rw [kron, (split_at hp hk' i).1, (split_at hp hk' i).2, (split_at hp hk' j).1, (split_at hp hk' j).2]

/-- and for `keep = [1]` it is `B` times the trace of `A`. -/
theorem kron_second {n p : ℕ} (A B : ℕ → ℕ → ℂ) {i j : ℕ} (hi : i < p) (hj : j < p) :
    Density.partialTrace (kron p A B) [n, p] [1] i j = (∑ k ∈ range n, A k k) * B i j := by
  have ho : Density.others [n, p] [1] = [0] := by simp [Density.others, List.range_succ]
  have hp : 0 < p := by omega
  rw [Density.partialTrace, ho, (two_places n p).1, (two_places n p).2, List.map_map, list_sum, sum_mul]
  have e : ∀ {i}, i < p → (List.range p).getD i 0 = i := fun {i} h => by simp [List.getD, h]
  refine sum_congr rfl fun k _ => ?_
  rw [Function.comp_apply, e hi, e hj, add_comm i, add_comm j, kron, (split_at hp hi k).1, (split_at hp hi k).2, (split_at hp hj k).1, (split_at hp hj k).2]

end Kron

/-! ### The singlet -/

section Bell

/-- `correlation(a, b, visibility)`. -/
noncomputable def correlation (a b V : ℝ) : ℝ := -V * Real.cos (a - b)

/-- `probabilities(a, b, visibility)`, for the answers `s` and `t` of the two sides, `true` for `+`. -/
noncomputable def probability (a b V : ℝ) (s t : Bool) : ℝ := if s = t then (1 + correlation a b V) / 4 else (1 - correlation a b V) / 4

/-- What stands for the answer `s` along the angle `a` in a plane through z: `(1 ± (cos a σ_z + sin a σ_x))/2`. -/
noncomputable def along (a : ℝ) (s : Bool) (i j : Fin 2) : ℝ :=
  let sign : ℝ := if s then 1 else -1
  !![(1 + sign * Real.cos a) / 2, sign * Real.sin a / 2; sign * Real.sin a / 2, (1 - sign * Real.cos a) / 2] i j

/-- The singlet `(|01⟩ − |10⟩)/√2` with a share `1 − V` of white noise, as a density matrix. -/
noncomputable def singlet (V : ℝ) (i k j l : Fin 2) : ℝ :=
  let ψ : Fin 2 → Fin 2 → ℝ := fun i k => !![0, 1 / √2; -(1 / √2), 0] i k
  V * (ψ i k * ψ j l) + (1 - V) * if i = j ∧ k = l then 1 / 4 else 0

/-- **`probabilities` from the state**: the chance of each pair of answers is the trace of the state with what stands for them. The state only knows the angle
between the two sides. -/
theorem singlet_chance (a b V : ℝ) (s t : Bool) : ∑ i, ∑ k, ∑ j, ∑ l, singlet V i k j l * (along a s j i * along b t l k) = probability a b V s t := by
  have h : (1 / √2 : ℝ) * (1 / √2) = 1 / 2 := by rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  simp only [singlet, along, probability, correlation, Real.cos_sub, Fin.sum_univ_two]
  generalize (1 / √2 : ℝ) = r at h
  cases s <;> cases t <;> simp
  · linear_combination (V / 2 * (1 - Real.cos a * Real.cos b - Real.sin a * Real.sin b)) * h
  · linear_combination (V / 2 * (1 + Real.cos a * Real.cos b + Real.sin a * Real.sin b)) * h
  · linear_combination (V / 2 * (1 + Real.cos a * Real.cos b + Real.sin a * Real.sin b)) * h
  · linear_combination (V / 2 * (1 - Real.cos a * Real.cos b - Real.sin a * Real.sin b)) * h

/-- **`correlation`** is the mean of the product of the two answers `±1` in that state. The four chances add up to 1, and each side by itself has both answers
equally often, whatever the other side sets. -/
theorem singlet_correlation (a b V : ℝ) :
    probability a b V true true - probability a b V true false - probability a b V false true + probability a b V false false = correlation a b V ∧
      probability a b V true true + probability a b V true false = 1 / 2 ∧ probability a b V true true + probability a b V false true = 1 / 2 ∧
      probability a b V false true + probability a b V false false = 1 / 2 := by
  simp only [probability, ite_true, Bool.true_eq_false, Bool.false_eq_true, ite_false]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- `chsh(E)`, for the correlations at `(a, b)`, `(a, b')`, `(a', b)` and `(a', b')`. -/
def chsh (E : Fin 4 → ℝ) : ℝ := |E 0 - E 1 + E 2 + E 3|

/-- **Tsirelson's bound for the singlet**: at any four settings `chsh` is `2√2` times the visibility at most. -/
theorem chsh_most {V : ℝ} (hV : 0 ≤ V) (a a' b b' : ℝ) :
    chsh ![correlation a b V, correlation a b' V, correlation a' b V, correlation a' b' V] ≤ 2 * √2 * V := by
  have e : correlation a b V - correlation a b' V + correlation a' b V + correlation a' b' V
      = -V * ((Real.cos (a - b) - Real.cos (a - b')) + (Real.cos (a' - b) + Real.cos (a' - b'))) := by simp only [correlation]; ring
  have h2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  change |correlation a b V - correlation a b' V + correlation a' b V + correlation a' b' V| ≤ _
  rw [e, abs_mul, abs_neg, abs_of_nonneg hV, mul_comm (2 * √2)]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq ?_ (by positivity)) hV
  rw [mul_pow, sq √2, h2]
  simp only [Real.cos_sub]
  have h1 := Real.cos_sq_add_sin_sq a
  have h1' := Real.cos_sq_add_sin_sq a'
  have h3 := Real.cos_sq_add_sin_sq b
  have h4 := Real.cos_sq_add_sin_sq b'
  generalize Real.cos a = p at *; generalize Real.sin a = q at *
  generalize Real.cos a' = p' at *; generalize Real.sin a' = q' at *
  generalize Real.cos b = r at *; generalize Real.sin b = s at *
  generalize Real.cos b' = r' at *; generalize Real.sin b' = s' at *
  -- twice the squares of each part: `(b − b')² + (b + b')² = 4`
  have c1 : (p * r + q * s - (p * r' + q * s')) ^ 2 ≤ (r - r') ^ 2 + (s - s') ^ 2 := by
    nlinarith [sq_nonneg (p * (s - s') - q * (r - r'))]
  have c2 : (p' * r + q' * s + (p' * r' + q' * s')) ^ 2 ≤ (r + r') ^ 2 + (s + s') ^ 2 := by
    nlinarith [sq_nonneg (p' * (s + s') - q' * (r + r'))]
  nlinarith [sq_nonneg (p * r + q * s - (p * r' + q * s') - (p' * r + q' * s + (p' * r' + q' * s')))]

/-- It is reached at `0`, `π/2` on one side and `π/4`, `3π/4` on the other. -/
theorem chsh_reached {V : ℝ} (hV : 0 ≤ V) : let π := Real.pi
    chsh ![correlation 0 (π / 4) V, correlation 0 (3 * π / 4) V, correlation (π / 2) (π / 4) V, correlation (π / 2) (3 * π / 4) V] = 2 * √2 * V := by
  intro π
  have c1 : Real.cos (0 - π / 4) = √2 / 2 := by rw [zero_sub, Real.cos_neg, Real.cos_pi_div_four]
  have c2 : Real.cos (0 - 3 * π / 4) = -(√2 / 2) := by
    rw [zero_sub, Real.cos_neg, show 3 * π / 4 = Real.pi - Real.pi / 4 by simp only [π]; ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have c3 : Real.cos (π / 2 - π / 4) = √2 / 2 := by rw [show π / 2 - π / 4 = Real.pi / 4 by simp only [π]; ring, Real.cos_pi_div_four]
  have c4 : Real.cos (π / 2 - 3 * π / 4) = √2 / 2 := by
    rw [show π / 2 - 3 * π / 4 = -(Real.pi / 4) by simp only [π]; ring, Real.cos_neg, Real.cos_pi_div_four]
  change |-V * _ - -V * _ + -V * _ + -V * _| = _
  rw [c1, c2, c3, c4, show -V * (√2 / 2) - -V * -(√2 / 2) + -V * (√2 / 2) + -V * (√2 / 2) = -(2 * √2 * V) by ring, abs_neg, abs_of_nonneg (by positivity)]

end Bell

end QMKitChecks.Plain
