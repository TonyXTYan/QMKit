/-
The gate of Mølmer and Sørensen on two trapped ions: `Gate` and `design` in `python/qmkit/ions.py` and in `js/qmkit.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Two ions and the motion they share

`H = ħΩJ(a†e^{iδt} + a e^{−iδt})`, with `J = (σ_x1 + σ_x2)/2`. In the basis of `J` the spins stay what they are, and each of their four states pushes the motion
with its own `m`, which is 1, 0, 0 or −1. Both ions start in 0.

* `moves` : from any coherent state `β` the motion of the part `m` is again coherent, moved by `m·displacement`, and has turned by `m²·phase` and by what `β`
  adds. These amplitudes solve the Schrödinger equation for every number of quanta.
* `phase_area` : `phase` is `∫ Im(ᾱ dα)` along the path of `displacement`.
* `overlap_eq`, `thermal` : what the motions of `m` and `m'` have in common, and its mean over a warm start, is `e^{−|α|²(nbar + ½)(m − m')²}` : the first part
  of `blur`.
* `spins_eq` : so the two spins of a cold pair have the density matrix that the next lines start from.
* `blur_eq` : `blur` is this and `heating·∫₀ᵗ |α(s) − α(t)|² ds`.
* `both0_eq`, `both1_eq`, `odd_eq`, `fidelity_eq` : `populations` and `fidelity` are what the density matrix of the two spins with these phases and this blur
  gives, back in the basis of 0 and 1.
* `populations_sum`, `design_works`, `loop_closes` : they add up to 1, every loop closes at `loop_time`, and with the plan of `design` and no heating the pair
  ends in the entangled state with certainty, however warm it was.

Not here: that heating at the given rate blurs by that integral, and that a warm motion is a Gaussian mixture of coherent states, which is a known theorem.
-/

namespace QMKitChecks.Gate

open Complex MeasureTheory
open scoped ComplexConjugate

/-! ### What the code works out -/

variable (Ω δ nbar heating t : ℝ)

/-- `displacement(t)`. -/
noncomputable def displacement : ℂ := -(Ω / δ : ℝ) * (exp (I * δ * t) - 1)

/-- `phase(t)`, with `radius = Ω/|δ|`. -/
noncomputable def phase : ℝ := (Ω / |δ|) ^ 2 * (δ * t - Real.sin (δ * t))

/-- `blur(t)`. -/
noncomputable def blur : ℝ :=
  4 * (Ω / |δ| * Real.sin (δ * t / 2)) ^ 2 * (nbar + 0.5) + 2 * heating * (Ω / |δ|) ^ 2 * (t - Real.sin (δ * t) / δ)

/-- `loop_time`. -/
noncomputable def loopTime : ℝ := 2 * Real.pi / |δ|

/-- `populations(t)["both0"]`, from the blur `b` and the phase `θ`. -/
noncomputable def both0 (b θ : ℝ) : ℝ := (3 + Real.exp (-4 * b)) / 8 + Real.exp (-b) * Real.cos θ / 2

/-- `populations(t)["odd"]`. -/
noncomputable def odd (b : ℝ) : ℝ := (1 - Real.exp (-4 * b)) / 4

/-- `populations(t)["both1"]`. -/
noncomputable def both1 (b θ : ℝ) : ℝ := (3 + Real.exp (-4 * b)) / 8 - Real.exp (-b) * Real.cos θ / 2

/-- `fidelity(t)`. -/
noncomputable def fidelity (b θ : ℝ) : ℝ := (3 + Real.exp (-4 * b) + 4 * Real.exp (-b) * Real.sin |θ|) / 8

/-- `design(coupling, loops)["detuning"]`. -/
noncomputable def designDetuning (loops : ℕ) : ℝ := 2 * Ω * √loops

/-- `design(coupling, loops)["time"]`. -/
noncomputable def designTime (loops : ℕ) : ℝ := 2 * Real.pi * loops / designDetuning Ω loops

variable {Ω δ nbar heating t}

/-! ### The motion -/

theorem displacement_deriv (hδ : δ ≠ 0) (t : ℝ) : HasDerivAt (displacement Ω δ) (-I * Ω * exp (I * δ * t)) t := by
  have h : HasDerivAt (fun t : ℝ => exp (I * δ * t)) (exp (I * δ * t) * (I * δ * 1)) t := ((hasDerivAt_id t).ofReal_comp.const_mul (I * δ)).cexp
  refine ((h.sub_const 1).const_mul _).congr_deriv ?_
  have : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
  push_cast; field_simp

theorem displacement_conj (hδ : δ ≠ 0) (t : ℝ) : HasDerivAt (fun t => conj (displacement Ω δ t)) (I * Ω * exp (-(I * δ * t))) t := by
  refine (displacement_deriv hδ t).star.congr_deriv ?_
  simp [← exp_conj]

theorem phase_deriv (hδ : δ ≠ 0) (t : ℝ) : HasDerivAt (phase Ω δ) (Ω ^ 2 / δ * (1 - Real.cos (δ * t))) t := by
  have h := (hasDerivAt_id t).const_mul δ
  refine ((h.sub h.sin).const_mul ((Ω / |δ|) ^ 2)).congr_deriv ?_
  rw [div_pow, sq_abs]; simp only [id]; field_simp

/-- **`phase` is twice the area that the arrow `α` has swept**, `∫ Im(ᾱ dα)`, from 0 on. -/
theorem phase_area (hδ : δ ≠ 0) (t : ℝ) : HasDerivAt (phase Ω δ) (conj (displacement Ω δ t) * deriv (displacement Ω δ) t).im t ∧ phase Ω δ 0 = 0 := by
  refine ⟨(phase_deriv hδ t).congr_deriv ?_, by simp [phase]⟩
  rw [(displacement_deriv hδ t).deriv, displacement]
  have e : exp (I * δ * t) = Real.cos (δ * t) + Real.sin (δ * t) * I := by
    rw [show I * δ * t = ((δ * t : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]; push_cast; ring
  rw [e]
  simp [-ofReal_cos, -ofReal_sin, -ofReal_div]
  have := Real.sin_sq_add_cos_sq (δ * t)
  field_simp; linear_combination (-Ω ^ 2) * this

/-- The amplitude of `n` quanta in the part `m`, if the motion starts in the coherent state `β`: the coherent state `β + mα`, with a phase. -/
noncomputable def part (Ω δ m : ℝ) (β : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  exp (I * m ^ 2 * phase Ω δ t + m * (displacement Ω δ t * conj β - conj (displacement Ω δ t) * β) / 2
    - (β + m * displacement Ω δ t) * conj (β + m * displacement Ω δ t) / 2) * (β + m * displacement Ω δ t) ^ n / √(n.factorial : ℝ)

theorem step_down (γ : ℂ) (n : ℕ) : (√(n : ℝ) : ℂ) * (γ ^ (n - 1) / √((n - 1).factorial : ℝ)) = n * γ ^ (n - 1) / √(n.factorial : ℝ) := by
  cases n with
  | zero => simp
  | succ k =>
    have h1 : (√((k + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
    have h2 : (√(k.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
    have h3 : ((k + 1 : ℕ) : ℂ) = √((k + 1 : ℕ) : ℝ) * √((k + 1 : ℕ) : ℝ) := by rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul (k + 1), Real.sqrt_mul (by positivity), h3]
    push_cast [-Nat.cast_succ]; field_simp

theorem step_up (γ : ℂ) (n : ℕ) : (√((n + 1 : ℕ) : ℝ) : ℂ) * (γ ^ (n + 1) / √((n + 1).factorial : ℝ)) = γ * (γ ^ n / √(n.factorial : ℝ)) := by
  have h1 : (√((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : (√(n.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  rw [Nat.factorial_succ, Nat.cast_mul (n + 1), Real.sqrt_mul (by positivity)]
  push_cast [-Nat.cast_succ]; field_simp; ring

/-- The rate of the phase, in terms of the arrow. -/
theorem phase_rate (Ω δ t : ℝ) : I * ((Ω ^ 2 / δ * (1 - Real.cos (δ * t)) : ℝ) : ℂ) =
    (conj (displacement Ω δ t) * (-I * Ω * exp (I * δ * t)) - displacement Ω δ t * (I * Ω * exp (-(I * δ * t)))) / 2 := by
  have h1 : exp (I * δ * t) * exp (-(I * δ * t)) = 1 := by rw [← exp_add]; simp
  have h2 : conj (displacement Ω δ t) = -(Ω / δ : ℝ) * (exp (-(I * δ * t)) - 1) := by simp [displacement, ← exp_conj]
  have h3 : ((Real.cos (δ * t) : ℝ) : ℂ) = (exp (I * δ * t) + exp (-(I * δ * t))) / 2 := by
    rw [ofReal_cos, Complex.cos]; push_cast; ring_nf
  rw [h2, displacement, ofReal_mul, ofReal_sub, h3]
  push_cast
  linear_combination (-(I * Ω ^ 2 / δ)) * h1

/-- **The motion of each part solves the Schrödinger equation**, `iċ_n = Ωm(√n e^{iδt} c_{n−1} + √(n+1) e^{−iδt} c_{n+1})`, for every number of quanta `n`. So
`displacement` and `phase` are the ones of this Hamiltonian, with their signs. -/
theorem moves (hδ : δ ≠ 0) (m : ℝ) (β : ℂ) (n : ℕ) (t : ℝ) : HasDerivAt (part Ω δ m β n)
    (-I * (Ω * m) * (√(n : ℝ) * exp (I * δ * t) * part Ω δ m β (n - 1) t + √((n + 1 : ℕ) : ℝ) * exp (-(I * δ * t)) * part Ω δ m β (n + 1) t)) t := by
  have hα := displacement_deriv (Ω := Ω) hδ t
  have hα' := displacement_conj (Ω := Ω) hδ t
  have hθ := (phase_deriv (Ω := Ω) hδ t).ofReal_comp
  have h1 := phase_rate Ω δ t
  have hγ : HasDerivAt (fun t => β + m * displacement Ω δ t) (m * (-I * Ω * exp (I * δ * t))) t := (hα.const_mul (m : ℂ)).const_add β
  have hγ' : HasDerivAt (fun t => conj (β + m * displacement Ω δ t)) (m * (I * Ω * exp (-(I * δ * t)))) t := by
    have := (hα'.const_mul (m : ℂ)).const_add (conj β)
    simpa using this
  have hG := (((hθ.const_mul (I * (m : ℂ) ^ 2)).add ((((hα.mul_const (conj β)).sub (hα'.mul_const β)).const_mul (m : ℂ)).div_const 2)).sub ((hγ.mul hγ').div_const 2)).cexp
  have h := (hG.mul (hγ.pow n)).div_const (√(n.factorial : ℝ) : ℂ)
  refine HasDerivAt.congr_deriv (f := part Ω δ m β n) h ?_
  have d1 := step_down (β + m * displacement Ω δ t) n
  have d2 := step_up (β + m * displacement Ω δ t) n
  simp only [part, mul_div_assoc, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply] at d1 d2 ⊢
  generalize exp (I * (m : ℂ) ^ 2 * phase Ω δ t + m * ((displacement Ω δ t * conj β - conj (displacement Ω δ t) * β) / 2)
    - (β + m * displacement Ω δ t) * (conj (β + m * displacement Ω δ t) / 2)) = X
  simp only [map_add, map_mul, conj_ofReal]
  linear_combination (X * (β + m * displacement Ω δ t) ^ n / √(n.factorial : ℝ) * m ^ 2) * h1 + (I * Ω * m * exp (I * δ * t) * X) * d1 + (I * Ω * m *
    exp (-(I * δ * t)) * X) * d2

theorem part_start (hm : ℝ) (β : ℂ) (n : ℕ) : part Ω δ hm β n 0 = exp (-(β * conj β) / 2) * β ^ n / √(n.factorial : ℝ) := by
  simp [part, displacement, phase]; ring_nf

/-! ### What the motion knows of the spins -/

/-- **What two parts have in common**: the overlap of the motion of `m` and `m'`, all numbers of quanta together. The last factor is 1 for a motion that starts
in its ground state, and turns with where it starts. -/
theorem overlap_eq (Ω δ m m' : ℝ) (β : ℂ) (t : ℝ) : HasSum (fun n => part Ω δ m β n t * conj (part Ω δ m' β n t))
    (exp (I * ((m ^ 2 - m' ^ 2) * phase Ω δ t : ℝ)) * Real.exp (-(‖displacement Ω δ t‖ ^ 2 / 2 * (m - m') ^ 2)) *
      exp (I * (2 * (m - m') * (displacement Ω δ t * conj β).im : ℝ))) := by
  set α := displacement Ω δ t with hα
  have h0 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) ((β + m * α) * conj (β + m' * α))).mul_left
    (exp (I * m ^ 2 * phase Ω δ t + m * (α * conj β - conj α * β) / 2 - (β + m * α) * conj (β + m * α) / 2) *
      conj (exp (I * m' ^ 2 * phase Ω δ t + m' * (α * conj β - conj α * β) / 2 - (β + m' * α) * conj (β + m' * α) / 2)))
  rw [← Complex.exp_eq_exp_ℂ] at h0
  have hn : ((‖α‖ ^ 2 : ℝ) : ℂ) = α * conj α := by rw [mul_conj, normSq_eq_norm_sq]
  have hi : (((α * conj β).im : ℝ) : ℂ) = (α * conj β - conj α * β) / (2 * I) := by
    rw [im_eq_sub_conj]; simp
  have e : I * m ^ 2 * phase Ω δ t + m * (α * conj β - conj α * β) / 2 - (β + m * α) * conj (β + m * α) / 2 +
      conj (I * m' ^ 2 * phase Ω δ t + m' * (α * conj β - conj α * β) / 2 - (β + m' * α) * conj (β + m' * α) / 2) + (β + m * α) * conj (β + m' * α) =
      I * ((m ^ 2 - m' ^ 2) * phase Ω δ t : ℝ) + ((-(‖α‖ ^ 2 / 2 * (m - m') ^ 2) : ℝ) : ℂ) + I * (2 * (m - m') * (α * conj β).im : ℝ) := by
    push_cast at hn ⊢
    rw [hn, hi]
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, conj_I, conj_ofReal, conj_conj, map_ofNat]
    field_simp; ring
  have e2 := congrArg exp e
  rw [exp_add, exp_add, exp_conj, exp_add, exp_add, ← ofReal_exp] at e2
  rw [e2] at h0
  refine h0.congr_fun fun n => ?_
  have h2 : (√(n.factorial : ℝ) : ℂ) * √(n.factorial : ℝ) = n.factorial := by rw [← ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  rw [part, part, map_div₀, map_mul, map_pow, conj_ofReal, ← hα, ← h2, mul_pow]
  generalize exp _ = X, conj (exp _) = Y
  ring

/-- **A warm start**: over a Gaussian cloud of coherent states `β = x + iy` with `nbar` quanta on average, the last factor of the overlap has the mean
`e^{−nbar·|α|²(m − m')²}`. Here `k` is `m − m'`. -/
theorem thermal {nbar : ℝ} (hn : 0 < nbar) (α : ℂ) (k : ℝ) :
    ∫ x : ℝ, ∫ y : ℝ, (Real.exp (-(x ^ 2 + y ^ 2) / nbar) / (Real.pi * nbar) : ℝ) * exp (I * (2 * k * (α * conj (x + y * I)).im : ℝ)) =
      Real.exp (-(nbar * ‖α‖ ^ 2 * k ^ 2)) := by
  have hb : 0 < ((1 / nbar : ℝ) : ℂ).re := by rw [ofReal_re]; positivity
  have h (u : ℝ) := fourierIntegral_gaussian hb (u : ℂ)
  have hr : ((Real.pi : ℂ) / ((1 / nbar : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (√(Real.pi * nbar) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]; congr 1 <;> push_cast <;> simp
  have e (x y : ℝ) : ((Real.exp (-(x ^ 2 + y ^ 2) / nbar) / (Real.pi * nbar) : ℝ) : ℂ) * exp (I * (2 * k * (α * conj (x + y * I)).im : ℝ)) =
      (1 / (Real.pi * nbar) : ℝ) * (exp (I * (2 * k * α.im : ℝ) * x) * exp (-(1 / nbar : ℝ) * x ^ 2)) * (exp (I * (-(2 * k * α.re) : ℝ) * y) * exp (-(1 /
        nbar : ℝ) * y ^ 2)) := by
    rw [mul_assoc ((1 / (Real.pi * nbar) : ℝ) : ℂ), ← exp_add, ← exp_add, ← exp_add, div_eq_mul_one_div, ofReal_mul, ofReal_exp, mul_comm (exp _), mul_assoc,
      ← exp_add]
    congr 2
    have : (α * conj (x + y * I)).im = α.im * x - α.re * y := by simp; ring
    rw [this]; push_cast; ring
  simp_rw [e, integral_const_mul, integral_mul_const, integral_const_mul, h, hr]
  rw [show ∀ a b c d f : ℂ, a * (b * c) * (d * f) = a * (b * d) * (c * f) by intros; ring, ← exp_add, ← ofReal_mul, Real.mul_self_sqrt (by positivity),
    ← ofReal_mul,
    one_div_mul_cancel (by positivity), ofReal_one, one_mul, ofReal_exp, ← normSq_eq_norm_sq, normSq_apply]
  congr 1
  have : (nbar : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp; ring

theorem displacement_apart (s t : ℝ) : ‖displacement Ω δ s - displacement Ω δ t‖ ^ 2 = (Ω / |δ|) ^ 2 * (2 - 2 * Real.cos (δ * t - δ * s)) := by
  have e (t : ℝ) : exp (I * δ * t) = Real.cos (δ * t) + Real.sin (δ * t) * I := by
    rw [show I * δ * t = ((δ * t : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]; push_cast; ring
  have h : displacement Ω δ s - displacement Ω δ t =
      ⟨-(Ω / δ) * (Real.cos (δ * s) - Real.cos (δ * t)), -(Ω / δ) * (Real.sin (δ * s) - Real.sin (δ * t))⟩ := by
    rw [displacement, displacement, e, e]
    apply Complex.ext <;> simp [-ofReal_cos, -ofReal_sin, -ofReal_div] <;> ring
  have h1 := Real.sin_sq_add_cos_sq (δ * t)
  have h2 := Real.sin_sq_add_cos_sq (δ * s)
  rw [← normSq_eq_norm_sq, h, normSq_mk, Real.cos_sub, div_pow, sq_abs]
  linear_combination (Ω ^ 2 / δ ^ 2) * (h1 + h2)

/-- **`blur` is `|α|²(nbar + ½)`, and the noise that shook the motion on the way**, `heating·∫₀ᵗ |α(s) − α(t)|² ds`. -/
theorem blur_eq (hδ : δ ≠ 0) (nbar heating t : ℝ) :
    blur Ω δ nbar heating t = ‖displacement Ω δ t‖ ^ 2 * (nbar + 1 / 2) + heating * ∫ s in (0 : ℝ)..t, ‖displacement Ω δ s - displacement Ω δ t‖ ^ 2 := by
  have h0 := displacement_apart (Ω := Ω) (δ := δ) t 0
  rw [show displacement Ω δ 0 = 0 by simp [displacement], sub_zero, mul_zero, zero_sub, Real.cos_neg] at h0
  have h1 : Real.cos (δ * t) = 1 - 2 * Real.sin (δ * t / 2) ^ 2 := by
    rw [← Real.cos_sq_add_sin_sq (δ * t / 2)] ; nth_rw 1 [show δ * t = 2 * (δ * t / 2) by ring]; rw [Real.cos_two_mul']; ring
  have h2 : ∫ s in (0 : ℝ)..t, Real.cos (δ * t - δ * s) = Real.sin (δ * t) / δ := by
    rw [intervalIntegral.integral_comp_sub_mul (fun x => Real.cos x) hδ, integral_cos]; simp [div_eq_inv_mul]
  simp_rw [displacement_apart]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, h2,
    intervalIntegral.integral_const, h0, h1, blur, smul_eq_mul]
  norm_num; ring

/-! ### Back to 0 and 1 -/

/-- The two states of an ion that `σ_x` leaves alone. -/
def side (s : Fin 2) : ℝ := if s = 0 then 1 else -1

/-- How hard a state of the two pushes. -/
noncomputable def pushes (s : Fin 2 × Fin 2) : ℝ := (side s.1 + side s.2) / 2

/-- The density matrix of the spins in the basis of `J`: each entry is a quarter, with the phases of `overlap_eq` and with the blur `b`. -/
noncomputable def spins (b θ : ℝ) (s s' : Fin 2 × Fin 2) : ℂ :=
  1 / 4 * exp (I * ((pushes s ^ 2 - pushes s' ^ 2) * θ : ℝ)) * Real.exp (-(b * (pushes s - pushes s') ^ 2))

/-- **Where that matrix comes from**: both ions in 0 are an even sum of the four states of `J`, and the motion that starts in its ground state is summed over.
-/
theorem spins_eq (Ω δ t : ℝ) (s s' : Fin 2 × Fin 2) : HasSum (fun n => (1 / 2 * part Ω δ (pushes s) 0 n t) * conj (1 / 2 * part Ω δ (pushes s') 0 n t))
    (spins (‖displacement Ω δ t‖ ^ 2 / 2) (phase Ω δ t) s s') := by
  have h := (overlap_eq Ω δ (pushes s) (pushes s') 0 t).mul_left (1 / 4 : ℂ)
  have e : spins (‖displacement Ω δ t‖ ^ 2 / 2) (phase Ω δ t) s s' = 1 / 4 * (exp (I * ((pushes s ^ 2 - pushes s' ^ 2) * phase Ω δ t : ℝ)) *
      Real.exp (-(‖displacement Ω δ t‖ ^ 2 / 2 * (pushes s - pushes s') ^ 2)) * exp (I * (2 * (pushes s - pushes s') * (displacement Ω δ t *
        conj (0 : ℂ)).im : ℝ))) := by
    rw [spins]; simp; ring
  rw [e]
  refine h.congr_fun fun n => ?_
  simp only [map_mul, map_div₀, map_one, map_ofNat]; ring

/-- `⟨p|s⟩` for both ions, with `⟨0|±⟩ = 1/√2` and `⟨1|±⟩ = ±1/√2`. -/
noncomputable def turned (p s : Fin 2 × Fin 2) : ℝ := (if p.1 = 0 then 1 else side s.1) * (if p.2 = 0 then 1 else side s.2) / 2

/-- The density matrix of the spins in the basis of 0 and 1. -/
noncomputable def bits (b θ : ℝ) (p q : Fin 2 × Fin 2) : ℂ := ∑ s, ∑ s', turned p s * spins b θ s s' * turned q s'

theorem bits_all (b θ : ℝ) : bits b θ (0, 0) (0, 0) = both0 b θ ∧ bits b θ (1, 1) (1, 1) = both1 b θ ∧ bits b θ (0, 1) (0, 1) = (odd b / 2 : ℝ) ∧
    bits b θ (1, 0) (1, 0) = (odd b / 2 : ℝ) ∧ I * (bits b θ (0, 0) (1, 1) - bits b θ (1, 1) (0, 0)) = (Real.exp (-b) * Real.sin θ : ℝ) := by
  have h1 : exp (I * θ) = Real.cos θ + Real.sin θ * I := by rw [mul_comm, exp_mul_I, ofReal_cos, ofReal_sin]
  have h2 : exp (-(I * θ)) = Real.cos θ - Real.sin θ * I := by
    rw [show -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin]; simp [sub_eq_add_neg]
  have h4 : Real.exp (-(b * 4)) = Real.exp (-4 * b) := by congr 1; ring
  have h5 := I_sq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [bits, spins, turned, pushes, side, both0, both1, odd, Fintype.sum_prod_type, Fin.sum_univ_two] <;> norm_num [h1, h2, h4, -ofReal_cos,
      -ofReal_sin, -ofReal_exp]
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-(Real.sin θ : ℂ) * Real.exp (-b)) * h5

/-- **`populations`: both ions still in 0**, from the density matrix of the two. -/
theorem both0_eq (b θ : ℝ) : bits b θ (0, 0) (0, 0) = both0 b θ := (bits_all b θ).1

/-- **Both in 1.** -/
theorem both1_eq (b θ : ℝ) : bits b θ (1, 1) (1, 1) = both1 b θ := (bits_all b θ).2.1

/-- **One of each**, the two ways together. -/
theorem odd_eq (b θ : ℝ) : bits b θ (0, 1) (0, 1) + bits b θ (1, 0) (1, 0) = odd b := by
  rw [(bits_all b θ).2.2.1, (bits_all b θ).2.2.2.1]; push_cast; ring

/-- The state that a closed loop makes: `(|00⟩ + i|11⟩)/√2` where the phase has grown, and `(|00⟩ − i|11⟩)/√2` where it has fallen. -/
noncomputable def bell (θ : ℝ) (p : Fin 2 × Fin 2) : ℂ := if p = (0, 0) then 1 / (√2 : ℝ) else if p = (1, 1) then (if 0 ≤ θ then I else -I) / (√2 : ℝ) else 0

/-- **`fidelity` is `⟨B|ρ|B⟩` with that state.** -/
theorem fidelity_eq (b θ : ℝ) : ∑ p, ∑ q, conj (bell θ p) * bits b θ p q * bell θ q = fidelity b θ := by
  obtain ⟨h1, h2, _, _, h3⟩ := bits_all b θ
  have h4 : (1 / (√2 : ℝ) : ℂ) * (1 / (√2 : ℝ) : ℂ) = 1 / 2 := by
    rw [div_mul_div_comm, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
  have hI := I_sq
  have hc : conj (1 / (√2 : ℝ) : ℂ) = 1 / (√2 : ℝ) := by rw [map_div₀, map_one, conj_ofReal]
  have e (z : ℂ) : z / (√2 : ℝ) = z * (1 / (√2 : ℝ)) := by ring
  have hs : ∀ z : ℂ, conj z = -z → z * z = -1 → ∑ p, ∑ q, conj (if p = (0, 0) then 1 / (√2 : ℝ) else if p = (1, 1) then z / (√2 : ℝ) else 0 : ℂ) *
    bits b θ p q *
      (if q = (0, 0) then 1 / (√2 : ℝ) else if q = (1, 1) then z / (√2 : ℝ) else 0 : ℂ) = (both0 b θ + both1 b θ + z * (bits b θ (0, 0) (1, 1) - bits b θ (1,
        1) (0, 0))) / 2 := by
    intro z hz hz'
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq, e z, zero_ne_one, one_ne_zero, and_false, false_and, and_self, ite_true, ite_false,
      map_zero, map_mul, hz, hc,
      zero_mul, mul_zero, add_zero, zero_add, h1, h2]
    generalize (1 / (√2 : ℝ) : ℂ) = r at *
    linear_combination (both0 b θ - both1 b θ * (z * z) + z * (bits b θ (0, 0) (1, 1) - bits b θ (1, 1) (0, 0))) * h4 - (both1 b θ / 2 : ℂ) * hz'
  simp only [bell]
  by_cases hθ : 0 ≤ θ
  · simp only [ite_eq_left hθ]
    rw [hs I (by simp) (by simp), h3, fidelity, both0, both1, abs_of_nonneg hθ]; push_cast; ring
  · simp only [ite_eq_right hθ]
    rw [hs (-I) (by simp) (by simp), neg_mul, h3, fidelity, both0, both1, abs_of_neg (not_le.1 hθ), Real.sin_neg]; push_cast; ring

/-- The three chances add up to 1. -/
theorem populations_sum (b θ : ℝ) : both0 b θ + odd b + both1 b θ = 1 := by rw [both0, odd, both1]; ring

/-! ### The plan -/

/-- **Every loop closes at `loop_time`**: after any whole number of them the motion is back where it was, and each has added `2π·radius²` to the size of the
phase. -/
theorem loop_closes (hδ : δ ≠ 0) (k : ℕ) : displacement Ω δ (k * loopTime δ) = 0 ∧ |phase Ω δ (k * loopTime δ)| = 2 * Real.pi * k * (Ω / |δ|) ^ 2 := by
  have h0 : |δ| ≠ 0 := abs_ne_zero.2 hδ
  have h1 : δ * (k * loopTime δ) = k * (2 * Real.pi) ∨ δ * (k * loopTime δ) = -(k * (2 * Real.pi)) := by
    rw [loopTime]
    rcases abs_choice δ with h | h <;> rw [h] <;> [left; right] <;> field_simp
  have hs : Real.sin (k * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]; exact Real.sin_nat_mul_pi _
  have h2 : Real.sin (δ * (k * loopTime δ)) = 0 := by rcases h1 with h | h <;> rw [h] <;> simp [hs]
  have h3 : exp (I * δ * (k * loopTime δ : ℝ)) = 1 := by
    rw [show I * δ * (k * loopTime δ : ℝ) = ((δ * (k * loopTime δ) : ℝ) : ℂ) * I by push_cast; ring]
    rcases h1 with h | h
    · rw [h, exp_eq_one_iff]; exact ⟨k, by push_cast; ring⟩
    · rw [h, exp_eq_one_iff]; exact ⟨-k, by push_cast; ring⟩
  refine ⟨by rw [displacement, h3]; simp, ?_⟩
  rw [phase, h2, sub_zero, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have : |δ * (k * loopTime δ)| = k * (2 * Real.pi) := by rcases h1 with h | h <;> rw [h] <;> simp [abs_of_pos Real.pi_pos]
  rw [this]; ring

/-- **The plan of `design` works**: at its detuning and after its time the phase is `π/2` and, without heating, nothing is blurred, however warm the motion was.
So the pair is in `(|00⟩ + i|11⟩)/√2` with certainty: `fidelity` is 1, and the two ions are found alike, in 0 or in 1 equally often. -/
theorem design_works {Ω : ℝ} (hΩ : 0 < Ω) {loops : ℕ} (hl : 0 < loops) (nbar : ℝ) :
    let δ := designDetuning Ω loops
    let θ := phase Ω δ (designTime Ω loops)
    let b := blur Ω δ nbar 0 (designTime Ω loops)
    θ = Real.pi / 2 ∧ b = 0 ∧ displacement Ω δ (designTime Ω loops) = 0 ∧ fidelity b θ = 1 ∧ both0 b θ = 1 / 2 ∧ odd b = 0 ∧ both1 b θ = 1 / 2 := by
  intro δ θ b
  have hl' : (0 : ℝ) < loops := by exact_mod_cast hl
  have hδ : 0 < δ := by show 0 < 2 * Ω * √loops; positivity
  have ht : designTime Ω loops = loops * loopTime δ := by
    show 2 * Real.pi * loops / δ = _
    rw [loopTime, abs_of_pos hδ]; ring
  obtain ⟨h1, h2⟩ := loop_closes (Ω := Ω) hδ.ne' loops
  rw [← ht] at h1 h2
  have h3 : θ = Real.pi / 2 := by
    have h4 : 0 ≤ θ := by
      show 0 ≤ phase Ω δ _
      rw [phase]
      refine mul_nonneg (sq_nonneg _) (sub_nonneg.2 (Real.sin_le ?_))
      have : 0 ≤ designTime Ω loops := by rw [ht, loopTime]; positivity
      positivity
    rw [← abs_of_nonneg h4]
    show |phase Ω δ _| = _
    have h5 : δ ^ 2 = 4 * Ω ^ 2 * loops := by show (2 * Ω * √loops) ^ 2 = _; rw [mul_pow, Real.sq_sqrt hl'.le]; ring
    rw [h2, div_pow, sq_abs, h5]; field_simp; norm_num
  have h4 : b = 0 := by show blur Ω δ nbar 0 _ = 0; rw [blur_eq hδ.ne', h1]; simp
  refine ⟨h3, h4, h1, ?_, ?_, ?_, ?_⟩
  · rw [h4, h3, fidelity, abs_of_pos (by positivity)]; norm_num
  · rw [h4, h3, both0]; norm_num
  · rw [h4, odd]; norm_num
  · rw [h4, h3, both1]; norm_num

end QMKitChecks.Gate
