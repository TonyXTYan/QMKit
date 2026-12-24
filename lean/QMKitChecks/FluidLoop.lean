/-
The loop of QMKit's quantum fluid, `js/fluid.js`: what it does to the energy, to sound, and when it looks only now and then.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Topology.Order.IntermediateValue
import QMKitChecks.Feedback
import QMKitChecks.SplitStep

/-!
# A loop that cools a fluid by its density

* `energy_rate`, `atoms_stay` : on any grid, and for waves of any height, the energy without the loop changes by `−Σ U ∂n/∂t`, and the atoms stay.
* `loop_rate`, `loop_cools` : with `U = γ_k ∂n_k/∂t` for each wave that is `−Σ γ_k|∂n_k/∂t|²/N`, so where no `γ_k` is below 0 the energy never rises.
* `switch_cools` : light that only switches on and off by the rate at each place takes energy out too, however strong it is.
* `fades`, `fades_within` : for sound that is friction. `ṅ² + 2Γnṅ + ω²n²` goes exactly as `e^{−2Γt}`, from any start.
* `late_rate` : an answer that is `T` late damps at `Γ cos ωT`, to first order in `Γ`.
* `look_isRoot`, `look_fades`, `look_limit` : a loop that takes the change between two looks and holds its answer until the next cools a wave exactly
  while `2Γ(1 − cos ωτ)/(ω²τ) < cos ωτ`, and so none from `ωτ = π/2` on.
* `followed_isRoot`, `followed_fades` : one that knows the rate at the look does while `Γ < (ω/2)(1 + cos ωτ)/sin ωτ`.
* `camera_gains` : the gains of a camera that looks all the time are those of the settled filter in `Feedback.lean`. `Camera.lean` has those for looks at intervals.

That sound obeys `n̈ = −ω²n − k²V` is derived with SymPy, in `tests/symbolic/fluid.py`.
-/

namespace QMKitChecks.FluidLoop

open Complex Finset Matrix
open scoped ComplexConjugate Topology

/-! ### The energy

`A` is the kinetic energy on the grid, or any other matrix that is its own adjoint. `V` stands still and `U` is the loop's. -/

section Energy

variable {ι : Type*} [Fintype ι]

/-- What `energy` adds up, but for a constant and the size of a cell. -/
noncomputable def energy (A : Matrix ι ι ℂ) (V : ι → ℝ) (ψ : ι → ℂ) : ℝ :=
  (star ψ ⬝ᵥ A *ᵥ ψ).re + ∑ q, (V q * normSq (ψ q) + (normSq (ψ q) - 1) ^ 2 / 2)

/-- The rate of the density at one point. -/
noncomputable def pace (ψ ψ' : ι → ℂ) (q : ι) : ℝ := 2 * (conj (ψ q) * ψ' q).re

/-- `ψ` follows the Gross–Pitaevskii equation on the grid. -/
def Moves (A : Matrix ι ι ℂ) (V : ι → ℝ) (U : ℝ → ι → ℝ) (ψ ψ' : ℝ → ι → ℂ) : Prop :=
  ∀ t q, HasDerivAt (fun t => ψ t q) (ψ' t q) t ∧
    ψ' t q = -I * ((A *ᵥ ψ t) q + (V q + U t q + normSq (ψ t q) - 1 : ℝ) * ψ t q)

variable {A : Matrix ι ι ℂ} {V : ι → ℝ} {U : ℝ → ι → ℝ} {ψ ψ' : ℝ → ι → ℂ}

lemma hasDerivAt_density (h : Moves A V U ψ ψ') (t : ℝ) (q : ι) :
    HasDerivAt (fun t => normSq (ψ t q)) (pace (ψ t) (ψ' t) q) t := by
  have h1 := (h t q).1
  have hr : HasDerivAt (fun t => (ψ t q).re) (ψ' t q).re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hi : HasDerivAt (fun t => (ψ t q).im) (ψ' t q).im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
  have e : (fun t => normSq (ψ t q)) = fun t => (ψ t q).re * (ψ t q).re + (ψ t q).im * (ψ t q).im := by
    funext t; exact normSq_apply _
  rw [e]
  refine ((hr.fun_mul hr).fun_add (hi.fun_mul hi)).congr_deriv ?_
  simp [pace]
  ring

private lemma quad_deriv (hA : A.IsHermitian) (h : Moves A V U ψ ψ') (t : ℝ) :
    HasDerivAt (fun t => (star (ψ t) ⬝ᵥ A *ᵥ ψ t).re) (2 * (star (ψ' t) ⬝ᵥ A *ᵥ ψ t).re) t := by
  have h1 : HasDerivAt (fun t => star (ψ t) ⬝ᵥ A *ᵥ ψ t) (star (ψ' t) ⬝ᵥ A *ᵥ ψ t + star (ψ t) ⬝ᵥ A *ᵥ ψ' t) t := by
    simp only [dotProduct, mulVec, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun q _ => ?_
    refine HasDerivAt.mul ?_ (HasDerivAt.fun_sum fun r _ => ((h t r).1.const_mul (A q r)))
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (h t q).1
  have h2 : HasDerivAt (fun t => (star (ψ t) ⬝ᵥ A *ᵥ ψ t).re) (star (ψ' t) ⬝ᵥ A *ᵥ ψ t + star (ψ t) ⬝ᵥ A *ᵥ ψ' t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have e : star (ψ t) ⬝ᵥ A *ᵥ ψ' t = star (star (ψ' t) ⬝ᵥ A *ᵥ ψ t) := by
    rw [star_dotProduct, star_mulVec, hA.eq, ← dotProduct_mulVec]
  refine h2.congr_deriv ?_
  rw [e, add_re, Complex.star_def, conj_re]
  ring

/-- The atoms stay, loop or no loop. -/
theorem atoms_stay (hA : A.IsHermitian) (h : Moves A V U ψ ψ') (t : ℝ) :
    HasDerivAt (fun t => sumSq (ψ t)) 0 t := by
  have h1 : HasDerivAt (fun t => sumSq (ψ t)) (∑ q, pace (ψ t) (ψ' t) q) t :=
    HasDerivAt.fun_sum fun q _ => hasDerivAt_density h t q
  convert h1 using 1
  have e : ∀ q, pace (ψ t) (ψ' t) q = 2 * (star (ψ t) q * (A *ᵥ ψ t) q).im := fun q => by
    have hn : normSq (ψ t q) = (ψ t q).re * (ψ t q).re + (ψ t q).im * (ψ t q).im := normSq_apply _
    rw [pace, (h t q).2]
    simp
    ring
  simp only [e, ← Finset.mul_sum]
  have h2 : (star (ψ t) ⬝ᵥ A *ᵥ ψ t).im = 0 := by
    have : star (star (ψ t) ⬝ᵥ A *ᵥ ψ t) = star (ψ t) ⬝ᵥ A *ᵥ ψ t := by
      have h := star_dotProduct (ψ t) (A *ᵥ ψ t)
      rw [star_mulVec, hA.eq, ← dotProduct_mulVec] at h
      exact h.symm
    exact Complex.conj_eq_iff_im.1 this
  have h3 : ∑ q, (star (ψ t) q * (A *ᵥ ψ t) q).im = (star (ψ t) ⬝ᵥ A *ᵥ ψ t).im := by
    simp [dotProduct, Complex.im_sum]
  rw [h3, h2, mul_zero]

/-- The energy without the loop changes by what the loop's potential does on the density as it changes. -/
theorem energy_rate (hA : A.IsHermitian) (h : Moves A V U ψ ψ') (t : ℝ) :
    HasDerivAt (fun t => energy A V (ψ t)) (-∑ q, U t q * pace (ψ t) (ψ' t) q) t := by
  have h1 := quad_deriv hA h t
  have h2 : HasDerivAt (fun t => ∑ q, (V q * normSq (ψ t q) + (normSq (ψ t q) - 1) ^ 2 / 2))
      (∑ q, (V q + normSq (ψ t q) - 1) * pace (ψ t) (ψ' t) q) t := by
    refine HasDerivAt.fun_sum fun q _ => ?_
    have hd := hasDerivAt_density h t q
    refine ((hd.const_mul (V q)).fun_add (((hd.sub_const 1).fun_pow 2).div_const 2)).congr_deriv ?_
    simp
    ring
  have h3 : HasDerivAt (fun t => energy A V (ψ t)) _ t := h1.fun_add h2
  refine h3.congr_deriv (Eq.symm ?_)
  -- 2 Re ⟨ψ', Hψ⟩ with Hψ = iψ' − Uψ
  have e : ∀ q, 2 * (star (ψ' t) q * (A *ᵥ ψ t) q).re + (V q + normSq (ψ t q) - 1) * pace (ψ t) (ψ' t) q
      = -(U t q * pace (ψ t) (ψ' t) q) := fun q => by
    have hq := (h t q).2
    have hi : (A *ᵥ ψ t) q = I * ψ' t q - (V q + U t q + normSq (ψ t q) - 1 : ℝ) * ψ t q := by
      rw [hq, ← mul_assoc, mul_neg, I_mul_I]; ring
    rw [hi, pace]
    simp
    ring
  rw [← Finset.sum_neg_distrib]
  simp only [← e, dotProduct, Complex.re_sum, Finset.mul_sum, Finset.sum_add_distrib]

/-- Light that is only on or off, or the other way round, and goes by the rate of the density at each place itself, takes energy out at any strength. With
a filter between, such as one that lets only long waves through, that is not so: `tests/symbolic/fluid.py` has a counterexample. -/
theorem switch_cools (hA : A.IsHermitian) (h : Moves A V U ψ ψ') {most : ℝ} (hm : 0 ≤ most)
    (hU : ∀ t q, U t q = most * SignType.sign (pace (ψ t) (ψ' t) q)) : Antitone fun t => energy A V (ψ t) := by
  refine antitone_of_deriv_nonpos (fun t => (energy_rate hA h t).differentiableAt) fun t => ?_
  rw [(energy_rate hA h t).deriv, neg_nonpos]
  refine Finset.sum_nonneg fun q _ => ?_
  rw [hU, mul_assoc, sign_mul_self]
  positivity

end Energy

/-! ### The loop, wave by wave -/

section Waves

variable {a b : ℕ}

/-- `Σ x*·y` for a `y` that is given by its waves. -/
lemma dot_idft {n : ℕ} (x Y : Fin n → ℂ) : ∑ j, conj (x j) * idft Y j = (1 / n : ℂ) * ∑ m, conj (dft x m) * Y m := by
  simp only [idft, dft, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
  have : conj (exp (-(2 * Real.pi * I * (j : ℕ) * (m : ℕ) / n))) = exp (2 * Real.pi * I * (j : ℕ) * (m : ℕ) / n) := by
    rw [← exp_conj]
    congr 1
    have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
    simp [h2]
    ring
  rw [this]
  ring

/-- What the loop answers to the rate `x` of the density: each wave of it times its own number, back on the grid. -/
noncomputable def answer (γ : Fin a × Fin b → ℝ) (x : Fin a × Fin b → ℂ) : Fin a × Fin b → ℂ :=
  invX (invY (fun k => (γ k : ℂ) * fwdY (fwdX x) k))

theorem dot_answer (γ : Fin a × Fin b → ℝ) (x : Fin a × Fin b → ℂ) :
    ∑ q, conj (x q) * answer γ x q = (1 / a * (1 / b) : ℂ) * ∑ k, (γ k * normSq (fwdY (fwdX x) k) : ℝ) := by
  have h1 : ∀ y Y : Fin a × Fin b → ℂ, ∑ q, conj (y q) * invX Y q = (1 / a : ℂ) * ∑ k, conj (fwdX y k) * Y k := by
    intro y Y
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => dot_idft (fun i => y (i, j)) (fun i => Y (i, j))
  have h2 : ∀ y Y : Fin a × Fin b → ℂ, ∑ q, conj (y q) * invY Y q = (1 / b : ℂ) * ∑ k, conj (fwdY y k) * Y k := by
    intro y Y
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => dot_idft (fun j => y (i, j)) (fun j => Y (i, j))
  rw [answer, h1, h2, ← mul_assoc]
  congr 1
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [normSq_eq_conj_mul_self]
  ring

/-- How fast the loop takes energy out: each wave of the density gives `γ_k|∂n_k/∂t|²`. -/
theorem loop_rate (γ : Fin a × Fin b → ℝ) (x : Fin a × Fin b → ℝ) :
    ∑ q, (answer γ (fun q => (x q : ℂ)) q).re * x q
      = 1 / a * (1 / b) * ∑ k, γ k * normSq (fwdY (fwdX fun q => (x q : ℂ)) k) := by
  have h := congrArg Complex.re (dot_answer γ fun q => (x q : ℂ))
  have e : (1 / a * (1 / b) : ℂ) = ((1 / a * (1 / b) : ℝ) : ℂ) := by push_cast; rfl
  rw [e, ← ofReal_mul, ofReal_re, Complex.re_sum] at h
  rw [← h]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp
  ring

/-- **The loop never heats.** With an answer at once, and no `γ_k` below 0, the energy of the fluid without the loop never rises, whatever the state:
sound of any height, vortices, walls. -/
theorem loop_cools {A : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ} (hA : A.IsHermitian) {V : Fin a × Fin b → ℝ} {U : ℝ → Fin a × Fin b → ℝ}
    {ψ ψ' : ℝ → Fin a × Fin b → ℂ} (h : Moves A V U ψ ψ') {γ : Fin a × Fin b → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (hU : ∀ t q, U t q = (answer γ (fun q => (pace (ψ t) (ψ' t) q : ℂ)) q).re) :
    Antitone fun t => energy A V (ψ t) := by
  refine antitone_of_deriv_nonpos (fun t => (energy_rate hA h t).differentiableAt) fun t => ?_
  rw [(energy_rate hA h t).deriv]
  simp only [hU, loop_rate]
  have : 0 ≤ ∑ k, γ k * normSq (fwdY (fwdX fun q => (pace (ψ t) (ψ' t) q : ℂ)) k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hγ k) (normSq_nonneg _)
  have h2 : (0 : ℝ) ≤ 1 / a * (1 / b) := by positivity
  linarith [mul_nonneg h2 this]

end Waves

/-! ### Sound: an oscillator with friction -/

/-- A wave of the density and its rate, under the loop. -/
structure Sound (ω Γ : ℝ) (x v : ℝ → ℝ) : Prop where
  place : ∀ t, HasDerivAt x (v t) t
  rate : ∀ t, HasDerivAt v (-ω ^ 2 * x t - 2 * Γ * v t) t

theorem fades {ω Γ : ℝ} {x v : ℝ → ℝ} (h : Sound ω Γ x v) (t : ℝ) :
    v t ^ 2 + 2 * Γ * x t * v t + ω ^ 2 * x t ^ 2
      = Real.exp (-(2 * Γ * t)) * (v 0 ^ 2 + 2 * Γ * x 0 * v 0 + ω ^ 2 * x 0 ^ 2) := by
  have hc : ∀ t, HasDerivAt (fun t => Real.exp (2 * Γ * t) * (v t ^ 2 + 2 * Γ * x t * v t + ω ^ 2 * x t ^ 2)) 0 t := by
    intro t
    have hx := h.place t
    have hv := h.rate t
    have he : HasDerivAt (fun t => Real.exp (2 * Γ * t)) (Real.exp (2 * Γ * t) * (2 * Γ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Γ)).exp
    refine (he.fun_mul (((hv.fun_pow 2).fun_add ((hx.const_mul (2 * Γ)).fun_mul hv)).fun_add ((hx.fun_pow 2).const_mul (ω ^ 2)))).congr_deriv ?_
    simp
    ring
  have h1 := is_const_of_deriv_eq_zero (fun t => (hc t).differentiableAt) (fun t => (hc t).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at h1
  rw [← h1, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- So the wave itself stays below a curve that falls as `e^{−Γt}`, as long as `Γ` is below `ω`. -/
theorem fades_within {ω Γ : ℝ} (hΓ : Γ ^ 2 < ω ^ 2) {x v : ℝ → ℝ} (h : Sound ω Γ x v) (t : ℝ) :
    x t ^ 2 ≤ Real.exp (-(2 * Γ * t)) * ((v 0 ^ 2 + 2 * Γ * x 0 * v 0 + ω ^ 2 * x 0 ^ 2) / (ω ^ 2 - Γ ^ 2)) := by
  have hp : 0 < ω ^ 2 - Γ ^ 2 := by linarith
  rw [← mul_div_assoc, ← fades h t, le_div_iff₀ hp]
  nlinarith [sq_nonneg (v t + Γ * x t)]

/-! ### An answer that is late -/

/-- The wave `e^{zt}` solves `n̈(t) = −ω²n(t) − 2Γṅ(t − T)` if and only if `z² + ω² + 2Γz·e^{−zT} = 0`. Near `Γ = 0` that has a solution `z(Γ)` which
starts at `iω`, and it moves off by `−e^{−iωT}` for each unit of `Γ`. -/
theorem late_rate {ω : ℝ} (hω : 0 < ω) (T : ℝ) :
    ∃ z : ℂ → ℂ, z 0 = I * ω ∧ (∀ᶠ Γ in 𝓝 (0 : ℂ), z Γ ^ 2 + ω ^ 2 + 2 * Γ * z Γ * exp (-(z Γ * T)) = 0) ∧
      HasDerivAt z (-exp (-(I * ω * T))) 0 ∧ (-exp (-(I * ω * T))).re = -Real.cos (ω * T) := by
  have hw : (ω : ℂ) ≠ 0 := by exact_mod_cast hω.ne'
  have hz : (I * ω : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hw
  -- turned round, `Γ` is a plain function of `z`
  let f : ℂ → ℂ := fun z => -(z ^ 2 + ω ^ 2) * exp (z * T) / (2 * z)
  have hf0 : f (I * ω) = 0 := by
    simp only [f, mul_pow, I_sq]; simp
  have hf : HasStrictDerivAt f (-exp (I * ω * T)) (I * ω) := by
    have h1 : HasStrictDerivAt (fun z : ℂ => -(z ^ 2 + (ω : ℂ) ^ 2)) (-(2 * (I * ω))) (I * ω) := by
      refine (((hasStrictDerivAt_id (I * ω : ℂ)).fun_pow 2).add_const ((ω : ℂ) ^ 2)).fun_neg.congr_deriv ?_
      simp
    have h2 : HasStrictDerivAt (fun z : ℂ => exp (z * T)) (exp (I * ω * T) * T) (I * ω) := by
      have := ((hasStrictDerivAt_id (I * ω : ℂ)).mul_const (T : ℂ)).cexp
      simpa using this
    have h3 : HasStrictDerivAt (fun z : ℂ => 2 * z) 2 (I * ω) := by
      simpa using (hasStrictDerivAt_id (I * ω : ℂ)).const_mul 2
    refine ((h1.fun_mul h2).fun_div h3 (mul_ne_zero two_ne_zero hz)).congr_deriv ?_
    have e : (I * ω : ℂ) ^ 2 + ω ^ 2 = 0 := by rw [mul_pow, I_sq]; ring
    rw [e]
    field_simp
    ring
  have hd : (-exp (I * ω * T) : ℂ) ≠ 0 := neg_ne_zero.2 (exp_ne_zero _)
  have hi := hf.to_localInverse hd
  rw [hf0] at hi
  have hz0 : hf.localInverse f _ _ hd 0 = I * ω := by
    have := hf.eventually_left_inverse hd |>.self_of_nhds
    rwa [hf0] at this
  refine ⟨hf.localInverse f _ _ hd, hz0, ?_, ?_, ?_⟩
  · have h1 := hf.eventually_right_inverse hd
    rw [hf0] at h1
    have h2 : ∀ᶠ Γ in 𝓝 (0 : ℂ), hf.localInverse f _ _ hd Γ ≠ 0 := by
      have := hi.hasDerivAt.continuousAt.eventually_ne (by rw [hz0]; exact hz)
      exact this
    filter_upwards [h1, h2] with Γ hΓ hne
    set y := hf.localInverse f _ _ hd Γ
    have h3 : 2 * Γ * y = -(y ^ 2 + ω ^ 2) * exp (y * T) := by
      rw [← hΓ]; simp only [f]; field_simp
    have h4 : exp (y * T) * exp (-(y * T)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [h3]
    linear_combination (-(y ^ 2 + (ω : ℂ) ^ 2)) * h4
  · have := hi.hasDerivAt
    rwa [inv_neg, ← exp_neg] at this
  · have : -(I * ω * T) = ((-(ω * T) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, neg_re, exp_ofReal_mul_I_re, Real.cos_neg]

/-! ### A loop that looks every `τ` and holds its answer until the next look

Between two looks the wave swings freely under a steady push `F`. The loop without a camera takes `F = 2Γ(x_n − x_{n−1})/τ`, and one that knows the
rate takes `F = 2Γv_n`. -/

/-- A wave that starts at `x` with the rate `v` under a steady push, a time `t` later. -/
noncomputable def held (ω x v F t : ℝ) : ℝ := x * Real.cos (ω * t) + v * Real.sin (ω * t) / ω - F * (1 - Real.cos (ω * t)) / ω ^ 2
noncomputable def heldRate (ω x v F t : ℝ) : ℝ := -x * ω * Real.sin (ω * t) + v * Real.cos (ω * t) - F * Real.sin (ω * t) / ω

theorem held_swings {ω : ℝ} (hω : ω ≠ 0) (x v F t : ℝ) :
    HasDerivAt (held ω x v F) (heldRate ω x v F t) t ∧ HasDerivAt (heldRate ω x v F) (-ω ^ 2 * held ω x v F t - F) t ∧
      held ω x v F 0 = x ∧ heldRate ω x v F 0 = v := by
  have hs : HasDerivAt (fun t => Real.sin (ω * t)) (ω * Real.cos (ω * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).sin
  have hc : HasDerivAt (fun t => Real.cos (ω * t)) (-(ω * Real.sin (ω * t))) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul ω).cos
  refine ⟨?_, ?_, by simp [held], by simp [heldRate]⟩
  · refine (((hc.const_mul x).fun_add ((hs.const_mul v).div_const ω)).fun_sub (((hc.const_sub 1).const_mul F).div_const (ω ^ 2))).congr_deriv ?_
    unfold heldRate; field_simp
  · refine (((hs.const_mul (-x * ω)).fun_add (hc.const_mul v)).fun_sub ((hs.const_mul F).div_const ω)).congr_deriv ?_
    unfold held; field_simp; ring

/-- From one look to the next, on `(x_n, v_n, x_{n−1})`. -/
noncomputable def look (ω Γ τ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos (ω * τ) - 2 * Γ / τ * (1 - Real.cos (ω * τ)) / ω ^ 2, Real.sin (ω * τ) / ω, 2 * Γ / τ * (1 - Real.cos (ω * τ)) / ω ^ 2;
    -ω * Real.sin (ω * τ) - 2 * Γ / τ * Real.sin (ω * τ) / ω, Real.cos (ω * τ), 2 * Γ / τ * Real.sin (ω * τ) / ω;
    1, 0, 0]

theorem look_eq (ω Γ τ x v x' : ℝ) :
    look ω Γ τ *ᵥ ![x, v, x'] = ![held ω x v (2 * Γ * (x - x') / τ) τ, heldRate ω x v (2 * Γ * (x - x') / τ) τ, x] := by
  ext i
  fin_cases i <;> simp [look, held, heldRate, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The same for a loop that knows the rate, on `(x_n, v_n)`. -/
noncomputable def followed (ω Γ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (ω * τ), Real.sin (ω * τ) / ω - 2 * Γ * (1 - Real.cos (ω * τ)) / ω ^ 2;
    -ω * Real.sin (ω * τ), Real.cos (ω * τ) - 2 * Γ * Real.sin (ω * τ) / ω]

theorem followed_eq (ω Γ τ x v : ℝ) :
    followed ω Γ τ *ᵥ ![x, v] = ![held ω x v (2 * Γ * v) τ, heldRate ω x v (2 * Γ * v) τ] := by
  ext i
  fin_cases i <;> simp [followed, held, heldRate, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- How much of a wave one look takes off. -/
noncomputable def bite (ω Γ τ : ℝ) : ℝ := 2 * Γ * (1 - Real.cos (ω * τ)) / (ω ^ 2 * τ)

theorem look_isRoot {ω Γ τ : ℝ} (hω : ω ≠ 0) (hτ : τ ≠ 0) (z : ℂ) :
    ((look ω Γ τ).map ((↑) : ℝ → ℂ)).charpoly.IsRoot z ↔
      z ^ 3 + (bite ω Γ τ - 2 * Real.cos (ω * τ)) * z ^ 2 + z - bite ω Γ τ = 0 := by
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ
  have h : ((Real.cos (ω * τ) : ℝ) : ℂ) ^ 2 + ((Real.sin (ω * τ) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (ω * τ)
  have e : ((look ω Γ τ).map ((↑) : ℝ → ℂ)).charpoly.eval z
      = z ^ 3 + (bite ω Γ τ - 2 * Real.cos (ω * τ)) * z ^ 2 + z - bite ω Γ τ := by
    rw [Matrix.eval_charpoly, det_fin_three]
    simp [look, bite, -ofReal_cos, -ofReal_sin]
    set c := ((Real.cos (ω * τ) : ℝ) : ℂ)
    set s := ((Real.sin (ω * τ) : ℝ) : ℂ)
    field_simp
    linear_combination (z * τ * ω ^ 2 + 2 * z * Γ - 2 * Γ) * h
  rw [Polynomial.IsRoot.def, e]

/-- All three factors are below 1 in size exactly if `a < c`. -/
theorem look_fades {a c : ℝ} (ha : 0 < a) (hc' : c < 1) :
    (∀ z : ℂ, z ^ 3 + (a - 2 * c) * z ^ 2 + z - a = 0 → ‖z‖ < 1) ↔ a < c := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    -- a real root `r` between 0 and `a`; the other two have a product of at least 1
    have hcont : ContinuousOn (fun r : ℝ => r ^ 3 + (a - 2 * c) * r ^ 2 + r - a) (Set.Icc 0 a) := by fun_prop
    have h0 : (0 : ℝ) ∈ Set.Icc ((0 : ℝ) ^ 3 + (a - 2 * c) * 0 ^ 2 + 0 - a) (a ^ 3 + (a - 2 * c) * a ^ 2 + a - a) :=
      ⟨by norm_num; exact ha.le, by nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.2 hn)]⟩
    obtain ⟨r, ⟨hr0, hra⟩, hr⟩ := intermediate_value_Icc ha.le hcont h0
    simp only at hr
    set B := r + a - 2 * c with hB
    have hN : r * (1 + r * B) = a := by rw [hB]; linear_combination hr
    have hN1 : 1 ≤ 1 + r * B := by
      by_contra hlt
      push Not at hlt
      have : 0 < r := lt_of_le_of_ne hr0 fun h => by rw [← h] at hN; simp at hN; linarith
      nlinarith
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((B : ℂ) ^ 2 - 4 * (1 + r * B)) (n := 2) two_pos
    have hroot : ∀ w : ℂ, w ^ 2 + B * w + (1 + r * B) = 0 → ‖w‖ < 1 := by
      intro w hw
      refine h w ?_
      have hN' : (r : ℂ) * (1 + r * B) = a := by exact_mod_cast hN
      have hB' : (B : ℂ) = r + a - 2 * c := by rw [hB]; push_cast; ring
      rw [← hN'] 
      have : (a : ℂ) - 2 * c = B - r := by rw [hB']; ring
      rw [hN', this]
      linear_combination (w - r) * hw + hN'
    have h1 := hroot ((-B + s) / 2) (by linear_combination hs / 4)
    have h2 := hroot ((-B - s) / 2) (by linear_combination hs / 4)
    have h3 : ((-B + s) / 2) * ((-B - s) / 2) = ((1 + r * B : ℝ) : ℂ) := by push_cast; linear_combination -hs / 4
    have h4 := congrArg norm h3
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at h4
    nlinarith [norm_nonneg ((-B + s) / 2 : ℂ), norm_nonneg ((-B - s) / 2 : ℂ)]
  · intro hac z hz
    by_contra hn
    push Not at hn
    have hN : 1 ≤ z.re * z.re + z.im * z.im := by
      have h1 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
      rwa [← normSq_eq_norm_sq, normSq_apply] at h1
    set x := z.re with hx
    set y := z.im with hy
    have hzz : z = x + y * I := (re_add_im z).symm
    have e : z ^ 3 + (a - 2 * c) * z ^ 2 + z - a
        = ((x ^ 3 - 3 * x * y ^ 2 + (a - 2 * c) * (x ^ 2 - y ^ 2) + x - a : ℝ) : ℂ)
          + ((y * (3 * x ^ 2 - y ^ 2 + 2 * (a - 2 * c) * x + 1) : ℝ) : ℂ) * I := by
      rw [hzz]
      push_cast
      ring_nf
      simp only [I_sq, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
      ring
    rw [e] at hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, zero_re] at hre
    simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, add_zero, zero_add, zero_im] at him
    rcases mul_eq_zero.1 him with h0 | h0
    · rw [h0] at hre hN
      have hx2 : 1 ≤ x ^ 2 := by nlinarith
      have h1 : x * (x ^ 2 - 2 * c * x + 1) + a * (x ^ 2 - 1) = 0 := by linear_combination hre
      rcases le_or_gt x 0 with hneg | hpos
      · have hx1 : 1 ≤ -x := by nlinarith
        have h2 : x ^ 2 ≤ -x * x ^ 2 := by nlinarith
        have h3 : a * (x ^ 2 - 1) ≤ x ^ 2 - 1 := by nlinarith
        have h4 : 0 ≤ c * x ^ 2 := mul_nonneg (ha.trans hac).le (sq_nonneg x)
        nlinarith
      · have h2 : 0 < x ^ 2 - 2 * c * x + 1 := by nlinarith [sq_nonneg (x - 1), mul_pos hpos (sub_pos.2 hc')]
        nlinarith [mul_pos hpos h2, mul_nonneg ha.le (sub_nonneg.2 hx2)]
    · have hr : (2 * c - a - 2 * x) * (x * x + y * y) = a := by linear_combination hre - x * h0
      have hs : (x * x + y * y) + 2 * x * (2 * c - a - 2 * x) = 1 := by linear_combination (-1 : ℝ) * h0
      set r := 2 * c - a - 2 * x with hrd
      have hr0 : 0 < r := by
        by_contra hneg
        push Not at hneg
        nlinarith
      have hra : r ≤ a := by nlinarith
      have hx0 : x ≤ 0 := by
        by_contra hpos
        push Not at hpos
        nlinarith [mul_pos hpos hr0]
      linarith

/-- **How hard a loop may pull that looks every `τ`.** The wave fades if and only if `Γ` is below `cos ωτ · ω²τ/2(1 − cos ωτ)`. -/
theorem look_limit {ω Γ τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ) (hΓ : 0 < Γ) (h : ω * τ < Real.pi) :
    (∀ z : ℂ, ((look ω Γ τ).map ((↑) : ℝ → ℂ)).charpoly.IsRoot z → ‖z‖ < 1) ↔
      Γ < Real.cos (ω * τ) * ω ^ 2 * τ / (2 * (1 - Real.cos (ω * τ))) := by
  have hpos : 0 < ω * τ := mul_pos hω hτ
  have hs := Real.sin_pos_of_pos_of_lt_pi hpos h
  have hcs := Real.cos_sq_add_sin_sq (ω * τ)
  have hc1 : Real.cos (ω * τ) < 1 := by nlinarith [Real.cos_le_one (ω * τ), pow_pos hs 2]
  have hw : 0 < ω ^ 2 * τ := by positivity
  have hb : 0 < bite ω Γ τ := div_pos (mul_pos (by positivity) (by linarith)) hw
  simp only [look_isRoot hω.ne' hτ.ne']
  rw [look_fades hb hc1, bite, div_lt_iff₀ hw, lt_div_iff₀ (by linarith)]
  constructor <;> intro H <;> linarith

/-- So from a quarter of a turn between two looks no pull is small enough. -/
theorem look_never {ω Γ τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ) (hΓ : 0 < Γ) (h : ω * τ < Real.pi) (hq : Real.pi / 2 ≤ ω * τ) :
    ¬ ∀ z : ℂ, ((look ω Γ τ).map ((↑) : ℝ → ℂ)).charpoly.IsRoot z → ‖z‖ < 1 := by
  rw [look_limit hω hτ hΓ h, not_lt]
  have hc : Real.cos (ω * τ) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hq (by linarith [Real.pi_pos])
  refine (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)).trans hΓ.le
  have : 0 ≤ ω ^ 2 * τ := by positivity
  nlinarith

theorem followed_isRoot {ω Γ τ : ℝ} (hω : ω ≠ 0) (z : ℂ) :
    ((followed ω Γ τ).map ((↑) : ℝ → ℂ)).charpoly.IsRoot z ↔
      z ^ 2 - (2 * Real.cos (ω * τ) - 2 * Γ * Real.sin (ω * τ) / ω : ℝ) * z + (1 - 2 * Γ * Real.sin (ω * τ) / ω : ℝ) = 0 := by
  have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
  have h : ((Real.cos (ω * τ) : ℝ) : ℂ) ^ 2 + ((Real.sin (ω * τ) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (ω * τ)
  have e : ((followed ω Γ τ).map ((↑) : ℝ → ℂ)).charpoly.eval z
      = z ^ 2 - (2 * Real.cos (ω * τ) - 2 * Γ * Real.sin (ω * τ) / ω : ℝ) * z + (1 - 2 * Γ * Real.sin (ω * τ) / ω : ℝ) := by
    rw [Matrix.eval_charpoly, det_fin_two]
    simp [followed, -ofReal_cos, -ofReal_sin]
    set c := ((Real.cos (ω * τ) : ℝ) : ℂ)
    set s := ((Real.sin (ω * τ) : ℝ) : ℂ)
    field_simp
    linear_combination (ω : ℂ) * h
  rw [Polynomial.IsRoot.def, e]

/-- Both roots of `z² − (2c − g)z + (1 − g)` are below 1 in size exactly if `g < 1 + c`. -/
lemma two_fade {g c : ℝ} (hg : 0 < g) (hc : c < 1) :
    (∀ z : ℂ, z ^ 2 - (2 * c - g : ℝ) * z + (1 - g : ℝ) = 0 → ‖z‖ < 1) ↔ g < 1 + c := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    set t := 2 * c - g with ht
    have hd : 0 ≤ t ^ 2 - 4 * (1 - g) := by nlinarith [sq_nonneg (2 + t)]
    have hq := Real.sq_sqrt hd
    have h1 : 2 + t ≤ √(t ^ 2 - 4 * (1 - g)) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    have h2 := h (((t - √(t ^ 2 - 4 * (1 - g))) / 2 : ℝ) : ℂ) (by
      norm_cast
      linear_combination hq / 4)
    rw [norm_real, Real.norm_eq_abs, abs_lt] at h2
    linarith [h2.1]
  · intro hgc z hz
    by_contra hn
    push Not at hn
    have hN : 1 ≤ z.re * z.re + z.im * z.im := by
      have h1 : 1 ≤ ‖z‖ ^ 2 := by nlinarith
      rwa [← normSq_eq_norm_sq, normSq_apply] at h1
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp [pow_two] at hre him
    set x := z.re
    set y := z.im
    have h1 : y * (2 * x - (2 * c - g)) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h0 | h0
    · rw [h0] at hre hN
      have hx2 : 1 ≤ x ^ 2 := by nlinarith
      rcases le_or_gt x 0 with hneg | hpos
      · have hx1 : 1 ≤ -x := by nlinarith
        nlinarith
      · have hx1 : 1 ≤ x := by nlinarith
        nlinarith
    · nlinarith

/-- **The same for a loop that knows the rate at the look:** the wave fades if and only if `Γ < (ω/2)(1 + cos ωτ)/sin ωτ`, which is `(ω/2)cot(ωτ/2)`. -/
theorem followed_fades {ω Γ τ : ℝ} (hω : 0 < ω) (hτ : 0 < τ) (hΓ : 0 < Γ) (h : ω * τ < Real.pi) :
    (∀ z : ℂ, ((followed ω Γ τ).map ((↑) : ℝ → ℂ)).charpoly.IsRoot z → ‖z‖ < 1) ↔
      Γ < ω / 2 * (Real.cos (ω * τ / 2) / Real.sin (ω * τ / 2)) := by
  have hpos : 0 < ω * τ := mul_pos hω hτ
  have hs := Real.sin_pos_of_pos_of_lt_pi hpos h
  have hcs := Real.cos_sq_add_sin_sq (ω * τ)
  have hc1 : Real.cos (ω * τ) < 1 := by nlinarith [Real.cos_le_one (ω * τ), pow_pos hs 2]
  have hg : 0 < 2 * Γ * Real.sin (ω * τ) / ω := by positivity
  have hs2 : 0 < Real.sin (ω * τ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc2 : 0 < Real.cos (ω * τ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  simp only [followed_isRoot hω.ne']
  rw [two_fade hg hc1, div_lt_iff₀ hω]
  have e : ω * τ = 2 * (ω * τ / 2) := by ring
  rw [e, Real.sin_two_mul, Real.cos_two_mul, ← e]
  rw [← mul_div_assoc, lt_div_iff₀ hs2]
  constructor <;> intro H
  · have : 0 < 2 * Real.cos (ω * τ / 2) * (Real.cos (ω * τ / 2) * ω - 2 * Γ * Real.sin (ω * τ / 2)) := by nlinarith
    have := (mul_pos_iff_of_pos_left (by positivity)).1 this
    linarith
  · have : 0 < 2 * Real.cos (ω * τ / 2) * (Real.cos (ω * τ / 2) * ω - 2 * Γ * Real.sin (ω * τ / 2)) :=
      mul_pos (by positivity) (by linarith)
    nlinarith

/-! ### A loop with a camera -/

/-- One wave of the density under the light is the watched oscillator of `Feedback.lean`: with the strength `κ·atoms²·soft²`, with `ħ = k²/atoms`, and
with the mass 1. `κ` is the strength of the light, `η` the share that is caught, `soft` what the blur leaves of the wave and `atoms` how many there are to `ξ²`. -/
noncomputable def cameraWave (κ η atoms soft k ω : ℝ) (hκ : 0 < κ) (hη : 0 < η) (hη' : η ≤ 1) (ha : 0 < atoms) (hs : 0 < soft)
    (hk : 0 < k) (hω : 0 < ω) : Feedback.Atom where
  strength := κ * atoms ^ 2 * soft ^ 2
  efficiency := η
  heating := 0
  omega := ω
  m := 1
  hbar := k ^ 2 / atoms
  strength_pos := by positivity
  efficiency_pos := hη
  efficiency_le := hη'
  heating_nonneg := le_refl 0
  omega_pos := hω
  m_pos := one_pos
  hbar_pos := by positivity

/-- `known` in `cool`, with `trust` and `kick` at 1, and the `b` of the guide. -/
noncomputable def known (κ η atoms soft k : ℝ) : ℝ := 2 * √η * κ * atoms * k ^ 2 * soft ^ 2
noncomputable def much (κ η atoms soft k ω : ℝ) : ℝ :=
  known κ η atoms soft k ^ 2 / (√(ω ^ 4 + known κ η atoms soft k ^ 2) + ω ^ 2)

/-- The gains of a camera that looks all the time are `√(2·much)` for the place and `much` for the rate: those with which the filter of `feedback.oscillator` has settled. -/
theorem camera_gains {κ η atoms soft k ω : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hη' : η ≤ 1) (ha : 0 < atoms) (hs : 0 < soft)
    (hk : 0 < k) (hω : 0 < ω) :
    let A := cameraWave κ η atoms soft k ω hκ hη hη' ha hs hk hω
    A.seen * A.xp = much κ η atoms soft k ω ∧ A.seen * A.xx = √(2 * much κ η atoms soft k ω) := by
  intro A
  have hq := Real.sq_sqrt hη.le
  have h1 : A.seen * A.kick = known κ η atoms soft k ^ 2 := by
    simp only [Feedback.Atom.seen, Feedback.Atom.kick, A, cameraWave, known, add_zero]
    field_simp
    rw [hq]
    ring
  have h2 : A.spring = ω ^ 2 := by simp [Feedback.Atom.spring, A, cameraWave]
  have h3 : A.seen * A.xp = much κ η atoms soft k ω := by
    unfold Feedback.Atom.xp much
    rw [← mul_div_assoc, h1, h2, show (ω ^ 2) ^ 2 = ω ^ 4 by ring, add_comm (ω ^ 2)]
  refine ⟨h3, ?_⟩
  have h4 := A.xx_eq
  have h5 : A.m = 1 := rfl
  rw [h5, mul_one] at h4
  rw [← h3]
  refine (Real.sqrt_eq_iff_mul_self_eq ?_ ?_).2 ?_ |>.symm
  · have := A.seen_pos; have := A.xp_pos; positivity
  · have := A.seen_pos; have := A.xx_pos; positivity
  · linear_combination (-A.seen) * h4

end QMKitChecks.FluidLoop
