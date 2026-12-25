/-
The smaller parts of the quantum fluid: `python/qmkit/fluid.py`, `js/fluid.js`, and the grid that `demos/parts/fluid-run.js` picks.
-/
import QMKitChecks.FluidLoop
import QMKitChecks.StepBounds
import QMKitChecks.Rings
import QMKitChecks.Oscillator
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Units, walls, vortices put in, and the flow of energy between scales

* `flat_strength` : the `g` of `fluid.flat` is `4πħ²a/m` times `∫ χ⁴`, where `χ` is the lowest state of the trap that squeezes the gas flat.
* `scales_mu`, `scales_units`, `density_for` : the units of `scales` belong together: `μ` is that `g` times the density, the length is `ħ/√(mμ)`, the time is
  `ħ/μ`, and `atoms` is the density times the length squared. `densityFor` gives the density at which the length is the one asked for.
* `box_eq`, `box_inside`, `box_outside` : how high a wall is at each place.
* `energy_scaled`, `energy_kept` : `energy` stays the same along the Gross–Pitaevskii equation on the grid, with all units and factors in.
* `scales_balance` : `held` changes by `up`, `pressure`, `beams` and `loop` as `flux` works them out, and by nothing else but a flow from place to place.
* `mirror_left`, `mirror_right`, `mirror_below` : the flow that `imprint` puts in is its own mirror image in the walls, so none goes through them.
  `hole_slope`: the hole in a vortex.
* `settle_steps`, `settle_phase`, `settle_toward` : the steps of `settle` are short enough, turn no phase at any place in half a kick, and bring the density
  to `μ/g`.
* `likeness_mean` : for signs drawn by lot the mean of `likeness` is a half.
* `shares_exact`, `around_all` : how `Directions` shares a distance out over its radial grid, and that it counts each pair of places as often as it should.
* `lab_calm`, `lab_grid` : the step in time that the lab picks leaves the fluid at rest in peace on every grid, and the box fits on it.

Not here: the momentum balance that `scales_balance` starts from, which SymPy derives in `tests/symbolic/fluid.py`; the upper wall in `imprint`, where eight
terms of the theta function leave an error of rounding size; that `settle` lowers the energy in each step; and `startOf`, which draws places by lot.
-/

namespace QMKitChecks.FluidParts

open Real Finset

/-! ### A gas that is squeezed flat -/

/-- `thickness`, `strength` and `g` of `flat`. -/
noncomputable def thickness (ω m ħ : ℝ) : ℝ := √(ħ / (m * ω))
noncomputable def strength (a ω m ħ : ℝ) : ℝ := √(8 * π) * a / thickness ω m ħ
noncomputable def push (a ω m ħ : ℝ) : ℝ := strength a ω m ħ * ħ ^ 2 / m

/-- **The strength of a flat gas**: `4πħ²a/m`, which atoms with the scattering length `a` have in space, times the integral of the fourth power of the state
in which the trap holds them. That state is `Harmonic.psi(0, x)` of `wells`, of norm 1. -/
theorem flat_strength {ω m ħ : ℝ} (hω : 0 < ω) (hm : 0 < m) (hħ : 0 < ħ) (a : ℝ) :
    push a ω m ħ = 4 * π * ħ ^ 2 * a / m * ∫ z, Oscillator.psi (thickness ω m ħ) 0 z ^ 4 := by
  have hl : 0 < thickness ω m ħ := Real.sqrt_pos.2 (by positivity)
  rw [push, strength]
  generalize thickness ω m ħ = l at *
  have e : ∀ z, Oscillator.psi l 0 z ^ 4 = 1 / (π * l * l) * Real.exp (-(2 / l ^ 2) * z ^ 2) := fun z => by
    have h1 : ((π * l * l) ^ (-(1 / 4) : ℝ)) ^ 4 = 1 / (π * l * l) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num [Real.rpow_neg_one]
    rw [Oscillator.psi, mul_pow, h1, show (Oscillator.loop (z / l) 0).2 = 1 from rfl, one_mul, ← Real.exp_nat_mul]
    congr 2; field_simp; push_cast; ring
  simp only [e]
  rw [MeasureTheory.integral_const_mul, integral_gaussian]
  have h2 : √(π / (2 / l ^ 2)) = l * √(8 * π) / 4 := by
    rw [show π / (2 / l ^ 2) = (l / 4) ^ 2 * (8 * π) by field_simp; ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [h2]; field_simp

/-- What `scales` works out in kg, m and s from a density `n` in atoms per µm² and a squeeze of `f` kHz: `push`, `length`, `speed` and `mu`. -/
noncomputable def omegaOf (f : ℝ) : ℝ := 2 * π * 1e3 * f
noncomputable def pushOf (f m a ħ : ℝ) : ℝ := √(8 * π) * a / √(ħ / (m * omegaOf f))
noncomputable def lengthOf (n f m a ħ : ℝ) : ℝ := 1 / √(pushOf f m a ħ * n * 1e12)
noncomputable def speedOf (n f m a ħ : ℝ) : ℝ := ħ / (m * lengthOf n f m a ħ)
noncomputable def muOf (n f m a ħ : ℝ) : ℝ := m * speedOf n f m a ħ * speedOf n f m a ħ

lemma push_pos {f m a ħ : ℝ} (hf : 0 < f) (hm : 0 < m) (ha : 0 < a) (hħ : 0 < ħ) : 0 < pushOf f m a ħ := by rw [pushOf, omegaOf]; positivity

/-- **`mu` is `g·n`**, with the `g` of `flat` and `n` in atoms per m². -/
theorem scales_mu {n f m a ħ : ℝ} (hn : 0 < n) (hf : 0 < f) (hm : 0 < m) (ha : 0 < a) (hħ : 0 < ħ) : muOf n f m a ħ = push a (omegaOf f) m ħ * (n * 1e12) := by
  have hp := push_pos hf hm ha hħ
  have hs := Real.mul_self_sqrt (by positivity : 0 ≤ pushOf f m a ħ * n * 1e12)
  have : push a (omegaOf f) m ħ = pushOf f m a ħ * ħ ^ 2 / m := rfl
  rw [this, muOf, speedOf, lengthOf]
  have h0 : √(pushOf f m a ħ * n * 1e12) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp
  linear_combination hs

/-- The other units: the length `ħ/√(mμ)`, the time `ħ/μ`, `atoms`, which is `n·ξ²`, and `flat`, which is `μ/ħω`. -/
theorem scales_units {n f m a ħ : ℝ} (hn : 0 < n) (hf : 0 < f) (hm : 0 < m) (ha : 0 < a) (hħ : 0 < ħ) :
    lengthOf n f m a ħ = ħ / √(m * muOf n f m a ħ) ∧ lengthOf n f m a ħ / speedOf n f m a ħ = ħ / muOf n f m a ħ ∧
      1 / pushOf f m a ħ = n * 1e12 * lengthOf n f m a ħ ^ 2 ∧ muOf n f m a ħ / (ħ * omegaOf f) = √(8 * π) * a * √(ħ / (m * omegaOf f)) * (n * 1e12) := by
  have hp := push_pos hf hm ha hħ
  have hl : 0 < lengthOf n f m a ħ := by rw [lengthOf]; positivity
  have hs := Real.sq_sqrt (by positivity : 0 ≤ pushOf f m a ħ * n * 1e12)
  have hc : 0 < speedOf n f m a ħ := by rw [speedOf]; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : m * muOf n f m a ħ = (ħ / lengthOf n f m a ħ) ^ 2 := by rw [muOf, speedOf]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]; field_simp
  · rw [muOf]; nth_rw 1 [speedOf]; rw [speedOf]; field_simp
  · rw [lengthOf, div_pow, hs]; field_simp
  · rw [scales_mu hn hf hm ha hħ, push, strength, thickness]
    have hω : 0 < omegaOf f := by rw [omegaOf]; positivity
    have h1 := Real.sq_sqrt (by positivity : 0 ≤ ħ / (m * omegaOf f))
    have h2 : √(ħ / (m * omegaOf f)) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    generalize √(ħ / (m * omegaOf f)) = l at *
    have h3 : ħ = l ^ 2 * (m * omegaOf f) := by rw [h1]; field_simp
    field_simp
    rw [h3]; ring

/-- **`densityFor`** gives the density at which `length`, in µm, is the healing length that was asked for. -/
theorem density_for {h f m a ħ : ℝ} (hh : 0 < h) (hf : 0 < f) (hm : 0 < m) (ha : 0 < a) (hħ : 0 < ħ) : 1e6 * lengthOf
    (1 / (pushOf f m a ħ * h * h)) f m a ħ = h := by
  have hp := push_pos hf hm ha hħ
  rw [lengthOf, show pushOf f m a ħ * (1 / (pushOf f m a ħ * h * h)) * 1e12 = (1e6 / h) ^ 2 by field_simp; norm_num, Real.sqrt_sq (by positivity)]
  field_simp

/-! ### Walls -/

/-- `box` at a place `x`, `y` from the middle. -/
noncomputable def box (side height edge x y : ℝ) : ℝ := height / 2 * (1 + tanh ((max |x| |y| - side / 2) / edge))

/-- The wall in another form. It is half as high as it gets right where the box ends. -/
theorem box_eq (side height edge x y : ℝ) : box side height edge x y = height / (1 + exp (-(2 * ((max |x| |y| - side / 2) / edge)))) := by
  rw [box, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  generalize (max |x| |y| - side / 2) / edge = u
  have h1 : exp (-(2 * u)) = exp (-u) * exp (-u) := by rw [← exp_add]; congr 1; ring
  have h2 : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have := exp_pos u; have := exp_pos (-u)
  rw [h1]; field_simp
  linear_combination (2 * height * exp (-u)) * h2

/-- A distance `r` or more inside the box there is next to no wall. -/
theorem box_inside {side height edge x y r : ℝ} (hh : 0 ≤ height) (he : 0 < edge) (hr : max |x| |y| ≤ side / 2 - r) :
    0 ≤ box side height edge x y ∧ box side height edge x y ≤ height * exp (-(2 * r / edge)) := by
  rw [box_eq]
  refine ⟨by positivity, ?_⟩
  have h1 : exp (2 * r / edge) ≤ 1 + exp (-(2 * ((max |x| |y| - side / 2) / edge))) := by
    have : exp (2 * r / edge) ≤ exp (-(2 * ((max |x| |y| - side / 2) / edge))) := by
      refine exp_le_exp.2 ?_
      rw [← mul_div_assoc, ← neg_div]; gcongr; linarith
    linarith
  rw [exp_neg (2 * r / edge), ← div_eq_mul_inv]
  gcongr

/-- And as far outside it is up to its height but for the same share. -/
theorem box_outside {side height edge x y r : ℝ} (hh : 0 ≤ height) (he : 0 < edge) (hr : side / 2 + r ≤ max |x| |y|) :
    height * (1 - exp (-(2 * r / edge))) ≤ box side height edge x y ∧ box side height edge x y ≤ height := by
  rw [box_eq]
  have h1 : exp (-(2 * ((max |x| |y| - side / 2) / edge))) ≤ exp (-(2 * r / edge)) := by
    refine exp_le_exp.2 (neg_le_neg ?_)
    rw [← mul_div_assoc]; gcongr; linarith
  have h2 := exp_pos (-(2 * ((max |x| |y| - side / 2) / edge)))
  constructor
  · rw [le_div_iff₀ (by positivity), mul_assoc]
    refine mul_le_of_le_one_right hh ?_
    nlinarith [exp_pos (-(2 * r / edge))]
  · exact div_le_self hh (by linarith)

/-! ### The energy -/

section Energy
open Matrix Rings
open scoped ComplexConjugate
variable {gx gy : Grid}

/-- `Gas.energy(psi, V)`. -/
noncomputable def gasEnergy (g n₀ m ħ : ℝ) (V : Points gx gy → ℝ) (ψ : Points gx gy → ℂ) : ℝ :=
  (kinetic (ħ ^ 2 / (2 * m) / (gx.n * gy.n)) ψ + ∑ q, (g / 2 * (Complex.normSq (ψ q) - n₀) ^ 2 + V q * Complex.normSq (ψ q))) * (gx.dx * gy.dx)

/-- The kinetic energy of the grid: each wave times its `ħ²k²/2m`. -/
noncomputable def moving (m ħ : ℝ) (ψ : Points gx gy → ℂ) : Points gx gy → ℂ := ifft2 fun q => ((ħ ^ 2 * k2 gx gy q / (2 * m) : ℝ) : ℂ) * fft2 ψ q

/-- The same as a matrix, over `μ`. -/
noncomputable def movingM (gx gy : Grid) (m ħ μ : ℝ) : Matrix (Points gx gy) (Points gx gy) ℂ :=
  (onX (idftM gx.n) * onY (idftM gy.n)) * diagonal (fun q => ((ħ ^ 2 * k2 gx gy q / (2 * m) / μ : ℝ) : ℂ)) * (onY (dftM gy.n) * onX (dftM gx.n))

lemma movingM_eq (m ħ μ : ℝ) (ψ : Points gx gy → ℂ) : movingM gx gy m ħ μ *ᵥ ψ = fun q => moving m ħ ψ q / μ := by
  have h1 : (fun q => moving m ħ ψ q / μ) = ifft2 fun q => ((ħ ^ 2 * k2 gx gy q / (2 * m) / μ : ℝ) : ℂ) * fft2 ψ q := by
    have : (fun q => ((ħ ^ 2 * k2 gx gy q / (2 * m) / μ : ℝ) : ℂ) * fft2 ψ q) = ((1 / μ : ℝ) : ℂ) • fun q => ((ħ ^ 2 * k2 gx gy q / (2 * m) : ℝ) : ℂ) * fft2 ψ q := by
      funext q; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [this]
    simp only [ifft2, invX_eq, invY_eq, mulVec_smul, moving]
    funext q; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [h1, ifft2, invX_eq, invY_eq, movingM, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← fwdX_eq, ← fwdY_eq]
  congr 2; funext q; rw [mulVec_diagonal]; rfl

lemma movingM_form (m ħ μ : ℝ) : (movingM gx gy m ħ μ) = ((1 / (gx.n * gy.n) : ℝ) : ℂ) •
    ((onY (dftM gy.n) * onX (dftM gx.n))ᴴ * diagonal (fun q => ((ħ ^ 2 * k2 gx gy q / (2 * m) / μ : ℝ) : ℂ)) * (onY (dftM gy.n) * onX (dftM gx.n))) := by
  have hx' : (gx.n : ℂ) ≠ 0 := by exact_mod_cast gx.n_pos.ne'
  have hy' : (gy.n : ℂ) ≠ 0 := by exact_mod_cast gy.n_pos.ne'
  rw [conjTranspose_mul, (onX_transform (dft_transform gx.n)).star, (onY_transform (dft_transform gy.n)).star, movingM, smul_mul_smul_comm, Matrix.smul_mul,
      Matrix.smul_mul, smul_smul]
  have : ((1 / (gx.n * gy.n) : ℝ) : ℂ) * (((gx.n : ℝ) : ℂ) * ((gy.n : ℝ) : ℂ)) = 1 := by push_cast; field_simp
  rw [this, one_smul]

lemma movingM_hermitian (m ħ μ : ℝ) : (movingM gx gy m ħ μ).IsHermitian := by
  rw [movingM_form]
  generalize onY (a := gx.n) (dftM gy.n) * onX (dftM gx.n) = F
  rw [IsHermitian, conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose, Matrix.mul_assoc]
  congr 1

lemma movingM_kinetic (m ħ μ : ℝ) (ψ : Points gx gy → ℂ) :
    (star ψ ⬝ᵥ movingM gx gy m ħ μ *ᵥ ψ).re = kinetic (ħ ^ 2 / (2 * m) / (gx.n * gy.n)) ψ / μ := by
  set F := onY (a := gx.n) (dftM gy.n) * onX (dftM gx.n)
  have hF : F *ᵥ ψ = fft2 ψ := by rw [fft2, fwdX_eq, fwdY_eq, mulVec_mulVec]
  rw [movingM_form, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hF,
      dotProduct, Complex.re_sum,
    kinetic, mul_div_assoc, mul_sum, sum_div, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- **In the units of the fluid** `energy` is the energy of `FluidLoop.lean`, with `ψ` over `√n₀`, `V` over `μ = g·n₀`, and `μ·n₀·dA` for the whole. -/
theorem energy_scaled {g n₀ : ℝ} (hg : 0 < g) (hn : 0 < n₀) (m ħ : ℝ) (V : Points gx gy → ℝ) (ψ : Points gx gy → ℂ) :
    gasEnergy g n₀ m ħ V ψ = g * n₀ * n₀ * (gx.dx * gy.dx)
      * FluidLoop.energy (movingM gx gy m ħ (g * n₀)) (fun q => V q / (g * n₀)) fun q => ((1 / √n₀ : ℝ) : ℂ) * ψ q := by
  have hs : √n₀ * √n₀ = n₀ := Real.mul_self_sqrt hn.le
  have hs0 : √n₀ ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have h1 : (star (fun q => ((1 / √n₀ : ℝ) : ℂ) * ψ q) ⬝ᵥ movingM gx gy m ħ (g * n₀) *ᵥ fun q => ((1 / √n₀ : ℝ) : ℂ) * ψ q).re
      = kinetic (ħ ^ 2 / (2 * m) / (gx.n * gy.n)) ψ / (g * n₀) / n₀ := by
    have e : (fun q => ((1 / √n₀ : ℝ) : ℂ) * ψ q) = ((1 / √n₀ : ℝ) : ℂ) • ψ := rfl
    rw [e, mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, smul_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Complex.re_ofReal_mul,
      movingM_kinetic, one_div_mul_one_div, hs]
    ring
  have h2 : ∀ q, Complex.normSq (((1 / √n₀ : ℝ) : ℂ) * ψ q) = Complex.normSq (ψ q) / n₀ := fun q => by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, one_div_mul_one_div, hs]; ring
  rw [gasEnergy, FluidLoop.energy, h1]
  simp only [h2]
  have h3 : ∀ q, g / 2 * (Complex.normSq (ψ q) - n₀) ^ 2 + V q * Complex.normSq (ψ q)
      = g * n₀ * n₀ * (V q / (g * n₀) * (Complex.normSq (ψ q) / n₀) + (Complex.normSq (ψ q) / n₀ - 1) ^ 2 / 2) := fun q => by field_simp; ring
  rw [sum_congr rfl fun q _ => h3 q, ← mul_sum]
  field_simp

/-- **`energy` is kept**: along the equation `iħ ∂ψ/∂t = (T + V + g|ψ|² − μ)ψ` of the grid, with the `T` of the time step and `μ = g·n₀`, it does not change.
-/
theorem energy_kept {g n₀ m ħ : ℝ} (hg : 0 < g) (hn : 0 < n₀) (hħ : 0 < ħ) (V : Points gx gy → ℝ) {ψ ψ' : ℝ → Points gx gy → ℂ}
    (h : ∀ t q, HasDerivAt (fun t => ψ t q) (ψ' t q) t ∧
      Complex.I * ħ * ψ' t q = moving m ħ (ψ t) q + ((V q + g * Complex.normSq (ψ t q) - g * n₀ : ℝ) : ℂ) * ψ t q) (t : ℝ) :
    HasDerivAt (fun t => gasEnergy g n₀ m ħ V (ψ t)) 0 t := by
  have hμ : 0 < g * n₀ := by positivity
  have hs : √n₀ * √n₀ = n₀ := Real.mul_self_sqrt hn.le
  set c := ħ / (g * n₀) with hc
  have hc0 : c ≠ 0 := by positivity
  let φ : ℝ → Points gx gy → ℂ := fun s q => ((1 / √n₀ : ℝ) : ℂ) * ψ (c * s) q
  let φ' : ℝ → Points gx gy → ℂ := fun s q => ((1 / √n₀ : ℝ) : ℂ) * ((c : ℂ) * ψ' (c * s) q)
  have hM : FluidLoop.Moves (movingM gx gy m ħ (g * n₀)) (fun q => V q / (g * n₀)) (fun _ _ => 0) φ φ' := fun s q => by
    obtain ⟨h1, h2⟩ := h (c * s) q
    refine ⟨?_, ?_⟩
    · have h3 : HasDerivAt (fun s : ℝ => c * s) c s := by simpa using (hasDerivAt_id s).const_mul c
      have := (h1.scomp s h3).const_mul (((1 / √n₀ : ℝ) : ℂ))
      exact this.congr_deriv (by simp only [φ', Complex.real_smul])
    · have e : (movingM gx gy m ħ (g * n₀) *ᵥ φ s) q = ((1 / √n₀ : ℝ) : ℂ) * (moving m ħ (ψ (c * s)) q / ((g * n₀ : ℝ) : ℂ)) := by
        have : φ s = ((1 / √n₀ : ℝ) : ℂ) • ψ (c * s) := rfl
        rw [this, mulVec_smul, movingM_eq]; rfl
      have h4 : Complex.normSq (φ s q) = Complex.normSq (ψ (c * s) q) / n₀ := by
        simp only [φ]; rw [Complex.normSq_mul, Complex.normSq_ofReal, one_div_mul_one_div, hs]; ring
      have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
      have hg' : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
      have hn' : (n₀ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have h5 : ψ' (c * s) q = -Complex.I / ħ * (moving m ħ (ψ (c * s)) q + ((V q + g * Complex.normSq (ψ (c * s) q) - g * n₀ : ℝ) : ℂ) * ψ (c * s) q) := by
        rw [← h2]; field_simp; linear_combination (ψ' (c * s) q) * Complex.I_sq
      rw [e, h4]
      simp only [φ', φ]
      rw [h5, hc]; push_cast; field_simp
      ring
  have h6 := FluidLoop.energy_rate (movingM_hermitian m ħ (g * n₀)) hM (t / c)
  have h7 : HasDerivAt (fun t : ℝ => t / c) (1 / c) t := (hasDerivAt_id t).div_const c
  have h8 := ((h6.comp t h7).const_mul (g * n₀ * n₀ * (gx.dx * gy.dx)))
  simp only [zero_mul, sum_const_zero, neg_zero, mul_zero] at h8
  refine h8.congr_of_eventuallyEq (.of_forall fun u => ?_)
  change gasEnergy g n₀ m ħ V (ψ u) = _
  rw [energy_scaled hg hn]
  simp only [Function.comp_apply, φ, mul_div_cancel₀ _ hc0]

end Energy

/-! ### Energy between scales -/

/-- **The balance of the smooth motion at one place.** `M` is the smoothed mass, `J` the smoothed momentum, `T` the smoothed stress and `F` the smoothed
force, as functions of the time and the place, and `v = J/M`. The mass moves by `−∇·J` and the momentum by `−∇·T + F`. With `R = T − M v v`, `flux` adds up
`up = (R_xx − R_yy)/2·(∂_x v_x − ∂_y v_y) + R_xy(∂_y v_x + ∂_x v_y)`, `pressure = (R_xx + R_yy)/2·∇·v` and `v·F`. They are what changes the energy `M v²/2`,
but for a flow `v·T − v M v²/2` from place to place, which adds up to nothing over a closed grid. So `up` is positive where the small scales feed the large
ones. -/
theorem scales_balance {M J K Txx Txy Tyy : ℝ → ℝ → ℝ → ℝ} {t x y Mx My Jx Jy Kx Ky Txx' Txy' Txy'' Tyy' Fx Fy : ℝ} (hM : M t x y ≠ 0)
    (mx : HasDerivAt (fun x => M t x y) Mx x) (my : HasDerivAt (fun y => M t x y) My y)
    (jx : HasDerivAt (fun x => J t x y) Jx x) (jy : HasDerivAt (fun y => J t x y) Jy y) (kx : HasDerivAt (fun x => K t x y) Kx x) (ky : HasDerivAt (fun y => K t x y) Ky y)
    (txx : HasDerivAt (fun x => Txx t x y) Txx' x) (txy : HasDerivAt (fun x => Txy t x y) Txy' x) (tyx : HasDerivAt (fun y => Txy t x y) Txy'' y)
    (tyy : HasDerivAt (fun y => Tyy t x y) Tyy' y) (mt : HasDerivAt (fun t => M t x y) (-(Jx + Ky)) t)
    (jt : HasDerivAt (fun t => J t x y) (-(Txx' + Txy'') + Fx) t) (kt : HasDerivAt (fun t => K t x y) (-(Txy' + Tyy') + Fy) t) :
    let u := fun t x y => J t x y / M t x y
    let v := fun t x y => K t x y / M t x y
    ∃ ux uy vx vy ax ay : ℝ, HasDerivAt (fun x => u t x y) ux x ∧ HasDerivAt (fun y => u t x y) uy y ∧ HasDerivAt (fun x => v t x y) vx x ∧ HasDerivAt (fun y => v t x y) vy y ∧
      HasDerivAt (fun x => u t x y * Txx t x y + v t x y * Txy t x y - M t x y * (u t x y ^ 2 + v t x y ^ 2) / 2 * u t x y) ax x ∧
      HasDerivAt (fun y => u t x y * Txy t x y + v t x y * Tyy t x y - M t x y * (u t x y ^ 2 + v t x y ^ 2) / 2 * v t x y) ay y ∧
      let Rxx := Txx t x y - M t x y * u t x y * u t x y
      let Rxy := Txy t x y - M t x y * u t x y * v t x y
      let Ryy := Tyy t x y - M t x y * v t x y * v t x y
      HasDerivAt (fun t => M t x y * (u t x y ^ 2 + v t x y ^ 2) / 2)
        (((Rxx - Ryy) / 2 * (ux - vy) + Rxy * (uy + vx)) + (Rxx + Ryy) / 2 * (ux + vy) + (u t x y * Fx + v t x y * Fy) - (ax + ay)) t := by
  intro u v
  have dux := jx.fun_div mx hM
  have duy := jy.fun_div my hM
  have dvx := kx.fun_div mx hM
  have dvy := ky.fun_div my hM
  have dut := jt.fun_div mt hM
  have dvt := kt.fun_div mt hM
  refine ⟨_, _, _, _, _, _, dux, duy, dvx, dvy,
      ((dux.fun_mul txx).fun_add (dvx.fun_mul txy)).fun_sub (((mx.fun_mul ((dux.fun_pow 2).fun_add (dvx.fun_pow 2))).div_const 2).fun_mul dux),
    ((duy.fun_mul tyx).fun_add (dvy.fun_mul tyy)).fun_sub (((my.fun_mul ((duy.fun_pow 2).fun_add (dvy.fun_pow 2))).div_const 2).fun_mul dvy), ?_⟩
  refine ((mt.fun_mul ((dut.fun_pow 2).fun_add (dvt.fun_pow 2))).div_const 2).congr_deriv ?_
  simp only [u, v]
  generalize M t x y = M₀ at *
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

/-! ### Vortices put in by hand -/

section Imprint
open scoped ComplexConjugate
open Complex (I)

/-- `_theta(x, y, wide)` with `N` terms. The code has 8 in Python and 9 in `js/fluid.js`. -/
noncomputable def theta (N : ℕ) (wide x y : ℝ) : ℂ :=
  ∑ j ∈ range N, (((-1) ^ j * exp (-π * j * (j + 1)) : ℝ) : ℂ) *
    ((sin ((2 * j + 1) * π / wide * x) * cosh ((2 * j + 1) * π / wide * y) : ℝ) + I * (cos ((2 * j + 1) * π / wide * x) * sinh ((2 * j + 1) * π / wide * y) : ℝ))

/-- `f/|f|`, and 0 where `f` is. -/
noncomputable def unit (z : ℂ) : ℂ := z / (‖z‖ : ℝ)

/-- What `imprint` multiplies `ψ` by for one vortex of the sign 1 at `X`, `Y`: its own phase, and those of its images in the walls. For the sign −1 it is the
conjugate. -/
noncomputable def turn (N : ℕ) (side X Y x y : ℝ) : ℂ :=
  unit (theta N (2 * side) (x - X) (y - Y)) * conj (unit (theta N (2 * side) (x - (-side - X)) (y - Y))) *
    conj (unit (theta N (2 * side) (x - X) (y - (-side - Y)))) * unit (theta N (2 * side) (x - (-side - X)) (y - (-side - Y)))

lemma theta_left (N : ℕ) (wide x y : ℝ) : theta N wide (-x) y = -conj (theta N wide x y) := by
  simp only [theta, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_neg, sin_neg, cos_neg, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, neg_mul (sin _),
      Complex.ofReal_neg]; ring

lemma theta_down (N : ℕ) (wide x y : ℝ) : theta N wide x (-y) = conj (theta N wide x y) := by
  simp only [theta, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_neg, Real.sinh_neg, Real.cosh_neg, map_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, Complex.ofReal_neg]; ring

lemma theta_far (N : ℕ) {wide : ℝ} (hw : wide ≠ 0) (x y : ℝ) : theta N wide (x + wide) y = -theta N wide x y := by
  simp only [theta, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h : (2 * j + 1) * π / wide * (x + wide) = (2 * j + 1) * π / wide * x + π + j * (2 * π) := by field_simp; ring
  rw [h, sin_add_nat_mul_two_pi, cos_add_nat_mul_two_pi, sin_add_pi, cos_add_pi]; push_cast; ring

lemma unit_neg (z : ℂ) : unit (-z) = -unit z := by rw [unit, unit, norm_neg, neg_div]
lemma unit_conj (z : ℂ) : unit (conj z) = conj (unit z) := by simp [unit]

/-- **The left wall is a mirror** for the flow that is put in, -/
theorem mirror_left (N : ℕ) (side X Y x y : ℝ) : turn N side X Y (-side - x) y = turn N side X Y x y := by
  have h1 : -side - x - X = -(x - (-side - X)) := by ring
  have h2 : -side - x - (-side - X) = -(x - X) := by ring
  simp only [turn, h1, h2, theta_left, unit_neg, unit_conj, map_neg, Complex.conj_conj]; ring

/-- and so is the right one, -/
theorem mirror_right (N : ℕ) {side : ℝ} (hs : side ≠ 0) (X Y x y : ℝ) : turn N side X Y (side - x) y = turn N side X Y x y := by
  have hw : 2 * side ≠ 0 := by positivity
  have h1 : side - x - X = -(x - (-side - X)) + 2 * side := by ring
  have h2 : side - x - (-side - X) = -(x - X) + 2 * side := by ring
  simp only [turn, h1, h2, theta_far N hw, theta_left, neg_neg, unit_conj, Complex.conj_conj]; ring

/-- and the lower one. -/
theorem mirror_below (N : ℕ) (side X Y x y : ℝ) : turn N side X Y x (-side - y) = turn N side X Y x y := by
  have h1 : -side - y - Y = -(y - (-side - Y)) := by ring
  have h2 : -side - y - (-side - Y) = -(y - Y) := by ring
  simp only [turn, h1, h2, theta_down, unit_conj, Complex.conj_conj]; ring

/-- What is its own mirror image has no slope at the mirror: no flow goes through. -/
theorem mirror_still {f : ℝ → ℂ} {at_ : ℝ} (h : ∀ x, f (2 * at_ - x) = f x) {f' : ℂ} (hf : HasDerivAt f f' at_) : f' = 0 := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * at_ - x) (-1) at_ := by simpa using (hasDerivAt_id at_).const_sub (2 * at_)
  have h2 := HasDerivAt.scomp_of_eq at_ hf h1 (by ring)
  have h3 : (f ∘ fun x => 2 * at_ - x) = f := funext h
  rw [h3] at h2
  have := h2.unique hf
  simp only [neg_smul, one_smul] at this
  exact self_eq_neg.1 this.symm

/-- **Right at a vortex** the phase goes round once: there `theta` is 0, and grows as `c·(x + iy)` with one `c > 0` for both directions. -/
theorem vortex_turn {wide : ℝ} (hw : 0 < wide) : theta 8 wide 0 0 = 0 ∧ ∃ c : ℝ, 0 < c ∧
    HasDerivAt (fun x => theta 8 wide x 0) (c : ℂ) 0 ∧ HasDerivAt (fun y => theta 8 wide 0 y) (I * c) 0 := by
  refine ⟨by simp [theta], ∑ j ∈ range 8, (-1) ^ j * exp (-π * j * (j + 1)) * ((2 * j + 1) * π / wide), ?_, ?_, ?_⟩
  · have e : ∑ j ∈ range 8, (-1) ^ j * exp (-π * j * (j + 1)) * ((2 * j + 1) * π / wide)
        = π / wide * ∑ j ∈ range 8, (-1) ^ j * exp (-π * j * (j + 1)) * (2 * j + 1) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine mul_pos (by positivity) ?_
    rw [sum_range_succ']
    have h1 : exp (-(6 : ℝ)) ≤ 1 / 300 := by
      have : (300 : ℝ) ≤ exp 6 := by
        have h2 : exp 6 = exp 1 ^ 6 := by rw [← exp_nat_mul]; norm_num
        rw [h2]
        calc (300 : ℝ) ≤ 2.7 ^ 6 := by norm_num
          _ ≤ _ := by gcongr; exact (by norm_num : (2.7 : ℝ) ≤ 2.7182818283).trans exp_one_gt_d9.le
      rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) this
    have h2 : ∀ j ∈ range 7, -(1 / 20 : ℝ) ≤ (-1) ^ (j + 1) * exp (-π * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) * (2 * ((j + 1 : ℕ) : ℝ) + 1) := fun j hj => by
      have hj7 : (j : ℝ) ≤ 6 := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
      have h3 : exp (-π * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) ≤ exp (-6) := by
        refine exp_le_exp.2 ?_
        push_cast; nlinarith [Real.pi_gt_three, mul_nonneg hj0 hj0, mul_nonneg pi_pos.le hj0, mul_nonneg pi_pos.le (mul_nonneg hj0 hj0)]
      have h4 := exp_pos (-π * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1))
      have h5 : |(-1 : ℝ) ^ (j + 1) * exp (-π * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 1)) * (2 * ((j + 1 : ℕ) : ℝ) + 1)| ≤ 1 / 20 := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos h4, abs_of_pos (by positivity)]
        push_cast at h3 h4 ⊢
        nlinarith
      exact (abs_le.1 h5).1
    have h6 := sum_le_sum h2
    simp only [sum_const, card_range, nsmul_eq_mul] at h6
    norm_num at h6 ⊢
    linarith
  · have h : ∀ j : ℕ, HasDerivAt (fun x : ℝ => (((-1) ^ j * exp (-π * j * (j + 1)) : ℝ) : ℂ) *
        ((sin ((2 * j + 1) * π / wide * x) * cosh ((2 * j + 1) * π / wide * 0) : ℝ) + I * (cos ((2 * j + 1) * π / wide * x) * sinh ((2 * j + 1) * π / wide * 0) : ℝ)))
        (((-1) ^ j * exp (-π * j * (j + 1)) * ((2 * j + 1) * π / wide) : ℝ) : ℂ) 0 := fun j => by
      simp only [mul_zero, Real.cosh_zero, Real.sinh_zero, mul_one, Complex.ofReal_zero, add_zero]
      have h1 : HasDerivAt (fun x : ℝ => (2 * j + 1) * π / wide * x) ((2 * j + 1) * π / wide) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((2 * j + 1) * π / wide)
      have h2 := (h1.sin.ofReal_comp).const_mul (((-1) ^ j * exp (-π * j * (j + 1)) : ℝ) : ℂ)
      refine h2.congr_deriv ?_
      rw [mul_zero, cos_zero, one_mul, ← Complex.ofReal_mul]
    have := HasDerivAt.fun_sum (u := range 8) fun j _ => h j
    refine this.congr_deriv ?_; push_cast; rfl
  · have h : ∀ j : ℕ, HasDerivAt (fun y : ℝ => (((-1) ^ j * exp (-π * j * (j + 1)) : ℝ) : ℂ) *
        ((sin ((2 * j + 1) * π / wide * 0) * cosh ((2 * j + 1) * π / wide * y) : ℝ) + I * (cos ((2 * j + 1) * π / wide * 0) * sinh ((2 * j + 1) * π / wide * y) : ℝ)))
        (I * (((-1) ^ j * exp (-π * j * (j + 1)) * ((2 * j + 1) * π / wide) : ℝ) : ℂ)) 0 := fun j => by
      simp only [mul_zero, sin_zero, cos_zero, zero_mul, one_mul, Complex.ofReal_zero, zero_add]
      have h1 : HasDerivAt (fun x : ℝ => (2 * j + 1) * π / wide * x) ((2 * j + 1) * π / wide) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((2 * j + 1) * π / wide)
      have h2 := ((h1.sinh.ofReal_comp).const_mul I).const_mul (((-1) ^ j * exp (-π * j * (j + 1)) : ℝ) : ℂ)
      refine h2.congr_deriv ?_
      rw [mul_zero, Real.cosh_zero, one_mul, mul_left_comm, ← Complex.ofReal_mul]
    have := HasDerivAt.fun_sum (u := range 8) fun j _ => h j
    refine this.congr_deriv ?_; push_cast; rw [mul_sum]

/-- `_CORE`. -/
noncomputable def core : ℝ := 1 / 0.8249 ^ 2

/-- **The hole**: with the factor `√(r²/(r² + soft))` the size of `ψ` starts as `0.8249·r/ξ`. -/
theorem hole_slope {ξ : ℝ} (hξ : 0 < ξ) : (∀ r, 0 ≤ r → √(r ^ 2 / (r ^ 2 + core * ξ ^ 2)) = r / √(r ^ 2 + core * ξ ^ 2)) ∧
    HasDerivAt (fun r => r / √(r ^ 2 + core * ξ ^ 2)) (0.8249 / ξ) 0 := by
  have hc : 0 < core := by rw [core]; positivity
  refine ⟨fun r hr => by rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hr], ?_⟩
  have h1 : HasDerivAt (fun r : ℝ => √(r ^ 2 + core * ξ ^ 2)) 0 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).fun_pow 2).add_const (core * ξ ^ 2)).sqrt (by simp only [id]; positivity)
    simpa using this
  refine ((hasDerivAt_id (0 : ℝ)).fun_div h1 (by positivity)).congr_deriv ?_
  have h2 : √((0 : ℝ) ^ 2 + core * ξ ^ 2) = ξ / 0.8249 := by
    rw [zero_pow two_ne_zero, zero_add, core, show 1 / 0.8249 ^ 2 * ξ ^ 2 = (ξ / 0.8249) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  simp only [id, h2, mul_zero, sub_zero, one_mul]
  field_simp

end Imprint

/-! ### Settling -/

/-- How many steps `settle` takes. -/
noncomputable def settleSteps (time μ ħ : ℝ) : ℕ := max ⌊time * μ / (0.2 * ħ) + 0.5⌋₊ 1

/-- They fill the time, and none is longer than `0.3ħ/μ`. From a time of `ħ/μ` on they are near `0.2ħ/μ`. -/
theorem settle_steps {time μ ħ : ℝ} (ht : 0 < time) (hμ : 0 < μ) (hħ : 0 < ħ) :
    (settleSteps time μ ħ : ℝ) * (time / settleSteps time μ ħ) = time ∧ time / settleSteps time μ ħ * μ / ħ ≤ 0.3 := by
  set x := time * μ / (0.2 * ħ) with hx
  have h1 : (1 : ℝ) ≤ settleSteps time μ ħ := by exact_mod_cast le_max_right _ _
  have h2 : x < settleSteps time μ ħ + 0.5 := by
    have h3 := Nat.lt_floor_add_one (x + 0.5)
    have h4 : (⌊x + 0.5⌋₊ : ℝ) ≤ settleSteps time μ ħ := by exact_mod_cast le_max_left _ _
    linarith
  refine ⟨by field_simp, ?_⟩
  have h5 : time / settleSteps time μ ħ * μ / ħ = 0.2 * x / settleSteps time μ ħ := by rw [hx]; field_simp
  rw [h5, div_le_iff₀ (by positivity)]
  nlinarith

/-- Half a kick of `settle`, with `s` for `step`. -/
noncomputable def half (s g μ V : ℝ) (z : ℂ) : ℂ := (exp (-s / 2 * (V + g * Complex.normSq z - μ)) : ℝ) * z

/-- It turns no phase, so that a vortex stays where it is but for what the fading of the waves does, and the fluid at rest, `V = 0` and `g|ψ|² = μ`, stays as
it is. -/
theorem settle_phase (s g μ V : ℝ) (z : ℂ) : (half s g μ V z).arg = z.arg ∧ (V + g * Complex.normSq z = μ → half s g μ V z = z) := by
  refine ⟨by rw [half, Complex.arg_real_mul _ (exp_pos _)], fun h => ?_⟩
  rw [half, h, sub_self, mul_zero, exp_zero, Complex.ofReal_one, one_mul]

/-- **It brings the density to `μ/g`**: where `V = 0`, the logarithm `u` of `g|ψ|²/μ` comes nearer to 0 and does not change its sign, if `s·g|ψ|²` and `s·μ`
are at most 1. With the steps of `settle_steps` that is so up to a density of three times the usual one. -/
theorem settle_toward {s g μ : ℝ} (hs : 0 < s) (hg : 0 < g) (hμ : 0 < μ) {z : ℂ} (hz : z ≠ 0) (h1 : s * μ ≤ 1) (h2 : s * (g * Complex.normSq z) ≤ 1) :
    let u := fun z => Real.log (g * Complex.normSq z / μ)
    u (half s g μ 0 z) = u z - s * (g * Complex.normSq z - μ) ∧ |u (half s g μ 0 z)| ≤ |u z| ∧ 0 ≤ u (half s g μ 0 z) * u z := by
  intro u
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  have e : u (half s g μ 0 z) = u z - s * (g * Complex.normSq z - μ) := by
    have : g * Complex.normSq (half s g μ 0 z) / μ = g * Complex.normSq z / μ * exp (-(s * (g * Complex.normSq z - μ))) := by
      rw [half, Complex.normSq_mul, Complex.normSq_ofReal, ← exp_add]
      have : exp (-s / 2 * (0 + g * Complex.normSq z - μ) + -s / 2 * (0 + g * Complex.normSq z - μ)) = exp (-(s * (g * Complex.normSq z - μ))) := by congr 1; ring
      rw [this]; ring
    simp only [u]
    rw [this, Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]; ring
  have hq : 0 < g * Complex.normSq z / μ := by positivity
  -- `1 − 1/q ≤ log q ≤ q − 1`
  have a1 := Real.log_le_sub_one_of_pos hq
  have a2 := Real.one_sub_inv_le_log_of_pos hq
  have b1 : s * (g * Complex.normSq z - μ) = s * μ * (g * Complex.normSq z / μ - 1) := by field_simp
  have b2 : s * (g * Complex.normSq z - μ) = s * (g * Complex.normSq z) * (1 - (g * Complex.normSq z / μ)⁻¹) := by field_simp
  refine ⟨e, ?_⟩
  rw [e]
  set q := g * Complex.normSq z / μ with hqd
  have hu : u z = Real.log q := rfl
  rw [hu]
  rcases le_total 1 q with h | h
  · have c0 : 0 ≤ Real.log q := Real.log_nonneg h
    have c1 : 0 ≤ 1 - q⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ h)
    have c2 : s * (g * Complex.normSq z - μ) ≤ 1 - q⁻¹ := by rw [b2]; exact mul_le_of_le_one_left c1 h2
    have c3 : 0 ≤ s * (g * Complex.normSq z - μ) := by rw [b2]; positivity
    refine ⟨?_, mul_nonneg (by linarith) c0⟩
    rw [abs_of_nonneg (by linarith), abs_of_nonneg c0]; linarith
  · have c0 : Real.log q ≤ 0 := Real.log_nonpos hq.le h
    have c2 : q - 1 ≤ s * (g * Complex.normSq z - μ) := by rw [b1]; nlinarith [mul_pos hs hμ]
    have c3 : s * (g * Complex.normSq z - μ) ≤ 0 := by rw [b1]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    refine ⟨?_, mul_nonneg_of_nonpos_of_nonpos (by linarith) c0⟩
    rw [abs_of_nonpos (by linarith), abs_of_nonpos c0]; linarith

/-! ### Whether neighbours turn alike -/

section Likeness

/-- `j` is the neighbour that `argmin` finds for the vortex `i`: the first of the nearest others. -/
def Nearest {n : ℕ} (far : Fin n → Fin n → ℝ) (i j : Fin n) : Prop := j ≠ i ∧ (∀ k, k ≠ i → far i j ≤ far i k) ∧ ∀ k < j, k ≠ i → far i j < far i k

/-- Among two or more vortices each has one, and only one. -/
theorem nearest_one {n : ℕ} (hn : 2 ≤ n) (far : Fin n → Fin n → ℝ) (i : Fin n) : ∃! j, Nearest far i j := by
  classical
  have hne : (univ.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
  obtain ⟨m, hm, hmin⟩ := exists_min_image (univ.erase i) (far i) hne
  let S := (univ.erase i).filter fun j => far i j = far i m
  have hS : S.Nonempty := ⟨m, mem_filter.2 ⟨hm, rfl⟩⟩
  have hj := S.min'_mem hS
  set j := S.min' hS
  obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
  refine ⟨j, ⟨(mem_erase.1 hj1).1, fun k hk => hj2 ▸ hmin k (mem_erase.2 ⟨hk, mem_univ k⟩), fun k hk hki => ?_⟩, ?_⟩
  · refine lt_of_le_of_ne (hj2 ▸ hmin k (mem_erase.2 ⟨hki, mem_univ k⟩)) fun h => ?_
    exact absurd (S.min'_le k (mem_filter.2 ⟨mem_erase.2 ⟨hki, mem_univ k⟩, by rw [← h, hj2]⟩)) (not_le.2 hk)
  · rintro k ⟨k1, k2, k3⟩
    rcases lt_trichotomy k j with h | h | h
    · have := (hj2 ▸ hmin k (mem_erase.2 ⟨k1, mem_univ k⟩) : far i j ≤ far i k)
      have h1 := k2 j (mem_erase.1 hj1).1
      exact absurd (S.min'_le k (mem_filter.2 ⟨mem_erase.2 ⟨k1, mem_univ k⟩, by rw [← hj2]; exact le_antisymm h1 this⟩)) (not_le.2 h)
    · exact h
    · exact absurd (k3 j h (mem_erase.1 hj1).1) (not_lt.2 (hj2 ▸ hmin k (mem_erase.2 ⟨k1, mem_univ k⟩)))

/-- `likeness`, from the squares of the distances and the signs. -/
noncomputable def likeness {n : ℕ} (far : Fin n → Fin n → ℝ) (sign : Fin n → Bool) : ℝ := by
  classical
  exact if h : 2 ≤ n then ((univ.filter fun i => sign (nearest_one h far i).choose = sign i).card : ℝ) / n else 1 / 2

/-- **Signs drawn by lot**: the mean of `likeness` over all ways to give `n` vortices their signs is a half, wherever they are. -/
theorem likeness_mean {n : ℕ} (far : Fin n → Fin n → ℝ) : (∑ sign : Fin n → Bool, likeness far sign) / 2 ^ n = 1 / 2 := by
  classical
  have hc : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
  by_cases h : 2 ≤ n
  · have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    let near := fun i => (nearest_one h far i).choose
    have ne : ∀ i, near i ≠ i := fun i => (nearest_one h far i).choose_spec.1.1
    -- turning the sign of `i` alone changes the answer for `i`
    have half : ∀ i, 2 * ∑ sign : Fin n → Bool, (if sign (near i) = sign i then (1 : ℝ) else 0) = 2 ^ n := fun i => by
      have flip : ∑ sign : Fin n → Bool, (if sign (near i) = sign i then (1 : ℝ) else 0) = ∑ sign : Fin n → Bool, (if sign (near i) = sign i then (0 : ℝ) else 1) := by
        refine sum_bij' (fun s _ => Function.update s i (!s i)) (fun s _ => Function.update s i (!s i)) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro s _; simp
        · intro s _; simp
        · intro s _
          simp only [Function.update_self, Function.update_of_ne (ne i)]
          cases s (near i) <;> cases s i <;> simp
      rw [two_mul]; nth_rw 2 [flip]
      rw [← sum_add_distrib, ← hc, ← nsmul_one, ← card_univ, ← sum_const]
      exact sum_congr rfl fun s _ => by split_ifs <;> norm_num
    have e : ∀ s : Fin n → Bool, likeness far s = (∑ i, if s (near i) = s i then (1 : ℝ) else 0) / n := fun s => by
      rw [likeness, dite_eq_left h, sum_boole]
    simp only [e]
    rw [← sum_div, sum_comm]
    have h2 : ∀ i ∈ (univ : Finset (Fin n)), ∑ sign : Fin n → Bool, (if sign (near i) = sign i then (1 : ℝ) else 0) = 2 ^ n / 2 := fun i _ => by linarith [half i]
    rw [sum_congr rfl h2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have e : ∀ s : Fin n → Bool, likeness far s = 1 / 2 := fun s => by rw [likeness, dite_eq_right h]
    simp only [e]
    rw [sum_const, card_univ, nsmul_eq_mul, hc]; field_simp

end Likeness

/-! ### `Directions` -/

/-- `share[a]` for a distance `r` in steps of the radial grid, whose six points start at `from`. -/
noncomputable def share (r from_ : ℝ) (a : ℕ) : ℝ := ∏ b ∈ (range 6).erase a, (r - from_ - b) / (a - b)

/-- **The shares are exact up to the fifth power**: what a polynomial of a degree of 5 or less has at the six points adds up to what it has at `r`. In
particular they add up to 1. -/
theorem shares_exact (p : Polynomial ℝ) (hp : p.degree < 6) (r from_ : ℝ) : ∑ a ∈ range 6, share r from_ a * p.eval (from_ + a) = p.eval r := by
  have inj : Set.InjOn (fun a : ℕ => from_ + (a : ℝ)) (range 6 : Finset ℕ) := fun a _ b _ h => by simpa using h
  have h := Lagrange.eq_interpolate (s := range 6) (v := fun a : ℕ => from_ + (a : ℝ)) (f := p) inj (by simpa using hp)
  conv_rhs => rw [h]
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun a _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, Lagrange.basis, Polynomial.eval_prod, share]
  congr 1
  refine prod_congr rfl fun b _ => ?_
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, add_sub_add_left_eq_sub,
      div_eq_mul_inv, mul_comm]
  congr 1; ring

/-- `v` in `#around` without `other`, for `j ≤ i`, from a field `E` that is the same at a place and at the opposite one. The code finds the place `−i` at `m −
i`. -/
noncomputable def aroundOne (E : ℤ → ℤ → ℝ) (i j : ℕ) : ℝ :=
  (E i j + E (-i) j + if i = j then 0 else E j i + E j (-i)) * if j ≠ 0 then 2 else if i ≠ 0 then 1 else 0.5

lemma sum_both (f : ℤ → ℝ) (n : ℕ) : ∑ i ∈ Ioo (-(n + 1 : ℤ)) (n + 1), f i = f 0 + ∑ j ∈ range n, (f (j + 1) + f (-(j + 1))) := by
  induction n with
  | zero => rw [show Ioo (-(((0 : ℕ) : ℤ) + 1)) (((0 : ℕ) : ℤ) + 1) = {0} by decide]; simp
  | succ n ih =>
    have e : Ioo (-((n + 1 : ℕ) + 1 : ℤ)) ((n + 1 : ℕ) + 1) = insert (n + 1 : ℤ) (insert (-(n + 1 : ℤ)) (Ioo (-(n + 1 : ℤ)) (n + 1))) := by
      ext i; simp only [mem_insert, mem_Ioo]; push_cast; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Ioo]; omega), sum_insert (by simp), ih, sum_range_succ]; ring

/-- **Each pair of places is counted once.** What `#around` gathers over `0 ≤ j ≤ i < n` is the sum over all `|i| < n`, `|j| < n`. The field may have any
weight in it that goes by the distance, so the same is true at each distance by itself. -/
theorem around_all (E : ℤ → ℤ → ℝ) (hE : ∀ i j, E (-i) (-j) = E i j) (n : ℕ) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range (i + 1), aroundOne E i j = ∑ i ∈ Ioo (-(n + 1 : ℤ)) (n + 1), ∑ j ∈ Ioo (-(n + 1 : ℤ)) (n + 1), E i j := by
  simp only [sum_both]
  induction n with
  | zero => simp [aroundOne]; ring
  | succ n ih =>
    rw [sum_range_succ, ih]
    have opp : ∀ i j, E (-i) j = E i (-j) := fun i j => by rw [← hE i (-j), neg_neg]
    have row : ∑ j ∈ range (n + 1 + 1), aroundOne E (n + 1) j = 2 * E (n + 1) 0 + 2 * E 0 (n + 1)
        + ∑ j ∈ range n, 2 * (E (n + 1) (j + 1) + E (n + 1) (-(j + 1)) + E (j + 1) (n + 1) + E (j + 1) (-(n + 1))) + 2 * (E (n + 1) (n + 1) + E (n + 1) (-(n + 1))) := by
      rw [sum_range_succ', sum_range_succ]
      have a0 : aroundOne E (n + 1) 0 = 2 * E (n + 1) 0 + 2 * E 0 (n + 1) := by
        have h1 := opp (n + 1) 0; have h2 := opp 0 (n + 1); rw [neg_zero] at h1 h2
        simp only [aroundOne]; push_cast; rw [h1, ← h2]; simp; ring
      have a1 : aroundOne E (n + 1) (n + 1) = 2 * (E (n + 1) (n + 1) + E (n + 1) (-(n + 1))) := by
        simp only [aroundOne]; push_cast; rw [opp (n + 1)]; simp; ring
      have a2 : ∀ j ∈ range n, aroundOne E (n + 1) (j + 1) = 2 * (E (n + 1) (j + 1) + E (n + 1) (-(j + 1)) + E (j + 1) (n + 1) + E (j + 1) (-(n + 1))) := fun j hj => by
        have : n + 1 ≠ j + 1 := by have := mem_range.1 hj; omega
        simp only [aroundOne, ite_eq_right this, ite_eq_left (Nat.succ_ne_zero j)]; push_cast; rw [opp (n + 1)]; ring
      rw [a0, a1, sum_congr rfl a2]; ring
    rw [row]
    simp only [sum_range_succ, sum_add_distrib, ← mul_sum]
    have o1 : ∑ j ∈ range n, E (-(n + 1)) (j + 1) = ∑ j ∈ range n, E (n + 1) (-(j + 1)) := sum_congr rfl fun j _ => opp _ _
    have o2 : ∑ j ∈ range n, E (-(n + 1)) (-(j + 1)) = ∑ j ∈ range n, E (n + 1) (j + 1) := sum_congr rfl fun j _ => hE _ _
    have o3 : ∑ j ∈ range n, E (-(j + 1)) (n + 1) = ∑ j ∈ range n, E (j + 1) (-(n + 1)) := sum_congr rfl fun j _ => opp _ _
    have o4 : ∑ j ∈ range n, E (-(j + 1)) (-(n + 1)) = ∑ j ∈ range n, E (j + 1) (n + 1) := sum_congr rfl fun j _ => hE _ _
    have p1 : E (-(n + 1)) 0 = E (n + 1) 0 := by have := opp (n + 1) 0; rwa [neg_zero] at this
    have p2 : E 0 (-(n + 1)) = E 0 (n + 1) := by have := opp 0 (n + 1); rw [neg_zero] at this; exact this.symm
    have p3 := opp (n + 1) (n + 1)
    have p4 := hE (n + 1) (n + 1)
    linear_combination (-1 : ℝ) * o1 - o2 - o3 - o4 - p1 - p2 - p3 - p4

/-! ### The grid of the lab -/

/-- `cells` in `gridFor`, for a grid of `n` points. -/
noncomputable def cells (side : ℝ) (n : ℕ) : ℕ := min (2 * ⌊side / 1.9 + 0.5⌋₊) (2 * ⌊((n : ℝ) - 20) / 2⌋₊)

/-- `dx` and `dt` there. -/
noncomputable def labDx (side : ℝ) (n : ℕ) : ℝ := side / cells side n
noncomputable def labDt (side : ℝ) (n : ℕ) : ℝ := min (0.25 * labDx side n * labDx side n) 0.3

/-- **The lab's step in time is always short enough**: whatever the box and the grid, it is below `longestStep`, so that no wave on the fluid at rest grows by
the method (`Fluid.calm_on_grid`). -/
theorem lab_calm {side : ℝ} {n : ℕ} (h : 0 < labDx side n) : 0 < labDt side n ∧ π ^ 2 * labDt side n / labDx side n ^ 2 + 2 * arctan (labDt side n) < π := by
  have h0 : 0 < labDt side n := by rw [labDt]; exact lt_min (by positivity) (by norm_num)
  refine ⟨h0, ?_⟩
  have h1 : labDt side n ≤ 0.25 * labDx side n ^ 2 := by rw [labDt, sq, ← mul_assoc]; exact min_le_left _ _
  have h2 : labDt side n ≤ 0.3 := min_le_right _ _
  have h3 : π ^ 2 * labDt side n / labDx side n ^ 2 ≤ π ^ 2 * 0.25 := by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg π]
  have h4 : arctan (labDt side n) ≤ labDt side n := arctan_le_self h0.le
  nlinarith [pi_gt_d2, pi_lt_d2]

/-- **The box fits**, with at least ten points of dark on either side, and the points are at most 1.12 healing lengths apart, as `n` is chosen, for a box at
least 8 across. -/
theorem lab_grid {side : ℝ} {n : ℕ} (h8 : 8 ≤ side) (hn : Even n) (h : side / ((n : ℝ) - 20) ≤ 1.12) (h20 : 20 < n) :
    cells side n + 20 ≤ n ∧ 0 < labDx side n ∧ labDx side n ≤ 1.12 := by
  obtain ⟨k, rfl⟩ := hn
  have hk : 10 < k := by omega
  have hk' : (10 : ℝ) < k := by exact_mod_cast hk
  have e : ⌊(((k + k : ℕ) : ℝ) - 20) / 2⌋₊ = k - 10 := by
    have : (((k + k : ℕ) : ℝ) - 20) / 2 = ((k - 10 : ℕ) : ℝ) := by rw [Nat.cast_sub hk.le]; push_cast; ring
    rw [this, Nat.floor_natCast]
  have hc : cells side (k + k) = min (2 * ⌊side / 1.9 + 0.5⌋₊) (2 * (k - 10)) := by rw [cells, e]
  have hle : cells side (k + k) + 20 ≤ k + k := by rw [hc]; have := min_le_right (2 * ⌊side / 1.9 + 0.5⌋₊) (2 * (k - 10)); omega
  have hlow : side ≤ 1.12 * cells side (k + k) := by
    rw [hc, Nat.cast_min, mul_min_of_nonneg _ _ (by norm_num)]
    refine le_min ?_ ?_
    · have := Nat.lt_floor_add_one (side / 1.9 + 0.5)
      push_cast
      have h9 : side / 1.9 - 0.5 < ⌊side / 1.9 + 0.5⌋₊ := by linarith
      have h10 : side / 1.9 = side * (10 / 19) := by ring
      rw [h10] at h9 ⊢
      linarith
    · rw [div_le_iff₀ (by push_cast; linarith)] at h
      push_cast [Nat.cast_sub hk.le] at h ⊢; linarith
  have hpos : (0 : ℝ) < cells side (k + k) := by nlinarith
  exact ⟨hle, div_pos (by linarith) hpos, (div_le_iff₀ hpos).2 hlow⟩

end QMKitChecks.FluidParts
