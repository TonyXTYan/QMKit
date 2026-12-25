/-
The paths that a pilot wave gives a particle behind slits with soft edges, as `demos/parts/slit-paths.js` works them out.
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The pilot wave keeps Born's rule

In the lab "Interpretations" four stories share one list of dots. Three of them take each dot straight from `|ψ|²` at the screen. The fourth starts a particle
at the slits and moves it with the velocity `Im (ψ' / ψ)`, and the page says that it ends on the same dot. That holds for this
wave, one free Gaussian behind each slit, whatever their number and places:

* `wave_moves` : `wave` solves `i ∂ψ/∂t = -½ ∂²ψ/∂y²`, `ħ = m = 1`.
* `share_kept` : along a path, the share of `|ψ|²` below the particle never changes. So a start with a share `u` below it ends at the place on the screen with the share
  `u` below it, which is how the other three stories draw the dot.
* `never_meet` : two particles never change places.
* `middle_kept` : with the slits placed like mirror images, nothing crosses the line between them. A dot in the upper half came through the upper slit.

`wave` is the one of the code up to a constant factor, which changes neither shares nor velocities. A path is taken as given, as a solution of its equation. Where `ψ = 0` the velocity counts
as 0. How well `path` follows that equation in steps is not covered, but by `share_kept` the page can see it: it is how far a path ends from its dot.
-/

namespace QMKitChecks.SlitPaths

open Complex MeasureTheory Filter Topology Set
open scoped ComplexConjugate

/-! ### Whatever flows

Two facts about any density `ρ` and flow `j` with `∂ρ/∂t = -g` and `∂j/∂y = g`. -/

/-- A function of two numbers with a continuous slope along each has a derivative in both together. -/
lemma both_ways {f f₁ f₂ : ℝ → ℝ → ℝ} (d₁ : ∀ s z, HasDerivAt (fun s => f s z) (f₁ s z) s) (d₂ : ∀ s z, HasDerivAt (fun z => f s z) (f₂ s z) z)
    (c₁ : Continuous fun p : ℝ × ℝ => f₁ p.1 p.2) (c₂ : Continuous fun p : ℝ × ℝ => f₂ p.1 p.2) (s z : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2)
      ((ContinuousLinearMap.toSpanSingleton ℝ (f₁ s z)).coprod (ContinuousLinearMap.toSpanSingleton ℝ (f₂ s z))) (s, z) := by
  have T : Continuous fun r : ℝ => ContinuousLinearMap.toSpanSingleton ℝ r := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  exact (hasStrictFDerivAt_uncurry_coprod (u := ((s, z) : ℝ × ℝ)) (f := f) (f₁ := fun s z => ContinuousLinearMap.toSpanSingleton ℝ (f₁ s z))
    (f₂ := fun s z => ContinuousLinearMap.toSpanSingleton ℝ (f₂ s z)) (Eventually.of_forall fun v => (d₁ v.1 v.2).hasFDerivAt)
    (Eventually.of_forall fun v => (d₂ v.1 v.2).hasFDerivAt) (T.comp c₁).continuousAt (T.comp c₂).continuousAt).hasFDerivAt

/-- What lies between `a` and `y` changes by what flows in at one and out at the other, and by how far `y` moves. -/
lemma part_changes {ρ j g : ℝ → ℝ → ℝ} (cρ : Continuous fun p : ℝ × ℝ => ρ p.1 p.2) (cj : Continuous fun p : ℝ × ℝ => j p.1 p.2)
    (cg : Continuous fun p : ℝ × ℝ => g p.1 p.2) (dt : ∀ y t, HasDerivAt (fun s => ρ y s) (-g y t) t) (dy : ∀ y t, HasDerivAt (fun x => j x t) (g y t) y)
    (a t y : ℝ) : HasFDerivAt (fun p : ℝ × ℝ => ∫ x in a..p.2, ρ x p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (j a t - j y t)).coprod (ContinuousLinearMap.toSpanSingleton ℝ (ρ y t))) (t, y) := by
  have cs : ∀ s, Continuous fun x => g x s := fun s => cg.comp (continuous_id.prodMk continuous_const)
  have rs : ∀ s, Continuous fun x => ρ x s := fun s => cρ.comp (continuous_id.prodMk continuous_const)
  refine both_ways (f := fun s z => ∫ x in a..z, ρ x s) (f₁ := fun s z => j a s - j z s) (f₂ := fun s z => ρ z s) (fun s z => ?_)
    (fun s z => intervalIntegral.integral_hasDerivAt_right ((rs s).intervalIntegrable _ _) ((rs s).stronglyMeasurableAtFilter _ _) (rs s).continuousAt)
    ((cj.comp (continuous_const.prodMk continuous_fst)).sub (cj.comp (continuous_snd.prodMk continuous_fst))) (cρ.comp (continuous_snd.prodMk continuous_fst)) t y
  obtain ⟨C, hC⟩ := ((isCompact_uIcc (a := a) (b := z)).prod (isCompact_Icc (a := s - 1) (b := s + 1))).exists_bound_of_continuousOn cg.continuousOn
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := a) (b := z)
    (F := fun s x => ρ x s) (F' := fun s x => -g x s) (x₀ := s) (s := Icc (s - 1) (s + 1))
    (bound := fun _ => C) (Icc_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall fun s => (rs s).aestronglyMeasurable)
    ((rs s).intervalIntegrable _ _) (cs s).neg.aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs => by rw [norm_neg]; exact hC (x, s) ⟨uIoc_subset_uIcc hx, hs⟩)
    intervalIntegrable_const (Eventually.of_forall fun x _ s _ => dt x s)).2
  refine key.congr_deriv ?_
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dy x s) ((cs s).intervalIntegrable _ _)]
  ring

variable {ι : Type*} [Fintype ι]

/-- `4σ² + 2it`; the `a` of the code is one over it. -/
noncomputable def spread (σ t : ℝ) : ℂ := 4 * σ ^ 2 + 2 * t * I

/-- `e^{-(y - c)²/(4σ² + 2it)}`. -/
noncomputable def bump (σ c y t : ℝ) : ℂ := cexp (-((y - c) ^ 2 / spread σ t))

/-- The factor with which every packet thins out as it spreads. -/
noncomputable def thin (σ t : ℝ) : ℂ := spread σ t ^ (-(1 / 2) : ℂ)

/-- `ψ`, from slits with their middles at `c j`. -/
noncomputable def wave (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : ℂ := thin σ t * ∑ j, bump σ (c j) y t

/-- `∂ψ/∂y`. -/
noncomputable def slope (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : ℂ := thin σ t * ∑ j, -(2 * (y - c j) / spread σ t) * bump σ (c j) y t

/-- `∂²ψ/∂y²`. -/
noncomputable def bend (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : ℂ :=
  thin σ t * ∑ j, ((2 * (y - c j) / spread σ t) ^ 2 - 2 / spread σ t) * bump σ (c j) y t

/-- `|ψ|²`. -/
noncomputable def density (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : ℝ := normSq (wave σ c y t)

/-- The guiding equation's velocity, `Im (ψ' / ψ)`. -/
noncomputable def velocity (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : ℝ := (slope σ c y t / wave σ c y t).im

/-- What flows past `y`, `Im (ψ* ψ')`. -/
noncomputable def flow (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : ℝ := (conj (wave σ c y t) * slope σ c y t).im

/-- How fast the flow grows along `y`, which is how fast `|ψ|²` goes down. -/
noncomputable def gain (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : ℝ := (conj (wave σ c y t) * bend σ c y t).im

/-- The share of the wave below `y`, times the whole. -/
noncomputable def below (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : ℝ := ∫ x in Iic y, density σ c x t

section wave
variable {σ : ℝ} (hσ : 0 < σ) (c : ι → ℝ)
include hσ

omit hσ in
lemma spread_re (t : ℝ) : (spread σ t).re = 4 * σ ^ 2 := by
  simp [spread, ← ofReal_pow]

lemma spread_ne (t : ℝ) : spread σ t ≠ 0 := fun h => by
  have h1 := spread_re (σ := σ) t
  have h2 : 0 < 4 * σ ^ 2 := by positivity
  rw [h, zero_re] at h1
  linarith

lemma spread_slit (t : ℝ) : spread σ t ∈ slitPlane := Or.inl (by rw [spread_re]; positivity)

omit hσ in
lemma hasDerivAt_spread (t : ℝ) : HasDerivAt (spread σ) (2 * I) t := by
  have := ((hasDerivAt_id (t : ℂ)).comp_ofReal.const_mul (2 * I)).const_add (4 * (σ : ℂ) ^ 2)
  refine (this.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [spread, id]; ring

omit hσ in
lemma continuous_spread : Continuous (spread σ) := by unfold spread; fun_prop

lemma hasDerivAt_thin (t : ℝ) : HasDerivAt (thin σ) (-(I / spread σ t) * thin σ t) t := by
  have h := (hasStrictDerivAt_cpow_const (c := (-(1 / 2) : ℂ)) (spread_slit hσ t)).hasDerivAt.scomp t (hasDerivAt_spread (σ := σ) t)
  refine h.congr_deriv ?_
  rw [smul_eq_mul, thin, cpow_sub _ _ (spread_ne hσ t), cpow_one]
  have := spread_ne hσ t
  field_simp

lemma continuous_thin : Continuous (thin σ) := continuous_iff_continuousAt.mpr fun t => (hasDerivAt_thin hσ t).continuousAt

lemma continuous_bump (a : ℝ) : Continuous fun p : ℝ × ℝ => bump σ a p.1 p.2 := by
  unfold bump
  have h1 : Continuous fun p : ℝ × ℝ => spread σ p.2 := continuous_spread.comp continuous_snd
  exact continuous_exp.comp (((by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1 : ℂ) - a) ^ 2).div h1 fun p => spread_ne hσ _).neg)

lemma continuous_wave : Continuous fun p : ℝ × ℝ => wave σ c p.1 p.2 :=
  ((continuous_thin hσ).comp continuous_snd).mul (continuous_finsetSum _ fun j _ => continuous_bump hσ (c j))

lemma continuous_slope : Continuous fun p : ℝ × ℝ => slope σ c p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ => spread σ p.2 := continuous_spread.comp continuous_snd
  exact ((continuous_thin hσ).comp continuous_snd).mul (continuous_finsetSum _ fun j _ =>
    ((by fun_prop : Continuous fun p : ℝ × ℝ => 2 * ((p.1 : ℂ) - c j)).div h1 fun p => spread_ne hσ _).neg.mul (continuous_bump hσ (c j)))

lemma continuous_bend : Continuous fun p : ℝ × ℝ => bend σ c p.1 p.2 := by
  have h1 : Continuous fun p : ℝ × ℝ => spread σ p.2 := continuous_spread.comp continuous_snd
  exact ((continuous_thin hσ).comp continuous_snd).mul (continuous_finsetSum _ fun j _ =>
    ((((by fun_prop : Continuous fun p : ℝ × ℝ => 2 * ((p.1 : ℂ) - c j)).div h1 fun p => spread_ne hσ _).pow 2).sub
      (continuous_const.div h1 fun p => spread_ne hσ _)).mul (continuous_bump hσ (c j)))

lemma continuous_density : Continuous fun p : ℝ × ℝ => density σ c p.1 p.2 := continuous_normSq.comp (continuous_wave hσ c)

lemma continuous_gain : Continuous fun p : ℝ × ℝ => gain σ c p.1 p.2 :=
  continuous_im.comp ((continuous_conj.comp (continuous_wave hσ c)).mul (continuous_bend hσ c))

lemma continuous_flow : Continuous fun p : ℝ × ℝ => flow σ c p.1 p.2 :=
  continuous_im.comp ((continuous_conj.comp (continuous_wave hσ c)).mul (continuous_slope hσ c))

omit hσ in
lemma hasDerivAt_bump_y (a y t : ℝ) : HasDerivAt (fun x => bump σ a x t) (-(2 * (y - a) / spread σ t) * bump σ a y t) y := by
  have h : HasDerivAt (fun z : ℂ => cexp (-((z - a) ^ 2 / spread σ t))) (-(2 * (y - a) / spread σ t) * bump σ a y t) (y : ℂ) := by
    have h1 : HasDerivAt (fun z : ℂ => -((z - a) ^ 2 / spread σ t)) (-(2 * (y - a) / spread σ t)) (y : ℂ) :=
      HasDerivAt.congr_deriv ((((hasDerivAt_id (y : ℂ)).sub_const (a : ℂ)).pow 2).div_const (spread σ t)).neg (by simp)
    exact h1.cexp.congr_deriv (by rw [bump]; ring)
  exact h.comp_ofReal

omit hσ in
lemma hasDerivAt_wave_y (y t : ℝ) : HasDerivAt (fun x => wave σ c x t) (slope σ c y t) y :=
  (HasDerivAt.fun_sum fun j _ => hasDerivAt_bump_y (c j) y t).const_mul _

omit hσ in
lemma hasDerivAt_slope_y (y t : ℝ) : HasDerivAt (fun x => slope σ c x t) (bend σ c y t) y := by
  refine HasDerivAt.const_mul (thin σ t) (HasDerivAt.fun_sum fun j _ => ?_)
  have h1 : HasDerivAt (fun x : ℝ => -(2 * ((x : ℂ) - c j) / spread σ t)) (-(2 / spread σ t)) y := by
    have := ((((hasDerivAt_id (y : ℂ)).sub_const (c j : ℂ)).const_mul 2).div_const (spread σ t)).neg.comp_ofReal
    simpa using this
  refine (h1.mul (hasDerivAt_bump_y (c j) y t)).congr_deriv ?_
  ring

/-- **The wave solves the free Schrödinger equation**: `∂ψ/∂t = (i/2) ∂²ψ/∂y²`. -/
theorem wave_moves (y t : ℝ) : HasDerivAt (fun s => wave σ c y s) (I / 2 * bend σ c y t) t := by
  have hs := spread_ne hσ t
  have hb : ∀ j, HasDerivAt (fun s => bump σ (c j) y s) (2 * I * (y - c j) ^ 2 / spread σ t ^ 2 * bump σ (c j) y t) t := fun j => by
    have h1 : HasDerivAt (fun s => -(((y : ℂ) - c j) ^ 2 / spread σ s)) (2 * I * (y - c j) ^ 2 / spread σ t ^ 2) t :=
      HasDerivAt.congr_deriv ((hasDerivAt_const t (((y : ℂ) - c j) ^ 2)).div (hasDerivAt_spread (σ := σ) t) hs).neg (by ring)
    exact h1.cexp.congr_deriv (by rw [bump]; ring)
  refine ((hasDerivAt_thin hσ t).mul (HasDerivAt.fun_sum fun j _ => hb j)).congr_deriv ?_
  rw [bend, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-- `|ψ|²` changes as the flow says. -/
lemma hasDerivAt_density_t (y t : ℝ) : HasDerivAt (fun s => density σ c y s) (-gain σ c y t) t := by
  have h := wave_moves hσ c y t
  have hre : HasDerivAt (fun s => (wave σ c y s).re) (I / 2 * bend σ c y t).re t := (reCLM.hasFDerivAt.comp_hasDerivAt t h)
  have him : HasDerivAt (fun s => (wave σ c y s).im) (I / 2 * bend σ c y t).im t := (imCLM.hasFDerivAt.comp_hasDerivAt t h)
  have := (hre.mul hre).add (him.mul him)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [density, normSq_apply])
  have e1 : (I / 2 * bend σ c y t).re = -(bend σ c y t).im / 2 := by simp [mul_re]; ring
  have e2 : (I / 2 * bend σ c y t).im = (bend σ c y t).re / 2 := by simp [mul_im]; ring
  rw [e1, e2, gain]
  simp only [mul_im, conj_re, conj_im]
  ring

omit hσ in
lemma hasDerivAt_flow_y (y t : ℝ) : HasDerivAt (fun x => flow σ c x t) (gain σ c y t) y := by
  have h1 := hasDerivAt_wave_y (σ := σ) c y t
  have h2 := hasDerivAt_slope_y (σ := σ) c y t
  have hc : HasDerivAt (fun x => conj (wave σ c x t)) (conj (slope σ c y t)) y := (conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y h1)
  have h := imCLM.hasFDerivAt.comp_hasDerivAt y (hc.mul h2)
  refine h.congr_deriv ?_
  simp only [imCLM_apply, add_im]
  have : (conj (slope σ c y t) * slope σ c y t).im = 0 := by rw [mul_comm, mul_conj, ofReal_im]
  rw [this, zero_add, gain]

omit hσ in
/-- Density times velocity is the flow, also where the wave is 0. -/
lemma density_mul_velocity (y t : ℝ) : density σ c y t * velocity σ c y t = flow σ c y t := by
  rw [density, velocity, flow]
  rcases eq_or_ne (wave σ c y t) 0 with h | h
  · simp [h]
  · have h2 : normSq (wave σ c y t) ≠ 0 := fun h0 => h (normSq_eq_zero.mp h0)
    rw [div_eq_mul_inv, inv_def, ← mul_assoc, mul_comm (slope σ c y t), im_mul_ofReal]
    field_simp

/-! ### Between a far place and the particle -/

/-- How the part of the wave between `a` and `y` changes with time and with `y`. -/
lemma hasFDerivAt_part (a t y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => ∫ x in a..p.2, density σ c x p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (flow σ c a t - flow σ c y t)).coprod (ContinuousLinearMap.toSpanSingleton ℝ (density σ c y t))) (t, y) := by
  have h1 := continuous_density hσ c
  have h2 := continuous_flow hσ c
  have h3 := continuous_gain hσ c
  have h4 := hasDerivAt_density_t hσ c
  have h5 := hasDerivAt_flow_y (σ := σ) c
  generalize density σ c = ρ at *
  generalize flow σ c = j at *
  generalize gain σ c = g at *
  exact part_changes h1 h2 h3 h4 h5 a t y

/-- Between a far place `a` and the particle, only what flows past `a` makes a difference. -/
lemma part_kept {Y : ℝ → ℝ} {T : ℝ} (hY : ∀ t ∈ uIcc 0 T, HasDerivAt Y (velocity σ c (Y t) t) t) (a : ℝ) :
    (∫ x in a..Y T, density σ c x T) - ∫ x in a..Y 0, density σ c x 0 = ∫ t in (0 : ℝ)..T, flow σ c a t := by
  have h : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s => ∫ x in a..Y s, density σ c x s) (flow σ c a t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => (s, Y s)) ((1 : ℝ), velocity σ c (Y t) t) t := (hasDerivAt_id t).prodMk (hY t ht)
    have h2 := (hasFDerivAt_part hσ c a t (Y t)).comp_hasDerivAt t h1
    refine h2.congr_deriv ?_
    have := density_mul_velocity (σ := σ) c (Y t) t
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    linarith
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt h (((continuous_flow hσ c).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm

/-! ### Far away there is nothing -/

omit hσ in
lemma norm_bump (a y t : ℝ) : ‖bump σ a y t‖ = Real.exp (-(4 * σ ^ 2 / normSq (spread σ t)) * (y - a) ^ 2) := by
  rw [bump, norm_exp]
  congr 1
  have : (((y : ℂ) - a) ^ 2 / spread σ t) = (((y - a) ^ 2 : ℝ) : ℂ) * (spread σ t)⁻¹ := by push_cast; ring
  rw [this, neg_re, re_ofReal_mul, inv_re, spread_re]
  ring

omit hσ in
lemma normSq_spread (t : ℝ) : normSq (spread σ t) = (4 * σ ^ 2) ^ 2 + (2 * t) ^ 2 := by
  have h2 : (spread σ t).im = 2 * t := by simp [spread, ← ofReal_pow]
  rw [normSq_apply, spread_re, h2]; ring

lemma integrable_density (t : ℝ) : Integrable fun x => density σ c x t := by
  set b := 2 * (4 * σ ^ 2 / normSq (spread σ t)) with hb
  have hb0 : 0 < b := by have := normSq_pos.mpr (spread_ne hσ t); positivity
  have hi : Integrable fun x => normSq (thin σ t) * ((Fintype.card ι : ℝ) * ∑ j, Real.exp (-b * (x - c j) ^ 2)) :=
    ((integrable_finsetSum _ fun j _ => (integrable_exp_neg_mul_sq hb0).comp_sub_right (c j)).const_mul _).const_mul _
  refine hi.mono' ((continuous_density hσ c).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [density, Real.norm_of_nonneg (normSq_nonneg _), wave, normSq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (normSq_nonneg _)
  rw [normSq_eq_norm_sq]
  calc ‖∑ j, bump σ (c j) x t‖ ^ 2 ≤ (∑ j, ‖bump σ (c j) x t‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ (Fintype.card ι : ℝ) * ∑ j, ‖bump σ (c j) x t‖ ^ 2 := by simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖bump σ (c j) x t‖)
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_bump, ← Real.exp_nat_mul]
      congr 1; rw [hb]; push_cast; ring

/-- **Nothing flows in from far below** in any stretch of time. -/
lemma flow_far (T : ℝ) : Tendsto (fun a => ∫ t in (0 : ℝ)..T, flow σ c a t) atBot (𝓝 0) := by
  -- on the whole stretch each packet is below one fixed Gaussian
  set κ := 4 * σ ^ 2 / ((4 * σ ^ 2) ^ 2 + (2 * T) ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨P, hP⟩ := (isCompact_uIcc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn (continuous_thin hσ).continuousOn
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0 left_mem_uIcc)
  let e : ℝ → ℝ := fun a => ∑ j, Real.exp (-κ * (a - c j) ^ 2)
  let f : ℝ → ℝ := fun a => ∑ j, 2 * |a - c j| / (4 * σ ^ 2) * Real.exp (-κ * (a - c j) ^ 2)
  have hsmall : ∀ t ∈ uIcc 0 T, κ ≤ 4 * σ ^ 2 / normSq (spread σ t) := by
    intro t ht
    rw [normSq_spread, hκ]
    have : t ^ 2 ≤ T ^ 2 := by
      have h1 : |t| ≤ |T| := by simpa using abs_sub_left_of_mem_uIcc ht
      exact sq_le_sq.mpr h1
    gcongr 4 * σ ^ 2 / ?_
    nlinarith
  have hb : ∀ a, ∀ t ∈ uIcc 0 T, ∀ j, ‖bump σ (c j) a t‖ ≤ Real.exp (-κ * (a - c j) ^ 2) := by
    intro a t ht j
    rw [norm_bump]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [hsmall t ht, sq_nonneg (a - c j)]
  have hs : ∀ t, 4 * σ ^ 2 ≤ ‖spread σ t‖ := fun t => by
    have := abs_re_le_norm (spread σ t)
    rwa [spread_re, abs_of_pos (by positivity)] at this
  have h1 : ∀ a, ∀ t ∈ uIcc 0 T, ‖wave σ c a t‖ ≤ P * e a := by
    intro a t ht
    rw [wave, norm_mul]
    exact mul_le_mul (hP t ht) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hb a t ht j)) (norm_nonneg _) hP0
  have h2 : ∀ a, ∀ t ∈ uIcc 0 T, ‖slope σ c a t‖ ≤ P * f a := by
    intro a t ht
    rw [slope, norm_mul]
    refine mul_le_mul (hP t ht) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _) hP0
    rw [norm_mul, norm_neg, norm_div, norm_mul]
    have e1 : ‖(a : ℂ) - c j‖ = |a - c j| := by rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    rw [e1, norm_ofNat]
    have := hs t
    have hp : 0 < 4 * σ ^ 2 := by positivity
    gcongr
    exact hb a t ht j
  have far : ∀ (j : ι) (s : ℝ), Tendsto (fun a => |a - c j| ^ s * Real.exp (-κ * (a - c j) ^ 2)) atBot (𝓝 0) := fun j s =>
    ((tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact hκ0 s).mono_left atBot_le_cocompact).comp (tendsto_atBot_add_const_right _ _ tendsto_id)
  have te : Tendsto e atBot (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun j _ => far j 0
    simpa [e] using this
  have tf : Tendsto f atBot (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun j _ => (far j 1).const_mul (2 / (4 * σ ^ 2))
    simp only [Real.rpow_one, mul_zero, Finset.sum_const_zero] at this
    refine this.congr fun a => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hlim : Tendsto (fun a => P * e a * (P * f a) * |T - 0|) atBot (𝓝 0) := by
    simpa using (((te.const_mul P).mul (tf.const_mul P)).mul_const |T - 0|)
  refine squeeze_zero_norm (fun a => ?_) hlim
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  have ht' := uIoc_subset_uIcc ht
  rw [Real.norm_eq_abs, flow]
  refine (abs_im_le_norm _).trans ?_
  rw [norm_mul, norm_conj]
  exact mul_le_mul (h1 a t ht') (h2 a t ht') (norm_nonneg _) ((norm_nonneg _).trans (h1 a t ht'))

/-! ### The paths -/

/-- **The pilot wave keeps Born's rule**: along a path, the share of `|ψ|²` below the particle stays the same. -/
theorem share_kept {Y : ℝ → ℝ} {T : ℝ} (hY : ∀ t ∈ uIcc 0 T, HasDerivAt Y (velocity σ c (Y t) t) t) :
    below σ c (Y T) T = below σ c (Y 0) 0 := by
  have h1 : ∀ y t, Tendsto (fun a => ∫ x in a..y, density σ c x t) atBot (𝓝 (below σ c y t)) := fun y t =>
    intervalIntegral_tendsto_integral_Iic y (integrable_density hσ c t).integrableOn tendsto_id
  have h2 := (h1 (Y T) T).sub (h1 (Y 0) 0)
  have h3 : Tendsto (fun a => ∫ t in (0 : ℝ)..T, flow σ c a t) atBot (𝓝 (below σ c (Y T) T - below σ c (Y 0) 0)) := by
    refine h2.congr fun a => ?_
    exact part_kept hσ c hY a
  exact sub_eq_zero.mp (tendsto_nhds_unique h3 (flow_far hσ c T))

lemma below_mono (t : ℝ) : Monotone fun y => below σ c y t := fun _ _ h =>
  setIntegral_mono_set (integrable_density hσ c t).integrableOn (Eventually.of_forall fun _ => normSq_nonneg _) (Iic_subset_Iic.mpr h).eventuallySubset

/-- At the slits the wave is 0 nowhere. -/
lemma density_start_pos [Nonempty ι] (y : ℝ) : 0 < density σ c y 0 := by
  rw [density, normSq_pos, wave]
  refine mul_ne_zero ?_ ?_
  · rw [thin, Ne, cpow_eq_zero_iff]; exact fun h => spread_ne hσ 0 h.1
  · have : ∑ j, bump σ (c j) y 0 = ((∑ j, Real.exp (-((y - c j) ^ 2 / (4 * σ ^ 2))) : ℝ) : ℂ) := by
      push_cast
      exact Finset.sum_congr rfl fun j _ => by simp [bump, spread]
    rw [this, ofReal_ne_zero]
    exact (Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty).ne'

lemma below_start_strict [Nonempty ι] : StrictMono fun y => below σ c y 0 := by
  intro y z h
  have e : below σ c z 0 - below σ c y 0 = ∫ x in y..z, density σ c x 0 :=
    intervalIntegral.integral_Iic_sub_Iic (integrable_density hσ c 0).integrableOn (integrable_density hσ c 0).integrableOn
  have : 0 < ∫ x in y..z, density σ c x 0 :=
    intervalIntegral.intervalIntegral_pos_of_pos (((continuous_density hσ c).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
      (fun x => density_start_pos hσ c x) h
  simp only
  linarith

/-- **Two particles never change places.** -/
theorem never_meet [Nonempty ι] {Y Z : ℝ → ℝ} {T : ℝ} (hY : ∀ t ∈ uIcc 0 T, HasDerivAt Y (velocity σ c (Y t) t) t)
    (hZ : ∀ t ∈ uIcc 0 T, HasDerivAt Z (velocity σ c (Z t) t) t) (h : Y 0 < Z 0) : Y T < Z T := by
  by_contra! h'
  have h1 := below_mono hσ c T h'
  have h2 := below_start_strict hσ c h
  simp only at h1 h2
  rw [share_kept hσ c hY, share_kept hσ c hZ] at h1
  linarith

omit hσ in
/-- In the middle between slits that are mirror images of each other, nothing moves. -/
lemma velocity_middle (mirror : ι ≃ ι) (hm : ∀ j, c (mirror j) = -c j) (t : ℝ) : velocity σ c 0 t = 0 := by
  have h : ∑ j, -(2 * (((0 : ℝ) : ℂ) - c j) / spread σ t) * bump σ (c j) 0 t = 0 := by
    have e : ∑ j, -(2 * (((0 : ℝ) : ℂ) - c j) / spread σ t) * bump σ (c j) 0 t
        = -∑ j, -(2 * (((0 : ℝ) : ℂ) - c j) / spread σ t) * bump σ (c j) 0 t := by
      conv_lhs => rw [← Equiv.sum_comp mirror]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [bump, hm]
      push_cast
      ring_nf
    exact self_eq_neg.mp e
  rw [velocity, slope, h]
  simp

/-- **No path crosses the middle** between slits that are mirror images: what starts above it ends above it. -/
theorem middle_kept [Nonempty ι] (mirror : ι ≃ ι) (hm : ∀ j, c (mirror j) = -c j) {Y : ℝ → ℝ} {T : ℝ}
    (hY : ∀ t ∈ uIcc 0 T, HasDerivAt Y (velocity σ c (Y t) t) t) (h : 0 < Y 0) : 0 < Y T :=
  never_meet hσ c (Y := fun _ => 0) (fun t _ => by simpa [velocity_middle c mirror hm t] using hasDerivAt_const t (0 : ℝ)) hY h

end wave

end QMKitChecks.SlitPaths
