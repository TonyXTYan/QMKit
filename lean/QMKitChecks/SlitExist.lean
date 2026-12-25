/-
The paths of the pilot wave behind one or two slits exist, for all times and from every start, and their ends can be read from tables of chance:
`demos/parts/slit-paths.js`.
-/
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import QMKitChecks.SlitPaths

/-!
# The paths are there

`SlitPaths.lean` takes a path of the pilot wave as given. Here it is shown to exist. Nothing in the guiding equation `dY/dt = Im (ψ'/ψ)` promises that: where
`ψ = 0` it says nothing, and a path could run into such a place, or off to infinity.

* `one_never_dark`, `two_never_dark` : behind one slit, and behind two alike wherever they are, `ψ` is 0 nowhere at any time. The dark fringes are never quite
  dark.
* `below_flows`, `whole_kept` : the wave below `y` goes down by what flows past `y`, and the whole stays the same. So the `size` that the lab works out at the
  slits is right at the screen too.
* `place_exists` : at each time there is exactly one place with a given share of `|ψ|²` below it.
* `place_moves` : and that place moves with the velocity of the guiding equation.
* `path_exists`, `path_unique` : **from every start there is a path for all times, and only one**.
* `end_of_path` : it ends at the one place on the screen with as large a share below it as its start had. So the lab's tables of chance, `starts.below` and
  then `lands.place`, know the end of a path without following it.
* `velocity_code` : `velocity` of the lab, which works with real numbers and takes the largest packet's size out of all of them, is the `Im (ψ'/ψ)` meant
  here, and never divides by 0.

The steps of Dormand and Prince's rule in `path` have no bound here. That they follow the path is tested, not proved. Nor is the error of the tables with 6001
points, between which `Chances` puts a cubic.
-/

namespace QMKitChecks.SlitPaths

open Complex MeasureTheory Filter Topology Set
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-! ### Nowhere dark -/

section dark
variable {σ : ℝ} (hσ : 0 < σ)
include hσ

lemma thin_ne (t : ℝ) : thin σ t ≠ 0 := by
  rw [thin, Ne, cpow_eq_zero_iff]; exact fun h => spread_ne hσ t h.1

/-- Behind one slit the wave is 0 nowhere. -/
theorem one_never_dark (c : Fin 1 → ℝ) (y t : ℝ) : wave σ c y t ≠ 0 := by
  rw [wave, Fin.sum_univ_one]
  exact mul_ne_zero (thin_ne hσ t) (exp_ne_zero _)

/-- **Behind two slits the wave is 0 nowhere**, wherever they are. One packet is `e^w` times the other, and `w` has a real part except halfway between them,
where the two are the same. -/
theorem two_never_dark (c : Fin 2 → ℝ) (y t : ℝ) : wave σ c y t ≠ 0 := by
  rw [wave, Fin.sum_univ_two]
  refine mul_ne_zero (thin_ne hσ t) fun h => ?_
  have hs := spread_ne hσ t
  set k : ℝ := (c 1 - c 0) * (2 * y - c 0 - c 1) with hk
  have e : bump σ (c 1) y t = bump σ (c 0) y t * cexp (k * (spread σ t)⁻¹) := by
    rw [bump, bump, ← Complex.exp_add]
    congr 1
    rw [hk]; push_cast; field_simp; ring
  have h0 : bump σ (c 0) y t ≠ 0 := exp_ne_zero _
  have h1 : cexp (k * (spread σ t)⁻¹) = -1 := by
    have : bump σ (c 0) y t * (1 + cexp (k * (spread σ t)⁻¹)) = 0 := by rw [mul_add, mul_one, ← e]; exact h
    linear_combination (mul_eq_zero.1 this).resolve_left h0
  have h2 : k = 0 := by
    have := congrArg (‖·‖) h1
    simp only [norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff, re_ofReal_mul, inv_re, spread_re] at this
    have hp : 0 < 4 * σ ^ 2 / normSq (spread σ t) := by have := normSq_pos.2 hs; positivity
    exact (mul_eq_zero.1 this).resolve_right hp.ne'
  rw [h2] at h1
  norm_num at h1

end dark

lemma density_nonneg (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : 0 ≤ density σ c y t := normSq_nonneg _

lemma density_pos_iff (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : 0 < density σ c y t ↔ wave σ c y t ≠ 0 := normSq_pos

/-- The mirror image of a wave, and what flows in it. -/
lemma flow_mirror (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : flow σ c (-y) t = -flow σ (fun j => -c j) y t := by
  have e : ∀ j, ((-y : ℝ) : ℂ) - c j = -((y : ℂ) - ((-c j : ℝ) : ℂ)) := fun j => by push_cast; ring
  have b : ∀ j, bump σ (c j) (-y) t = bump σ (-c j) y t := fun j => by rw [bump, bump, e, neg_sq]
  have h1 : wave σ c (-y) t = wave σ (fun j => -c j) y t := by simp only [wave, b]
  have h2 : slope σ c (-y) t = -slope σ (fun j => -c j) y t := by
    simp only [slope, b, e]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    ring
  rw [flow, flow, h1, h2, mul_neg, neg_im]

section paths
-- what is in them no longer matters
attribute [local irreducible] density flow gain wave slope
variable {σ : ℝ} (hσ : 0 < σ) (c : ι → ℝ)
include hσ

/-! ### What flows past a place that stays -/

/-- **The wave below `y` goes down by what flows past it.** -/
theorem below_flows (y T : ℝ) : below σ c y T = below σ c y 0 - ∫ t in (0 : ℝ)..T, flow σ c y t := by
  have cf : ∀ a, Continuous fun t => flow σ c a t := fun a => (continuous_flow hσ c).comp (continuous_const.prodMk continuous_id)
  have h : ∀ a, (∫ x in a..y, density σ c x T) - ∫ x in a..y, density σ c x 0 = (∫ t in (0 : ℝ)..T, flow σ c a t) - ∫ t in (0 : ℝ)..T, flow σ c y t := by
    intro a
    have hd : ∀ t ∈ uIcc 0 T, HasDerivAt (fun s => ∫ x in a..y, density σ c x s) (flow σ c a t - flow σ c y t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : ℝ)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      refine ((hasFDerivAt_part hσ c a t y).comp_hasDerivAt t h1).congr_deriv ?_
      simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    rw [← intervalIntegral.integral_sub ((cf a).intervalIntegrable _ _) ((cf y).intervalIntegrable _ _)]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (((cf a).sub (cf y)).intervalIntegrable _ _)).symm
  have h1 : ∀ t, Tendsto (fun a => ∫ x in a..y, density σ c x t) atBot (𝓝 (below σ c y t)) := fun t =>
    intervalIntegral_tendsto_integral_Iic y (integrable_density hσ c t).integrableOn tendsto_id
  have h2 := ((h1 T).sub (h1 0)).congr h
  have h3 := (flow_far hσ c T).sub_const (∫ t in (0 : ℝ)..T, flow σ c y t)
  have := tendsto_nhds_unique h2 h3
  linarith

lemma hasDerivAt_below_t (y t : ℝ) : HasDerivAt (fun s => below σ c y s) (-flow σ c y t) t := by
  have cf : Continuous fun t => flow σ c y t := (continuous_flow hσ c).comp (continuous_const.prodMk continuous_id)
  have h := (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t) (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt).const_sub (below σ c y 0)
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => below_flows hσ c y s)

lemma below_sub (y z t : ℝ) : below σ c z t - below σ c y t = ∫ x in y..z, density σ c x t :=
  intervalIntegral.integral_Iic_sub_Iic (integrable_density hσ c t).integrableOn (integrable_density hσ c t).integrableOn

lemma hasDerivAt_below_y (y t : ℝ) : HasDerivAt (fun x => below σ c x t) (density σ c y t) y := by
  have cd : Continuous fun x => density σ c x t := (continuous_density hσ c).comp (continuous_id.prodMk continuous_const)
  have h := (intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable 0 y) (cd.stronglyMeasurableAtFilter _ _) cd.continuousAt).const_add (below σ c 0 t)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  linarith [below_sub hσ c 0 x t]

lemma below_top (t : ℝ) : Tendsto (fun y => below σ c y t) atTop (𝓝 (∫ x, density σ c x t)) := by
  have hi := integrable_density hσ c t
  unfold below
  generalize (fun x => density σ c x t) = ρ at *
  exact (aecover_Iic (μ := volume) (tendsto_id (α := ℝ) (x := atTop))).integral_tendsto_of_countably_generated hi

lemma below_bot (t : ℝ) : Tendsto (fun y => below σ c y t) atBot (𝓝 0) := by
  have h : Tendsto (fun y => below σ c 0 t - ∫ x in y..0, density σ c x t) atBot (𝓝 (below σ c 0 t - below σ c 0 t)) :=
    (intervalIntegral_tendsto_integral_Iic (0 : ℝ) (integrable_density hσ c t).integrableOn tendsto_id).const_sub (below σ c 0 t)
  rw [sub_self] at h
  refine h.congr fun y => ?_
  linarith [below_sub hσ c y 0 t]

/-- **The whole of the wave stays the same.** -/
theorem whole_kept (T : ℝ) : ∫ x, density σ c x T = ∫ x, density σ c x 0 := by
  have far : Tendsto (fun y => ∫ t in (0 : ℝ)..T, flow σ c y t) atTop (𝓝 0) := by
    have h := ((flow_far hσ (fun j => -c j) T).comp tendsto_neg_atTop_atBot).neg
    rw [neg_zero] at h
    refine h.congr fun y => ?_
    simp only [Function.comp_apply]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [← flow_mirror σ c (-y) t, neg_neg]
  have h1 := (below_top hσ c 0).sub far
  rw [sub_zero] at h1
  exact tendsto_nhds_unique ((below_top hσ c T).congr fun y => below_flows hσ c y T) h1

/-! ### One place for each share -/

/-- The share of the chance below `y`, as `Chances.below` has it: what is below, over the whole. -/
noncomputable def share (σ : ℝ) (c : ι → ℝ) (y t : ℝ) : ℝ := below σ c y t / ∫ x, density σ c x t

variable (hn : ∀ y t, wave σ c y t ≠ 0)
include hn

omit hσ in
lemma density_pos (y t : ℝ) : 0 < density σ c y t := (density_pos_iff σ c y t).2 (hn y t)

lemma below_strict (t : ℝ) : StrictMono fun y => below σ c y t :=
  strictMono_of_hasDerivAt_pos (fun y => hasDerivAt_below_y hσ c y t) fun y => density_pos c hn y t

lemma whole_pos (t : ℝ) : 0 < ∫ x, density σ c x t := by
  have h1 : 0 ≤ below σ c 0 t := setIntegral_nonneg measurableSet_Iic fun x _ => density_nonneg σ c x t
  have h2 := below_strict hσ c hn t one_pos
  have h3 : below σ c 1 t ≤ ∫ x, density σ c x t := setIntegral_le_integral (integrable_density hσ c t) (Eventually.of_forall fun x => density_nonneg σ c x t)
  simp only at h2
  linarith

lemma share_strict (t : ℝ) : StrictMono fun y => share σ c y t := fun _ _ h =>
  div_lt_div_of_pos_right (below_strict hσ c hn t h) (whole_pos hσ c hn t)

/-- A share is never all and never nothing. -/
lemma share_mem (y t : ℝ) : share σ c y t ∈ Ioo (0 : ℝ) 1 := by
  have hw := whole_pos hσ c hn t
  have h0 : ∀ y, 0 ≤ below σ c y t := fun y => setIntegral_nonneg measurableSet_Iic fun x _ => density_nonneg σ c x t
  have h1 : ∀ y, below σ c y t ≤ ∫ x, density σ c x t := fun y =>
    setIntegral_le_integral (integrable_density hσ c t) (Eventually.of_forall fun x => density_nonneg σ c x t)
  refine ⟨div_pos ((h0 (y - 1)).trans_lt (below_strict hσ c hn t (by linarith))) hw, ?_⟩
  rw [share, div_lt_one hw]
  exact (below_strict hσ c hn t (by linarith : y < y + 1)).trans_le (h1 _)

/-- **At each time there is exactly one place with the share `u` below it.** -/
theorem place_exists {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (t : ℝ) : ∃! y, share σ c y t = u := by
  have hw := whole_pos hσ c hn t
  have cb : Continuous fun y => below σ c y t := continuous_iff_continuousAt.2 fun y => (hasDerivAt_below_y hσ c y t).continuousAt
  obtain ⟨a, ha⟩ := ((below_bot hσ c t).eventually (gt_mem_nhds (mul_pos hu.1 hw))).exists
  obtain ⟨b, hb⟩ := ((below_top hσ c t).eventually (lt_mem_nhds (mul_lt_of_lt_one_left hw hu.2))).exists
  obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge cb ⟨a, ha.le⟩ ⟨b, hb.le⟩
  have hy' : share σ c y t = u := by rw [share]; simp only at hy; rw [hy]; field_simp
  exact ⟨y, hy', fun z hz => (share_strict hσ c hn t).injective (hz.trans hy'.symm)⟩

/-- **That place moves as the guiding equation says.** -/
theorem place_moves {u : ℝ} {Y : ℝ → ℝ} (hY : ∀ t, share σ c (Y t) t = u) (t : ℝ) : HasDerivAt Y (velocity σ c (Y t) t) t := by
  set N := ∫ x, density σ c x 0 with hN
  have hb : ∀ s, below σ c (Y s) s = u * N := fun s => by
    have hw := whole_pos hσ c hn s
    rw [← hY s, share, hN, ← whole_kept hσ c s]; field_simp
  -- below, as a function of time and place together
  let f : ℝ → ℝ → ℝ := fun s z => below σ c z s
  have T : Continuous fun r : ℝ => ContinuousLinearMap.toSpanSingleton ℝ r := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous
  have c₁ : Continuous fun p : ℝ × ℝ => -flow σ c p.2 p.1 := ((continuous_flow hσ c).comp (continuous_snd.prodMk continuous_fst)).neg
  have c₂ : Continuous fun p : ℝ × ℝ => density σ c p.2 p.1 := (continuous_density hσ c).comp (continuous_snd.prodMk continuous_fst)
  have hf : HasStrictFDerivAt (fun p : ℝ × ℝ => below σ c p.2 p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-flow σ c (Y t) t)).coprod (ContinuousLinearMap.toSpanSingleton ℝ (density σ c (Y t) t))) (t, Y t) :=
    hasStrictFDerivAt_uncurry_coprod (u := ((t, Y t) : ℝ × ℝ)) (f := f) (f₁ := fun s z => ContinuousLinearMap.toSpanSingleton ℝ (-flow σ c z s))
      (f₂ := fun s z => ContinuousLinearMap.toSpanSingleton ℝ (density σ c z s)) (Eventually.of_forall fun v => (hasDerivAt_below_t hσ c v.2 v.1).hasFDerivAt)
      (Eventually.of_forall fun v => (hasDerivAt_below_y hσ c v.2 v.1).hasFDerivAt) (T.comp c₁).continuousAt (T.comp c₂).continuousAt
  have hρ := density_pos c hn (Y t) t
  have hi : (((ContinuousLinearMap.toSpanSingleton ℝ (-flow σ c (Y t) t)).coprod (ContinuousLinearMap.toSpanSingleton ℝ (density σ c (Y t) t))) ∘L
      .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 _ hρ.ne'), ?_⟩
    ext
    simp
  -- the implicit function is `Y`, since there is only one such place
  have hd := (hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.hasDerivAt
  have he : Y =ᶠ[𝓝 t] hf.implicitFunctionOfProdDomain hi := by
    filter_upwards [hf.eventually_apply_implicitFunctionOfProdDomain hi] with s hs
    refine (below_strict hσ c hn s).injective ?_
    rw [hs, hb, hb]
  have hdY := hd.congr_of_eventuallyEq he
  refine hdY.congr_deriv ?_
  generalize (-(((ContinuousLinearMap.toSpanSingleton ℝ (-flow σ c (Y t) t)).coprod (ContinuousLinearMap.toSpanSingleton ℝ (density σ c (Y t) t))) ∘L
      .inr ℝ ℝ ℝ).inverse ∘L (((ContinuousLinearMap.toSpanSingleton ℝ (-flow σ c (Y t) t)).coprod (ContinuousLinearMap.toSpanSingleton ℝ (density σ c (Y t) t))) ∘L
      .inl ℝ ℝ ℝ)) (1 : ℝ) = v at hdY ⊢
  -- nothing changes along `Y`, which fixes its slope
  have h1 := hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hdY)
  have h2 : HasDerivAt ((fun p : ℝ × ℝ => below σ c p.2 p.1) ∘ fun s => (id s, Y s)) 0 t :=
    (hasDerivAt_const t (u * N)).congr_of_eventuallyEq (Eventually.of_forall fun s => hb s)
  have h3 := h1.unique h2
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h3
  have h4 := density_mul_velocity (σ := σ) c (Y t) t
  have : density σ c (Y t) t * v = density σ c (Y t) t * velocity σ c (Y t) t := by rw [h4]; linarith
  exact mul_left_cancel₀ hρ.ne' this

/-! ### The paths -/

/-- **From every start there is a path, for all times.** -/
theorem path_exists (y : ℝ) : ∃ Y : ℝ → ℝ, Y 0 = y ∧ ∀ t, HasDerivAt Y (velocity σ c (Y t) t) t := by
  choose Y hY hu using fun t => place_exists hσ c hn (share_mem hσ c hn y 0) t
  exact ⟨Y, (hu 0 y rfl).symm, place_moves hσ c hn hY⟩

/-- **A path keeps its share, and ends at the only place on the screen that has it.** So the end is `lands.place(starts.below(y))`, whatever the way there. -/
theorem end_of_path {Y : ℝ → ℝ} {T : ℝ} (hY : ∀ t ∈ uIcc 0 T, HasDerivAt Y (velocity σ c (Y t) t) t) {z : ℝ} (hz : share σ c z T = share σ c (Y 0) 0) : Y T = z := by
  refine (share_strict hσ c hn T).injective ?_
  rw [hz, share, share, share_kept hσ c hY, whole_kept hσ c T]

/-- **And there is no other**: two paths from the same start are the same. -/
theorem path_unique {Y Z : ℝ → ℝ} {T : ℝ} (hY : ∀ t ∈ uIcc 0 T, HasDerivAt Y (velocity σ c (Y t) t) t) (hZ : ∀ t ∈ uIcc 0 T, HasDerivAt Z (velocity σ c (Z t) t) t)
    (h : Y 0 = Z 0) : Y T = Z T := by
  refine end_of_path hσ c hn hY ?_
  rw [share, share, h, share_kept hσ c hZ, whole_kept hσ c T]

end paths

/-! ### The velocity as the lab works it out -/

section code
variable (σ : ℝ) (c : ι → ℝ) (y t near : ℝ)

/-- The real and imaginary parts of `1/(4σ² + 2it)`: `a` and `b` of the code. -/
noncomputable def steepRe : ℝ := 4 * σ ^ 2 / ((4 * σ ^ 2) ^ 2 + 4 * t * t)
@[inherit_doc steepRe] noncomputable def steepIm : ℝ := -2 * t / ((4 * σ ^ 2) ^ 2 + 4 * t * t)

/-- One packet's real and imaginary part, `p` and `q` of the code, with `e^{a·near}` taken out. -/
noncomputable def packRe (m : ℝ) : ℝ :=
  Real.exp (-steepRe σ t * ((y - m) * (y - m) - near)) * Real.cos (-steepIm σ t * (y - m) * (y - m))
@[inherit_doc packRe] noncomputable def packIm (m : ℝ) : ℝ :=
  Real.exp (-steepRe σ t * ((y - m) * (y - m) - near)) * Real.sin (-steepIm σ t * (y - m) * (y - m))

/-- The four sums of the loop: `re`, `im`, `dre` and `dim`. -/
noncomputable def sumRe : ℝ := ∑ j, packRe σ y t near (c j)
@[inherit_doc sumRe] noncomputable def sumIm : ℝ := ∑ j, packIm σ y t near (c j)
@[inherit_doc sumRe] noncomputable def sumDre : ℝ := ∑ j, -(2 * (y - c j) * (steepRe σ t * packRe σ y t near (c j) - steepIm σ t * packIm σ y t near (c j)))
@[inherit_doc sumRe] noncomputable def sumDim : ℝ := ∑ j, -(2 * (y - c j) * (steepRe σ t * packIm σ y t near (c j) + steepIm σ t * packRe σ y t near (c j)))

/-- What `velocity` of the lab gives back. -/
noncomputable def codeVelocity : ℝ :=
  (sumDim σ c y t near * sumRe σ c y t near - sumDre σ c y t near * sumIm σ c y t near) / (sumRe σ c y t near * sumRe σ c y t near + sumIm σ c y t near * sumIm σ c y t near)

variable {σ}

lemma steep_eq (hσ : 0 < σ) : (spread σ t)⁻¹ = steepRe σ t + steepIm σ t * I := by
  have h : (0 : ℝ) < (4 * σ ^ 2) ^ 2 + 4 * t * t := by nlinarith [sq_nonneg t, (by positivity : 0 < (4 * σ ^ 2) ^ 2)]
  have h' : (((4 * σ ^ 2) ^ 2 + 4 * t * t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h.ne'
  refine inv_eq_of_mul_eq_one_right ?_
  rw [steepRe, steepIm, spread, ofReal_div, ofReal_div, div_mul_eq_mul_div, ← add_div, mul_div_assoc', div_eq_one_iff_eq h']
  push_cast
  linear_combination (-4 * (t : ℂ) ^ 2) * I_mul_I

lemma pack_eq (hσ : 0 < σ) (m : ℝ) : (packRe σ y t near m : ℂ) + packIm σ y t near m * I = Real.exp (steepRe σ t * near) * bump σ m y t := by
  rw [bump, div_eq_mul_inv, steep_eq t hσ, packRe, packIm, ofReal_exp, ← Complex.exp_add]
  push_cast
  rw [mul_assoc (cexp _) (Complex.sin _) I, ← mul_add, ← exp_mul_I, ← Complex.exp_add]
  congr 1; ring

/-- **The lab's `velocity` is `Im (ψ'/ψ)`**, whatever number it takes for `near`, and it never divides by 0 where the wave isn't 0. -/
theorem velocity_code (hσ : 0 < σ) (hw : wave σ c y t ≠ 0) :
    codeVelocity σ c y t near = velocity σ c y t ∧ sumRe σ c y t near * sumRe σ c y t near + sumIm σ c y t near * sumIm σ c y t near ≠ 0 := by
  set E : ℂ := ((Real.exp (steepRe σ t * near) : ℝ) : ℂ) with hE
  have hE0 : E ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have e1 : (sumRe σ c y t near : ℂ) + sumIm σ c y t near * I = E * ∑ j, bump σ (c j) y t := by
    rw [sumRe, sumIm, ofReal_sum, ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => pack_eq y t near hσ (c j)
  have e2 : (sumDre σ c y t near : ℂ) + sumDim σ c y t near * I = E * ∑ j, -(2 * (y - c j) / spread σ t) * bump σ (c j) y t := by
    rw [sumDre, sumDim, ofReal_sum, ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := pack_eq y t near hσ (c j)
    rw [div_eq_mul_inv, steep_eq t hσ]
    push_cast
    linear_combination (-(2 * ((y : ℂ) - c j) * (steepRe σ t + steepIm σ t * I))) * h
      + (2 * ((y : ℂ) - c j) * steepIm σ t * packIm σ y t near (c j)) * I_mul_I
  have hsum : ∑ j, bump σ (c j) y t ≠ 0 := fun h => hw (by rw [wave, h, mul_zero])
  have hq : slope σ c y t / wave σ c y t = ((sumDre σ c y t near : ℂ) + sumDim σ c y t near * I) / ((sumRe σ c y t near : ℂ) + sumIm σ c y t near * I) := by
    rw [slope, wave, e1, e2, mul_div_mul_left _ _ (thin_ne hσ t), mul_div_mul_left _ _ hE0]
  have hns : normSq ((sumRe σ c y t near : ℂ) + sumIm σ c y t near * I) = sumRe σ c y t near * sumRe σ c y t near + sumIm σ c y t near * sumIm σ c y t near := by
    rw [normSq_add_mul_I]; ring
  constructor
  · rw [velocity, hq, div_im, hns, codeVelocity]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  · rw [← hns, Ne, normSq_eq_zero, e1]
    exact mul_ne_zero hE0 hsum

end code

/-! ### For the lab -/

/-- What the lab shows with both slits open, in one line: there is a path from every start, and it ends where the shares say. -/
theorem two_slits {σ : ℝ} (hσ : 0 < σ) (c : Fin 2 → ℝ) (y : ℝ) :
    ∃ Y : ℝ → ℝ, Y 0 = y ∧ (∀ t, HasDerivAt Y (velocity σ c (Y t) t) t) ∧ ∀ T z, share σ c z T = share σ c y 0 → Y T = z := by
  obtain ⟨Y, h0, hY⟩ := path_exists hσ c (two_never_dark hσ c) y
  exact ⟨Y, h0, hY, fun T z hz => end_of_path hσ c (two_never_dark hσ c) (fun t _ => hY t) (by rw [h0]; exact hz)⟩

/-- The same with one of them shut. -/
theorem one_slit {σ : ℝ} (hσ : 0 < σ) (c : Fin 1 → ℝ) (y : ℝ) :
    ∃ Y : ℝ → ℝ, Y 0 = y ∧ (∀ t, HasDerivAt Y (velocity σ c (Y t) t) t) ∧ ∀ T z, share σ c z T = share σ c y 0 → Y T = z := by
  obtain ⟨Y, h0, hY⟩ := path_exists hσ c (one_never_dark hσ c) y
  exact ⟨Y, h0, hY, fun T z hz => end_of_path hσ c (one_never_dark hσ c) (fun t _ => hY t) (by rw [h0]; exact hz)⟩

end QMKitChecks.SlitPaths
