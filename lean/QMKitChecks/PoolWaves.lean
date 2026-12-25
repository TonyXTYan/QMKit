/-
The waves of quantum pool, `demos/parts/pool.js`, against its beams: what is exact, and how much is left out where it is not.
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import QMKitChecks.Closed
import QMKitChecks.Meeting
import QMKitChecks.PoolOdds

/-!
# Waves against beams

* `beams_land` : **beams that have met nothing land where the wave says**: their places have the density `|ψ|²` of the free packet at every time.
* `mirror_wall`, `mirror_error` : **in front of a cushion** the wave is one less its image. Beams that are turned round leave out only the fringe between the two,
  and no chance is off by more than `e^{-d²/2σ²}`, where `d` is how far the middle is from the cushion.
* `records` : **branches added as chances instead of waves.** Whatever is asked of one ball, the odds are off by no more than the overlaps of what the other balls tell
  about the branches. `recoil` : for a ball whose wave is `s` wide, and that ends up `d` apart in two of them, that is `e^{-d²/8s²}`.
* `tail_le`, `near_misses` : a wave that stays three spreads off a ball is let past uncut. Of its beams fewer than 0.15% would have hit.
* `wide_place`, `wide_link`, `wide_speed` : the three spreads of any Gaussian wave, by its complex width. `read_wave` : a reading multiplies the wave by the root
  of that reading's chance, and what comes out has just the spreads of `read`, with the kick `ħ²/4V`. `read_pure` : it stays as sharp as Heisenberg allows.
* `read_fades`, `read_rate` : a reading leaves `e^{-(x - x')²/8V}` of the coherence between two places, so that with the lab's `V` two places a ball apart lose it at the collapse rate.
  `kick_rate` : the kicks heat at `2ħ²λ/D²` each way.
-/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ComplexConjugate

namespace QMKitChecks.Pool

/-! ### Beams and the wave -/

/-- **The places of beams that have met nothing are spread as `|ψ|²`**, at every time: `z` are two standard normal numbers, one for the place and one for the
velocity, which has the spread `ħ/2a`. -/
theorem beams_land {a hb : ℝ} (ha : 0 < a) (hh : 0 < hb) (x₀ v t : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun z : ℝ × ℝ => (x₀ + a * z.1) + t * (v + hb / (2 * a) * z.2))
      = volume.withDensity fun x => ENNReal.ofReal (‖Closed.packet a x₀ (v / hb) 1 hb t x‖ ^ 2) := by
  set w := hb / (2 * a) with hw
  let s : ℝ := a ^ 2 + (t * w) ^ 2
  have hs : 0 < s := by positivity
  have h1 : HasLaw (fun z : ℝ × ℝ => a * z.1) (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg _))) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have : HasLaw (fun z : ℝ × ℝ => z.1) (gaussianReal 0 1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := ⟨by fun_prop, by rw [Measure.map_fst_prod]; simp⟩
    simpa using gaussianReal_const_mul this a
  have h2 : HasLaw (fun z : ℝ × ℝ => t * w * z.2) (gaussianReal 0 (NNReal.mk ((t * w) ^ 2) (sq_nonneg _))) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have : HasLaw (fun z : ℝ × ℝ => z.2) (gaussianReal 0 1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := ⟨by fun_prop, by rw [Measure.map_snd_prod]; simp⟩
    simpa using gaussianReal_const_mul this (t * w)
  have hi : IndepFun (fun z : ℝ × ℝ => a * z.1) (fun z : ℝ × ℝ => t * w * z.2) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    indepFun_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1) (X := fun x => a * x) (Y := fun x => t * w * x) (by fun_prop) (by fun_prop)
  have h3 := gaussianReal_add_gaussianReal_of_indepFun hi h1 h2
  have e : (fun z : ℝ × ℝ => (x₀ + a * z.1) + t * (v + w * z.2)) = (fun x => x + (x₀ + v * t)) ∘ ((fun z : ℝ × ℝ => a * z.1) + fun z : ℝ × ℝ => t * w * z.2) := by
    funext z; simp only [Function.comp, Pi.add_apply]; ring
  have hv : NNReal.mk (a ^ 2) (sq_nonneg _) + NNReal.mk ((t * w) ^ 2) (sq_nonneg _) = NNReal.mk s hs.le := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), h3, gaussianReal_map_add_const, hv, gaussianReal_of_var_ne_zero _ (by
    intro h; exact hs.ne' (congrArg NNReal.toReal h))]
  congr 1
  funext x
  have hσ : Closed.sigma a 1 hb t ^ 2 = s := by
    rw [Closed.sigma, mul_pow, sq_sqrt (by nlinarith [mul_self_nonneg (hb * t / (2 * 1 * a ^ 2))])]
    simp only [s, hw]; field_simp
  have hσ0 : 0 < Closed.sigma a 1 hb t := mul_pos ha (sqrt_pos.2 (by nlinarith [mul_self_nonneg (hb * t / (2 * 1 * a ^ 2))]))
  rw [gaussianPDF, gaussianPDFReal, Closed.packet_density ha one_pos, hσ]
  congr 1
  have h4 : √(2 * π * s) = √(2 * π) * Closed.sigma a 1 hb t := by rw [sqrt_mul (show 0 ≤ 2 * π by positivity), ← hσ, sqrt_sq hσ0.le]
  have h5 : Closed.meanX x₀ (v / hb) 1 hb t = 0 + 0 + (x₀ + v * t) := by rw [Closed.meanX]; field_simp; ring
  rw [NNReal.coe_mk, h4, h5]
  simp only [one_div]

/-! ### Cushions -/

/-- A wave less its image is 0 at the cushion, whatever the wave. -/
theorem mirror_wall (ψ : ℝ → ℂ) (h : ℝ) : ψ h - ψ (2 * h - h) = 0 := by rw [show 2 * h - h = h by ring, sub_self]

/-- `|u - v|²` against `|u|² + |v|²`. -/
theorem cross_le (u v : ℂ) : |‖u - v‖ ^ 2 - (‖u‖ ^ 2 + ‖v‖ ^ 2)| ≤ 2 * (‖u‖ * ‖v‖) := by
  have h1 := norm_sub_le u v
  have h2 := norm_sub_norm_le u v
  have h3 := norm_sub_norm_le v u
  rw [norm_sub_rev v u] at h3
  have n := norm_nonneg (u - v)
  have := norm_nonneg u
  have := norm_nonneg v
  rw [abs_le]
  constructor
  · nlinarith [abs_le.2 ⟨by linarith, h2⟩, sq_abs (‖u‖ - ‖v‖), sq_le_sq' (by linarith) h2]
  · nlinarith

/-- **How much of any chance is in the fringe in front of a cushion** at `h`: no more than `e^{-(h-m)²/2σ²}`, for a wave of which `|ψ|²` is a Gaussian round `m`. On the
left is the chance of the true wave, less that of the beams, of which those beyond the cushion have come back. -/
theorem mirror_error {ψ : ℝ → ℂ} {m σ h : ℝ} (hσ : 0 < σ) (hψ : Continuous ψ) (hd : ∀ x, ‖ψ x‖ ^ 2 = 1 / (√(2 * π) * σ) * exp (-(x - m) ^ 2 / (2 * σ ^ 2)))
    {E : Set ℝ} (inside : E ⊆ Iic h) :
    |∫ x in E, (‖ψ x - ψ (2 * h - x)‖ ^ 2 - (‖ψ x‖ ^ 2 + ‖ψ (2 * h - x)‖ ^ 2))| ≤ exp (-(h - m) ^ 2 / (2 * σ ^ 2)) := by
  have hr : Continuous fun x => ψ (2 * h - x) := hψ.comp (by fun_prop)
  -- the product of the two sizes is a Gaussian round the cushion
  have hp : ∀ x, ‖ψ x‖ * ‖ψ (2 * h - x)‖ = exp (-(h - m) ^ 2 / (2 * σ ^ 2)) * (1 / (√(2 * π) * σ) * exp (-(1 / (2 * σ ^ 2)) * (x + -h) ^ 2)) := by
    intro x
    have h0 : 0 ≤ exp (-(h - m) ^ 2 / (2 * σ ^ 2)) * (1 / (√(2 * π) * σ) * exp (-(1 / (2 * σ ^ 2)) * (x + -h) ^ 2)) := by positivity
    rw [← sq_eq_sq₀ (by positivity) h0, mul_pow, hd, hd, mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul]
    rw [mul_mul_mul_comm, ← exp_add, mul_left_comm (exp _), ← exp_add, ← sq]
    congr 2
    push_cast; field_simp; ring
  have hI : Integrable fun x => ‖ψ x‖ * ‖ψ (2 * h - x)‖ := by
    simp_rw [hp]
    exact (((integrable_exp_neg_mul_sq (b := 1 / (2 * σ ^ 2)) (by positivity)).comp_add_right (-h)).const_mul _).const_mul _
  have whole : ∫ x, ‖ψ x‖ * ‖ψ (2 * h - x)‖ = exp (-(h - m) ^ 2 / (2 * σ ^ 2)) := by
    simp_rw [hp]
    rw [integral_const_mul, integral_const_mul, integral_add_right_eq_self (fun x => exp (-(1 / (2 * σ ^ 2)) * x ^ 2)) (-h), integral_gaussian,
      show π / (1 / (2 * σ ^ 2)) = 2 * π * σ ^ 2 by field_simp, sqrt_mul (show 0 ≤ 2 * π by positivity), sqrt_sq hσ.le, one_div_mul_cancel (by positivity), mul_one]
  -- half of it is on the table
  have sym : ∫ x in Iic h, ‖ψ x‖ * ‖ψ (2 * h - x)‖ = ∫ x in Ioi h, ‖ψ x‖ * ‖ψ (2 * h - x)‖ := by
    have := integral_comp_neg_Iic (c := h) (f := fun x => ‖ψ (x + 2 * h)‖ * ‖ψ (2 * h - (x + 2 * h))‖)
    have e1 : ∫ x in Iic h, ‖ψ (-x + 2 * h)‖ * ‖ψ (2 * h - (-x + 2 * h))‖ = ∫ x in Iic h, ‖ψ x‖ * ‖ψ (2 * h - x)‖ := by
      refine setIntegral_congr_fun measurableSet_Iic fun x _ => ?_
      rw [show 2 * h - (-x + 2 * h) = x by ring, show -x + 2 * h = 2 * h - x by ring, mul_comm]
    have e2 : ∫ x in Ioi (-h), ‖ψ (x + 2 * h)‖ * ‖ψ (2 * h - (x + 2 * h))‖ = ∫ x in Ioi h, ‖ψ x‖ * ‖ψ (2 * h - x)‖ := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_add_right_eq_self (fun x => (Ioi h).indicator (fun x => ‖ψ x‖ * ‖ψ (2 * h - x)‖) x) (2 * h)]
      congr 1; funext x
      simp only [indicator, mem_Ioi]
      congr 1
      exact propext ⟨fun h => by linarith, fun h => by linarith⟩
    rw [← e1, this, e2]
  have two : 2 * ∫ x in Iic h, ‖ψ x‖ * ‖ψ (2 * h - x)‖ = exp (-(h - m) ^ 2 / (2 * σ ^ 2)) := by
    rw [two_mul]; nth_rw 2 [sym]
    rw [← whole, ← compl_Iic, integral_add_compl measurableSet_Iic hI]
  calc |∫ x in E, (‖ψ x - ψ (2 * h - x)‖ ^ 2 - (‖ψ x‖ ^ 2 + ‖ψ (2 * h - x)‖ ^ 2))|
      ≤ ∫ x in E, 2 * (‖ψ x‖ * ‖ψ (2 * h - x)‖) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hI.const_mul 2).integrableOn (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs]; exact cross_le _ _
    _ ≤ ∫ x in Iic h, 2 * (‖ψ x‖ * ‖ψ (2 * h - x)‖) :=
        setIntegral_mono_set (hI.const_mul 2).integrableOn (Filter.Eventually.of_forall fun x => by positivity) (Filter.Eventually.of_forall inside)
    _ = _ := by rw [integral_const_mul, two]

/-! ### Branches as chances -/

section records
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] [Fintype ι] [DecidableEq ι]

/-- **What is lost when branches are added as chances and not as waves.** In the branch `k`, with the amplitude `a k`, one ball has the wave `φ k` and all the others have
`χ k`. The chance to find the one ball in `E`, by the whole wave, is the sum of the branches' own chances but for no more than the overlaps of the others' waves. -/
theorem records (a : ι → ℂ) {φ : ι → X → ℂ} {χ : ι → Y → ℂ} (hφ : ∀ k, MemLp (φ k) 2 μ) (hχ : ∀ k, MemLp (χ k) 2 ν) (h1 : ∀ k, ∫ x, ‖φ k x‖ ^ 2 ∂μ ≤ 1)
    (E : Set X) :
    ‖(∫ p, conj (∑ k, a k * (φ k p.1 * χ k p.2)) * ∑ k, a k * (φ k p.1 * χ k p.2) ∂(μ.restrict E).prod ν)
      - ∑ k, conj (a k) * a k * ((∫ x in E, conj (φ k x) * φ k x ∂μ) * ∫ y, conj (χ k y) * χ k y ∂ν)‖
      ≤ ∑ j, ∑ k ∈ Finset.univ.erase j, ‖a j‖ * ‖a k‖ * ‖∫ y, conj (χ j y) * χ k y ∂ν‖ := by
  have hφ' : ∀ j k, Integrable (fun x => conj (φ j x) * φ k x) (μ.restrict E) := fun j k => ((hφ j).star.integrable_mul (hφ k)).restrict
  have hχ' : ∀ j k, Integrable (fun y => conj (χ j y) * χ k y) ν := fun j k => (hχ j).star.integrable_mul (hχ k)
  have e : ∀ p : X × Y, conj (∑ k, a k * (φ k p.1 * χ k p.2)) * ∑ k, a k * (φ k p.1 * χ k p.2)
      = ∑ j, ∑ k, conj (a j) * a k * ((conj (φ j p.1) * φ k p.1) * (conj (χ j p.2) * χ k p.2)) := by
    intro p
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul]; ring
  have hI : ∀ j k, Integrable (fun p : X × Y => conj (a j) * a k * ((conj (φ j p.1) * φ k p.1) * (conj (χ j p.2) * χ k p.2))) ((μ.restrict E).prod ν) :=
    fun j k => ((hφ' j k).mul_prod (hχ' j k)).const_mul _
  have s : ∫ p, conj (∑ k, a k * (φ k p.1 * χ k p.2)) * ∑ k, a k * (φ k p.1 * χ k p.2) ∂(μ.restrict E).prod ν
      = ∑ j, ∑ k, conj (a j) * a k * ((∫ x in E, conj (φ j x) * φ k x ∂μ) * ∫ y, conj (χ j y) * χ k y ∂ν) := by
    simp_rw [e]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hI j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hI j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_prod_mul (fun x => conj (φ j x) * φ k x) fun y => conj (χ j y) * χ k y]
  have small : ∀ j k, ‖∫ x in E, conj (φ j x) * φ k x ∂μ‖ ≤ 1 := by
    intro j k
    have sq : ∀ k, Integrable (fun x => ‖φ k x‖ ^ 2) μ := fun k => (hφ k).integrable_norm_pow (by norm_num)
    calc ‖∫ x in E, conj (φ j x) * φ k x ∂μ‖ ≤ ∫ x in E, (‖φ j x‖ ^ 2 + ‖φ k x‖ ^ 2) / 2 ∂μ := by
          refine norm_integral_le_of_norm_le (((sq j).add (sq k)).div_const 2).restrict (Filter.Eventually.of_forall fun x => ?_)
          rw [norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖φ j x‖ - ‖φ k x‖)]
      _ ≤ ∫ x, (‖φ j x‖ ^ 2 + ‖φ k x‖ ^ 2) / 2 ∂μ := setIntegral_le_integral (((sq j).add (sq k)).div_const 2) (Filter.Eventually.of_forall fun x => by positivity)
      _ ≤ 1 := by rw [integral_div, integral_add (sq j) (sq k)]; linarith [h1 j, h1 k]
  rw [s, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
  have := small j k
  have n := norm_nonneg (∫ y, conj (χ j y) * χ k y ∂ν)
  nlinarith [mul_nonneg (norm_nonneg (a j)) (norm_nonneg (a k)), mul_nonneg (mul_nonneg (norm_nonneg (a j)) (norm_nonneg (a k))) n]

end records

/-- Two waves of the width `s` whose middles are at `p` and `q` overlap by `e^{-(p-q)²/8s²}` at most, however fast each goes. -/
theorem recoil {χ₁ χ₂ : ℝ → ℂ} {s p q : ℝ} (hs : 0 < s) (h₁ : ∀ x, ‖χ₁ x‖ ^ 2 = 1 / (√(2 * π) * s) * exp (-(x - p) ^ 2 / (2 * s ^ 2)))
    (h₂ : ∀ x, ‖χ₂ x‖ ^ 2 = 1 / (√(2 * π) * s) * exp (-(x - q) ^ 2 / (2 * s ^ 2))) :
    ‖∫ x, conj (χ₁ x) * χ₂ x‖ ≤ exp (-(p - q) ^ 2 / (8 * s ^ 2)) := by
  have hp : ∀ x, ‖conj (χ₁ x) * χ₂ x‖ = exp (-(p - q) ^ 2 / (8 * s ^ 2)) * (1 / (√(2 * π) * s) * exp (-(1 / (2 * s ^ 2)) * (x + -((p + q) / 2)) ^ 2)) := by
    intro x
    rw [norm_mul, RCLike.norm_conj, ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, h₁, h₂, mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul]
    rw [mul_mul_mul_comm, ← exp_add, mul_left_comm (exp _), ← exp_add, ← sq]
    congr 2
    push_cast; field_simp; ring
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [hp]
  rw [integral_const_mul, integral_const_mul, integral_add_right_eq_self (fun x => exp (-(1 / (2 * s ^ 2)) * x ^ 2)), integral_gaussian,
    show π / (1 / (2 * s ^ 2)) = 2 * π * s ^ 2 by field_simp, sqrt_mul (show 0 ≤ 2 * π by positivity), sqrt_sq hs.le, one_div_mul_cancel (by positivity), mul_one]

/-! ### What is let past -/

/-- The chance of a standard normal number above `a`. -/
theorem tail_le {a : ℝ} (ha : 0 < a) : ∫ x in Ioi a, exp (-(x ^ 2 / 2)) ≤ exp (-(a ^ 2 / 2)) / a := by
  have hd : ∀ x ∈ Ici a, HasDerivAt (fun x => -(exp (-(x ^ 2 / 2)) / a)) (x / a * exp (-(x ^ 2 / 2))) x := by
    intro x _
    have := ((((hasDerivAt_pow 2 x).div_const 2).neg.exp).div_const a).neg
    refine this.congr_deriv ?_
    simp; ring
  have h0 : Filter.Tendsto (fun x : ℝ => -(exp (-(x ^ 2 / 2)) / a)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ 2 / 2) Filter.atTop Filter.atTop := (Filter.tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp h1).div_const a).neg
  have pos : ∀ x ∈ Ioi a, 0 ≤ x / a * exp (-(x ^ 2 / 2)) := fun x hx => mul_nonneg (div_nonneg (ha.trans hx).le ha.le) (exp_pos _).le
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd pos h0
  calc ∫ x in Ioi a, exp (-(x ^ 2 / 2)) ≤ ∫ x in Ioi a, x / a * exp (-(x ^ 2 / 2)) := by
        refine setIntegral_mono_on ?_ hi measurableSet_Ioi fun x hx => ?_
        · have := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).integrableOn (s := Ioi a)
          refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
          simp only; congr 1; ring
        · exact le_mul_of_one_le_left (exp_pos _).le ((one_le_div ha).2 (le_of_lt hx))
    _ = _ := by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi h0]; ring

/-- **Three spreads are far enough**: that much of a normal law lies further out than three times its spread on one side. -/
theorem near_misses : (1 / √(2 * π)) * ∫ x in Ioi (3 : ℝ), exp (-(x ^ 2 / 2)) < 0.0015 := by
  have h := tail_le (a := 3) (by norm_num)
  have e : exp (-((3 : ℝ) ^ 2 / 2)) < 0.01112 := by
    have h1 : exp (-((3 : ℝ) ^ 2 / 2)) = (exp 1 ^ 4)⁻¹ * (exp (1 / 2))⁻¹ := by
      rw [← exp_nat_mul, ← exp_neg, ← exp_neg, ← exp_add]; norm_num
    have h2 : 2.7182818283 < exp 1 := exp_one_gt_d9
    have h3 : (1.6487 : ℝ) < exp (1 / 2) := by
      have : (1.6487 : ℝ) ^ 2 < exp (1 / 2) ^ 2 := by rw [← exp_nat_mul]; norm_num; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (exp_pos _).le this
    have h4 : (2.7182818283 : ℝ) ^ 4 < exp 1 ^ 4 := pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
    rw [h1, ← mul_inv]
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    calc (0.01112 : ℝ)⁻¹ < 2.7182818283 ^ 4 * 1.6487 := by norm_num
      _ < _ := mul_lt_mul'' h4 h3 (by norm_num) (by norm_num)
  have r : (2.5 : ℝ) < √(2 * π) := by
    rw [lt_sqrt (by norm_num)]; have := pi_gt_d2; norm_num; linarith
  have hr : 0 < √(2 * π) := by positivity
  rw [one_div, inv_mul_lt_iff₀ hr]
  calc _ ≤ exp (-((3 : ℝ) ^ 2 / 2)) / 3 := h
    _ < 0.01112 / 3 := by linarith
    _ < 2.5 * 0.0015 := by norm_num
    _ < _ := by nlinarith

/-! ### A reading of the wave itself -/

/-- A Gaussian wave of the complex width `z`, from its middle, without the phase of its mean velocity: `e^{-z x²}`. -/
noncomputable def hump (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-z * (x : ℂ) ^ 2)

/-- Its slope. -/
noncomputable def humpSlope (z : ℂ) (x : ℝ) : ℂ := -2 * z * x * hump z x

theorem hasDerivAt_hump (z : ℂ) (x : ℝ) : HasDerivAt (hump z) (humpSlope z x) x := by
  have := ((hasDerivAt_pow 2 (x : ℂ)).const_mul (-z)).cexp.comp_ofReal
  refine this.congr_deriv ?_
  rw [humpSlope, hump]; push_cast; ring

/-- The spreads of a wave of the width `z` in place, of place with velocity, and in velocity, all for the mass 1. -/
noncomputable def widePlace (z : ℂ) : ℝ := 1 / (4 * z.re)
/-- of the place with the velocity -/
noncomputable def wideLink (hb : ℝ) (z : ℂ) : ℝ := -(hb * z.im / (2 * z.re))
/-- and of the velocity -/
noncomputable def wideSpeed (hb : ℝ) (z : ℂ) : ℝ := hb ^ 2 * Complex.normSq z / z.re

theorem hump_sq (z : ℂ) (x : ℝ) : ‖hump z x‖ ^ 2 = exp (-(2 * z.re) * x ^ 2) := by
  rw [hump, Complex.norm_exp, ← exp_nat_mul]
  congr 1
  rw [show -z * (x : ℂ) ^ 2 = -z * ((x ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal, Complex.neg_re]; push_cast; ring

/-- `∫ x²|ψ|² / ∫ |ψ|²`. -/
theorem wide_place {z : ℂ} (hz : 0 < z.re) : ∫ x : ℝ, x ^ 2 * ‖hump z x‖ ^ 2 = widePlace z * ∫ x : ℝ, ‖hump z x‖ ^ 2 := by
  simp_rw [hump_sq]
  have hb : 0 < 2 * z.re := by positivity
  -- the slope of `x e^{-b x²}` adds up to 0
  have h1 : Integrable fun x : ℝ => exp (-(2 * z.re) * x ^ 2) := integrable_exp_neg_mul_sq hb
  have h2 : Integrable fun x : ℝ => x ^ 2 * exp (-(2 * z.re) * x ^ 2) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
    simpa using this
  have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * exp (-(2 * z.re) * x ^ 2)) (exp (-(2 * z.re) * x ^ 2) - 2 * (2 * z.re) * (x ^ 2 * exp (-(2 * z.re) * x ^ 2))) x := by
    intro x
    have := (hasDerivAt_id x).mul (((hasDerivAt_pow 2 x).const_mul (-(2 * z.re))).exp)
    refine this.congr_deriv ?_
    simp; ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd (h1.sub (h2.const_mul _)) (by
    have := integrable_mul_exp_neg_mul_sq hb; exact this)
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul] at h0
  rw [widePlace, div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity)]
  linarith

/-- `Re ∫ ψ* x (ħ/i) ψ′`, the mean of the place with the velocity, is `wideLink` times the norm. -/
theorem wide_link (hb : ℝ) {z : ℂ} (hz : 0 < z.re) : ∫ x : ℝ, (conj (hump z x) * (x * (hb / Complex.I * humpSlope z x))).re = wideLink hb z * ∫ x : ℝ, ‖hump z x‖ ^ 2 := by
  have e : ∀ x : ℝ, (conj (hump z x) * (x * (hb / Complex.I * humpSlope z x))).re = -2 * hb * z.im * (x ^ 2 * ‖hump z x‖ ^ 2) := by
    intro x
    have : conj (hump z x) * (x * (hb / Complex.I * humpSlope z x)) = ((2 * hb * x ^ 2 * ‖hump z x‖ ^ 2 : ℝ) : ℂ) * (Complex.I * z) := by
      rw [humpSlope, Complex.div_I, ← Complex.normSq_eq_norm_sq]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self]; ring
    rw [this, Complex.re_ofReal_mul]; simp; ring
  simp_rw [e]
  rw [integral_const_mul, wide_place hz, widePlace, wideLink]; field_simp; ring

/-- `∫ |ħψ′|²`, the mean square of the velocity, is `wideSpeed` times the norm. -/
theorem wide_speed (hb : ℝ) {z : ℂ} (hz : 0 < z.re) : ∫ x : ℝ, ‖(hb : ℂ) * humpSlope z x‖ ^ 2 = wideSpeed hb z * ∫ x : ℝ, ‖hump z x‖ ^ 2 := by
  have e : ∀ x : ℝ, ‖(hb : ℂ) * humpSlope z x‖ ^ 2 = 4 * hb ^ 2 * Complex.normSq z * (x ^ 2 * ‖hump z x‖ ^ 2) := by
    intro x
    rw [humpSlope, norm_mul, norm_mul, norm_mul, norm_mul, Complex.normSq_eq_norm_sq, Complex.norm_real, Complex.norm_real, norm_neg, mul_pow, mul_pow, mul_pow, mul_pow]
    simp only [Real.norm_eq_abs, sq_abs]; norm_num; ring
  simp_rw [e]
  rw [integral_const_mul, wide_place hz, widePlace, wideSpeed]; field_simp

/-- The root of the chance of a reading, `e^{-(x - r)²/4V}`, adds `1/4V` to the width: here for a reading right in the middle. -/
theorem read_hump (z : ℂ) (V x : ℝ) : hump z x * exp (-(x ^ 2 / (4 * V))) = hump (z + (1 / (4 * V) : ℝ)) x := by
  rw [hump, hump, Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

/-- **What a reading makes of the spreads of a wave is what `read` says**, with the kick `ħ²/4V` in the velocity. -/
theorem read_wave (hb : ℝ) {z : ℂ} {V : ℝ} (hz : 0 < z.re) (hV : 0 < V) : let P := widePlace z; let K := wideLink hb z; let W := wideSpeed hb z; let z' := z + (1 / (4 * V) : ℝ)
    widePlace z' = P - P / (P + V) * P ∧ wideLink hb z' = K - K / (P + V) * P ∧ wideSpeed hb z' = W - K / (P + V) * K + hb * hb / (4 * V) := by
  have h1 : (z + (1 / (4 * V) : ℝ)).re = z.re + 1 / (4 * V) := by simp
  have h2 : (z + (1 / (4 * V) : ℝ)).im = z.im := by simp
  have h3 : 0 < z.re + 1 / (4 * V) := by positivity
  have h4 : 0 < 1 / (4 * z.re) + V := by positivity
  have h5 : z.re * 4 * V + 1 ≠ 0 := by positivity
  have h6 : 1 + V * (4 * z.re) ≠ 0 := by positivity
  simp only [widePlace, wideLink, wideSpeed, Complex.normSq_apply, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- The wave stays as sharp as Heisenberg allows, before and after. -/
theorem read_pure (hb : ℝ) {z : ℂ} (hz : 0 < z.re) : widePlace z * wideSpeed hb z - wideLink hb z ^ 2 = (hb / 2) ^ 2 := by
  simp only [widePlace, wideLink, wideSpeed, Complex.normSq_apply]; field_simp; ring

/-- **What a reading leaves of the coherence between two places**: the mean over all readings of the two roots of its chance. -/
theorem read_fades {V : ℝ} (hV : 0 < V) (x y : ℝ) :
    ∫ r, 1 / √(2 * π * V) * (exp (-((r - x) ^ 2 / (4 * V))) * exp (-((r - y) ^ 2 / (4 * V)))) = exp (-((x - y) ^ 2 / (8 * V))) := by
  have e : ∀ r, 1 / √(2 * π * V) * (exp (-((r - x) ^ 2 / (4 * V))) * exp (-((r - y) ^ 2 / (4 * V))))
      = exp (-((x - y) ^ 2 / (8 * V))) * (1 / √(2 * π * V) * exp (-(1 / (2 * V)) * (r + -((x + y) / 2)) ^ 2)) := by
    intro r
    rw [mul_left_comm (exp _), ← exp_add, ← exp_add]; congr 2; field_simp; ring
  simp_rw [e]
  rw [integral_const_mul, integral_const_mul, integral_add_right_eq_self (fun r => exp (-(1 / (2 * V)) * r ^ 2)), integral_gaussian,
    show π / (1 / (2 * V)) = 2 * π * V by field_simp, one_div_mul_cancel (by positivity), mul_one]

/-- With the `V` of the lab two places a ball apart lose their coherence at the collapse rate. -/
theorem read_rate {D rate dt : ℝ} (hD : D ≠ 0) (hr : 0 < rate) (ht : 0 < dt) : let V := D * D / (8 * rate * dt); exp (-(D ^ 2 / (8 * V))) = exp (-(rate * dt)) := by
  intro V; congr 1; simp only [V]; field_simp

/-- And the kicks of one tick add `2ħ²λ/D² · dt` to the spread of each velocity. -/
theorem kick_rate {D rate dt hb : ℝ} (hD : D ≠ 0) (hr : 0 < rate) (ht : 0 < dt) : let V := D * D / (8 * rate * dt); hb * hb / (4 * V) = 2 * hb ^ 2 * rate / D ^ 2 * dt := by
  intro V; simp only [V]; field_simp; ring

end QMKitChecks.Pool
