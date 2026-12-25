/-
Two particles that meet at a beam splitter, or that arrive together from one source: `python/qmkit/hom.py` and `hbt.py`, and the same in `js/qmkit.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Two particles of one kind

Nothing tells two particles of one kind apart but the states they are in. So their wave is the sum of both ways to share out the two states, with a plus for
bosons and a minus for fermions.

* `coincidence_eq`, `first_eq`, `second_eq` : `hom.probabilities` for a beam splitter with any reflectivity, for bosons and for fermions, and any two states
  that the particles have besides their place. `probabilities_sum` : they add up to 1. `mixture` : for mixed states the mean overlap goes in, since they are
  straight lines in it.
* `visibility_eq` : `hom.visibility` is how deep the dip is.
* `overlap_pure` : `hom.overlap` at purity 1 is `|⟨φ₁|φ₂⟩|²` for two Gaussian packets that differ in delay, colour and polarisation.
* `overlap_jitter` : at a lower purity it is the mean of that over arrival times that jitter, and `purity_reached` : each purity belongs to one jitter.
* `pairs_eq` : `hbt.g2` with `hbt.length` is how often two atoms from a Gaussian source are found that far apart, against atoms that have nothing to do with
  each other.
* `blur_eq` : with `blur` it is the mean over what the detector gets wrong, along any number of axes.

`hom.classical` and `hbt.filling` are in `Plain.lean`.
-/

namespace QMKitChecks.Meeting

open Complex MeasureTheory Finset
open scoped ComplexConjugate

/-! ### At a beam splitter -/

/-- `SIGNS[statistics]`: 1 for bosons and −1 for fermions. -/
def sign (fermions : Bool) : ℝ := if fermions then -1 else 1

/-- `probabilities(overlap, reflectivity, statistics)["coincidence"]`, with `s` for the sign times the overlap. -/
def coincidence (R s : ℝ) : ℝ := R * R + (1 - R) * (1 - R) - 2 * R * (1 - R) * s

/-- `probabilities(…)["first"]` and `["second"]`. -/
def together (R s : ℝ) : ℝ := R * (1 - R) * (1 + s)

section
variable {ι : Type*} [Fintype ι]

/-- How much of a particle from the first side (`false`) or the second goes to the output `p`: `√R` back and `i√T` through. -/
noncomputable def splitter (R : ℝ) (from_ p : Bool) : ℂ := if from_ = p then √R else I * √(1 - R)

/-- The wave of the two behind the beam splitter, one from each side, the first in the state `φ` and the second in `χ`: `(p, i)` and `(q, j)` are output and
state of the two. -/
noncomputable def wave (R : ℝ) (f : Bool) (φ χ : ι → ℂ) (p : Bool) (i : ι) (q : Bool) (j : ι) : ℂ :=
  (splitter R false p * φ i * (splitter R true q * χ j) + sign f * (splitter R true p * χ i * (splitter R false q * φ j))) / √2

/-- How alike two states are, `|⟨φ|χ⟩|²`. -/
noncomputable def alike (φ χ : ι → ℂ) : ℝ := ‖∑ i, conj (φ i) * χ i‖ ^ 2

/-- The sum over both states of the square of a sum of the two ways, with the amplitudes `u` and `v`. -/
theorem two_ways {φ χ : ι → ℂ} (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) (hχ : ∑ i, ‖χ i‖ ^ 2 = 1) (u v : ℂ) :
    ∑ i, ∑ j, ‖(u * (φ i * χ j) + v * (χ i * φ j)) / √2‖ ^ 2 = (‖u‖ ^ 2 + ‖v‖ ^ 2) / 2 + (u * conj v).re * alike φ χ := by
  have h1 : ((∑ i, ∑ j, ‖(u * (φ i * χ j) + v * (χ i * φ j)) / √2‖ ^ 2 : ℝ) : ℂ) =
      ((u * conj u) * ((∑ i, φ i * conj (φ i)) * ∑ j, χ j * conj (χ j)) + (v * conj v) * ((∑ i, χ i * conj (χ i)) * ∑ j, φ j * conj (φ j)) +
        (u * conj v) * ((∑ i, conj (χ i) * φ i) * ∑ j, conj (φ j) * χ j) + (v * conj u) * ((∑ i, conj (φ i) * χ i) * ∑ j, conj (χ j) * φ j)) / 2 := by
    have h2 : (√2 : ℂ) * √2 = 2 := by rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; simp
    simp only [sum_mul_sum]
    simp only [mul_sum, ← sum_add_distrib, sum_div, ofReal_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← normSq_eq_norm_sq, ← mul_conj, map_div₀, conj_ofReal, div_mul_div_comm, h2]
    simp only [map_add, map_mul]; ring
  have hs {φ : ι → ℂ} (h : ∑ i, ‖φ i‖ ^ 2 = 1) : ∑ i, φ i * conj (φ i) = 1 := by
    rw [← ofReal_one, ← h, ofReal_sum]; exact sum_congr rfl fun i _ => by rw [mul_conj, normSq_eq_norm_sq]
  have hc : ∑ i, conj (χ i) * φ i = conj (∑ i, conj (φ i) * χ i) := by rw [map_sum]; exact sum_congr rfl fun i _ => by simp [mul_comm]
  have ha : (∑ i, conj (φ i) * χ i) * conj (∑ i, conj (φ i) * χ i) = alike φ χ := by rw [mul_conj, normSq_eq_norm_sq, alike]
  have hr : (((u * conj v).re : ℝ) : ℂ) = (u * conj v + v * conj u) / 2 := by rw [re_eq_add_conj]; simp [mul_comm]
  apply ofReal_injective
  rw [h1, hs hφ, hs hχ, hc]
  push_cast
  rw [hr, ← ha, ← ofReal_pow, ← ofReal_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← mul_conj, ← mul_conj]; ring

theorem splitter_all {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) :
    ‖(√R : ℂ)‖ ^ 2 = R ∧ ‖I * (√(1 - R) : ℂ)‖ ^ 2 = 1 - R ∧ (√R : ℂ) * √R = R ∧ (√(1 - R) : ℂ) * √(1 - R) = (1 - R : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h0]
  · rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
  · rw [← ofReal_mul, Real.mul_self_sqrt h0]
  · rw [← ofReal_mul, Real.mul_self_sqrt (by linarith)]

/-- **One in each output**: `R² + T² ∓ 2RT·overlap`, with the minus for bosons and the plus for fermions, for any two states. -/
theorem coincidence_eq {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) (f : Bool) {φ χ : ι → ℂ} (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) (hχ : ∑ i, ‖χ i‖ ^ 2 = 1) :
    ∑ i, ∑ j, ‖wave R f φ χ false i true j‖ ^ 2 + ∑ i, ∑ j, ‖wave R f φ χ true i false j‖ ^ 2 = coincidence R (sign f * alike φ χ) := by
  obtain ⟨_, _, h4, h5⟩ := splitter_all h0 h1
  have hI := I_mul_I
  have e1 (i j : ι) : wave R f φ χ false i true j = ((R : ℂ) * (φ i * χ j) + (-(sign f * (1 - R)) : ℝ) * (χ i * φ j)) / √2 := by
    simp only [wave, splitter, ite_true, reduceCtorEq, ite_false]; congr 1; push_cast at h5 ⊢
    linear_combination (φ i * χ j) * h4 + (sign f * (χ i * φ j)) * (I * I) * h5 + (sign f * (χ i * φ j)) * (1 - R) * hI
  have e2 (i j : ι) : wave R f φ χ true i false j = ((-(1 - R) : ℝ) * (φ i * χ j) + ((sign f * R : ℝ) : ℂ) * (χ i * φ j)) / √2 := by
    simp only [wave, splitter, ite_true, reduceCtorEq, ite_false]; congr 1; push_cast at h5 ⊢
    linear_combination (sign f * (χ i * φ j)) * h4 + (φ i * χ j) * (I * I) * h5 + (φ i * χ j) * (1 - R) * hI
  have hf : sign f ^ 2 = 1 := by cases f <;> simp [sign]
  simp only [e1, e2]
  rw [two_ways hφ hχ, two_ways hφ hχ, conj_ofReal, conj_ofReal, ← ofReal_mul, ← ofReal_mul, ofReal_re, ofReal_re]
  simp only [norm_real, Real.norm_eq_abs, sq_abs, coincidence]
  linear_combination ((1 - R) ^ 2 + R ^ 2) / 2 * hf

/-- **Both in the first output**: `RT(1 ± overlap)`, with the plus for bosons. -/
theorem first_eq {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) (f : Bool) {φ χ : ι → ℂ} (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) (hχ : ∑ i, ‖χ i‖ ^ 2 = 1) :
    ∑ i, ∑ j, ‖wave R f φ χ false i false j‖ ^ 2 = together R (sign f * alike φ χ) := by
  obtain ⟨h2, h3, _, _⟩ := splitter_all h0 h1
  have e (i j : ι) : wave R f φ χ false i false j = ((√R * (I * √(1 - R))) * (φ i * χ j) + (sign f * (√R * (I * √(1 - R)))) * (χ i * φ j)) / √2 := by
    simp only [wave, splitter, ite_true, reduceCtorEq, ite_false]; congr 1; ring
  have hf : sign f ^ 2 = 1 := by cases f <;> simp [sign]
  have hz : ‖(√R : ℂ) * (I * √(1 - R))‖ ^ 2 = R * (1 - R) := by rw [norm_mul, mul_pow, h2, h3]
  simp only [e]
  generalize (√R : ℂ) * (I * √(1 - R)) = z at *
  rw [two_ways hφ hχ, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, hf, map_mul, conj_ofReal, mul_left_comm, mul_conj, re_ofReal_mul, ofReal_re,
    normSq_eq_norm_sq, hz,
    together]; ring

/-- Both in the second output, as often. -/
theorem second_eq {R : ℝ} (h0 : 0 ≤ R) (h1 : R ≤ 1) (f : Bool) {φ χ : ι → ℂ} (hφ : ∑ i, ‖φ i‖ ^ 2 = 1) (hχ : ∑ i, ‖χ i‖ ^ 2 = 1) :
    ∑ i, ∑ j, ‖wave R f φ χ true i true j‖ ^ 2 = together R (sign f * alike φ χ) := by
  rw [← first_eq h0 h1 f hφ hχ]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  congr 2; simp only [wave, splitter, ite_true, reduceCtorEq, ite_false]; ring
end

/-- The three chances add up to 1. -/
theorem probabilities_sum (R s : ℝ) : coincidence R s + together R s + together R s = 1 := by rw [coincidence, together]; ring

/-- `visibility(overlap, reflectivity)`. -/
noncomputable def visibility (R o : ℝ) : ℝ := 2 * R * (1 - R) * o / (R * R + (1 - R) * (1 - R))

/-- **How deep the dip is**: the share of the coincidences of particles that can be told apart that is missing for bosons. -/
theorem visibility_eq (R o : ℝ) : visibility R o = (coincidence R 0 - coincidence R o) / coincidence R 0 := by
  rw [visibility, coincidence, coincidence]; congr 1 <;> ring

/-- **For mixed particles** the mean overlap goes in: if the pair is drawn from any number of pairs `k` with the chances `w`, the chances of the mean are the
means of the chances. -/
theorem mixture {κ : Type*} (pairs : Finset κ) (w o : κ → ℝ) (hw : ∑ k ∈ pairs, w k = 1) (R s : ℝ) :
    ∑ k ∈ pairs, w k * coincidence R (s * o k) = coincidence R (s * ∑ k ∈ pairs, w k * o k) ∧
      ∑ k ∈ pairs, w k * together R (s * o k) = together R (s * ∑ k ∈ pairs, w k * o k) := by
  constructor
  · have e (k : κ) : w k * coincidence R (s * o k) = w k * (R * R + (1 - R) * (1 - R)) - 2 * R * (1 - R) * s * (w k * o k) := by rw [coincidence]; ring
    rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, ← sum_mul, ← mul_sum, hw, coincidence]; ring
  · have e (k : κ) : w k * together R (s * o k) = w k * (R * (1 - R)) + R * (1 - R) * s * (w k * o k) := by rw [together]; ring
    rw [sum_congr rfl fun k _ => e k, sum_add_distrib, ← sum_mul, ← mul_sum, hw, together]; ring

/-! ### Gaussians -/

/-- The bell curve of the standard deviation `s`. -/
noncomputable def bell (s x : ℝ) : ℝ := Real.exp (-(x ^ 2 / (2 * s ^ 2))) / (√(2 * Real.pi) * s)

/-- Two bell curves on top of each other, the second moved by `u`. -/
theorem product_integral {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (u : ℝ) :
    ∫ x, Real.exp (-(a * x ^ 2)) * Real.exp (-(b * (u + x) ^ 2)) = √(Real.pi / (a + b)) * Real.exp (-(a * b / (a + b) * u ^ 2)) := by
  have hab : a + b ≠ 0 := by positivity
  have e (x : ℝ) : Real.exp (-(a * x ^ 2)) * Real.exp (-(b * (u + x) ^ 2)) = Real.exp (-(a * b / (a + b) * u ^ 2)) * Real.exp (-(a + b) * (x + b * u / (a +
    b)) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  simp_rw [e]
  rw [integral_const_mul, integral_add_right_eq_self (fun x => Real.exp (-(a + b) * x ^ 2)), integral_gaussian, mul_comm]

/-- The mean of `e^{−b(u + x)²}` where `x` is off by a normal error `s`. -/
theorem bell_mean {s : ℝ} (hs : 0 < s) {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    ∫ x, bell s x * Real.exp (-(b * (u + x) ^ 2)) = 1 / √(1 + 2 * b * s ^ 2) * Real.exp (-(b / (1 + 2 * b * s ^ 2) * u ^ 2)) := by
  have h := product_integral (a := 1 / (2 * s ^ 2)) (by positivity) hb u
  have e (x : ℝ) : bell s x * Real.exp (-(b * (u + x) ^ 2)) = 1 / (√(2 * Real.pi) * s) * (Real.exp (-(1 / (2 * s ^ 2) * x ^ 2)) * Real.exp (-(b * (u +
    x) ^ 2))) := by
    rw [bell, show x ^ 2 / (2 * s ^ 2) = 1 / (2 * s ^ 2) * x ^ 2 by ring]; ring
  have hp : 0 < 1 + 2 * b * s ^ 2 := by positivity
  simp_rw [e]
  rw [integral_const_mul, h, show Real.pi / (1 / (2 * s ^ 2) + b) = 2 * Real.pi * s ^ 2 / (1 + 2 * b * s ^ 2) by field_simp, Real.sqrt_div (by positivity),
    Real.sqrt_mul (show 0 ≤ 2 * Real.pi by positivity) (s ^ 2), Real.sqrt_sq hs.le, show 1 / (2 * s ^ 2) * b / (1 / (2 * s ^ 2) + b) = b / (1 + 2 * b *
      s ^ 2) by field_simp]
  have : √(2 * Real.pi) ≠ 0 := by positivity
  field_simp

/-- **Two errors of the same kind**, one for each particle. -/
theorem two_errors {s : ℝ} (hs : 0 < s) {b : ℝ} (hb : 0 ≤ b) (u : ℝ) :
    ∫ x, ∫ y, bell s x * bell s y * Real.exp (-(b * (u + x - y) ^ 2)) = 1 / √(1 + 4 * b * s ^ 2) * Real.exp (-(b / (1 + 4 * b * s ^ 2) * u ^ 2)) := by
  have hp : 0 < 1 + 2 * b * s ^ 2 := by positivity
  have h1 (x : ℝ) : ∫ y, bell s x * bell s y * Real.exp (-(b * (u + x - y) ^ 2)) =
      1 / √(1 + 2 * b * s ^ 2) * (bell s x * Real.exp (-(b / (1 + 2 * b * s ^ 2) * (u + x) ^ 2))) := by
    have e (y : ℝ) : bell s x * bell s y * Real.exp (-(b * (u + x - y) ^ 2)) = bell s x * (bell s y * Real.exp (-(b * (-(u + x) + y) ^ 2))) := by
      rw [show (u + x - y) ^ 2 = (-(u + x) + y) ^ 2 by ring]; ring
    simp_rw [e]
    rw [integral_const_mul, bell_mean hs hb, neg_sq]; ring
  simp_rw [h1]
  rw [integral_const_mul, bell_mean hs (by positivity), ← mul_assoc, div_mul_div_comm, one_mul, ← Real.sqrt_mul hp.le]
  congr 3
  · field_simp; ring
  · field_simp; ring

/-! ### Two packets of light -/

/-- `overlap(delay, sigma, detuning, angle, purity)`. -/
noncomputable def overlap (delay sigma detuning angle purity : ℝ) : ℝ :=
  purity * Real.cos angle ^ 2 * Real.exp (-(purity * sigma * delay) ^ 2 - (detuning / sigma) ^ 2 / 4)

/-- A packet over the frequency `w`: its square is a bell curve of the width `sigma` round `centre`, and it arrives at `time`. -/
noncomputable def packet (sigma centre time w : ℝ) : ℂ := √(bell sigma (w - centre)) * exp (I * time * w)

/-- **At purity 1 `overlap` is `|⟨φ₁|φ₂⟩|²`** : the two packets are `detuning` and `delay` apart, and their polarisations `(cos, sin)` have the angle `angle`
between them. -/
theorem overlap_pure {sigma : ℝ} (hs : 0 < sigma) (delay detuning angle centre time pol : ℝ) :
    ‖(Real.cos pol * Real.cos (pol + angle) + Real.sin pol * Real.sin (pol + angle) : ℝ) *
      ∫ w : ℝ, conj (packet sigma centre time w) * packet sigma (centre + detuning) (time + delay) w‖ ^ 2 = overlap delay sigma detuning angle 1 := by
  have hp : 0 < √(2 * Real.pi) * sigma := by positivity
  have hb (x : ℝ) : √(bell sigma x) = Real.exp (-(x ^ 2 / (4 * sigma ^ 2))) / √(√(2 * Real.pi) * sigma) := by
    rw [bell, Real.sqrt_div (Real.exp_pos _).le, ← Real.exp_half]; congr 2; ring
  have e (w : ℝ) : conj (packet sigma centre time w) * packet sigma (centre + detuning) (time + delay) w = ((1 / (√(2 * Real.pi) * sigma) : ℝ) : ℂ) *
      exp ((-(1 / (2 * sigma ^ 2)) : ℝ) * w ^ 2 + (((2 * centre + detuning) / (2 * sigma ^ 2) : ℝ) + I * delay) * w + (-((centre ^ 2 + (centre +
        detuning) ^ 2) / (4 * sigma ^ 2)) : ℝ)) := by
    rw [packet, packet, hb, hb, map_mul, conj_ofReal, ← exp_conj]
    have h1 : ((1 / (√(2 * Real.pi) * sigma) : ℝ) : ℂ) = (1 / √(√(2 * Real.pi) * sigma) : ℝ) * (1 / √(√(2 * Real.pi) * sigma) : ℝ) := by
      rw [← ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt hp.le, one_mul]
    rw [h1, ofReal_div, ofReal_div, ofReal_exp, ofReal_exp, div_eq_mul_one_div, div_eq_mul_one_div (exp _), ofReal_div, ofReal_one]
    generalize (1 / ((√(√(2 * Real.pi) * sigma) : ℝ) : ℂ)) = c
    rw [show ∀ a b d f : ℂ, a * c * b * (d * c * f) = c * c * (a * b * d * f) by intros; ring, ← exp_add, ← exp_add, ← exp_add]
    congr 2
    have : (sigma : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    simp only [map_mul, conj_I, conj_ofReal]; push_cast; field_simp; ring
  simp_rw [e]
  rw [integral_const_mul, integral_cexp_quadratic (by rw [ofReal_re]; exact neg_neg_of_pos (by positivity))]
  have hr : ((Real.pi : ℂ) / -((-(1 / (2 * sigma ^ 2)) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (√(2 * Real.pi) * sigma : ℝ) := by
    have h1 : (Real.pi : ℂ) / -((-(1 / (2 * sigma ^ 2)) : ℝ) : ℂ) = ((√(2 * Real.pi) * sigma) ^ 2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : (sigma : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      push_cast; field_simp
    rw [h1, ofReal_pow, one_div]; exact sq_cpow_two_inv (by rw [ofReal_re]; exact hp)
  have hc : Real.cos pol * Real.cos (pol + angle) + Real.sin pol * Real.sin (pol + angle) = Real.cos angle := by
    rw [← Real.cos_sub, show pol - (pol + angle) = -angle by ring, Real.cos_neg]
  have h1 : ((1 / (√(2 * Real.pi) * sigma) : ℝ) : ℂ) * ((√(2 * Real.pi) * sigma : ℝ) : ℂ) = 1 := by rw [← ofReal_mul, one_div_mul_cancel hp.ne', ofReal_one]
  have hre : ((-((centre ^ 2 + (centre + detuning) ^ 2) / (4 * sigma ^ 2)) : ℝ) -
      (((2 * centre + detuning) / (2 * sigma ^ 2) : ℝ) + I * delay) ^ 2 / (4 * ((-(1 / (2 * sigma ^ 2)) : ℝ) : ℂ)) : ℂ) =
      ((-((sigma * delay) ^ 2 / 2 + (detuning / sigma) ^ 2 / 8) : ℝ) : ℂ) + ((2 * centre + detuning) * delay / 2 : ℝ) * I := by
    have : (sigma : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hI := I_sq
    push_cast; field_simp; linear_combination (32 * delay ^ 2 * sigma ^ 4 : ℂ) * hI
  rw [hr, ← mul_assoc (_ : ℂ) (_ : ℂ) (exp _), h1, one_mul, hc, hre, exp_add, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, ← ofReal_exp, norm_real,
    norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul, overlap, one_mul]
  congr 2; push_cast; ring

/-- **At a lower purity it is the mean of that over jitter**: each of the two arrives early or late by a normal error of the width `s`, and `purity` is
`1/√(1 + 4 sigma² s²)`. -/
theorem overlap_jitter {sigma s : ℝ} (hs : 0 < s) (delay detuning angle : ℝ) :
    ∫ x, ∫ y, bell s x * bell s y * overlap (delay + x - y) sigma detuning angle 1 = overlap delay sigma detuning angle (1 / √(1 + 4 * sigma ^ 2 * s ^ 2)) := by
  have e (x y : ℝ) : bell s x * bell s y * overlap (delay + x - y) sigma detuning angle 1 =
      (Real.cos angle ^ 2 * Real.exp (-((detuning / sigma) ^ 2 / 4))) * (bell s x * bell s y * Real.exp (-(sigma ^ 2 * (delay + x - y) ^ 2))) := by
    rw [overlap, show -(1 * sigma * (delay + x - y)) ^ 2 - (detuning / sigma) ^ 2 / 4 = -((detuning / sigma) ^ 2 / 4) + -(sigma ^ 2 * (delay +
      x - y) ^ 2) by ring, Real.exp_add]; ring
  simp_rw [e, integral_const_mul]
  have hp : (0 : ℝ) ≤ 1 + 4 * sigma ^ 2 * s ^ 2 := by positivity
  rw [two_errors hs (sq_nonneg sigma), overlap, show -(1 / √(1 + 4 * sigma ^ 2 * s ^ 2) * sigma * delay) ^ 2 - (detuning / sigma) ^ 2 / 4 =
    -((detuning / sigma) ^ 2 / 4) + -(sigma ^ 2 / (1 + 4 * sigma ^ 2 * s ^ 2) * delay ^ 2) by rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hp]; ring,
      Real.exp_add]; ring

/-- That is the purity `Tr ρ²` of each: the mean overlap of two that were made alike. And every purity between 0 and 1 is that of one jitter. -/
theorem purity_reached {sigma P : ℝ} (hs : 0 < sigma) (h0 : 0 < P) (h1 : P < 1) :
    ∃ s, 0 < s ∧ 1 / √(1 + 4 * sigma ^ 2 * s ^ 2) = P ∧ ∫ x, ∫ y, bell s x * bell s y * overlap (0 + x - y) sigma 0 0 1 = P := by
  have h2 : 0 < 1 / P ^ 2 - 1 := by rw [sub_pos, one_lt_div (by positivity)]; exact pow_lt_one₀ h0.le h1 two_ne_zero
  have h3 : 1 / √(1 + 4 * sigma ^ 2 * (√(1 / P ^ 2 - 1) / (2 * sigma)) ^ 2) = P := by
    rw [div_pow, Real.sq_sqrt h2.le, show 1 + 4 * sigma ^ 2 * ((1 / P ^ 2 - 1) / (2 * sigma) ^ 2) = (1 / P) ^ 2 by field_simp; ring,
      Real.sqrt_sq (by positivity)]; field_simp
  have h4 : 0 < √(1 / P ^ 2 - 1) / (2 * sigma) := by positivity
  refine ⟨_, h4, h3, ?_⟩
  rw [overlap_jitter h4, h3, overlap]; simp

/-! ### Atoms from one source -/

/-- `length(size, t, m, hbar)`. -/
noncomputable def length (size t m hbar : ℝ) : ℝ := hbar * t / (m * size)

/-- `g2(distance, length, statistics, blur, axes)`, with `sg` for the sign: 1 for bosons, −1 for fermions, 0 for a condensate. -/
noncomputable def g2 (distance length sg blur : ℝ) (axes : ℕ) : ℝ :=
  1 + sg * (length / √(length ^ 2 + 4 * blur ^ 2)) ^ axes * Real.exp (-distance ^ 2 / (length ^ 2 + 4 * blur ^ 2))

/-- The free wave at `r` of an atom that was at `x`, but for a factor that is the same for all. -/
noncomputable def flight (t m hbar x r : ℝ) : ℂ := exp (I * (m * (r - x) ^ 2 / (2 * hbar * t) : ℝ))

theorem bell_wave {s : ℝ} (hs : 0 < s) (k : ℝ) : ∫ x : ℝ, (bell s x : ℂ) * exp (I * k * x) = Real.exp (-(k ^ 2 * s ^ 2 / 2)) ∧
    Integrable fun x : ℝ => (bell s x : ℂ) * exp (I * k * x) := by
  have hp : 0 < √(2 * Real.pi) * s := by positivity
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e (x : ℝ) : (bell s x : ℂ) * exp (I * k * x) = ((1 / (√(2 * Real.pi) * s) : ℝ) : ℂ) * exp ((-(1 / (2 * s ^ 2)) : ℝ) * x ^ 2 + I * k * x + 0) := by
    rw [bell, div_eq_mul_one_div, ofReal_mul, ofReal_exp, mul_right_comm, ← exp_add, mul_comm]; congr 2; push_cast; ring
  have hb : ((-(1 / (2 * s ^ 2)) : ℝ) : ℂ).re < 0 := by rw [ofReal_re]; exact neg_neg_of_pos (by positivity)
  simp_rw [e]
  refine ⟨?_, (integrable_cexp_quadratic' hb _ _).const_mul _⟩
  have hr : ((Real.pi : ℂ) / -((-(1 / (2 * s ^ 2)) : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (√(2 * Real.pi) * s : ℝ) := by
    have h1 : (Real.pi : ℂ) / -((-(1 / (2 * s ^ 2)) : ℝ) : ℂ) = ((√(2 * Real.pi) * s) ^ 2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; field_simp
    rw [h1, ofReal_pow, one_div]; exact sq_cpow_two_inv (by rw [ofReal_re]; exact hp)
  rw [integral_const_mul, integral_cexp_quadratic hb, hr, ← mul_assoc, ← ofReal_mul, one_div_mul_cancel hp.ne', ofReal_one, one_mul, ofReal_exp]
  congr 1
  have hI := I_sq
  push_cast; field_simp; linear_combination (4 * k ^ 2 * s ^ 2 : ℂ) * hI

theorem bell_waves {s : ℝ} (hs : 0 < s) (k l : ℝ) (a b c : ℂ) : ∫ x : ℝ, (a * (bell s x * exp (I * (0 : ℝ) * x)) + b * (bell s x * exp (I * k * x)) + c *
    (bell s x * exp (I * l * x))) =
    a + b * Real.exp (-(k ^ 2 * s ^ 2 / 2)) + c * Real.exp (-(l ^ 2 * s ^ 2 / 2)) := by
  obtain ⟨h0, i0⟩ := bell_wave hs 0
  obtain ⟨h1, i1⟩ := bell_wave hs k
  obtain ⟨h2, i2⟩ := bell_wave hs l
  have i3 : Integrable fun x : ℝ => a * (bell s x * exp (I * (0 : ℝ) * x)) + b * (bell s x * exp (I * k * x)) := (i0.const_mul a).add (i1.const_mul b)
  rw [integral_add i3 (i2.const_mul c), integral_add (i0.const_mul a) (i1.const_mul b), integral_const_mul, integral_const_mul, integral_const_mul,
    h0, h1, h2]
  simp

/-- **Two atoms of one kind from a Gaussian source of the width `size`**, `r₁` and `r₂` where they are found after the time `t`. Both ways to get there,
straight and crossed, add up with the sign of their kind. On average over where they started, that is `1 ± e^{−(r₁ − r₂)²/length²}` times what two atoms that
have nothing to do with each other give, which is 1 here. -/
theorem pairs_eq {size t m hbar : ℝ} (hs : 0 < size) (ht : 0 < t) (hm : 0 < m) (hh : 0 < hbar) (f : Bool) (r₁ r₂ : ℝ) :
    ∫ x, ∫ y, bell size x * bell size y *
        (‖flight t m hbar x r₁ * flight t m hbar y r₂ + sign f * (flight t m hbar x r₂ * flight t m hbar y r₁)‖ ^ 2 / 2) =
      g2 (r₁ - r₂) (length size t m hbar) (sign f) 0 1 := by
  set k := m * (r₁ - r₂) / (hbar * t) with hk
  have hf : (sign f : ℂ) ^ 2 = 1 := by cases f <;> simp [sign]
  have hc (z : ℝ) : conj (exp (I * z)) = exp (-(I * z)) := by rw [← exp_conj]; simp
  have e (x y : ℝ) : ((‖flight t m hbar x r₁ * flight t m hbar y r₂ + sign f * (flight t m hbar x r₂ * flight t m hbar y r₁)‖ ^ 2 / 2 : ℝ) : ℂ) =
      1 + sign f / 2 * (exp (I * (-k : ℝ) * x) * exp (I * k * y)) + sign f / 2 * (exp (I * k * x) * exp (I * (-k : ℝ) * y)) := by
    have h1 : flight t m hbar x r₁ * flight t m hbar y r₂ * conj (flight t m hbar x r₂ * flight t m hbar y r₁) = exp (I * (-k : ℝ) * x) * exp (I * k * y) := by
      rw [map_mul]
      simp only [flight, hc]
      rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
      congr 1; rw [hk]
      have : (hbar : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      push_cast; field_simp; ring
    have h2 : flight t m hbar x r₂ * flight t m hbar y r₁ * conj (flight t m hbar x r₁ * flight t m hbar y r₂) = exp (I * k * x) * exp (I * (-k : ℝ) * y) := by
      have := congrArg conj h1
      rw [map_mul, conj_conj, mul_comm] at this
      rw [this, map_mul, ← exp_conj, ← exp_conj]; simp
    have h3 : ∀ x y r r' : ℝ, flight t m hbar x r * flight t m hbar y r' * conj (flight t m hbar x r * flight t m hbar y r') = 1 := by
      intro x y r r'
      rw [mul_conj, normSq_eq_norm_sq, norm_mul, flight, flight, mul_comm I, mul_comm I, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]; simp
    rw [← normSq_eq_norm_sq, ofReal_div, ← mul_conj, map_add, map_mul conj (sign f : ℂ), conj_ofReal, ← h1, ← h2]
    have h4 := h3 x y r₁ r₂
    have h5 := h3 x y r₂ r₁
    generalize flight t m hbar x r₁ * flight t m hbar y r₂ = A at *
    generalize flight t m hbar x r₂ * flight t m hbar y r₁ = B at *
    push_cast
    linear_combination h4 / 2 + (sign f : ℂ) ^ 2 * h5 / 2 + hf / 2
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  have h1 (x : ℝ) : ((∫ y, bell size x * bell size y * (‖flight t m hbar x r₁ * flight t m hbar y r₂ + sign f * (flight t m hbar x r₂ *
    flight t m hbar y r₁)‖ ^ 2 / 2) : ℝ) : ℂ) =
      1 * (bell size x * exp (I * (0 : ℝ) * x)) + (sign f / 2 * Real.exp (-(k ^ 2 * size ^ 2 / 2))) * (bell size x * exp (I * (-k : ℝ) * x)) +
        (sign f / 2 * Real.exp (-(k ^ 2 * size ^ 2 / 2))) * (bell size x * exp (I * k * x)) := by
    rw [← integral_complex_ofReal]
    have e2 (y : ℝ) : ((bell size x * bell size y * (‖flight t m hbar x r₁ * flight t m hbar y r₂ + sign f * (flight t m hbar x r₂ *
      flight t m hbar y r₁)‖ ^ 2 / 2) : ℝ) : ℂ) =
        bell size x * (bell size y * exp (I * (0 : ℝ) * y)) + (bell size x * (sign f / 2) * exp (I * (-k : ℝ) * x)) * (bell size y * exp (I * k * y)) +
          (bell size x * (sign f / 2) * exp (I * k * x)) * (bell size y * exp (I * (-k : ℝ) * y)) := by
      rw [ofReal_mul, e, ofReal_mul, ofReal_zero, mul_zero, zero_mul, exp_zero]; ring
    simp_rw [e2]
    rw [bell_waves hs, neg_sq, ofReal_zero, mul_zero, zero_mul, exp_zero]; ring
  simp_rw [h1]
  rw [bell_waves hs, neg_sq, g2, length]
  have h2 : Real.exp (-(k ^ 2 * size ^ 2 / 2)) * Real.exp (-(k ^ 2 * size ^ 2 / 2)) = Real.exp (-(r₁ - r₂) ^ 2 / ((hbar * t / (m * size)) ^ 2 + 4 *
    0 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; rw [hk]; field_simp; ring
  have h3 : √((hbar * t / (m * size)) ^ 2 + 4 * 0 ^ 2) = hbar * t / (m * size) := by rw [zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq (by positivity)]
  rw [h3, div_self (by positivity), one_pow, mul_one, ← h2]
  push_cast; ring

/-- **`blur`**: each of the two positions is off by a normal error of the width `blur` along each axis. Errors along different axes have nothing to do with each
other, so their means multiply. `d` is how far apart the two are along each axis. -/
theorem blur_eq {len blur : ℝ} (hl : 0 < len) (hb : 0 < blur) (sg : ℝ) (axes : ℕ) (d : Fin axes → ℝ) :
    1 + sg * ∏ i, ∫ x, ∫ y, bell blur x * bell blur y * Real.exp (-(1 / len ^ 2 * (d i + x - y) ^ 2)) = g2 √(∑ i, d i ^ 2) len sg blur axes := by
  have hw : 0 < len ^ 2 + 4 * blur ^ 2 := by positivity
  have h1 : 1 / √(1 + 4 * (1 / len ^ 2) * blur ^ 2) = len / √(len ^ 2 + 4 * blur ^ 2) := by
    rw [show 1 + 4 * (1 / len ^ 2) * blur ^ 2 = (len ^ 2 + 4 * blur ^ 2) / len ^ 2 by field_simp, Real.sqrt_div hw.le, Real.sqrt_sq hl.le, one_div_div]
  have h2 : 1 / len ^ 2 / (1 + 4 * (1 / len ^ 2) * blur ^ 2) = 1 / (len ^ 2 + 4 * blur ^ 2) := by field_simp
  simp_rw [two_errors hb (by positivity : (0 : ℝ) ≤ 1 / len ^ 2), h1, h2]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_sum, g2, Real.sq_sqrt (sum_nonneg fun i _ => sq_nonneg _), mul_assoc,
    sum_neg_distrib, ← mul_sum]
  congr 4; ring

end QMKitChecks.Meeting
