/-
How fast a body in two places loses its coherence under continuous spontaneous localisation: the formulas of `demos/parts/collapse.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# What a collapse takes from the fringes

The lab "Quantum mechanics or collapse" starts from the master equation of CSL,

`dρ/dt = -i/ħ [H, ρ] - λ/(2 π^{3/2} r³ m₀²) ∫ d³z [M z, [M z, ρ]]`, with `M z = ∑ mₙ e^{-(z - xₙ)²/2r²}`.

`M z` only asks where the masses are, so between a body at the places `x` and the same body at `y` the double commutator is a
factor `(M z at x - M z at y)²`, and what is left of the coherence goes down at the rate `loss`. Masses are in units of `m₀`.

* `loss_shifted` : for a body moved by `D` as a whole, `loss` is `λ ∑ mₙ mₖ (e^{-(xₙ - xₖ)²/4r²} - e^{-(xₙ - xₖ - D)²/4r²})`, the
  formula of the page with its sum over pairs. The factors of `π` and 2 in front of the integral are the right ones.
* `loss_point` : for a single point, `λ m² (1 - e^{-D²/4r²})`.
* `loss_nonneg`, `loss_le_point` : for any body, the coherence never comes back, and never goes faster than for a point of the same mass. So spreading
  a mass out can only protect it.
* `directions` : the mean over all directions that `share` has in closed form.
* `flight_mean` : over a flight in which the paths move apart evenly and come back, the point's `1 - e^{-Δ²/4r²}` has the mean
  `1 - (√π/2) erf x / x`, `x = Δ/2r`, which is `meanShare`.

Not here: how often two points of a ball lie `s` apart, for which the tests hold `share` against an integral over `k`, and the limits set by experiments.
-/

namespace QMKitChecks.Collapse

open MeasureTheory Real Finset

/-- Space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- `e^{-(z - a)²/2r²}`, one mass as the noise sees it. -/
noncomputable def blur (r : ℝ) (a z : Space) : ℝ := exp (-(‖z - a‖ ^ 2 / (2 * r ^ 2)))

lemma blur_mul (r : ℝ) (a b z : Space) :
    blur r a z * blur r b z = exp (-(‖a - b‖ ^ 2 / (4 * r ^ 2))) * exp (-(1 / r ^ 2) * ‖z - (1 / 2 : ℝ) • (a + b)‖ ^ 2) := by
  rw [blur, blur, ← exp_add, ← exp_add]
  congr 1
  have h : ‖z - a‖ ^ 2 + ‖z - b‖ ^ 2 = 2 * ‖z - (1 / 2 : ℝ) • (a + b)‖ ^ 2 + ‖a - b‖ ^ 2 / 2 := by
    simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, norm_eq_abs, sq_abs, Fin.sum_univ_three]
    ring
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  · field_simp
    linear_combination (-4) * h

lemma integrable_gauss {b : ℝ} (hb : 0 < b) (c : Space) : Integrable fun z : Space => exp (-b * ‖z - c‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space) (b := (b : ℂ)) (by simpa using hb) 0 0).norm
  have h2 : Integrable fun z : Space => exp (-b * ‖z‖ ^ 2) := by
    refine h.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    norm_cast
  exact h2.comp_sub_right c

lemma integrable_blur {r : ℝ} (hr : 0 < r) (a b : Space) : Integrable fun z => blur r a z * blur r b z := by
  simp only [blur_mul]
  exact (integrable_gauss (by positivity) _).const_mul _

/-- **How much of the noise two masses share.** -/
theorem integral_blur {r : ℝ} (hr : 0 < r) (a b : Space) :
    ∫ z, blur r a z * blur r b z = (√π * r) ^ 3 * exp (-(‖a - b‖ ^ 2 / (4 * r ^ 2))) := by
  simp only [blur_mul]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z : Space => exp (-(1 / r ^ 2) * ‖z‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), finrank_euclideanSpace_fin, mul_comm]
  congr 1
  have h : π / (1 / r ^ 2) = (√π * r) ^ 2 := by rw [mul_pow, sq_sqrt pi_pos.le]; field_simp
  rw [h, ← rpow_natCast _ 2, ← rpow_mul (by positivity), ← rpow_natCast _ 3]
  norm_num

section body
variable {ι : Type*} [Fintype ι]

/-- `M z`, for masses `m n` at the places `x n`. -/
noncomputable def mass (r : ℝ) (m : ι → ℝ) (x : ι → Space) (z : Space) : ℝ := ∑ n, m n * blur r (x n) z

/-- The rate at which the coherence between the same masses at `x` and at `y` is lost. -/
noncomputable def loss (rate r : ℝ) (m : ι → ℝ) (x y : ι → Space) : ℝ :=
  rate / (2 * √π ^ 3 * r ^ 3) * ∫ z, (mass r m x z - mass r m y z) ^ 2

omit [Fintype ι] in
/-- What a double commutator with something that only depends on the place does to one entry of the density matrix. -/
theorem double_commutator {κ : Type*} [Fintype κ] [DecidableEq κ] (M : κ → ℂ) (ρ : Matrix κ κ ℂ) (a b : κ) :
    (Matrix.diagonal M * (Matrix.diagonal M * ρ - ρ * Matrix.diagonal M) - (Matrix.diagonal M * ρ - ρ * Matrix.diagonal M) * Matrix.diagonal M) a b
      = (M a - M b) ^ 2 * ρ a b := by
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- **The coherence never comes back.** -/
theorem loss_nonneg {rate r : ℝ} (h : 0 ≤ rate) (hr : 0 < r) (m : ι → ℝ) (x y : ι → Space) : 0 ≤ loss rate r m x y :=
  mul_nonneg (by positivity) (integral_nonneg fun z => sq_nonneg _)

lemma integral_mass {r : ℝ} (hr : 0 < r) (m : ι → ℝ) (x y : ι → Space) :
    Integrable (fun z => mass r m x z * mass r m y z) ∧
    ∫ z, mass r m x z * mass r m y z = (√π * r) ^ 3 * ∑ n, ∑ k, m n * m k * exp (-(‖x n - y k‖ ^ 2 / (4 * r ^ 2))) := by
  have h : ∀ z, mass r m x z * mass r m y z = ∑ n, ∑ k, m n * m k * (blur r (x n) z * blur r (y k) z) := by
    intro z
    rw [mass, mass, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
  have hi : ∀ n k, Integrable fun z => m n * m k * (blur r (x n) z * blur r (y k) z) := fun n k => (integrable_blur hr _ _).const_mul _
  simp only [h]
  refine ⟨integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun k _ => hi n k, ?_⟩
  rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun k _ => hi n k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_finsetSum _ fun k _ => hi n k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_blur hr]
  ring

/-- **The loss of any body**, as a sum over its pairs. -/
theorem loss_shifted (rate : ℝ) {r : ℝ} (hr : 0 < r) (m : ι → ℝ) (x : ι → Space) (D : Space) :
    loss rate r m x (fun n => x n + D)
      = rate * ∑ n, ∑ k, m n * m k * (exp (-(‖x n - x k‖ ^ 2 / (4 * r ^ 2))) - exp (-(‖x n - x k - D‖ ^ 2 / (4 * r ^ 2)))) := by
  obtain ⟨i1, e1⟩ := integral_mass hr m x x
  obtain ⟨i2, e2⟩ := integral_mass hr m (fun n => x n + D) (fun n => x n + D)
  obtain ⟨i3, e3⟩ := integral_mass hr m x (fun n => x n + D)
  have h : ∀ z, (mass r m x z - mass r m (fun n => x n + D) z) ^ 2 = mass r m x z * mass r m x z
      + mass r m (fun n => x n + D) z * mass r m (fun n => x n + D) z - 2 * (mass r m x z * mass r m (fun n => x n + D) z) := fun z => by ring
  rw [loss]
  simp only [h]
  have e0 := integral_sub (i1.add i2) (i3.const_mul 2)
  simp only [Pi.add_apply] at e0
  rw [e0, integral_add i1 i2, integral_const_mul, e1, e2, e3]
  have s1 : ∀ n k, x n + D - (x k + D) = x n - x k := fun n k => add_sub_add_right_eq_sub _ _ _
  have s2 : ∀ n k, x n - (x k + D) = x n - x k - D := fun n k => (sub_sub _ _ _).symm
  simp only [s1, s2, mul_sub, Finset.sum_sub_distrib]
  have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp
  ring

/-- **The loss of a point**: `λ m² (1 - e^{-Δ²/4r²})`. -/
theorem loss_point (rate : ℝ) {r : ℝ} (hr : 0 < r) (m : ℝ) (x D : Space) :
    loss rate r (fun _ : Unit => m) (fun _ => x) (fun _ => x + D) = rate * (m ^ 2 * (1 - exp (-(‖D‖ ^ 2 / (4 * r ^ 2))))) := by
  rw [loss_shifted rate hr]
  simp
  ring_nf
  simp

/-- **Spread out, a mass is never lost faster than as a point**, whatever its shape. So `share` never exceeds `1 - e^{-Δ²/4r²}`. -/
theorem loss_le_point {rate r : ℝ} (h : 0 ≤ rate) (hr : 0 < r) {m : ι → ℝ} (hm : ∀ n, 0 ≤ m n) (x : ι → Space) (D : Space) :
    loss rate r m x (fun n => x n + D) ≤ rate * ((∑ n, m n) ^ 2 * (1 - exp (-(‖D‖ ^ 2 / (4 * r ^ 2))))) := by
  rw [loss_shifted rate hr]
  refine mul_le_mul_of_nonneg_left ?_ h
  set g : Space → ℝ := fun s => exp (-(‖s‖ ^ 2 / (4 * r ^ 2))) with hg
  set S := ∑ n, ∑ k, m n * m k * (g (x n - x k) - g (x n - x k - D)) with hS
  change S ≤ _
  -- the pairs (n, k) and (k, n) together
  have swap : S = ∑ n, ∑ k, m n * m k * (g (x n - x k) - g (x n - x k + D)) := by
    rw [hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
    have e1 : g (x k - x n) = g (x n - x k) := by simp only [hg]; rw [norm_sub_rev]
    have e2 : g (x k - x n - D) = g (x n - x k + D) := by
      have : x k - x n - D = -(x n - x k + D) := by abel
      simp only [hg]; rw [this, norm_neg]
    rw [e1, e2]; ring
  have pair : ∀ s, 2 * g s - g (s - D) - g (s + D) ≤ 2 * (1 - g D) := by
    intro s
    have hr2 : 0 < 4 * r ^ 2 := by positivity
    have e : ‖s - D‖ ^ 2 + ‖s + D‖ ^ 2 = 2 * ‖s‖ ^ 2 + 2 * ‖D‖ ^ 2 := by
      have := parallelogram_law_with_norm ℝ s D
      nlinarith [this]
    have hs : g s ≤ 1 := exp_le_one_iff.mpr (by simp only [neg_nonpos]; positivity)
    have hD : g D ≤ 1 := exp_le_one_iff.mpr (by simp only [neg_nonpos]; positivity)
    have hs0 : 0 < g s := exp_pos _
    -- two numbers add up to at least twice the root of their product
    have hp : g (s - D) * g (s + D) = (g s * g D) ^ 2 := by
      simp only [hg]
      rw [← exp_add, ← exp_add, ← exp_nat_mul]
      congr 1
      field_simp
      push_cast
      linear_combination (-1 : ℝ) * e
    have ha : 2 * (g s * g D) ≤ g (s - D) + g (s + D) := by
      have h1 : 0 < g (s - D) := exp_pos _
      have h2 : 0 < g (s + D) := exp_pos _
      have h3 : 0 < g D := exp_pos _
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      nlinarith [sq_nonneg (g (s - D) - g (s + D))]
    nlinarith
  have two : 2 * S ≤ 2 * ((∑ n, m n) ^ 2 * (1 - g D)) := by
    calc 2 * S = S + S := by ring
      _ = ∑ n, ∑ k, m n * m k * (2 * g (x n - x k) - g (x n - x k - D) - g (x n - x k + D)) := by
        nth_rewrite 2 [swap]
        rw [hS, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ n, ∑ k, m n * m k * (2 * (1 - g D)) :=
        Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (pair _) (mul_nonneg (hm n) (hm k))
      _ = _ := by
        rw [sq, Finset.sum_mul_sum]
        simp only [← Finset.sum_mul]
        ring
  linarith

end body

/-- **The mean over all directions of `e^{-(s - D)²/4}`**, with `c` the cosine between the two: the bracket in `other` of `share`, in units of `r`. -/
theorem directions {s d : ℝ} (hs : s ≠ 0) (hd : d ≠ 0) :
    1 / 2 * ∫ c in (-1 : ℝ)..1, exp (-((s ^ 2 + d ^ 2 - 2 * s * d * c) / 4))
      = (exp (-((s - d) ^ 2 / 4)) - exp (-((s + d) ^ 2 / 4))) / (s * d) := by
  have h : ∀ c ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun c => 2 / (s * d) * exp (-((s ^ 2 + d ^ 2 - 2 * s * d * c) / 4)))
      (exp (-((s ^ 2 + d ^ 2 - 2 * s * d * c) / 4))) c := by
    intro c _
    have e : HasDerivAt (fun c => -((s ^ 2 + d ^ 2 - 2 * s * d * c) / 4)) (s * d / 2) c := by
      have := (((hasDerivAt_id c).const_mul (2 * s * d)).const_sub (s ^ 2 + d ^ 2)).div_const 4 |>.neg
      refine this.congr_deriv ?_
      ring
    refine (e.exp.const_mul (2 / (s * d))).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e1 : (s ^ 2 + d ^ 2 - 2 * s * d * 1) = (s - d) ^ 2 := by ring
  have e2 : (s ^ 2 + d ^ 2 - 2 * s * d * -1) = (s + d) ^ 2 := by ring
  rw [e1, e2]
  ring

/-- The same as `share` writes it for paths close together: no difference of two numbers that are nearly equal. -/
theorem directions_close {s d : ℝ} (hs : s ≠ 0) (hd : d ≠ 0) :
    exp (-(s ^ 2 / 4)) - (exp (-((s - d) ^ 2 / 4)) - exp (-((s + d) ^ 2 / 4))) / (s * d)
      = -(exp (-(s ^ 2 / 4)) * (exp (-(d ^ 2 / 4)) * (sinh (s * d / 2) / (s * d / 2)) - 1)) := by
  have e1 : exp (-((s - d) ^ 2 / 4)) = exp (-(s ^ 2 / 4)) * exp (-(d ^ 2 / 4)) * exp (s * d / 2) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have e2 : exp (-((s + d) ^ 2 / 4)) = exp (-(s ^ 2 / 4)) * exp (-(d ^ 2 / 4)) * exp (-(s * d / 2)) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [e1, e2, sinh_eq]
  field_simp
  ring

/-- `erf x`. -/
noncomputable def erf (x : ℝ) : ℝ := 2 / √π * ∫ t in (0 : ℝ)..x, exp (-t ^ 2)

/-- How far apart the paths are at the time `t` of a flight of length `T`: evenly up to `Δ` and back. -/
noncomputable def apart (Δ T t : ℝ) : ℝ := if t ≤ T / 2 then Δ * (2 * t / T) else Δ * (2 * (T - t) / T)

/-- **The mean over the flight** for a point: `meanShare`. -/
theorem flight_mean {Δ T r : ℝ} (hΔ : 0 < Δ) (hT : 0 < T) (hr : 0 < r) :
    1 / T * ∫ t in (0 : ℝ)..T, (1 - exp (-(apart Δ T t ^ 2 / (4 * r ^ 2)))) = 1 - √π / 2 * erf (Δ / (2 * r)) / (Δ / (2 * r)) := by
  set x := Δ / (2 * r) with hx
  have hx0 : 0 < x := by positivity
  have hsq : ∀ u : ℝ, (Δ * u) ^ 2 / (4 * r ^ 2) = (x * u) ^ 2 := fun u => by rw [hx]; field_simp; ring
  let f : ℝ → ℝ := fun u => 1 - exp (-(x * u) ^ 2)
  have cf : Continuous f := by fun_prop
  have h1 : ∫ t in (0 : ℝ)..T / 2, (1 - exp (-(apart Δ T t ^ 2 / (4 * r ^ 2)))) = T / 2 * ∫ u in (0 : ℝ)..1, f u := by
    have : ∫ t in (0 : ℝ)..T / 2, (1 - exp (-(apart Δ T t ^ 2 / (4 * r ^ 2)))) = ∫ t in (0 : ℝ)..T / 2, f (2 / T * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by positivity)] at ht
      simp only [apart, ite_eq_left ht.2, hsq, f]
      congr 4; ring
    rw [this, intervalIntegral.integral_comp_mul_left (fun u => f u) (by positivity : (2 / T) ≠ 0)]
    rw [mul_zero, show 2 / T * (T / 2) = 1 by field_simp, smul_eq_mul]
    congr 1; field_simp
  have h2 : ∫ t in T / 2..T, (1 - exp (-(apart Δ T t ^ 2 / (4 * r ^ 2)))) = T / 2 * ∫ u in (0 : ℝ)..1, f u := by
    have : ∫ t in T / 2..T, (1 - exp (-(apart Δ T t ^ 2 / (4 * r ^ 2)))) = ∫ t in T / 2..T, f (2 - 2 / T * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have e : apart Δ T t = Δ * (2 - 2 / T * t) := by
        unfold apart
        split_ifs with h
        · have : t = T / 2 := le_antisymm h ht.1
          rw [this]; field_simp; ring
        · field_simp
      simp only [e, hsq, f]
    rw [this, intervalIntegral.integral_comp_sub_mul (fun u => f u) (by positivity : (2 / T) ≠ 0)]
    rw [show 2 - 2 / T * T = 0 by field_simp; ring, show 2 - 2 / T * (T / 2) = 1 by field_simp; ring, smul_eq_mul]
    congr 1; field_simp
  have ci : ∀ a b : ℝ, IntervalIntegrable (fun t => 1 - exp (-(apart Δ T t ^ 2 / (4 * r ^ 2)))) volume a b := by
    intro a b
    refine Continuous.intervalIntegrable ?_ _ _
    have : Continuous (apart Δ T) := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht => ?_
      rw [ht]; field_simp; ring
    fun_prop
  have h3 : ∫ u in (0 : ℝ)..1, f u = 1 - (∫ t in (0 : ℝ)..x, exp (-t ^ 2)) / x := by
    simp only [f]
    rw [intervalIntegral.integral_sub (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun t => exp (-t ^ 2)) hx0.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at this
    rw [this]
    simp; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (ci 0 (T / 2)) (ci (T / 2) T), h1, h2, h3, erf]
  have : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp
  ring

end QMKitChecks.Collapse
