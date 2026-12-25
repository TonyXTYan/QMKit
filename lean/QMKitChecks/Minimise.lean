/-
The search for the condensate of `solve1d.condensate`: each turn goes down, and what it ends at solves the Gross–Pitaevskii equation.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-!
# The state of least energy with `g|ψ|²`

* `slope_right`, `bend_right` : `slope` is half the derivative of the energy along the great circle from `ψ` towards `u`, and `bend` its own derivative at the start.
* `kinetic_transform`, `kinetic_positive` : `K` is the same as going there and back with the transform, symmetric, and never below 0.
* `shift_enough`, `gain_positive`, `turn_well_made` : the loop over `shift` ends, and then `gain` is above 0 unless `ψ` solves its equation.
* `goes_down`, `step_exists`, `step_lowers` : the way that is taken goes down, and a step to the first place where `slope` is 0 again lowers the energy.
* `residual_small`, `equation_holds`, `mu_right` : where `gain` is small little is left over in the equation, where nothing is left it is the Gross–Pitaevskii equation with the `mu` that is
  returned, and `mu = energy + interaction`.
* `least_energy` : for `g ≥ 0` a solution that is also the lowest state in its own density has the least energy of all, and for `g > 0` no other density has as little.

Not here: that `hi`, where the halving ends, is the first zero of `slope` and not a later one, so that every step of the code lowers the energy; that the search arrives, and how fast; that what
it arrives at is the lowest state in its own density (with this kinetic energy, unlike with the three-point stencil, the usual proof that the ground state has one sign does not go through);
the start; the stencil that stands in for `K` in the JavaScript track; and the rounding.
-/

open Finset Matrix

namespace QMKitChecks.Minimise

/-! ### The energy -/

section energy
variable {n : ℕ} (dx : ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (g : ℝ)

/-- `dot`: the sum over the grid times `dx`. -/
def dot (a b : Fin n → ℝ) : ℝ := (a ⬝ᵥ b) * dx

/-- A power of one wave times a power of another, as `rho * psi` or `psi ** (4 - j) @ u ** j` in the code. -/
def powers (ψ u : Fin n → ℝ) (j k : ℕ) (i : Fin n) : ℝ := ψ i ^ j * u i ^ k

/-- `q0` to `q4`. -/
def q (ψ u : Fin n → ℝ) (j : ℕ) : ℝ := dot dx (fun i => ψ i ^ (4 - j)) fun i => u i ^ j

/-- The energy that the search makes least: `∫ψ·Hψ + g/2 ∫ψ⁴`, with the lowest value of `V` taken off. `H` is the kinetic energy and `V` less its lowest value. -/
noncomputable def energy (ψ : Fin n → ℝ) : ℝ := dot dx ψ (H *ᵥ ψ) + g / 2 * dot dx (fun i => ψ i ^ 2) fun i => ψ i ^ 2

/-- `mu` in the loop: `a + g·q0`. -/
def mu (ψ : Fin n → ℝ) : ℝ := dot dx ψ (H *ᵥ ψ) + g * dot dx (fun i => ψ i ^ 2) fun i => ψ i ^ 2

/-- `r` as the code first writes it: `Hψ + g|ψ|²ψ − μψ`. -/
def left (ψ : Fin n → ℝ) (i : Fin n) : ℝ := (H *ᵥ ψ) i + g * ψ i ^ 2 * ψ i - mu dx H g ψ * ψ i

/-- The way along the great circle: `ψ cos θ + u sin θ`. -/
noncomputable def circle (ψ u : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ := Real.cos t * ψ i + Real.sin t * u i

/-- `slope(t)`, term by term as in the code. -/
noncomputable def slope (e a slope0 q0 q1 q2 q3 q4 t : ℝ) : ℝ :=
  let c := Real.cos t
  let s := Real.sin t
  (e - a) * c * s + slope0 * (c * c - s * s)
    + g * (q1 * s * s * (1 - 4 * c * c) + c * s * (3 * q2 * (c * c - s * s) - q0 * c * c + q4 * s * s) + q3 * s * s * (3 * c * c - s * s))

variable {dx H g}

lemma dot_comm (a b : Fin n → ℝ) : dot dx a b = dot dx b a := by rw [dot, dot, dotProduct_comm]
lemma dot_add (a b c : Fin n → ℝ) : dot dx a (b + c) = dot dx a b + dot dx a c := by rw [dot, dot, dot, dotProduct_add]; ring
lemma dot_sub (a b c : Fin n → ℝ) : dot dx a (b - c) = dot dx a b - dot dx a c := by rw [dot, dot, dot, dotProduct_sub]; ring
lemma dot_smul (r : ℝ) (a b : Fin n → ℝ) : dot dx a (r • b) = r * dot dx a b := by rw [dot, dot, dotProduct_smul, smul_eq_mul]; ring

lemma dot_symm (hH : Hᵀ = H) (a b : Fin n → ℝ) : dot dx a (H *ᵥ b) = dot dx b (H *ᵥ a) := by
  rw [dot, dot, dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]

lemma dot_self_pos (hdx : 0 < dx) {a : Fin n → ℝ} (ha : a ≠ 0) : 0 < dot dx a a := by
  refine mul_pos ((sum_nonneg fun _ _ => mul_self_nonneg _).lt_of_ne' fun h => ha (dotProduct_self_eq_zero.1 h)) hdx

/-- The code takes the share of `ψ` out of `r` once more. In exact arithmetic there is none: `r` stands square on a `ψ` of the norm 1. -/
theorem left_square {ψ : Fin n → ℝ} (h1 : dot dx ψ ψ = 1) : dot dx ψ (left dx H g ψ) = 0 := by
  have e : left dx H g ψ = H *ᵥ ψ + g • (fun i => ψ i ^ 2 * ψ i) - mu dx H g ψ • ψ := by
    funext i; simp only [left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e2 : dot dx ψ (fun i => ψ i ^ 2 * ψ i) = dot dx (fun i => ψ i ^ 2) fun i => ψ i ^ 2 := by
    rw [dot, dot]; congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, dot_sub, dot_add, dot_smul, dot_smul, h1, e2, mu]; ring

/-- The energy along the circle, written out in the sums that the code forms. -/
lemma energy_circle (hH : Hᵀ = H) (ψ u : Fin n → ℝ) (t : ℝ) : energy dx H g (circle ψ u t)
    = Real.cos t ^ 2 * dot dx ψ (H *ᵥ ψ) + 2 * (Real.cos t * Real.sin t) * dot dx u (H *ᵥ ψ) + Real.sin t ^ 2 * dot dx u (H *ᵥ u)
      + g / 2 * (Real.cos t ^ 4 * q dx ψ u 0 + 4 * (Real.cos t ^ 3 * Real.sin t) * q dx ψ u 1 + 6 * (Real.cos t ^ 2 * Real.sin t ^ 2) * q dx ψ u 2
        + 4 * (Real.cos t * Real.sin t ^ 3) * q dx ψ u 3 + Real.sin t ^ 4 * q dx ψ u 4) := by
  have e : circle ψ u t = Real.cos t • ψ + Real.sin t • u := rfl
  rw [energy]
  congr 1
  · rw [e, mulVec_add, mulVec_smul, mulVec_smul, dot_comm, dot_add, dot_smul, dot_smul, dot_comm _ ψ, dot_comm _ u, dot_add, dot_add, dot_smul, dot_smul, dot_smul, dot_smul,
      dot_symm hH ψ u]; ring
  · congr 1
    simp only [q, dot, dotProduct, circle, sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [Nat.sub_zero, Nat.reduceSub, pow_zero, pow_one]; ring

/-- **`slope` is half the derivative of the energy along the great circle**, with `e = ⟨u|H|u⟩`, `a = ⟨ψ|H|ψ⟩`, `slope0 = ⟨u|r⟩` and the sums `q0` to `q4`, for a direction `u` that stands square
on `ψ`. -/
theorem slope_right (hH : Hᵀ = H) {ψ u : Fin n → ℝ} (hu : dot dx u ψ = 0) (t : ℝ) :
    HasDerivAt (fun t => energy dx H g (circle ψ u t))
      (2 * slope g (dot dx u (H *ᵥ u)) (dot dx ψ (H *ᵥ ψ)) (dot dx u (left dx H g ψ)) (q dx ψ u 0) (q dx ψ u 1) (q dx ψ u 2) (q dx ψ u 3) (q dx ψ u 4) t) t := by
  have s0 : dot dx u (left dx H g ψ) = dot dx u (H *ᵥ ψ) + g * q dx ψ u 1 := by
    have e : left dx H g ψ = H *ᵥ ψ + g • (fun i => ψ i ^ 3) - mu dx H g ψ • ψ := by
      funext i; simp only [left, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e, dot_sub, dot_add, dot_smul, dot_smul, hu, q, dot_comm (fun i => ψ i ^ (4 - 1))]
    simp only [pow_one, Nat.reduceSub]; ring
  simp only [energy_circle hH]
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have d := ((((hc.pow 2).mul_const (dot dx ψ (H *ᵥ ψ))).add (((hc.mul hs).const_mul 2).mul_const (dot dx u (H *ᵥ ψ)))).add ((hs.pow 2).mul_const (dot dx u (H *ᵥ u)))).add
    (((((((hc.pow 4).mul_const (q dx ψ u 0)).add ((((hc.pow 3).mul hs).const_mul 4).mul_const (q dx ψ u 1))).add
      ((((hc.pow 2).mul (hs.pow 2)).const_mul 6).mul_const (q dx ψ u 2))).add (((hc.mul (hs.pow 3)).const_mul 4).mul_const (q dx ψ u 3))).add
        ((hs.pow 4).mul_const (q dx ψ u 4))).const_mul (g / 2))
  refine d.congr_deriv ?_
  rw [s0, slope]
  have h := Real.sin_sq_add_cos_sq t
  simp only [Pi.pow_apply]
  push_cast
  generalize Real.cos t = c at *
  generalize Real.sin t = s at *
  linear_combination (2 * g * q dx ψ u 1 * c ^ 2) * h

/-- `bend` is how fast `slope` grows at the start, so `−slope0 / bend` is where a parabola would have its lowest place. The code first looks at twice that. -/
theorem bend_right (e a slope0 q0 q1 q2 q3 q4 : ℝ) : HasDerivAt (slope g e a slope0 q0 q1 q2 q3 q4) (e - a + g * (3 * q2 - q0)) 0 := by
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  have cc := hc.mul hc
  have ss := hs.mul hs
  have d := ((((hc.const_mul (e - a)).mul hs).add ((cc.sub ss).const_mul slope0))).add
    (((((ss.const_mul q1).mul ((cc.const_mul 4).const_sub 1))).add ((hc.mul hs).mul ((((cc.sub ss).const_mul (3 * q2)).sub (cc.const_mul q0)).add (ss.const_mul q4)))).add
      ((ss.const_mul q3).mul ((cc.const_mul 3).sub ss)) |>.const_mul g)
  refine (d.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  · simp
  · simp only [slope, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring

/-- The circle stays on the sphere of the waves of the norm 1, so `unit` only takes away rounding. -/
theorem circle_unit {ψ u : Fin n → ℝ} (h1 : dot dx ψ ψ = 1) (h2 : dot dx u u = 1) (h0 : dot dx ψ u = 0) (t : ℝ) : dot dx (circle ψ u t) (circle ψ u t) = 1 := by
  have e : circle ψ u t = Real.cos t • ψ + Real.sin t • u := rfl
  rw [e, dot_add, dot_smul, dot_smul, dot_comm _ ψ, dot_comm _ u, dot_add, dot_add, dot_smul, dot_smul, dot_smul, dot_smul, h1, h2, h0, dot_comm u ψ, h0]
  linear_combination Real.sin_sq_add_cos_sq t

/-- **A step lowers the energy** to the first place where `slope` is 0 again. (`hi` in the code is a place where it turns from below 0 to 0 or above; that no other such place lies before
it is not proved.) -/
theorem step_lowers (hH : Hᵀ = H) {ψ u : Fin n → ℝ} (hu : dot dx u ψ = 0) {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ t, 0 < t → t < θ → slope g (dot dx u (H *ᵥ u)) (dot dx ψ (H *ᵥ ψ)) (dot dx u (left dx H g ψ)) (q dx ψ u 0) (q dx ψ u 1) (q dx ψ u 2) (q dx ψ u 3) (q dx ψ u 4) t < 0) :
    energy dx H g (circle ψ u θ) < energy dx H g ψ := by
  have d := fun t => slope_right (g := g) (dx := dx) hH hu t
  have m : StrictAntiOn (fun t => energy dx H g (circle ψ u t)) (Set.Icc 0 θ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 θ) (fun t _ => (d t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(d t).deriv]; linarith [h t ht.1 ht.2]
  have := m (Set.left_mem_Icc.2 hθ.le) (Set.right_mem_Icc.2 hθ.le) hθ
  have e : circle ψ u 0 = ψ := by funext i; simp [circle]
  simpa only [e] using this

/-- **There always is such a step**: with `slope0 < 0` the energy falls at first. And where `slope` is below 0 at `lo` and not at `hi`, halving closes in on a place where it is 0. -/
theorem step_exists (e a slope0 q0 q1 q2 q3 q4 : ℝ) (h : slope0 < 0) : (∃ θ > 0, ∀ t, 0 < t → t < θ → slope g e a slope0 q0 q1 q2 q3 q4 t < 0) ∧
    ∀ lo hi, lo ≤ hi → slope g e a slope0 q0 q1 q2 q3 q4 lo < 0 → 0 ≤ slope g e a slope0 q0 q1 q2 q3 q4 hi → ∃ t ∈ Set.Icc lo hi, slope g e a slope0 q0 q1 q2 q3 q4 t = 0 := by
  have c : Continuous (slope g e a slope0 q0 q1 q2 q3 q4) := by unfold slope; fun_prop
  constructor
  · have h0 : slope g e a slope0 q0 q1 q2 q3 q4 0 < 0 := by simpa [slope] using h
    obtain ⟨θ, hθ, hb⟩ := Metric.eventually_nhds_iff.1 (c.continuousAt.eventually_lt continuousAt_const h0)
    exact ⟨θ, hθ, fun t h1 h2 => hb (by rw [Real.dist_eq, sub_zero, abs_of_pos h1]; exact h2)⟩
  · intro lo hi hle hlo hhi
    exact intermediate_value_Icc hle c.continuousOn ⟨hlo.le, hhi⟩

/-! ### The direction -/

/-- `z` in the code: `M⁻¹r` less so much of `y = M⁻¹ψ` that it stands square on `ψ`. The code then takes out the share of `ψ` once more, which in exact arithmetic is 0. -/
noncomputable def lead (dx : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (ψ r : Fin n → ℝ) : Fin n → ℝ := M⁻¹ *ᵥ r - (dot dx ψ (M⁻¹ *ᵥ r) / dot dx ψ (M⁻¹ *ᵥ ψ)) • (M⁻¹ *ᵥ ψ)

/-- `np.linalg.cholesky` goes through: `M` is symmetric and positive. -/
def Positive (M : Matrix (Fin n) (Fin n) ℝ) : Prop := Mᵀ = M ∧ ∀ x, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x

lemma Positive.unit {M : Matrix (Fin n) (Fin n) ℝ} (h : Positive M) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hv0⟩ := exists_mulVec_eq_zero_iff.2 h0
  have := h.2 v hv
  rw [hv0, dotProduct_zero] at this
  exact lt_irrefl _ this

lemma Positive.solve {M : Matrix (Fin n) (Fin n) ℝ} (h : Positive M) (x : Fin n → ℝ) : M *ᵥ (M⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv _ h.unit, one_mulVec]

variable {M : Matrix (Fin n) (Fin n) ℝ}

/-- `ψ·y` is above 0, so the code never divides by 0 there. -/
lemma lead_denominator (hdx : 0 < dx) (hM : Positive M) {ψ : Fin n → ℝ} (h1 : dot dx ψ ψ = 1) : 0 < dot dx ψ (M⁻¹ *ᵥ ψ) := by
  have h0 : M⁻¹ *ᵥ ψ ≠ 0 := fun h => by
    have := hM.solve ψ
    rw [h, mulVec_zero] at this
    rw [← this, dot, dotProduct_zero, zero_mul] at h1; exact zero_ne_one h1
  have := hM.2 _ h0
  rw [hM.solve, dotProduct_comm] at this
  exact mul_pos this hdx

/-- `z` stands square on `ψ`, and `M z` is `r` and some of `ψ`. -/
lemma lead_square (hdx : 0 < dx) (hM : Positive M) {ψ r : Fin n → ℝ} (h1 : dot dx ψ ψ = 1) :
    dot dx ψ (lead dx M ψ r) = 0 ∧ M *ᵥ lead dx M ψ r = r - (dot dx ψ (M⁻¹ *ᵥ r) / dot dx ψ (M⁻¹ *ᵥ ψ)) • ψ := by
  constructor
  · rw [lead, dot_sub, dot_smul, div_mul_cancel₀ _ (lead_denominator hdx hM h1).ne', sub_self]
  · rw [lead, mulVec_sub, mulVec_smul, hM.solve, hM.solve]

/-- `gain = ⟨r|z⟩` is `⟨z|M|z⟩`. -/
lemma gain_eq (hdx : 0 < dx) (hM : Positive M) {ψ r : Fin n → ℝ} (h1 : dot dx ψ ψ = 1) : dot dx r (lead dx M ψ r) = dot dx (lead dx M ψ r) (M *ᵥ lead dx M ψ r) := by
  obtain ⟨a, b⟩ := lead_square hdx hM (r := r) h1
  rw [b, dot_sub, dot_smul, dot_comm _ ψ, a, mul_zero, sub_zero, dot_comm]

/-- **`gain` is above 0 as long as anything is left over in the equation.** -/
theorem gain_positive (hdx : 0 < dx) (hM : Positive M) {ψ r : Fin n → ℝ} (h1 : dot dx ψ ψ = 1) (hr : dot dx ψ r = 0) (h0 : r ≠ 0) : 0 < dot dx r (lead dx M ψ r) := by
  rw [gain_eq hdx hM h1]
  refine mul_pos (hM.2 _ fun hz => h0 ?_) hdx
  have b := (lead_square hdx hM (r := r) h1).2
  rw [hz, mulVec_zero, eq_comm, sub_eq_zero] at b
  have c := hr
  rw [b, dot_smul, h1, mul_one] at c
  rw [b, c, zero_smul]

/-- **The way that is taken goes down.** `d` is `−z` with a share of the last way, square on `ψ`, unless that would not go down; then it is `−z` alone. -/
theorem goes_down {r z d : Fin n → ℝ} (hg : 0 < dot dx r z) : dot dx (if 0 ≤ dot dx d r then -z else d) r < 0 := by
  split_ifs with h
  · rw [dot, neg_dotProduct, dotProduct_comm]
    have : 0 < r ⬝ᵥ z * dx := hg
    linarith
  · exact not_le.1 h

/-- **Where the search ends the equation nearly holds.** What is left over in it, squared, is no more than `gain` times the largest value `Λ` of `M`. -/
theorem residual_small (hdx : 0 < dx) (hM : Positive M) {ψ r : Fin n → ℝ} (h1 : dot dx ψ ψ = 1) (hr : dot dx ψ r = 0) {Λ : ℝ} (hΛ : ∀ x, dot dx x (M *ᵥ x) ≤ Λ * dot dx x x) :
    dot dx r r ≤ Λ * dot dx r (lead dx M ψ r) := by
  set z := lead dx M ψ r with hz
  obtain ⟨-, b⟩ := lead_square hdx hM (r := r) h1
  have e1 : dot dx r r = dot dx r (M *ᵥ z) := by rw [b, dot_sub, dot_smul, dot_comm r ψ, hr, mul_zero, sub_zero]
  have pos : ∀ x, 0 ≤ dot dx x (M *ᵥ x) := fun x => by
    by_cases hx : x = 0
    · rw [hx, mulVec_zero, dot, dotProduct_zero, zero_mul]
    · exact (mul_pos (hM.2 x hx) hdx).le
  by_cases h0 : r = 0
  · have : dot dx r r = 0 ∧ dot dx r z = 0 := by rw [h0]; simp [dot]
    rw [this.1, this.2, mul_zero]
  have R : 0 < dot dx r r := dot_self_pos hdx h0
  -- Cauchy and Schwarz with `M`, from the wave `r − (r·r / z·Mz) z`
  have G := gain_positive hdx hM h1 hr h0
  have g0 := gain_eq hdx hM (r := r) h1
  rw [← hz] at G g0
  set t := dot dx r r / dot dx r z with ht
  have c := pos (r - t • z)
  rw [mulVec_sub, mulVec_smul, dot_sub, dot_smul, dot_comm _ (M *ᵥ r), dot_comm _ (M *ᵥ z), dot_sub, dot_smul, dot_sub, dot_smul, dot_comm _ r, dot_comm _ z, dot_comm _ r, dot_comm _ z,
    dot_symm hM.1 z r, ← e1, ← g0] at c
  have t1 : t * dot dx r z = dot dx r r := div_mul_cancel₀ _ G.ne'
  have l := hΛ r
  have k : dot dx r r * t ≤ dot dx r r * Λ := by nlinarith
  have := le_of_mul_le_mul_left k R
  rw [← t1]; exact mul_le_mul_of_nonneg_right this G.le

/-- **The loop over `shift` ends**: `M` is the kinetic energy, which is never below 0, a potential and `shift` on the diagonal, and four times as much each time is soon enough. -/
theorem shift_enough {K : Matrix (Fin n) (Fin n) ℝ} (hK : Kᵀ = K) (hK0 : ∀ x, 0 ≤ x ⬝ᵥ K *ᵥ x) (v : Fin n → ℝ) {shift : ℝ} (hs : 0 < shift) :
    ∃ k : ℕ, ∀ l ≥ k, Positive (K + diagonal fun i => v i + shift * 4 ^ l) := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ i, -v i ≤ b := ⟨∑ i, |v i|, fun i => (neg_le_abs _).trans (single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (mem_univ i))⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b / shift) (show (1 : ℝ) < 4 by norm_num)
  refine ⟨k, fun l hl => ⟨by rw [transpose_add, hK, diagonal_transpose], fun x hx => ?_⟩⟩
  have big : ∀ i, 0 < v i + shift * 4 ^ l := fun i => by
    have h1 : b / shift < 4 ^ l := hk.trans_le (pow_le_pow_right₀ (by norm_num) hl)
    rw [div_lt_iff₀ hs] at h1
    linarith [hb i]
  rw [add_mulVec, dotProduct_add]
  refine add_pos_of_nonneg_of_pos (hK0 x) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have e : x ⬝ᵥ (diagonal fun i => v i + shift * 4 ^ l) *ᵥ x = ∑ i, (v i + shift * 4 ^ l) * x i ^ 2 := by
    rw [dotProduct]; exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  rw [e]
  have hi' : x i ≠ 0 := hi
  exact sum_pos' (fun i _ => mul_nonneg (big i).le (sq_nonneg _)) ⟨i, mem_univ i, mul_pos (big i) (by positivity)⟩

/-! ### What comes out -/

/-- **With nothing left over the Gross–Pitaevskii equation holds**, with the `mu` of the loop and `V` less its lowest value `low`; put back, `low` goes into both sides. -/
theorem equation_holds {K : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → ℝ} {low : ℝ} {ψ : Fin n → ℝ} (h : left dx (K + diagonal fun i => V i - low) g ψ = 0) (i : Fin n) :
    (K *ᵥ ψ) i + V i * ψ i + g * ψ i ^ 3 = (mu dx (K + diagonal fun i => V i - low) g ψ + low) * ψ i := by
  have := congrFun h i
  simp only [left, add_mulVec, Pi.add_apply, mulVec_diagonal, Pi.zero_apply] at this
  linear_combination this

/-- **What is returned as `mu`**, `kinetic + potential + 2·interaction`, is that number, and it is the energy and once more the interaction. -/
theorem mu_right {K : Matrix (Fin n) (Fin n) ℝ} {V : Fin n → ℝ} {low : ℝ} {ψ : Fin n → ℝ} (h1 : dot dx ψ ψ = 1) :
    let kinetic := dot dx ψ (K *ᵥ ψ)
    let potential := dot dx V fun i => ψ i ^ 2
    let interaction := g / 2 * dot dx (fun i => ψ i ^ 2) fun i => ψ i ^ 2
    kinetic + potential + 2 * interaction = mu dx (K + diagonal fun i => V i - low) g ψ + low ∧
      kinetic + potential + interaction = energy dx (K + diagonal fun i => V i - low) g ψ + low := by
  intro kinetic potential interaction
  have e : dot dx ψ ((K + diagonal fun i => V i - low) *ᵥ ψ) = kinetic + potential - low := by
    have a : dot dx ψ ((diagonal fun i => V i - low) *ᵥ ψ) = potential - low * dot dx ψ ψ := by
      simp only [potential, dot, dotProduct, mulVec_diagonal, sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [add_mulVec, dot_add, a, h1, mul_one]; ring
  constructor
  · rw [mu, e]; simp only [interaction]; ring
  · rw [energy, e]; ring

/-- **When it is the state of least energy.** For `g ≥ 0`, if `ψ` is not only a solution but no wave has less than `mu` with the density `|ψ|²` held fixed, no state at all has less energy. For
`g > 0` any other with the same energy has the same density, so there is one lowest state up to signs. -/
theorem least_energy (hg : 0 ≤ g) (hdx : 0 < dx) {ψ : Fin n → ℝ} (low : ∀ x, mu dx H g ψ * dot dx x x ≤ dot dx x (H *ᵥ x) + g * dot dx (fun i => ψ i ^ 2) fun i => x i ^ 2)
    {φ : Fin n → ℝ} (h2 : dot dx φ φ = 1) : energy dx H g ψ ≤ energy dx H g φ ∧ (0 < g → energy dx H g φ = energy dx H g ψ → ∀ i, φ i ^ 2 = ψ i ^ 2) := by
  have e : energy dx H g φ - energy dx H g ψ = (dot dx φ (H *ᵥ φ) + g * dot dx (fun i => ψ i ^ 2) (fun i => φ i ^ 2) - mu dx H g ψ * dot dx φ φ)
      + g / 2 * dot dx (fun i => φ i ^ 2 - ψ i ^ 2) fun i => φ i ^ 2 - ψ i ^ 2 := by
    have a : dot dx (fun i => φ i ^ 2 - ψ i ^ 2) (fun i => φ i ^ 2 - ψ i ^ 2)
        = dot dx (fun i => φ i ^ 2) (fun i => φ i ^ 2) - 2 * dot dx (fun i => ψ i ^ 2) (fun i => φ i ^ 2) + dot dx (fun i => ψ i ^ 2) fun i => ψ i ^ 2 := by
      simp only [dot, dotProduct, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [a, h2, energy, energy, mu]; ring
  have p : 0 ≤ dot dx (fun i => φ i ^ 2 - ψ i ^ 2) fun i => φ i ^ 2 - ψ i ^ 2 := mul_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) hdx.le
  have l := low φ
  constructor
  · have := mul_nonneg (div_nonneg hg (by norm_num : (0 : ℝ) ≤ 2)) p
    linarith
  · intro hg' he i
    have z : dot dx (fun i => φ i ^ 2 - ψ i ^ 2) (fun i => φ i ^ 2 - ψ i ^ 2) = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) p
      have := mul_pos (half_pos hg') h
      linarith
    have := congrFun (dotProduct_self_eq_zero.1 ((mul_eq_zero.1 z).resolve_right hdx.ne')) i
    simpa [sub_eq_zero] using this

end energy

/-! ### The kinetic energy -/

section kinetic
open Real
variable (n : ℕ) (cost : ℕ → ℝ)

/-- How often `irfft` counts the wave `k`: once for the even one and, with an even number of points, for the one that alternates, and twice for the others, which stand for `−k` too. -/
noncomputable def often (k : ℕ) : ℝ := if k = 0 ∨ 2 * k = n then 1 else 2

/-- `np.fft.irfft(cost, n)[(i − j) % n]`: `K` in the code. -/
noncomputable def kinetic : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (∑ k ∈ range (n / 2 + 1), often n k * cost k * cos (2 * π * k * (((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) % (n : ℤ) : ℤ) : ℝ) / n)) / n

/-- `np.fft.rfft(f)`. -/
noncomputable def rfft (f : Fin n → ℝ) (k : ℕ) : ℂ := ∑ j, f j * Complex.exp (-(2 * π * k * (j : ℕ) / n : ℝ) * Complex.I)

/-- `np.fft.irfft(F, n)`. -/
noncomputable def irfft (F : ℕ → ℂ) (i : Fin n) : ℝ := (∑ k ∈ range (n / 2 + 1), often n k * (F k * Complex.exp ((2 * π * k * (i : ℕ) / n : ℝ) * Complex.I)).re) / n

variable {n cost}

lemma cos_apart (k : ℕ) (i j : Fin n) : cos (2 * π * k * (((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) % (n : ℤ) : ℤ) : ℝ) / n)
    = cos (2 * π * k * (i : ℕ) / n - 2 * π * k * (j : ℕ) / n) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := i.2; omega)
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) % (n : ℤ) = ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) - n * z := ⟨_, Int.emod_def _ _⟩
  have e : 2 * π * k * ((i : ℕ) - (j : ℕ) - n * (z : ℝ)) / n = 2 * π * k * (i : ℕ) / n - 2 * π * k * (j : ℕ) / n - (((k : ℤ) * z : ℤ) : ℝ) * (2 * π) := by
    push_cast; field_simp
  rw [hz]
  push_cast
  rw [e, cos_sub_int_mul_two_pi]

lemma kinetic_eq (i j : Fin n) : kinetic n cost i j = (∑ k ∈ range (n / 2 + 1), often n k * cost k * cos (2 * π * k * (i : ℕ) / n - 2 * π * k * (j : ℕ) / n)) / n := by
  simp only [kinetic, cos_apart]

/-- **`K` is symmetric and its energy is never below 0**, as `shift_enough` needs, for any `cost` that is not. -/
theorem kinetic_positive (hc : ∀ k, 0 ≤ cost k) : (kinetic n cost)ᵀ = kinetic n cost ∧ ∀ x, 0 ≤ x ⬝ᵥ kinetic n cost *ᵥ x := by
  constructor
  · ext i j
    rw [transpose_apply, kinetic_eq, kinetic_eq]
    refine congrArg (· / (n : ℝ)) (sum_congr rfl fun k _ => ?_)
    rw [← cos_neg, neg_sub]
  · intro x
    have t : ∀ i j : Fin n, x i * (kinetic n cost i j * x j) = ∑ k ∈ range (n / 2 + 1), often n k * cost k * (x i * cos (2 * π * k * (i : ℕ) / n) * (x j * cos (2 * π * k * (j : ℕ) / n))
        + x i * sin (2 * π * k * (i : ℕ) / n) * (x j * sin (2 * π * k * (j : ℕ) / n))) / n := fun i j => by
      rw [kinetic_eq, div_eq_mul_inv, sum_mul, sum_mul, mul_sum]
      exact sum_congr rfl fun k _ => by rw [cos_sub]; ring
    have u : ∀ k, ∑ i : Fin n, ∑ j : Fin n, often n k * cost k * (x i * cos (2 * π * k * (i : ℕ) / n) * (x j * cos (2 * π * k * (j : ℕ) / n))
        + x i * sin (2 * π * k * (i : ℕ) / n) * (x j * sin (2 * π * k * (j : ℕ) / n))) / n
        = often n k * cost k * ((∑ i : Fin n, x i * cos (2 * π * k * (i : ℕ) / n)) ^ 2 + (∑ i : Fin n, x i * sin (2 * π * k * (i : ℕ) / n)) ^ 2) * (n : ℝ)⁻¹ := fun k => by
      rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, mul_sum, sum_mul]
      exact sum_congr rfl fun j _ => by rw [div_eq_mul_inv]
    have e : x ⬝ᵥ kinetic n cost *ᵥ x = ∑ k ∈ range (n / 2 + 1), often n k * cost k * ((∑ i : Fin n, x i * cos (2 * π * k * (i : ℕ) / n)) ^ 2
        + (∑ i : Fin n, x i * sin (2 * π * k * (i : ℕ) / n)) ^ 2) * (n : ℝ)⁻¹ := by
      rw [dotProduct]
      simp only [mulVec, dotProduct, mul_sum, t]
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      exact sum_congr rfl fun k _ => u k
    rw [e]
    refine sum_nonneg fun k _ => mul_nonneg (mul_nonneg (mul_nonneg ?_ (hc k)) (by positivity)) (by positivity)
    rw [often]; split_ifs <;> norm_num

/-- **The two ways in which the code takes the kinetic energy are one**: there and back with the transform in `H`, and the matrix `K` in `M`. -/
theorem kinetic_transform (f : Fin n → ℝ) : irfft n (fun k => rfft n f k * cost k) = kinetic n cost *ᵥ f := by
  funext i
  have e : ∀ k, ((rfft n f k * cost k * Complex.exp ((2 * π * k * (i : ℕ) / n : ℝ) * Complex.I)).re)
      = ∑ j : Fin n, cost k * cos (2 * π * k * (i : ℕ) / n - 2 * π * k * (j : ℕ) / n) * f j := fun k => by
    rw [rfft, sum_mul, sum_mul, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    have h : (f j * Complex.exp (-(2 * π * k * (j : ℕ) / n : ℝ) * Complex.I) * cost k * Complex.exp ((2 * π * k * (i : ℕ) / n : ℝ) * Complex.I) : ℂ)
        = ((f j * cost k : ℝ) : ℂ) * Complex.exp (((2 * π * k * (i : ℕ) / n - 2 * π * k * (j : ℕ) / n : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_sub, sub_mul, sub_eq_add_neg, Complex.exp_add, Complex.ofReal_mul, neg_mul]; ring
    rw [h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
  rw [irfft, mulVec, dotProduct]
  simp only [e, kinetic_eq]
  have t : ∀ j : Fin n, (∑ k ∈ range (n / 2 + 1), often n k * cost k * cos (2 * π * k * (i : ℕ) / n - 2 * π * k * (j : ℕ) / n)) / n * f j
      = ∑ k ∈ range (n / 2 + 1), often n k * (cost k * cos (2 * π * k * (i : ℕ) / n - 2 * π * k * (j : ℕ) / n) * f j) * (n : ℝ)⁻¹ := fun j => by
    rw [div_eq_mul_inv, sum_mul, sum_mul]; exact sum_congr rfl fun k _ => by ring
  rw [sum_congr rfl fun j _ => t j, sum_comm, div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun k _ => by rw [mul_sum, sum_mul]

/-- `cost` in the code: `ħ²k²/2m` with `k = 2π·j/(n·dx)`. -/
noncomputable def costs (n : ℕ) (dx m ħ : ℝ) (j : ℕ) : ℝ := ħ * ħ * (2 * π * (j / (n * dx))) * (2 * π * (j / (n * dx))) / (2 * m)

lemma costs_nonneg {dx m ħ : ℝ} (hm : 0 < m) (j : ℕ) : 0 ≤ costs n dx m ħ j := by
  rw [costs, show ħ * ħ * (2 * π * (j / (n * dx))) * (2 * π * (j / (n * dx))) = (ħ * (2 * π * (j / (n * dx)))) ^ 2 by ring]; positivity

/-- **In the code every turn is well made**: whatever the wave `ψ` of the norm 1, some `shift` makes `M` positive, and then `gain` is above 0 unless `ψ` solves its equation. `c` is `3g` for `g > 0`
and `g` for the rest. -/
theorem turn_well_made {dx m ħ g c μ shift : ℝ} (hdx : 0 < dx) (hm : 0 < m) (hs : 0 < shift) {W ψ : Fin n → ℝ} (h1 : dot dx ψ ψ = 1) :
    ∃ k : ℕ, let M := kinetic n (costs n dx m ħ) + diagonal fun i => (W i + c * ψ i ^ 2 - μ) + shift * 4 ^ k
      Positive M ∧ (left dx (kinetic n (costs n dx m ħ) + diagonal W) g ψ ≠ 0 →
        0 < dot dx (left dx (kinetic n (costs n dx m ħ) + diagonal W) g ψ) (lead dx M ψ (left dx (kinetic n (costs n dx m ħ) + diagonal W) g ψ))) := by
  obtain ⟨sym, pos⟩ := kinetic_positive (n := n) (costs_nonneg (dx := dx) (ħ := ħ) hm)
  obtain ⟨k, hk⟩ := shift_enough sym pos (fun i => W i + c * ψ i ^ 2 - μ) hs
  exact ⟨k, hk k le_rfl, fun h => gain_positive hdx (hk k le_rfl) h1 (left_square h1) h⟩

end kinetic

end QMKitChecks.Minimise
