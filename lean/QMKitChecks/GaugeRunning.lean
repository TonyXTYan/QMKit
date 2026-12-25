/-
`beta`, `run` and `crossing` in `js/gauge.js`: where −11/3, 2/3 and 1/3 come from, that 1/α runs straight, where a coupling becomes infinite, and when three of them meet.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Couplings that run, to one loop

**What is assumed.** A massless particle of charge 1 and helicity `h` in a magnetic field `B` has the energies `E² = p² + B(2k + 1 − 2h)`, so with `g = 2` for every spin. Its share of the energy of
empty space is `(−1)^{2h} ∫ dτ/τ³ (x/sinh x) e^{2hx}` with `x = Bτ`, up to a common factor. The part that goes as `B²` depends on the cutoff as `ln μ`, and that is what changes the charge. Everything
that is at one loop here comes from this picture (Nielsen 1981), not from diagrams.

* `share` : the part with `x²` is `2h² − 1/6`.
* `boson`, `weyl`, `scalar` : with the signs for bosons and fermions, a gauge boson gives −11/3, a Weyl fermion 2/3 and a complex scalar 1/3, for charges with `Σ q² = 1`.
* `straight` : **whatever solves `dg/d ln μ = b g³/16π²`** has a `1/α = 4π/g²` that changes by `−b/2π` for each unit of `ln μ`, up or down.
* `solves` : and there is such a solution, as long as that number is above 0.
* `pole` : for `b > 0` no solution gets as far as `2π/(b α)` units up, where `1/α` would be 0.
* `mixed_iff` : for any number of U(1)s, the matrix `G = g gᵀ` obeys `dG/dl = G B G` exactly if its inverse changes by `−B`. So the straight lines of `run`, `mixing` included, are right.
* `mixed_pole`, `squares` : that matrix stays positive up to one place, their common pole, which comes no later than a 0 on its diagonal.
* `meet_iff` : three lines meet exactly if `(a₂ − a₃)(b₁ − b₂) = (a₁ − a₂)(b₂ − b₃)`.
* `whole_multiplets` : fields that add the same to all three coefficients, as whole multiplets of SU(5) do, move neither the test nor the scale where they meet, only the coupling there.
* `weak_angle` : where the couplings meet with the scale 3/5 for hypercharge, `sin²θ = 3/8`.
-/

namespace QMKitChecks.GaugeRunning

open Filter Topology Real Asymptotics

/-! ## One loop -/

private theorem sinh_rest : (fun x : ℝ => sinh x - (x + x ^ 3 / 6)) =o[𝓝 0] fun x => x ^ 3 := by
  have a := Real.exp_sub_sum_range_succ_isLittleO_pow 3
  have b := a.comp_tendsto (k := fun x : ℝ => -x) (l' := 𝓝 0) (by simpa using (continuous_neg (G := ℝ)).tendsto 0)
  have b' : (fun x : ℝ => exp (-x) - ∑ i ∈ Finset.range 4, (-x) ^ i / (i.factorial : ℝ)) =o[𝓝 0] fun x : ℝ => x ^ 3 := by
    refine (b.trans_isBigO ?_)
    exact IsBigO.of_bound 1 (by simp)
  refine ((a.sub b').const_mul_left (1 / 2)).congr_left fun x => ?_
  rw [Real.sinh_eq]
  simp [Finset.sum_range_succ, Nat.factorial]; ring

private theorem exp_rest (h : ℝ) : (fun x : ℝ => exp (2 * h * x) - (1 + 2 * h * x + 2 * h ^ 2 * x ^ 2)) =o[𝓝 0] fun x => x ^ 2 := by
  have a := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto (k := fun x : ℝ => 2 * h * x) (l' := 𝓝 0) (by simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).const_mul (2 * h))
  have b : (fun x : ℝ => exp (2 * h * x) - ∑ i ∈ Finset.range 3, (2 * h * x) ^ i / (i.factorial : ℝ)) =o[𝓝 0] fun x : ℝ => x ^ 2 := by
    refine a.trans_isBigO ?_
    refine IsBigO.of_bound ((2 * h) ^ 2) (Eventually.of_forall fun x => ?_)
    simp [mul_pow]
  refine b.congr_left fun x => ?_
  simp [Finset.sum_range_succ, Nat.factorial]; ring

/-- What a state of helicity `h` adds to the energy of empty space at second order in the field. -/
theorem share (h : ℝ) : Tendsto (fun x : ℝ => (x / sinh x * exp (2 * h * x) - 1 - 2 * h * x) / x ^ 2) (𝓝[≠] 0) (𝓝 (2 * h ^ 2 - 1 / 6)) := by
  set r := fun x : ℝ => sinh x - (x + x ^ 3 / 6) with hr
  set s := fun x : ℝ => exp (2 * h * x) - (1 + 2 * h * x + 2 * h ^ 2 * x ^ 2) with hs
  have hr0 : Tendsto (fun x => r x / x ^ 3) (𝓝[≠] 0) (𝓝 0) := (sinh_rest.mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  have hs0 : Tendsto (fun x => s x / x ^ 2) (𝓝[≠] 0) (𝓝 0) := ((exp_rest h).mono nhdsWithin_le_nhds).tendsto_div_nhds_zero
  have hx : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have one : Tendsto (fun x : ℝ => x / sinh x) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at this
    refine (this.inv₀ one_ne_zero).congr' ?_ |>.trans (by simp)
    exact Eventually.of_forall fun x => by simp [div_eq_mul_inv, mul_comm]
  have all : Tendsto (fun x : ℝ => (2 * h ^ 2 - 1 / 6 - h / 3 * x + s x / x ^ 2 - (1 + 2 * h * x) * (r x / x ^ 3)) * (x / sinh x)) (𝓝[≠] 0) (𝓝 ((2 * h ^ 2 - 1 / 6 - h / 3 * 0 + 0 - (1 + 2 * h * 0) * 0) * 1)) :=
    (((tendsto_const_nhds.sub (hx.const_mul _)).add hs0).sub ((tendsto_const_nhds.add (hx.const_mul _)).mul hr0)).mul one
  have e : (2 * h ^ 2 - 1 / 6 - h / 3 * 0 + 0 - (1 + 2 * h * 0) * 0) * 1 = 2 * h ^ 2 - 1 / 6 := by ring
  rw [e] at all
  refine all.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  have h1 : sinh x ≠ 0 := by simpa [Real.sinh_eq_zero] using hx
  simp only [hr, hs]
  field_simp
  ring

/-- What a state of helicity `h` and charge 1 adds to `b`, with `σ = 1` for bosons and −1 for fermions. -/
noncomputable def part (σ h : ℝ) : ℝ := -σ * (2 * h ^ 2 - 1 / 6)

theorem boson : part 1 1 + part 1 (-1) = -11 / 3 := by norm_num [part]
theorem weyl : part (-1) (1 / 2) + part (-1) (-1 / 2) = 2 / 3 := by norm_num [part]
theorem scalar : part 1 0 + part 1 0 = 1 / 3 := by norm_num [part]

/-! ## Running -/

/-- `l` stands for `ln μ`. Nothing but the equation and `g ≠ 0` is used, so this holds for every solution, and with `l < a` by reading it from the other end. -/
theorem straight {b a c : ℝ} {g : ℝ → ℝ} (ne : ∀ l ∈ Set.Icc a c, g l ≠ 0) (ode : ∀ l ∈ Set.Icc a c, HasDerivAt g (b * g l ^ 3 / (16 * π ^ 2)) l) {l : ℝ} (hl : l ∈ Set.Icc a c) :
    4 * π / g l ^ 2 = 4 * π / g a ^ 2 - b / (2 * π) * (l - a) := by
  have d (l) (hl : l ∈ Set.Icc a c) : HasDerivAt (fun l => 4 * π / g l ^ 2 + b / (2 * π) * l) 0 l := by
    have h := (((ode l hl).pow 2).inv (pow_ne_zero 2 (ne l hl))).const_mul (4 * π)
    have k := h.add ((hasDerivAt_id l).const_mul (b / (2 * π)))
    refine k.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [div_eq_mul_inv])
    have := ne l hl
    have := pi_ne_zero
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have := constant_of_has_deriv_right_zero (fun l hl => (d l hl).continuousAt.continuousWithinAt) (fun l hl => (d l ⟨hl.1, hl.2.le⟩).hasDerivWithinAt) l hl
  linear_combination this

/-- There is a solution as long as its `1/g²` is above 0. -/
theorem solves {b g0 l : ℝ} (h : 0 < 1 / g0 ^ 2 - b / (8 * π ^ 2) * l) :
    HasDerivAt (fun l => (√(1 / g0 ^ 2 - b / (8 * π ^ 2) * l))⁻¹) (b * (√(1 / g0 ^ 2 - b / (8 * π ^ 2) * l))⁻¹ ^ 3 / (16 * π ^ 2)) l := by
  have inner : HasDerivAt (fun l => 1 / g0 ^ 2 - b / (8 * π ^ 2) * l) (-(b / (8 * π ^ 2))) l := by
    have := ((hasDerivAt_id l).const_mul (b / (8 * π ^ 2))).const_sub (1 / g0 ^ 2)
    rwa [mul_one] at this
  have k := (inner.sqrt h.ne').inv (Real.sqrt_ne_zero'.2 h)
  refine k.congr_deriv ?_
  have hs := Real.sqrt_ne_zero'.2 h
  have hp := pi_ne_zero
  generalize √(1 / g0 ^ 2 - b / (8 * π ^ 2) * l) = s at *
  field_simp
  ring

/-- **A Landau pole.** With `b > 0` no solution lasts from `α` up to `2π/(b α)` more units of `ln μ`. For `b < 0` this reads downwards, and says where a force gets strong. -/
theorem pole {b a c : ℝ} {g : ℝ → ℝ} (hb : 0 < b) (ac : a ≤ c) (ne : ∀ l ∈ Set.Icc a c, g l ≠ 0) (ode : ∀ l ∈ Set.Icc a c, HasDerivAt g (b * g l ^ 3 / (16 * π ^ 2)) l) :
    c - a < 2 * π / b * (4 * π / g a ^ 2) := by
  have h := straight ne ode ⟨ac, le_refl c⟩
  have : 0 < 4 * π / g c ^ 2 := div_pos (by positivity) (by have := ne c ⟨ac, le_refl c⟩; positivity)
  rw [h] at this
  have e : 2 * π / b * (4 * π / g a ^ 2) - (c - a) = 2 * π / b * (4 * π / g a ^ 2 - b / (2 * π) * (c - a)) := by
    have := pi_ne_zero
    field_simp
  have : 0 < 2 * π / b * (4 * π / g a ^ 2 - b / (2 * π) * (c - a)) := mul_pos (by positivity) this
  linarith

open Matrix in
/-- **Several U(1)s.** `G` is the matrix of couplings and `H` its inverse, `G′` and `H′` their slopes at `l`. -/
theorem mixed_iff {U : Type*} [Fintype U] [DecidableEq U] {G H : ℝ → Matrix U U ℝ} {G' H' : Matrix U U ℝ} (B : Matrix U U ℝ) {l : ℝ} (inv : ∀ l, H l * G l = 1)
    (dG : ∀ i j, HasDerivAt (fun l => G l i j) (G' i j) l) (dH : ∀ i j, HasDerivAt (fun l => H l i j) (H' i j) l) : G' = G l * B * G l ↔ H' = -B := by
  have inv' : G l * H l = 1 := mul_eq_one_comm.1 (inv l)
  have key : H' * G l + H l * G' = 0 := by
    ext i j
    have d : HasDerivAt (fun l => (H l * G l) i j) ((H' * G l + H l * G') i j) l := by
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun k _ => (dH i k).mul (dG k j)
    simp only [inv] at d
    simpa using d.unique (hasDerivAt_const l _)
  constructor
  · rintro rfl
    have : (H' + B) * G l * H l = 0 := by
      have e : H l * (G l * B * G l) = B * G l := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc, inv, Matrix.one_mul]
      rw [add_mul, ← e, key, Matrix.zero_mul]
    rw [Matrix.mul_assoc, inv', Matrix.mul_one] at this
    exact eq_neg_of_add_eq_zero_left this
  · rintro rfl
    have : G l * (-B * G l + H l * G') = 0 := by rw [key, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc (G l) (H l), inv', Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc] at this
    exact (eq_neg_of_add_eq_zero_right this).trans (neg_neg _)

open Matrix in
/-- **Where several U(1)s have their pole.** `H` is the matrix `1/α` at the start and falls by `l • B`. Couplings are finite, and energies positive, only while it is positive definite. `B` comes from the
squares `(Σ q y)²` of charges, so `0 ≤ y B y`. Then it is positive up to one place and never again after it, and that place comes no later than a 0 on the diagonal. So the code can look for it by halving. -/
theorem mixed_pole {U : Type*} [Fintype U] [DecidableEq U] {H B : Matrix U U ℝ} (hB : ∀ y, 0 ≤ y ⬝ᵥ B *ᵥ y) {l : ℝ} (pos : ∀ y, y ≠ 0 → 0 < y ⬝ᵥ (H - l • B) *ᵥ y) :
    (∀ l' ≤ l, ∀ y, y ≠ 0 → 0 < y ⬝ᵥ (H - l' • B) *ᵥ y) ∧ ∀ i, 0 < H i i - l * B i i := by
  have split (m : ℝ) (y : U → ℝ) : y ⬝ᵥ (H - m • B) *ᵥ y = y ⬝ᵥ H *ᵥ y - m * (y ⬝ᵥ B *ᵥ y) := by
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  constructor
  · intro l' hl y hy
    have h := pos y hy
    rw [split] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_right hl (hB y)]
  · intro i
    have h := pos (Pi.single i 1) (by simp)
    simpa [split, single_one_dotProduct, mulVec_single_one] using h

/-- And `B` is of that kind: a sum over fields, with weights `w ≥ 0`, of the squares of what they feel. -/
theorem squares {U F : Type*} [Fintype U] [Fintype F] (w : F → ℝ) (hw : ∀ f, 0 ≤ w f) (q : F → U → ℝ) (y : U → ℝ) : 0 ≤ ∑ a, y a * ∑ b, (∑ f, w f * (q f a * q f b)) * y b := by
  have : ∑ a, y a * ∑ b, (∑ f, w f * (q f a * q f b)) * y b = ∑ f, w f * (∑ a, q f a * y a) ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_mul, sq]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [this]
  exact Finset.sum_nonneg fun f _ => mul_nonneg (hw f) (sq_nonneg _)

/-! ## Unification -/

/-- Three straight lines `aᵢ − bᵢ L` meet in one point exactly if this holds between where they start and how they fall. -/
theorem meet_iff {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ} (h : b₁ ≠ b₂) :
    (∃ L, a₁ - b₁ * L = a₂ - b₂ * L ∧ a₂ - b₂ * L = a₃ - b₃ * L) ↔ (a₂ - a₃) * (b₁ - b₂) = (a₁ - a₂) * (b₂ - b₃) := by
  constructor
  · rintro ⟨L, h1, h2⟩
    linear_combination (b₂ - b₃) * h1 * (-1) + (b₁ - b₂) * h2
  · intro e
    have h' : b₁ - b₂ ≠ 0 := sub_ne_zero.2 h
    refine ⟨(a₁ - a₂) / (b₁ - b₂), ?_, ?_⟩
    · field_simp; ring
    · field_simp; linear_combination e

theorem whole_multiplets {a₁ a₂ a₃ b₁ b₂ b₃ L : ℝ} (δ : ℝ) :
    (a₁ - (b₁ + δ) * L = a₂ - (b₂ + δ) * L ∧ a₂ - (b₂ + δ) * L = a₃ - (b₃ + δ) * L) ↔ (a₁ - b₁ * L = a₂ - b₂ * L ∧ a₂ - b₂ * L = a₃ - b₃ * L) := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `y` and `w` are `1/α` of hypercharge and of the weak force. `sin²θ` is the share of `w` in `1/α` of electromagnetism, their sum. -/
theorem weak_angle {y w : ℝ} (hw : w ≠ 0) (meet : 3 / 5 * y = w) : w / (y + w) = 3 / 8 := by
  have : y = 5 / 3 * w := by linarith
  subst this
  field_simp; ring

end QMKitChecks.GaugeRunning
