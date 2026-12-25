/-
A step of `bragg.pulse`: the shares of the splitting, the light with its phase, and what the step keeps.
-/
import QMKitChecks.Runs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# A step of a Bragg pulse

* `shares`, `fourth_order` : the shares of the splitting read the same from both ends, add up to 1 exactly, and meet the conditions of the fourth order to `10⁻¹⁶`.
* `light_exact` : to take the phase of the light into the states and back is exact, and gives the coupling that the docs name.
* `carry_error` : `_carry` is a product of unitary steps, to `(1 + 2 · 10⁻¹⁶)^(6·steps) - 1`, so the shares add up to 1.
* `step_length`, `time_carry` : the steps are as short as asked for and fill the whole time.
* `no_light`, `no_turning` : the pulse is exact without light, and where all states have one energy.
* `tones_eq`, `two_tones`, `rise_le`, `areas` : the tones and the shapes. `effectiveRabi_eq`, `detuning`, `twoLevel_share` : the two formulas for a pair of states.

Not here: how far a step of finite length is from the Schrödinger equation where light and energies both act, that a weak pulse goes at `effective_rabi`, and what it costs
to cut the ladder where `_basis` does. The bound that comes from counting hops alone, `θʲ/j!` after `j` of them for an area `θ`, is larger than 1 for the pulses in use.
-/

namespace QMKitChecks.Bragg

open NormedSpace Matrix WithLp
open Series (asMap)
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [local instance] matrixReal matrixRat matrixComplete

/-! ### The shares -/

/-- `_A`. -/
def A₀ : ℝ := 0.0792036964311957
@[inherit_doc A₀] def A₁ : ℝ := 0.353172906049774
@[inherit_doc A₀] def A₂ : ℝ := -0.0420650803577195
/-- `_B`. -/
def B₀ : ℝ := 0.209515106613362
@[inherit_doc B₀] def B₁ : ℝ := -0.143851773179818

/-- `FREE`: the shares of a step for the free phases. -/
noncomputable def free : List ℝ := [A₀, A₁, A₂, 1 - 2 * (A₀ + A₁ + A₂), A₂, A₁, A₀]

/-- `LIGHT`: those for the light, between them. -/
noncomputable def light : List ℝ := [B₀, B₁, 0.5 - B₀ - B₁, 0.5 - B₀ - B₁, B₁, B₀]

/-- **The shares read the same from both ends, and each kind adds up to 1 exactly**, because the middle one is what the others leave. -/
theorem shares : free.reverse = free ∧ light.reverse = light ∧ free.sum = 1 ∧ light.sum = 1 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp only [free, List.sum_cons, List.sum_nil]; ring
  · simp only [light, List.sum_cons, List.sum_nil]; norm_num [B₀, B₁]

/-- **The digits are right**: the two conditions that a symmetric splitting needs for the fourth order hold to `10⁻¹⁶`. They ask that the terms `X²Y` and `XY²` of
`e^{h(X+Y)}` come out with their `1/6`: each `Y` has the free shares before it, squared, and each `X` the light's shares after it. A wrong digit anywhere shows here. -/
theorem fourth_order :
    |B₀ * A₀ ^ 2 + B₁ * (A₀ + A₁) ^ 2 + (0.5 - B₀ - B₁) * (A₀ + A₁ + A₂) ^ 2 + (0.5 - B₀ - B₁) * (1 - (A₀ + A₁ + A₂)) ^ 2 + B₁ * (1 - (A₀ + A₁)) ^ 2
        + B₀ * (1 - A₀) ^ 2 - 1 / 3| ≤ 1e-16
      ∧ |A₀ * 1 ^ 2 + A₁ * (1 - B₀) ^ 2 + A₂ * (1 - (B₀ + B₁)) ^ 2 + (1 - 2 * (A₀ + A₁ + A₂)) * (1 / 2) ^ 2 + A₂ * (B₀ + B₁) ^ 2 + A₁ * B₀ ^ 2 - 1 / 3| ≤ 1e-16 := by
  constructor <;> norm_num [A₀, A₁, A₂, B₀, B₁, abs_le]

/-! ### The light -/

section Light
variable {n : ℕ}

/-- What the light does for a drive `d`: it takes a state to the next one up with `d/2`, and down with its conjugate. -/
noncomputable def pull (d : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun a b => if (a : ℕ) = b + 1 then d / 2 else if (b : ℕ) = a + 1 then conj d / 2 else 0

/-- `e^{iχk}` at the place `k`, the code's `wind`. -/
noncomputable def wind (χ : ℝ) : Matrix (Fin n) (Fin n) ℂ := diagonal fun k => Complex.exp (Complex.I * χ * (k : ℕ))

lemma pull_hermitian (d : ℂ) : (pull d : Matrix (Fin n) (Fin n) ℂ).IsHermitian := by
  ext a b
  rw [conjTranspose_apply, pull, of_apply, of_apply]
  by_cases h1 : (a : ℕ) = b + 1
  · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left h1]; simp
  · by_cases h2 : (b : ℕ) = a + 1
    · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; simp
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]; simp

/-- The step to either neighbour, halved, is never longer than 1, as the code says. -/
theorem norm_pull_one : ‖(pull 1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  refine (Series.norm_le_rowsum (pull_hermitian 1)).trans (Real.iSup_le (fun a => ?_) zero_le_one)
  have pick : ∀ (k : ℕ), ∑ c : Fin n, (if k = (c : ℕ) then (1 / 2 : ℝ) else 0) ≤ 1 / 2 := fun k => by
    by_cases hk : k < n
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin n) (fun c _ hc => ite_eq_right fun e => hc (Fin.ext e.symm)) (by simp)]; simp
    · rw [Finset.sum_eq_zero fun c _ => ite_eq_right (by omega)]; norm_num
  have h1 : ∀ c : Fin n, ‖(pull 1 : Matrix (Fin n) (Fin n) ℂ) a c‖ ≤ (if (a : ℕ) - 1 = (c : ℕ) then (1 / 2 : ℝ) else 0) + (if (a : ℕ) + 1 = (c : ℕ) then (1 / 2 : ℝ) else 0) := by
    intro c
    rw [pull, of_apply]
    split_ifs <;> first | omega | norm_num
  calc _ ≤ _ := Finset.sum_le_sum fun c _ => h1 c
    _ = _ := Finset.sum_add_distrib
    _ ≤ 1 / 2 + 1 / 2 := add_le_add (pick _) (pick _)
    _ = 1 := by norm_num

lemma wind_star (χ : ℝ) : (wind χ : Matrix (Fin n) (Fin n) ℂ)ᴴ = wind (-χ) := by
  rw [wind, wind, diagonal_conjTranspose]; congr 1; funext k
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]; congr 1; simp

lemma wind_back (χ : ℝ) : (wind χ : Matrix (Fin n) (Fin n) ℂ) * wind (-χ) = 1 ∧ (wind (-χ) : Matrix (Fin n) (Fin n) ℂ) * wind χ = 1 := by
  constructor <;> rw [wind, wind, diagonal_mul_diagonal, ← diagonal_one] <;> congr 1 <;> funext k <;> rw [← Complex.exp_add, ← Complex.exp_zero] <;> congr 1 <;>
    push_cast <;> ring

/-- Between two neighbours the phases differ by `χ`: with the phase of the drive in the states, the drive is real. -/
lemma wind_pull (r χ : ℝ) : wind χ * (((r : ℂ)) • pull 1) * wind (-χ) = (pull (r * Complex.exp (Complex.I * χ)) : Matrix (Fin n) (Fin n) ℂ) := by
  ext a b
  rw [wind, wind, mul_diagonal, diagonal_mul, Matrix.smul_apply, pull, pull, of_apply, of_apply, smul_eq_mul]
  split_ifs with h1 h2
  · have : Complex.exp (Complex.I * χ * (a : ℕ)) = Complex.exp (Complex.I * χ) * Complex.exp (Complex.I * χ * (b : ℕ)) := by
      rw [← Complex.exp_add, h1]; congr 1; push_cast; ring
    have h3 : Complex.exp (Complex.I * χ * (b : ℕ)) * Complex.exp (Complex.I * ((-χ : ℝ) : ℂ) * (b : ℕ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    rw [this]; linear_combination (Complex.exp (Complex.I * χ) * r / 2) * h3
  · have : Complex.exp (Complex.I * ((-χ : ℝ) : ℂ) * (b : ℕ)) = Complex.exp (Complex.I * ((-χ : ℝ) : ℂ)) * Complex.exp (Complex.I * ((-χ : ℝ) : ℂ) * (a : ℕ)) := by
      rw [← Complex.exp_add, h2]; congr 1; push_cast; ring
    have h3 : Complex.exp (Complex.I * χ * (a : ℕ)) * Complex.exp (Complex.I * ((-χ : ℝ) : ℂ) * (a : ℕ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    have h4 : conj ((r : ℂ) * Complex.exp (Complex.I * χ)) = r * Complex.exp (Complex.I * ((-χ : ℝ) : ℂ)) := by
      rw [map_mul, ← Complex.exp_conj]; simp
    rw [this, h4, map_one]; linear_combination (Complex.exp (Complex.I * ((-χ : ℝ) : ℂ)) * r / 2) * h3
  · ring

lemma asMap_apply (M : Matrix (Fin n) (Fin n) ℂ) (c : EuclideanSpace ℂ (Fin n)) : asMap M c = toLp 2 (M *ᵥ ofLp c) := rfl

lemma asMap_mul (M K : Matrix (Fin n) (Fin n) ℂ) (c : EuclideanSpace ℂ (Fin n)) : asMap (M * K) c = asMap M (asMap K c) := by
  rw [asMap_apply, asMap_apply, asMap_apply, ← mulVec_mulVec]

lemma asMap_one (c : EuclideanSpace ℂ (Fin n)) : asMap (1 : Matrix (Fin n) (Fin n) ℂ) c = c := by rw [asMap_apply, one_mulVec]

lemma asMap_diagonal (d : Fin n → ℂ) (c : EuclideanSpace ℂ (Fin n)) : asMap (diagonal d) c = toLp 2 fun k => d k * ofLp c k := by
  rw [asMap_apply]; exact congrArg (toLp 2) (funext fun k => mulVec_diagonal _ _ _)

/-! ### The parts of a step -/

/-- What the code does to the amplitudes: a free phase over the time `a`, or the light with `g = rabi · rise · LIGHT[s] · dt` and the sum of the tones `l`. -/
inductive Act
  | free (a : ℝ)
  | light (g : ℝ) (l : ℂ)

/-- What it should do: `e^{-iaE}`, or `e^{-ig·pull(l)}`. -/
noncomputable def Act.exact (E : Fin n → ℝ) : Act → Matrix (Fin n) (Fin n) ℂ
  | .free a => diagonal fun k => Complex.exp (-(Complex.I * (a * E k)))
  | .light g l => exp ((-(Complex.I * g)) • pull l)

/-- **What the code does**: the phases as they are; and for the light, if `l` is not real, its phase is taken out of the states, then comes the series with the
size of `l`, and then the phase is put back. -/
noncomputable def Act.code (E : Fin n → ℝ) : Act → EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)
  | .free a, c => toLp 2 fun k => Complex.exp (-(Complex.I * (a * E k))) * ofLp c k
  | .light g l, c =>
    let X : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) := (asMap (pull 1 : Matrix (Fin n) (Fin n) ℂ) : _ →L[ℂ] _)
    if l.im = 0 then Series.seriesAhead X (g * l.re) (-(Complex.I * (g * l.re : ℝ))) c
    else asMap (wind l.arg) (Series.seriesAhead X (g * ‖l‖) (-(Complex.I * (g * ‖l‖ : ℝ))) (asMap (wind (-l.arg)) c))

/-- **The phase of the light goes into the states and back without a loss**: with the exact exponential in the place of the series, both ways are
`e^{-ig·pull(l)}`. -/
theorem light_exact (g : ℝ) (l : ℂ) :
    (l.im = 0 → exp ((-(Complex.I * (g * l.re : ℝ))) • pull 1) = (exp ((-(Complex.I * g)) • pull l) : Matrix (Fin n) (Fin n) ℂ))
      ∧ wind l.arg * exp ((-(Complex.I * (g * ‖l‖ : ℝ))) • pull 1) * wind (-l.arg) = (exp ((-(Complex.I * g)) • pull l) : Matrix (Fin n) (Fin n) ℂ) := by
  constructor
  · intro h
    have : (pull l : Matrix (Fin n) (Fin n) ℂ) = (l.re : ℂ) • pull 1 := by
      have hl : l = (l.re : ℂ) := Complex.ext rfl (by simp [h])
      rw [hl]
      ext a b
      rw [Matrix.smul_apply, pull, pull, of_apply, of_apply, smul_eq_mul]
      split_ifs <;> simp <;> ring
    rw [this, smul_smul]; congr 2; push_cast; ring
  · let U : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨wind l.arg, wind (-l.arg), (wind_back _).1, (wind_back _).2⟩
    have h1 := Matrix.exp_units_conj U ((-(Complex.I * (g * ‖l‖ : ℝ))) • pull 1)
    have h2 : (U : Matrix (Fin n) (Fin n) ℂ) = wind l.arg := rfl
    have h3 : ((U⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = wind (-l.arg) := rfl
    rw [h2, h3] at h1
    rw [← h1]
    have h4 := wind_pull (n := n) ‖l‖ l.arg
    rw [show (‖l‖ : ℂ) * Complex.exp (Complex.I * l.arg) = l by rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I l] at h4
    rw [← h4, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 2; push_cast; ring

/-- Every part is unitary, so no atom is lost or made. -/
theorem exact_unitary (E : Fin n → ℝ) (a : Act) : (a.exact E)ᴴ * a.exact E = 1 := by
  cases a with
  | free a =>
    rw [Act.exact, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; simp
  | light g l =>
    have hs : star ((-(Complex.I * g)) • (pull l : Matrix (Fin n) (Fin n) ℂ)) = -((-(Complex.I * g)) • pull l) := by
      rw [star_smul, star_eq_conjTranspose, (pull_hermitian l).eq, ← neg_smul]; congr 1; simp
    have hu : exp ((-(Complex.I * g)) • (pull l : Matrix (Fin n) (Fin n) ℂ)) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) :=
      exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.2 hs)
    exact (Unitary.mem_iff.1 hu).1

lemma exact_norm (E : Fin n → ℝ) (a : Act) (c : EuclideanSpace ℂ (Fin n)) : ‖asMap (a.exact E) c‖ = ‖c‖ := by
  have h1 : ‖asMap (a.exact E) c‖ * ‖asMap (a.exact E) c‖ = ‖c‖ * ‖c‖ := by
    have h2 := Runs.asMap_left (a.exact E) c (asMap (a.exact E) c)
    have h3 : asMap (a.exact E)ᴴ (asMap (a.exact E) c) = c := by rw [← asMap_mul, exact_unitary, asMap_one]
    rw [h3, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h2
    have h4 : ‖asMap (a.exact E) c‖ ^ 2 = ‖c‖ ^ 2 := by exact_mod_cast h2
    nlinarith
  nlinarith [norm_nonneg (asMap (a.exact E) c), norm_nonneg c]

lemma wind_norm (χ : ℝ) (c : EuclideanSpace ℂ (Fin n)) : ‖asMap (wind χ) c‖ ≤ ‖c‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [l2_opNorm_toEuclideanCLM, wind, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
  rw [show Complex.I * χ * ((k : ℕ) : ℂ) = ((χ * (k : ℕ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The angle of a part. -/
noncomputable def Act.angle : Act → ℝ
  | .free _ => 0
  | .light g l => |g| * ‖l‖

/-- A part of the code is off by `10⁻¹⁶(1 + (e^θ - 1)/2)` at most, with `θ` its angle. -/
theorem code_error (E : Fin n → ℝ) (a : Act) {θ : ℝ} (hθ : a.angle ≤ θ) (c : EuclideanSpace ℂ (Fin n)) :
    ‖a.code E c - asMap (a.exact E) c‖ ≤ 1e-16 * (1 + (Real.exp θ - 1) / 2) * ‖c‖ := by
  have one : ‖asMap (pull 1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by rw [l2_opNorm_toEuclideanCLM]; exact norm_pull_one
  have bound : ∀ (x : ℝ) (u : EuclideanSpace ℂ (Fin n)), |x| ≤ θ → ‖Series.seriesAhead (asMap (pull 1 : Matrix (Fin n) (Fin n) ℂ) : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _) x (-(Complex.I * x)) u
      - toLp 2 (exp ((-(Complex.I * x)) • pull 1) *ᵥ ofLp u)‖ ≤ 1e-16 * (1 + (Real.exp θ - 1) / 2) * ‖u‖ := by
    intro x u hx
    have := Series.seriesAhead_error (asMap (pull 1)) one (c := -(Complex.I * x)) (θ := x) (by simp) u
    rw [← toLp_ofLp 2 u, Series.exp_asMap] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have := Real.exp_le_exp.2 hx
    linarith
  cases a with
  | free a =>
    have h0 : 0 ≤ θ := hθ
    have : (Act.free a).code E c = asMap ((Act.free a).exact E) c := by
      rw [Act.code, Act.exact, asMap_diagonal]
    rw [this, sub_self, norm_zero]
    have := Real.add_one_le_exp θ
    have : 0 ≤ (Real.exp θ - 1) / 2 := by linarith
    positivity
  | light g l =>
    rw [Act.angle] at hθ
    rw [Act.code, Act.exact]
    split_ifs with h
    · have h1 : |g * l.re| ≤ θ := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm l) (abs_nonneg g)).trans hθ
      have h2 := bound (g * l.re) c h1
      rw [(light_exact g l).1 h] at h2
      exact h2
    · have h1 : |g * ‖l‖| ≤ θ := by rw [abs_mul, abs_norm]; exact hθ
      have h2 := bound (g * ‖l‖) (asMap (wind (-l.arg)) c) h1
      have h3 : asMap (exp ((-(Complex.I * g)) • pull l)) c
          = asMap (wind l.arg) (toLp 2 (exp ((-(Complex.I * (g * ‖l‖ : ℝ))) • pull 1) *ᵥ ofLp (asMap (wind (-l.arg)) c))) := by
        rw [← (light_exact g l).2, asMap_mul, asMap_mul, asMap_apply (exp _)]
      rw [h3, ← map_sub]
      refine (wind_norm _ _).trans (h2.trans ?_)
      have := Real.add_one_le_exp θ
      have h0 : 0 ≤ θ := (abs_nonneg _).trans h1
      refine mul_le_mul_of_nonneg_left (wind_norm _ _) ?_
      have : 0 ≤ (Real.exp θ - 1) / 2 := by linarith
      positivity

/-! ### The whole pulse -/

/-- One after the other. -/
noncomputable def allCode (E : Fin n → ℝ) (acts : List Act) (c : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) := acts.foldl (fun c a => a.code E c) c

@[inherit_doc allCode] noncomputable def allExact (E : Fin n → ℝ) (acts : List Act) (c : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  acts.foldl (fun c a => asMap (a.exact E) c) c

/-- How many times the light acts. -/
def lights : List Act → ℕ
  | [] => 0
  | .free _ :: acts => lights acts
  | .light _ _ :: acts => lights acts + 1

lemma lights_append (a b : List Act) : lights (a ++ b) = lights a + lights b := by
  induction a with
  | nil => simp [lights]
  | cons x a ih => cases x <;> simp only [List.cons_append, lights, ih]; omega

/-- **The pulse keeps the number of atoms**, however long its steps are. -/
theorem allExact_norm (E : Fin n → ℝ) (acts : List Act) (c : EuclideanSpace ℂ (Fin n)) : ‖allExact E acts c‖ = ‖c‖ := by
  induction acts generalizing c with
  | nil => rfl
  | cons a acts ih => rw [allExact, List.foldl_cons]; exact (ih _).trans (exact_norm E a c)

lemma allExact_sub (E : Fin n → ℝ) (acts : List Act) (c d : EuclideanSpace ℂ (Fin n)) : allExact E acts c - allExact E acts d = allExact E acts (c - d) := by
  induction acts generalizing c d with
  | nil => rfl
  | cons a acts ih => simp only [allExact, List.foldl_cons] at ih ⊢; rw [ih, ← map_sub]

/-- **The code's pulse is this one** to `(1 + q)^m - 1`, if the light acts `m` times by angles of `θ` at most, with `q = 10⁻¹⁶(1 + (e^θ - 1)/2)`. -/
theorem all_error (E : Fin n → ℝ) (acts : List Act) {θ : ℝ} (hθ : ∀ a ∈ acts, a.angle ≤ θ) (h0 : 0 ≤ θ) (c : EuclideanSpace ℂ (Fin n)) :
    ‖allCode E acts c - allExact E acts c‖ ≤ ((1 + 1e-16 * (1 + (Real.exp θ - 1) / 2)) ^ lights acts - 1) * ‖c‖ := by
  set q := 1e-16 * (1 + (Real.exp θ - 1) / 2) with hq
  have hq0 : 0 ≤ q := by have := Real.add_one_le_exp θ; have : 0 ≤ (Real.exp θ - 1) / 2 := by linarith
                         positivity
  induction acts generalizing c with
  | nil => simp [allCode, allExact, lights]
  | cons a acts ih =>
    have ih := ih fun b hb => hθ b (List.mem_cons_of_mem a hb)
    have e : allCode E (a :: acts) c - allExact E (a :: acts) c
        = (allCode E acts (a.code E c) - allExact E acts (a.code E c)) + allExact E acts (a.code E c - asMap (a.exact E) c) := by
      rw [← allExact_sub]; simp only [allCode, allExact, List.foldl_cons]; abel
    have pw : ∀ m : ℕ, 1 ≤ (1 + q) ^ m := fun m => one_le_pow₀ (by linarith)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [allExact_norm]
    cases a with
    | free x =>
      have h1 : (Act.free x).code E c = asMap ((Act.free x).exact E) c := by
        rw [Act.code, Act.exact, asMap_diagonal]
      have h2 := ih ((Act.free x).code E c)
      rw [h1, exact_norm] at h2
      rw [h1, sub_self, norm_zero, add_zero, lights]; exact h2
    | light g l =>
      have h1 := code_error E (.light g l) (hθ _ List.mem_cons_self) c
      rw [← hq] at h1
      have h2 : ‖(Act.light g l).code E c‖ ≤ (1 + q) * ‖c‖ := by
        calc _ = ‖((Act.light g l).code E c - asMap ((Act.light g l).exact E) c) + asMap ((Act.light g l).exact E) c‖ := by congr 1; abel
          _ ≤ q * ‖c‖ + ‖c‖ := (norm_add_le _ _).trans (add_le_add h1 (exact_norm E _ c).le)
          _ = _ := by ring
      rw [lights]
      calc _ ≤ ((1 + q) ^ lights acts - 1) * ((1 + q) * ‖c‖) + q * ‖c‖ :=
            add_le_add ((ih _).trans (mul_le_mul_of_nonneg_left h2 (by linarith [pw (lights acts)]))) h1
        _ = _ := by rw [pow_succ]; ring

/-- The inner loop of `_carry` from the time `t` on: a free phase, then the light as it is at the time that has come, and the last free phase. -/
noncomputable def between (rabi dt : ℝ) (rise : ℝ → ℝ) (tones : ℝ → ℂ) : ℝ → List ℝ → List ℝ → List Act
  | t, a :: F, b :: L => .free (a * dt) :: .light (rabi * rise (t + a * dt) * b * dt) (tones (t + a * dt)) :: between rabi dt rise tones (t + a * dt) F L
  | _, F, [] => F.map fun a => .free (a * dt)
  | _, [], _ => []

/-- The number of steps of `_carry`. -/
noncomputable def steps (most t0 t1 : ℝ) : ℕ := max ⌈(t1 - t0) / most - 1e-9⌉₊ 1

/-- All that `_carry` does from `t0` to `t1`. -/
noncomputable def carry (rabi most t0 t1 : ℝ) (rise : ℝ → ℝ) (tones : ℝ → ℂ) : List Act :=
  (List.range (steps most t0 t1)).flatMap fun k : ℕ =>
    between rabi ((t1 - t0) / steps most t0 t1) rise tones (t0 + k * ((t1 - t0) / steps most t0 t1)) free light

/-- A step is no longer than it may be, but for a part in `10⁹`. -/
theorem step_length {most t0 t1 : ℝ} (hm : 0 < most) : (t1 - t0) / steps most t0 t1 ≤ most * (1 + 1e-9) := by
  have h1 : (1 : ℝ) ≤ steps most t0 t1 := by exact_mod_cast le_max_right _ _
  have h2 : (t1 - t0) / most - 1e-9 ≤ steps most t0 t1 := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
  rw [div_le_iff₀ (by linarith)]
  rw [sub_le_iff_le_add, div_le_iff₀ hm] at h2
  nlinarith

lemma lights_between (rabi dt : ℝ) (rise : ℝ → ℝ) (tones : ℝ → ℂ) (t : ℝ) : lights (between rabi dt rise tones t free light) = 6 := rfl

lemma lights_carry (rabi most t0 t1 : ℝ) (rise : ℝ → ℝ) (tones : ℝ → ℂ) : lights (carry rabi most t0 t1 rise tones) = 6 * steps most t0 t1 := by
  rw [carry]
  generalize (t1 - t0) / (steps most t0 t1 : ℝ) = dt
  generalize steps most t0 t1 = N
  induction N with
  | zero => rfl
  | succ N ih => rw [List.range_succ, List.flatMap_append, lights_append, ih, List.flatMap_singleton, lights_between]; ring

/-- No angle is larger than 0.4344 times `rabi·Σ|share|·dt`. -/
lemma angle_carry {rabi most t0 t1 σ : ℝ} {rise : ℝ → ℝ} {tones : ℝ → ℂ} (h0 : 0 ≤ rabi) (ht : t0 ≤ t1) (hr : ∀ t, |rise t| ≤ 1) (hs : ∀ t, ‖tones t‖ ≤ σ) :
    ∀ a ∈ carry rabi most t0 t1 rise tones, a.angle ≤ 0.4344 * (rabi * σ * ((t1 - t0) / steps most t0 t1)) := by
  intro a ha
  obtain ⟨k, -, ha⟩ := List.mem_flatMap.1 ha
  have hσ : 0 ≤ σ := (norm_nonneg _).trans (hs 0)
  set dt := (t1 - t0) / steps most t0 t1 with hdt
  have hd : 0 ≤ dt := div_nonneg (by linarith) (Nat.cast_nonneg _)
  have big : 0 ≤ 0.4344 * (rabi * σ * dt) := by positivity
  have each : ∀ b ∈ light, |b| ≤ 0.4344 := by
    intro b hb
    simp only [light, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h | h | h | h | h <;> subst h <;> norm_num [B₀, B₁, abs_le]
  have key : ∀ (F L : List ℝ) (t : ℝ), (∀ b ∈ L, |b| ≤ 0.4344) → ∀ a ∈ between rabi dt rise tones t F L, a.angle ≤ 0.4344 * (rabi * σ * dt) := by
    intro F
    induction F with
    | nil => intro L t _ a ha; cases L <;> simp [between] at ha
    | cons x F ih =>
      intro L t hL a ha
      cases L with
      | nil =>
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
        exact big
      | cons b L =>
        simp only [between, List.mem_cons] at ha
        rcases ha with rfl | rfl | ha
        · exact big
        · rw [Act.angle, abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hd]
          calc _ ≤ rabi * 1 * 0.4344 * dt * σ := by
                gcongr
                · exact hr _
                · exact hL b List.mem_cons_self
                · exact hs _
            _ = _ := by ring
        · exact ih L _ (fun b hb => hL b (List.mem_cons_of_mem _ hb)) a ha
  exact key free light _ each a ha

/-- **`Pulse._carry`**: it is a product of unitary parts, to `(1 + 2·10⁻¹⁶)^(6·steps) - 1` of the state, for steps of up to `2/(rabi·Σ|share|)`, as the default
`step` sets them. So the shares add up to 1 to rounding, whatever the steps are worth otherwise. -/
theorem carry_error (E : Fin n → ℝ) {rabi most t0 t1 σ : ℝ} {rise : ℝ → ℝ} {tones : ℝ → ℂ} (h0 : 0 ≤ rabi) (hm : 0 < most) (ht : t0 ≤ t1)
    (hr : ∀ t, |rise t| ≤ 1) (hs : ∀ t, ‖tones t‖ ≤ σ) (h2 : rabi * σ * most ≤ 2) (c : EuclideanSpace ℂ (Fin n)) :
    ‖allCode E (carry rabi most t0 t1 rise tones) c - allExact E (carry rabi most t0 t1 rise tones) c‖ ≤ ((1 + 2e-16) ^ (6 * steps most t0 t1) - 1) * ‖c‖
      ∧ ‖allExact E (carry rabi most t0 t1 rise tones) c‖ = ‖c‖ := by
  refine ⟨?_, allExact_norm E _ c⟩
  have hσ : 0 ≤ σ := (norm_nonneg _).trans (hs 0)
  have hx : 0.4344 * (rabi * σ * ((t1 - t0) / steps most t0 t1)) ≤ 1 := by
    have h3 : rabi * σ * ((t1 - t0) / steps most t0 t1) ≤ rabi * σ * (most * (1 + 1e-9)) := mul_le_mul_of_nonneg_left (step_length hm) (by positivity)
    linarith
  have h1 := all_error E (carry rabi most t0 t1 rise tones) (θ := 1) (fun a ha => (angle_carry h0 ht hr hs a ha).trans hx) zero_le_one c
  rw [lights_carry] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right (pow_le_pow_left₀ ?_ ?_ _) 1) (norm_nonneg _))
  · have := Real.add_one_le_exp 1; linarith
  · have := Real.exp_one_lt_d9; linarith

/-! ### Where the splitting is exact -/

/-- The free time of the parts together. -/
noncomputable def time : List Act → ℝ
  | [] => 0
  | .free a :: acts => a + time acts
  | .light _ _ :: acts => time acts

/-- And how much light. -/
noncomputable def dose : List Act → ℝ
  | [] => 0
  | .free _ :: acts => dose acts
  | .light g _ :: acts => g + dose acts

lemma time_append (a b : List Act) : time (a ++ b) = time a + time b ∧ dose (a ++ b) = dose a + dose b := by
  induction a with
  | nil => simp [time, dose]
  | cons x a ih => cases x <;> simp only [List.cons_append, time, dose, ih.1, ih.2, add_assoc, and_self]

/-- **All the steps together take the whole time**, and light of a steady strength acts over the whole of it. -/
theorem time_carry (rabi most t0 t1 : ℝ) (rise : ℝ → ℝ) (tones : ℝ → ℂ) :
    time (carry rabi most t0 t1 rise tones) = t1 - t0 ∧ ∀ s, (∀ t, rise t = s) → dose (carry rabi most t0 t1 rise tones) = rabi * s * (t1 - t0) := by
  have h1 : (steps most t0 t1 : ℝ) ≠ 0 := by have : 1 ≤ steps most t0 t1 := le_max_right _ _; positivity
  have e : t1 - t0 = steps most t0 t1 * ((t1 - t0) / steps most t0 t1) := by field_simp
  rw [carry]
  generalize (t1 - t0) / (steps most t0 t1 : ℝ) = dt at e ⊢
  rw [e]
  clear h1 e
  have st : ∀ t, time (between rabi dt rise tones t free light) = dt := by
    intro t; simp only [between, free, light, time, List.map_cons, List.map_nil]; ring
  have sd : ∀ s, (∀ t, rise t = s) → ∀ t, dose (between rabi dt rise tones t free light) = rabi * s * dt := by
    intro s hs t; simp only [between, free, light, dose, List.map_cons, List.map_nil, hs]; ring
  generalize steps most t0 t1 = N
  induction N with
  | zero => simp [time, dose]
  | succ N ih =>
    rw [List.range_succ, List.flatMap_append, (time_append _ _).1, (time_append _ _).2, ih.1, List.flatMap_singleton, st]
    refine ⟨by push_cast; ring, fun s hs => ?_⟩
    rw [ih.2 s hs, sd s hs]; push_cast; ring

/-- **Without light the pulse is exact**: every state gets `e^{-iE(t1 - t0)}`, however many steps there are. -/
theorem no_light (E : Fin n → ℝ) (rabi most t0 t1 : ℝ) (tones : ℝ → ℂ) (c : EuclideanSpace ℂ (Fin n)) :
    allExact E (carry rabi most t0 t1 (fun _ => 0) tones) c = asMap (diagonal fun k => Complex.exp (-(Complex.I * (((t1 - t0 : ℝ) : ℂ) * E k)))) c := by
  have dark : ∀ a ∈ carry rabi most t0 t1 (fun _ => 0) tones, ∀ g l, a = .light g l → g = 0 := by
    intro a ha g l e
    obtain ⟨k, -, ha⟩ := List.mem_flatMap.1 ha
    subst e
    simp only [between, free, light, List.mem_cons, List.map_cons, List.map_nil, reduceCtorEq, Act.light.injEq, List.not_mem_nil, false_or, or_false] at ha
    rcases ha with ha | ha | ha | ha | ha | ha <;> (rw [ha.1]; ring)
  rw [← (time_carry rabi most t0 t1 (fun _ => 0) tones).1]
  generalize carry rabi most t0 t1 (fun _ => 0) tones = acts at dark
  induction acts generalizing c with
  | nil =>
    simp only [allExact, List.foldl_nil, time, Complex.ofReal_zero, zero_mul, mul_zero, neg_zero, Complex.exp_zero, diagonal_one, asMap_one]
  | cons a acts ih =>
    have ih := fun c => ih c (fun b hb => dark b (List.mem_cons_of_mem a hb))
    rw [allExact, List.foldl_cons]
    refine (ih _).trans ?_
    cases a with
    | free x =>
      rw [Act.exact, ← asMap_mul, diagonal_mul_diagonal, time]
      congr 3; funext k
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    | light g l =>
      have : g = 0 := dark _ List.mem_cons_self g l rfl
      rw [Act.exact, this, time]
      simp only [Complex.ofReal_zero, mul_zero, neg_zero, zero_smul, exp_zero, asMap_one]

/-- **Where all states have one energy it is exact too**, for a pulse of a steady strength `s` and one tone at rest: `e^{-i(t1 - t0)(e + rabi·s·pull(l))}`. -/
theorem no_turning (e rabi most t0 t1 s : ℝ) (l : ℂ) (c : EuclideanSpace ℂ (Fin n)) :
    allExact (fun _ => e) (carry rabi most t0 t1 (fun _ => s) fun _ => l) c
      = asMap (exp ((-(Complex.I * (t1 - t0 : ℝ))) • ((e : ℂ) • 1 + ((rabi * s : ℝ) : ℂ) • pull l))) c := by
  have same : ∀ a ∈ carry rabi most t0 t1 (fun _ => s) (fun _ => l), ∀ g l', a = .light g l' → l' = l := by
    intro a ha g l' h
    obtain ⟨k, -, ha⟩ := List.mem_flatMap.1 ha
    subst h
    simp only [between, free, light, List.mem_cons, List.map_cons, List.map_nil, reduceCtorEq, Act.light.injEq, List.not_mem_nil, false_or, or_false] at ha
    rcases ha with ha | ha | ha | ha | ha | ha <;> exact ha.2
  obtain ⟨h1, h2⟩ := time_carry rabi most t0 t1 (fun _ => s) fun _ => l
  have key : ∀ acts : List Act, (∀ a ∈ acts, ∀ g l', a = .light g l' → l' = l) → ∀ c : EuclideanSpace ℂ (Fin n), allExact (fun _ => e) acts c
      = asMap (exp ((-(Complex.I * ((time acts * e : ℝ) : ℂ))) • 1 + (-(Complex.I * (dose acts : ℝ))) • pull l)) c := by
    intro acts
    induction acts with
    | nil => intro _ c; simp only [allExact, List.foldl_nil, time, dose, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, zero_smul, add_zero, exp_zero, asMap_one]
    | cons a acts ih =>
      intro hs c
      rw [allExact, List.foldl_cons]
      refine (ih (fun b hb => hs b (List.mem_cons_of_mem a hb)) _).trans ?_
      rw [← asMap_mul]
      have comm : ∀ x y z w : ℂ, Commute (x • (1 : Matrix (Fin n) (Fin n) ℂ) + y • pull l) (z • 1 + w • pull l) := fun x y z w =>
        ((((Commute.one_left _).smul_left x).add_left ((((Commute.one_right (pull l)).smul_right z).add_right ((Commute.refl (pull l)).smul_right w)).smul_left y)))
      cases a with
      | free x =>
        have h3 : (Act.free x).exact (fun _ : Fin n => e) = exp ((-(Complex.I * ((x * e : ℝ) : ℂ))) • (1 : Matrix (Fin n) (Fin n) ℂ) + (0 : ℂ) • pull l) := by
          rw [Act.exact, zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one,
            smul_one_eq_diagonal]
          congr 1; funext k; push_cast; rfl
        rw [h3, ← NormedSpace.exp_add_of_commute (comm _ _ _ _), time, dose]
        congr 3; push_cast; module
      | light g l' =>
        have h3 : (Act.light g l').exact (fun _ : Fin n => e) = exp ((0 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (-(Complex.I * g)) • pull l) := by
          rw [Act.exact, hs _ List.mem_cons_self g l' rfl, zero_smul, zero_add]
        rw [h3, ← NormedSpace.exp_add_of_commute (comm _ _ _ _), time, dose]
        congr 3; push_cast; module
  rw [key _ same, h1, h2 s fun _ => rfl]
  congr 3
  rw [smul_add, smul_smul, smul_smul]; push_cast; congr 2 <;> ring

end Light

/-! ### The shapes -/

/-- `REBURP`: the sizes of the cosines over 6.24. -/
noncomputable def reburp : List ℝ :=
  [0.48, 1.03, 1.09, 1.59, 0.86, 0.44, 0.27, 0.17, 0.1, 0.08, 0.04, 0.04, 0.01, 0.02, 0, 0.02].map (· / 6.24)

/-- A sum of cosines `Σ a_n cos(2πnt/width)`, counting from `n`. -/
noncomputable def cosines (width t : ℝ) : ℕ → List ℝ → ℝ
  | _, [] => 0
  | n, a :: l => a * Real.cos (2 * Real.pi * n * t / width) + cosines width t (n + 1) l

/-- `_rise` of each shape, whose peak is 1. -/
noncomputable def riseGaussian (width t : ℝ) : ℝ := Real.exp (-t * t / (2 * width * width))
@[inherit_doc riseGaussian] noncomputable def riseSine (width t : ℝ) : ℝ := Real.cos (Real.pi * t / width) ^ 2
@[inherit_doc riseGaussian] noncomputable def riseSinc (zeros width t : ℝ) : ℝ := Real.sinc (Real.pi * (2 * zeros * t / width))
@[inherit_doc riseGaussian] noncomputable def riseReburp (width t : ℝ) : ℝ := cosines width t 0 reburp

lemma cosines_le (width t : ℝ) (n : ℕ) (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) : |cosines width t n l| ≤ l.sum := by
  induction l generalizing n with
  | nil => simp [cosines]
  | cons a l ih =>
    rw [cosines, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih (n + 1) fun b hb => h b (List.mem_cons_of_mem a hb)))
    rw [abs_mul, abs_of_nonneg (h a List.mem_cons_self)]
    exact mul_le_of_le_one_right (h a List.mem_cons_self) (Real.abs_cos_le_one _)

/-- **No shape is larger than its peak of 1**, which is what the length of the steps counts on. The sizes of `reburp` add up to 1. -/
theorem rise_le (width t zeros : ℝ) (hw : width ≠ 0) : |riseGaussian width t| ≤ 1 ∧ |riseSine width t| ≤ 1 ∧ |riseSinc zeros width t| ≤ 1 ∧ |riseReburp width t| ≤ 1
    ∧ riseGaussian width 0 = 1 ∧ riseSine width 0 = 1 ∧ riseSinc zeros width 0 = 1 ∧ riseReburp width 0 = 1 := by
  have rs : reburp.sum = 1 := by simp only [reburp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num
  have rn : ∀ a ∈ reburp, 0 ≤ a := by
    intro a ha
    simp only [reburp, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, Real.abs_sinc_le_one _, (cosines_le width t 0 _ rn).trans rs.le, by simp [riseGaussian], by simp [riseSine], by simp [riseSinc], ?_⟩
  · rw [riseGaussian, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_mul, neg_div]
    have : 0 < width * width := mul_self_pos.2 hw
    exact neg_nonpos.2 (div_nonneg (mul_self_nonneg t) (by rw [mul_assoc]; positivity))
  · rw [riseSine, abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t / width), sq_nonneg (Real.sin (Real.pi * t / width))]
  · have : ∀ (n : ℕ) (l : List ℝ), cosines width 0 n l = l.sum := by
      intro n l
      induction l generalizing n with
      | nil => rfl
      | cons a l ih => rw [cosines, ih, List.sum_cons]; simp
    rw [riseReburp, this, rs]

lemma cos_period {width : ℝ} (hw : 0 < width) {n : ℕ} (hn : n ≠ 0) : ∫ t in (-(width / 2))..(width / 2), Real.cos (2 * Real.pi * n * t / width) = 0 := by
  have h0 : 2 * Real.pi * n / width ≠ 0 := by have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
                                              positivity
  have e : ∀ t, 2 * Real.pi * n * t / width = (2 * Real.pi * n / width) * t := fun t => by ring
  simp only [e]
  rw [intervalIntegral.integral_comp_mul_left Real.cos h0, integral_cos]
  have e1 : 2 * Real.pi * n / width * (width / 2) = n * Real.pi := by field_simp
  have e2 : 2 * Real.pi * n / width * -(width / 2) = -(n * Real.pi) := by field_simp
  rw [e1, e2, Real.sin_neg, Real.sin_nat_mul_pi]; simp

/-- **The areas**: over `±width/2` that of `sine` is half the width, and that of `reburp` is its first size times the width, as `area` has them. -/
theorem areas {width : ℝ} (hw : 0 < width) : ∫ t in (-(width / 2))..(width / 2), riseSine width t = width / 2
    ∧ ∫ t in (-(width / 2))..(width / 2), riseReburp width t = width * (0.48 / 6.24) := by
  constructor
  · have e : ∀ t, riseSine width t = 1 / 2 + 1 / 2 * Real.cos (2 * Real.pi * (1 : ℕ) * t / width) := fun t => by
      rw [riseSine, Real.cos_sq]; congr 1; push_cast; ring_nf
    simp only [e]
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, cos_period hw one_ne_zero, smul_eq_mul]; ring
  · have cc : ∀ (n : ℕ) (l : List ℝ), Continuous fun t => cosines width t n l := by
      intro n l
      induction l generalizing n with
      | nil => exact continuous_const
      | cons a l ih => simp only [cosines]; exact (by fun_prop : Continuous fun t => a * Real.cos (2 * Real.pi * n * t / width)).add (ih _)
    have rest : ∀ (n : ℕ) (l : List ℝ), n ≠ 0 → ∫ t in (-(width / 2))..(width / 2), cosines width t n l = 0 := by
      intro n l hn
      induction l generalizing n with
      | nil => simp [cosines]
      | cons a l ih =>
        simp only [cosines]
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) ((cc _ _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
          cos_period hw hn, ih _ (Nat.succ_ne_zero n)]; simp
    simp only [riseReburp, reburp, List.map_cons]
    simp only [cosines.eq_2 width _ 0]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) ((cc _ _).intervalIntegrable _ _), rest _ _ (Nat.succ_ne_zero 0)]
    simp; ring

/-! ### The drive and the formulas for two states -/

/-- `_sum`: the tones at the time `t`, each a share, a rate and a phase. -/
noncomputable def tonesAt (tones : List (ℝ × ℝ × ℝ)) (t : ℝ) : ℂ :=
  (tones.map fun o => (o.1 : ℂ) * (Real.cos (o.2.1 * t + o.2.2) - Real.sin (o.2.1 * t + o.2.2) * Complex.I)).sum

/-- **It is `Σ share·e^{-i(rate·t + phase)}`**, and never larger than the shares together, which is what the length of the steps is made for. -/
theorem tones_eq (tones : List (ℝ × ℝ × ℝ)) (t : ℝ) :
    tonesAt tones t = (tones.map fun o => (o.1 : ℂ) * Complex.exp (-(Complex.I * (o.2.1 * t + o.2.2)))).sum ∧ ‖tonesAt tones t‖ ≤ (tones.map fun o => |o.1|).sum := by
  have e : ∀ x : ℝ, ((Real.cos x : ℂ) - Real.sin x * Complex.I) = Complex.exp (-(Complex.I * x)) := fun x => by
    rw [show -(Complex.I * (x : ℂ)) = (-x : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
  have h1 : tonesAt tones t = (tones.map fun o => (o.1 : ℂ) * Complex.exp (-(Complex.I * (o.2.1 * t + o.2.2)))).sum := by
    rw [tonesAt]
    refine congrArg List.sum (List.map_congr_left fun o _ => ?_)
    rw [e]; push_cast; rfl
  refine ⟨h1, ?_⟩
  rw [h1]
  clear h1
  induction tones with
  | nil => simp
  | cons o tones ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ih)
    rw [norm_mul, show -(Complex.I * ((o.2.1 : ℂ) * t + o.2.2)) = ((-(o.2.1 * t + o.2.2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **Two tones with half each at `±rate` and `±phase` are one pulse times `cos(rate·t + phase)`**, as `spec/api.md` says. -/
theorem two_tones (r p t : ℝ) : tonesAt [(1 / 2, r, p), (1 / 2, -r, -p)] t = Real.cos (r * t + p) := by
  simp only [tonesAt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show -r * t + -p = -(r * t + p) by ring, Real.cos_neg, Real.sin_neg]; push_cast; ring

/-- `effective_rabi`, by its loop: `rabi`, times `rabi/(8j²)` for `j = 1 … order - 1`. -/
noncomputable def effectiveRabi (rabi : ℝ) : ℕ → ℝ
  | 0 => rabi
  | j + 1 => effectiveRabi rabi j * (rabi / (8 * (j + 1) * (j + 1)))

/-- It is `rabiⁿ/(8ⁿ⁻¹ (n - 1)!²)`, for `n = j + 1`. That this is the rate at which a weak pulse of the order `n` works is not proved here. -/
theorem effectiveRabi_eq (rabi : ℝ) (j : ℕ) : effectiveRabi rabi j = rabi ^ (j + 1) / (8 ^ j * (Nat.factorial j : ℝ) ^ 2) := by
  induction j with
  | zero => simp [effectiveRabi]
  | succ j ih =>
    have : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    rw [effectiveRabi, ih, Nat.factorial_succ]; push_cast; field_simp; ring

/-- `two_level`, with `w` from `effective_rabi`. -/
noncomputable def twoLevel (order : ℕ) (w time offset : ℝ) : ℝ :=
  let total := w * w + (4 * order * offset) ^ 2
  (if 0 < total then w * w / total else 0) * Real.sin (√total * time / 2) ^ 2

/-- **Its detuning is that of the ladder**: between `-order` and `+order` the energies `(m + offset)²` differ by `4·order·offset`. -/
theorem detuning (order : ℕ) (offset : ℝ) : ((order : ℝ) + offset) ^ 2 - (-(order : ℝ) + offset) ^ 2 = 4 * order * offset := by ring

/-- It is a share, it is `sin²(wt/2)` on resonance, whatever the sign of `w`, and off resonance it never passes `w²/(w² + Δ²)`. -/
theorem twoLevel_share (order : ℕ) (w time offset : ℝ) :
    0 ≤ twoLevel order w time offset ∧ twoLevel order w time offset ≤ 1 ∧ twoLevel order w time 0 = Real.sin (w * time / 2) ^ 2
      ∧ twoLevel order w time offset * (w ^ 2 + (4 * order * offset) ^ 2) ≤ w ^ 2 := by
  have s1 : ∀ x, Real.sin x ^ 2 ≤ 1 := fun x => by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  set T := w * w + (4 * order * offset) ^ 2 with hT
  have hT0 : 0 ≤ T := by have := mul_self_nonneg w; positivity
  have hw : w * w ≤ T := by rw [hT]; linarith [sq_nonneg (4 * order * offset)]
  have f0 : 0 ≤ (if 0 < T then w * w / T else 0) := by split_ifs <;> [exact div_nonneg (mul_self_nonneg w) hT0; exact le_rfl]
  have f1 : (if 0 < T then w * w / T else 0) ≤ 1 := by
    split_ifs with h
    · exact (div_le_one h).2 hw
    · exact zero_le_one
  have f2 : (if 0 < T then w * w / T else 0) * T ≤ w * w := by
    split_ifs with h
    · rw [div_mul_cancel₀ _ h.ne']
    · rw [zero_mul]; exact mul_self_nonneg w
  refine ⟨mul_nonneg f0 (sq_nonneg _), (mul_le_mul f1 (s1 _) (sq_nonneg _) zero_le_one).trans (mul_one 1).le, ?_, ?_⟩
  · have e : w * w + (4 * (order : ℝ) * 0) ^ 2 = w * w := by ring
    simp only [twoLevel, e]
    rw [Real.sqrt_mul_self_eq_abs]
    by_cases h : w = 0
    · simp [h]
    · have hp : 0 < w * w := mul_self_pos.2 h
      rw [ite_eq_left hp, div_self hp.ne', one_mul]
      rcases abs_choice w with h1 | h1 <;> rw [h1]
      rw [show -w * time / 2 = -(w * time / 2) by ring, Real.sin_neg, neg_sq]
  · rw [show w ^ 2 + (4 * order * offset) ^ 2 = T by rw [hT]; ring]
    calc _ = (if 0 < T then w * w / T else 0) * T * Real.sin (√T * time / 2) ^ 2 := by rw [twoLevel]; ring
      _ ≤ w * w * 1 := mul_le_mul f2 (s1 _) (sq_nonneg _) (mul_self_nonneg w)
      _ = w ^ 2 := by ring

end QMKitChecks.Bragg
