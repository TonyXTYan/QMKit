/-
Gauge symmetry, for any group of matrices: why the gauge parts of the Lagrangian that the Standard Model lab's rules come from do not change, and why a mass term would.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import QMKitChecks.Minkowski

/-!
# Gauge fields

`R` is a ring of functions with slopes `∂_μ` that obey the product rule and commute. A field is a matrix over `R`: a quark is a matrix of colour times spin, a Higgs doublet a column,
a gauge field `A_μ` a square matrix. The derivative is `D_μ = ∂_μ + c A_μ` with a number `c ≠ 0`. The guide's `D_μ = ∂_μ − i g_s T^a G^a_μ` is `c = −i g_s`, `A = T^a G^a`, and
`D_μ = ∂_μ + i g T^a W^a_μ + …` is `c = i g`. A gauge transformation is any matrix `U` over `R` with an inverse `V`: it may differ from point to point. It takes
`ψ` to `U ψ`, `ψ̄` to `ψ̄ V` and `A_μ` to `U A_μ V − (1/c)(∂_μ U) V`, which is `turned`.

* `cov_turned` : `D_μψ` turns as `ψ` does, `D′_μ(Uψ) = U D_μψ`.
* `commutator` : `D_μD_νψ − D_νD_μψ = c F_μν ψ` with `F_μν = ∂_μA_ν − ∂_νA_μ + c [A_μ, A_ν]`.
* `strength_turned` : so `F_μν` turns into `U F_μν V`, with no slope of `U` left.
* `trace_invariant`, `matter_invariant`, `scalar_invariant` : `tr F_μν F_ρσ`, `ψ̄ γ^μ D_μ ψ` and `(D_μΦ)†(D_νΦ)` do not change. The lab's gauge vertices are the parts of these.
* `lagrangian_invariant` : the three together, summed with the metric.
* `bianchi`, `small_turn` : the identity of Bianchi, and what a small turn does to `F`.
* `components`, `trace_components` : with matrices `T^a` that have `[T^a, T^b] = i f^abc T^c` and `tr T^aT^b = δ/2`, `F` has the components `∂_μG^a_ν − ∂_νG^a_μ + g f^abc G^b_μ G^c_ν`, and
  `−½ tr F_μνF^μν` is `−¼ F^a_μν F^aμν`.
* `stays_hermitian`, `stays_traceless` : a unitary `U` keeps a Hermitian `A_μ` Hermitian, and one with determinant 1 keeps its trace 0. So eight real gluon fields stay eight real gluon fields.
* `Smooth`, `partial_comm` : smooth functions on spacetime are such a ring, so all this holds for real fields.
* `mass_not_invariant` : a mass term `A_μ A^μ` changes. With `A = 0` and the phase `e^{it}` it goes from 0 to `−1/c²`, which is `1/e²` for light.
-/

namespace QMKitChecks.GaugeField

open Matrix
open Minkowski (eta)
open scoped ContDiff

variable {K R ι n m s : Type*} [Field K] [CommRing R] [Algebra K R] [Fintype n]

/-- The slope of a field: that of each of its entries. -/
def slope (δ : Derivation K R R) (M : Matrix n m R) : Matrix n m R := M.map δ

omit [Fintype n] in
theorem slope_add (δ : Derivation K R R) (M N : Matrix n m R) : slope δ (M + N) = slope δ M + slope δ N := by ext; simp [slope]
omit [Fintype n] in
theorem slope_sub (δ : Derivation K R R) (M N : Matrix n m R) : slope δ (M - N) = slope δ M - slope δ N := by ext; simp [slope]
omit [Fintype n] in
theorem slope_smul (δ : Derivation K R R) (c : K) (M : Matrix n m R) : slope δ (c • M) = c • slope δ M := by ext; simp [slope]
omit [Fintype n] in
theorem slope_one [DecidableEq n] (δ : Derivation K R R) : slope δ (1 : Matrix n n R) = 0 := by
  ext i j; by_cases h : i = j <;> simp [slope, h]

/-- The product rule. -/
theorem slope_mul {l : Type*} (δ : Derivation K R R) (M : Matrix l n R) (N : Matrix n m R) : slope δ (M * N) = slope δ M * N + M * slope δ N := by
  ext i j
  simp only [slope, Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `D_μ ψ = ∂_μ ψ + c A_μ ψ`. -/
def cov (c : K) (δ : Derivation K R R) (A : Matrix n n R) (ψ : Matrix n m R) : Matrix n m R := slope δ ψ + c • (A * ψ)

/-- `F_μν = ∂_μ A_ν − ∂_ν A_μ + c [A_μ, A_ν]`. -/
def strength (c : K) (d : ι → Derivation K R R) (A : ι → Matrix n n R) (μ ν : ι) : Matrix n n R :=
  slope (d μ) (A ν) - slope (d ν) (A μ) + c • (A μ * A ν - A ν * A μ)

/-- What a gauge transformation makes of `A_μ`: `U A_μ U⁻¹ − (1/c)(∂_μ U) U⁻¹`. -/
def turned (c : K) (δ : Derivation K R R) (U V : Matrix n n R) (A : Matrix n n R) : Matrix n n R := U * A * V - c⁻¹ • (slope δ U * V)

section turn

variable [DecidableEq n] {c : K} {U V : Matrix n n R}

/-- `D′_μ (U ψ) = U D_μ ψ`. -/
theorem cov_turned (hc : c ≠ 0) (inv : V * U = 1) (δ : Derivation K R R) (A : Matrix n n R) (ψ : Matrix n m R) :
    cov c δ (turned c δ U V A) (U * ψ) = U * cov c δ A ψ := by
  have h1 : U * A * V * (U * ψ) = U * A * ψ := by rw [Matrix.mul_assoc _ V, ← Matrix.mul_assoc V, inv, Matrix.one_mul]
  have h2 : slope δ U * V * (U * ψ) = slope δ U * ψ := by rw [Matrix.mul_assoc _ V, ← Matrix.mul_assoc V, inv, Matrix.one_mul]
  rw [cov, turned, cov, slope_mul, Matrix.sub_mul, smul_mul, h1, h2, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc]
  abel

omit [DecidableEq n] in
/-- `[D_μ, D_ν] ψ = c F_μν ψ`: no slope of `ψ` is left. -/
theorem commutator (c : K) (d : ι → Derivation K R R) (comm : ∀ μ ν f, d μ (d ν f) = d ν (d μ f)) (A : ι → Matrix n n R) (μ ν : ι) (ψ : Matrix n m R) :
    cov c (d μ) (A μ) (cov c (d ν) (A ν) ψ) - cov c (d ν) (A ν) (cov c (d μ) (A μ) ψ) = c • (strength c d A μ ν * ψ) := by
  have h : slope (d μ) (slope (d ν) ψ) = slope (d ν) (slope (d μ) ψ) := by ext i j; exact comm μ ν _
  simp only [cov, strength, slope_add, slope_smul, slope_mul, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, smul_mul, h, ← Matrix.mul_assoc]
  module

/-- `F′_μν = U F_μν U⁻¹`. -/
theorem strength_turned (hc : c ≠ 0) (inv : V * U = 1) (d : ι → Derivation K R R) (comm : ∀ μ ν f, d μ (d ν f) = d ν (d μ f)) (A : ι → Matrix n n R) (μ ν : ι) :
    strength c d (fun κ => turned c (d κ) U V (A κ)) μ ν = U * strength c d A μ ν * V := by
  have h := commutator c d comm (fun κ => turned c (d κ) U V (A κ)) μ ν (U * V)
  simp only [cov_turned hc inv, ← Matrix.mul_sub, commutator c d comm, Matrix.mul_smul] at h
  have := smul_right_injective _ hc h
  rw [mul_eq_one_comm.mp inv, Matrix.mul_one, ← Matrix.mul_assoc] at this
  exact this.symm

/-- `tr F_μν F_ρσ` does not change. -/
theorem trace_invariant (hc : c ≠ 0) (inv : V * U = 1) (d : ι → Derivation K R R) (comm : ∀ μ ν f, d μ (d ν f) = d ν (d μ f)) (A : ι → Matrix n n R) (μ ν ρ σ : ι) :
    trace (strength c d (fun κ => turned c (d κ) U V (A κ)) μ ν * strength c d (fun κ => turned c (d κ) U V (A κ)) ρ σ) = trace (strength c d A μ ν * strength c d A ρ σ) := by
  rw [strength_turned hc inv d comm, strength_turned hc inv d comm]
  have : U * strength c d A μ ν * V * (U * strength c d A ρ σ * V) = U * (strength c d A μ ν * strength c d A ρ σ) * V := by
    calc _ = U * strength c d A μ ν * (V * U) * strength c d A ρ σ * V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [this, trace_mul_cycle, inv, Matrix.one_mul]

/-- `ψ̄ χ`, summed over colour and for each two spin components, does not change when `χ` turns with `U` and `ψ̄` with `U⁻¹`. With no `D` it is the matter's mass term. -/
theorem pair_invariant (inv : V * U = 1) (ψbar : Matrix s n R) (χ : Matrix n m R) : ψbar * V * (U * χ) = ψbar * χ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, inv, Matrix.one_mul]

/-- `ψ̄ γ^μ D_μ ψ`, for any numbers `γ^μ`. The row `ψ̄` stands left of the column `ψ` throughout, so it does not matter whether the entries of the two commute. -/
def matter [Fintype s] [Fintype ι] (γ : ι → Matrix s s K) (c : K) (d : ι → Derivation K R R) (A : ι → Matrix n n R) (ψbar : Matrix s n R) (ψ : Matrix n s R) : R :=
  ∑ μ, ∑ i, ∑ j, γ μ i j • (ψbar * cov c (d μ) (A μ) ψ) i j

theorem matter_invariant [Fintype s] [Fintype ι] (hc : c ≠ 0) (inv : V * U = 1) (γ : ι → Matrix s s K) (d : ι → Derivation K R R) (A : ι → Matrix n n R) (ψbar : Matrix s n R) (ψ : Matrix n s R) :
    matter γ c d (fun κ => turned c (d κ) U V (A κ)) (ψbar * V) (U * ψ) = matter γ c d A ψbar ψ := by
  simp only [matter, cov_turned hc inv, pair_invariant inv]

/-- `(D_μ Φ)† (D_ν Φ)` does not change under a unitary `U`. -/
theorem scalar_invariant [StarRing R] (hc : c ≠ 0) (unit : Uᴴ * U = 1) (d : ι → Derivation K R R) (A : ι → Matrix n n R) (Φ : Matrix n m R) (μ ν : ι) :
    (cov c (d μ) (turned c (d μ) U Uᴴ (A μ)) (U * Φ))ᴴ * cov c (d ν) (turned c (d ν) U Uᴴ (A ν)) (U * Φ) = (cov c (d μ) (A μ) Φ)ᴴ * cov c (d ν) (A ν) Φ := by
  rw [cov_turned hc unit, cov_turned hc unit, conjTranspose_mul, pair_invariant unit]

/-- The gauge parts of the Lagrangian: `−½ tr F_μν F^μν + i ψ̄ γ^μ D_μ ψ + (D_μΦ)†(D^μΦ)`. -/
noncomputable def lagrangian {R : Type*} [CommRing R] [Algebra ℂ R] [StarRing R] [Fintype s] [Fintype m] (γ : Fin 4 → Matrix s s ℂ) (c : ℂ) (d : Fin 4 → Derivation ℂ R R)
    (A : Fin 4 → Matrix n n R) (ψbar : Matrix s n R) (ψ : Matrix n s R) (Φ : Matrix n m R) : R :=
  (-1 / 2 : ℂ) • ∑ μ, ∑ ν, (eta μ * eta ν) • trace (strength c d A μ ν * strength c d A μ ν) + Complex.I • matter γ c d A ψbar ψ
    + ∑ μ, eta μ • trace ((cov c (d μ) (A μ) Φ)ᴴ * cov c (d μ) (A μ) Φ)

/-- It does not change under a gauge transformation, whatever the unitary matrix function `U`, the strength `c`, the matrices `γ` and the number of fields. -/
theorem lagrangian_invariant {R : Type*} [CommRing R] [Algebra ℂ R] [StarRing R] [Fintype s] [Fintype m] {c : ℂ} {U : Matrix n n R} (hc : c ≠ 0) (unit : Uᴴ * U = 1)
    (γ : Fin 4 → Matrix s s ℂ) (d : Fin 4 → Derivation ℂ R R) (comm : ∀ μ ν f, d μ (d ν f) = d ν (d μ f)) (A : Fin 4 → Matrix n n R) (ψbar : Matrix s n R) (ψ : Matrix n s R) (Φ : Matrix n m R) :
    lagrangian γ c d (fun κ => turned c (d κ) U Uᴴ (A κ)) (ψbar * Uᴴ) (U * ψ) (U * Φ) = lagrangian γ c d A ψbar ψ Φ := by
  simp only [lagrangian, trace_invariant hc unit d comm, matter_invariant hc unit, scalar_invariant hc unit]

end turn

omit [Fintype n] in
theorem slope_star [StarRing R] (δ : Derivation K R R) (real : ∀ f, δ (star f) = star (δ f)) (M : Matrix n m R) : slope δ Mᴴ = (slope δ M)ᴴ := by
  ext i j; simp [slope, real]

/-- With an imaginary `c`, as both of the guide's are, a unitary `U` takes Hermitian fields to Hermitian ones. -/
theorem stays_hermitian {R : Type*} [CommRing R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R] [DecidableEq n] {c : ℂ} {U A : Matrix n n R} (im : star c = -c) (unit : U * Uᴴ = 1)
    (δ : Derivation ℂ R R) (real : ∀ f, δ (star f) = star (δ f)) (h : Aᴴ = A) : (turned c δ U Uᴴ A)ᴴ = turned c δ U Uᴴ A := by
  have s : slope δ U * Uᴴ + U * (slope δ U)ᴴ = 0 := by rw [← slope_star δ real, ← slope_mul, unit, slope_one]
  have e : U * (slope δ U)ᴴ = -(slope δ U * Uᴴ) := eq_neg_of_add_eq_zero_right s
  simp only [turned, conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, conjTranspose_conjTranspose, h, star_inv₀, im, e, Matrix.mul_assoc]
  rw [inv_neg]
  module

omit [Fintype n] in
/-- The product rule for many factors. -/
theorem slope_prod [DecidableEq n] (δ : Derivation K R R) (t : Finset n) (g : n → R) : δ (∏ i ∈ t, g i) = ∑ i ∈ t, ∏ j ∈ t, if j = i then δ (g j) else g j := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : ∀ i ∈ t, (∏ j ∈ insert a t, if j = i then δ (g j) else g j) = g a * ∏ j ∈ t, if j = i then δ (g j) else g j := fun i hi => by
      have : a ≠ i := by rintro rfl; exact ha hi
      rw [Finset.prod_insert ha, ite_eq_right this]
    have h2 : (∏ j ∈ insert a t, if j = a then δ (g j) else g j) = δ (g a) * ∏ j ∈ t, g j := by
      rw [Finset.prod_insert ha, ite_eq_left rfl]
      congr 1
      exact Finset.prod_congr rfl fun j hj => ite_eq_right (by rintro rfl; exact ha hj)
    rw [Finset.prod_insert ha, Derivation.leibniz, Finset.sum_insert ha, h2, Finset.sum_congr rfl h1, ← Finset.mul_sum, ← ih, smul_eq_mul, smul_eq_mul]
    ring

/-- Jacobi's formula: `∂ det U = tr (adj U · ∂U)`. -/
theorem slope_det [DecidableEq n] (δ : Derivation K R R) (U : Matrix n n R) : δ U.det = trace (U.adjugate * slope δ U) := by
  have h : ∀ i, (U.adjugate * slope δ U) i i = ∑ σ : Equiv.Perm n, Equiv.Perm.sign σ • ∏ j, if j = i then δ (U (σ j) j) else U (σ j) j := by
    intro i
    have : (U.adjugate * slope δ U) i i = (U.updateCol i fun k => slope δ U k i).det := by
      rw [← cramer_apply, cramer_eq_adjugate_mulVec]; rfl
    rw [this, det_apply]
    refine Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    by_cases hj : j = i
    · subst hj; simp [slope]
    · simp [hj]
  simp only [trace, diag, h, det_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.smul_sum, ← slope_prod, Units.smul_def, Units.smul_def, map_zsmul]

/-- With `det U = 1` a field without a trace stays without one. -/
theorem stays_traceless [DecidableEq n] {c : K} {U V A : Matrix n n R} (inv : V * U = 1) (one : U.det = 1) (δ : Derivation K R R) (h : trace A = 0) : trace (turned c δ U V A) = 0 := by
  have e : U.adjugate = V := by
    calc U.adjugate = V * U * U.adjugate := by rw [inv, Matrix.one_mul]
      _ = V := by rw [Matrix.mul_assoc, mul_adjugate, one, one_smul, Matrix.mul_one]
  have z := slope_det δ U
  rw [one, e, Derivation.map_one_eq_zero] at z
  rw [turned, trace_sub, trace_smul, trace_mul_comm (slope δ U), ← z, trace_mul_cycle, inv, Matrix.one_mul, h, smul_zero, sub_zero]

/-- `D_μ F_νρ + D_ν F_ρμ + D_ρ F_μν = 0`, where `D_μ F = ∂_μ F + c [A_μ, F]`. -/
theorem bianchi (c : K) (d : ι → Derivation K R R) (comm : ∀ μ ν f, d μ (d ν f) = d ν (d μ f)) (A : ι → Matrix n n R) (μ ν ρ : ι) :
    let D := fun κ F => slope (d κ) F + c • (A κ * F - F * A κ)
    D μ (strength c d A ν ρ) + D ν (strength c d A ρ μ) + D ρ (strength c d A μ ν) = 0 := by
  have h : ∀ κ τ (M : Matrix n n R), slope (d κ) (slope (d τ) M) = slope (d τ) (slope (d κ) M) := fun κ τ M => by ext i j; exact comm κ τ _
  simp only [strength, slope_add, slope_sub, slope_smul, slope_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, smul_mul, h ρ μ, h ν μ, h ρ ν, ← Matrix.mul_assoc]
  module

/-- A small turn `U = 1 + α` changes `A_μ` by `[α, A_μ] − (1/c) ∂_μα`. To first order `F_μν` then changes by `[α, F_μν]`. -/
theorem small_turn (hc : (c : K) ≠ 0) (d : ι → Derivation K R R) (comm : ∀ μ ν f, d μ (d ν f) = d ν (d μ f)) (A : ι → Matrix n n R) (α : Matrix n n R) (μ ν : ι) :
    let δA := fun κ => α * A κ - A κ * α - c⁻¹ • slope (d κ) α
    slope (d μ) (δA ν) - slope (d ν) (δA μ) + c • (δA μ * A ν + A μ * δA ν - δA ν * A μ - A ν * δA μ) = α * strength c d A μ ν - strength c d A μ ν * α := by
  have h : slope (d μ) (slope (d ν) α) = slope (d ν) (slope (d μ) α) := by ext i j; exact comm μ ν _
  have k : ∀ M : Matrix n n R, c • c⁻¹ • M = M := fun M => smul_inv_smul₀ hc M
  simp only [strength, slope_sub, slope_smul, slope_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, smul_mul, smul_add, smul_sub, h, k, ← Matrix.mul_assoc]
  abel

/-! ## Components -/

section parts

variable {R : Type*} [CommRing R] [Algebra ℂ R] {α : Type*} [Fintype α]

/-- `A = T^a G^a`, from numbers `T^a` and fields `G^a`. -/
def along (T : α → Matrix n n ℂ) (G : α → R) : Matrix n n R := ∑ a, G a • (T a).map (algebraMap ℂ R)

/-- `F^a_μν = ∂_μG^a_ν − ∂_νG^a_μ + g f^abc G^b_μ G^c_ν`. -/
def part (g : ℂ) (f : α → α → α → ℂ) (d : ι → Derivation ℂ R R) (G : ι → α → R) (μ ν : ι) (a : α) : R :=
  d μ (G ν a) - d ν (G μ a) + g • ∑ b, ∑ c, f a b c • (G μ b * G ν c)

omit [Fintype n] in
theorem slope_along (T : α → Matrix n n ℂ) (δ : Derivation ℂ R R) (G : α → R) : slope δ (along T G) = along T fun a => δ (G a) := by
  ext i j
  simp [slope, along, Matrix.sum_apply, Derivation.leibniz, mul_comm]

theorem along_mul (T : α → Matrix n n ℂ) (G H : α → R) : along T G * along T H = ∑ b, ∑ c, (G b * H c) • (T b * T c).map (algebraMap ℂ R) := by
  simp only [along, Finset.sum_mul, Finset.mul_sum, Matrix.map_mul, smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [mul_comm]

/-- The components of `F`, for `D_μ = ∂_μ − i g T^a G^a_μ`. With `D_μ = ∂_μ + i g T^a W^a_μ` it is the same with `−g` for `g`. -/
theorem components (g : ℂ) (T : α → Matrix n n ℂ) (f : α → α → α → ℂ) (alg : ∀ a b, T a * T b - T b * T a = ∑ c, (Complex.I * f a b c) • T c) (cyc : ∀ a b c, f a b c = f b c a)
    (d : ι → Derivation ℂ R R) (G : ι → α → R) (μ ν : ι) :
    strength (-Complex.I * g) d (fun κ => along T (G κ)) μ ν = along T (part g f d G μ ν) := by
  have h : along T (G μ) * along T (G ν) - along T (G ν) * along T (G μ) = Complex.I • along T fun a => ∑ b, ∑ c, f a b c • (G μ b * G ν c) := by
    rw [along_mul, along_mul, Finset.sum_comm (γ := α) (f := fun b c => (G ν b * G μ c) • (T b * T c).map (algebraMap ℂ R)), ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, mul_comm (G ν _), ← smul_sub]
    have e : ∀ b c, (T b * T c).map (algebraMap ℂ R) - (T c * T b).map (algebraMap ℂ R) = ∑ a, (Complex.I * f b c a) • (T a).map (algebraMap ℂ R) := by
      intro b c
      rw [← Matrix.map_sub _ (map_sub _), alg]
      ext i j
      simp [Matrix.sum_apply, Algebra.smul_def]
    simp only [e, along, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [cyc a b c]
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Algebra.smul_def, map_mul]
    ring
  rw [strength, slope_along, slope_along, h, smul_smul, show -Complex.I * g * Complex.I = g by linear_combination (-g) * Complex.I_mul_I]
  simp only [along, part, Finset.smul_sum (r := g) (f := fun a => _ • _), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← sub_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Algebra.smul_def]
  ring

/-- `tr (T^a P^a)(T^b Q^b) = ½ P^a Q^a`. So `−½ tr F_μνF^μν` is `−¼ F^a_μν F^aμν`. -/
theorem trace_components [DecidableEq α] (T : α → Matrix n n ℂ) (norm : ∀ a b, trace (T a * T b) = if a = b then 1 / 2 else 0) (P Q : α → R) :
    trace (along T P * along T Q) = (1 / 2 : ℂ) • ∑ a, P a * Q a := by
  have h : ∀ b c, trace ((T b * T c).map (algebraMap ℂ R)) = algebraMap ℂ R (if b = c then 1 / 2 else 0) := by
    intro b c; rw [← norm]; exact (AddMonoidHom.map_trace (algebraMap ℂ R) _).symm
  simp only [along_mul, trace_sum, trace_smul, h, smul_eq_mul, apply_ite (algebraMap ℂ R), map_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Algebra.smul_def, ← Finset.sum_mul]
  exact mul_comm _ _

/-- `−½ tr F_μν F^μν = −¼ F^a_μν F^aμν`, both summed with the metric. -/
theorem lagrangian_components [DecidableEq α] (g : ℂ) (T : α → Matrix n n ℂ) (f : α → α → α → ℂ) (alg : ∀ a b, T a * T b - T b * T a = ∑ c, (Complex.I * f a b c) • T c)
    (cyc : ∀ a b c, f a b c = f b c a) (norm : ∀ a b, trace (T a * T b) = if a = b then 1 / 2 else 0) (d : Fin 4 → Derivation ℂ R R) (G : Fin 4 → α → R) :
    (-1 / 2 : ℂ) • ∑ μ, ∑ ν, (eta μ * eta ν) • trace (strength (-Complex.I * g) d (fun κ => along T (G κ)) μ ν * strength (-Complex.I * g) d (fun κ => along T (G κ)) μ ν)
      = (-1 / 4 : ℂ) • ∑ μ, ∑ ν, (eta μ * eta ν) • ∑ a, part g f d G μ ν a * part g f d G μ ν a := by
  simp only [components g T f alg cyc, trace_components T norm, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1; ring

end parts

/-! ## Fields on spacetime -/

/-- Smooth complex functions on spacetime, with coordinates `x^μ`. -/
def Smooth : StarSubalgebra ℂ ((Fin 4 → ℝ) → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' := fun {f g} hf hg => (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)
  add_mem' := fun {f g} hf hg => (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  algebraMap_mem' := fun c => show ContDiff ℝ ∞ fun _ => c from contDiff_const
  star_mem' := fun {f} hf => (Complex.conjCLE.contDiff (n := ∞)).comp (show ContDiff ℝ ∞ f from hf)

theorem smooth_diff (f : Smooth) : Differentiable ℝ f.1 := (show ContDiff ℝ ∞ f.1 from f.2).differentiable (by simp)

/-- `∂_μ = ∂/∂x^μ`. -/
noncomputable def partialAt (μ : Fin 4) : Derivation ℂ Smooth Smooth where
  toFun f := ⟨fun x => fderiv ℝ f.1 x (Pi.single μ 1), ((show ContDiff ℝ ∞ f.1 from f.2).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    ext x
    exact congrArg (· (Pi.single μ 1)) (fderiv_add (smooth_diff f x) (smooth_diff g x))
  map_smul' c f := by
    ext x
    exact congrArg (· (Pi.single μ 1)) (fderiv_const_smul (smooth_diff f x) c)
  map_one_eq_zero' := by
    ext x
    exact congrArg (· (Pi.single μ 1)) (fderiv_const_apply (𝕜 := ℝ) (x := x) (1 : ℂ))
  leibniz' f g := by
    ext x
    exact congrArg (· (Pi.single μ 1)) (fderiv_mul (smooth_diff f x) (smooth_diff g x))

/-- They commute, as `Smooth` functions have second derivatives. -/
theorem partial_comm (μ ν : Fin 4) (f : Smooth) : partialAt μ (partialAt ν f) = partialAt ν (partialAt μ f) := by
  have hf : ContDiff ℝ ∞ f.1 := f.2
  have h1 : Differentiable ℝ (fderiv ℝ f.1) := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have h2 : ∀ v w x, fderiv ℝ (fun y => fderiv ℝ f.1 y v) x w = fderiv ℝ (fderiv ℝ f.1) x w v := by
    intro v w x
    rw [fderiv_clm_apply (h1 x) (differentiableAt_const v)]
    simp
  ext x
  have sym : IsSymmSndFDerivAt ℝ f.1 x := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  exact (h2 _ _ x).trans ((sym _ _).trans (h2 _ _ x).symm)

/-- and they are real. -/
theorem partial_star (μ : Fin 4) (f : Smooth) : partialAt μ (star f) = star (partialAt μ f) := by
  ext x
  have h := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (smooth_diff f x).hasFDerivAt).fderiv
  exact congrArg (· (Pi.single μ 1)) h

/-- The gauge parts of the Lagrangian do not change, for smooth fields on spacetime and a smooth unitary matrix function `U`. -/
theorem smooth_invariant [DecidableEq n] [Fintype s] [Fintype m] {c : ℂ} {U : Matrix n n Smooth} (hc : c ≠ 0) (unit : Uᴴ * U = 1) (γ : Fin 4 → Matrix s s ℂ) (A : Fin 4 → Matrix n n Smooth)
    (ψbar : Matrix s n Smooth) (ψ : Matrix n s Smooth) (Φ : Matrix n m Smooth) :
    lagrangian γ c partialAt (fun κ => turned c (partialAt κ) U Uᴴ (A κ)) (ψbar * Uᴴ) (U * ψ) (U * Φ) = lagrangian γ c partialAt A ψbar ψ Φ :=
  lagrangian_invariant hc unit γ partialAt partial_comm A ψbar ψ Φ

/-- The phase `e^{it}`. -/
noncomputable def phase : Smooth :=
  ⟨fun x => Complex.exp (Complex.I * (x 0 : ℂ)), 
    show ContDiff ℝ ∞ fun x : Fin 4 → ℝ => Complex.exp (Complex.I * (x 0 : ℂ)) from
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff)).cexp⟩

theorem phase_star : star phase * phase = 1 := by
  ext x
  change (starRingEnd ℂ) (Complex.exp (Complex.I * (x 0 : ℂ))) * Complex.exp (Complex.I * (x 0 : ℂ)) = 1
  rw [← Complex.exp_conj, ← Complex.exp_add]
  simp

theorem phase_slope (μ : Fin 4) : partialAt μ phase = (if μ = 0 then Complex.I else 0) • phase := by
  ext x
  have h : HasFDerivAt (fun x : Fin 4 → ℝ => Complex.exp (Complex.I * (x 0 : ℂ)))
      (Complex.exp (Complex.I * (x 0 : ℂ)) • Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)) x :=
    (((Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)).hasFDerivAt (x := x)).const_mul Complex.I).cexp
  have e : (partialAt μ phase).1 x = Complex.exp (Complex.I * (x 0 : ℂ)) * (Complex.I * ((Pi.single μ 1 : Fin 4 → ℝ) 0 : ℂ)) := by
    change fderiv ℝ (fun x : Fin 4 → ℝ => Complex.exp (Complex.I * (x 0 : ℂ))) x (Pi.single μ 1) = _
    rw [h.fderiv]
    simp
  rw [e]
  change _ = (if μ = 0 then Complex.I else 0) * Complex.exp (Complex.I * (x 0 : ℂ))
  by_cases hμ : μ = 0
  · subst hμ; simp [mul_comm]
  · simp [hμ, Ne.symm hμ]

/-- A mass term `A_μA^μ` is not gauge invariant. The field `A = 0`, turned by the phase `e^{it}`, has `A′_μA′^μ = −1/c²`: `1/e²` for `c = i e`. -/
theorem mass_not_invariant {c : ℂ} (hc : c ≠ 0) :
    let U : Matrix (Fin 1) (Fin 1) Smooth := of fun _ _ => phase
    let mass := fun A : Fin 4 → Matrix (Fin 1) (Fin 1) Smooth => ∑ μ, eta μ • trace (A μ * A μ)
    Uᴴ * U = 1 ∧ mass (fun _ => 0) = 0 ∧ mass (fun κ => turned c (partialAt κ) U Uᴴ 0) = (-(c⁻¹ * c⁻¹)) • 1 ∧ mass (fun κ => turned c (partialAt κ) U Uᴴ 0) ≠ mass fun _ => 0 := by
  intro U mass
  have unit : Uᴴ * U = 1 := by
    ext i j : 1
    rw [Subsingleton.elim i j, Matrix.one_apply_eq]
    simp [U, Matrix.mul_apply, phase_star]
  have t : ∀ κ, turned c (partialAt κ) U Uᴴ 0 = (-(c⁻¹ * if κ = 0 then Complex.I else 0)) • (1 : Matrix (Fin 1) (Fin 1) Smooth) := by
    intro κ
    have : slope (partialAt κ) U = (if κ = 0 then Complex.I else 0) • U := by ext i j : 1; exact phase_slope κ
    rw [turned, this, smul_mul, mul_eq_one_comm.mp unit, smul_smul, Matrix.mul_zero, Matrix.zero_mul, zero_sub]
    exact (neg_smul _ _).symm
  have z : mass (fun _ => 0) = 0 := by simp [mass]
  have v : mass (fun κ => turned c (partialAt κ) U Uᴴ 0) = (-(c⁻¹ * c⁻¹)) • 1 := by
    simp only [mass, t, smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, ← Finset.sum_smul]
    congr 1
    simp [eta]
    linear_combination (c⁻¹ * c⁻¹) * Complex.I_mul_I
  refine ⟨unit, z, v, ?_⟩
  rw [v, z]
  exact smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hc) (inv_ne_zero hc))) one_ne_zero

end QMKitChecks.GaugeField
