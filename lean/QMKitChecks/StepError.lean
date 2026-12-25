/-
How far QMKit's 1D split-step loop is from the exact evolution under the grid's own Hamiltonian.
-/
import QMKitChecks.SplitStep
import QMKitChecks.Strang
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The error of `evolve1d`

`hamiltonian g V m ħ` is the matrix that a grid stands for: `V` on the diagonal of the points plus
`ħ²k²/2m` on the diagonal of the momenta.

* `strang_mulVec` : one Strang step of its two parts *is* the step the code takes.
* `evolve1d_error` : after `N` steps of `dt`,
  `‖ψ_code - e^{-iH N dt/ħ} ψ‖ ≤ N dt³ (‖[A,[A,B]]‖/24 + ‖[B,[A,B]]‖/12) ‖ψ‖`, with
  `A = -iV/ħ` and `B = -iT/ħ`.

This compares with the exact evolution *of the grid*. `StepBounds.lean` has the loop in two
dimensions, with a vector potential and with a mask, and `Continuum.lean` compares with the Schrödinger equation
itself. Floating-point rounding is not modelled.
-/

namespace QMKitChecks

open Complex Finset Matrix
open scoped Real Matrix.Norms.L2Operator

section Instances

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator norm on matrices, seen over the reals. -/
@[instance_reducible] noncomputable def matrixReal : NormedAlgebra ℝ (Matrix ι ι ℂ) :=
  { (inferInstance : Algebra ℝ (Matrix ι ι ℂ)) with
    norm_smul_le := fun r M => by
      have h : r • M = (r : ℂ) • M := by ext i j; simp
      rw [h, norm_smul]; simp }

/-- And over the rationals. -/
@[instance_reducible] noncomputable def matrixRat : NormedAlgebra ℚ (Matrix ι ι ℂ) :=
  { (inferInstance : Algebra ℚ (Matrix ι ι ℂ)) with
    norm_smul_le := fun r M => by
      have h : r • M = (r : ℂ) • M := by ext i j; simp [Rat.smul_def]
      rw [h, norm_smul, ← Rat.norm_cast_real, Real.norm_eq_abs]
      simp }

omit [DecidableEq ι] in
lemma matrixComplete : CompleteSpace (Matrix ι ι ℂ) := FiniteDimensional.completeSpace ℂ _

attribute [local instance] matrixReal matrixRat matrixComplete

/-- The matrix of `dft`. -/
noncomputable def dftM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun m j => exp (-(2 * π * I * (j : ℕ) * (m : ℕ) / n))

/-- The matrix of `idft`. -/
noncomputable def idftM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j m => (1 / n : ℂ) * exp (2 * π * I * (j : ℕ) * (m : ℕ) / n)

lemma dftM_mulVec (x : Fin n → ℂ) : dftM n *ᵥ x = dft x := by
  funext m
  simp only [mulVec, dotProduct, dftM, of_apply, dft]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma idftM_mulVec (X : Fin n → ℂ) : idftM n *ᵥ X = idft X := by
  funext j
  simp only [mulVec, dotProduct, idftM, of_apply, idft, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

omit [DecidableEq ι] in
lemma ext_mulVec {M N : Matrix ι ι ℂ} (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N :=
  Matrix.mulVec_injective (funext h)

lemma idftM_mul_dftM : idftM n * dftM n = 1 := ext_mulVec fun x => by
  rw [← mulVec_mulVec, dftM_mulVec, idftM_mulVec, idft_dft, one_mulVec]

lemma dftM_mul_idftM : dftM n * idftM n = 1 := ext_mulVec fun x => by
  rw [← mulVec_mulVec, idftM_mulVec, dftM_mulVec, dft_idft, one_mulVec]

/-- A transform and its inverse: `F` and `G` undo each other, and `F` turns lengths into `√c` times as much. -/
structure Transform (F G : Matrix ι ι ℂ) (c : ℝ) : Prop where
  fwd : F * G = 1
  back : G * F = 1
  star : Fᴴ = (c : ℂ) • G

/-- One transform after another. -/
lemma Transform.mul {F G F' G' : Matrix ι ι ℂ} {c c' : ℝ} (h : Transform F G c) (h' : Transform F' G' c') : Transform (F' * F) (G * G') (c * c') where
  fwd := by rw [mul_assoc, ← mul_assoc F, h.fwd, one_mul, h'.fwd]
  back := by rw [mul_assoc, ← mul_assoc G', h'.back, one_mul, h.back]
  star := by rw [conjTranspose_mul, h.star, h'.star, smul_mul_smul_comm]; push_cast; rfl

/-- `dft` is one, with `c = n`. -/
lemma dft_transform (n : ℕ) : Transform (dftM n) (idftM n) n where
  fwd := dftM_mul_idftM
  back := idftM_mul_dftM
  star := by
    ext j m
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos j).ne'
    rw [Matrix.smul_apply, conjTranspose_apply]
    simp only [dftM, idftM, of_apply, smul_eq_mul, star_def, ofReal_natCast]
    rw [← exp_conj, ← mul_assoc, mul_one_div_cancel hn, one_mul]
    congr 1
    simp only [map_neg, map_div₀, map_mul, conj_I, conj_ofReal, map_natCast, map_ofNat]
    ring

/-- Multiplication by `-iu` at each point. -/
noncomputable def genX (u : ι → ℝ) : Matrix ι ι ℂ :=
  diagonal fun j => ((-u j : ℝ) : ℂ) * I

/-- Multiplication by `-iu` in each bin of a transform. -/
noncomputable def genT (F G : Matrix ι ι ℂ) (u : ι → ℝ) : Matrix ι ι ℂ :=
  G * genX u * F

/-- Multiplication by `-iu` in each momentum bin. -/
noncomputable def genK (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ := genT (dftM n) (idftM n) u

lemma exp_genX (u : ι → ℝ) (t : ℝ) :
    NormedSpace.exp (t • genX u) = diagonal fun j => exp (((-(t * u j) : ℝ) : ℂ) * I) := by
  have : t • genX u = diagonal fun j => ((-(t * u j) : ℝ) : ℂ) * I := by
    rw [genX, ← diagonal_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, real_smul]
    push_cast; ring
  rw [this, Matrix.exp_diagonal]
  congr 1
  funext j
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]

lemma exp_genX_mulVec (u : ι → ℝ) (t : ℝ) (ψ : ι → ℂ) :
    NormedSpace.exp (t • genX u) *ᵥ ψ = turn (fun j => -(t * u j)) ψ := by
  funext j
  rw [exp_genX, mulVec_diagonal]
  rfl

lemma exp_genT {F G : Matrix ι ι ℂ} {c : ℝ} (h : Transform F G c) (u : ι → ℝ) (t : ℝ) :
    NormedSpace.exp (t • genT F G u) = G * NormedSpace.exp (t • genX u) * F := by
  let U : (Matrix ι ι ℂ)ˣ := ⟨F, G, h.fwd, h.back⟩
  have e : t • genT F G u = (U⁻¹ : (Matrix ι ι ℂ)ˣ) * (t • genX u) * U := by
    show t • (G * genX u * F) = G * (t • genX u) * F
    rw [mul_smul_comm, smul_mul_assoc]
  rw [e, Matrix.exp_units_conj']
  rfl

lemma exp_genT_mulVec {F G : Matrix ι ι ℂ} {c : ℝ} (h : Transform F G c) (u : ι → ℝ) (t : ℝ) (ψ : ι → ℂ) :
    NormedSpace.exp (t • genT F G u) *ᵥ ψ = G *ᵥ turn (fun j => -(t * u j)) (F *ᵥ ψ) := by
  rw [exp_genT h, ← mulVec_mulVec, ← mulVec_mulVec, exp_genX_mulVec]

lemma exp_genK_mulVec (u : Fin n → ℝ) (t : ℝ) (ψ : Fin n → ℂ) :
    NormedSpace.exp (t • genK u) *ᵥ ψ = turnBins (fun j => -(t * u j)) ψ := by
  rw [genK, exp_genT_mulVec (dft_transform n), dftM_mulVec, idftM_mulVec]
  rfl

omit [Fintype ι] in
lemma star_genX (u : ι → ℝ) : star (genX u) = -genX u := by
  rw [star_eq_conjTranspose, genX, diagonal_conjTranspose, Matrix.diagonal_neg]
  congr 1
  funext j
  simp only [Pi.star_apply, star_def, map_mul, conj_ofReal, conj_I]
  ring

lemma star_genT {F G : Matrix ι ι ℂ} {c : ℝ} (h : Transform F G c) (u : ι → ℝ) : star (genT F G u) = -genT F G u := by
  have hG : (c : ℂ) • Gᴴ = F := by
    rw [← conjTranspose_conjTranspose F, h.star, conjTranspose_smul]
    simp
  rw [star_eq_conjTranspose, genT, conjTranspose_mul, conjTranspose_mul, h.star,
    ← star_eq_conjTranspose (genX u), star_genX]
  calc (c : ℂ) • G * (-genX u * Gᴴ)
      = G * (-genX u) * ((c : ℂ) • Gᴴ) := by
        rw [smul_mul_assoc, mul_smul_comm, mul_assoc]
    _ = -(G * genX u * F) := by rw [hG, mul_neg, neg_mul]

lemma star_genK (u : Fin n → ℝ) : star (genK u) = -genK u := star_genT (dft_transform n) u

/-- **The Strang step of the two generators is the step of the code.** -/
theorem strang_mulVec (u v : Fin n → ℝ) (t : ℝ) (ψ : Fin n → ℂ) :
    Strang.strang (genX u) (genK v) t *ᵥ ψ
      = step (fun j => -(t / 2 * u j)) (turnBins fun b => -(t * v b)) ψ := by
  rw [Strang.strang, ← mulVec_mulVec, ← mulVec_mulVec, exp_genX_mulVec, exp_genK_mulVec,
    exp_genX_mulVec]
  rfl

/-- The Euclidean length of a state, `√Σ|ψ|²`. -/
noncomputable def len (ψ : ι → ℂ) : ℝ := √(sumSq ψ)

omit [DecidableEq ι] in
lemma len_eq_norm (ψ : ι → ℂ) : len ψ = ‖WithLp.toLp 2 ψ‖ := by
  rw [len, EuclideanSpace.norm_eq]
  simp only [sumSq, normSq_eq_norm_sq]

lemma len_mulVec_le (M : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    len (M *ᵥ ψ) ≤ ‖M‖ * len ψ := by
  rw [len_eq_norm, len_eq_norm]
  exact Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 ψ)

/-- **Global error of a split-step loop**, for any real potential `u` and kinetic energies `v`, both
over `ħ`. -/
theorem splitStep_error (u v : Fin n → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (N : ℕ) (ψ : Fin n → ℂ) :
    len ((step (fun j => -(dt / 2 * u j)) (turnBins fun b => -(dt * v b)))^[N] ψ
        - NormedSpace.exp ((N * dt) • (genX u + genK v)) *ᵥ ψ)
      ≤ (N * dt) * dt ^ 2 *
        (‖genX u * (genX u * genK v - genK v * genX u)
            - (genX u * genK v - genK v * genX u) * genX u‖ / 24
          + ‖genK v * (genX u * genK v - genK v * genX u)
            - (genX u * genK v - genK v * genX u) * genK v‖ / 12) * len ψ := by
  have hA := Strang.contractive_of_skewAdjoint (star_genX u)
  have hB := Strang.contractive_of_skewAdjoint (star_genK v)
  have hAB : Strang.Contractive (genX u + genK v) :=
    Strang.contractive_of_skewAdjoint (by rw [star_add, star_genX, star_genK, neg_add])
  have hit : ∀ N : ℕ, (step (fun j => -(dt / 2 * u j)) (turnBins fun b => -(dt * v b)))^[N] ψ
      = Strang.strang (genX u) (genK v) dt ^ N *ᵥ ψ := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Function.iterate_succ_apply', ih, pow_succ', ← mulVec_mulVec, strang_mulVec]
  rw [hit, ← sub_mulVec]
  refine (len_mulVec_le _ ψ).trans ?_
  have h0 : 0 ≤ len ψ := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (Strang.strang_global_error hA hB hAB hdt N) h0

namespace Grid

variable (g : Grid)

/-- The grid's Hamiltonian: `V` at the points plus `ħ²k²/2m` in the momentum bins. -/
noncomputable def hamiltonian (V : Fin g.n → ℝ) (m ħ : ℝ) : Matrix (Fin g.n) (Fin g.n) ℂ :=
  diagonal (fun j => (V j : ℂ))
    + idftM g.n * diagonal (fun b : Fin g.n => ((ħ ^ 2 * (freq g.n b * g.dk) ^ 2 / (2 * m) : ℝ) : ℂ))
      * dftM g.n

/-- The step of `evolve1d` (no mask). -/
noncomputable def evolve1dStep (V : Fin g.n → ℝ) (m ħ dt : ℝ) (ψ : Fin g.n → ℂ) : Fin g.n → ℂ :=
  step (fun j => -(V j * dt / (2 * ħ))) (turnBins (g.kineticAngle m ħ dt)) ψ

/-- The two generators add up to `-iH/ħ`. -/
theorem generators_add (V : Fin g.n → ℝ) (m : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) :
    genX (fun j => V j / ħ) + genK (fun b : Fin g.n => ħ * (freq g.n b * g.dk) ^ 2 / (2 * m))
      = (-(I / ħ)) • g.hamiltonian V m ħ := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  rw [hamiltonian, smul_add, genK, genT, ← smul_mul_assoc, ← mul_smul_comm]
  congr 1
  · rw [genX, ← diagonal_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  · congr 2
    rw [genX, ← diagonal_smul]
    congr 1
    funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp

/-- **The error of `evolve1d` after `N` steps**, against `e^{-iH N dt/ħ}`. -/
theorem evolve1d_error (V : Fin g.n → ℝ) (m : ℝ) {ħ : ℝ} (hħ : ħ ≠ 0) {dt : ℝ} (hdt : 0 ≤ dt)
    (N : ℕ) (ψ : Fin g.n → ℂ) :
    let A := genX fun j => V j / ħ
    let B := genK fun b : Fin g.n => ħ * (freq g.n b * g.dk) ^ 2 / (2 * m)
    len ((g.evolve1dStep V m ħ dt)^[N] ψ
        - NormedSpace.exp ((N * dt) • ((-(I / ħ)) • g.hamiltonian V m ħ)) *ᵥ ψ)
      ≤ (N * dt) * dt ^ 2 * (‖A * (A * B - B * A) - (A * B - B * A) * A‖ / 24
          + ‖B * (A * B - B * A) - (A * B - B * A) * B‖ / 12) * len ψ := by
  intro A B
  have h := splitStep_error (fun j => V j / ħ)
    (fun b : Fin g.n => ħ * (freq g.n b * g.dk) ^ 2 / (2 * m)) hdt N ψ
  rw [g.generators_add V m hħ] at h
  have e1 : (fun j => -(dt / 2 * (V j / ħ))) = fun j => -(V j * dt / (2 * ħ)) := by
    funext j; ring
  have e2 : (fun b : Fin g.n => -(dt * (ħ * (freq g.n b * g.dk) ^ 2 / (2 * m))))
      = g.kineticAngle m ħ dt := by
    funext b; simp only [kineticAngle]; ring
  rw [e1, e2] at h
  exact h

end Grid

end Instances

end QMKitChecks
