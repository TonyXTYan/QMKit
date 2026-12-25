/-
The error of QMKit's `evolve2d`: in two dimensions, with a vector potential, and with an absorbing edge.
-/
import QMKitChecks.StepError
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The error of `evolve2d`

`size A B` stands for `‖[A,[A,B]]‖/24 + ‖[B,[A,B]]‖/12`, so one Strang step is off by `dt³ size A B` at most (`Strang.strang_error`).

* `evolve2d_error` : the loop in two dimensions against the exact motion of the grid, with `A = -iV/ħ` and `B = -iT/ħ`.
* `evolve2d_error_field` : with a vector potential the kinetic part is split again, into `x/2, y, x/2`, each axis in its own gauge. The two errors add up:
  `size X Y + size A (X + Y)`, with `X` and `Y` the kinetic parts of the axes.
* `masked_error` : an absorbing edge that multiplies by `w = e^{-γ dt}` in every step is an imaginary potential `-iħγ`. Up to half a mask at the end, the loop
  is a Strang splitting with `A = -iV/ħ - γ`, so the same bound holds, with that `A`. `masked_error_inside` is that for a wave which starts where the mask is 1.

The last one needs what `contractive_of_loses` shows: a potential that only absorbs never makes a wave longer, together with any kinetic energy.
-/

namespace QMKitChecks

open Complex Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

attribute [local instance] matrixReal matrixRat matrixComplete

/-- `‖[A,[A,B]]‖/24 + ‖[B,[A,B]]‖/12`. -/
noncomputable def size (A B : Matrix ι ι ℂ) : ℝ :=
  ‖A * (A * B - B * A) - (A * B - B * A) * A‖ / 24 + ‖B * (A * B - B * A) - (A * B - B * A) * B‖ / 12

/-! ### What never makes a state longer -/

lemma contractive_of_len {X : Matrix ι ι ℂ} (h : ∀ t : ℝ, 0 ≤ t → ∀ φ, len (NormedSpace.exp (t • X) *ᵥ φ) ≤ len φ) : Strang.Contractive X := by
  intro t ht
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have := h t ht x.ofLp
  rw [len_eq_norm, len_eq_norm] at this
  rw [one_mul]
  exact this

omit [DecidableEq ι] in
/-- `Σ|Mφ|²` as a form of `M^* M`. -/
lemma sumSq_mulVec (M : Matrix ι ι ℂ) (φ : ι → ℂ) : sumSq (M *ᵥ φ) = (star φ ⬝ᵥ ((star M * M) *ᵥ φ)).re := by
  rw [← mulVec_mulVec, star_eq_conjTranspose, dotProduct_mulVec, ← star_mulVec, dotProduct, re_sum, sumSq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.star_apply, star_def, ← normSq_eq_conj_mul_self, ofReal_re]

/-- **What only loses never makes a state longer**: if `L + L^* = -D` with `⟨φ|D|φ⟩ ≥ 0` for every `φ`. -/
lemma contractive_of_loses {L : Matrix ι ι ℂ} (h : ∀ φ : ι → ℂ, (star φ ⬝ᵥ ((star L + L) *ᵥ φ)).re ≤ 0) : Strang.Contractive L := by
  refine contractive_of_len fun t ht φ => ?_
  let form : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (star φ ⬝ᵥ (M *ᵥ φ)).re
      map_add' := fun M N => by rw [add_mulVec, dotProduct_add, add_re]
      map_smul' := fun r M => by
        rw [smul_mulVec, dotProduct_smul, real_smul, re_ofReal_mul]; rfl }
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => form (star (NormedSpace.exp (s • L)) * NormedSpace.exp (s • L)))
      (form (star (NormedSpace.exp (s • L)) * (star L + L) * NormedSpace.exp (s • L))) s := fun s => by
    have e := hasDerivAt_exp_smul_const' (𝕂 := ℝ) L s
    have := (LinearMap.toContinuousLinearMap form).hasFDerivAt.comp_hasDerivAt s (e.star.mul e)
    refine this.congr_deriv ?_
    simp only [LinearMap.coe_toContinuousLinearMap', star_mul]
    congr 1; noncomm_ring
  have hle : ∀ s : ℝ, form (star (NormedSpace.exp (s • L)) * (star L + L) * NormedSpace.exp (s • L)) ≤ 0 := fun s => by
    have := h (NormedSpace.exp (s • L) *ᵥ φ)
    rw [star_mulVec, ← star_eq_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    exact this
  have mono : Antitone fun s : ℝ => form (star (NormedSpace.exp (s • L)) * NormedSpace.exp (s • L)) :=
    antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt) fun s => by rw [(hd s).deriv]; exact hle s
  have := mono ht
  simp only [zero_smul, NormedSpace.exp_zero, star_one, one_mul] at this
  rw [len, len, sumSq_mulVec]
  refine Real.sqrt_le_sqrt (this.trans (le_of_eq ?_))
  have := sumSq_mulVec (1 : Matrix ι ι ℂ) φ
  rw [star_one, one_mul, one_mulVec] at this
  change (star φ ⬝ᵥ ((1 : Matrix ι ι ℂ) *ᵥ φ)).re = _
  rw [one_mulVec]; exact this.symm

/-! ### The loop with any kinetic map -/

/-- A step whose kinetic map is the matrix `S`. -/
lemma step_mulVec {u : ι → ℝ} {S : Matrix ι ι ℂ} {K : (ι → ℂ) → ι → ℂ} (hK : ∀ φ, K φ = S *ᵥ φ) (dt : ℝ) (φ : ι → ℂ) :
    step (fun j => -(dt / 2 * u j)) K φ = (NormedSpace.exp ((dt / 2) • genX u) * S * NormedSpace.exp ((dt / 2) • genX u)) *ᵥ φ := by
  rw [step, hK, ← mulVec_mulVec, ← mulVec_mulVec, exp_genX_mulVec, exp_genX_mulVec]

lemma iterate_mulVec {M : Matrix ι ι ℂ} {f : (ι → ℂ) → ι → ℂ} (h : ∀ φ, f φ = M *ᵥ φ) (N : ℕ) (φ : ι → ℂ) : f^[N] φ = M ^ N *ᵥ φ := by
  induction N with
  | zero => simp
  | succ N ih => rw [Function.iterate_succ_apply', ih, pow_succ', ← mulVec_mulVec, h]

/-- **The loop with any kinetic map** that is `e^{dt B}` to within `δ`, for `B` skew. -/
theorem loop_error (u : ι → ℝ) {B S : Matrix ι ι ℂ} (hB : star B = -B) {K : (ι → ℂ) → ι → ℂ} (hK : ∀ φ, K φ = S *ᵥ φ) {dt δ : ℝ} (hdt : 0 ≤ dt)
    (hS1 : ‖S‖ ≤ 1) (hS : ‖S - NormedSpace.exp (dt • B)‖ ≤ δ) (N : ℕ) (ψ : ι → ℂ) :
    len ((step (fun j => -(dt / 2 * u j)) K)^[N] ψ - NormedSpace.exp ((N * dt) • (genX u + B)) *ᵥ ψ) ≤ N * (δ + dt ^ 3 * size (genX u) B) * len ψ := by
  rw [iterate_mulVec (step_mulVec hK dt), ← sub_mulVec]
  refine (len_mulVec_le _ ψ).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact Strang.split_error (Strang.contractive_of_skewAdjoint (star_genX u)) (Strang.contractive_of_skewAdjoint hB)
    (Strang.contractive_of_skewAdjoint (by rw [star_add, star_genX, hB, neg_add])) hdt hS1 hS N

/-! ### Two dimensions -/

section TwoD

variable {a b : ℕ}

/-- A matrix that acts on the first index of a pair, and one that acts on the second. -/
noncomputable def onX (M : Matrix (Fin a) (Fin a) ℂ) : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ := M ⊗ₖ 1
noncomputable def onY (M : Matrix (Fin b) (Fin b) ℂ) : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ := 1 ⊗ₖ M

lemma onX_mulVec (M : Matrix (Fin a) (Fin a) ℂ) (ψ : Fin a × Fin b → ℂ) (q : Fin a × Fin b) : (onX M *ᵥ ψ) q = (M *ᵥ fun i => ψ (i, q.2)) q.1 := by
  simp only [mulVec, dotProduct, onX, kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

lemma onY_mulVec (M : Matrix (Fin b) (Fin b) ℂ) (ψ : Fin a × Fin b → ℂ) (q : Fin a × Fin b) : (onY M *ᵥ ψ) q = (M *ᵥ fun j => ψ (q.1, j)) q.2 := by
  simp only [mulVec, dotProduct, onY, kroneckerMap_apply, Fintype.sum_prod_type_right, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

lemma onX_transform {F G : Matrix (Fin a) (Fin a) ℂ} {c : ℝ} (h : Transform F G c) : Transform (onX (b := b) F) (onX G) c where
  fwd := by rw [onX, onX, ← mul_kronecker_mul, h.fwd, one_mul, one_kronecker_one]
  back := by rw [onX, onX, ← mul_kronecker_mul, h.back, one_mul, one_kronecker_one]
  star := by rw [onX, onX, conjTranspose_kronecker, h.star, conjTranspose_one, smul_kronecker]

lemma onY_transform {F G : Matrix (Fin b) (Fin b) ℂ} {c : ℝ} (h : Transform F G c) : Transform (onY (a := a) F) (onY G) c where
  fwd := by rw [onY, onY, ← mul_kronecker_mul, h.fwd, one_mul, one_kronecker_one]
  back := by rw [onY, onY, ← mul_kronecker_mul, h.back, one_mul, one_kronecker_one]
  star := by rw [onY, onY, conjTranspose_kronecker, h.star, conjTranspose_one, kronecker_smul]

lemma fwdX_eq (ψ : Fin a × Fin b → ℂ) : fwdX ψ = onX (dftM a) *ᵥ ψ := by funext q; rw [onX_mulVec, dftM_mulVec]; rfl
lemma invX_eq (ψ : Fin a × Fin b → ℂ) : invX ψ = onX (idftM a) *ᵥ ψ := by funext q; rw [onX_mulVec, idftM_mulVec]; rfl
lemma fwdY_eq (ψ : Fin a × Fin b → ℂ) : fwdY ψ = onY (dftM b) *ᵥ ψ := by funext q; rw [onY_mulVec, dftM_mulVec]; rfl
lemma invY_eq (ψ : Fin a × Fin b → ℂ) : invY ψ = onY (idftM b) *ᵥ ψ := by funext q; rw [onY_mulVec, idftM_mulVec]; rfl

/-- `-iT/ħ` in two dimensions, `v` and `v'` the kinetic energies of the bins of the two axes, over `ħ`. -/
noncomputable def genK2 (v : Fin a → ℝ) (v' : Fin b → ℝ) : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ :=
  genT (onY (dftM b) * onX (dftM a)) (onX (idftM a) * onY (idftM b)) fun q => v q.1 + v' q.2

lemma both_transform (a b : ℕ) : Transform (onY (dftM b) * onX (dftM a)) (onX (idftM a) * onY (idftM b)) (a * b) :=
  (onX_transform (dft_transform a)).mul (onY_transform (dft_transform b))

/-- The kinetic map of the code is `e^{dt B}`, without error. -/
lemma kinetic2D_mulVec (v : Fin a → ℝ) (v' : Fin b → ℝ) (dt : ℝ) (φ : Fin a × Fin b → ℂ) :
    kinetic2D (fun i => -(dt * v i)) (fun j => -(dt * v' j)) φ = NormedSpace.exp (dt • genK2 v v') *ᵥ φ := by
  rw [genK2, exp_genT_mulVec (both_transform a b), kinetic2D, fwdX_eq, fwdY_eq, invY_eq, invX_eq, mulVec_mulVec, mulVec_mulVec]
  congr 2
  funext q; ring

/-- **The error of `evolve2d`** after `N` steps, against the exact motion of the grid: `u` is `V/ħ`, `v` and `v'` are `ħk²/2m` for the two axes. -/
theorem evolve2d_error (u : Fin a × Fin b → ℝ) (v : Fin a → ℝ) (v' : Fin b → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (N : ℕ) (ψ : Fin a × Fin b → ℂ) :
    len ((step (fun q => -(dt / 2 * u q)) (kinetic2D (fun i => -(dt * v i)) fun j => -(dt * v' j)))^[N] ψ
        - NormedSpace.exp ((N * dt) • (genX u + genK2 v v')) *ᵥ ψ) ≤ N * (dt ^ 3 * size (genX u) (genK2 v v')) * len ψ := by
  have hB : star (genK2 v v') = -genK2 v v' := star_genT (both_transform a b) _
  have := loop_error u hB (kinetic2D_mulVec v v' dt) (δ := 0) hdt (Strang.contractive_of_skewAdjoint hB dt hdt) (by simp) N ψ
  rwa [zero_add] at this

/-- Multiplication by `e^{iΛ}`. -/
noncomputable def phase (Λ : ι → ℝ) : Matrix ι ι ℂ := diagonal fun j => exp (Λ j * I)

omit [Fintype ι] in
lemma phase_star (Λ : ι → ℝ) : (phase Λ)ᴴ = phase (-Λ) := by
  rw [phase, diagonal_conjTranspose, phase]
  congr 1; funext j
  rw [Pi.star_apply, star_def, ← exp_conj, map_mul, conj_I, conj_ofReal, Pi.neg_apply, ofReal_neg, neg_mul, mul_neg]

lemma phase_mulVec (Λ : ι → ℝ) (φ : ι → ℂ) : phase Λ *ᵥ φ = turn Λ φ := by funext j; rw [phase, mulVec_diagonal]; rfl

lemma phase_transform (Λ : ι → ℝ) : Transform (phase (-Λ)) (phase Λ) 1 where
  fwd := ext_mulVec fun x => by rw [← mulVec_mulVec, phase_mulVec, phase_mulVec, turn_neg_turn, one_mulVec]
  back := ext_mulVec fun x => by rw [← mulVec_mulVec, phase_mulVec, phase_mulVec, turn_turn, add_neg_cancel, turn_zero, one_mulVec]
  star := by rw [phase_star, neg_neg, ofReal_one, one_smul]

/-- `-i(p_x - A_x)²/2mħ` on the grid: `Λ` is the gauge that takes `A_x` away but for its mean along each line, and `v` the energies of the bins less that mean, over `ħ`. -/
noncomputable def genAx (Λ v : Fin a × Fin b → ℝ) : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ := genT (onX (dftM a) * phase (-Λ)) (phase Λ * onX (idftM a)) v
/-- The same along `y`. -/
noncomputable def genAy (Λ v : Fin a × Fin b → ℝ) : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ := genT (onY (dftM b) * phase (-Λ)) (phase Λ * onY (idftM b)) v

lemma linesX_mulVec (Λ v : Fin a × Fin b → ℝ) (dt : ℝ) (φ : Fin a × Fin b → ℂ) :
    turn Λ (linesX (fun q => -(dt * v q)) (turn (-Λ) φ)) = NormedSpace.exp (dt • genAx Λ v) *ᵥ φ := by
  rw [genAx, exp_genT_mulVec ((phase_transform Λ).mul (onX_transform (dft_transform a))), linesX, fwdX_eq, invX_eq, ← mulVec_mulVec, ← mulVec_mulVec, phase_mulVec, phase_mulVec]

lemma linesY_mulVec (Λ v : Fin a × Fin b → ℝ) (dt : ℝ) (φ : Fin a × Fin b → ℂ) :
    turn Λ (linesY (fun q => -(dt * v q)) (turn (-Λ) φ)) = NormedSpace.exp (dt • genAy Λ v) *ᵥ φ := by
  rw [genAy, exp_genT_mulVec ((phase_transform Λ).mul (onY_transform (dft_transform b))), linesY, fwdY_eq, invY_eq, ← mulVec_mulVec, ← mulVec_mulVec, phase_mulVec, phase_mulVec]

/-- **With a vector potential** the kinetic map is split again, and the two errors add up. The kinetic map is that of the code, `kineticA`, between the two changes of gauge. -/
theorem evolve2d_error_field (u Λx Λy v v' : Fin a × Fin b → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (N : ℕ) (ψ : Fin a × Fin b → ℂ) :
    len ((step (fun q => -(dt / 2 * u q)) fun φ => turn Λx (kineticA Λx Λy (fun q => -(dt / 2 * v q)) (fun q => -(dt * v' q)) (turn (-Λx) φ)))^[N] ψ
        - NormedSpace.exp ((N * dt) • (genX u + (genAx Λx v + genAy Λy v'))) *ᵥ ψ)
      ≤ N * (dt ^ 3 * size (genAx Λx v) (genAy Λy v') + dt ^ 3 * size (genX u) (genAx Λx v + genAy Λy v')) * len ψ := by
  have hX : star (genAx Λx v) = -genAx Λx v := star_genT ((phase_transform Λx).mul (onX_transform (dft_transform a))) v
  have hY : star (genAy Λy v') = -genAy Λy v' := star_genT ((phase_transform Λy).mul (onY_transform (dft_transform b))) v'
  have hB : star (genAx Λx v + genAy Λy v') = -(genAx Λx v + genAy Λy v') := by rw [star_add, hX, hY, neg_add]
  have cX := Strang.contractive_of_skewAdjoint hX
  have cY := Strang.contractive_of_skewAdjoint hY
  have h2 : 0 ≤ dt / 2 := by positivity
  refine loop_error u hB (S := Strang.strang (genAx Λx v) (genAy Λy v') dt) (fun φ => ?_) hdt ?_ ?_ N ψ
  · rw [kineticA_eq, linesX_mulVec, linesY_mulVec, linesX_mulVec, Strang.strang, mulVec_mulVec, mulVec_mulVec, mul_assoc]
  · exact (Strang.norm_between (cX _ h2) (cX _ h2) _).trans (cY dt hdt)
  · exact Strang.strang_error cX cY (Strang.contractive_of_skewAdjoint hB) hdt

end TwoD

/-! ### The absorbing edge -/

/-- `-iu - γ` at each point: a potential that turns the phase and absorbs. -/
noncomputable def genD (u γ : ι → ℝ) : Matrix ι ι ℂ := genX u - diagonal fun j => (γ j : ℂ)

lemma exp_genD_mulVec (u γ : ι → ℝ) (t : ℝ) (φ : ι → ℂ) :
    NormedSpace.exp (t • genD u γ) *ᵥ φ = scale (fun j => Real.exp (-(t * γ j))) (turn (fun j => -(t * u j)) φ) := by
  have : t • genD u γ = diagonal fun j => ((-(t * γ j) : ℝ) : ℂ) + ((-(t * u j) : ℝ) : ℂ) * I := by
    rw [genD, genX, diagonal_sub, ← diagonal_smul]
    congr 1; funext j
    simp only [Pi.smul_apply, real_smul]
    push_cast; ring
  funext j
  rw [this, Matrix.exp_diagonal, mulVec_diagonal, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.exp_add, scale, turn, ofReal_exp, mul_assoc]

/-- The absorbing potential, alone or with a kinetic part, only loses. -/
lemma genD_contractive (u : ι → ℝ) {γ : ι → ℝ} (hγ : ∀ j, 0 ≤ γ j) {B : Matrix ι ι ℂ} (hB : star B = -B) : Strang.Contractive (genD u γ + B) := by
  refine contractive_of_loses fun φ => ?_
  have e : star (genD u γ + B) + (genD u γ + B) = diagonal fun j => ((-(2 * γ j) : ℝ) : ℂ) := by
    have hd : star (diagonal fun j => (γ j : ℂ)) = diagonal fun j => (γ j : ℂ) := by
      rw [star_eq_conjTranspose, diagonal_conjTranspose]; congr 1
    rw [star_add, hB, genD, star_sub, star_genX, hd]
    calc _ = -(diagonal fun j => (γ j : ℂ)) - diagonal fun j => (γ j : ℂ) := by abel
      _ = _ := by
        rw [diagonal_neg, diagonal_sub]; congr 1; funext j; push_cast; ring
  rw [e, dotProduct, re_sum]
  refine Finset.sum_nonpos fun j _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, star_def, show conj (φ j) * (((-(2 * γ j) : ℝ) : ℂ) * φ j) = ((-(2 * γ j) : ℝ) : ℂ) * (conj (φ j) * φ j) by ring,
    ← normSq_eq_conj_mul_self, ← ofReal_mul, ofReal_re]
  have := mul_nonneg (hγ j) (normSq_nonneg (φ j))
  linarith

/-- **The loop with an absorbing edge.** The mask is `w = r²`, with `r = e^{-γ dt/2}`. The loop does one Strang step after the other in the potential `V - iħγ`,
but for half a mask that comes at the end and not at the start. The kinetic map may be any, like the two above. -/
theorem masked_error (u : ι → ℝ) {γ : ι → ℝ} (hγ : ∀ j, 0 ≤ γ j) {B S : Matrix ι ι ℂ} (hB : star B = -B) {K : (ι → ℂ) → ι → ℂ} (hK : ∀ φ, K φ = S *ᵥ φ)
    {dt δ : ℝ} (hdt : 0 ≤ dt) (hS1 : ‖S‖ ≤ 1) (hS : ‖S - NormedSpace.exp (dt • B)‖ ≤ δ) (N : ℕ) (φ : ι → ℂ) :
    let r : ι → ℝ := fun j => Real.exp (-(dt / 2 * γ j))
    len ((maskedStep (fun j => r j ^ 2) (fun j => -(dt / 2 * u j)) K)^[N] (scale r φ) - scale r (NormedSpace.exp ((N * dt) • (genD u γ + B)) *ᵥ φ))
      ≤ N * (δ + dt ^ 3 * size (genD u γ) B) * len φ := by
  intro r
  have h2 : 0 ≤ dt / 2 := by positivity
  let A := NormedSpace.exp ((dt / 2) • genD u γ)
  have hA : ∀ χ, A *ᵥ χ = scale r (turn (fun j => -(dt / 2 * u j)) χ) := exp_genD_mulVec u γ (dt / 2)
  -- half a mask moves through the loop
  have hs : Function.Semiconj (scale r) (fun χ => (A * S * A) *ᵥ χ) (maskedStep (fun j => r j ^ 2) (fun j => -(dt / 2 * u j)) K) := fun χ => by
    simp only
    rw [← mulVec_mulVec, ← mulVec_mulVec, hA, hA, maskedStep, step, hK, turn_scale]
    funext j; simp only [scale]; push_cast; ring
  rw [← (hs.iterate_right N).eq φ, iterate_mulVec (fun _ => rfl)]
  have hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1 := fun j => ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg h2 (hγ j)))⟩
  have short : ∀ χ χ' : ι → ℂ, len (scale r χ - scale r χ') ≤ len (χ - χ') := fun χ χ' => by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
    rw [Pi.sub_apply, scale, scale, ← mul_sub, map_mul, normSq_ofReal, Pi.sub_apply]
    have : r j * r j ≤ 1 := by nlinarith [(hr j).1, (hr j).2]
    exact mul_le_of_le_one_left (normSq_nonneg _) this
  refine (short _ _).trans ?_
  rw [← sub_mulVec]
  refine (len_mulVec_le _ φ).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hD : Strang.Contractive (genD u γ) := by have := genD_contractive u hγ (B := 0) (by simp); rwa [add_zero] at this
  exact Strang.split_error hD (Strang.contractive_of_skewAdjoint hB) (genD_contractive u hγ hB) hdt hS1 hS N

/-- For a wave that starts where the mask is 1 this is the plain loop. -/
theorem masked_error_inside (u : ι → ℝ) {γ : ι → ℝ} (hγ : ∀ j, 0 ≤ γ j) {B S : Matrix ι ι ℂ} (hB : star B = -B) {K : (ι → ℂ) → ι → ℂ} (hK : ∀ φ, K φ = S *ᵥ φ)
    {dt δ : ℝ} (hdt : 0 ≤ dt) (hS1 : ‖S‖ ≤ 1) (hS : ‖S - NormedSpace.exp (dt • B)‖ ≤ δ) (N : ℕ) {ψ : ι → ℂ} (hψ : ∀ j, γ j ≠ 0 → ψ j = 0) :
    let r : ι → ℝ := fun j => Real.exp (-(dt / 2 * γ j))
    len ((maskedStep (fun j => r j ^ 2) (fun j => -(dt / 2 * u j)) K)^[N] ψ - scale r (NormedSpace.exp ((N * dt) • (genD u γ + B)) *ᵥ ψ))
      ≤ N * (δ + dt ^ 3 * size (genD u γ) B) * len ψ := by
  intro r
  have e : scale r ψ = ψ := by
    funext j
    by_cases h : γ j = 0
    · simp [scale, r, h]
    · simp [scale, hψ j h]
  have := masked_error u hγ hB hK hdt hS1 hS N ψ
  simp only at this
  rwa [show scale (fun j => Real.exp (-(dt / 2 * γ j))) ψ = ψ from e] at this

end QMKitChecks
