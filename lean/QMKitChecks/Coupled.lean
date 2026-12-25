/-
The loop for one wave on each of a few levels, `evolve1d.coupled`: what it keeps, and how far it is from the exact motion.
-/
import QMKitChecks.StepBounds

/-!
# Waves that are coupled at each point

`V` is a Hermitian matrix at every point of the grid. The code finds its eigenvalues `w` and eigenvectors `U`, and makes half a step of it with `U e^{−iw·dt/2ħ}
U†`. Between two
of these each wave flies freely, by itself.

* `half_exp` : that matrix is `e^{−iV·dt/2ħ}`, whatever eigenvectors were found.
* `coupled_keeps` : a step keeps the sum of all norms, with the push `g` of all waves on each other too.
* `coupled_back` : a step by `−dt` undoes a step by `dt`, with `g` too, if there is no mask.
* `coupled_error` : without `g` the loop is a Strang splitting, with the same bound on its error as `evolve1d`: it falls as `dt²` at a fixed time.
-/

namespace QMKitChecks.Coupled

open Complex Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {L n : ℕ}

attribute [local instance] matrixReal matrixRat matrixComplete

/-- `_half_v` at one point: `Σ_k u_ik e^{−iw_k·dt/2ħ} u*_jk`. `s` is `dt/2ħ`, or `dt/2` where `V` and `w` are over `ħ`. -/
noncomputable def halfV (U : Matrix (Fin L) (Fin L) ℂ) (w : Fin L → ℝ) (s : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  fun i j => ∑ k, U i k * exp ((-(s * w k) : ℝ) * I) * conj (U j k)

/-- `eigh`: `V = U w U†` with a unitary `U`. -/
structure Solved (V U : Matrix (Fin L) (Fin L) ℂ) (w : Fin L → ℝ) : Prop where
  unitary : U * Uᴴ = 1
  back : Uᴴ * U = 1
  split : V = U * diagonal (fun k => (w k : ℂ)) * Uᴴ

lemma halfV_eq (U : Matrix (Fin L) (Fin L) ℂ) (w : Fin L → ℝ) (s : ℝ) : halfV U w s = U * diagonal (fun k => exp ((-(s * w k) : ℝ) * I)) * Uᴴ := by
  ext i j
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_diagonal, conjTranspose_apply, star_def]

/-- **The half step is the exponential** of `−iV·s`. -/
theorem half_exp {V U : Matrix (Fin L) (Fin L) ℂ} {w : Fin L → ℝ} (h : Solved V U w) (s : ℝ) : halfV U w s = NormedSpace.exp (s • (-I • V)) := by
  have hU : IsUnit U := ⟨⟨U, Uᴴ, h.unitary, h.back⟩, rfl⟩
  have hi : U⁻¹ = Uᴴ := inv_eq_right_inv h.unitary
  have e : s • (-I • V) = U * diagonal (fun k => ((-(s * w k) : ℝ) : ℂ) * I) * U⁻¹ := by
    have h1 : diagonal (fun k => ((-(s * w k) : ℝ) : ℂ) * I) = ((s : ℂ) * -I) • diagonal (fun k => (w k : ℂ)) := by
      rw [← diagonal_smul]; congr 1; funext k; rw [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hi, h1, mul_smul_comm, smul_mul_assoc, ← h.split, mul_smul]
    ext i j; simp
  rw [e, Matrix.exp_conj _ _ hU, Matrix.exp_diagonal, hi, halfV_eq]
  congr 3
  funext k
  rw [Pi.coe_exp, ← exp_eq_exp_ℂ]

/-- One wave per level: `psi[a][q]`. The half step at each point `q`, with the push `g` of all waves. `s` is `dt/2ħ`. -/
noncomputable def half (U : Fin n → Matrix (Fin L) (Fin L) ℂ) (w : Fin n → Fin L → ℝ) (g s : ℝ) (ψ : Fin L × Fin n → ℂ) : Fin L × Fin n → ℂ :=
  fun p => (∑ b, halfV (U p.2) (w p.2) s p.1 b * ψ (b, p.2)) * exp ((-(s * g * ∑ b, normSq (ψ (b, p.2))) : ℝ) * I)

/-- Free flight of each wave by itself. -/
noncomputable def fly (θ : Fin n → ℝ) (ψ : Fin L × Fin n → ℂ) : Fin L × Fin n → ℂ := fun p => turnBins θ (fun q => ψ (p.1, q)) p.2

noncomputable def step (U : Fin n → Matrix (Fin L) (Fin L) ℂ) (w : Fin n → Fin L → ℝ) (g s : ℝ) (θ : Fin n → ℝ) (ψ : Fin L × Fin n → ℂ) : Fin L × Fin n → ℂ :=
  half U w g s (fly θ (half U w g s ψ))

variable {V U : Fin n → Matrix (Fin L) (Fin L) ℂ} {w : Fin n → Fin L → ℝ}

/-- At each point the half step keeps the density of all waves together. -/
lemma half_density (h : ∀ q, Solved (V q) (U q) (w q)) (g s : ℝ) (ψ : Fin L × Fin n → ℂ) (q : Fin n) :
    ∑ a, normSq (half U w g s ψ (a, q)) = ∑ a, normSq (ψ (a, q)) := by
  have hu : ∀ x : ℝ, normSq (exp ((x : ℂ) * I)) = 1 := fun x => by rw [normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
  have h1 : ∀ a, normSq (half U w g s ψ (a, q)) = normSq ((halfV (U q) (w q) s *ᵥ fun b => ψ (b, q)) a) := fun a => by
    rw [half, map_mul, hu, mul_one]; rfl
  simp only [h1]
  change sumSq (halfV (U q) (w q) s *ᵥ fun b => ψ (b, q)) = sumSq fun a => ψ (a, q)
  -- the matrix is unitary
  have hd : (diagonal fun k => exp ((-(s * w q k) : ℝ) * I))ᴴ * diagonal (fun k => exp ((-(s * w q k) : ℝ) * I)) = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    rw [Pi.star_apply, star_def, ← normSq_eq_conj_mul_self, hu, ofReal_one]
  have hM : star (halfV (U q) (w q) s) * halfV (U q) (w q) s = 1 := by
    rw [halfV_eq, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = U q * ((diagonal fun k => exp ((-(s * w q k) : ℝ) * I))ᴴ * ((U q)ᴴ * U q) * diagonal (fun k => exp ((-(s * w q k) : ℝ) * I))) * (U q)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [(h q).back, Matrix.mul_one, hd, Matrix.mul_one, (h q).unitary]
  rw [sumSq_mulVec, hM, one_mulVec, dotProduct, re_sum, sumSq]
  exact Finset.sum_congr rfl fun a _ => by rw [Pi.star_apply, star_def, ← normSq_eq_conj_mul_self, ofReal_re]

lemma half_keeps (h : ∀ q, Solved (V q) (U q) (w q)) (g s : ℝ) : Keeps (half U w g s) := fun ψ => by
  rw [sumSq, sumSq, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun q _ => half_density h g s ψ q

lemma fly_keeps (θ : Fin n → ℝ) : Keeps (fly (L := L) θ) := fun ψ => by
  rw [sumSq, sumSq, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => turnBins_keeps θ fun q => ψ (a, q)

/-- **A step keeps the norm** of all waves together, for any Hermitian `V`, any `g` and any `dt`. -/
theorem coupled_keeps (h : ∀ q, Solved (V q) (U q) (w q)) (g s : ℝ) (θ : Fin n → ℝ) : Keeps (step U w g s θ) := fun ψ => by
  rw [step, half_keeps h, fly_keeps, half_keeps h]

/-! ### Back again -/

lemma halfV_back (U : Matrix (Fin L) (Fin L) ℂ) (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) (w : Fin L → ℝ) (s : ℝ) : halfV U w (-s) * halfV U w s = 1 := by
  have hd : diagonal (fun k => exp ((-(-s * w k) : ℝ) * I)) * diagonal (fun k => exp ((-(s * w k) : ℝ) * I)) = (1 : Matrix (Fin L) (Fin L) ℂ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext k
    rw [← exp_add, ← add_mul, ← ofReal_add, show -(-s * w k) + -(s * w k) = 0 by ring, ofReal_zero, zero_mul, exp_zero]
  rw [halfV_eq, halfV_eq]
  calc _ = U * (diagonal (fun k => exp ((-(-s * w k) : ℝ) * I)) * (Uᴴ * U) * diagonal (fun k => exp ((-(s * w k) : ℝ) * I))) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, Matrix.mul_one, hd, Matrix.mul_one, h1]

lemma half_back (h : ∀ q, Solved (V q) (U q) (w q)) (g s : ℝ) (ψ : Fin L × Fin n → ℂ) : half U w g (-s) (half U w g s ψ) = ψ := by
  funext p
  obtain ⟨a, q⟩ := p
  have hρ := half_density h g s ψ q
  have h1 : ∑ b, halfV (U q) (w q) (-s) a b * half U w g s ψ (b, q)
      = (halfV (U q) (w q) (-s) *ᵥ (halfV (U q) (w q) s *ᵥ fun b => ψ (b, q))) a * exp ((-(s * g * ∑ b, normSq (ψ (b, q))) : ℝ) * I) := by
    rw [mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [half, ← mul_assoc]; rfl
  rw [half]
  simp only
  rw [hρ, h1, mulVec_mulVec, halfV_back _ (h q).unitary (h q).back, one_mulVec, mul_assoc, ← exp_add, ← add_mul, ← ofReal_add,
    show -(s * g * ∑ b, normSq (ψ (b, q))) + -(-s * g * ∑ b, normSq (ψ (b, q))) = 0 by ring, ofReal_zero, zero_mul, exp_zero, mul_one]

/-- **A step by `−dt` undoes a step by `dt`**, with the push `g` too. -/
theorem coupled_back (h : ∀ q, Solved (V q) (U q) (w q)) (g s : ℝ) (θ : Fin n → ℝ) (ψ : Fin L × Fin n → ℂ) : step U w g (-s) (-θ) (step U w g s θ ψ) = ψ := by
  have hf : ∀ χ : Fin L × Fin n → ℂ, fly (-θ) (fly θ χ) = χ := fun χ => by
    funext p; exact congrFun (turnBins_neg θ fun q => χ (p.1, q)) p.2
  rw [step, step, half_back h, hf, half_back h]

/-! ### How far off it is -/

/-- `−iV/ħ` at each point, and `−iT/ħ` for each wave, with `v` the kinetic energies of the bins over `ħ`. -/
noncomputable def genV (V : Fin n → Matrix (Fin L) (Fin L) ℂ) : Matrix (Fin L × Fin n) (Fin L × Fin n) ℂ := blockDiagonal fun q => -I • V q
noncomputable def genFly (L : ℕ) (v : Fin n → ℝ) : Matrix (Fin L × Fin n) (Fin L × Fin n) ℂ := genT (onY (dftM n)) (onY (idftM n)) fun p => v p.2

private lemma block_mulVec (M : Fin n → Matrix (Fin L) (Fin L) ℂ) (ψ : Fin L × Fin n → ℂ) (p : Fin L × Fin n) : (blockDiagonal M *ᵥ ψ) p = ∑ b, M p.2 p.1 b * ψ (b,
    p.2) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single p.2 (fun q _ hq => by rw [blockDiagonal_apply, ite_eq_right (Ne.symm hq), zero_mul]) (fun hq => absurd (mem_univ _) hq),
      blockDiagonal_apply, ite_eq_left rfl]

lemma half_mulVec (h : ∀ q, Solved (V q) (U q) (w q)) (s : ℝ) (ψ : Fin L × Fin n → ℂ) : half U w 0 s ψ = NormedSpace.exp (s • genV V) *ᵥ ψ := by
  have e : s • genV V = blockDiagonal fun q => s • (-I • V q) := by rw [genV, ← blockDiagonal_smul]; rfl
  funext p
  rw [e, Matrix.exp_blockDiagonal, block_mulVec, half, mul_zero, zero_mul, neg_zero, ofReal_zero, zero_mul, exp_zero, mul_one]
  exact Finset.sum_congr rfl fun b _ => by rw [half_exp (h p.2), Pi.coe_exp]

lemma fly_mulVec (v : Fin n → ℝ) (dt : ℝ) (ψ : Fin L × Fin n → ℂ) : fly (fun q => -(dt * v q)) ψ = NormedSpace.exp (dt • genFly L v) *ᵥ ψ := by
  rw [genFly, exp_genT_mulVec (onY_transform (dft_transform n))]
  funext p
  rw [onY_mulVec, idftM_mulVec, fly, turnBins]
  congr 1
  funext q
  rw [turn, onY_mulVec, dftM_mulVec]

lemma genV_skew (h : ∀ q, Solved (V q) (U q) (w q)) : star (genV V) = -genV V := by
  have hV : ∀ q, (V q)ᴴ = V q := fun q => by
    have hd : (diagonal fun k => (w q k : ℂ))ᴴ = diagonal fun k => (w q k : ℂ) := by
      rw [diagonal_conjTranspose]; exact congrArg diagonal (funext fun k => conj_ofReal _)
    have := (h q).split
    rw [this, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hd, Matrix.mul_assoc]
  rw [genV, star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_neg]
  congr 1; funext q
  rw [conjTranspose_smul, hV, Pi.neg_apply, star_neg, star_def, conj_I, neg_neg, neg_smul, neg_neg]

/-- **The error of `coupled`** after `N` steps of `dt`, without `g`, against the exact motion of all waves on the grid. `V` and its eigenvalues are over `ħ` here. -/
theorem coupled_error (h : ∀ q, Solved (V q) (U q) (w q)) (v : Fin n → ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (N : ℕ) (ψ : Fin L × Fin n → ℂ) :
    len ((step U w 0 (dt / 2) fun q => -(dt * v q))^[N] ψ - NormedSpace.exp ((N * dt) • (genV V + genFly L v)) *ᵥ ψ)
      ≤ N * dt * dt ^ 2 * size (genV V) (genFly L v) * len ψ := by
  have hA := genV_skew h
  have hB : star (genFly L v) = -genFly L v := star_genT (onY_transform (dft_transform n)) _
  have hs : ∀ φ : Fin L × Fin n → ℂ, step U w 0 (dt / 2) (fun q => -(dt * v q)) φ = Strang.strang (genV V) (genFly L v) dt *ᵥ φ := fun φ => by
    rw [step, half_mulVec h, fly_mulVec, half_mulVec h, Strang.strang, mulVec_mulVec, mulVec_mulVec, mul_assoc]
  rw [iterate_mulVec hs, ← sub_mulVec]
  refine (len_mulVec_le _ ψ).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact Strang.strang_global_error (Strang.contractive_of_skewAdjoint hA) (Strang.contractive_of_skewAdjoint hB)
    (Strang.contractive_of_skewAdjoint (by rw [star_add, hA, hB, neg_add])) hdt N

end QMKitChecks.Coupled
