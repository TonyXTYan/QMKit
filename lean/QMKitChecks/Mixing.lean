/-
Masses and mixing of the matter particles, for `CKM` and `mixing` in `demos/parts/standard-model.js`: from any Yukawa matrices to masses, the neutral currents that stay as they
are, and V.
-/
import QMKitChecks.Minkowski
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Where the masses and the mixing matrix come from

The symmetry lets the Higgs field meet the three generations with any complex 3×3 matrix `Y`, one for each kind of charged fermion. In the vacuum such a term is a mass matrix
`M = vY/√2` between left-handed fields `ψ_L` and right-handed ones `ψ_R`. Turning the generations, `ψ_L → U_L ψ_L` and `ψ_R → U_R ψ_R`, makes `M` diagonal, and all that is left of
the turns is one matrix `V` with the W.

* `exists_masses` : for every complex square matrix `M` there are unitary `U_L`, `U_R` and real `m ≥ 0` with `U_L† M U_R = diag(m)`. Nothing is assumed about `M` (singular value
  decomposition).
* `turned_sum` : what turned fields do to any current: `Σ_i B(Σ_j U*_ij χ_j, Σ_k W_ik ψ_k) = Σ_jk (U†W)_jk B(χ_j, ψ_k)`.
* `neutral_stays` : so a boson that treats the generations alike (photon, Z, gluon) stays diagonal: no `s → d` at a vertex.
* `mass_term` : the mass term of the turned fields is `Σ_j m_j ψ̄_j ψ_j`, and so the Higgs, which comes with it as `1 + H/v`, does not mix the generations either.
* `quark_masses` : for any two Yukawa matrices, all of this at once, with a unitary `V = U_u† U_d` in front of the W.
* `lepton_masses` : with no mass for the neutrinos their fields may turn along with the charged leptons, and `V = 1`, which is what `mixing` in the code says.
* `mixing_unitary`, `cancel_down`, `cancel_up` : `V` is unitary, so `Σ_u V*_ud V_us = 0` for two different quarks. This is why loops with a W hardly change flavour either.
* `ckm` : the table `CKM` of the code, entry by entry. `ckm_eq_turns` : it is a product of three plane rotations with a phase in one of them, and `ckm_orthogonal`,
  `ckm_orthogonal'` : so its rows and its columns are orthonormal for any three angles and any phase, and `ckm_cancel` : the cancellation holds for the code's entries.
* `ckm_phase`, `phase_stays` : the number that tells matter from antimatter is in proportion to the sine of that phase, and no choice of phases for the quarks takes it away.
* `bar_turn` : `ψ̄ = ψ†γ⁰` turns with the conjugate matrix and takes the other projector, which is what the statements above put in for it.
-/

namespace QMKitChecks.Mixing

open Matrix Minkowski
open scoped ComplexConjugate

section Masses

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped ComplexOrder in
/-- Every square matrix is diagonal with entries `≥ 0` between two orthonormal bases. -/
theorem exists_masses (M : Matrix n n ℂ) :
    ∃ L ∈ unitaryGroup n ℂ, ∃ R ∈ unitaryGroup n ℂ, ∃ m : n → ℝ, (∀ i, 0 ≤ m i) ∧ Lᴴ * M * R = diagonal fun i => (m i : ℂ) := by
  have psd : (Mᴴ * M).PosSemidef := posSemidef_conjTranspose_mul_self M
  have hA := psd.isHermitian
  set R : Matrix n n ℂ := (hA.eigenvectorUnitary : Matrix n n ℂ) with hR
  have Rmem : R ∈ unitaryGroup n ℂ := hA.eigenvectorUnitary.2
  set l := hA.eigenvalues with hl
  have l0 : ∀ i, 0 ≤ l i := psd.eigenvalues_nonneg
  have RR : Rᴴ * R = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.1 Rmem
  have dia : (M * R)ᴴ * (M * R) = diagonal fun i => (l i : ℂ) := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have h' : Mᴴ * M = R * diagonal (fun i => (l i : ℂ)) * Rᴴ := h
    calc (M * R)ᴴ * (M * R) = Rᴴ * (Mᴴ * M) * R := by simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = (Rᴴ * R) * diagonal (fun i => (l i : ℂ)) * (Rᴴ * R) := by rw [h']; simp only [Matrix.mul_assoc]
      _ = _ := by rw [RR, Matrix.one_mul, Matrix.mul_one]
  -- the columns of `M R` are orthogonal, with lengths `√l`
  let w : n → EuclideanSpace ℂ n := fun j => WithLp.toLp 2 fun i => (M * R) i j
  have ww : ∀ i j, inner ℂ (w i) (w j) = if i = j then (l i : ℂ) else 0 := by
    intro i j
    have := congrFun (congrFun dia i) j
    rw [Matrix.mul_apply, diagonal_apply] at this
    rw [← this]
    simp [w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, conjTranspose_apply, mul_comm]
  let u : n → EuclideanSpace ℂ n := fun j => ((√(l j) : ℝ) : ℂ)⁻¹ • w j
  let s : Set n := {j | l j ≠ 0}
  have root : ∀ j, ((√(l j) : ℝ) : ℂ) * ((√(l j) : ℝ) : ℂ) = (l j : ℂ) := fun j => by exact_mod_cast Real.mul_self_sqrt (l0 j)
  have hu : Orthonormal ℂ (s.domRestrict u) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : ((√(l i) : ℝ) : ℂ) ≠ 0 := by
      simpa using fun h => hi ((Real.sqrt_eq_zero (l0 i)).1 h)
    simp only [Set.domRestrict_apply, u, inner_smul_left, inner_smul_right, ww, Subtype.mk.injEq, map_inv₀, Complex.conj_ofReal]
    split_ifs with h
    · subst h
      rw [← root i]
      field_simp
    · simp
  obtain ⟨b, hb⟩ := hu.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let L : Matrix n n ℂ := fun i j => b j i
  have LL : Lᴴ * L = 1 := by
    ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    rw [Matrix.mul_apply, Matrix.one_apply, ← this]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have key : M * R = L * diagonal fun i => ((√(l i) : ℝ) : ℂ) := by
    ext i j
    rw [mul_diagonal]
    by_cases hj : l j = 0
    · have : w j = 0 := by
        have h := ww j j
        rw [ite_eq_left rfl, hj, Complex.ofReal_zero] at h
        exact inner_self_eq_zero.1 h
      have := congrArg (fun x : EuclideanSpace ℂ n => x i) this
      simpa [w, hj] using this
    · have hj' : ((√(l j) : ℝ) : ℂ) ≠ 0 := by simpa using fun h => hj ((Real.sqrt_eq_zero (l0 j)).1 h)
      have : L i j = ((√(l j) : ℝ) : ℂ)⁻¹ * (M * R) i j := by
        change b j i = _
        rw [hb j hj]
        simp [u, w]
      rw [this]
      field_simp
  refine ⟨L, mem_unitaryGroup_iff'.2 (by simpa [star_eq_conjTranspose] using LL), R, Rmem, fun i => √(l i), fun i => Real.sqrt_nonneg _, ?_⟩
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, LL, Matrix.one_mul]

end Masses

/-! ### What the turns do to currents -/

section Turns

variable {n : Type*} [Fintype n] [DecidableEq n] {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Fields of the three generations that enter, in terms of those with a mass. -/
def turn (U : Matrix n n ℂ) (ψ : n → F) (i : n) : F := ∑ k, U i k • ψ k

/-- The same for fields that leave, with the conjugate matrix. -/
def unturn (U : Matrix n n ℂ) (χ : n → E) (i : n) : E := ∑ j, conj (U i j) • χ j

omit [DecidableEq n] in
/-- Any current between turned fields, with a matrix `Y` between the generations. -/
theorem turned_sum_between (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (U W Y : Matrix n n ℂ) (χ : n → E) (ψ : n → F) :
    ∑ i, ∑ i', Y i i' * B (unturn U χ i) (turn W ψ i') = ∑ j, ∑ k, (Uᴴ * Y * W) j k * B (χ j) (ψ k) := by
  have l : ∀ i i', Y i i' * B (unturn U χ i) (turn W ψ i') = ∑ j, ∑ k, conj (U i j) * Y i i' * W i' k * B (χ j) (ψ k) := by
    intro i i'
    simp only [turn, unturn, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have r : ∀ j k, (Uᴴ * Y * W) j k * B (χ j) (ψ k) = ∑ i, ∑ i', conj (U i j) * Y i i' * W i' k * B (χ j) (ψ k) := by
    intro j k
    simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul, RCLike.star_def]
    rw [Finset.sum_comm]
  simp only [l, r]
  have swap : ∀ f : n → n → n → n → ℂ, ∑ i, ∑ i', ∑ j, ∑ k, f i i' j k = ∑ j, ∑ k, ∑ i, ∑ i', f i i' j k := by
    intro f
    have h := Finset.sum_comm (s := (Finset.univ : Finset (n × n))) (t := (Finset.univ : Finset (n × n))) (f := fun p q => f p.1 p.2 q.1 q.2)
    simpa only [Fintype.sum_prod_type] using h
  exact swap fun i i' j k => conj (U i j) * Y i i' * W i' k * B (χ j) (ψ k)

/-- A current that treats the generations alike keeps of the two turns only their quotient `U†W`. -/
theorem turned_sum (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (U W : Matrix n n ℂ) (χ : n → E) (ψ : n → F) :
    ∑ i, B (unturn U χ i) (turn W ψ i) = ∑ j, ∑ k, (Uᴴ * W) j k * B (χ j) (ψ k) := by
  have := turned_sum_between B U W 1 χ ψ
  simpa [Matrix.one_apply] using this

/-- No neutral current changes flavour: photon, Z and gluon meet both fields of a pair that was turned alike. -/
theorem neutral_stays (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (χ : n → E) (ψ : n → F) :
    ∑ i, B (unturn U χ i) (turn U ψ i) = ∑ j, B (χ j) (ψ j) := by
  rw [turned_sum, ← star_eq_conjTranspose, mem_unitaryGroup_iff'.1 hU]
  simp [Matrix.one_apply]

/-- With the turns of `exists_masses`, the mass term is one mass for each generation. -/
theorem mass_term (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {L M R : Matrix n n ℂ} {m : n → ℂ} (h : Lᴴ * M * R = diagonal m) (χ : n → E) (ψ : n → F) :
    ∑ i, ∑ i', M i i' * B (unturn L χ i) (turn R ψ i') = ∑ j, m j * B (χ j) (ψ j) := by
  rw [turned_sum_between, h]
  simp [diagonal_apply]

/-- And its Hermitian conjugate, `ψ̄_R M† ψ_L`. -/
theorem mass_term_star (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {L M R : Matrix n n ℂ} {m : n → ℝ} (h : Lᴴ * M * R = diagonal fun i => (m i : ℂ)) (χ : n → E) (ψ : n → F) :
    ∑ i, ∑ i', Mᴴ i i' * B (unturn R χ i) (turn L ψ i') = ∑ j, m j * B (χ j) (ψ j) := by
  refine mass_term B ?_ χ ψ
  have := congrArg conjTranspose h
  simpa [conjTranspose_mul, Matrix.mul_assoc, diagonal_conjTranspose, Pi.star_def] using this

/-- What the W has in front, `V = U_u† U_d`, is unitary. -/
theorem mixing_unitary {U D : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (hD : D ∈ unitaryGroup n ℂ) : Uᴴ * D ∈ unitaryGroup n ℂ := by
  rw [← star_eq_conjTranspose]
  exact mul_mem (Unitary.star_mem hU) hD

/-- Over all up-type quarks in between, the ways from one down-type quark to another cancel. -/
theorem cancel_down {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) {d s : n} (h : d ≠ s) : ∑ u, conj (V u d) * V u s = 0 := by
  have := congrFun (congrFun (mem_unitaryGroup_iff'.1 hV) d) s
  simpa [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, h] using this

/-- And over all down-type quarks, those from one up-type quark to another. -/
theorem cancel_up {V : Matrix n n ℂ} (hV : V ∈ unitaryGroup n ℂ) {u c : n} (h : u ≠ c) : ∑ d, V u d * conj (V c d) = 0 := by
  have := congrFun (congrFun (mem_unitaryGroup_iff.1 hV) u) c
  simpa [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, h] using this

end Turns

/-- Quarks. For any two Yukawa matrices `Yu`, `Yd` and any `v` there are turns of the generations, one for both left-handed kinds each and one for each right-handed kind, after
which both mass matrices `vY/√2` are diagonal with masses `≥ 0`; the W then has the unitary matrix `V = Lu† Ld` in front, for every current `B` alike in the generations. -/
theorem quark_masses (Yu Yd : Matrix (Fin 3) (Fin 3) ℂ) (v : ℝ) :
    ∃ Lu ∈ unitaryGroup (Fin 3) ℂ, ∃ Ru ∈ unitaryGroup (Fin 3) ℂ, ∃ Ld ∈ unitaryGroup (Fin 3) ℂ, ∃ Rd ∈ unitaryGroup (Fin 3) ℂ, ∃ mu md : Fin 3 → ℝ,
      (∀ i, 0 ≤ mu i ∧ 0 ≤ md i) ∧ Luᴴ * (((v / √2 : ℝ) : ℂ) • Yu) * Ru = diagonal (fun i => (mu i : ℂ)) ∧ Ldᴴ * (((v / √2 : ℝ) : ℂ) • Yd) * Rd = diagonal (fun i => (md i : ℂ))
      ∧ Luᴴ * Ld ∈ unitaryGroup (Fin 3) ℂ
      ∧ ∀ (E F : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (u : Fin 3 → E) (d : Fin 3 → F),
        ∑ i, B (unturn Lu u i) (turn Ld d i) = ∑ j, ∑ k, (Luᴴ * Ld) j k * B (u j) (d k) := by
  obtain ⟨Lu, h1, Ru, h2, mu, h3, h4⟩ := exists_masses (((v / √2 : ℝ) : ℂ) • Yu)
  obtain ⟨Ld, k1, Rd, k2, md, k3, k4⟩ := exists_masses (((v / √2 : ℝ) : ℂ) • Yd)
  exact ⟨Lu, h1, Ru, h2, Ld, k1, Rd, k2, mu, md, fun i => ⟨h3 i, k3 i⟩, h4, k4, mixing_unitary h1 k1, fun _ _ _ _ _ _ B u d => turned_sum B Lu Ld u d⟩

/-- Leptons. Neutrinos have no mass term here, so nothing stops us from turning them along with the charged leptons: then the charged leptons have masses `≥ 0` and the W stays
inside one generation. -/
theorem lepton_masses (Ye : Matrix (Fin 3) (Fin 3) ℂ) (v : ℝ) :
    ∃ Le ∈ unitaryGroup (Fin 3) ℂ, ∃ Re ∈ unitaryGroup (Fin 3) ℂ, ∃ me : Fin 3 → ℝ,
      (∀ i, 0 ≤ me i) ∧ Leᴴ * (((v / √2 : ℝ) : ℂ) • Ye) * Re = diagonal (fun i => (me i : ℂ))
      ∧ ∀ (E F : Type) [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F] (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) (nu : Fin 3 → E) (e : Fin 3 → F),
        ∑ i, B (unturn Le nu i) (turn Le e i) = ∑ j, B (nu j) (e j) := by
  obtain ⟨Le, h1, Re, h2, me, h3, h4⟩ := exists_masses (((v / √2 : ℝ) : ℂ) • Ye)
  exact ⟨Le, h1, Re, h2, me, h3, h4, fun _ _ _ _ _ _ B nu e => neutral_stays B h1 nu e⟩

/-! ### The spinors behind it -/

/-- `ψ̄ = ψ†γ⁰`. -/
def adj (ψ : Spin → ℂ) : Spin → ℂ := star ψ ᵥ* gam 0

/-- `ψ̄` of a turned left-handed field: the conjugate matrix, and the projector for the other hand. -/
theorem bar_turn (U : Matrix (Fin 3) (Fin 3) ℂ) (ψ : Fin 3 → Spin → ℂ) (i : Fin 3) :
    adj (turn U (fun k => PL *ᵥ ψ k) i) = unturn U (fun k => adj (ψ k) ᵥ* PR) i := by
  have h : PL * gam 0 = gam 0 * PR := by
    simp [gam, slash_PR]
  have hP : PLᴴ = PL := by simp [PL, fromBlocks_conjTranspose]
  have one : ∀ φ, adj (PL *ᵥ φ) = adj φ ᵥ* PR := fun φ => by rw [adj, adj, star_mulVec, hP, vecMul_vecMul, vecMul_vecMul, h]
  simp only [turn, unturn, ← one]
  simp only [adj, star_sum, star_smul, Matrix.sum_vecMul, smul_vecMul, RCLike.star_def]

/-- The same for a right-handed one. -/
theorem bar_turn_right (U : Matrix (Fin 3) (Fin 3) ℂ) (ψ : Fin 3 → Spin → ℂ) (i : Fin 3) :
    adj (turn U (fun k => PR *ᵥ ψ k) i) = unturn U (fun k => adj (ψ k) ᵥ* PL) i := by
  have h : PR * gam 0 = gam 0 * PL := by
    simp [gam, slash_PL]
  have hP : PRᴴ = PR := by simp [PR, fromBlocks_conjTranspose]
  have one : ∀ φ, adj (PR *ᵥ φ) = adj φ ᵥ* PL := fun φ => by rw [adj, adj, star_mulVec, hP, vecMul_vecMul, vecMul_vecMul, h]
  simp only [turn, unturn, ← one]
  simp only [adj, star_sum, star_smul, Matrix.sum_vecMul, smul_vecMul, RCLike.star_def]

/-! ### The table in the code -/

open ComplexConjugate in
/-- `CKM` in `standard-model.js`, rows u, c, t and columns d, s, b, from the sines and cosines of the three angles and `z = e^{iδ}` with the phase `δ`. The code writes each entry as a real
and an imaginary part. -/
def ckm (s12 c12 s23 c23 s13 c13 : ℝ) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![c12 * c13, s12 * c13, s13 * conj z;
     -s12 * c23 - c12 * s23 * s13 * z, c12 * c23 - s12 * s23 * s13 * z, s23 * c13;
     s12 * s23 - c12 * c23 * s13 * z, -c12 * s23 - s12 * c23 * s13 * z, c23 * c13]

open ComplexConjugate in
/-- It is a rotation of generations 1 and 2, then one of 1 and 3 with the phase in it, then one of 2 and 3. -/
theorem ckm_eq_turns (s12 c12 s23 c23 s13 c13 : ℝ) (z : ℂ) :
    ckm s12 c12 s23 c23 s13 c13 z
      = !![1, 0, 0; 0, (c23 : ℂ), s23; 0, -s23, c23] * !![(c13 : ℂ), 0, s13 * conj z; 0, 1, 0; -s13 * z, 0, c13] * !![(c12 : ℂ), s12, 0; -s12, c12, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ckm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

variable {s12 c12 s23 c23 s13 c13 : ℝ} {z : ℂ}

open ComplexConjugate in
/-- The columns are orthonormal, whatever the angles and the phase are. -/
theorem ckm_orthogonal (h12 : s12 ^ 2 + c12 ^ 2 = 1) (h23 : s23 ^ 2 + c23 ^ 2 = 1) (h13 : s13 ^ 2 + c13 ^ 2 = 1) (hz : conj z * z = 1) :
    (ckm s12 c12 s23 c23 s13 c13 z)ᴴ * ckm s12 c12 s23 c23 s13 c13 z = 1 := by
  have t : ∀ {s c : ℝ}, s ^ 2 + c ^ 2 = 1 → (s : ℂ) * s + c * c = 1 := fun h => by rw [← sq, ← sq]; exact_mod_cast h
  have a : (!![1, 0, 0; 0, (c23 : ℂ), s23; 0, -s23, c23])ᴴ * !![1, 0, 0; 0, (c23 : ℂ), s23; 0, -s23, c23] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> first | ring1 | linear_combination t h23
  have b : (!![(c13 : ℂ), 0, s13 * conj z; 0, 1, 0; -s13 * z, 0, c13])ᴴ * !![(c13 : ℂ), 0, s13 * conj z; 0, 1, 0; -s13 * z, 0, c13] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> first | ring1 | linear_combination t h13 + (s13 : ℂ) * s13 * hz
  have c : (!![(c12 : ℂ), s12, 0; -s12, c12, 0; 0, 0, 1])ᴴ * !![(c12 : ℂ), s12, 0; -s12, c12, 0; 0, 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> first | ring1 | linear_combination t h12
  rw [ckm_eq_turns, conjTranspose_mul, conjTranspose_mul]
  generalize !![1, 0, 0; 0, (c23 : ℂ), s23; 0, -s23, c23] = A at *
  generalize !![(c13 : ℂ), 0, s13 * conj z; 0, 1, 0; -s13 * z, 0, c13] = B at *
  generalize !![(c12 : ℂ), s12, 0; -s12, c12, 0; 0, 0, 1] = C at *
  calc Cᴴ * (Bᴴ * Aᴴ) * (A * B * C) = Cᴴ * (Bᴴ * (Aᴴ * A) * B) * C := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [a, Matrix.mul_one, b, Matrix.mul_one, c]

open ComplexConjugate in
/-- And so are the rows. -/
theorem ckm_orthogonal' (h12 : s12 ^ 2 + c12 ^ 2 = 1) (h23 : s23 ^ 2 + c23 ^ 2 = 1) (h13 : s13 ^ 2 + c13 ^ 2 = 1) (hz : conj z * z = 1) :
    ckm s12 c12 s23 c23 s13 c13 z * (ckm s12 c12 s23 c23 s13 c13 z)ᴴ = 1 :=
  mul_eq_one_comm.1 (ckm_orthogonal h12 h23 h13 hz)

open ComplexConjugate in
/-- What tells matter from antimatter: `Im(V_us V_cb V_ub* V_cs*) = s₁₂c₁₂ s₂₃c₂₃ s₁₃c₁₃² sin δ`, Jarlskog's number. Without the phase it is 0. -/
theorem ckm_phase (s12 c12 s23 c23 s13 c13 : ℝ) (z : ℂ) : let V := ckm s12 c12 s23 c23 s13 c13 z
    (V 0 1 * V 1 2 * conj (V 0 2) * conj (V 1 1)).im = s12 * c12 * s23 * c23 * s13 * c13 ^ 2 * z.im := by
  intro V
  have e : V 0 1 * V 1 2 * conj (V 0 2) * conj (V 1 1)
      = ((s12 * c12 * s23 * c23 * s13 * c13 ^ 2 : ℝ) : ℂ) * z - ((s12 ^ 2 * s23 ^ 2 * s13 ^ 2 * c13 ^ 2 * Complex.normSq z : ℝ) : ℂ) := by
    simp only [V, ckm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    push_cast
    rw [← Complex.mul_conj]
    ring
  rw [e, Complex.sub_im, Complex.im_ofReal_mul, Complex.ofReal_im, sub_zero]

open ComplexConjugate in
/-- And no choice of phases for the quark fields changes it, for any mixing matrix. -/
theorem phase_stays (V : Matrix (Fin 3) (Fin 3) ℂ) (α β : Fin 3 → ℂ) (hα : ∀ i, conj (α i) * α i = 1) (hβ : ∀ i, conj (β i) * β i = 1) (i j k l : Fin 3) :
    let U := fun i j => conj (α i) * V i j * β j
    U i j * U k l * conj (U i l) * conj (U k j) = V i j * V k l * conj (V i l) * conj (V k j) := by
  intro U
  simp only [U, map_mul, Complex.conj_conj]
  linear_combination (V i j * V k l * conj (V i l) * conj (V k j)) * ((conj (α k) * α k) * (conj (β j) * β j) * (conj (β l) * β l) * hα i
    + (conj (β j) * β j) * (conj (β l) * β l) * hα k + (conj (β l) * β l) * hβ j + hβ l)

/-- The table as the code fills it, each cosine from its sine, with the measured angles and the measured phase. -/
noncomputable def codeCkm : Matrix (Fin 3) (Fin 3) ℂ :=
  ckm 0.22501 (√(1 - 0.22501 ^ 2)) 0.04183 (√(1 - 0.04183 ^ 2)) 0.003732 (√(1 - 0.003732 ^ 2)) ⟨Real.cos 1.147, Real.sin 1.147⟩

theorem codeCkm_orthogonal : codeCkmᴴ * codeCkm = 1 ∧ codeCkm * codeCkmᴴ = 1 := by
  have h : ∀ s : ℝ, s ^ 2 ≤ 1 → s ^ 2 + √(1 - s ^ 2) ^ 2 = 1 := fun s hs => by rw [Real.sq_sqrt (by linarith)]; ring
  have e : (starRingEnd ℂ) ⟨Real.cos 1.147, Real.sin 1.147⟩ * ⟨Real.cos 1.147, Real.sin 1.147⟩ = 1 := by
    apply Complex.ext
    · simp [Complex.mul_re]; linear_combination Real.sin_sq_add_cos_sq 1.147
    · simp [Complex.mul_im]; ring
  exact ⟨ckm_orthogonal (h _ (by norm_num)) (h _ (by norm_num)) (h _ (by norm_num)) e, ckm_orthogonal' (h _ (by norm_num)) (h _ (by norm_num)) (h _ (by norm_num)) e⟩

open ComplexConjugate in
/-- `V_ud* V_us + V_cd* V_cs + V_td* V_ts = 0` for the entries as they are in the code. -/
theorem ckm_cancel : conj (codeCkm 0 0) * codeCkm 0 1 + conj (codeCkm 1 0) * codeCkm 1 1 + conj (codeCkm 2 0) * codeCkm 2 1 = 0 := by
  have := congrFun (congrFun codeCkm_orthogonal.1 0) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_three] using this

/-- The table is one of the `V` that `quark_masses` can give. -/
theorem codeCkm_unitary : codeCkm ∈ unitaryGroup (Fin 3) ℂ := by
  rw [mem_unitaryGroup_iff']; exact codeCkm_orthogonal.1

end QMKitChecks.Mixing
