/-
The electroweak half of the Standard Model, for `strengths` and `PARTICLES` in `demos/parts/standard-model.js`: photon, W and Z out of SU(2) × U(1), their masses, the Higgs,
charges and G_F.
-/
import QMKitChecks.Minkowski
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# From SU(2) × U(1) to photon, W, Z and Higgs

The Lagrangian has two couplings `g`, `g'` and `D_μ = ∂_μ + i g W^i_μ τ^i/2 + i g' (Y/2) B_μ`, and a doublet `Φ` with `Y = 1` and the potential `λ(|Φ|² − v²/2)²`. The mass
eigenstates are

`W^± = (W¹ ∓ i W²)/√2`,  `Z = cos θ W³ − sin θ B`,  `A = sin θ W³ + cos θ B`,  with `cos θ = g/√(g² + g'²)` and `sin θ = g'/√(g² + g'²)`.

With these signs `D` contains `+i e Q A`, matter meets the Z with `−(i g/cos θ)(T₃ − Q sin²θ)`, and the W carries `+e` into the vertices with a photon, as in the lab's guide.

* `coupling_eq` : for every hypercharge, `g W^iτ^i/2 + g'(Y/2)B = (g/√2)(W⁺τ⁺ + W⁻τ⁻) + e Q A + (g/cos θ)(T₃ − Q sin²θ) Z` with `Q = T₃ + Y/2` and `e = g sin θ = g' cos θ`
  (`e_eq`, `e_eq'`).
* `charges_fit` : `Q = T₃ + Y/2` for every particle of the lab's table, left- and right-handed parts each on their own; `yukawa_neutral` : the terms that give matter its mass have
  no hypercharge.
* `covariant` : `Φ → UΦ` with `U` different at every point changes `DΦ` into `U DΦ`, if the fields change as they should. `unitary_gauge` : an SU(2) matrix turns `(0, |Φ|)` into
  any `Φ` there is. So we may take `Φ = (0, (v + H)/√2)` everywhere.
* `potential_min` : the potential is least exactly where `|Φ|² = v²/2`. `potential_mu` : it is `−μ²|Φ|² + λ|Φ|⁴` up to a constant. `potential_eq` : it gives the Higgs
  `m_H² = 2λv²` and the terms `(m_H²/2v)H³ + (m_H²/8v²)H⁴`.
* `kinetic_eq` : `|DΦ|² = ½(∂H)² + m_W² W⁺·W⁻ (1 + H/v)² + ½ m_Z² Z·Z (1 + H/v)²` with `m_W = gv/2` and `m_Z = √(g² + g'²) v/2 = m_W/cos θ` (`mZ_eq`). The photon is not in it: it
  has no mass.
* `unbroken` : among all generators, just the multiples of the electric charge leave the vacuum as it is.
* `low_energy` : a W that carries little momentum acts as Fermi's four-fermion term with `G_F/√2 = g²/8m_W²`, and `vev_eq` : so `v = 1/√(√2 G_F)`, which is `VEV` in the code.
* `strengths_fit` : `strengths("weak")` in the code gives back exactly `g`, `cos θ`, `sin²θ`, `e` and `g/cos θ` of this Lagrangian. `strengths_exist` : and for any `v > 0` and
  `0 < m_W < m_Z` there is one.
-/

namespace QMKitChecks.Electroweak

open Matrix Minkowski
open scoped ComplexConjugate

/-- The numbers in the Lagrangian of SU(2) × U(1) with a Higgs doublet: `g`, `g'`, `v` and `λ`. -/
structure Weak where
  g : ℝ
  gp : ℝ
  v : ℝ
  lam : ℝ
  g_pos : 0 < g
  gp_pos : 0 < gp
  v_pos : 0 < v
  lam_pos : 0 < lam

namespace Weak

variable (k : Weak)

/-- `√(g² + g'²)`, the coupling of the Z, `gz` in the code. -/
noncomputable def gz : ℝ := √(k.g ^ 2 + k.gp ^ 2)
/-- `cos θ` and `sin θ` of the weak angle. -/
noncomputable def cos : ℝ := k.g / k.gz
noncomputable def sin : ℝ := k.gp / k.gz
/-- The electric charge of the positron. -/
noncomputable def e : ℝ := k.g * k.gp / k.gz
noncomputable def mW : ℝ := k.g * k.v / 2
noncomputable def mZ : ℝ := k.gz * k.v / 2
noncomputable def mH : ℝ := √(2 * k.lam) * k.v

theorem gz_pos : 0 < k.gz := Real.sqrt_pos.2 (by have := k.g_pos; have := k.gp_pos; positivity)
theorem cos_pos : 0 < k.cos := div_pos k.g_pos k.gz_pos
theorem sin_pos : 0 < k.sin := div_pos k.gp_pos k.gz_pos
theorem mW_pos : 0 < k.mW := by have := k.g_pos; have := k.v_pos; unfold mW; positivity
theorem mZ_pos : 0 < k.mZ := by have := k.gz_pos; have := k.v_pos; unfold mZ; positivity
theorem gz_sq : k.gz ^ 2 = k.g ^ 2 + k.gp ^ 2 := Real.sq_sqrt (by positivity)
theorem g_eq : k.g = k.gz * k.cos := by have := k.gz_pos; unfold cos; field_simp
theorem gp_eq : k.gp = k.gz * k.sin := by have := k.gz_pos; unfold sin; field_simp
theorem cos_sin : k.cos ^ 2 + k.sin ^ 2 = 1 := by
  have := k.gz_pos; have h := k.gz_sq; unfold cos sin; field_simp; linarith
/-- `e = g sin θ`. -/
theorem e_eq : k.e = k.g * k.sin := by unfold e sin; ring
/-- `e = g' cos θ`. -/
theorem e_eq' : k.e = k.gp * k.cos := by unfold e cos; ring
/-- `g/cos θ = √(g² + g'²)`. -/
theorem gz_eq : k.gz = k.g / k.cos := by have := k.gz_pos; have := k.g_pos; unfold cos; field_simp
/-- The Z is heavier than the W by `1/cos θ`. -/
theorem mZ_eq : k.mZ = k.mW / k.cos := by have := k.gz_pos; have := k.g_pos; unfold mZ mW cos; field_simp
theorem mH_sq : k.mH ^ 2 = 2 * k.lam * k.v ^ 2 := by unfold mH; rw [mul_pow, Real.sq_sqrt (by have := k.lam_pos; positivity)]

end Weak

variable (k : Weak)

/-! ### Which fields the photon, the W and the Z are -/

/-- The Pauli matrices. -/
def tau : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- `g W^i τ^i/2 + g' (Y/2) B` for the four numbers `W^i`, `B` that the fields have at one point for one index `μ`. -/
noncomputable def coupling (Y : ℂ) (W : Fin 3 → ℂ) (B : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (∑ i, (k.g * W i / 2) • tau i) + (k.gp * (Y / 2) * B) • 1

/-- `√2`, among the complex numbers. -/
noncomputable def r2 : ℂ := (√2 : ℝ)
theorem r2_sq : r2 ^ 2 = 2 := by unfold r2; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
theorem r2_ne : r2 ≠ 0 := fun h => by have := r2_sq; simp [h] at this

/-- `W⁺ = (W¹ − i W²)/√2`: it takes a W⁺ away, or brings a W⁻. -/
noncomputable def plus {E : Type*} [AddCommGroup E] [Module ℂ E] (W : Fin 3 → E) : E := r2⁻¹ • (W 0 - Complex.I • W 1)
/-- `W⁻ = (W¹ + i W²)/√2`. -/
noncomputable def minus {E : Type*} [AddCommGroup E] [Module ℂ E] (W : Fin 3 → E) : E := r2⁻¹ • (W 0 + Complex.I • W 1)
/-- `Z = cos θ W³ − sin θ B`. -/
noncomputable def zed {E : Type*} [AddCommGroup E] [Module ℂ E] (W : Fin 3 → E) (B : E) : E := (k.cos : ℂ) • W 2 - (k.sin : ℂ) • B
/-- `A = sin θ W³ + cos θ B`. -/
noncomputable def photon {E : Type*} [AddCommGroup E] [Module ℂ E] (W : Fin 3 → E) (B : E) : E := (k.sin : ℂ) • W 2 + (k.cos : ℂ) • B

/-- The way back: `W¹`, `W²`, `W³` from those with a mass. -/
noncomputable def threeW {E : Type*} [AddCommGroup E] [Module ℂ E] (p m z a : E) : Fin 3 → E :=
  ![r2⁻¹ • (p + m), (Complex.I * r2⁻¹) • (p - m), (k.cos : ℂ) • z + (k.sin : ℂ) • a]
/-- And `B`. -/
noncomputable def theB {E : Type*} [AddCommGroup E] [Module ℂ E] (z a : E) : E := (k.cos : ℂ) • a - (k.sin : ℂ) • z

theorem cos_sin_complex : (k.cos : ℂ) ^ 2 + (k.sin : ℂ) ^ 2 = 1 := by exact_mod_cast k.cos_sin
theorem g_complex : (k.g : ℂ) = k.gz * k.cos := by exact_mod_cast k.g_eq
theorem gp_complex : (k.gp : ℂ) = k.gz * k.sin := by exact_mod_cast k.gp_eq
theorem e_complex : (k.e : ℂ) = k.gz * k.cos * k.sin := by exact_mod_cast (by rw [k.e_eq, k.g_eq] : k.e = k.gz * k.cos * k.sin)
theorem v_complex : (k.v : ℂ) ≠ 0 := by exact_mod_cast k.v_pos.ne'

/-- The two descriptions are one and the same: four fields go over into four and back. -/
theorem there_and_back {E : Type*} [AddCommGroup E] [Module ℂ E] (p m z a : E) :
    plus (threeW k p m z a) = p ∧ minus (threeW k p m z a) = m ∧ zed k (threeW k p m z a) (theB k z a) = z ∧ photon k (threeW k p m z a) (theB k z a) = a := by
  have h := cos_sin_complex k
  have r : r2⁻¹ * r2⁻¹ = 1 / 2 := by rw [← mul_inv, ← sq, r2_sq]; norm_num
  have i := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [plus, minus, zed, photon, threeW, theB, cons_val]
  · linear_combination (norm := module) (2 * r - r2⁻¹ * r2⁻¹ * i) • p + (r2⁻¹ * r2⁻¹ * i) • m
  · linear_combination (norm := module) (r2⁻¹ * r2⁻¹ * i) • p + (2 * r - r2⁻¹ * r2⁻¹ * i) • m
  · linear_combination (norm := module) h • z
  · linear_combination (norm := module) h • a

theorem back_and_there {E : Type*} [AddCommGroup E] [Module ℂ E] (W : Fin 3 → E) (B : E) :
    threeW k (plus W) (minus W) (zed k W B) (photon k W B) = W ∧ theB k (zed k W B) (photon k W B) = B := by
  have h := cos_sin_complex k
  have r : r2⁻¹ * r2⁻¹ = 1 / 2 := by rw [← mul_inv, ← sq, r2_sq]; norm_num
  have i := Complex.I_mul_I
  constructor
  · funext j
    fin_cases j <;> simp only [plus, minus, zed, photon, threeW, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val]
    · linear_combination (norm := module) (2 * r) • W 0
    · linear_combination (norm := module) (-2 * r2⁻¹ * r2⁻¹ * i + 2 * r) • W 1
    · linear_combination (norm := module) h • W 2
  · simp only [zed, photon, theB]
    linear_combination (norm := module) h • B

/-- `T₃` on a doublet. -/
noncomputable def T3 : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • tau 2
/-- The electric charge, `Q = T₃ + Y/2`. -/
noncomputable def Q (Y : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := T3 + (Y / 2) • 1
/-- `τ⁺` lifts the lower half of a doublet to the upper one, `τ⁻` the other way. -/
def up : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def down : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- **What a doublet of hypercharge `Y` feels.** The photon has `+eQ` and the Z `(g/cos θ)(T₃ − Q sin²θ)`, and the W turns one half into the other. -/
theorem coupling_eq (Y : ℂ) (W : Fin 3 → ℂ) (B : ℂ) :
    coupling k Y W B = (k.g / r2 * plus W) • up + (k.g / r2 * minus W) • down + (k.e * photon k W B) • Q Y + (k.gz * zed k W B) • (T3 - (k.sin ^ 2 : ℂ) • Q Y) := by
  have h := cos_sin_complex k
  have hr : (r2⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, r2_sq]; norm_num
  rw [coupling, Fin.sum_univ_three, e_complex, g_complex, gp_complex]
  simp only [plus, minus, zed, photon, T3, Q, up, down, tau, cons_val, smul_eq_mul, div_eq_mul_inv (_ : ℂ) r2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination (-(k.gz * k.sin * (1 / 2 + Y / 2) * B)) * h
  · linear_combination (-(k.gz * k.cos * (W 0 - Complex.I * W 1))) * hr
  · linear_combination (-(k.gz * k.cos * (W 0 + Complex.I * W 1))) * hr
  · linear_combination (-(k.gz * k.sin * (-1 / 2 + Y / 2) * B)) * h

/-- The same for something without isospin, as all right-handed matter: `Q = Y/2`, and the Z has only `−Q sin²θ`. -/
theorem coupling_singlet (Y : ℂ) (W : Fin 3 → ℂ) (B : ℂ) :
    k.gp * (Y / 2) * B = k.e * (Y / 2) * photon k W B + k.gz * (0 - Y / 2 * k.sin ^ 2) * zed k W B := by
  rw [e_complex, gp_complex]
  simp only [zed, photon, smul_eq_mul]
  linear_combination (-(k.gz * k.sin * Y / 2 * B)) * cos_sin_complex k

/-! ### The charges in the lab's table -/

/-- What `PARTICLES` in the code says of a kind of matter: `Q`, `T₃` of the left-handed part, and the hypercharges of both. The code gives neutrinos no right-handed part. -/
structure Kind where
  Q : ℚ
  T3 : ℚ
  YL : ℚ
  YR : Option ℚ

/-- `quark(…, up)`, `quark(…, down)`, `neutrino` and `lepton`, which make all twelve. -/
def upQuark : Kind := ⟨2 / 3, 1 / 2, 1 / 3, some (4 / 3)⟩
def downQuark : Kind := ⟨-1 / 3, -1 / 2, 1 / 3, some (-2 / 3)⟩
def neutrino : Kind := ⟨0, 1 / 2, -1, none⟩
def lepton : Kind := ⟨-1, -1 / 2, -1, some (-2)⟩
def kinds : List Kind := [upQuark, downQuark, neutrino, lepton]

/-- `Q = T₃ + Y/2` on the left, and `Q = 0 + Y/2` on the right where there is one. -/
theorem charges_fit : ∀ f ∈ kinds, f.Q = f.T3 + f.YL / 2 ∧ ∀ y ∈ f.YR, f.Q = 0 + y / 2 := by
  simp [kinds, upQuark, downQuark, neutrino, lepton]; norm_num

/-- The two halves of a doublet have the same hypercharge, and `T₃ = ±½`. -/
theorem doublets_fit : upQuark.YL = downQuark.YL ∧ neutrino.YL = lepton.YL ∧ upQuark.T3 = 1 / 2 ∧ downQuark.T3 = -1 / 2 ∧ neutrino.T3 = 1 / 2 ∧ lepton.T3 = -1 / 2 := by
  simp [upQuark, downQuark, neutrino, lepton]

/-- The bosons too: `Q = T₃ + Y/2` with `Y = 0` for the W (`Q = 1`, `T₃ = 1`) and `Y = 1` for the Higgs (`Q = 0`, `T₃ = −½`), the hypercharge of the doublet it is part of. -/
theorem bosons_fit : (1 : ℚ) = 1 + 0 / 2 ∧ (0 : ℚ) = -1 / 2 + 1 / 2 := by norm_num

/-- `q̄_L Φ d_R`, `q̄_L Φ̃ u_R` and `l̄_L Φ e_R` have no hypercharge in all, with `Y = 1` for `Φ` and `−1` for `Φ̃`. So these terms are allowed. -/
theorem yukawa_neutral : (∀ y ∈ downQuark.YR, -downQuark.YL + 1 + y = 0) ∧ (∀ y ∈ upQuark.YR, -upQuark.YL - 1 + y = 0) ∧ ∀ y ∈ lepton.YR, -lepton.YL + 1 + y = 0 := by
  simp [upQuark, downQuark, lepton]; norm_num

/-! ### The Higgs doublet -/

/-- `D_μΦ`, from `Φ` and `∂_μΦ` at a point and the matrix `G = g W^i_μ τ^i/2 + g'(Y/2) B_μ` there. -/
noncomputable def deriv (G : Matrix (Fin 2) (Fin 2) ℂ) (Φ dΦ : Fin 2 → ℂ) : Fin 2 → ℂ := dΦ + Complex.I • (G *ᵥ Φ)

/-- Turn `Φ` by a unitary `U` that is different at every point, with the slope `dU`, and let `G` go over into `U G U† + i (∂U) U†`. Then `DΦ` turns like `Φ` itself, so `|DΦ|²`
stays what it was. -/
theorem covariant (G U dU : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) (Φ dΦ : Fin 2 → ℂ) :
    deriv (U * G * Uᴴ + Complex.I • (dU * Uᴴ)) (U *ᵥ Φ) (dU *ᵥ Φ + U *ᵥ dΦ) = U *ᵥ deriv G Φ dΦ := by
  have a : (U * G * Uᴴ + Complex.I • (dU * Uᴴ)) *ᵥ (U *ᵥ Φ) = U *ᵥ (G *ᵥ Φ) + Complex.I • (dU *ᵥ Φ) := by
    rw [mulVec_mulVec, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc _ Uᴴ, Matrix.mul_assoc dU, hU, Matrix.mul_one, Matrix.mul_one, add_mulVec, smul_mulVec, mulVec_mulVec]
  rw [deriv, deriv, a, mulVec_add, mulVec_smul, smul_add, smul_smul, Complex.I_mul_I]
  module

/-- `|Φ|²` does not change under such a turn. -/
theorem norm_turned (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) (Φ : Fin 2 → ℂ) : star (U *ᵥ Φ) ⬝ᵥ (U *ᵥ Φ) = star Φ ⬝ᵥ Φ := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]

/-- `|Φ|²` as a real number. -/
def size (Φ : Fin 2 → ℂ) : ℝ := Complex.normSq (Φ 0) + Complex.normSq (Φ 1)

theorem size_eq (Φ : Fin 2 → ℂ) : (size Φ : ℂ) = star Φ ⬝ᵥ Φ := by
  simp [size, dotProduct, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self]

/-- **Unitary gauge.** Every doublet is an SU(2) matrix times `(0, |Φ|)`. So whichever way the vacuum points, and whatever the field does, we can turn it to this form at every
point. -/
theorem unitary_gauge (Φ : Fin 2 → ℂ) : ∃ U ∈ specialUnitaryGroup (Fin 2) ℂ, Φ = U *ᵥ ![0, ((√(size Φ) : ℝ) : ℂ)] := by
  by_cases h : size Φ = 0
  · have h0 : Φ 0 = 0 := Complex.normSq_eq_zero.1 (le_antisymm (by have := Complex.normSq_nonneg (Φ 1); unfold size at h; linarith) (Complex.normSq_nonneg _))
    have h1 : Φ 1 = 0 := Complex.normSq_eq_zero.1 (le_antisymm (by have := Complex.normSq_nonneg (Φ 0); unfold size at h; linarith) (Complex.normSq_nonneg _))
    refine ⟨1, one_mem _, ?_⟩
    funext i
    fin_cases i <;> simp [h, h0, h1]
  · have pos : 0 < size Φ := lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) (Ne.symm h)
    set n : ℂ := ((√(size Φ) : ℝ) : ℂ) with hn
    have n0 : n ≠ 0 := by rw [hn]; exact_mod_cast (Real.sqrt_pos.2 pos).ne'
    have nn : n * n = conj (Φ 0) * Φ 0 + conj (Φ 1) * Φ 1 := by
      rw [hn, ← Complex.ofReal_mul, Real.mul_self_sqrt pos.le, size, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    have cn : conj n = n := Complex.conj_ofReal _
    refine ⟨!![conj (Φ 1) / n, Φ 0 / n; -conj (Φ 0) / n, Φ 1 / n], ?_, ?_⟩
    · rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
      constructor
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, cn] <;> field_simp <;> first | ring1 | linear_combination -nn
      · rw [det_fin_two_of]
        field_simp
        linear_combination -nn
    · funext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp

/-- The doublet in unitary gauge. -/
noncomputable def vac (φ : ℂ) : Fin 2 → ℂ := ![0, φ / r2]

/-- The potential `λ(|Φ|² − v²/2)²`. -/
noncomputable def potential (Φ : Fin 2 → ℂ) : ℝ := k.lam * (size Φ - k.v ^ 2 / 2) ^ 2

/-- It is nowhere below 0, and 0 exactly where `|Φ|² = v²/2`. -/
theorem potential_min (Φ : Fin 2 → ℂ) : 0 ≤ potential k Φ ∧ (potential k Φ = 0 ↔ size Φ = k.v ^ 2 / 2) := by
  have := k.lam_pos
  refine ⟨by unfold potential; positivity, ?_⟩
  rw [potential, mul_eq_zero, or_iff_right this.ne', sq_eq_zero_iff, sub_eq_zero]

/-- The other way to write it, `−μ²|Φ|² + λ|Φ|⁴` with `μ² = λv²`, differs by a constant. -/
theorem potential_mu (Φ : Fin 2 → ℂ) : potential k Φ = -(k.lam * k.v ^ 2) * size Φ + k.lam * size Φ ^ 2 + k.lam * k.v ^ 4 / 4 := by
  unfold potential; ring

theorem size_vac (x : ℝ) : size (vac x) = x ^ 2 / 2 := by
  have : (vac x) 1 = ((x / √2 : ℝ) : ℂ) := by simp [vac, r2]
  rw [size, this, Complex.normSq_ofReal, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
  simp [vac]; ring

/-- The vacuum `(0, v/√2)` is at the minimum. -/
theorem vac_min : potential k (vac k.v) = 0 := (potential_min k _).2.2 (size_vac _)

/-- **The Higgs' mass, and how it meets itself**: in the Lagrangian, with a minus sign, `−½m_H²H² − (m_H²/2v)H³ − (m_H²/8v²)H⁴` with `m_H² = 2λv²`. -/
theorem potential_eq (H : ℝ) : potential k (vac ((k.v + H : ℝ) : ℂ)) = k.mH ^ 2 / 2 * H ^ 2 + k.mH ^ 2 / (2 * k.v) * H ^ 3 + k.mH ^ 2 / (8 * k.v ^ 2) * H ^ 4 := by
  have := k.v_pos
  rw [potential, size_vac, k.mH_sq]
  field_simp
  ring

/-! ### Masses of W and Z -/

/-- `(D_μΦ)_a` for `Φ = (0, (v+H)/√2)`, whose hypercharge is 1. `h` is `v + H` and `dH` its slope. -/
theorem deriv_vac (W : Fin 3 → ℂ) (B h dH : ℂ) :
    deriv (coupling k 1 W B) (vac h) (vac dH) = ![Complex.I * (k.g / 2 * plus W * h), (dH - Complex.I * (k.gz / 2 * zed k W B * h)) / r2] := by
  have r := r2_sq
  have r0 := r2_ne
  have c := cos_sin_complex k
  have e : ∀ x : ℂ, x / r2 / r2 = x / 2 := fun x => by rw [div_div, ← sq, r]
  rw [coupling_eq]
  simp only [deriv, vac, Q, T3, up, down, tau, cons_val]
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  · rw [show (k.g : ℂ) / r2 * plus W * (h / r2) = k.g * plus W * h / r2 / r2 by ring, e]
    ring
  · ring

/-- The product of two covariant slopes, `(D_μΦ)†(D^μΦ)`, one entry of the slopes for each `μ`. -/
noncomputable def square (D : Fin 4 → Fin 2 → ℂ) : ℂ := ∑ μ, eta μ * (star (D μ) ⬝ᵥ D μ)

/-- **`|DΦ|²` in unitary gauge**, for any real fields `W^i`, `B`, `H`: the W and the Z have got masses, each comes with the Higgs as `(1 + H/v)²`, and nothing is left of the
photon. -/
theorem kinetic_eq (W : Fin 3 → Fin 4 → ℝ) (B dH : Fin 4 → ℝ) (H : ℝ) :
    let W' : Fin 3 → Vec := fun i μ => W i μ
    let B' : Vec := fun μ => B μ
    let slope : Vec := fun μ => dH μ
    square (fun μ => deriv (coupling k 1 (fun i => W' i μ) (B' μ)) (vac (k.v + H)) (vac (slope μ)))
      = 1 / 2 * dot slope slope + k.mW ^ 2 * dot (plus W') (minus W') * (1 + H / k.v) ^ 2 + 1 / 2 * k.mZ ^ 2 * dot (zed k W' B') (zed k W' B') * (1 + H / k.v) ^ 2 := by
  intro W' B' slope
  have hv := v_complex k
  have cr : conj r2 = r2 := Complex.conj_ofReal _
  have hr : r2⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, r2_sq]; norm_num
  have key : ∀ μ, star (deriv (coupling k 1 (fun i => W' i μ) (B' μ)) (vac (k.v + H)) (vac (slope μ))) ⬝ᵥ deriv (coupling k 1 (fun i => W' i μ) (B' μ))
      (vac (k.v + H)) (vac (slope μ))
      = 1 / 2 * (slope μ * slope μ) + k.g ^ 2 / 4 * (plus W' μ * minus W' μ) * (k.v + H) ^ 2 + k.gz ^ 2 / 8 * (zed k W' B' μ * zed k W' B' μ) * (k.v + H) ^ 2 := by
    intro μ
    rw [deriv_vac]
    have a : conj (plus W' μ) = minus W' μ := by
      simp [plus, minus, W', cr]
    have b : conj (zed k W' B' μ) = zed k W' B' μ := by simp [zed, W', B']
    have a' : (plus fun i => W' i μ) = plus W' μ := by simp [plus]
    have b' : zed k (fun i => W' i μ) (B' μ) = zed k W' B' μ := by simp [zed]
    have s : conj (slope μ) = slope μ := Complex.conj_ofReal _
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, cons_val, RCLike.star_def, map_mul, map_div₀, map_sub, map_add, Complex.conj_I, Complex.conj_ofReal, a, b, a', b', s,
        cr, map_ofNat,
      div_eq_mul_inv (_ : ℂ) r2, map_inv₀]
    linear_combination (slope μ * slope μ - Complex.I * Complex.I * (k.gz / 2 * zed k W' B' μ * (k.v + H)) ^ 2) * hr
      - (k.g ^ 2 / 4 * (plus W' μ * minus W' μ) * (k.v + H) ^ 2 + (k.gz / 2 * zed k W' B' μ * (k.v + H)) ^ 2 / 2) * Complex.I_mul_I
  simp only [square, key]
  rw [dot_eq_sum, dot_eq_sum, dot_eq_sum]
  simp only [Fin.sum_univ_four, Weak.mW, Weak.mZ]
  push_cast
  field_simp
  ring

/-- **Which part of the symmetry is left.** A generator `a_i τ^i/2 + b Y/2` leaves the vacuum `(0, v/√2)` alone if and only if it is `b` times the electric charge `T₃ + Y/2`. -/
theorem unbroken (a : Fin 3 → ℝ) (b : ℝ) : ((∑ i, (a i / 2 : ℂ) • tau i) + (b * (1 / 2) : ℂ) • 1) *ᵥ vac k.v = 0 ↔ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = b := by
  have hv : (k.v : ℂ) / r2 ≠ 0 := div_ne_zero (v_complex k) r2_ne
  have e0 : (((∑ i, (a i / 2 : ℂ) • tau i) + (b * (1 / 2) : ℂ) • 1) *ᵥ vac k.v) 0 = (a 0 - Complex.I * a 1) / 2 * (k.v / r2) := by
    simp [mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, tau, vac, Matrix.one_apply]; left; ring
  have e1 : (((∑ i, (a i / 2 : ℂ) • tau i) + (b * (1 / 2) : ℂ) • 1) *ᵥ vac k.v) 1 = (b - a 2) / 2 * (k.v / r2) := by
    simp [mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, tau, vac, Matrix.one_apply]; left; ring
  constructor
  · intro h
    rw [h] at e0 e1
    have h0 := (mul_eq_zero.1 e0.symm).resolve_right hv
    have h1 := (mul_eq_zero.1 e1.symm).resolve_right hv
    have r := congrArg Complex.re h0
    have i := congrArg Complex.im h0
    have r1 := congrArg Complex.re h1
    simp at r i r1
    exact ⟨r, i, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    funext j
    fin_cases j
    · exact e0.trans (by simp [h0, h1])
    · exact e1.trans (by simp [h2])

/-- The charge itself: `Q (v/√2 in the lower half) = 0`, and so `e^{iαQ}`, whose generator this is, does nothing to the vacuum. -/
theorem vac_neutral : Q 1 *ᵥ vac k.v = 0 := by
  funext j
  fin_cases j <;> simp [Q, T3, tau, vac, mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- The turn by an angle `α`, `diag(e^{iα}, 1)`, leaves the vacuum as it is. -/
theorem vac_turned (α : ℝ) : !![Complex.exp (Complex.I * α), 0; 0, 1] *ᵥ vac k.v = vac k.v := by
  funext j
  fin_cases j <;> simp [vac, mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Fermi's constant -/

/-- The part of the exchange of one W between two currents that the rules give: `(−ig/√2)J^μ · −i(g_μν − q_μq_ν/m²)/(q² − m²) · (−ig/√2)K^ν`, with `J`, `K` made of left-handed
fields. -/
noncomputable def exchange (g m : ℝ) (q J K : Vec) : ℂ := (-Complex.I * g / r2) ^ 2 * (-Complex.I * (dot J K - dot q J * dot q K / m ^ 2) / (dot q q - m ^ 2))

/-- Fermi's constant from the W, `G_F/√2 = g²/8m_W²`. -/
noncomputable def fermi (g m : ℝ) : ℝ := √2 * (g ^ 2 / (8 * m ^ 2))

/-- **When the W carries little momentum**, the exchange tends to `−i(4G_F/√2) J·K`. That is the rule of Fermi's term `−(G_F/√2)[ψ̄γ^μ(1−γ⁵)ψ][ψ̄γ_μ(1−γ⁵)ψ]`, because
`1 − γ⁵ = 2P_L`. -/
theorem low_energy (g : ℝ) {m : ℝ} (hm : m ≠ 0) (q J K : Vec) :
    Filter.Tendsto (fun t : ℝ => exchange g m ((t : ℂ) • q) J K) (nhds 0) (nhds (-Complex.I * (4 * (fermi g m : ℂ) / r2) * dot J K)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have key : exchange g m (((0 : ℝ) : ℂ) • q) J K = -Complex.I * (4 * (fermi g m : ℂ) / r2) * dot J K := by
    have hr := r2_ne
    have h : ((fermi g m : ℝ) : ℂ) = r2 * (g ^ 2 / (8 * m ^ 2)) := by simp [fermi, r2]
    rw [exchange, h]
    simp only [Complex.ofReal_zero, zero_smul, dot_zero_left, zero_mul, zero_div, sub_zero, zero_sub, div_pow, r2_sq, mul_pow, neg_sq, Complex.I_sq]
    field_simp
    ring
  have limit : ∀ C a b c d M : ℂ, M ≠ 0 →
      Filter.Tendsto (fun t : ℝ => C * (-Complex.I * (a - t * b * (t * c) / M) / (t * (t * d) - M))) (nhds 0) (nhds (C * (-Complex.I * (a - (0 : ℝ) * b * ((0 : ℝ) * c) / M)
          / ((0 : ℝ) * ((0 : ℝ) * d) - M)))) := by
    intro C a b c d M hM
    have num : Continuous fun t : ℝ => -Complex.I * (a - t * b * (t * c) / M) := by fun_prop
    have den : Continuous fun t : ℝ => (t : ℂ) * (t * d) - M := by fun_prop
    exact (num.continuousAt.tendsto.div den.continuousAt.tendsto (by simpa using hM)).const_mul C
  rw [← key]
  have := limit ((-Complex.I * g / r2) ^ 2) (dot J K) (dot q J) (dot q K) (dot q q) (m ^ 2) (pow_ne_zero 2 hm')
  simpa only [exchange, dot_smul_left, dot_smul_right] using this

/-- So Fermi's constant measures `v` and nothing else. -/
theorem fermi_eq : fermi k.g k.mW = 1 / (√2 * k.v ^ 2) := by
  have := k.g_pos; have := k.v_pos
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  unfold fermi Weak.mW
  field_simp
  linarith

/-- `VEV = 1/√(√2 G_F)` in the code. -/
theorem vev_eq : k.v = 1 / √(√2 * fermi k.g k.mW) := by
  have := k.v_pos
  rw [fermi_eq, show √2 * (1 / (√2 * k.v ^ 2)) = (1 / k.v) ^ 2 by field_simp, Real.sqrt_sq (by positivity)]
  field_simp

/-! ### `strengths` -/

/-- What `strengths("weak")` makes of the masses and `VEV`. -/
structure Strengths where
  s2 : ℝ
  g : ℝ
  e : ℝ
  gz : ℝ
  cos : ℝ
  v : ℝ

/-- `strengths("weak")`, line by line: `s2 = 1 − (MW/MZ)²`, `g = 2 MW/VEV`, `e = g √s2`, `gz = 2 MZ/VEV`, `cos = MW/MZ`, and `VEV = 1/√(√2 GF)`. -/
noncomputable def strengths (MW MZ GF : ℝ) : Strengths :=
  let VEV := 1 / √(√2 * GF)
  let s2 := 1 - (MW / MZ) ^ 2
  let g := 2 * MW / VEV
  ⟨s2, g, g * √s2, 2 * MZ / VEV, MW / MZ, VEV⟩

/-- **From the masses and G_F the code gets back the couplings in the Lagrangian**: `g`, `e = g sin θ`, `g/cos θ`, `cos θ` and `sin²θ`, with no approximation. -/
theorem strengths_fit : strengths k.mW k.mZ (fermi k.g k.mW) = ⟨k.sin ^ 2, k.g, k.e, k.gz, k.cos, k.v⟩ := by
  have hv := k.v_pos; have hz := k.gz_pos; have hg := k.g_pos
  have c : k.mW / k.mZ = k.cos := by unfold Weak.mW Weak.mZ Weak.cos; field_simp
  have s : 1 - k.cos ^ 2 = k.sin ^ 2 := by linarith [k.cos_sin]
  have g : 2 * k.mW / k.v = k.g := by unfold Weak.mW; field_simp
  have z : 2 * k.mZ / k.v = k.gz := by unfold Weak.mZ; field_simp
  simp only [strengths, ← vev_eq, c, s, g, z, Real.sqrt_sq k.sin_pos.le, ← k.e_eq]

/-- And whatever is measured, as long as `0 < m_W < m_Z` and `v`, `m_H > 0`, there is a Lagrangian with these masses. -/
theorem strengths_exist {MW MZ MH v : ℝ} (hW : 0 < MW) (hZ : MW < MZ) (hH : 0 < MH) (hv : 0 < v) : ∃ k : Weak, k.mW = MW ∧ k.mZ = MZ ∧ k.mH = MH ∧ k.v = v := by
  have d : 0 < (2 * MZ / v) ^ 2 - (2 * MW / v) ^ 2 := by
    have : 2 * MW / v < 2 * MZ / v := by gcongr
    have : (0 : ℝ) < 2 * MW / v := by positivity
    nlinarith
  refine ⟨⟨2 * MW / v, √((2 * MZ / v) ^ 2 - (2 * MW / v) ^ 2), v, (MH / v) ^ 2 / 2, by positivity, Real.sqrt_pos.2 d, hv, by positivity⟩, ?_, ?_, ?_, rfl⟩
  · simp only [Weak.mW]; field_simp
  · have : 0 < MZ := hW.trans hZ
    simp only [Weak.mZ, Weak.gz]
    rw [Real.sq_sqrt d.le, add_sub_cancel, Real.sqrt_sq (by positivity)]
    field_simp
  · simp only [Weak.mH]
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sqrt_sq (by positivity)]
    field_simp

end QMKitChecks.Electroweak
