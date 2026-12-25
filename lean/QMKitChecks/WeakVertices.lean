/-
Every electroweak vertex of `VERTICES` in `demos/parts/standard-model.js`, out of the Lagrangian of SU(2) × U(1) with three generations, and what `meet` in `feynman.js` makes of
them.
-/
import QMKitChecks.Electroweak
import QMKitChecks.Mixing
import QMKitChecks.Rules

/-!
# All vertices of the electroweak force

`lagrangian` is the Lagrangian as the symmetry gives it: the fields `W^i`, `B` with their field strengths, the doublet `Φ`, left-handed doublets and right-handed singlets of
matter in three generations, and any three Yukawa matrices. `basic` puts in the fields that have a mass and a charge, in unitary gauge: W⁺, W⁻, Z, photon, Higgs, and twelve kinds
of matter.

* `lagrangian_eq` : in these fields the Lagrangian is `free`, which has two fields in every term, plus the terms of exactly sixteen vertices, each written as in the column `term`
  of the code. With the three that have gluons these are all nineteen: there is no other. `term_smul`, `free_smul` : each term has as many fields as its vertex has legs, so
  nothing hides in two places.
* `turns_exist`, `lab_exists` : such turns exist for any Yukawa matrices, and any masses and any unitary `V` are possible, the lab's own numbers too.
* `rule_WWA`, `rule_WWZ` : `+ieΓ` and `+ig cos θ Γ`, with `Γ` as in the guide (`Gam`); `rule_WWWW`, `rule_WWZZ`, `rule_WWAA`, `rule_WWAZ` : the four bosons at one point.
* `rule_WWH`, `rule_ZZH`, `rule_WWHH`, `rule_ZZHH`, `rule_HHH`, `rule_HHHH` : the Higgs, with the factors 2 and 6 and 24 that come from fields that are alike.
* `rule_ffA`, `rule_ffZ`, `rule_ffW`, `rule_ffW'`, `rule_lnW`, `rule_ffH` : matter. Photon, Z and Higgs give 0 between two different kinds, and the W brings `V` or `V*`.
* `meetThree_fits`, `meetFour_fits`, `meetBosons_fits`, `meetMass_fits`, and `meetVector_fits`, `meetColumn_fits`, `meetRow_fits` with `hands_fits`, `handsW_fits` : what `meet` in
  the code sends on along the line that is left, put together with any wave of that line, is the rule with all lines filled in, whichever line it is. `hands`, `triple` and the
  strengths are as in the code.

No sign for swapped fermions comes in: a term has one `ψ̄` and one `ψ`, and each is put into its own slot. Quarks have three colours, and what is here is one copy for each of them.
-/

namespace QMKitChecks.WeakVertices

open Matrix Minkowski Rules Electroweak Mixing
open scoped ComplexConjugate

/-! ### Products of spinors and of field strengths -/

abbrev Dirac := Spin → ℂ

/-- `χ M ψ` for a row `χ` and a column `ψ`. -/
def cur (M : Matrix Spin Spin ℂ) : Dirac →ₗ[ℂ] Dirac →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun χ ψ => χ ⬝ᵥ (M *ᵥ ψ)) (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => by rw [mulVec_add, dotProduct_add])
    (fun _ _ _ => by rw [mulVec_smul, dotProduct_smul])

theorem cur_apply (M : Matrix Spin Spin ℂ) (χ ψ : Dirac) : cur M χ ψ = χ ⬝ᵥ (M *ᵥ ψ) := rfl
theorem cur_add (M N : Matrix Spin Spin ℂ) (χ ψ : Dirac) : cur (M + N) χ ψ = cur M χ ψ + cur N χ ψ := by simp only [cur_apply, add_mulVec, dotProduct_add]
theorem cur_sub (M N : Matrix Spin Spin ℂ) (χ ψ : Dirac) : cur (M - N) χ ψ = cur M χ ψ - cur N χ ψ := by simp only [cur_apply, sub_mulVec, dotProduct_sub]
theorem cur_smul (c : ℂ) (M : Matrix Spin Spin ℂ) (χ ψ : Dirac) : cur (c • M) χ ψ = c * cur M χ ψ := by simp only [cur_apply, smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem cur_hands (P M R : Matrix Spin Spin ℂ) (χ ψ : Dirac) : cur M (χ ᵥ* P) (R *ᵥ ψ) = cur (P * M * R) χ ψ := by
  simp only [cur_apply, mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]

/-- `γ_μ`, with the index down. -/
def low (μ : Fin 4) : Matrix Spin Spin ℂ := slash (Pi.single μ 1)

theorem slash_low (v : Vec) : slash v = ∑ μ, v μ • low μ := by
  have h : v = ∑ μ, v μ • (Pi.single μ 1 : Vec) := by funext ν; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp only [Fin.sum_univ_four, slash_add, slash_smul, low]

/-- `∂_μA_ν − ∂_νA_μ`, with both indices up. -/
def curl (F : Field) (μ ν : Fin 4) : ℂ := F.2 μ ν - F.2 ν μ
/-- `a_μb_ν − a_νb_μ`. -/
def wedge (a b : Vec) (μ ν : Fin 4) : ℂ := a μ * b ν - a ν * b μ
/-- `S_μν T^μν`. -/
def pair (S T : Fin 4 → Fin 4 → ℂ) : ℂ := ∑ μ, ∑ ν, eta μ * eta ν * (S μ ν * T μ ν)
/-- `S_μν a^μ b^ν`. -/
def con (S : Fin 4 → Fin 4 → ℂ) (a b : Vec) : ℂ := ∑ μ, ∑ ν, eta μ * eta ν * (S μ ν * (a μ * b ν))

theorem pair_comm (S T : Fin 4 → Fin 4 → ℂ) : pair S T = pair T S := by simp only [pair, mul_comm (S _ _)]
theorem pair_add (S T U : Fin 4 → Fin 4 → ℂ) : pair (S + T) U = pair S U + pair T U := by simp only [pair, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
theorem pair_smul (c : ℂ) (S T : Fin 4 → Fin 4 → ℂ) : pair (c • S) T = c * pair S T := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem pair_add' (S T U : Fin 4 → Fin 4 → ℂ) : pair U (S + T) = pair U S + pair U T := by simp only [pair_comm U, pair_add]
theorem pair_smul' (c : ℂ) (S T : Fin 4 → Fin 4 → ℂ) : pair T (c • S) = c * pair T S := by simp only [pair_comm T, pair_smul]

theorem pair_wedge (a b c d : Vec) : pair (wedge a b) (wedge c d) = 2 * (dot a c * dot b d - dot a d * dot b c) := by
  simp only [pair, wedge, dot, eta, Fin.sum_univ_four, cons_val]; ring
theorem pair_curl (F : Field) (a b : Vec) : pair (curl F) (wedge a b) = 2 * con (curl F) a b := by
  simp only [pair, con, wedge, curl, eta, Fin.sum_univ_four, cons_val]; ring
theorem con_swap (F : Field) (a b : Vec) : con (curl F) a b = -con (curl F) b a := by
  simp only [con, curl, eta, Fin.sum_univ_four, cons_val]; ring
theorem curl_add (F G : Field) : curl (F + G) = curl F + curl G := by funext μ ν; simp only [curl, Prod.snd_add, Pi.add_apply]; ring
theorem curl_smul (c : ℂ) (F : Field) : curl (c • F) = c • curl F := by funext μ ν; simp only [curl, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
@[simp] theorem curl_zero : curl 0 = 0 := by funext μ ν; simp [curl]
@[simp] theorem con_zero (a b : Vec) : con 0 a b = 0 := by simp [con]
@[simp] theorem con_zero_left (S : Fin 4 → Fin 4 → ℂ) (b : Vec) : con S 0 b = 0 := by simp [con]
@[simp] theorem con_zero_right (S : Fin 4 → Fin 4 → ℂ) (a : Vec) : con S a 0 = 0 := by simp [con]
theorem con_wave (p a b c : Vec) : con (curl (wave p a)) b c = -Complex.I * (dot p b * dot a c - dot p c * dot a b) := by
  simp only [con, curl, wave, eta, dot, Fin.sum_univ_four, cons_val, Pi.smul_apply, smul_eq_mul]; ring

/-! ### The Lagrangian of SU(2) × U(1) -/

/-- Three generations of one kind of matter at a point: `ψ̄`, `ψ` and the slopes `∂^μψ`. -/
abbrev Matter := (Fin 3 → Dirac) × (Fin 3 → Dirac) × (Fin 4 → Fin 3 → Dirac)

/-- All fields at a point as the symmetry has them. `Φc` is `Φ†`, a slot of its own, as every `ψ̄` is. There is no right-handed neutrino. -/
structure Basic where
  W : Fin 3 → Field
  B : Field
  Φ : Fin 2 → ℂ
  Φc : Fin 2 → ℂ
  dΦ : Fin 4 → Fin 2 → ℂ
  dΦc : Fin 4 → Fin 2 → ℂ
  q : Fin 2 → Matter
  l : Fin 2 → Matter
  uR : Matter
  dR : Matter
  eR : Matter

variable (k : Weak)

/-- `W^i_μν = ∂_μW^i_ν − ∂_νW^i_μ − g ε^ijk W^j_μ W^k_ν`, the field strength that goes with `D = ∂ + i g W^i τ^i/2`. -/
def strength (W : Fin 3 → Field) (i : Fin 3) : Fin 4 → Fin 4 → ℂ := curl (W i) + (-k.g : ℂ) • wedge (W (i + 1)).1 (W (i + 2)).1

/-- `−¼ W^i_μν W^iμν − ¼ B_μν B^μν`. -/
noncomputable def gaugePart (W : Fin 3 → Field) (B : Field) : ℂ := -1 / 4 * ∑ i, pair (strength k W i) (strength k W i) - 1 / 4 * pair (curl B) (curl B)

/-- The matrix `g W^i_μ τ^i/2 + g'(Y/2) B_μ` of a doublet at a point. -/
noncomputable def mat (W : Fin 3 → Field) (B : Field) (Y : ℂ) (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := coupling k Y (fun i => (W i).1 μ) (B.1 μ)

/-- `(D_μΦ)†` as a row, from `Φ†` and its slope. -/
noncomputable def derivBar (G : Matrix (Fin 2) (Fin 2) ℂ) (Φc dΦc : Fin 2 → ℂ) : Fin 2 → ℂ := dΦc - Complex.I • (Φc ᵥ* G)

/-- `(D_μΦ)†(D^μΦ) − λ(Φ†Φ − v²/2)²`. -/
noncomputable def higgsPart (b : Basic) : ℂ :=
  ∑ μ, eta μ * (derivBar (mat k b.W b.B 1 μ) b.Φc (b.dΦc μ) ⬝ᵥ deriv (mat k b.W b.B 1 μ) b.Φ (b.dΦ μ)) - k.lam * (b.Φc ⬝ᵥ b.Φ - k.v ^ 2 / 2) ^ 2

/-- `ψ̄ i γ^μ D_μ ψ` for a doublet of hypercharge `Y`, summed over the generations. -/
noncomputable def doublet (W : Fin 3 → Field) (B : Field) (Y : ℂ) (ψ : Fin 2 → Matter) : ℂ :=
  ∑ i, Complex.I * ∑ μ, ∑ a, cur (low μ) ((ψ a).1 i) ((ψ a).2.2 μ i + Complex.I • ∑ b, mat k W B Y μ a b • (ψ b).2.1 i)

/-- `ψ̄ i γ^μ D_μ ψ` for matter without isospin. -/
noncomputable def singlet (B : Field) (Y : ℂ) (ψ : Matter) : ℂ :=
  ∑ i, Complex.I * ∑ μ, cur (low μ) (ψ.1 i) (ψ.2.2 μ i + Complex.I • ((k.gp * (Y / 2) * B.1 μ) • ψ.2.1 i))

/-- All matter, with the hypercharges `YL` and `YR` of the lab's table. -/
noncomputable def matterPart (b : Basic) : ℂ :=
  doublet k b.W b.B upQuark.YL b.q + doublet k b.W b.B Electroweak.lepton.YL b.l
    + singlet k b.B (upQuark.YR.getD 0 : ℚ) b.uR + singlet k b.B (downQuark.YR.getD 0 : ℚ) b.dR + singlet k b.B (Electroweak.lepton.YR.getD 0 : ℚ) b.eR

/-- `Σ_ij Y_ij (L̄_i·Φ) R_j`. -/
def meetHiggsField (Y : Matrix (Fin 3) (Fin 3) ℂ) (L : Fin 2 → Matter) (Φ : Fin 2 → ℂ) (R : Matter) : ℂ := ∑ i, ∑ j, Y i j * cur 1 (∑ a, Φ a • (L a).1 i) (R.2.1 j)
/-- Its Hermitian conjugate, `Σ_ij Y*_ij R̄_j (Φ†·L_i)`. -/
def meetHiggsField' (Y : Matrix (Fin 3) (Fin 3) ℂ) (L : Fin 2 → Matter) (Φc : Fin 2 → ℂ) (R : Matter) : ℂ := ∑ j, ∑ i, Yᴴ j i * cur 1 (R.1 j) (∑ a, Φc a • (L a).2.1 i)

/-- `−Y_d q̄Φd_R − Y_u q̄Φ̃u_R − Y_e l̄Φe_R + h.c.`, with `Φ̃ = iτ²Φ*`. -/
def yukawaPart (Yu Yd Ye : Matrix (Fin 3) (Fin 3) ℂ) (b : Basic) : ℂ :=
  -(meetHiggsField Yd b.q b.Φ b.dR + meetHiggsField Yu b.q ![b.Φc 1, -b.Φc 0] b.uR + meetHiggsField Ye b.l b.Φ b.eR)
    - (meetHiggsField' Yd b.q b.Φc b.dR + meetHiggsField' Yu b.q ![b.Φ 1, -b.Φ 0] b.uR + meetHiggsField' Ye b.l b.Φc b.eR)

/-- **The whole electroweak Lagrangian**, for any three Yukawa matrices. -/
noncomputable def lagrangian (Yu Yd Ye : Matrix (Fin 3) (Fin 3) ℂ) (b : Basic) : ℂ := gaugePart k b.W b.B + higgsPart k b + matterPart k b + yukawaPart Yu Yd Ye b

/-- For a real field `W`, `B`, the row in `higgsPart` is what it should be, the conjugate of `D_μΦ`. -/
theorem derivBar_real {G : Matrix (Fin 2) (Fin 2) ℂ} (hG : G.IsHermitian) (Φ dΦ : Fin 2 → ℂ) : derivBar G (star Φ) (star dΦ) = star (deriv G Φ dΦ) := by
  change star dΦ - Complex.I • (star Φ ᵥ* G) = star (dΦ + Complex.I • (G *ᵥ Φ))
  rw [star_add, star_smul, star_mulVec, hG.eq]
  simp [sub_eq_add_neg]

/-- And the matrix is Hermitian then. -/
theorem coupling_hermitian (Y : ℝ) (W : Fin 3 → ℝ) (B : ℝ) : (coupling k Y (fun i => (W i : ℂ)) B).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coupling, tau, Fin.sum_univ_three]

/-! ### The fields with a mass and a charge -/

/-- The four kinds of matter: neutrinos, charged leptons, up-type and down-type quarks. With three generations each they are the twelve of the lab. -/
inductive Species | nu | el | up | dn
  deriving DecidableEq

instance : Fintype Species := ⟨{.nu, .el, .up, .dn}, by rintro ⟨⟩ <;> decide⟩

/-- The entry of the lab's table. -/
def Species.kind : Species → Kind
  | nu => neutrino
  | el => Electroweak.lepton
  | up => upQuark
  | dn => downQuark

/-- `Q` and `T₃` of the table. -/
def Species.Q (s : Species) : ℂ := (s.kind.Q : ℂ)
def Species.T3 (s : Species) : ℂ := (s.kind.T3 : ℂ)

/-- All fields of the lab at a point: W⁺, W⁻, Z, photon, Higgs and matter. -/
abbrev Fields := (Field × Field × Field × Field) × Scalar × (Species → Matter)

section Access
variable (x y : Fields) (t : ℂ)

def Wp : Field := x.1.1
def Wm : Field := x.1.2.1
def Zf : Field := x.1.2.2.1
def Af : Field := x.1.2.2.2
def Hf : Scalar := x.2.1
def bars (s : Species) (i : Fin 3) : Dirac := (x.2.2 s).1 i
def psis (s : Species) (i : Fin 3) : Dirac := (x.2.2 s).2.1 i
def dpsis (s : Species) (μ : Fin 4) (i : Fin 3) : Dirac := (x.2.2 s).2.2 μ i

@[simp] theorem Wp_add : Wp (x + y) = Wp x + Wp y := rfl
@[simp] theorem Wm_add : Wm (x + y) = Wm x + Wm y := rfl
@[simp] theorem Zf_add : Zf (x + y) = Zf x + Zf y := rfl
@[simp] theorem Af_add : Af (x + y) = Af x + Af y := rfl
@[simp] theorem Hf_add : Hf (x + y) = Hf x + Hf y := rfl
@[simp] theorem bars_add : bars (x + y) = bars x + bars y := rfl
@[simp] theorem psis_add : psis (x + y) = psis x + psis y := rfl
@[simp] theorem Wp_smul : Wp (t • x) = t • Wp x := rfl
@[simp] theorem Wm_smul : Wm (t • x) = t • Wm x := rfl
@[simp] theorem Zf_smul : Zf (t • x) = t • Zf x := rfl
@[simp] theorem Af_smul : Af (t • x) = t • Af x := rfl
@[simp] theorem Hf_smul : Hf (t • x) = t • Hf x := rfl
@[simp] theorem bars_smul : bars (t • x) = t • bars x := rfl
@[simp] theorem psis_smul : psis (t • x) = t • psis x := rfl
@[simp] theorem dpsis_smul : dpsis (t • x) = t • dpsis x := rfl
end Access

/-- The left-handed part of matter, with its generations turned by `U`; `ψ̄_L = ψ̄P_R` turns with `U*` (`Mixing.bar_turn`). -/
def leftHand (U : Matrix (Fin 3) (Fin 3) ℂ) (x : Fields) (s : Species) : Matter :=
  (unturn U fun j => bars x s j ᵥ* PR, turn U fun j => PL *ᵥ psis x s j, fun μ => turn U fun j => PL *ᵥ dpsis x s μ j)
/-- The right-handed part. -/
def rightHand (U : Matrix (Fin 3) (Fin 3) ℂ) (x : Fields) (s : Species) : Matter :=
  (unturn U fun j => bars x s j ᵥ* PL, turn U fun j => PR *ᵥ psis x s j, fun μ => turn U fun j => PR *ᵥ dpsis x s μ j)

/-- The turns of the generations, two for each kind of matter with a mass. The neutrinos turn with `Le`. -/
structure Turns where
  Lu : Matrix (Fin 3) (Fin 3) ℂ
  Ru : Matrix (Fin 3) (Fin 3) ℂ
  Ld : Matrix (Fin 3) (Fin 3) ℂ
  Rd : Matrix (Fin 3) (Fin 3) ℂ
  Le : Matrix (Fin 3) (Fin 3) ℂ
  Re : Matrix (Fin 3) (Fin 3) ℂ

/-- The fields of the symmetry, made of those with a mass, in unitary gauge. -/
noncomputable def basic (u : Turns) (x : Fields) : Basic where
  W := threeW k (Wp x) (Wm x) (Zf x) (Af x)
  B := theB k (Zf x) (Af x)
  Φ := vac (k.v + (Hf x).1)
  Φc := vac (k.v + (Hf x).1)
  dΦ := fun μ => vac ((Hf x).2 μ)
  dΦc := fun μ => vac ((Hf x).2 μ)
  q := ![leftHand u.Lu x .up, leftHand u.Ld x .dn]
  l := ![leftHand u.Le x .nu, leftHand u.Le x .el]
  uR := rightHand u.Ru x .up
  dR := rightHand u.Rd x .dn
  eR := rightHand u.Re x .el

/-- What the turns have to do: they are unitary and make the mass matrices `vY/√2` diagonal with the masses `m`. `turns_exist` says that there are some for any Yukawa matrices. -/
structure Turns.Fit (u : Turns) (Yu Yd Ye : Matrix (Fin 3) (Fin 3) ℂ) (m : Species → Fin 3 → ℝ) : Prop where
  Lu : u.Lu ∈ unitaryGroup (Fin 3) ℂ
  Ru : u.Ru ∈ unitaryGroup (Fin 3) ℂ
  Ld : u.Ld ∈ unitaryGroup (Fin 3) ℂ
  Rd : u.Rd ∈ unitaryGroup (Fin 3) ℂ
  Le : u.Le ∈ unitaryGroup (Fin 3) ℂ
  Re : u.Re ∈ unitaryGroup (Fin 3) ℂ
  up : u.Luᴴ * (((k.v / √2 : ℝ) : ℂ) • Yu) * u.Ru = diagonal fun i => (m .up i : ℂ)
  dn : u.Ldᴴ * (((k.v / √2 : ℝ) : ℂ) • Yd) * u.Rd = diagonal fun i => (m .dn i : ℂ)
  el : u.Leᴴ * (((k.v / √2 : ℝ) : ℂ) • Ye) * u.Re = diagonal fun i => (m .el i : ℂ)
  nu : ∀ i, m .nu i = 0

/-- The mixing matrix of this choice. -/
def Turns.V (u : Turns) : Matrix (Fin 3) (Fin 3) ℂ := u.Luᴴ * u.Ld

theorem turns_exist (Yu Yd Ye : Matrix (Fin 3) (Fin 3) ℂ) : ∃ u : Turns, ∃ m : Species → Fin 3 → ℝ, (∀ s i, 0 ≤ m s i) ∧ u.Fit k Yu Yd Ye m ∧ u.V ∈ unitaryGroup (Fin 3) ℂ := by
  obtain ⟨Lu, a1, Ru, a2, mu, a3, a4⟩ := exists_masses (((k.v / √2 : ℝ) : ℂ) • Yu)
  obtain ⟨Ld, b1, Rd, b2, md, b3, b4⟩ := exists_masses (((k.v / √2 : ℝ) : ℂ) • Yd)
  obtain ⟨Le, c1, Re, c2, me, c3, c4⟩ := exists_masses (((k.v / √2 : ℝ) : ℂ) • Ye)
  refine ⟨⟨Lu, Ru, Ld, Rd, Le, Re⟩, fun s => match s with | .nu => 0 | .el => me | .up => mu | .dn => md, ?_, ⟨a1, a2, b1, b2, c1, c2, a4, b4, c4, fun _ => rfl⟩,
      mixing_unitary a1 b1⟩
  rintro (_ | _ | _ | _) i
  exacts [le_refl _, c3 i, a3 i, b3 i]

/-- And any numbers will do: for all masses, and every unitary matrix in front of the W, there are Yukawa matrices that lead to them. So the lab's masses and its table `CKM` are
those of one such Lagrangian. -/
theorem lab_exists (m : Species → Fin 3 → ℝ) (hm : ∀ i, m .nu i = 0) {V : Matrix (Fin 3) (Fin 3) ℂ} (hV : V ∈ unitaryGroup (Fin 3) ℂ) :
    ∃ Yu Yd Ye : Matrix (Fin 3) (Fin 3) ℂ, ∃ u : Turns, u.Fit k Yu Yd Ye m ∧ u.V = V := by
  have hv := k.v_pos
  have c : ((k.v / √2 : ℝ) : ℂ) * ((√2 / k.v : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_mul]; norm_cast; field_simp
  have one : (1 : Matrix (Fin 3) (Fin 3) ℂ) ∈ unitaryGroup (Fin 3) ℂ := one_mem _
  have VV : Vᴴ * V = 1 := by rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.1 hV
  refine ⟨((√2 / k.v : ℝ) : ℂ) • diagonal fun i => (m .up i : ℂ), ((√2 / k.v : ℝ) : ℂ) • (V * diagonal fun i => (m .dn i : ℂ)),
      ((√2 / k.v : ℝ) : ℂ) • diagonal fun i => (m .el i : ℂ),
    ⟨1, 1, V, 1, 1, 1⟩, ⟨one, one, hV, one, one, one, ?_, ?_, ?_, hm⟩, ?_⟩
  · rw [smul_smul, c, one_smul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · rw [smul_smul, c, one_smul, ← Matrix.mul_assoc, VV, Matrix.one_mul, Matrix.mul_one]
  · rw [smul_smul, c, one_smul, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · simp [Turns.V]

/-! ### The vertices -/

/-- The sixteen vertices of `VERTICES` that are not made of gluons, by their names there. -/
inductive Vertex | ffA | ffZ | ffW | ffH | WWA | WWZ | WWH | ZZH | HHH | WWWW | WWZZ | WWAA | WWAZ | WWHH | ZZHH | HHHH
  deriving DecidableEq

instance : Fintype Vertex :=
  ⟨{.ffA, .ffZ, .ffW, .ffH, .WWA, .WWZ, .WWH, .ZZH, .HHH, .WWWW, .WWZZ, .WWAA, .WWAZ, .WWHH, .ZZHH, .HHHH}, by rintro ⟨⟩ <;> decide⟩

/-- How many lines meet there. -/
def Vertex.legs : Vertex → ℕ
  | ffA | ffZ | ffW | ffH | WWA | WWZ | WWH | ZZH | HHH => 3
  | _ => 4

/-- `(W⁺_μν W⁻^ν − W⁻_μν W⁺^ν) V^μ − W⁺_μ W⁻_ν V^μν`. -/
def cubic (p m v : Field) : ℂ := con (curl p) v.1 m.1 - con (curl m) v.1 p.1 - con (curl v) p.1 m.1

/-- **The column `term` of `VERTICES`**, for a mixing matrix `V` and masses `m`. The W with leptons has `V = 1`, as `mixing` in the code. -/
noncomputable def term (V : Matrix (Fin 3) (Fin 3) ℂ) (m : Species → Fin 3 → ℝ) : Vertex → Fields → ℂ
  | .ffA, x => ∑ s : Species, -(k.e * s.Q) * ∑ i, cur (slash (Af x).1) (bars x s i) (psis x s i)
  | .ffZ, x => ∑ s : Species, -k.gz * ∑ i, cur (slash (Zf x).1 * (s.T3 • PL - (s.Q * k.sin ^ 2) • 1)) (bars x s i) (psis x s i)
  | .ffW, x => -(k.g / r2) * ((∑ i, ∑ j, V i j * cur (slash (Wp x).1 * PL) (bars x .up i) (psis x .dn j)) +
      (∑ j, ∑ i, conj (V i j) * cur (slash (Wm x).1 * PL) (bars x .dn j) (psis x .up i))
      + (∑ i, cur (slash (Wp x).1 * PL) (bars x .nu i) (psis x .el i)) + ∑ i, cur (slash (Wm x).1 * PL) (bars x .el i) (psis x .nu i))
  | .ffH, x => ∑ s : Species, ∑ i, -(m s i / k.v) * cur 1 (bars x s i) (psis x s i) * (Hf x).1
  | .WWA, x => Complex.I * k.e * cubic (Wp x) (Wm x) (Af x)
  | .WWZ, x => Complex.I * (k.g * k.cos) * cubic (Wp x) (Wm x) (Zf x)
  | .WWH, x => 2 * k.mW ^ 2 / k.v * dot (Wp x).1 (Wm x).1 * (Hf x).1
  | .ZZH, x => k.mZ ^ 2 / k.v * dot (Zf x).1 (Zf x).1 * (Hf x).1
  | .HHH, x => -(k.mH ^ 2 / (2 * k.v)) * (Hf x).1 ^ 3
  | .WWWW, x => 1 / 2 * k.g ^ 2 * (dot (Wp x).1 (Wp x).1 * dot (Wm x).1 (Wm x).1 - dot (Wp x).1 (Wm x).1 ^ 2)
  | .WWZZ, x => -(k.g * k.cos) ^ 2 * (dot (Wp x).1 (Wm x).1 * dot (Zf x).1 (Zf x).1 - dot (Wp x).1 (Zf x).1 * dot (Wm x).1 (Zf x).1)
  | .WWAA, x => -k.e ^ 2 * (dot (Wp x).1 (Wm x).1 * dot (Af x).1 (Af x).1 - dot (Wp x).1 (Af x).1 * dot (Wm x).1 (Af x).1)
  | .WWAZ, x => -(k.e * k.g * k.cos) * (2 * dot (Wp x).1 (Wm x).1 * dot (Af x).1 (Zf x).1 - dot (Wp x).1 (Af x).1 * dot (Wm x).1 (Zf x).1 - dot (Wp x).1 (Zf x).1
      * dot (Wm x).1 (Af x).1)
  | .WWHH, x => k.mW ^ 2 / k.v ^ 2 * dot (Wp x).1 (Wm x).1 * (Hf x).1 ^ 2
  | .ZZHH, x => k.mZ ^ 2 / (2 * k.v ^ 2) * dot (Zf x).1 (Zf x).1 * (Hf x).1 ^ 2
  | .HHHH, x => -(k.mH ^ 2 / (8 * k.v ^ 2)) * (Hf x).1 ^ 4

/-- Which hands there are: only the left one for a neutrino. -/
def Species.hands : Species → Matrix Spin Spin ℂ
  | nu => PL
  | _ => 1

/-- What moves by itself: `−½ W⁺_μν W⁻^μν + m_W² W⁺·W⁻ − ¼ Z_μν Z^μν + ½ m_Z² Z·Z − ¼ F_μν F^μν + ½ (∂H)² − ½ m_H² H² + ψ̄(iγ·∂ − m)ψ`. The lab's propagators belong to it. -/
noncomputable def free (m : Species → Fin 3 → ℝ) (x : Fields) : ℂ :=
  -1 / 2 * pair (curl (Wp x)) (curl (Wm x)) + k.mW ^ 2 * dot (Wp x).1 (Wm x).1 - 1 / 4 * pair (curl (Zf x)) (curl (Zf x)) + 1 / 2 * k.mZ ^ 2 * dot (Zf x).1 (Zf x).1
    - 1 / 4 * pair (curl (Af x)) (curl (Af x)) + 1 / 2 * dot (Hf x).2 (Hf x).2 - 1 / 2 * k.mH ^ 2 * (Hf x).1 ^ 2
    + ∑ s : Species, ∑ i, (Complex.I * (∑ μ, cur (low μ * s.hands) (bars x s i) (dpsis x s μ i)) - m s i * cur 1 (bars x s i) (psis x s i))

/-! ### The Lagrangian in these fields -/

/-- `−¼W^i_μνW^iμν − ¼B_μνB^μν` is the free part and the six vertices of W, Z and photon among themselves. -/
theorem gauge_eq (V : Matrix (Fin 3) (Fin 3) ℂ) (m : Species → Fin 3 → ℝ) (x : Fields) :
    gaugePart k (threeW k (Wp x) (Wm x) (Zf x) (Af x)) (theB k (Zf x) (Af x))
      = -1 / 2 * pair (curl (Wp x)) (curl (Wm x)) - 1 / 4 * pair (curl (Zf x)) (curl (Zf x)) - 1 / 4 * pair (curl (Af x)) (curl (Af x))
        + (term k V m .WWA x + term k V m .WWZ x + term k V m .WWWW x + term k V m .WWZZ x + term k V m .WWAA x + term k V m .WWAZ x) := by
  generalize hp : Wp x = p
  generalize hm : Wm x = n
  generalize hz : Zf x = z
  generalize ha : Af x = a
  have hr : r2⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, r2_sq]; norm_num
  have hI := Complex.I_sq
  set w : Field := (k.cos : ℂ) • z + (k.sin : ℂ) • a with hw
  -- the field strengths of W¹, W², W³ in terms of W⁺ and W⁻
  set P : Fin 4 → Fin 4 → ℂ := curl p + (-(k.g * Complex.I)) • wedge p.1 w.1 with hP
  set N : Fin 4 → Fin 4 → ℂ := curl n + (k.g * Complex.I) • wedge n.1 w.1 with hN
  have s0 : strength k (threeW k p n z a) 0 = r2⁻¹ • P + r2⁻¹ • N := by
    funext μ ν
    simp only [strength, threeW, cons_val, hP, hN, curl_add, curl_smul, ← hw, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wedge, Prod.smul_fst, Prod.fst_sub]
    simp only [Pi.sub_apply]
    ring
  have s1 : strength k (threeW k p n z a) 1 = (Complex.I * r2⁻¹) • P + (-(Complex.I * r2⁻¹)) • N := by
    funext μ ν
    simp only [strength, threeW, hP, hN, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceAdd, cons_val, curl, wedge, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_sub, Pi.sub_apply, ← hw]
    linear_combination (k.g * r2⁻¹ * ((p.1 μ * w.1 ν - p.1 ν * w.1 μ) + (n.1 μ * w.1 ν - n.1 ν * w.1 μ))) * hI
  have s2 : strength k (threeW k p n z a) 2 = curl w + (k.g * Complex.I) • wedge p.1 n.1 := by
    funext μ ν
    simp only [strength, threeW, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.reduceAdd, cons_val, wedge, Prod.smul_fst, Prod.fst_add, Prod.fst_sub, Pi.sub_apply,
        ← hw]
    linear_combination (2 * k.g * Complex.I * (p.1 μ * n.1 ν - p.1 ν * n.1 μ)) * hr
  have h := cos_sin_complex k
  have nw : pair N P = pair P N := pair_comm _ _
  have b1 : curl (theB k z a) = (k.cos : ℂ) • curl a + (-k.sin : ℂ) • curl z := by
    rw [theB, sub_eq_add_neg, ← neg_smul, curl_add, curl_smul, curl_smul]
  have w1 : curl w = (k.cos : ℂ) • curl z + (k.sin : ℂ) • curl a := by rw [hw, curl_add, curl_smul, curl_smul]
  have wd : w.1 = (k.cos : ℂ) • z.1 + (k.sin : ℂ) • a.1 := rfl
  have az : pair (curl a) (curl z) = pair (curl z) (curl a) := pair_comm _ _
  -- the terms with W¹ and W² are `2 P·N`
  have first : pair (r2⁻¹ • P + r2⁻¹ • N) (r2⁻¹ • P + r2⁻¹ • N) + pair ((Complex.I * r2⁻¹) • P + (-(Complex.I * r2⁻¹)) • N) ((Complex.I * r2⁻¹) • P + (-(Complex.I * r2⁻¹)) • N)
      = 2 * pair P N := by
    simp only [pair_add, pair_add', pair_smul, pair_smul', nw]
    linear_combination (r2⁻¹ ^ 2 * (pair P P + pair N N - 2 * pair P N)) * hI + (4 * pair P N) * hr
  have PN : pair P N = pair (curl p) (curl n) + k.g * Complex.I * (2 * con (curl p) n.1 w.1) - k.g * Complex.I * (2 * con (curl n) p.1 w.1)
      + k.g ^ 2 * (2 * (dot p.1 n.1 * dot w.1 w.1 - dot p.1 w.1 * dot w.1 n.1)) := by
    simp only [hP, hN, pair_add, pair_add', pair_smul, pair_smul', pair_curl, pair_wedge, pair_comm (wedge p.1 w.1) (curl n)]
    linear_combination (-(k.g ^ 2 * (2 * (dot p.1 n.1 * dot w.1 w.1 - dot p.1 w.1 * dot w.1 n.1)))) * hI
  have ww : pair (curl w + (k.g * Complex.I) • wedge p.1 n.1) (curl w + (k.g * Complex.I) • wedge p.1 n.1)
      = pair (curl w) (curl w) + 4 * k.g * Complex.I * con (curl w) p.1 n.1 - k.g ^ 2 * (2 * (dot p.1 p.1 * dot n.1 n.1 - dot p.1 n.1 ^ 2)) := by
    simp only [pair_add, pair_add', pair_smul, pair_smul', pair_curl, pair_wedge, pair_comm (wedge p.1 n.1) (curl w), dot_comm n.1 p.1]
    linear_combination (k.g ^ 2 * (2 * (dot p.1 p.1 * dot n.1 n.1 - dot p.1 n.1 ^ 2))) * hI
  have cw : ∀ (S : Fin 4 → Fin 4 → ℂ) (u : Vec), con S u w.1 = k.cos * con S u z.1 + k.sin * con S u a.1 := by
    intro S u; simp only [con, wd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
  have cc : con (curl w) p.1 n.1 = k.cos * con (curl z) p.1 n.1 + k.sin * con (curl a) p.1 n.1 := by
    simp only [w1, con, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
  have eg : (k.e : ℂ) = k.g * k.sin := by exact_mod_cast k.e_eq
  rw [gaugePart, Fin.sum_univ_three, s0, s1, s2, first, PN, ww, cw, cw, cc, w1, b1]
  simp only [term, hp, hm, hz, ha, cubic, pair_add, pair_add', pair_smul, pair_smul', az, wd, dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, dot_comm z.1 n.1,
      dot_comm a.1 n.1,
    dot_comm z.1 a.1, eg, con_swap p z.1 n.1, con_swap p a.1 n.1, con_swap n z.1 p.1, con_swap n a.1 p.1]
  linear_combination (-1 / 4 * (pair (curl z) (curl z) + pair (curl a) (curl a))) * h

/-- The Higgs field's part. -/
theorem higgs_eq (V : Matrix (Fin 3) (Fin 3) ℂ) (m : Species → Fin 3 → ℝ) (u : Turns) (x : Fields) :
    higgsPart k (basic k u x) = k.mW ^ 2 * dot (Wp x).1 (Wm x).1 + 1 / 2 * k.mZ ^ 2 * dot (Zf x).1 (Zf x).1 + 1 / 2 * dot (Hf x).2 (Hf x).2 - 1 / 2 * k.mH ^ 2 * (Hf x).1 ^ 2
      + (term k V m .WWH x + term k V m .ZZH x + term k V m .HHH x + term k V m .WWHH x + term k V m .ZZHH x + term k V m .HHHH x) := by
  have hv := v_complex k
  have hr : r2⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, r2_sq]; norm_num
  have mH : (k.mH : ℂ) ^ 2 = 2 * k.lam * k.v ^ 2 := by exact_mod_cast k.mH_sq
  obtain ⟨t1, t2, t3, -⟩ := there_and_back k (Wp x) (Wm x) (Zf x) (Af x)
  have key : ∀ μ, derivBar (mat k (basic k u x).W (basic k u x).B 1 μ) (basic k u x).Φc ((basic k u x).dΦc μ) ⬝ᵥ deriv (mat k (basic k u x).W (basic k u x).B 1 μ) (basic k u x).Φ
      ((basic k u x).dΦ μ)
      = 1 / 2 * ((Hf x).2 μ * (Hf x).2 μ) + k.g ^ 2 / 4 * ((Wp x).1 μ * (Wm x).1 μ) * (k.v + (Hf x).1) ^ 2 + k.gz ^ 2 / 8 * ((Zf x).1 μ * (Zf x).1 μ) * (k.v + (Hf x).1) ^ 2 := by
    intro μ
    have p1 : (plus fun i => ((basic k u x).W i).1 μ) = (Wp x).1 μ := by rw [← t1]; simp [plus, basic]
    have p2 : (minus fun i => ((basic k u x).W i).1 μ) = (Wm x).1 μ := by rw [← t2]; simp [minus, basic, mul_add]
    have p3 : zed k (fun i => ((basic k u x).W i).1 μ) ((basic k u x).B.1 μ) = (Zf x).1 μ := by rw [← t3]; simp [zed, basic]
    have r := r2_sq
    have e : ∀ x : ℂ, x / r2 / r2 = x / 2 := fun x => by rw [div_div, ← sq, r]
    have left : derivBar (mat k (basic k u x).W (basic k u x).B 1 μ) (vac (k.v + (Hf x).1)) (vac ((Hf x).2 μ))
        = ![-Complex.I * (k.g / 2 * (Wm x).1 μ * (k.v + (Hf x).1)), ((Hf x).2 μ + Complex.I * (k.gz / 2 * (Zf x).1 μ * (k.v + (Hf x).1))) / r2] := by
      rw [mat, coupling_eq, p1, p2, p3]
      simp only [derivBar, vac, Electroweak.Q, Electroweak.T3, Electroweak.up, down, tau, cons_val]
      have c := cos_sin_complex k
      funext i
      fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
      · rw [show ((k.v : ℂ) + (Hf x).1) / r2 * (k.g / r2 * (Wm x).1 μ) = k.g * (Wm x).1 μ * (k.v + (Hf x).1) / r2 / r2 by ring, e]
        ring
      · ring
    change derivBar _ (vac (k.v + (Hf x).1)) (vac ((Hf x).2 μ)) ⬝ᵥ deriv _ (vac (k.v + (Hf x).1)) (vac ((Hf x).2 μ)) = _
    rw [left, mat, deriv_vac, p1, p3]
    simp only [dotProduct, Fin.sum_univ_two, cons_val, div_eq_mul_inv (_ : ℂ) r2]
    linear_combination ((Hf x).2 μ * (Hf x).2 μ - Complex.I * Complex.I * (k.gz / 2 * (Zf x).1 μ * (k.v + (Hf x).1)) ^ 2) * hr
      - (k.g ^ 2 / 4 * ((Wp x).1 μ * (Wm x).1 μ) * (k.v + (Hf x).1) ^ 2 + (k.gz / 2 * (Zf x).1 μ * (k.v + (Hf x).1)) ^ 2 / 2) * Complex.I_mul_I
  have pot : (basic k u x).Φc ⬝ᵥ (basic k u x).Φ = (k.v + (Hf x).1) ^ 2 / 2 := by
    change vac _ ⬝ᵥ vac _ = _
    simp only [vac, dotProduct, Fin.sum_univ_two, cons_val, div_eq_mul_inv (_ : ℂ) r2]
    linear_combination (k.v + (Hf x).1) ^ 2 * hr
  simp only [higgsPart, key, pot, term, mH, dot_eq_sum, Fin.sum_univ_four, Weak.mW, Weak.mZ]
  push_cast
  field_simp
  ring

/-- A doublet: what moves, and what each half has to do with each. -/
theorem doublet_split (W : Fin 3 → Field) (B : Field) (Y : ℂ) (ψ : Fin 2 → Matter) :
    doublet k W B Y ψ = (∑ a, ∑ i, Complex.I * ∑ μ, cur (low μ) ((ψ a).1 i) ((ψ a).2.2 μ i)) - ∑ a, ∑ b, ∑ i, cur (slash fun μ => mat k W B Y μ a b) ((ψ a).1 i) ((ψ b).2.1 i) := by
  have hI := Complex.I_mul_I
  have s : ∀ a b i, cur (slash fun μ => mat k W B Y μ a b) ((ψ a).1 i) ((ψ b).2.1 i) = ∑ μ, mat k W B Y μ a b * cur (low μ) ((ψ a).1 i) ((ψ b).2.1 i) := by
    intro a b i
    rw [slash_low]
    simp only [Fin.sum_univ_four, cur_add, cur_smul]
  have h := congrArg (fun z => (∑ i, ∑ μ, ∑ a, ∑ b, mat k W B Y μ a b * cur (low μ) ((ψ a).1 i) ((ψ b).2.1 i)) * z) hI
  simp only [doublet, s, map_add, map_smul, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four] at h ⊢
  linear_combination h

theorem singlet_split (B : Field) (Y : ℂ) (ψ : Matter) :
    singlet k B Y ψ = (∑ i, Complex.I * ∑ μ, cur (low μ) (ψ.1 i) (ψ.2.2 μ i)) - ∑ i, cur (slash fun μ => k.gp * (Y / 2) * B.1 μ) (ψ.1 i) (ψ.2.1 i) := by
  have hI := Complex.I_mul_I
  have s : ∀ i, cur (slash fun μ => k.gp * (Y / 2) * B.1 μ) (ψ.1 i) (ψ.2.1 i) = ∑ μ, k.gp * (Y / 2) * B.1 μ * cur (low μ) (ψ.1 i) (ψ.2.1 i) := by
    intro i
    rw [slash_low]
    simp only [Fin.sum_univ_four, cur_add, cur_smul]
  have h := congrArg (fun z => (∑ i, ∑ μ, k.gp * (Y / 2) * B.1 μ * cur (low μ) (ψ.1 i) (ψ.2.1 i)) * z) hI
  simp only [singlet, s, map_add, map_smul, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_four] at h ⊢
  linear_combination h

/-- What the fields of a doublet do in terms of those with a mass: the matrix of `coupling_eq` with four-vectors in it. -/
theorem mat_eq (u : Turns) (x : Fields) {Y q₀ q₁ : ℂ} (h₀ : q₀ = 1 / 2 + Y / 2) (h₁ : q₁ = -1 / 2 + Y / 2) :
    (fun μ => mat k (basic k u x).W (basic k u x).B Y μ 0 0) = (k.e * q₀) • (Af x).1 + (k.gz * (1 / 2 - k.sin ^ 2 * q₀)) • (Zf x).1
      ∧ (fun μ => mat k (basic k u x).W (basic k u x).B Y μ 1 1) = (k.e * q₁) • (Af x).1 + (k.gz * (-1 / 2 - k.sin ^ 2 * q₁)) • (Zf x).1
      ∧ (fun μ => mat k (basic k u x).W (basic k u x).B Y μ 0 1) = (k.g / r2 : ℂ) • (Wp x).1 ∧ (fun μ => mat k (basic k u x).W (basic k u x).B Y μ 1 0)
        = (k.g / r2 : ℂ) • (Wm x).1 := by
  subst h₀ h₁
  obtain ⟨t1, t2, t3, t4⟩ := there_and_back k (Wp x) (Wm x) (Zf x) (Af x)
  have p1 : ∀ μ, (plus fun i => ((basic k u x).W i).1 μ) = (Wp x).1 μ := fun μ => by rw [← t1]; simp [plus, basic]
  have p2 : ∀ μ, (minus fun i => ((basic k u x).W i).1 μ) = (Wm x).1 μ := fun μ => by rw [← t2]; simp [minus, basic, mul_add]
  have p3 : ∀ μ, zed k (fun i => ((basic k u x).W i).1 μ) ((basic k u x).B.1 μ) = (Zf x).1 μ := fun μ => by rw [← t3]; simp [zed, basic]
  have p4 : ∀ μ, photon k (fun i => ((basic k u x).W i).1 μ) ((basic k u x).B.1 μ) = (Af x).1 μ := fun μ => by rw [← t4]; simp [photon, basic]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext μ
  · rw [mat, coupling_eq, p1, p2, p3, p4]; simp [Electroweak.Q, Electroweak.T3, tau, Electroweak.up, down]; ring
  · rw [mat, coupling_eq, p1, p2, p3, p4]; simp [Electroweak.Q, Electroweak.T3, tau, Electroweak.up, down]; ring
  · rw [mat, coupling_eq, p1, p2, p3, p4]; simp [Electroweak.Q, Electroweak.T3, tau, Electroweak.up, down]
  · rw [mat, coupling_eq, p1, p2, p3, p4]; simp [Electroweak.Q, Electroweak.T3, tau, Electroweak.up, down]

theorem right_eq (u : Turns) (x : Fields) {Y q : ℂ} (h : q = Y / 2) :
    (fun μ => k.gp * (Y / 2) * (basic k u x).B.1 μ) = (k.e * q) • (Af x).1 + (k.gz * (0 - k.sin ^ 2 * q)) • (Zf x).1 := by
  subst h
  obtain ⟨-, -, t3, t4⟩ := there_and_back k (Wp x) (Wm x) (Zf x) (Af x)
  have p3 : ∀ μ, zed k (fun i => ((basic k u x).W i).1 μ) ((basic k u x).B.1 μ) = (Zf x).1 μ := fun μ => by rw [← t3]; simp [zed, basic]
  have p4 : ∀ μ, photon k (fun i => ((basic k u x).W i).1 μ) ((basic k u x).B.1 μ) = (Af x).1 μ := fun μ => by rw [← t4]; simp [photon, basic]
  funext μ
  rw [coupling_singlet k Y (fun i => ((basic k u x).W i).1 μ), p3, p4]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The two hands of a γ between a turned row and a turned column. -/
theorem left_line (v : Vec) (χ ψ : Dirac) : cur (slash v) (χ ᵥ* PR) (PL *ᵥ ψ) = cur (slash v * PL) χ ψ := by
  rw [cur_hands, ← slash_PL, Matrix.mul_assoc, PL_mul_PL]
theorem right_line (v : Vec) (χ ψ : Dirac) : cur (slash v) (χ ᵥ* PL) (PR *ᵥ ψ) = cur (slash v * PR) χ ψ := by
  rw [cur_hands, ← slash_PR, Matrix.mul_assoc, PR_mul_PR]

section Parts
variable {U : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) (x : Fields) (s : Species) (v : Vec)
include hU

theorem left_stays (t : Species) : ∑ i, cur (slash v) ((leftHand U x s).1 i) ((leftHand U x t).2.1 i) = ∑ i, cur (slash v * PL) (bars x s i) (psis x t i) := by
  simp only [leftHand, neutral_stays _ hU, left_line]
theorem right_stays : ∑ i, cur (slash v) ((rightHand U x s).1 i) ((rightHand U x s).2.1 i) = ∑ i, cur (slash v * PR) (bars x s i) (psis x s i) := by
  simp only [rightHand, neutral_stays _ hU, right_line]
theorem left_moves : ∑ i, Complex.I * ∑ μ, cur (low μ) ((leftHand U x s).1 i) ((leftHand U x s).2.2 μ i) = ∑ i, Complex.I * ∑ μ, cur (low μ * PL) (bars x s i) (dpsis x s μ i) := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  simp only [leftHand, neutral_stays _ hU, low, left_line]
theorem right_moves : ∑ i, Complex.I * ∑ μ, cur (low μ) ((rightHand U x s).1 i) ((rightHand U x s).2.2 μ i)
    = ∑ i, Complex.I * ∑ μ, cur (low μ * PR) (bars x s i) (dpsis x s μ i) := by
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
  simp only [rightHand, neutral_stays _ hU, low, right_line]
end Parts

theorem left_mixes (U D : Matrix (Fin 3) (Fin 3) ℂ) (x : Fields) (s t : Species) (v : Vec) :
    ∑ i, cur (slash v) ((leftHand U x s).1 i) ((leftHand D x t).2.1 i) = ∑ i, ∑ j, (Uᴴ * D) i j * cur (slash v * PL) (bars x s i) (psis x t j) := by
  simp only [leftHand, turned_sum, left_line]

/-- A pair of a left and a right part with the same charge, and what the photon and the Z do with it. -/
theorem hands_add (x : Fields) (s : Species) (q t : ℂ) :
    (∑ i, cur (slash ((k.e * q) • (Af x).1 + (k.gz * (t - k.sin ^ 2 * q)) • (Zf x).1) * PL) (bars x s i) (psis x s i))
        + ∑ i, cur (slash ((k.e * q) • (Af x).1 + (k.gz * (0 - k.sin ^ 2 * q)) • (Zf x).1) * PR) (bars x s i) (psis x s i)
      = k.e * q * (∑ i, cur (slash (Af x).1) (bars x s i) (psis x s i)) + k.gz * ∑ i, cur (slash (Zf x).1 * (t • PL - (q * k.sin ^ 2) • 1)) (bars x s i) (psis x s i) := by
  have one : ∀ v : Vec, ∀ χ ψ, cur (slash v) χ ψ = cur (slash v * PL) χ ψ + cur (slash v * PR) χ ψ := fun v χ ψ => by rw [← cur_add, ← Matrix.mul_add, PL_add_PR, Matrix.mul_one]
  simp only [slash_add, slash_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, cur_add, cur_sub, cur_smul, one (Zf x).1, one (Af x).1,
      Fin.sum_univ_three]
  ring

theorem sum_species {M : Type*} [AddCommMonoid M] (f : Species → M) : ∑ s, f s = f .nu + (f .el + (f .up + f .dn)) := by
  change Finset.sum {Species.nu, .el, .up, .dn} f = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]

variable {k} {u : Turns} {Yu Yd Ye : Matrix (Fin 3) (Fin 3) ℂ} {m : Species → Fin 3 → ℝ}

/-- `ψ̄ iγ·D ψ` of all matter is how it moves, and what it does with photon, Z and W. -/
theorem matter_eq (fit : u.Fit k Yu Yd Ye m) (x : Fields) :
    matterPart k (basic k u x) = (∑ s : Species, ∑ i, Complex.I * ∑ μ, cur (low μ * s.hands) (bars x s i) (dpsis x s μ i))
      + (term k u.V m .ffA x + term k u.V m .ffZ x + term k u.V m .ffW x) := by
  have q0 : (basic k u x).q 0 = leftHand u.Lu x .up := rfl
  have q1 : (basic k u x).q 1 = leftHand u.Ld x .dn := rfl
  have l0 : (basic k u x).l 0 = leftHand u.Le x .nu := rfl
  have l1 : (basic k u x).l 1 = leftHand u.Le x .el := rfl
  have e1 : (basic k u x).uR = rightHand u.Ru x .up := rfl
  have e2 : (basic k u x).dR = rightHand u.Rd x .dn := rfl
  have e3 : (basic k u x).eR = rightHand u.Re x .el := rfl
  have Yq : ((upQuark.YL : ℚ) : ℂ) = 1 / 3 := by simp [upQuark]
  have Yl : ((Electroweak.lepton.YL : ℚ) : ℂ) = -1 := by simp [Electroweak.lepton]
  have Yu' : ((upQuark.YR.getD 0 : ℚ) : ℂ) = 4 / 3 := by simp [upQuark]
  have Yd' : ((downQuark.YR.getD 0 : ℚ) : ℂ) = -2 / 3 := by simp [downQuark]
  have Ye' : ((Electroweak.lepton.YR.getD 0 : ℚ) : ℂ) = -2 := by simp [Electroweak.lepton]
  obtain ⟨a1, a2, a3, a4⟩ := mat_eq k u x (Y := 1 / 3) (q₀ := 2 / 3) (q₁ := -1 / 3) (by norm_num) (by norm_num)
  obtain ⟨b1, b2, b3, b4⟩ := mat_eq k u x (Y := -1) (q₀ := 0) (q₁ := -1) (by norm_num) (by norm_num)
  have c1 := right_eq k u x (Y := 4 / 3) (q := 2 / 3) (by norm_num)
  have c2 := right_eq k u x (Y := -2 / 3) (q := -1 / 3) (by norm_num)
  have c3 := right_eq k u x (Y := -2) (q := -1) (by norm_num)
  have V' : ∀ j i, (u.Ldᴴ * u.Lu) j i = conj (u.V i j) := by
    intro j i
    rw [← RCLike.star_def, ← conjTranspose_apply, Turns.V, conjTranspose_mul, conjTranspose_conjTranspose]
  -- both hands of each kind, and the neutrino's one
  have hu := hands_add k x .up (2 / 3) (1 / 2)
  have hd := hands_add k x .dn (-1 / 3) (-1 / 2)
  have he := hands_add k x .el (-1) (-1 / 2)
  have hn := hands_add k x .nu 0 (1 / 2)
  have hn' : ∑ i, cur (slash ((k.e * 0 : ℂ) • (Af x).1 + (k.gz * (0 - k.sin ^ 2 * 0) : ℂ) • (Zf x).1) * PR) (bars x .nu i) (psis x .nu i) = 0 := by simp [cur_apply]
  rw [hn', add_zero] at hn
  have mv : ∀ s, (∑ i, Complex.I * ∑ μ, cur (low μ * PL) (bars x s i) (dpsis x s μ i)) + ∑ i, Complex.I * ∑ μ, cur (low μ * PR) (bars x s i) (dpsis x s μ i)
      = ∑ i, Complex.I * ∑ μ, cur (low μ * 1) (bars x s i) (dpsis x s μ i) := by
    intro s
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp only [← cur_add, ← Matrix.mul_add, PL_add_PR]
  rw [matterPart, Yq, Yl, Yu', Yd', Ye', doublet_split, doublet_split, singlet_split, singlet_split, singlet_split]
  simp only [Fin.sum_univ_two (M := ℂ), a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, q0, q1, l0, l1, e1, e2, e3]
  rw [left_moves fit.Lu, left_moves fit.Ld, left_moves fit.Le, left_moves fit.Le, right_moves fit.Ru, right_moves fit.Rd, right_moves fit.Re, left_stays fit.Lu, left_stays fit.Ld,
    left_stays fit.Le, left_stays fit.Le, left_stays fit.Le, left_stays fit.Le, right_stays fit.Ru, right_stays fit.Rd, right_stays fit.Re, left_mixes, left_mixes]
  have VV : u.Luᴴ * u.Ld = u.V := rfl
  have pull : ∀ (c : ℂ) (f : Fin 3 → Fin 3 → ℂ) (g : Fin 3 → Fin 3 → ℂ), ∑ i, ∑ j, f i j * (c * g i j) = c * ∑ i, ∑ j, f i j * g i j := by
    intro c f g; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [V', VV, slash_smul (k.g / r2 : ℂ), Matrix.smul_mul, cur_smul, pull, ← Finset.mul_sum (s := (Finset.univ : Finset (Fin 3))) (a := (k.g / r2 : ℂ))]
  have Qs : Species.up.Q = 2 / 3 ∧ Species.dn.Q = -1 / 3 ∧ Species.el.Q = -1 ∧ Species.nu.Q = 0 := by
    simp [Species.Q, Species.kind, upQuark, downQuark, neutrino, Electroweak.lepton]
  have Ts : Species.up.T3 = 1 / 2 ∧ Species.dn.T3 = -1 / 2 ∧ Species.el.T3 = -1 / 2 ∧ Species.nu.T3 = 1 / 2 := by
    simp [Species.T3, Species.kind, upQuark, downQuark, neutrino, Electroweak.lepton]
  simp only [term, sum_species, Species.hands, Qs, Ts, ← mv]
  have p1 := pull (k.g / r2) u.V fun i j => cur (slash (Wp x).1 * PL) (bars x .up i) (psis x .dn j)
  beta_reduce at p1
  linear_combination -hu - hd - he - hn - p1

/-- The Higgs field with a left-handed doublet and a right-handed singlet, after the turns: masses and `1 + H/v`. `F` is the half of `Φ` or `Φ̃` that is not 0. -/
theorem yukawa_line {L R Y : Matrix (Fin 3) (Fin 3) ℂ} {μ : Fin 3 → ℝ} (h : Lᴴ * (((k.v / √2 : ℝ) : ℂ) • Y) * R = diagonal fun i => (μ i : ℂ)) (x : Fields) (s : Species) (H : ℂ) :
    (∑ i, ∑ j, Y i j * cur 1 (((k.v + H) / r2) • (leftHand L x s).1 i) ((rightHand R x s).2.1 j))
        + ∑ j, ∑ i, Yᴴ j i * cur 1 ((rightHand R x s).1 j) (((k.v + H) / r2) • (leftHand L x s).2.1 i)
      = (1 + H / k.v) * ∑ i, μ i * cur 1 (bars x s i) (psis x s i) := by
  have hv := v_complex k
  have hr := r2_ne
  have c : ((k.v / √2 : ℝ) : ℂ) = k.v / r2 := by simp [r2]
  rw [c] at h
  have a := mass_term (cur 1) h (fun j => bars x s j ᵥ* PR) (fun j => PR *ᵥ psis x s j)
  have b := mass_term_star (cur 1) h (fun j => bars x s j ᵥ* PL) (fun j => PL *ᵥ psis x s j)
  have cv : conj ((k.v : ℂ) / r2) = k.v / r2 := by simp [r2]
  simp only [cur_hands, Matrix.mul_one, PR_mul_PR, PL_mul_PL, conjTranspose_smul, RCLike.star_def, cv, Matrix.smul_apply, smul_eq_mul] at a b
  have f : (k.v + H) / r2 = (1 + H / k.v) * (k.v / r2) := by field_simp
  have one : ∀ χ ψ, cur 1 χ ψ = cur PR χ ψ + cur PL χ ψ := fun χ ψ => by rw [← cur_add, add_comm, PL_add_PR]
  have r1 : ∀ i j, Y i j * cur 1 (((k.v + H) / r2) • (leftHand L x s).1 i) ((rightHand R x s).2.1 j)
      = (1 + H / k.v) * (k.v / r2 * Y i j * cur 1 (unturn L (fun j => bars x s j ᵥ* PR) i) (turn R (fun j => PR *ᵥ psis x s j) j)) := by
    intro i j; simp only [leftHand, rightHand, map_smul, LinearMap.smul_apply, smul_eq_mul, f]; ring
  have r2' : ∀ j i, Yᴴ j i * cur 1 ((rightHand R x s).1 j) (((k.v + H) / r2) • (leftHand L x s).2.1 i)
      = (1 + H / k.v) * (k.v / r2 * Yᴴ j i * cur 1 (unturn R (fun j => bars x s j ᵥ* PL) j) (turn L (fun j => PL *ᵥ psis x s j) i)) := by
    intro j i; simp only [leftHand, rightHand, map_smul, smul_eq_mul, f]; ring
  simp only [r1, r2', ← Finset.mul_sum, a, b]
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp only [one, mul_add]

/-- The Yukawa terms are the masses, and the vertex of the Higgs with matter. -/
theorem yukawa_eq (fit : u.Fit k Yu Yd Ye m) (V : Matrix (Fin 3) (Fin 3) ℂ) (x : Fields) :
    yukawaPart Yu Yd Ye (basic k u x) = -(∑ s : Species, ∑ i, m s i * cur 1 (bars x s i) (psis x s i)) + term k V m .ffH x := by
  have hu := yukawa_line (k := k) fit.up x .up (Hf x).1
  have hd := yukawa_line (k := k) fit.dn x .dn (Hf x).1
  have he := yukawa_line (k := k) fit.el x .el (Hf x).1
  have q0 : (basic k u x).q 0 = leftHand u.Lu x .up := rfl
  have q1 : (basic k u x).q 1 = leftHand u.Ld x .dn := rfl
  have l1 : (basic k u x).l 1 = leftHand u.Le x .el := rfl
  have e1 : (basic k u x).uR = rightHand u.Ru x .up := rfl
  have e2 : (basic k u x).dR = rightHand u.Rd x .dn := rfl
  have e3 : (basic k u x).eR = rightHand u.Re x .el := rfl
  have f : (basic k u x).Φ = ![0, (k.v + (Hf x).1) / r2] := rfl
  have fc : (basic k u x).Φc = ![0, (k.v + (Hf x).1) / r2] := rfl
  simp only [yukawaPart, meetHiggsField, meetHiggsField', Fin.sum_univ_two (M := Dirac), f, fc, cons_val, neg_zero, zero_smul, zero_add, add_zero, q0, q1, l1, e1, e2, e3]
  have t : term k V m .ffH x = -((Hf x).1 / k.v * ∑ s : Species, ∑ i, m s i * cur 1 (bars x s i) (psis x s i)) := by
    simp only [term, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
  have n : ∑ i, (m .nu i : ℂ) * cur 1 (bars x .nu i) (psis x .nu i) = 0 := by simp [fit.nu]
  rw [t, sum_species, n]
  linear_combination -hu - hd - he

theorem sum_vertices {M : Type*} [AddCommMonoid M] (f : Vertex → M) : ∑ w, f w = f .ffA + (f .ffZ + (f .ffW + (f .ffH + (f .WWA + (f .WWZ + (f .WWH + (f .ZZH + (f .HHH + (f .WWWW
    + (f .WWZZ + (f .WWAA + (f .WWAZ + (f .WWHH + (f .ZZHH + f .HHHH)))))))))))))) := by
  change Finset.sum {Vertex.ffA, .ffZ, .ffW, .ffH, .WWA, .WWZ, .WWH, .ZZH, .HHH, .WWWW, .WWZZ, .WWAA, .WWAZ, .WWHH, .ZZHH, .HHHH} f = _
  iterate 15 rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

/-- **All vertices.** For any three Yukawa matrices, with the turns that make their masses diagonal, the Lagrangian of SU(2) × U(1) in the fields with a mass and a charge is the
free part and the terms of the sixteen vertices, and nothing else. `V` is `Lu† Ld`. -/
theorem lagrangian_eq (fit : u.Fit k Yu Yd Ye m) (x : Fields) : lagrangian k Yu Yd Ye (basic k u x) = free k m x + ∑ w : Vertex, term k u.V m w x := by
  have g := gauge_eq k u.V m x
  have h := higgs_eq k u.V m u x
  have a := matter_eq fit x
  have y := yukawa_eq fit u.V x
  have d : ∑ s : Species, ∑ i, (Complex.I * (∑ μ, cur (low μ * s.hands) (bars x s i) (dpsis x s μ i)) - m s i * cur 1 (bars x s i) (psis x s i))
      = (∑ s : Species, ∑ i, Complex.I * ∑ μ, cur (low μ * s.hands) (bars x s i) (dpsis x s μ i)) - ∑ s : Species, ∑ i, m s i * cur 1 (bars x s i) (psis x s i) := by
    simp only [Finset.sum_sub_distrib]
  rw [lagrangian, sum_vertices, free, d]
  have g' : gaugePart k (basic k u x).W (basic k u x).B = _ := g
  rw [g', h, a, y]
  ring

/-- Nineteen in all, with the three of gluons alone or gluons and quarks. -/
theorem nineteen : Fintype.card Vertex + 3 = 19 := by decide

/-- A term has as many fields as its vertex has legs. -/
theorem term_smul (V : Matrix (Fin 3) (Fin 3) ℂ) (w : Vertex) (t : ℂ) (x : Fields) : term k V m w (t • x) = t ^ w.legs * term k V m w x := by
  have c : ∀ F : Field, curl (t • F) = t • curl F := curl_smul t
  have s1 : ∀ (S : Fin 4 → Fin 4 → ℂ) (a b : Vec), con (t • S) (t • a) (t • b) = t ^ 3 * con S a b := by
    intro S a b; simp only [con, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]; ring
  cases w
  case WWA => simp only [term, Vertex.legs, Wp_smul, Wm_smul, Af_smul, cubic, c, Prod.smul_fst, s1]; ring
  case WWZ => simp only [term, Vertex.legs, Wp_smul, Wm_smul, Zf_smul, cubic, c, Prod.smul_fst, s1]; ring
  case ffA =>
    simp only [term, Vertex.legs, Af_smul, bars_smul, psis_smul, Prod.smul_fst, slash_smul, cur_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, sum_species,
        Fin.sum_univ_three]; ring
  case ffZ =>
    simp only [term, Vertex.legs, Zf_smul, bars_smul, psis_smul, Prod.smul_fst, slash_smul, Matrix.smul_mul, cur_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        sum_species,
      Fin.sum_univ_three]; ring
  case ffW =>
    simp only [term, Vertex.legs, Wp_smul, Wm_smul, bars_smul, psis_smul, Prod.smul_fst, slash_smul, Matrix.smul_mul, cur_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul,
      Fin.sum_univ_three]; ring
  case ffH =>
    simp only [term, Vertex.legs, Hf_smul, bars_smul, psis_smul, Prod.smul_fst, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, sum_species, Fin.sum_univ_three]; ring
  all_goals simp only [term, Vertex.legs, Wp_smul, Wm_smul, Zf_smul, Af_smul, Hf_smul, Prod.smul_fst, dot_smul_left, dot_smul_right, smul_eq_mul]; ring

/-- The free part has two. -/
theorem free_smul (t : ℂ) (x : Fields) : free k m (t • x) = t ^ 2 * free k m x := by
  have d : dot (Hf (t • x)).2 (Hf (t • x)).2 = t ^ 2 * dot (Hf x).2 (Hf x).2 := by simp only [Hf_smul, Prod.smul_snd, dot_smul_left, dot_smul_right]; ring
  simp only [free, d]
  simp only [Wp_smul, Wm_smul, Zf_smul, Af_smul, Hf_smul, bars_smul, psis_smul, dpsis_smul, curl_smul, pair_smul, pair_smul', Prod.smul_fst, dot_smul_left, dot_smul_right,
      Pi.smul_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, sum_species, Fin.sum_univ_three, Fin.sum_univ_four]
  ring

/-- So, with all fields made `t` times as large, what comes with `t³` is what the vertices with three legs say, and what comes with `t⁴` is what those with four say: no term is
counted in the wrong place. -/
theorem lagrangian_degrees (fit : u.Fit k Yu Yd Ye m) (t : ℂ) (x : Fields) :
    lagrangian k Yu Yd Ye (basic k u (t • x)) = t ^ 2 * free k m x + ∑ w : Vertex, t ^ w.legs * term k u.V m w x := by
  rw [lagrangian_eq fit, free_smul]
  simp only [term_smul]

/-! ### Lines that enter -/

/-- A W⁺, a W⁻, a Z, a photon and a Higgs that enter with the momentum `p`, and nothing else. -/
def inP (p a : Vec) : Fields := ((wave p a, 0, 0, 0), 0, 0)
def inM (p a : Vec) : Fields := ((0, wave p a, 0, 0), 0, 0)
def inZ (p a : Vec) : Fields := ((0, 0, wave p a, 0), 0, 0)
def inA (p a : Vec) : Fields := ((0, 0, 0, wave p a), 0, 0)
def inH (p : Vec) (h : ℂ) : Fields := (0, ripple p h, 0)
/-- Matter of kind `s` and generation `i` whose arrow enters, and one whose arrow leaves. -/
def enter (s : Species) (i : Fin 3) (p : Vec) (ψ : Dirac) : Fields := (0, 0, Pi.single s (0, Pi.single i ψ, fun μ => Pi.single i ((-Complex.I * p μ) • ψ)))
def leave (s : Species) (i : Fin 3) (χ : Dirac) : Fields := (0, 0, Pi.single s (Pi.single i χ, 0, 0))

@[simp] theorem wave_fst (p a : Vec) : (wave p a).1 = a := rfl
@[simp] theorem ripple_fst (p : Vec) (h : ℂ) : (ripple p h).1 = h := rfl
@[simp] theorem inP_at (p a : Vec) : Wp (inP p a) = wave p a ∧ Wm (inP p a) = 0 ∧ Zf (inP p a) = 0 ∧ Af (inP p a) = 0 ∧ Hf (inP p a) = 0 ∧ bars (inP p a) = 0
    ∧ psis (inP p a) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem inM_at (p a : Vec) : Wp (inM p a) = 0 ∧ Wm (inM p a) = wave p a ∧ Zf (inM p a) = 0 ∧ Af (inM p a) = 0 ∧ Hf (inM p a) = 0 ∧ bars (inM p a) = 0
    ∧ psis (inM p a) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem inZ_at (p a : Vec) : Wp (inZ p a) = 0 ∧ Wm (inZ p a) = 0 ∧ Zf (inZ p a) = wave p a ∧ Af (inZ p a) = 0 ∧ Hf (inZ p a) = 0 ∧ bars (inZ p a) = 0
    ∧ psis (inZ p a) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem inA_at (p a : Vec) : Wp (inA p a) = 0 ∧ Wm (inA p a) = 0 ∧ Zf (inA p a) = 0 ∧ Af (inA p a) = wave p a ∧ Hf (inA p a) = 0 ∧ bars (inA p a) = 0
    ∧ psis (inA p a) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem inH_at (p : Vec) (h : ℂ) : Wp (inH p h) = 0 ∧ Wm (inH p h) = 0 ∧ Zf (inH p h) = 0 ∧ Af (inH p h) = 0 ∧ Hf (inH p h) = ripple p h ∧ bars (inH p h) = 0
    ∧ psis (inH p h) = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
@[simp] theorem enter_at (s : Species) (i : Fin 3) (p : Vec) (ψ : Dirac) :
    Wp (enter s i p ψ) = 0 ∧ Wm (enter s i p ψ) = 0 ∧ Zf (enter s i p ψ) = 0 ∧ Af (enter s i p ψ) = 0 ∧ Hf (enter s i p ψ) = 0 ∧ bars (enter s i p ψ) = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  funext t j
  by_cases h : t = s
  · subst h; simp [bars, enter]
  · simp [bars, enter, Pi.single_eq_of_ne h]
@[simp] theorem leave_at (s : Species) (i : Fin 3) (χ : Dirac) :
    Wp (leave s i χ) = 0 ∧ Wm (leave s i χ) = 0 ∧ Zf (leave s i χ) = 0 ∧ Af (leave s i χ) = 0 ∧ Hf (leave s i χ) = 0 ∧ psis (leave s i χ) = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  funext t j
  by_cases h : t = s
  · subst h; simp [psis, leave]
  · simp [psis, leave, Pi.single_eq_of_ne h]
@[simp] theorem psis_enter (s t : Species) (i j : Fin 3) (p : Vec) (ψ : Dirac) : psis (enter s i p ψ) t j = if t = s then (if j = i then ψ else 0) else 0 := by
  by_cases h : t = s
  · subst h; by_cases h' : j = i
    · subst h'; simp [psis, enter]
    · simp [psis, enter, h']
  · simp [psis, enter, h]
@[simp] theorem bars_leave (s t : Species) (i j : Fin 3) (χ : Dirac) : bars (leave s i χ) t j = if t = s then (if j = i then χ else 0) else 0 := by
  by_cases h : t = s
  · subst h; by_cases h' : j = i
    · subst h'; simp [bars, leave]
    · simp [bars, leave, h']
  · simp [bars, leave, h]
@[simp] theorem cur_zero : cur 0 = 0 := by ext χ ψ; simp [cur]

/-! ### The rules -/

/-- `Γ^μνρ` of the guide with a wave put to each index: `g^μν(p₁−p₂)^ρ + g^νρ(p₂−p₃)^μ + g^ρμ(p₃−p₁)^ν`. -/
def Gam (p₁ a p₂ b p₃ c : Vec) : ℂ := dot a b * dot (p₁ - p₂) c + dot b c * dot (p₂ - p₃) a + dot c a * dot (p₃ - p₁) b

/-- `2 g^μν g^ρσ − g^μρ g^νσ − g^μσ g^νρ` with a wave put to each index. -/
def quad (a b c d : Vec) : ℂ := 2 * dot a b * dot c d - dot a c * dot b d - dot a d * dot b c

section Rules
variable (k : Weak) (V : Matrix (Fin 3) (Fin 3) ℂ) (m : Species → Fin 3 → ℝ) (p q r l a b c d : Vec) (h h' h'' h₄ : ℂ) (χ ψ : Dirac) (s s' : Species) (i j : Fin 3)

theorem cubic_wave : cubic (wave p a) (wave q b) (wave r c) = -Complex.I * Gam p a q b r c := by
  simp only [cubic, con_wave, wave_fst, Gam, dot_sub_left, dot_comm b a, dot_comm c a, dot_comm c b]; ring

/-- `W⁺W⁻γ` is `+ieΓ`. -/
theorem rule_WWA : Complex.I * three (term k V m .WWA) (inP p a) (inM q b) (inA r c) = Complex.I * k.e * Gam p a q b r c := by
  simp [three, term, cubic]
  have := cubic_wave p q r a b c
  simp only [cubic, wave_fst] at this
  linear_combination (Complex.I * Complex.I * k.e) * this - Complex.I * k.e * Gam p a q b r c * Complex.I_mul_I

/-- `W⁺W⁻Z` is `+ig cos θ Γ`. -/
theorem rule_WWZ : Complex.I * three (term k V m .WWZ) (inP p a) (inM q b) (inZ r c) = Complex.I * (k.g * k.cos) * Gam p a q b r c := by
  simp [three, term, cubic]
  have := cubic_wave p q r a b c
  simp only [cubic, wave_fst] at this
  linear_combination (Complex.I * Complex.I * (k.g * k.cos)) * this - Complex.I * (k.g * k.cos) * Gam p a q b r c * Complex.I_mul_I

/-- `W⁺W⁺W⁻W⁻` is `ig²(2gg − gg − gg)`, with the two that are alike first. -/
theorem rule_WWWW : Complex.I * four (term k V m .WWWW) (inP p a) (inP q b) (inM r c) (inM l d) = Complex.I * k.g ^ 2 * quad a b c d := by
  simp [four, term, quad, dot_add_left, dot_add_right]
  rw [dot_comm b a, dot_comm d c]; ring

theorem rule_WWZZ : Complex.I * four (term k V m .WWZZ) (inP p a) (inM q b) (inZ r c) (inZ l d) = -Complex.I * (k.g ^ 2 * k.cos ^ 2) * quad a b c d := by
  simp [four, term, quad, dot_add_left, dot_add_right]
  rw [dot_comm d c]; ring

theorem rule_WWAA : Complex.I * four (term k V m .WWAA) (inP p a) (inM q b) (inA r c) (inA l d) = -Complex.I * k.e ^ 2 * quad a b c d := by
  simp [four, term, quad, dot_add_left, dot_add_right]
  rw [dot_comm d c]; ring

theorem rule_WWAZ : Complex.I * four (term k V m .WWAZ) (inP p a) (inM q b) (inA r c) (inZ l d) = -Complex.I * (k.e * k.g * k.cos) * quad a b c d := by
  simp [four, term, quad]; ring

/-- `WWH` is `2i(m_W²/v)g^μν`. -/
theorem rule_WWH : Complex.I * three (term k V m .WWH) (inP p a) (inM q b) (inH r h) = 2 * Complex.I * (k.mW ^ 2 / k.v) * dot a b * h := by
  simp [three, term]; ring

/-- `ZZH` is `2i(m_Z²/v)g^μν`: the term has half of it, because the two Z are alike. -/
theorem rule_ZZH : Complex.I * three (term k V m .ZZH) (inZ p a) (inZ q b) (inH r h) = 2 * Complex.I * (k.mZ ^ 2 / k.v) * dot a b * h := by
  simp [three, term, dot_add_left, dot_add_right]
  rw [dot_comm b a]; ring

theorem rule_WWHH : Complex.I * four (term k V m .WWHH) (inP p a) (inM q b) (inH r h) (inH l h') = 2 * Complex.I * (k.mW ^ 2 / k.v ^ 2) * dot a b * h * h' := by
  simp [four, term]; ring

theorem rule_ZZHH : Complex.I * four (term k V m .ZZHH) (inZ p a) (inZ q b) (inH r h) (inH l h') = 2 * Complex.I * (k.mZ ^ 2 / k.v ^ 2) * dot a b * h * h' := by
  simp [four, term, dot_add_left, dot_add_right]
  rw [dot_comm b a]; field_simp; ring

/-- `HHH` is `−3i m_H²/v`: 6 ways to put three waves into `H³`. -/
theorem rule_HHH : Complex.I * three (term k V m .HHH) (inH p h) (inH q h') (inH r h'') = -3 * Complex.I * (k.mH ^ 2 / k.v) * h * h' * h'' := by
  simp [three, term]; field_simp; ring

/-- `HHHH` is `−3i m_H²/v²`: 24 ways for `H⁴`. -/
theorem rule_HHHH : Complex.I * four (term k V m .HHHH) (inH p h) (inH q h') (inH r h'') (inH l h₄) = -3 * Complex.I * (k.mH ^ 2 / k.v ^ 2) * h * h' * h'' * h₄ := by
  simp [four, term]; field_simp; ring

/-- Matter and photon: `−ieQγ^μ`, and nothing between two different kinds or generations. -/
theorem rule_ffA : Complex.I * three (term k V m .ffA) (enter s i p ψ) (leave s' j χ) (inA q a) = if s = s' ∧ i = j then -Complex.I * k.e * s.Q * cur (slash a) χ ψ else 0 := by
  by_cases hs : s = s'
  · subst hs
    by_cases hi : i = j
    · subst hi
      simp [three, term, apply_ite, ite_apply]; ring
    · simp [three, term, apply_ite, ite_apply, hi]
  · simp [three, term, apply_ite, ite_apply, hs]

/-- Matter and Z: `−(ig/cos θ)γ^μ(T₃P_L − Q sin²θ)`, and nothing between two different kinds or generations. -/
theorem rule_ffZ : Complex.I * three (term k V m .ffZ) (enter s i p ψ) (leave s' j χ) (inZ q a)
    = if s = s' ∧ i = j then -Complex.I * (k.g / k.cos) * cur (slash a * (s.T3 • PL - (s.Q * k.sin ^ 2) • 1)) χ ψ else 0 := by
  have z : (k.g : ℂ) / k.cos = k.gz := by exact_mod_cast k.gz_eq.symm
  rw [z]
  by_cases hs : s = s'
  · subst hs
    by_cases hi : i = j
    · subst hi
      simp [three, term, apply_ite, ite_apply]; ring
    · simp [three, term, apply_ite, ite_apply, hi]
  · simp [three, term, apply_ite, ite_apply, hs]

/-- Matter and Higgs: `−im/v`. -/
theorem rule_ffH : Complex.I * three (term k V m .ffH) (enter s i p ψ) (leave s' j χ) (inH q h) = if s = s' ∧ i = j then -Complex.I * (m s i / k.v) * cur 1 χ ψ * h else 0 := by
  by_cases hs : s = s'
  · subst hs
    by_cases hi : i = j
    · subst hi
      simp [three, term, apply_ite, ite_apply]; ring
    · simp [three, term, apply_ite, ite_apply, hi]
  · simp [three, term, apply_ite, ite_apply, hs]

/-- A down-type quark that takes up a W⁺ and leaves as an up-type one: `−(ig/√2)V_ij γ^μP_L`. -/
theorem rule_ffW : Complex.I * three (term k V m .ffW) (enter .dn j p ψ) (leave .up i χ) (inP q a) = -Complex.I * (k.g / r2) * V i j * cur (slash a * PL) χ ψ := by
  simp [three, term, apply_ite, ite_apply]; ring

/-- The way back has `V*_ij`. -/
theorem rule_ffW' : Complex.I * three (term k V m .ffW) (enter .up i p ψ) (leave .dn j χ) (inM q a) = -Complex.I * (k.g / r2) * conj (V i j) * cur (slash a * PL) χ ψ := by
  simp [three, term, apply_ite, ite_apply]; ring

/-- Leptons: the W stays inside one generation, with 1 in place of `V`. -/
theorem rule_lnW : Complex.I * three (term k V m .ffW) (enter .el j p ψ) (leave .nu i χ) (inP q a) = if i = j then -Complex.I * (k.g / r2) * cur (slash a * PL) χ ψ else 0 := by
  by_cases hi : i = j
  · subst hi; simp [three, term, apply_ite, ite_apply]; ring
  · simp [three, term, apply_ite, ite_apply, hi, Ne.symm hi]
theorem rule_lnW' : Complex.I * three (term k V m .ffW) (enter .nu i p ψ) (leave .el j χ) (inM q a) = if i = j then -Complex.I * (k.g / r2) * cur (slash a * PL) χ ψ else 0 := by
  by_cases hi : i = j
  · subst hi; simp [three, term, apply_ite, ite_apply]; ring
  · simp [three, term, apply_ite, ite_apply, hi]

end Rules

/-! ### What `meet` in `feynman.js` does

`meet` fills in all lines of a vertex but one. What comes out goes on along the line that is left, and the last one is closed with the code's `dot` for a boson, or with
`Σ v_i w_i` for matter and Higgs. Below, each branch of `meet` is written as in the code, closed with a wave `w` of the line that was left, and compared with the rule from the
Lagrangian. -/

section Meet
variable (k : Weak) (V : Matrix (Fin 3) (Fin 3) ℂ) (m : Species → Fin 3 → ℝ)

/-- `strengths("weak")` for the masses and the `G_F` of this Lagrangian. -/
noncomputable def code : Strengths := strengths k.mW k.mZ (fermi k.g k.mW)

/-- `hands(vertex, f, k)`: the strengths for the left and the right hand, with the `i` in front left out. -/
noncomputable def hands (c : Strengths) (photon : Bool) (s : Species) : ℂ × ℂ :=
  if photon then (-c.e * s.Q, -c.e * s.Q) else (-c.gz * (s.T3 - s.Q * c.s2), c.gz * s.Q * c.s2)

/-- `triple(vertex, k)`, a complex number: `[0, e]` or `[0, g cos θ]`. -/
noncomputable def triple (c : Strengths) (photon : Bool) : ℂ := if photon then Complex.I * c.e else Complex.I * (c.g * c.cos)

/-- A row and a column that make a boson: `times(v, 0, 1)` with `v = left χ₂σ̄^μψ_L + right χ₁σ^μψ_R`, written out as in the code. -/
def meetVector (left right : ℂ) (χ ψ : Dirac) : Vec :=
  let part (c s : ℂ) (χ₀ χ₁ ψ₀ ψ₁ : ℂ) : Vec := ![c * (χ₀ * ψ₀ + χ₁ * ψ₁), s * c * (χ₀ * ψ₁ + χ₁ * ψ₀), s * c * (-Complex.I * (χ₀ * ψ₁) + Complex.I * (χ₁ * ψ₀)),
      s * c * (χ₀ * ψ₀ - χ₁ * ψ₁)]
  Complex.I • (part left (-1) (χ (.inr 0)) (χ (.inr 1)) (ψ (.inl 0)) (ψ (.inl 1)) + part right 1 (χ (.inl 0)) (χ (.inl 1)) (ψ (.inr 0)) (ψ (.inr 1)))

/-- A column that takes up a boson `b`: `slash(o, 4, b, 1, col, 0, 0, left)` and `slash(o, 0, b, −1, col, 4, 0, right)`. -/
def meetColumn (left right : ℂ) (b : Vec) (ψ : Dirac) : Dirac :=
  Sum.elim ((Complex.I * right) • (sig b *ᵥ fun i => ψ (.inr i))) ((Complex.I * left) • (bar b *ᵥ fun i => ψ (.inl i)))

/-- A row that takes up a boson `b`: `hsals(o, 0, b, 1, row, 4, 0, left)` and `hsals(o, 4, b, −1, row, 0, 0, right)`. -/
def meetRow (left right : ℂ) (b : Vec) (χ : Dirac) : Dirac :=
  Sum.elim ((Complex.I * left) • ((fun i => χ (.inr i)) ᵥ* bar b)) ((Complex.I * right) • ((fun i => χ (.inl i)) ᵥ* sig b))

/-- The three ways round come to the same number, `i ψ̄ γ·w (left P_L + right P_R) ψ`. -/
theorem meetVector_fits (left right : ℂ) (χ ψ : Dirac) (w : Vec) : dot (meetVector left right χ ψ) w = Complex.I * cur (slash w * (left • PL + right • PR)) χ ψ := by
  simp [meetVector, dot, cur_apply, slash, PL, PR, fromBlocks_smul, fromBlocks_add, fromBlocks_multiply, sig, bar, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring
theorem meetColumn_fits (left right : ℂ) (χ ψ : Dirac) (b : Vec) : χ ⬝ᵥ meetColumn left right b ψ = Complex.I * cur (slash b * (left • PL + right • PR)) χ ψ := by
  simp [meetColumn, cur_apply, slash, PL, PR, fromBlocks_smul, fromBlocks_add, fromBlocks_multiply, sig, bar, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring
theorem meetRow_fits (left right : ℂ) (χ ψ : Dirac) (b : Vec) : meetRow left right b χ ⬝ᵥ ψ = Complex.I * cur (slash b * (left • PL + right • PR)) χ ψ := by
  simp [meetRow, cur_apply, slash, PL, PR, fromBlocks_smul, fromBlocks_add, fromBlocks_multiply, sig, bar, dotProduct, mulVec, vecHead, vecTail, Fintype.sum_sum_type,
      Fin.sum_univ_two]
  ring

/-- With `hands` that number is the rule from the Lagrangian, for the photon and the Z and each of the twelve kinds of matter. -/
theorem hands_fits (s : Species) (i : Fin 3) (p q a : Vec) (χ ψ : Dirac) :
    Complex.I * cur (slash a * ((hands (code k) true s).1 • PL + (hands (code k) true s).2 • PR)) χ ψ = Complex.I * three (term k V m .ffA) (enter s i p ψ) (leave s i χ) (inA q a)
    ∧ Complex.I * cur (slash a * ((hands (code k) false s).1 • PL + (hands (code k) false s).2 • PR)) χ ψ = Complex.I * three (term k V m .ffZ) (enter s i p ψ)
        (leave s i χ) (inZ q a) := by
  have z : (k.g : ℂ) / k.cos = k.gz := by exact_mod_cast k.gz_eq.symm
  have one : (1 : Matrix Spin Spin ℂ) = PL + PR := PL_add_PR.symm
  rw [rule_ffA, rule_ffZ, code, strengths_fit, z]
  simp only [hands, and_self, ite_true, Bool.false_eq_true, ite_false, one]
  constructor
  · rw [← smul_add, ← one, Matrix.mul_smul, Matrix.mul_one, cur_smul]; ring
  · simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, cur_add, cur_sub, cur_smul]; push_cast; ring

/-- For the W, `left = −(g/√2) V_ij` and `right = 0`, both ways, with the lab's real table; for leptons with 1. -/
theorem handsW_fits (i j : Fin 3) (p q a : Vec) (χ ψ : Dirac) :
    let V := codeCkm.map Complex.ofReal
    let left (mix : ℂ) : ℂ := -(code k).g / r2 * mix
    Complex.I * cur (slash a * (left (codeCkm i j) • PL + (0 : ℂ) • PR)) χ ψ = Complex.I * three (term k V m .ffW) (enter .dn j p ψ) (leave .up i χ) (inP q a)
    ∧ Complex.I * cur (slash a * (left (codeCkm i j) • PL + (0 : ℂ) • PR)) χ ψ = Complex.I * three (term k V m .ffW) (enter .up i p ψ) (leave .dn j χ) (inM q a)
    ∧ Complex.I * cur (slash a * (left 1 • PL + (0 : ℂ) • PR)) χ ψ = Complex.I * three (term k V m .ffW) (enter .el i p ψ) (leave .nu i χ) (inP q a)
    ∧ Complex.I * cur (slash a * (left 1 • PL + (0 : ℂ) • PR)) χ ψ = Complex.I * three (term k V m .ffW) (enter .nu i p ψ) (leave .el i χ) (inM q a) := by
  intro V left
  rw [rule_ffW, rule_ffW', rule_lnW, rule_lnW']
  simp only [left, V, code, strengths_fit, zero_smul, add_zero, Matrix.mul_smul, cur_smul, Matrix.map_apply, Complex.conj_ofReal, ite_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The branches for matter and Higgs, with `left = −m/v`: a scalar from a row and a column, or the line itself times `i left b`. -/
theorem meetMass_fits (s : Species) (i : Fin 3) (p q : Vec) (h : ℂ) (χ ψ : Dirac) :
    let left : ℂ := -m s i / (code k).v
    let rule := Complex.I * three (term k V m .ffH) (enter s i p ψ) (leave s i χ) (inH q h)
    Complex.I * left * (∑ n, χ n * ψ n) * h = rule ∧ ∑ n, χ n * ((Complex.I * left * h) • ψ) n = rule ∧ ∑ n, ((Complex.I * left * h) • χ) n * ψ n = rule := by
  intro left rule
  have e : rule = Complex.I * left * (∑ n, χ n * ψ n) * h := by
    simp only [rule, left, rule_ffH, code, strengths_fit, and_self, ite_true, cur_apply, one_mulVec, dotProduct]; ring
  rw [e]
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul] <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- The branch for three bosons. The code puts the two lines `a`, `b` that are there in such an order that the third comes last when the three go round; `q` is the momentum that
the third enters with. -/
def meetThree (c : ℂ) (pa a pb b : Vec) : Vec :=
  let q := -(pa + pb)
  c • (dot a b • (pa - pb) + dot a (pb - q) • b + dot b (q - pa) • a)

theorem meetThree_eq (c : ℂ) (pa a pb b w : Vec) : dot (meetThree c pa a pb b) w = c * Gam pa a pb b (-(pa + pb)) w := by
  simp only [meetThree, Gam, dot_smul_left, dot_add_left, dot_comm a (pb - _), dot_comm b (_ - pa), dot_comm w a]; ring

/-- `Γ` stays the same when its three lines go round. -/
theorem Gam_round (p₁ a p₂ b p₃ c : Vec) : Gam p₁ a p₂ b p₃ c = Gam p₂ b p₃ c p₁ a := by simp only [Gam]; ring

/-- Whichever line is left, photon or Z, W⁺, or W⁻, what `meet` sends on is the rule for the three. -/
theorem meetThree_fits (p a q b w : Vec) :
    dot (meetThree (triple (code k) true) p a q b) w = Complex.I * three (term k V m .WWA) (inP p a) (inM q b) (inA (-(p + q)) w)
    ∧ dot (meetThree (triple (code k) true) p a q b) w = Complex.I * three (term k V m .WWA) (inP (-(p + q)) w) (inM p a) (inA q b)
    ∧ dot (meetThree (triple (code k) true) p a q b) w = Complex.I * three (term k V m .WWA) (inP q b) (inM (-(p + q)) w) (inA p a)
    ∧ dot (meetThree (triple (code k) false) p a q b) w = Complex.I * three (term k V m .WWZ) (inP p a) (inM q b) (inZ (-(p + q)) w)
    ∧ dot (meetThree (triple (code k) false) p a q b) w = Complex.I * three (term k V m .WWZ) (inP (-(p + q)) w) (inM p a) (inZ q b)
    ∧ dot (meetThree (triple (code k) false) p a q b) w = Complex.I * three (term k V m .WWZ) (inP q b) (inM (-(p + q)) w) (inZ p a) := by
  have g1 := Gam_round (-(p + q)) w p a q b
  have g2 := Gam_round p a q b (-(p + q)) w
  simp only [rule_WWA, rule_WWZ, meetThree_eq, triple, code, strengths_fit, ite_true, Bool.false_eq_true, ite_false, g1, g2, and_self]

/-- The branch for four bosons with a W: `mate` is the line there that pairs with the one that is left, `x` and `y` are the other two, and the strength `c` comes with an `i`. -/
def meetFour (c : ℂ) (mate x y : Vec) : Vec := (Complex.I * c) • ((2 * dot x y) • mate + (-dot mate y) • x + (-dot mate x) • y)

theorem meetFour_eq (c : ℂ) (mate x y w : Vec) :
    dot (meetFour c mate x y) w = Complex.I * c * quad mate w x y ∧ quad mate w x y = quad w mate x y ∧ quad mate w x y = quad w mate y x ∧ quad mate w x y = quad mate w y x
      ∧ quad mate w x y = quad x y mate w ∧ quad mate w x y = quad x y w mate ∧ quad mate w x y = quad y x mate w := by
  simp only [meetFour, quad, dot]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Whichever line is left. For W⁺W⁺W⁻W⁻ the mate is the other W of the same sign, else it is the other W if a W is left, and the other neutral boson if one of those is. -/
theorem meetFour_fits (p q r l a b c d : Vec) :
    let K := code k
    dot (meetFour (K.g ^ 2) a c d) b = Complex.I * four (term k V m .WWWW) (inP p a) (inP q b) (inM r c) (inM l d)
    ∧ dot (meetFour (K.g ^ 2) c a b) d = Complex.I * four (term k V m .WWWW) (inP p a) (inP q b) (inM r c) (inM l d)
    ∧ (∀ x, x = Complex.I * four (term k V m .WWZZ) (inP p a) (inM q b) (inZ r c) (inZ l d) →
        dot (meetFour (-(K.g * K.cos) ^ 2) a c d) b = x ∧ dot (meetFour (-(K.g * K.cos) ^ 2) b c d) a = x ∧ dot (meetFour (-(K.g * K.cos) ^ 2) c a b) d = x)
    ∧ (∀ x, x = Complex.I * four (term k V m .WWAA) (inP p a) (inM q b) (inA r c) (inA l d) →
        dot (meetFour (-K.e ^ 2) a c d) b = x ∧ dot (meetFour (-K.e ^ 2) b c d) a = x ∧ dot (meetFour (-K.e ^ 2) c a b) d = x)
    ∧ ∀ x, x = Complex.I * four (term k V m .WWAZ) (inP p a) (inM q b) (inA r c) (inZ l d) →
        dot (meetFour (-(K.e * K.g * K.cos)) a c d) b = x ∧ dot (meetFour (-(K.e * K.g * K.cos)) b c d) a = x ∧ dot (meetFour (-(K.e * K.g * K.cos)) c a b) d = x
          ∧ dot (meetFour (-(K.e * K.g * K.cos)) d a b) c = x := by
  intro K
  have hb := meetFour_eq (w := b) (mate := a) (x := c) (y := d)
  have ha := meetFour_eq (w := a) (mate := b) (x := c) (y := d)
  have hd := meetFour_eq (w := d) (mate := c) (x := a) (y := b)
  have hc := meetFour_eq (w := c) (mate := d) (x := a) (y := b)
  simp only [K, code, strengths_fit, rule_WWWW, rule_WWZZ, rule_WWAA, rule_WWAZ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [(hb _).1]
  · rw [(hd _).1, (hd 0).2.2.2.2.1]
  · rintro _ rfl
    rw [(hb _).1, (ha _).1, (hd _).1, (hd 0).2.2.2.2.1, (ha 0).2.1]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro _ rfl
    rw [(hb _).1, (ha _).1, (hd _).1, (hd 0).2.2.2.2.1, (ha 0).2.1]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  · rintro _ rfl
    rw [(hb _).1, (ha _).1, (hd _).1, (hc _).1, (hd 0).2.2.2.2.1, (ha 0).2.1, (hc 0).2.2.2.2.2.1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The strength in the last branch: `(−3 if all are Higgs, else 2) · m²/v^(lines − 1)`, where `lines` are those that are there. -/
noncomputable def higgsStrength (all : Bool) (M v : ℝ) (lines : ℕ) : ℝ := (if all then -3 else 2) * M * M / v ^ (lines - 1)

/-- The last branch, the Higgs with two bosons or with itself, for two or three lines there: `i c` times the product of the Higgs waves, times the metric between the bosons. -/
theorem meetBosons_fits (p q r l a b : Vec) (h h' h₂ h₃ : ℂ) :
    let v := (code k).v
    let cW (n : ℕ) : ℂ := Complex.I * higgsStrength false k.mW v n
    let cZ (n : ℕ) : ℂ := Complex.I * higgsStrength false k.mZ v n
    let cH (n : ℕ) : ℂ := Complex.I * higgsStrength true k.mH v n
    (∀ x, x = Complex.I * three (term k V m .WWH) (inP p a) (inM q b) (inH r h) → cW 2 * dot a b * h = x ∧ dot ((cW 2 * h) • a) b = x ∧ dot ((cW 2 * h) • b) a = x)
    ∧ (∀ x, x = Complex.I * three (term k V m .ZZH) (inZ p a) (inZ q b) (inH r h) → cZ 2 * dot a b * h = x ∧ dot ((cZ 2 * h) • a) b = x)
    ∧ cH 2 * h * h' * h₂ = Complex.I * three (term k V m .HHH) (inH p h) (inH q h') (inH r h₂)
    ∧ (∀ x, x = Complex.I * four (term k V m .WWHH) (inP p a) (inM q b) (inH r h) (inH l h') →
        cW 3 * h * dot a b * h' = x ∧ dot ((cW 3 * h * h') • a) b = x ∧ dot ((cW 3 * h * h') • b) a = x)
    ∧ (∀ x, x = Complex.I * four (term k V m .ZZHH) (inZ p a) (inZ q b) (inH r h) (inH l h') → cZ 3 * h * dot a b * h' = x ∧ dot ((cZ 3 * h * h') • a) b = x)
    ∧ cH 3 * h * h' * h₂ * h₃ = Complex.I * four (term k V m .HHHH) (inH p h) (inH q h') (inH r h₂) (inH l h₃) := by
  intro v cW cZ cH
  simp only [cW, cZ, cH, v, code, strengths_fit, higgsStrength, rule_WWH, rule_ZZH, rule_HHH, rule_WWHH, rule_ZZHH, rule_HHHH, dot_smul_left, dot_comm b a, ite_true,
      Bool.false_eq_true, ite_false]
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (rintro _ rfl; refine ⟨?_, ?_, ?_⟩ <;> ring) | (rintro _ rfl; refine ⟨?_, ?_⟩ <;> ring) | ring

end Meet

end QMKitChecks.WeakVertices
