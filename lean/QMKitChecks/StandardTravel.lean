/-
The propagators of the Standard Model lab as one, for every particle at once, and what the factors `i` of rules and propagators come to in a diagram.
-/
import QMKitChecks.StandardFields

/-!
# How the particles of the lab travel

* `Particle` : the 18 names that a line can have: gluon, W⁺, W⁻, Z, photon, Higgs and twelve kinds of matter. The colours stay together in one line.
* `labBoson`, `labColumn`, `labRow` : `travel` in the code without widths, from what a vertex says to the wave that leaves it. They are `Polarisation.travel`,
  `Polarisation.travelHiggs`, `Spinors.travelColumn` and `Spinors.travelRow`.
* `travels` : the same without their `i`, as `Matter.Travel` wants it. `undone` : they undo the free part of the Lagrangian for every momentum that is on no mass shell, `Off`.
* `labLine`, `labClose` : a diagram as the lab has it, with `i` in every rule and in every propagator.
* `labLine_eq` : a line inside carries the same wave with and without them, since every vertex brings `i` and every line brings `−i` against `travels`. `labClose_eq` : so a whole
  diagram of the lab is `i` times that without, whatever it looks like: one more vertex than lines inside. That is why the lab takes `ℳ = −i` times the product of its rules.
-/

namespace QMKitChecks.StandardTravel

open Finset Matrix Minkowski Electroweak WeakVertices StandardFields Trees
open Polarisation (procaOp travelHiggs)
open Spinors (travelColumn travelRow)

noncomputable section

/-! ### The names of the lines -/

/-- The bosons of the lab. -/
inductive Carrier | gluon | wplus | wminus | z | photon | higgs
  deriving DecidableEq

instance : Fintype Carrier := ⟨{.gluon, .wplus, .wminus, .z, .photon, .higgs}, by rintro ⟨⟩ <;> decide⟩

theorem sum_carriers {M : Type*} [AddCommMonoid M] (f : Carrier → M) : ∑ c, f c = f .gluon + (f .wplus + (f .wminus + (f .z + (f .photon + f .higgs)))) := by
  change Finset.sum {Carrier.gluon, .wplus, .wminus, .z, .photon, .higgs} f = _
  iterate 5 rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

/-- What a line can be: a boson, or matter of one kind and generation. An antiparticle has the name of its particle; its line is a row. -/
abbrev Particle := Carrier ⊕ (Species × Fin 3)

/-- The part of a wave of bosons that is this one. -/
def onlyForce : Carrier → Force →ₗ[ℂ] Force
  | .gluon => LinearMap.prodMap .id 0
  | .wplus => LinearMap.prodMap 0 (LinearMap.prodMap .id 0)
  | .wminus => LinearMap.prodMap 0 (LinearMap.prodMap 0 (LinearMap.prodMap .id 0))
  | .z => LinearMap.prodMap 0 (LinearMap.prodMap 0 (LinearMap.prodMap 0 (LinearMap.prodMap .id 0)))
  | .photon => LinearMap.prodMap 0 (LinearMap.prodMap 0 (LinearMap.prodMap 0 (LinearMap.prodMap 0 (LinearMap.prodMap .id 0))))
  | .higgs => LinearMap.prodMap 0 (LinearMap.prodMap 0 (LinearMap.prodMap 0 (LinearMap.prodMap 0 (LinearMap.prodMap 0 .id))))

/-- The part of a row or column that is this kind of matter, in all its colours. -/
def onlyStuff (k : Species × Fin 3) : Stuff →ₗ[ℂ] Stuff where
  toFun ψ a := if (a.species, a.gen) = k then ψ a else 0
  map_add' x y := by funext a; by_cases h : (a.species, a.gen) = k <;> simp [h]
  map_smul' c x := by funext a; by_cases h : (a.species, a.gen) = k <;> simp [h]

def onlyBoson : Particle → Force →ₗ[ℂ] Force
  | .inl c => onlyForce c
  | .inr _ => 0

def onlyMatter : Particle → Stuff →ₗ[ℂ] Stuff
  | .inl _ => 0
  | .inr k => onlyStuff k

theorem onlyBoson_all (x : Force) : ∑ k, onlyBoson k x = x := by
  rw [Fintype.sum_sum_type, sum_carriers]
  simp [onlyBoson, onlyForce]

theorem onlyMatter_all (ψ : Stuff) : ∑ k, onlyMatter k ψ = ψ := by
  rw [Fintype.sum_sum_type]
  funext a
  simp [onlyMatter, onlyStuff, Finset.sum_apply]

/-! ### The propagators of the lab -/

/-- `1/(p² − m²)`, which `share` in the code is without a width (`Spinors.share_eq`). -/
def over (p : Vec) (m : ℝ) : ℂ := 1 / (dot p p - (m : ℂ) ^ 2)

/-- For a real momentum it is the code's `share`. -/
theorem over_eq (p : Spinors.Real4) (m : ℝ) (h : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m ≠ 0) :
    over (Spinors.vec p) m = Spinors.share (p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m) 0 := by
  rw [over, Spinors.share_eq _ _ (.inl h)]
  congr 1
  simp only [dot, Spinors.vec]
  push_cast
  ring

/-- The vector `J` that a vertex passes on, from what it says to any wave: `J·x`. -/
def raise : Module.Dual ℂ Vec →ₗ[ℂ] Vec where
  toFun j μ := eta μ * j (Pi.single μ 1)
  map_add' i j := by funext μ; simp [mul_add]
  map_smul' c j := by funext μ; simp [mul_left_comm]

theorem dot_raise (j : Module.Dual ℂ Vec) (x : Vec) : dot x (raise j) = j x := by
  have e : x = ∑ μ, x μ • (Pi.single μ 1 : Vec) := by funext ν; simp [Finset.sum_apply, Pi.single_apply]
  rw [Fin.sum_univ_four] at e
  conv_rhs => rw [e]
  simp only [map_add, map_smul, smul_eq_mul, raise, LinearMap.coe_mk, AddHom.coe_mk, dot, eta, Matrix.cons_val]
  ring

theorem travel_add (d : ℂ) (p : Vec) (m : ℝ) (J K : Vec) : Polarisation.travel d p m (J + K) = Polarisation.travel d p m J + Polarisation.travel d p m K := by
  simp only [Polarisation.travel, dot_add_left]
  split_ifs <;> module
theorem travel_smul (d : ℂ) (p : Vec) (m : ℝ) (c : ℂ) (J : Vec) : Polarisation.travel d p m (c • J) = c • Polarisation.travel d p m J := by
  simp only [Polarisation.travel, dot_smul_left]
  split_ifs <;> module

/-- Where each boson stands in a wave. -/
def inGlu (a : Fin 8) : Vec →ₗ[ℂ] Force := .inl ℂ _ _ ∘ₗ LinearMap.single ℂ (fun _ => Vec) a
def inWp : Vec →ₗ[ℂ] Force := .inr ℂ _ _ ∘ₗ .inl ℂ _ _
def inWm : Vec →ₗ[ℂ] Force := .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .inl ℂ _ _
def inZed : Vec →ₗ[ℂ] Force := .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .inl ℂ _ _
def inPho : Vec →ₗ[ℂ] Force := .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .inl ℂ _ _
def inHig : ℂ →ₗ[ℂ] Force := .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _

theorem force_parts (x : Force) : x = ∑ a, inGlu a (glu a x) + inWp (wp x) + inWm (wm x) + inZed (zed x) + inPho (pho x) + inHig (hig x) := by
  have g : ∑ a, inGlu a (glu a x) = (x.1, 0) := by
    simp only [inGlu, LinearMap.comp_apply, ← map_sum, LinearMap.single_apply, glu, LinearMap.proj_apply, LinearMap.fst_apply, Finset.univ_sum_single]
    rfl
  rw [g]
  simp [inWp, inWm, inZed, inPho, inHig, wp, wm, StandardFields.zed, pho, hig]

variable (n : Numbers)

/-- `travel` for all bosons: `−i(g − pp/m²)/(p² − m²)` for W and Z, `−ig/p²` for photon and gluons, `i/(p² − m²)` for the Higgs. What a vertex says to a W⁻ goes on as a W⁺, and
the other way round. -/
def labBoson (p : Vec) : Module.Dual ℂ Force →ₗ[ℂ] Force where
  toFun j := (fun a => Polarisation.travel (over p 0) p 0 (raise (j ∘ₗ inGlu a)), Polarisation.travel (over p n.weak.mW) p n.weak.mW (raise (j ∘ₗ inWm)),
    Polarisation.travel (over p n.weak.mW) p n.weak.mW (raise (j ∘ₗ inWp)), Polarisation.travel (over p n.weak.mZ) p n.weak.mZ (raise (j ∘ₗ inZed)),
        Polarisation.travel (over p 0) p 0 (raise (j ∘ₗ inPho)),
    travelHiggs (over p n.weak.mH) (j (inHig 1)))
  map_add' i j := by simp only [LinearMap.add_comp, map_add, travel_add, travelHiggs, LinearMap.add_apply, mul_add]; rfl
  map_smul' c j := by simp only [LinearMap.smul_comp, map_smul, travel_smul, travelHiggs, LinearMap.smul_apply, smul_eq_mul, mul_left_comm _ c, RingHom.id_apply]; rfl

/-- What a vertex says to matter at one place, as a spinor. -/
def spinor (j : Module.Dual ℂ Stuff) (a : Place) : Dirac := fun s => j (Pi.single a (Pi.single s 1))

theorem spinor_sum (j : Module.Dual ℂ Stuff) (ψ : Stuff) : ∑ a, ψ a ⬝ᵥ spinor j a = j ψ := by
  have e : ψ = ∑ a, Pi.single a (∑ s, ψ a s • (Pi.single s 1 : Dirac)) := by
    have h : ∀ a, ∑ s, ψ a s • (Pi.single s 1 : Dirac) = ψ a := fun a => by funext t; simp [Finset.sum_apply, Pi.single_apply, -Fintype.sum_sum_type]
    simp only [h, Finset.univ_sum_single]
  have l : ∀ (a : Place) (s : Spin) (c : ℂ), j (Pi.single a (c • (Pi.single s 1 : Dirac))) = c * spinor j a s := fun a s c => by
    rw [show (Pi.single a (c • (Pi.single s 1 : Dirac)) : Stuff) = c • Pi.single a (Pi.single s 1) from (Pi.single_smul a c _), map_smul]; rfl
  conv_rhs => rw [e]
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  have h := map_sum (LinearMap.single ℂ (fun _ : Place => Dirac) a) (fun s => ψ a s • (Pi.single s 1 : Dirac)) univ
  rw [LinearMap.single_apply] at h
  rw [h, map_sum]
  exact (sum_congr rfl fun s _ => l a s _).symm

/-- `travel` for matter whose arrow goes with the line, `i(p̸ + m)/(p² − m²)`, at every place with its own mass. -/
def labColumn (p : Vec) : Module.Dual ℂ Stuff →ₗ[ℂ] Stuff where
  toFun j a := travelColumn (over p (n.mass a)) p (n.mass a) (spinor j a)
  map_add' i j := by funext a; simp only [Spinors.travel_column, Pi.add_apply, ← mulVec_add]; rfl
  map_smul' c j := by funext a; simp only [Spinors.travel_column, Pi.smul_apply, ← mulVec_smul]; rfl

/-- And for matter whose arrow goes against it. -/
def labRow (p : Vec) : Module.Dual ℂ Stuff →ₗ[ℂ] Stuff where
  toFun j a := travelRow (over p (n.mass a)) p (n.mass a) (spinor j a)
  map_add' i j := by funext a; simp only [Spinors.travel_row, Pi.add_apply, ← add_vecMul]; rfl
  map_smul' c j := by funext a; simp only [Spinors.travel_row, Pi.smul_apply, ← smul_vecMul]; rfl

/-- The propagators of the lab times `i`, which takes their own `i` away. For a row `Matter.Undone` has the other sign, which `Diagrams.plainAll` puts back. -/
def travels : Matter.Travel Particle Force Stuff Stuff where
  boson p := Complex.I • labBoson n p
  column p := Complex.I • labColumn n p
  row p := -(Complex.I • labRow n p)
  onlyB := onlyBoson
  onlyR := onlyMatter
  onlyC := onlyMatter
  allB := onlyBoson_all
  allR := onlyMatter_all
  allC := onlyMatter_all

/-! ### They undo the free part -/

/-- A momentum on no mass shell of the theory. -/
structure Off (p : Vec) : Prop where
  light : dot p p ≠ 0
  w : dot p p ≠ (n.weak.mW : ℂ) ^ 2
  z : dot p p ≠ (n.weak.mZ : ℂ) ^ 2
  higgs : dot p p ≠ (n.weak.mH : ℂ) ^ 2
  matter : ∀ s i, dot p p ≠ (n.m s i : ℂ) ^ 2

theorem light_undone {p : Vec} (h : dot p p ≠ 0) (J : Vec) : -dot p p • (Complex.I • Polarisation.travel (over p 0) p 0 J) = -J := by
  rw [Polarisation.travel, ite_eq_left rfl, smul_smul, smul_smul, over, Complex.ofReal_zero, zero_pow two_ne_zero, sub_zero]
  rw [show -dot p p * Complex.I * (-Complex.I * (1 / dot p p)) = -1 by field_simp; linear_combination Complex.I_sq, neg_one_smul]

theorem proca_undone {p : Vec} {m : ℝ} (hm : m ≠ 0) (h : dot p p ≠ (m : ℂ) ^ 2) (J : Vec) : procaOp p m (Complex.I • Polarisation.travel (over p m) p m J) = -J := by
  have n : dot p p - (m : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 h
  have n' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hI := Complex.I_sq
  funext μ
  simp only [procaOp, Polarisation.travel, hm, ite_false, over, dot_add_right, dot_smul_right, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, dot_comm J p]
  generalize dot p p = s at n
  field_simp
  linear_combination (J μ * (s - m ^ 2) * m ^ 2) * hI

theorem higgs_undone {p : Vec} {m : ℝ} (h : dot p p ≠ (m : ℂ) ^ 2) (J : ℂ) : (dot p p - (m : ℂ) ^ 2) * (Complex.I * travelHiggs (over p m) J) = -J := by
  have n : dot p p - (m : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 h
  rw [travelHiggs, over]
  field_simp
  linear_combination J * Complex.I_sq

theorem column_undone {p : Vec} {m : ℝ} (h : dot p p ≠ (m : ℂ) ^ 2) (χ ψ : Dirac) : cur (slash p - (m : ℂ) • 1) χ (Complex.I • travelColumn (over p m) p m ψ) = -(χ ⬝ᵥ ψ) := by
  rw [Spinors.travel_column, cur_apply, mulVec_smul, mulVec_mulVec]
  change χ ⬝ᵥ (Complex.I • (((slash p - (m : ℂ) • 1) * Spinors.prop p m) *ᵥ ψ)) = _
  rw [(Spinors.prop_inverse h).1, smul_mulVec, one_mulVec, smul_smul, Complex.I_mul_I, neg_one_smul, dotProduct_neg]

theorem row_undone {p : Vec} {m : ℝ} (h : dot p p ≠ (m : ℂ) ^ 2) (χ ψ : Dirac) : cur (slash (-p) - (m : ℂ) • 1) (Complex.I • travelRow (over p m) p m χ) ψ = -(χ ⬝ᵥ ψ) := by
  have h' : dot (-p) (-p) ≠ (m : ℂ) ^ 2 := by rwa [dot_neg_left, dot_neg_right, neg_neg]
  have e : (Complex.I * over p m) • (slash (-p) + (m : ℂ) • 1) = Spinors.prop (-p) m := by rw [Spinors.prop, over, dot_neg_left, dot_neg_right, neg_neg]
  rw [Spinors.travel_row, cur_apply, e, smul_dotProduct, dotProduct_mulVec, vecMul_vecMul, (Spinors.prop_inverse h').2, vecMul_smul, vecMul_one, smul_dotProduct, smul_smul,
      Complex.I_mul_I, neg_one_smul]

/-- **The propagators of the lab belong to its Lagrangian**: off all mass shells each of them, times `i`, undoes the free part of its particle. -/
theorem undone {p : Vec} (h : Off n p) : Matter.Undone (fields n) (travels n) p where
  boson j x := by
    have W := n.weak.mW_pos.ne'
    have Z := n.weak.mZ_pos.ne'
    have hh : j (inHig (hig x)) = hig x * j (inHig 1) := by rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
    conv_rhs => rw [force_parts x]
    simp only [map_add, map_sum, hh]
    change boseTwo n p x (Complex.I • labBoson n p j) = _
    change ∑ a, dot (glu a x) (-dot p p • (Complex.I • Polarisation.travel (over p 0) p 0 (raise (j ∘ₗ inGlu a))))
      + (dot (wp x) (procaOp p n.weak.mW (Complex.I • Polarisation.travel (over p n.weak.mW) p n.weak.mW (raise (j ∘ₗ inWp))))
        + dot (wm x) (procaOp p n.weak.mW (Complex.I • Polarisation.travel (over p n.weak.mW) p n.weak.mW (raise (j ∘ₗ inWm)))))
      + dot (zed x) (procaOp p n.weak.mZ (Complex.I • Polarisation.travel (over p n.weak.mZ) p n.weak.mZ (raise (j ∘ₗ inZed))))
      + dot (pho x) (-dot p p • (Complex.I • Polarisation.travel (over p 0) p 0 (raise (j ∘ₗ inPho)))) + hig x * ((dot p p - (n.weak.mH :
          ℂ) ^ 2) * (Complex.I * travelHiggs (over p n.weak.mH) (j (inHig 1)))) = _
    simp only [light_undone h.light, proca_undone W h.w, proca_undone Z h.z, higgs_undone h.higgs, dot_neg_right, dot_raise, LinearMap.comp_apply, sum_neg_distrib]
    ring
  column j r := by
    change ∑ a, cur (slash p - (n.mass a : ℂ) • 1) (r a) (Complex.I • travelColumn (over p (n.mass a)) p (n.mass a) (spinor j a)) = _
    rw [← spinor_sum j r, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ => column_undone (h.matter _ _) _ _
  row j c := by
    change ∑ a, cur (slash (-p) - (n.mass a : ℂ) • 1) (-(Complex.I • travelRow (over p (n.mass a)) p (n.mass a) (spinor j a))) (c a) = _
    rw [← spinor_sum j c]
    refine sum_congr rfl fun a _ => ?_
    rw [map_neg, LinearMap.neg_apply, dotProduct_comm]
    exact neg_eq_iff_eq_neg.2 (row_undone (h.matter _ _) _ _)

/-! ### Every `i` of the lab -/

/-- `travel` in the code for a wave with all particles in it. -/
def labTravel (p : Vec) (j : Module.Dual ℂ Whole) : Whole := (labBoson n p (j ∘ₗ .inl ℂ _ _), labRow n p (j ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _), labColumn n p (j ∘ₗ .inr ℂ _ _ ∘ₗ .inl ℂ _ _))

/-- `meet` in the code for two lines that come in: `i` times what the Lagrangian says about them and any wave that leaves. -/
def labMeet₂ (p q : Vec) (x y : Whole) : Module.Dual ℂ Whole := Complex.I • ((Diagrams.plainLast (fields n) (-(p + q)) p q).flip x).flip y

/-- `meet` for three lines. -/
def labMeet₃ (p q r : Vec) (x y z : Whole) : Module.Dual ℂ Whole := Complex.I • (((((fields n).quartic (-(p + q + r)) p q r).flip x.1).flip y.1).flip z.1 ∘ₗ .fst ℂ _ _)

variable {ι : Type*} (p : ι → Vec) (w : ι → Whole)

/-- `lineOf` in the code: vertex by vertex, `meet` and then `travel`, each with its `i`. -/
def labLine : Tree ι Particle Particle → Whole
  | .leaf i => w i
  | .two k a b => Matter.only (travels n) k (labTravel n (a.momentum p + b.momentum p) (labMeet₂ n (a.momentum p) (b.momentum p) (labLine a) (labLine b)))
  | .three k a b c => Matter.only (travels n) k (labTravel n (a.momentum p + b.momentum p + c.momentum p)
      (labMeet₃ n (a.momentum p) (b.momentum p) (c.momentum p) (labLine a) (labLine b) (labLine c)))

/-- A whole diagram of the lab, the product of its rules: its last vertex, with its `i`, and the wave of the line `l`. -/
def labClose (l : ι) : Tree ι Particle Particle → ℂ
  | .leaf _ => 0
  | .two k a b => Complex.I * Diagrams.plainLast (fields n) (p l) (a.momentum p) (b.momentum p) (Matter.only (travels n) k (w l)) (labLine n p w a) (labLine n p w b)
  | .three k a b c => Complex.I * (fields n).quartic (p l) (a.momentum p) (b.momentum p) (c.momentum p) (onlyBoson k (w l).1) (labLine n p w a).1 (labLine n p w b).1 (labLine n p w c).1

/-- One vertex and one line: with the `i` of the rule and the `i` of the propagator the wave is the one that solves the field equations. -/
theorem labTravel_meet₂ (p q : Vec) (x y : Whole) : labTravel n (p + q) (labMeet₂ n p q x y) = Matter.travel (travels n) (p + q) (Diagrams.plainSource (fields n) p q x y) := by
  have b : labMeet₂ n p q x y ∘ₗ .inl ℂ Force (Stuff × Stuff) = Complex.I • (Diagrams.plainSource (fields n) p q x y ∘ₗ .inl ℂ _ _) := LinearMap.ext fun χ => by simp [labMeet₂]
  have r : labMeet₂ n p q x y ∘ₗ .inr ℂ Force (Stuff × Stuff) ∘ₗ .inr ℂ _ _ = -(Complex.I • (Diagrams.plainSource (fields n) p q x y ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _)) :=
    LinearMap.ext fun χ => by simp [labMeet₂, Diagrams.plainLast_apply]; ring
  have c : labMeet₂ n p q x y ∘ₗ .inr ℂ Force (Stuff × Stuff) ∘ₗ .inl ℂ _ _ = Complex.I • (Diagrams.plainSource (fields n) p q x y ∘ₗ .inr ℂ _ _ ∘ₗ .inl ℂ _ _) :=
    LinearMap.ext fun χ => by simp [labMeet₂, Diagrams.plainLast_apply]
  rw [labTravel, b, r, c, map_neg, map_smul, map_smul, map_smul]
  rfl

theorem labTravel_meet₃ (p q r : Vec) (x y z : Whole) :
    labTravel n (p + q + r) (labMeet₃ n p q r x y z) = Matter.travel (travels n) (p + q + r) (Waves.source₃ (Matter.theory (fields n)) p q r x y z) := by
  have b : labMeet₃ n p q r x y z ∘ₗ .inl ℂ Force (Stuff × Stuff) = Complex.I • (Waves.source₃ (Matter.theory (fields n)) p q r x y z ∘ₗ .inl ℂ _ _) := LinearMap.ext fun χ => rfl
  have r' : labMeet₃ n p q r x y z ∘ₗ .inr ℂ Force (Stuff × Stuff) ∘ₗ .inr ℂ _ _ = -(Complex.I • (Waves.source₃ (Matter.theory (fields n)) p q r x y z ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _)) :=
    LinearMap.ext fun χ => by
      change Complex.I • (fields n).quartic (-(p + q + r)) p q r 0 x.1 y.1 z.1 = -(Complex.I • (fields n).quartic (-(p + q + r)) p q r 0 x.1 y.1 z.1)
      simp
  have c : labMeet₃ n p q r x y z ∘ₗ .inr ℂ Force (Stuff × Stuff) ∘ₗ .inl ℂ _ _ = Complex.I • (Waves.source₃ (Matter.theory (fields n)) p q r x y z ∘ₗ .inr ℂ _ _ ∘ₗ .inl ℂ _ _) :=
    LinearMap.ext fun χ => rfl
  rw [labTravel, b, r', c, map_neg, map_smul, map_smul, map_smul]
  rfl

/-- **Every line inside is the same**, with the `i` of all rules and propagators or without them. -/
theorem labLine_eq (t : Tree ι Particle Particle) : labLine n p w t = Diagrams.number (fields n) (travels n) p w t := by
  induction t with
  | leaf i => rfl
  | two k a b ha hb => rw [labLine, ha, hb, labTravel_meet₂]; rfl
  | three k a b c ha hb hc => rw [labLine, ha, hb, hc, labTravel_meet₃]; rfl

/-- **Every diagram of the lab has one `i` in all**, that of its last vertex. So `ℳ = −i` times the product of the rules is `Diagrams.close`. -/
theorem labClose_eq (l : ι) (t : Tree ι Particle Particle) :
    labClose n p w l t = Complex.I * Diagrams.close (fields n) (travels n) p w l t ∧ -Complex.I * labClose n p w l t = Diagrams.close (fields n) (travels n) p w l t := by
  have h : labClose n p w l t = Complex.I * Diagrams.close (fields n) (travels n) p w l t := by
    cases t with
    | leaf i => exact (mul_zero _).symm
    | two k a b => rw [labClose, labLine_eq, labLine_eq]; rfl
    | three k a b c => rw [labClose, labLine_eq, labLine_eq, labLine_eq]; rfl
  refine ⟨h, ?_⟩
  rw [h, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

/-- The count behind it: vertices and lines inside. A leaf counts as the outer line it is, and every vertex has one line that leaves it. -/
def vertices : Tree ι Particle Particle → ℕ
  | .leaf _ => 0
  | .two _ a b => vertices a + vertices b + 1
  | .three _ a b c => vertices a + vertices b + vertices c + 1

def insides : Tree ι Particle Particle → ℕ
  | .leaf _ => 0
  | .two _ a b => below a + below b
  | .three _ a b c => below a + below b + below c
where
  /-- The same for a tree that hangs on a vertex, with the line that leaves it. -/
  below : Tree ι Particle Particle → ℕ
  | .leaf _ => 0
  | .two _ a b => below a + below b + 1
  | .three _ a b c => below a + below b + below c + 1

/-- `i^(vertices + lines) = i (−1)^lines`. The `−1` for each line is in `travels`, as `Matter.Undone` wants it. -/
theorem count_i (t : Tree ι Particle Particle) (h : ∀ i, t ≠ .leaf i) : vertices t = insides t + 1 ∧ Complex.I ^ (vertices t + insides t) = Complex.I * (-1) ^ insides t := by
  have b : ∀ t : Tree ι Particle Particle, insides.below t = vertices t := by
    intro t
    induction t with
    | leaf i => rfl
    | two k a b ha hb => rw [insides.below, vertices, ha, hb]
    | three k a b c ha hb hc => rw [insides.below, vertices, ha, hb, hc]
  have e : vertices t = insides t + 1 := by
    cases t with
    | leaf i => exact absurd rfl (h i)
    | two k a b' => rw [vertices, insides, b, b]
    | three k a b' c => rw [vertices, insides, b, b, b]
  refine ⟨e, ?_⟩
  rw [e, show insides t + 1 + insides t = 2 * insides t + 1 by ring, pow_succ, pow_mul, Complex.I_sq, mul_comm]

end

end QMKitChecks.StandardTravel
