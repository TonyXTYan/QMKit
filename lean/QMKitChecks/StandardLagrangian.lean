/-
The whole Lagrangian of SU(3) × SU(2) × U(1) at a point, with three colours for every quark, and its parts with two, three and four fields.
-/
import QMKitChecks.StandardFields

/-!
# The Lagrangian of the whole lab

`WeakVertices.lagrangian_eq` has the electroweak part with one copy of every kind of matter, and `Gluons.split`, `Gluons.quark_split` have the gluons. Here they stand in one
Lagrangian, for all fields of the lab at a point: 8 gluons, W⁺, W⁻, Z, photon, Higgs, 6 leptons and 6 quarks of 3 colours.

* `whole` : the Lagrangian as the symmetry gives it. The gluons act on the quarks of the doublets and singlets, before the turns of the generations.
* `gaugeTerm` : Feynman's gauge term for photon and gluons. `spectator` : a right-handed neutrino that moves and meets nothing.
* `whole_eq` : in the fields with a mass, these are `freePart`, `cubicPart` and `quarticPart`, which are made of the terms that the lab writes beside its vertices.
* `freePart_smul`, `cubicPart_smul`, `quarticPart_smul` : with two, three and four fields in every term.
* `cubic_matter` : all the terms with matter together are `ψ̄ M(b) ψ` with the matrix `grid` of `StandardFields.lean`.

The spectator is needed for one reason. The lab gives a neutrino the propagator `i p̸/p²` with both hands in it, but the Lagrangian has only a left-handed neutrino, whose free
part `p̸ P_L` has no inverse. With a right-handed one that meets nothing the free part is `p̸`, and no diagram changes.
-/

namespace QMKitChecks.StandardLagrangian

open Finset Matrix Minkowski Rules Electroweak WeakVertices Mixing StandardFields
open scoped ComplexConjugate

noncomputable section

/-! ### All fields at a point -/

/-- Matter at one place: `ψ̄`, `ψ` and the slopes `∂^μψ`. -/
abbrev Spot := Dirac × Dirac × (Fin 4 → Dirac)

/-- All fields of the lab at a point, those with a mass and a charge. -/
abbrev Point := (Fin 8 → Field) × ((Field × Field × Field × Field) × Scalar) × (Place → Spot)

/-- What stands at a colour, a kind and a generation. Leptons have no colour, `none`, and quarks have one. -/
def spot (X : Point) : Option (Fin 3) → Species → Fin 3 → Spot
  | none, .nu, i => X.2.2 (.inl (true, i))
  | none, .el, i => X.2.2 (.inl (false, i))
  | some c, .up, i => X.2.2 (.inr (true, i, c))
  | some c, .dn, i => X.2.2 (.inr (false, i, c))
  | _, _, _ => 0

/-- The fields as `WeakVertices.lean` has them, for one colour or for the leptons. The bosons are the same for all. -/
def view (c : Option (Fin 3)) (X : Point) : Fields := (X.2.1.1, X.2.1.2, fun s => (fun i => (spot X c s i).1, fun i => (spot X c s i).2.1, fun μ i => (spot X c s i).2.2 μ))

/-- The bosons at a point, without their slopes. -/
def force (X : Point) : Force := (fun a => (X.1 a).1, X.2.1.1.1.1, X.2.1.1.2.1.1, X.2.1.1.2.2.1.1, X.2.1.1.2.2.2.1, X.2.1.2.1)
def rows (X : Point) : Stuff := fun a => (X.2.2 a).1
def columns (X : Point) : Stuff := fun a => (X.2.2 a).2.1

variable (n : Numbers)

/-! ### The Lagrangian as the symmetry has it -/

/-- What the gluons add to `i q̄ γ^μ D_μ q` with `D_μ = ∂_μ + … − i g_s T^a G^a_μ`, for matter with three colours. -/
def strong (ψ : Fin 3 → Matter) (G : Fin 8 → Field) : ℂ :=
  ∑ i, (Gluons.quark n.gs Colour.T (fun c => (ψ c).1 i) (fun c => (ψ c).2.1 i) (fun μ c => (ψ c).2.2 μ i) (fun a => (G a).1)
    - Gluons.quark n.gs Colour.T (fun c => (ψ c).1 i) (fun c => (ψ c).2.1 i) (fun μ c => (ψ c).2.2 μ i) 0)

/-- **The Lagrangian of SU(3) × SU(2) × U(1)**, for any three Yukawa matrices, in the fields `basic` of the symmetry: W, B and the Higgs field once, matter for the leptons and for
each colour, the gluons, and the gluons with the quarks. -/
def whole (Yu Yd Ye : Matrix (Fin 3) (Fin 3) ℂ) (u : Turns) (X : Point) : ℂ :=
  gaugePart n.weak (basic n.weak u (view none X)).W (basic n.weak u (view none X)).B + higgsPart n.weak (basic n.weak u (view none X))
    + ∑ c, (matterPart n.weak (basic n.weak u (view c X)) + yukawaPart Yu Yd Ye (basic n.weak u (view c X))) + Gluons.gauge n.gs Colour.f X.1
    + (strong n (fun c => (basic n.weak u (view (some c) X)).q 0) X.1 + strong n (fun c => (basic n.weak u (view (some c) X)).q 1) X.1
      + strong n (fun c => (basic n.weak u (view (some c) X)).uR) X.1 + strong n (fun c => (basic n.weak u (view (some c) X)).dR) X.1)

/-- `∂·A`. -/
def div (A : Field) : ℂ := ∑ μ, eta μ * A.2 μ μ

/-- Feynman's gauge term, `−½(∂·A)² − ½(∂·G^a)²`. -/
def gaugeTerm (X : Point) : ℂ := -1 / 2 * div X.2.1.1.2.2.2 ^ 2 - 1 / 2 * ∑ a, div (X.1 a) ^ 2

/-- `ν̄ iγ·∂ P_R ν`, a right-handed neutrino on its own. -/
def spectator (X : Point) : ℂ := ∑ i, Complex.I * ∑ μ, cur (low μ * PR) (X.2.2 (.inl (true, i))).1 ((X.2.2 (.inl (true, i))).2.2 μ)

/-! ### Its parts -/

/-- What moves by itself: gluons and photon with Feynman's gauge term, W, Z, Higgs, and matter with its masses. For the W it is `−½ W⁺_μν W⁻^μν + m_W² W⁺·W⁻`. -/
def freePart (X : Point) : ℂ :=
  ∑ a, Polarisation.feynman (X.1 a) + Polarisation.two (Polarisation.proca n.weak.mW) X.2.1.1.1 X.2.1.1.2.1 + Polarisation.proca n.weak.mZ X.2.1.1.2.2.1
      + Polarisation.feynman X.2.1.1.2.2.2
    + Polarisation.klein n.weak.mH X.2.1.2 + ∑ a, (Complex.I * ∑ μ, cur (low μ) (X.2.2 a).1 ((X.2.2 a).2.2 μ) - n.mass a * cur 1 (X.2.2 a).1 (X.2.2 a).2.1)

/-- The column `term` of the lab's vertices. -/
abbrev Numbers.term (w : Vertex) : Fields → ℂ := WeakVertices.term n.weak n.V n.m w

/-- A quark of one kind and generation, with its three colours, and the gluons. -/
def quarks (X : Point) (s : Bool) (i : Fin 3) : (Fin 3 → Dirac) × (Fin 3 → Dirac) × (Fin 8 → Vec) :=
  (fun c => (X.2.2 (.inr (s, i, c))).1, fun c => (X.2.2 (.inr (s, i, c))).2.1, fun a => (X.1 a).1)

/-- The terms with matter: photon, Z, W and Higgs for the leptons and for every colour, and the gluons with each quark. -/
def matterTerms (X : Point) : ℂ := ∑ c, (Numbers.term n .ffA (view c X) + Numbers.term n .ffZ (view c X) + Numbers.term n .ffW (view c X) + Numbers.term n .ffH (view c X))
  + ∑ s : Bool, ∑ i, Gluons.coupling n.gs Colour.T (quarks X s i)

/-- The terms with three bosons other than gluons. -/
def boseTerms (x : Fields) : ℂ := Numbers.term n .WWA x + Numbers.term n .WWZ x + Numbers.term n .WWH x + Numbers.term n .ZZH x + Numbers.term n .HHH x

/-- All terms with three fields. -/
def cubicPart (X : Point) : ℂ := Gluons.cubic n.gs Colour.f X.1 + boseTerms n (view none X) + matterTerms n X

/-- The terms with four bosons other than gluons. -/
def boseTerms' (x : Fields) : ℂ :=
  Numbers.term n .WWWW x + Numbers.term n .WWZZ x + Numbers.term n .WWAA x + Numbers.term n .WWAZ x + Numbers.term n .WWHH x + Numbers.term n .ZZHH x + Numbers.term n .HHHH x

/-- All terms with four fields. -/
def quarticPart (X : Point) : ℂ := Gluons.quartic n.gs Colour.f X.1 + boseTerms' n (view none X)

/-! ### Together they are the Lagrangian -/

theorem coupling_sum (χ ψ : Fin 3 → Fin 3 → Dirac) (G : Fin 8 → Vec) :
    ∑ i, Gluons.coupling n.gs Colour.T (fun c => χ c i, fun c => ψ c i, G) = n.gs * ∑ a, ∑ c, ∑ d, Colour.T a c d * ∑ i, cur (slash (G a)) (χ c i) (ψ d i) := by
  simp only [Gluons.coupling, ← mul_sum]
  refine congrArg _ ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun d _ => by rw [mul_sum]; rfl

theorem strong_eq (ψ : Fin 3 → Matter) (G : Fin 8 → Field) :
    strong n ψ G = n.gs * ∑ a, ∑ c, ∑ d, Colour.T a c d * ∑ i, cur (slash (G a).1) ((ψ c).1 i) ((ψ d).2.1 i) := by
  have z : ∀ x y, Gluons.coupling (m := Fin 3) n.gs Colour.T (x, y, 0) = 0 := fun x y => by simp [Gluons.coupling]
  rw [← coupling_sum n (fun c => (ψ c).1) (fun c => (ψ c).2.1) fun a => (G a).1, strong]
  refine sum_congr rfl fun i _ => ?_
  rw [Gluons.quark_split, Gluons.quark_split, z]
  ring

theorem strong_hands {U R : Matrix (Fin 3) (Fin 3) ℂ} (hU : U ∈ unitaryGroup (Fin 3) ℂ) (hR : R ∈ unitaryGroup (Fin 3) ℂ) (x : Fin 3 → Fields) (s : Species) (G : Fin 8 → Field) :
    strong n (fun c => leftHand U (x c) s) G + strong n (fun c => rightHand R (x c) s) G = n.gs * ∑ a, ∑ c, ∑ d, Colour.T a c d * ∑ i, cur (slash (G a).1) (bars (x c) s i)
        (psis (x d) s i) := by
  have one : ∀ (v : Vec) χ ψ, cur (slash v * PL) χ ψ + cur (slash v * PR) χ ψ = cur (slash v) χ ψ := fun v χ ψ => by rw [← cur_add, ← Matrix.mul_add, PL_add_PR, Matrix.mul_one]
  simp only [strong_eq, leftHand, rightHand, neutral_stays _ hU, neutral_stays _ hR, left_line, right_line, ← mul_add, ← sum_add_distrib, one]

theorem feynman_eq (F : Field) : Polarisation.feynman F = -1 / 4 * WeakVertices.pair (curl F) (curl F) - 1 / 2 * div F ^ 2 := by
  simp only [Polarisation.feynman, Polarisation.proca, Polarisation.strength, WeakVertices.pair, curl, div, Complex.ofReal_zero, sq]
  ring

theorem proca_eq (m : ℝ) (F : Field) : Polarisation.proca m F = -1 / 4 * WeakVertices.pair (curl F) (curl F) + 1 / 2 * m ^ 2 * dot F.1 F.1 := by
  simp only [Polarisation.proca, Polarisation.strength, WeakVertices.pair, curl, sq]
  ring

theorem proca_two (m : ℝ) (F G : Field) : Polarisation.two (Polarisation.proca m) F G = -1 / 2 * WeakVertices.pair (curl F) (curl G) + m ^ 2 * dot F.1 G.1 := by
  simp only [Polarisation.two, proca_eq, curl_add, pair_add, WeakVertices.pair_add', WeakVertices.pair_comm (curl G) (curl F), Prod.fst_add, dot_add_left, dot_add_right,
      dot_comm G.1 F.1]
  ring

theorem klein_eq (m : ℝ) (H : Scalar) : Polarisation.klein m H = 1 / 2 * dot H.2 H.2 - 1 / 2 * m ^ 2 * H.1 ^ 2 := by simp only [Polarisation.klein]; ring

theorem gluons_free (G : Fin 8 → Field) : Gluons.free G - 1 / 2 * ∑ a, div (G a) ^ 2 = ∑ a, Polarisation.feynman (G a) := by
  have h : Gluons.free G = ∑ a, -1 / 4 * WeakVertices.pair (curl (G a)) (curl (G a)) := by
    rw [Gluons.free, ← mul_sum]
    refine congrArg _ ?_
    simp only [WeakVertices.pair, curl, mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_comm]
  simp only [h, feynman_eq, mul_sum, ← sum_sub_distrib]

/-- Sums over places, by colours and kinds. -/
theorem sum_places (F : Place → ℂ) : ∑ a, F a = ∑ i, F (.inl (true, i)) + ∑ i, F (.inl (false, i)) + ∑ c, ∑ i, F (.inr (true, i, c)) + ∑ c, ∑ i, F (.inr (false, i, c)) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [sum_comm (f := fun i c => F (.inr (true, i, c))), sum_comm (f := fun i c => F (.inr (false, i, c)))]
  ring

theorem moves (X : Point) : ∑ c, (∑ s : Species, ∑ i, Complex.I * ∑ μ, cur (low μ * s.hands) (bars (view c X) s i) (dpsis (view c X) s μ i)) + spectator X
    = ∑ a, Complex.I * ∑ μ, cur (low μ) (X.2.2 a).1 ((X.2.2 a).2.2 μ) := by
  have b : ∀ c s i, bars (view c X) s i = (spot X c s i).1 := fun _ _ _ => rfl
  have d : ∀ c s μ i, dpsis (view c X) s μ i = (spot X c s i).2.2 μ := fun _ _ _ _ => rfl
  have one : ∀ i, Complex.I * ∑ μ, cur (low μ * PL) (X.2.2 (.inl (true, i))).1 ((X.2.2 (.inl (true, i))).2.2 μ)
      + Complex.I * ∑ μ, cur (low μ * PR) (X.2.2 (.inl (true, i))).1 ((X.2.2 (.inl (true, i))).2.2 μ) = Complex.I * ∑ μ, cur (low μ) (X.2.2 (.inl (true,
          i))).1 ((X.2.2 (.inl (true, i))).2.2 μ) :=
    fun i => by rw [← mul_add, ← sum_add_distrib]; simp only [← cur_add, ← Matrix.mul_add, PL_add_PR, Matrix.mul_one]
  rw [sum_places, Fintype.sum_option]
  simp only [sum_species, b, d, spot, Prod.fst_zero, Prod.snd_zero, map_zero, LinearMap.zero_apply, sum_const_zero, mul_zero, add_zero, zero_add, Species.hands,
      Matrix.mul_one, sum_add_distrib, spectator, ← one]
  ring

theorem weighs (X : Point) : ∑ c, (∑ s : Species, ∑ i, n.m s i * cur 1 (bars (view c X) s i) (psis (view c X) s i)) = ∑ a, n.mass a * cur 1 (X.2.2 a).1 (X.2.2 a).2.1 := by
  have b : ∀ c s i, bars (view c X) s i = (spot X c s i).1 := fun _ _ _ => rfl
  have d : ∀ c s i, psis (view c X) s i = (spot X c s i).2.1 := fun _ _ _ => rfl
  rw [sum_places, Fintype.sum_option]
  simp only [sum_species, b, d, spot, Prod.fst_zero, Prod.snd_zero, map_zero, sum_const_zero, mul_zero, add_zero, zero_add, sum_add_distrib, Numbers.mass, Place.species, Place.gen]
  ring

/-- **The parts are the Lagrangian.** For any Yukawa matrices, with the turns `u` that make their masses diagonal: the Lagrangian of the symmetry, the gauge term and the spectator
are the free part and the terms of all nineteen vertices, and nothing else. -/
theorem whole_eq {u : Turns} {Yu Yd Ye : Matrix (Fin 3) (Fin 3) ℂ} (fit : u.Fit n.weak Yu Yd Ye n.m) (hV : u.V = n.V) (X : Point) :
    whole n Yu Yd Ye u X + gaugeTerm X + spectator X = freePart n X + cubicPart n X + quarticPart n X := by
  have g := gauge_eq n.weak n.V n.m (view none X)
  have h := higgs_eq n.weak n.V n.m u (view none X)
  have a := fun c => matter_eq fit (view c X)
  have y := fun c => yukawa_eq fit n.V (view c X)
  have g' : gaugePart n.weak (basic n.weak u (view none X)).W (basic n.weak u (view none X)).B = _ := g
  have s : strong n (fun c => (basic n.weak u (view (some c) X)).q 0) X.1 + strong n (fun c => (basic n.weak u (view (some c) X)).uR) X.1
      = n.gs * ∑ a, ∑ c, ∑ d, Colour.T a c d * ∑ i, cur (slash (X.1 a).1) (X.2.2 (.inr (true, i, c))).1 (X.2.2 (.inr (true, i, d))).2.1 := strong_hands n fit.Lu fit.Ru
          (fun c => view (some c) X) .up X.1
  have s' : strong n (fun c => (basic n.weak u (view (some c) X)).q 1) X.1 + strong n (fun c => (basic n.weak u (view (some c) X)).dR) X.1
      = n.gs * ∑ a, ∑ c, ∑ d, Colour.T a c d * ∑ i, cur (slash (X.1 a).1) (X.2.2 (.inr (false, i, c))).1 (X.2.2 (.inr (false, i, d))).2.1 := strong_hands n fit.Ld fit.Rd
          (fun c => view (some c) X) .dn X.1
  have q : ∑ s : Bool, ∑ i, Gluons.coupling n.gs Colour.T (quarks X s i) = _ :=
    (Fintype.sum_bool _).trans (congrArg₂ (· + ·) (coupling_sum n (fun c i => (X.2.2 (.inr (true, i, c))).1) (fun c i => (X.2.2 (.inr (true, i, c))).2.1) fun a => (X.1 a).1)
      (coupling_sum n (fun c i => (X.2.2 (.inr (false, i, c))).1) (fun c i => (X.2.2 (.inr (false, i, c))).2.1) fun a => (X.1 a).1))
  have e1 := moves X
  have e2 := weighs n X
  have e3 := gluons_free X.1
  have e4 := Gluons.split n.gs Colour.f_swap' X.1
  rw [hV] at a
  rw [whole, g', h, e4, cubicPart, quarticPart, matterTerms, q, freePart, sum_sub_distrib, ← e1, ← e2, ← e3, gaugeTerm, proca_two, proca_eq, feynman_eq, klein_eq]
  simp only [a, y, sum_add_distrib, sum_neg_distrib, Numbers.term, boseTerms, boseTerms']
  have b1 : Wp (view none X) = X.2.1.1.1 := rfl
  have b2 : Wm (view none X) = X.2.1.1.2.1 := rfl
  have b3 : Zf (view none X) = X.2.1.1.2.2.1 := rfl
  have b4 : Af (view none X) = X.2.1.1.2.2.2 := rfl
  have b5 : Hf (view none X) = X.2.1.2 := rfl
  simp only [b1, b2, b3, b4, b5]
  linear_combination s + s'

/-! ### Matter: all terms in one matrix -/

theorem cur_sum {ι : Type*} (S : Finset ι) (M : ι → Matrix Spin Spin ℂ) (χ ψ : Dirac) : cur (∑ i ∈ S, M i) χ ψ = ∑ i ∈ S, cur (M i) χ ψ := by
  simp only [cur_apply, Matrix.sum_mulVec, dotProduct_sum]

/-- `ψ̄ M(b) ψ` in four parts: what changes nothing, W⁺, W⁻ and gluons. -/
theorem meetForm_parts (b : Force) (χ ψ : Stuff) : meetForm n b χ ψ = ∑ a, cur (still n b a) (χ a) (ψ a)
    + -(n.weak.g / r2) * ∑ a, ∑ a', mix n a a' * cur (slash (wp b) * PL) (χ a) (ψ a') + -(n.weak.g / r2) * ∑ a, ∑ a', conj (mix n a' a) * cur (slash (wm b) * PL) (χ a) (ψ a')
    + n.gs * ∑ A, ∑ a, ∑ a', paint A a a' * cur (slash (glu A b)) (χ a) (ψ a') := by
  have d : ∀ a, ∑ a', cur (if a = a' then still n b a else 0) (χ a) (ψ a') = cur (still n b a) (χ a) (ψ a) := fun a => by
    rw [sum_eq_single a (fun c _ h => by rw [ite_eq_right (Ne.symm h), cur_zero]; rfl) (fun h => absurd (mem_univ a) h), ite_eq_left rfl]
  have g : ∑ a, ∑ a', ∑ A, n.gs * paint A a a' * cur (slash (glu A b)) (χ a) (ψ a') = n.gs * ∑ A, ∑ a, ∑ a', paint A a a' * cur (slash (glu A b)) (χ a) (ψ a') := by
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin 8)))]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin 8)))]
    exact sum_congr rfl fun a' _ => sum_congr rfl fun A _ => by ring
  simp only [meetForm, grid, cur_add, cur_sum, cur_smul, sum_add_distrib, d, g, mul_sum]
  simp only [mul_assoc]

/-- **All terms with matter are `ψ̄ M(b) ψ`**, with the matrix `grid` that has photon, Z, W, Higgs and gluons in it. -/
theorem cubic_matter (X : Point) : matterTerms n X = meetForm n (force X) (rows X) (columns X) := by
  have b : ∀ c s i, bars (view c X) s i = (spot X c s i).1 := fun _ _ _ => rfl
  have d : ∀ c s i, psis (view c X) s i = (spot X c s i).2.1 := fun _ _ _ => rfl
  have b1 : ∀ c, (Wp (view c X)).1 = wp (force X) := fun _ => rfl
  have b2 : ∀ c, (Wm (view c X)).1 = wm (force X) := fun _ => rfl
  have b3 : ∀ c, (Zf (view c X)).1 = zed (force X) := fun _ => rfl
  have b4 : ∀ c, (Af (view c X)).1 = pho (force X) := fun _ => rfl
  have b5 : ∀ c, (Hf (view c X)).1 = hig (force X) := fun _ => rfl
  have b6 : ∀ a, (X.1 a).1 = glu a (force X) := fun _ => rfl
  have q : ∑ s : Bool, ∑ i, Gluons.coupling n.gs Colour.T (quarks X s i) = n.gs * ∑ A, ∑ a, ∑ a', paint A a a' * cur (slash (glu A (force X))) (rows X a) (columns X a') := by
    refine ((Fintype.sum_bool _).trans (congrArg₂ (· + ·) (coupling_sum n (fun c i => (X.2.2 (.inr (true, i, c))).1) (fun c i => (X.2.2 (.inr (true, i, c))).2.1) fun a => (X.1 a).1)
      (coupling_sum n (fun c i => (X.2.2 (.inr (false, i, c))).1) (fun c i => (X.2.2 (.inr (false, i, c))).2.1) fun a => (X.1 a).1))).trans ?_
    rw [← mul_add, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun A _ => ?_)
    simp only [sum_places, paint, rows, columns, b6, zero_mul, sum_const_zero, zero_add, add_zero, true_and, ite_mul, false_and, ite_false, Bool.true_eq_false, Bool.false_eq_true]
    simp only [sum_ite_eq, mem_univ, ite_true, mul_sum]
    exact congrArg₂ (· + ·) (sum_congr rfl fun c _ => sum_comm) (sum_congr rfl fun c _ => sum_comm)
  have st : ∑ c, (Numbers.term n .ffA (view c X) + Numbers.term n .ffZ (view c X) + Numbers.term n .ffH (view c X)) = ∑ a, cur (still n (force X) a) (rows X a) (columns X a) := by
    rw [sum_places, Fintype.sum_option]
    simp only [Numbers.term, WeakVertices.term, sum_species, b, d, b3, b4, b5, spot, Prod.fst_zero, Prod.snd_zero, map_zero, sum_const_zero, mul_zero, zero_mul, add_zero, zero_add,
      still, Numbers.mass, Place.species, Place.gen, cur_add, cur_smul, rows, columns, mul_sum, sum_add_distrib]
    simp only [mul_right_comm _ (cur 1 _ _) (hig _)]
    ring
  have ww : ∑ c, Numbers.term n .ffW (view c X) = -(n.weak.g / r2) * ∑ a, ∑ a', mix n a a' * cur (slash (wp (force X)) * PL) (rows X a) (columns X a')
      + -(n.weak.g / r2) * ∑ a, ∑ a', conj (mix n a' a) * cur (slash (wm (force X)) * PL) (rows X a) (columns X a') := by
    rw [Fintype.sum_option]
    simp only [Numbers.term, WeakVertices.term, b, d, b1, b2, spot, Prod.fst_zero, Prod.snd_zero, map_zero, sum_const_zero, mul_zero, add_zero, zero_add, ← mul_sum, ← mul_add]
    refine congrArg _ ?_
    simp only [sum_places, mix, rows, columns, map_zero, zero_mul, sum_const_zero, zero_add, add_zero, ite_mul, apply_ite conj, map_one, one_mul]
    simp only [sum_ite_eq, mem_univ, ite_true, sum_ite_irrel, sum_const_zero, sum_ite_eq', sum_add_distrib]
    ring
  rw [meetForm_parts, matterTerms, q, ← st, add_assoc (∑ c, _), ← ww]
  simp only [sum_add_distrib]
  ring

/-! ### Two, three and four fields -/

theorem view_smul (t : ℂ) (c : Option (Fin 3)) (X : Point) : view c (t • X) = t • view c X := by
  have h : ∀ s i, spot (t • X) c s i = t • spot X c s i := by intro s i; rcases c with _ | c <;> cases s <;> first | rfl | exact (smul_zero t).symm
  simp only [view, h]
  rfl

theorem freePart_smul (t : ℂ) (X : Point) : freePart n (t • X) = t ^ 2 * freePart n X := by
  have f : ∀ F : Field, Polarisation.feynman (t • F) = t ^ 2 * Polarisation.feynman F := fun F => by
    simp only [feynman_eq, curl_smul, pair_smul, pair_smul', div, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, ← mul_sum]; ring
  have p : ∀ m, ∀ F : Field, Polarisation.proca m (t • F) = t ^ 2 * Polarisation.proca m F := fun m F => by
    simp only [proca_eq, curl_smul, pair_smul, pair_smul', Prod.smul_fst, dot_smul_left, dot_smul_right]; ring
  have w : ∀ m, ∀ F G : Field, Polarisation.two (Polarisation.proca m) (t • F) (t • G) = t ^ 2 * Polarisation.two (Polarisation.proca m) F G := fun m F G => by
    simp only [Polarisation.two, ← smul_add, p]; ring
  have k : ∀ m, ∀ H : Scalar, Polarisation.klein m (t • H) = t ^ 2 * Polarisation.klein m H := fun m H => by
    simp only [klein_eq, Prod.smul_fst, Prod.smul_snd, dot_smul_left, dot_smul_right, smul_eq_mul]; ring
  simp only [freePart, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, f, p, w, k, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_sum]
  simp only [mul_add, mul_sum]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  simp only [Fin.sum_univ_four]
  ring

theorem cubicPart_smul (t : ℂ) (X : Point) : cubicPart n (t • X) = t ^ 3 * cubicPart n X := by
  have b : boseTerms n (view none (t • X)) = t ^ 3 * boseTerms n (view none X) := by simp only [boseTerms, view_smul, Numbers.term, term_smul, Vertex.legs]; ring
  have g : Gluons.cubic n.gs Colour.f (t • X).1 = t ^ 3 * Gluons.cubic n.gs Colour.f X.1 := by
    simp only [Gluons.cubic, Gluons.cubicOf, Gluons.pair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    ring
  have m : meetForm n (force (t • X)) (rows (t • X)) (columns (t • X)) = t ^ 3 * meetForm n (force X) (rows X) (columns X) := by
    change meetMap n (t • force X) (t • rows X) (t • columns X) = t ^ 3 * meetMap n (force X) (rows X) (columns X)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  rw [cubicPart, cubicPart, b, g, cubic_matter, cubic_matter, m]
  ring

theorem quarticPart_smul (t : ℂ) (X : Point) : quarticPart n (t • X) = t ^ 4 * quarticPart n X := by
  have b : boseTerms' n (view none (t • X)) = t ^ 4 * boseTerms' n (view none X) := by simp only [boseTerms', view_smul, Numbers.term, term_smul, Vertex.legs]; ring
  have g : Gluons.quartic n.gs Colour.f (t • X).1 = t ^ 4 * Gluons.quartic n.gs Colour.f X.1 := by
    have p : ∀ μ ν e, Gluons.pair Colour.f (fun a => ((t • X).1 a).1 μ) (fun b => ((t • X).1 b).1 ν) e = t ^ 2 * Gluons.pair Colour.f (fun a => (X.1 a).1 μ)
        (fun b => (X.1 b).1 ν) e := fun μ ν e => by
      simp only [Gluons.pair, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
    simp only [Gluons.quartic, Gluons.quarticOf, p, mul_sum]
    exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => sum_congr rfl fun e _ => by ring
  rw [quarticPart, quarticPart, b, g]
  ring

end

end QMKitChecks.StandardLagrangian
