/-
The numbers in `StandardFields.lean` are what the Lagrangian of the Standard Model has to say about two, three and four plane waves.
-/
import QMKitChecks.StandardLagrangian
import QMKitChecks.StandardTravel

/-!
# The rules of the whole lab, from one Lagrangian

A wave of the whole theory has a part for every boson, every row and every column. `point p x` is that wave, `x e^{−ip·x}`, with its slopes, at one point. `Rules.three` and
`Rules.four` take out what a Lagrangian has to say about three or four waves together, and `Polarisation.two` does it for two. A rule of the lab is `i` times that.

* `free_from_lagrangian` : for two waves with momenta `−p` and `p` it is the free part of `fields`: Proca's operator for W and Z, `−p²` for photon and gluons, `p² − m²` for the
  Higgs, `p̸ − m` for matter.
* `cubic_from_lagrangian` : for three it is `Diagrams.plainLast`, the last vertex of a diagram as the lab works it out in ordinary numbers: all bosons, and `ψ̄ M(b) ψ` once for
  each way to choose who is who.
* `quartic_from_lagrangian` : for four it is the quartic part of `fields`.
* `same_three`, `same_four`, `same_matter` : with one particle in each wave, `i` times the forms of `fields` are the rules `rule_*` of `WeakVertices.lean` and `quark_gluon` of
  `Gluons.lean`, one by one, with the factors 2, 6 and 24 of alike bosons.

So the theory that `Diagrams.lab_sum` is used for in `StandardTheory.lean` is not a second list of rules but this Lagrangian.
-/

namespace QMKitChecks.StandardRules

open Finset Matrix Minkowski Rules Electroweak WeakVertices StandardFields StandardLagrangian
open Polarisation (two)
open scoped ComplexConjugate
open StandardTravel (inWp inWm inPho inZed inHig)

noncomputable section

/-- The wave `x e^{−ip·x}`, with its slopes, at a point. -/
def point (p : Vec) (x : Whole) : Point :=
  (fun a => wave p (glu a x.1), ((wave p (wp x.1), wave p (wm x.1), wave p (zed x.1), wave p (pho x.1)), ripple p (hig x.1)), fun a => (x.2.1 a, x.2.2 a,
      fun μ => (-Complex.I * p μ) • x.2.2 a))

variable (n : Numbers)

/-! ### Forms with every slot filled by one field -/

/-- For a form of the third degree that is additive in each slot, `three` is the sum over the six ways. -/
theorem three_diag {E : Type*} [AddCommGroup E] (F : E → E → E → ℂ) (h1 : ∀ x x' y z, F (x + x') y z = F x y z + F x' y z) (h2 : ∀ x y y' z, F x (y + y') z = F x y z + F x y' z)
    (h3 : ∀ x y z z', F x y (z + z') = F x y z + F x y z') (x y z : E) : three (fun v => F v v v) x y z = F x y z + F x z y + F y x z + F y z x + F z x y + F z y x := by
  simp only [three, h1, h2, h3]
  ring

theorem three_congr {E : Type*} [AddCommGroup E] {L M : E → ℂ} (h : ∀ v, L v = M v) (x y z : E) : three L x y z = three M x y z := by rw [funext h]
theorem four_congr {E : Type*} [AddCommGroup E] {L M : E → ℂ} (h : ∀ v, L v = M v) (x y z u : E) : four L x y z u = four M x y z u := by rw [funext h]

/-! ### Matter -/

theorem matter_from_lagrangian (p q r : Vec) (x y z : Whole) : three (matterTerms n) (point p x) (point q y) (point r z)
    = meetForm n x.1 y.2.1 z.2.2 + meetForm n x.1 z.2.1 y.2.2 + meetForm n y.1 x.2.1 z.2.2 + meetForm n y.1 z.2.1 x.2.2 + meetForm n z.1 x.2.1 y.2.2 + meetForm n z.1 y.2.1 x.2.2 := by
  rw [three_congr (cubic_matter n)]
  exact three_diag (fun X Y Z => meetForm n (force X) (rows Y) (columns Z))
    (fun X X' Y Z => by
      change meetMap n (force X + force X') (rows Y) (columns Z) = meetMap n (force X) (rows Y) (columns Z) + meetMap n (force X') (rows Y) (columns Z)
      simp only [map_add, LinearMap.add_apply])
    (fun X Y Y' Z => by
      change meetMap n (force X) (rows Y + rows Y') (columns Z) = meetMap n (force X) (rows Y) (columns Z) + meetMap n (force X) (rows Y') (columns Z)
      simp only [map_add, LinearMap.add_apply])
    (fun X Y Z Z' => by
      change meetMap n (force X) (rows Y) (columns Z + columns Z') = meetMap n (force X) (rows Y) (columns Z) + meetMap n (force X) (rows Y) (columns Z')
      simp only [map_add]) _ _ _

/-! ### W, Z, photon and Higgs -/

theorem con_add (S T : Fin 4 → Fin 4 → ℂ) (a b : Vec) : con (S + T) a b = con S a b + con T a b := by simp only [con, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
theorem con_add_left (S : Fin 4 → Fin 4 → ℂ) (a a' b : Vec) : con S (a + a') b = con S a b + con S a' b := by simp only [con, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
theorem con_add_right (S : Fin 4 → Fin 4 → ℂ) (a b b' : Vec) : con S a (b + b') = con S a b + con S a b' := by simp only [con, Pi.add_apply, mul_add, sum_add_distrib]

/-- The terms with three of them, with a field for each slot. -/
def boseSlots (x y z : Fields) : ℂ :=
  Complex.I * n.weak.e * WeakVertices.cubic (Wp x) (Wm y) (Af z) + Complex.I * (n.weak.g * n.weak.cos) * WeakVertices.cubic (Wp x) (Wm y) (Zf z)
    + 2 * n.weak.mW ^ 2 / n.weak.v * dot (Wp x).1 (Wm y).1 * (Hf z).1 + n.weak.mZ ^ 2 / n.weak.v * dot (Zf x).1 (Zf y).1 * (Hf z).1
    + -(n.weak.mH ^ 2 / (2 * n.weak.v)) * (Hf x).1 * (Hf y).1 * (Hf z).1

theorem boseSlots_same (x : Fields) : boseTerms n x = boseSlots n x x x := by simp only [boseTerms, Numbers.term, WeakVertices.term, boseSlots]; ring

theorem boseSlots_point (p q r : Vec) (x y z : Whole) : boseSlots n (view none (point p x)) (view none (point q y)) (view none (point r z)) = boseThree n p q r x.1 y.1 z.1 := by
  change Complex.I * n.weak.e * WeakVertices.cubic (wave p (wp x.1)) (wave q (wm y.1)) (wave r (pho z.1))
      + Complex.I * (n.weak.g * n.weak.cos) * WeakVertices.cubic (wave p (wp x.1)) (wave q (wm y.1)) (wave r (zed z.1))
    + 2 * n.weak.mW ^ 2 / n.weak.v * dot (wp x.1) (wm y.1) * hig z.1 + n.weak.mZ ^ 2 / n.weak.v * dot (zed x.1) (zed y.1) * hig z.1
    + -(n.weak.mH ^ 2 / (2 * n.weak.v)) * hig x.1 * hig y.1 * hig z.1 = _
  rw [cubic_wave, cubic_wave, boseThree]
  linear_combination (-(n.weak.e * WeakVertices.Gam p (wp x.1) q (wm y.1) r (pho z.1) + n.weak.g * n.weak.cos * WeakVertices.Gam p (wp x.1) q (wm y.1) r (zed z.1))) * Complex.I_mul_I

theorem view_add (c : Option (Fin 3)) (X Y : Point) : view c (X + Y) = view c X + view c Y := by
  have h : ∀ s i, spot (X + Y) c s i = spot X c s i + spot Y c s i := by intro s i; rcases c with _ | c <;> cases s <;> first | rfl | exact (add_zero _).symm
  simp only [view, h]
  rfl

theorem bose_from_lagrangian (p q r : Vec) (x y z : Whole) : three (fun X => boseTerms n (view none X)) (point p x) (point q y) (point r z) = ways₃ (boseThree n) p q r x.1 y.1 z.1 := by
  have h := three_diag (boseSlots n)
    (fun x x' y z => by simp only [boseSlots, WeakVertices.cubic, Wp_add, Zf_add, Hf_add, curl_add, con_add, con_add_left, con_add_right, Prod.fst_add, dot_add_left]; ring)
    (fun x y y' z => by simp only [boseSlots, WeakVertices.cubic, Wm_add, Zf_add, Hf_add, curl_add, con_add, con_add_right, Prod.fst_add, dot_add_right]; ring)
    (fun x y z z' => by simp only [boseSlots, WeakVertices.cubic, Af_add, Zf_add, Hf_add, curl_add, con_add, con_add_left, Prod.fst_add]; ring) (view none (point p x))
        (view none (point q y)) (view none (point r z))
  simp only [boseSlots_point] at h
  rw [ways₃, ← h]
  simp only [three, view_add, boseSlots_same]

/-! ### Gluons -/

/-- Eight waves with one momentum. -/
def waves (p : Vec) (x : Fin 8 → Vec) : Fin 8 → Field := fun a => wave p (x a)

theorem wave_add (p a b : Vec) : wave p (a + b) = wave p a + wave p b := by simp only [wave, smul_add]; rfl
theorem waves_add (p : Vec) (x y : Fin 8 → Vec) : waves p (x + y) = waves p x + waves p y := funext fun _ => wave_add p _ _

theorem waves_single (p : Vec) (a : Fin 8) (v : Vec) : waves p (Pi.single a v) = Gluons.line (Pi.single a 1) p v := by
  funext b
  by_cases h : b = a
  · subst h; simp [waves, Gluons.line]
  · simp [waves, Gluons.line, h, wave]; rfl

/-- What is additive and agrees for one gluon at a time agrees for all. -/
theorem by_colour {F G : (Fin 8 → Vec) → ℂ} (hF : ∀ x y, F (x + y) = F x + F y) (hG : ∀ x y, G (x + y) = G x + G y) (h : ∀ a v, F (Pi.single a v) = G (Pi.single a v)) (x :
    Fin 8 → Vec) : F x = G x := by
  have e := Finset.univ_sum_single x
  have f := map_sum (AddMonoidHom.mk' F hF) (fun a => Pi.single a (x a)) univ
  have g := map_sum (AddMonoidHom.mk' G hG) (fun a => Pi.single a (x a)) univ
  rw [e] at f g
  exact f.trans ((sum_congr rfl fun a _ => h a _).trans g.symm)

/-- What one gluon at a place leaves of a sum over colours. -/
theorem pick (a : Fin 8) (v : Vec) (F : Fin 8 → Vec → ℂ) (h : ∀ b, F b 0 = 0) : ∑ b, F b ((Pi.single a v : Fin 8 → Vec) b) = F a v := by
  rw [Fintype.sum_eq_single a fun b hb => by rw [Pi.single_eq_of_ne hb, h], Pi.single_eq_same]

theorem force_add (A B : Fin 8 → Vec) : ((A + B, 0) : Force) = (A, 0) + (B, 0) := by simp

section Slots

variable (g : ℂ) (f : Fin 8 → Fin 8 → Fin 8 → ℂ) (t t' u u' v v' w w' : Fin 8 → Field)

theorem cubicOf_add₁ : Gluons.cubicOf g f (t + t') u v = Gluons.cubicOf g f t u v + Gluons.cubicOf g f t' u v := by
  simp only [Gluons.cubicOf, Pi.add_apply, Prod.snd_add, add_mul, mul_add, sum_add_distrib]
theorem cubicOf_add₂ : Gluons.cubicOf g f t (u + u') v = Gluons.cubicOf g f t u v + Gluons.cubicOf g f t u' v := by
  simp only [Gluons.cubicOf, Pi.add_apply, Prod.fst_add, Gluons.pair_add_left, mul_add, sum_add_distrib]
theorem cubicOf_add₃ : Gluons.cubicOf g f t u (v + v') = Gluons.cubicOf g f t u v + Gluons.cubicOf g f t u v' := by
  simp only [Gluons.cubicOf, Pi.add_apply, Prod.fst_add, Gluons.pair_add_right, mul_add, sum_add_distrib]
theorem quarticOf_add₁ : Gluons.quarticOf g f (t + t') u v w = Gluons.quarticOf g f t u v w + Gluons.quarticOf g f t' u v w := by
  simp only [Gluons.quarticOf, Pi.add_apply, Prod.fst_add, Gluons.pair_add_left, add_mul, mul_add, sum_add_distrib]
theorem quarticOf_add₂ : Gluons.quarticOf g f t (u + u') v w = Gluons.quarticOf g f t u v w + Gluons.quarticOf g f t u' v w := by
  simp only [Gluons.quarticOf, Pi.add_apply, Prod.fst_add, Gluons.pair_add_right, add_mul, mul_add, sum_add_distrib]
theorem quarticOf_add₃ : Gluons.quarticOf g f t u (v + v') w = Gluons.quarticOf g f t u v w + Gluons.quarticOf g f t u v' w := by
  simp only [Gluons.quarticOf, Pi.add_apply, Prod.fst_add, Gluons.pair_add_left, mul_add, sum_add_distrib]
theorem quarticOf_add₄ : Gluons.quarticOf g f t u v (w + w') = Gluons.quarticOf g f t u v w + Gluons.quarticOf g f t u v w' := by
  simp only [Gluons.quarticOf, Pi.add_apply, Prod.fst_add, Gluons.pair_add_right, mul_add, sum_add_distrib]

end Slots

theorem Gam_zero (p q r a b c : Vec) : WeakVertices.Gam p 0 q b r c = 0 ∧ WeakVertices.Gam p a q 0 r c = 0 ∧ WeakVertices.Gam p a q b r 0 = 0 := by simp [WeakVertices.Gam]

/-- What the Lagrangian says about three waves of gluons with any colours, by `Gluons.three_gluons`. -/
theorem gluons_three (p q r : Vec) (A B C : Fin 8 → Vec) : three (Gluons.cubic n.gs Colour.f) (waves p A) (waves q B) (waves r C) = gluonThree n p q r (A, 0) (B, 0) (C, 0) := by
  have G1 : ∀ A A' B C, gluonThree n p q r (A + A', 0) (B, 0) (C, 0) = gluonThree n p q r (A, 0) (B, 0) (C, 0) + gluonThree n p q r (A', 0) (B, 0) (C, 0) := fun A A' B C => by
    rw [force_add]; exact DFunLike.congr_fun (DFunLike.congr_fun ((gluonThreeMap n p q r).map_add _ _) _) _
  have G2 : ∀ A B B' C, gluonThree n p q r (A, 0) (B + B', 0) (C, 0) = gluonThree n p q r (A, 0) (B, 0) (C, 0) + gluonThree n p q r (A, 0) (B', 0) (C, 0) := fun A B B' C => by
    rw [force_add]; exact DFunLike.congr_fun ((gluonThreeMap n p q r _).map_add _ _) _
  have G3 : ∀ A B C C', gluonThree n p q r (A, 0) (B, 0) (C + C', 0) = gluonThree n p q r (A, 0) (B, 0) (C, 0) + gluonThree n p q r (A, 0) (B, 0) (C', 0) := fun A B C C' => by
    rw [force_add]; exact (gluonThreeMap n p q r _ _).map_add _ _
  refine by_colour (F := fun A => three (Gluons.cubic n.gs Colour.f) (waves p A) (waves q B) (waves r C)) (G := fun A => gluonThree n p q r (A, 0) (B, 0) (C, 0))
    (fun A A' => by simp only [waves_add, Gluons.three_cubicOf, cubicOf_add₁, cubicOf_add₂, cubicOf_add₃]; ring) (fun A A' => G1 A A' B C) (fun i a => ?_) A
  refine by_colour (F := fun B => three (Gluons.cubic n.gs Colour.f) (waves p (Pi.single i a)) (waves q B) (waves r C)) (G := fun B => gluonThree n p q r (Pi.single i a, 0)
      (B, 0) (C, 0))
    (fun B B' => by simp only [waves_add, Gluons.three_cubicOf, cubicOf_add₁, cubicOf_add₂, cubicOf_add₃]; ring) (fun B B' => G2 _ B B' C) (fun j b => ?_) B
  refine by_colour (F := fun C => three (Gluons.cubic n.gs Colour.f) (waves p (Pi.single i a)) (waves q (Pi.single j b)) (waves r C))
    (G := fun C => gluonThree n p q r (Pi.single i a, 0) (Pi.single j b, 0) (C, 0))
    (fun C C' => by simp only [waves_add, Gluons.three_cubicOf, cubicOf_add₁, cubicOf_add₂, cubicOf_add₃]; ring) (fun C C' => G3 _ _ C C') (fun l c => ?_) C
  have h := Gluons.three_gluons (n.gs : ℂ) Colour.f_swap' Colour.f_swap (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) p q r a b c
  rw [Gluons.triple_unit] at h
  simp only [waves_single]
  have e : gluonThree n p q r (Pi.single i a, 0) (Pi.single j b, 0) (Pi.single l c, 0) = -Complex.I * n.gs * Colour.f i j l * WeakVertices.Gam p a q b r c := by
    refine (pick i a (fun a' u => ∑ b', ∑ c', -Complex.I * n.gs * Colour.f a' b' c' * WeakVertices.Gam p u q ((Pi.single j b : Fin 8 → Vec) b') r ((Pi.single l c : Fin 8 → Vec) c'))
      (fun _ => by simp [(Gam_zero _ _ _ 0 _ _).1])).trans ?_
    refine (pick j b (fun b' u => ∑ c', -Complex.I * n.gs * Colour.f i b' c' * WeakVertices.Gam p a q u r ((Pi.single l c : Fin 8 → Vec) c'))
      (fun _ => by simp [(Gam_zero _ _ _ _ 0 _).2.1])).trans ?_
    exact pick l c (fun c' u => -Complex.I * n.gs * Colour.f i j c' * WeakVertices.Gam p a q b r u) (fun _ => by simp [(Gam_zero _ _ _ _ _ 0).2.2])
  rw [e]
  rw [Gam_same] at h
  linear_combination (-Complex.I) * h + three (Gluons.cubic n.gs Colour.f) (Gluons.line (Pi.single i 1) p a) (Gluons.line (Pi.single j 1) q b)
      (Gluons.line (Pi.single l 1) r c) * Complex.I_mul_I

/-- What it says about four, by `Gluons.four_gluons`. -/
theorem gluons_four (p q r s : Vec) (A B C D : Fin 8 → Vec) :
    four (Gluons.quartic n.gs Colour.f) (waves p A) (waves q B) (waves r C) (waves s D) = gluonFour n (A, 0) (B, 0) (C, 0) (D, 0) := by
  have G1 : ∀ A A' B C D, gluonFour n (A + A', 0) (B, 0) (C, 0) (D, 0) = gluonFour n (A, 0) (B, 0) (C, 0) (D, 0) + gluonFour n (A', 0) (B, 0) (C, 0) (D, 0) := fun A A' B C D => by
    rw [force_add]; exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun ((gluonFourMap n).map_add _ _) _) _) _
  have G2 : ∀ A B B' C D, gluonFour n (A, 0) (B + B', 0) (C, 0) (D, 0) = gluonFour n (A, 0) (B, 0) (C, 0) (D, 0) + gluonFour n (A, 0) (B', 0) (C, 0) (D, 0) := fun A B B' C D => by
    rw [force_add]; exact DFunLike.congr_fun (DFunLike.congr_fun ((gluonFourMap n _).map_add _ _) _) _
  have G3 : ∀ A B C C' D, gluonFour n (A, 0) (B, 0) (C + C', 0) (D, 0) = gluonFour n (A, 0) (B, 0) (C, 0) (D, 0) + gluonFour n (A, 0) (B, 0) (C', 0) (D, 0) := fun A B C C' D => by
    rw [force_add]; exact DFunLike.congr_fun ((gluonFourMap n _ _).map_add _ _) _
  have G4 : ∀ A B C D D', gluonFour n (A, 0) (B, 0) (C, 0) (D + D', 0) = gluonFour n (A, 0) (B, 0) (C, 0) (D, 0) + gluonFour n (A, 0) (B, 0) (C, 0) (D', 0) := fun A B C D D' => by
    rw [force_add]; exact (gluonFourMap n _ _ _).map_add _ _
  let L := fun A B C D => four (Gluons.quartic n.gs Colour.f) (waves p A) (waves q B) (waves r C) (waves s D)
  let R := fun A B C D : Fin 8 → Vec => gluonFour n (A, 0) (B, 0) (C, 0) (D, 0)
  refine by_colour (F := fun A => L A B C D) (G := fun A => R A B C D)
    (fun A A' => by simp only [L, waves_add, Gluons.four_quarticOf, quarticOf_add₁, quarticOf_add₂, quarticOf_add₃, quarticOf_add₄]; ring)
    (fun A A' => G1 A A' B C D) (fun i a => ?_) A
  refine by_colour (F := fun B => L _ B C D) (G := fun B => R _ B C D)
    (fun A A' => by simp only [L, waves_add, Gluons.four_quarticOf, quarticOf_add₁, quarticOf_add₂, quarticOf_add₃, quarticOf_add₄]; ring)
    (fun B B' => G2 _ B B' C D) (fun j b => ?_) B
  refine by_colour (F := fun C => L _ _ C D) (G := fun C => R _ _ C D)
    (fun A A' => by simp only [L, waves_add, Gluons.four_quarticOf, quarticOf_add₁, quarticOf_add₂, quarticOf_add₃, quarticOf_add₄]; ring)
    (fun C C' => G3 _ _ C C' D) (fun l c => ?_) C
  refine by_colour (F := fun D => L _ _ _ D) (G := fun D => R _ _ _ D)
    (fun A A' => by simp only [L, waves_add, Gluons.four_quarticOf, quarticOf_add₁, quarticOf_add₂, quarticOf_add₃, quarticOf_add₄]; ring)
    (fun D D' => G4 _ _ _ D D') (fun m d => ?_) D
  have h := Gluons.four_gluons (n.gs : ℂ) Colour.f_swap' (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) (Pi.single m 1) p q r s a b c d
  have cyc : ∀ a b c d, ∑ e, Colour.f e a b * Colour.f e c d = ∑ e, Colour.f a b e * Colour.f c d e := fun a b c d => sum_congr rfl fun e _ => by
    rw [Colour.f_turn e a b, Colour.f_turn e c d]
  simp only [Gluons.pair_unit, cyc] at h
  let K := fun a b c d (x y z u : Vec) => -(n.gs : ℂ) ^ 2 *
    ((∑ e, Colour.f a b e * Colour.f c d e) * (dot x z * dot y u - dot x u * dot y z) + (∑ e, Colour.f a c e * Colour.f b d e) * (dot x y * dot z u - dot x u * dot y z)
      + (∑ e, Colour.f a d e * Colour.f b c e) * (dot x y * dot z u - dot x z * dot y u))
  have e : R (Pi.single i a) (Pi.single j b) (Pi.single l c) (Pi.single m d) = K i j l m a b c d := by
    refine (pick i a (fun a' u => ∑ b', ∑ c', ∑ d', K a' b' c' d' u ((Pi.single j b : Fin 8 → Vec) b') ((Pi.single l c : Fin 8 → Vec) c') ((Pi.single m d : Fin 8 → Vec) d'))
        (fun _ => by simp [K])).trans ?_
    refine (pick j b (fun b' u => ∑ c', ∑ d', K i b' c' d' a u ((Pi.single l c : Fin 8 → Vec) c') ((Pi.single m d : Fin 8 → Vec) d')) (fun _ => by simp [K])).trans ?_
    refine (pick l c (fun c' u => ∑ d', K i j c' d' a b u ((Pi.single m d : Fin 8 → Vec) d')) (fun _ => by simp [K])).trans ?_
    exact pick m d (fun d' u => K i j l d' a b c u) (fun _ => by simp [K])
  refine Eq.trans ?_ e.symm
  simp only [L, K, waves_single]
  linear_combination (-Complex.I) * h + (four (Gluons.quartic n.gs Colour.f) (Gluons.line (Pi.single i 1) p a) (Gluons.line (Pi.single j 1) q b)
      (Gluons.line (Pi.single l 1) r c) (Gluons.line (Pi.single m 1) s d)
    - K i j l m a b c d) * Complex.I_mul_I

/-! ### Two, three and four waves of the whole theory -/

/-- **Three waves.** What the terms with three fields have to say about three waves is the last vertex of a diagram in the lab, `Diagrams.plainLast`, for the theory `fields`. -/
theorem cubic_from_lagrangian (p q r : Vec) (x y z : Whole) : three (cubicPart n) (point p x) (point q y) (point r z) = Diagrams.plainLast (fields n) p q r x y z := by
  have g : three (fun X : Point => Gluons.cubic n.gs Colour.f X.1) (point p x) (point q y) (point r z) = gluonThree n p q r x.1 y.1 z.1 := gluons_three n p q r
      (fun a => glu a x.1) (fun a => glu a y.1) fun a => glu a z.1
  have e : cubicPart n = (fun X : Point => Gluons.cubic n.gs Colour.f X.1) + (fun X => boseTerms n (view none X)) + matterTerms n := rfl
  rw [e, three_add, three_add, g, bose_from_lagrangian, matter_from_lagrangian, Diagrams.plainLast_apply, cubic_eq]
  simp only [meet_eq]
  ring

theorem boseFour_same (X : Point) : boseTerms' n (view none X) = boseFourMap n (force X) (force X) (force X) (force X) := by
  change boseTerms' n (view none X) = boseFour n (force X) (force X) (force X) (force X)
  have b1 : (Wp (view none X)).1 = wp (force X) := rfl
  have b2 : (Wm (view none X)).1 = wm (force X) := rfl
  have b3 : (Zf (view none X)).1 = zed (force X) := rfl
  have b4 : (Af (view none X)).1 = pho (force X) := rfl
  have b5 : (Hf (view none X)).1 = hig (force X) := rfl
  simp only [boseTerms', Numbers.term, WeakVertices.term, boseFour, quad, b1, b2, b3, b4, b5]
  ring

/-- **Four waves.** The same for the terms with four fields. -/
theorem quartic_from_lagrangian (p q r s : Vec) (x y z u : Whole) :
    four (quarticPart n) (point p x) (point q y) (point r z) (point s u) = (fields n).quartic p q r s x.1 y.1 z.1 u.1 := by
  have g : four (fun X : Point => Gluons.quartic n.gs Colour.f X.1) (point p x) (point q y) (point r z) (point s u) = gluonFour n x.1 y.1 z.1 u.1 :=
    gluons_four n p q r s (fun a => glu a x.1) (fun a => glu a y.1) (fun a => glu a z.1) fun a => glu a u.1
  have b : four (fun X : Point => boseTerms' n (view none X)) (point p x) (point q y) (point r z) (point s u) = ways₄ (boseFour n) x.1 y.1 z.1 u.1 := by
    rw [four_congr (boseFour_same n)]
    exact four_quartic (boseFourMap n) x.1 y.1 z.1 u.1
  have e : quarticPart n = (fun X : Point => Gluons.quartic n.gs Colour.f X.1) + fun X => boseTerms' n (view none X) := rfl
  rw [e, four_add, g, b, quartic_eq]

/-- Matter at one place, from the row of one field and the column of another. -/
def kinetic (a : Place) (X Y : Point) : ℂ := Complex.I * ∑ μ, cur (low μ) (X.2.2 a).1 ((Y.2.2 a).2.2 μ) - n.mass a * cur 1 (X.2.2 a).1 (Y.2.2 a).2.1

theorem kinetic_point (a : Place) (p q : Vec) (x y : Whole) : kinetic n a (point q x) (point p y) = cur (slash p - (n.mass a : ℂ) • 1) (x.2.1 a) (y.2.2 a) := by
  change Complex.I * ∑ μ, cur (low μ) (x.2.1 a) ((-Complex.I * p μ) • y.2.2 a) - n.mass a * cur 1 (x.2.1 a) (y.2.2 a) = _
  rw [cur_sub, cur_smul, slash_low]
  simp only [cur_sum, cur_smul, map_smul, smul_eq_mul, mul_sum]
  refine congrArg (· - _) (sum_congr rfl fun μ _ => ?_)
  linear_combination (-(p μ * cur (low μ) (x.2.1 a) (y.2.2 a))) * Complex.I_mul_I

theorem kinetic_add (a : Place) (X Y : Point) : kinetic n a (X + Y) (X + Y) - kinetic n a X X - kinetic n a Y Y = kinetic n a X Y + kinetic n a Y X := by
  simp only [kinetic, Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add, LinearMap.add_apply, sum_add_distrib]
  ring

theorem two_swap {E : Type*} [AddCommGroup E] (L : E → ℂ) (x y : E) : two L x y = two L y x := by simp only [two, add_comm x y]; ring

theorem two_double (m : ℝ) (f g : Point → Field) (hf : ∀ X Y, f (X + Y) = f X + f Y) (hg : ∀ X Y, g (X + Y) = g X + g Y) (X Y : Point) :
    two (fun X => two (Polarisation.proca m) (f X) (g X)) X Y = two (Polarisation.proca m) (f X) (g Y) + two (Polarisation.proca m) (f Y) (g X) := by
  rw [two]
  simp only [proca_two, hf, hg, curl_add, WeakVertices.pair_add, WeakVertices.pair_add', Prod.fst_add, dot_add_left, dot_add_right]
  ring

theorem free_split (P Q : Point) : two (freePart n) P Q = ∑ a, two Polarisation.feynman (P.1 a) (Q.1 a) + two (fun X :
    Point => two (Polarisation.proca n.weak.mW) X.2.1.1.1 X.2.1.1.2.1) P Q
    + two (Polarisation.proca n.weak.mZ) P.2.1.1.2.2.1 Q.2.1.1.2.2.1 + two Polarisation.feynman P.2.1.1.2.2.2 Q.2.1.1.2.2.2 + two (Polarisation.klein n.weak.mH) P.2.1.2 Q.2.1.2
    + ∑ a, (kinetic n a P Q + kinetic n a Q P) := by
  have s : ∀ X, freePart n X = ∑ a, Polarisation.feynman (X.1 a) + two (Polarisation.proca n.weak.mW) X.2.1.1.1 X.2.1.1.2.1 + Polarisation.proca n.weak.mZ X.2.1.1.2.2.1
      + Polarisation.feynman X.2.1.1.2.2.2
      + Polarisation.klein n.weak.mH X.2.1.2 + ∑ a, kinetic n a X X := fun _ => rfl
  simp only [← kinetic_add, two, s, sum_sub_distrib, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

/-- **Two waves.** What the free part has to say about a wave with the momentum `−p` and one with `p` is `free` and `dirac` of the theory `fields`. In the second term with matter
the row belongs to the wave with the momentum `p`, so the column has `−p`; for anticommuting fields that term gets the sign it has in `Matter.freely`. -/
theorem free_from_lagrangian (p : Vec) (x y : Whole) :
    two (freePart n) (point (-p) x) (point p y) = (fields n).free p x.1 y.1 + (fields n).dirac p x.2.1 y.2.2 + (fields n).dirac (-p) y.2.1 x.2.2 := by
  have w := two_double n.weak.mW (fun X => X.2.1.1.1) (fun X => X.2.1.1.2.1) (fun _ _ => rfl) (fun _ _ => rfl) (point (-p) x) (point p y)
  have w1 : two (Polarisation.proca n.weak.mW) (point (-p) x).2.1.1.1 (point p y).2.1.1.2.1 = _ := Polarisation.two_proca p (wm y.1) (wp x.1) n.weak.mW
  have w2 : two (Polarisation.proca n.weak.mW) (point p y).2.1.1.1 (point (-p) x).2.1.1.2.1 = _ := (two_swap _ _ _).trans (Polarisation.two_proca p (wp y.1) (wm x.1) n.weak.mW)
  have z := Polarisation.two_proca p (zed y.1) (zed x.1) n.weak.mZ
  have a := Polarisation.two_feynman p (pho y.1) (pho x.1)
  have h := Polarisation.two_klein p (hig y.1) (hig x.1) n.weak.mH
  have g : ∑ a, two Polarisation.feynman ((point (-p) x).1 a) ((point p y).1 a) = ∑ a, dot (glu a x.1) (-dot p p • glu a y.1) :=
      sum_congr rfl fun a _ => Polarisation.two_feynman p (glu a y.1) (glu a x.1)
  have m : ∑ a, (kinetic n a (point (-p) x) (point p y) + kinetic n a (point p y) (point (-p) x)) = diracTwo n p x.2.1 y.2.2 + diracTwo n (-p) y.2.1 x.2.2 := by
    simp only [kinetic_point, sum_add_distrib, diracTwo]
  rw [w1, w2] at w
  rw [free_split, g, w, m, free_eq, dirac_eq, dirac_eq, boseTwo]
  rw [show two (Polarisation.proca n.weak.mZ) (point (-p) x).2.1.1.2.2.1 (point p y).2.1.1.2.2.1 = _ from z,
      show two Polarisation.feynman (point (-p) x).2.1.1.2.2.2 (point p y).2.1.1.2.2.2 = _ from a,
    show two (Polarisation.klein n.weak.mH) (point (-p) x).2.1.2 (point p y).2.1.2 = _ from h]
  ring

/-! ### One particle in each wave -/

section Single

variable (p q r l a b c d : Vec) (h h' h₂ h₃ : ℂ) (χ ψ : Dirac)

/-- With one particle in each wave the theory has the rules of `WeakVertices.lean`, over `i`: for three bosons. -/
theorem same_three :
    let F := (fields n).cubic p q r
    Complex.I * F (inWp a) (inWm b) (inPho c) = Complex.I * three (WeakVertices.term n.weak n.V n.m .WWA) (inP p a) (inM q b) (inA r c)
      ∧ Complex.I * F (inWp a) (inWm b) (inZed c) = Complex.I * three (WeakVertices.term n.weak n.V n.m .WWZ) (inP p a) (inM q b) (inZ r c)
      ∧ Complex.I * F (inWp a) (inWm b) (inHig h) = Complex.I * three (WeakVertices.term n.weak n.V n.m .WWH) (inP p a) (inM q b) (inH r h)
      ∧ Complex.I * F (inZed a) (inZed b) (inHig h) = Complex.I * three (WeakVertices.term n.weak n.V n.m .ZZH) (inZ p a) (inZ q b) (inH r h)
      ∧ Complex.I * F (inHig h) (inHig h') (inHig h₂) = Complex.I * three (WeakVertices.term n.weak n.V n.m .HHH) (inH p h) (inH q h') (inH r h₂) := by
  intro F
  simp only [F, cubic_eq, rule_WWA, rule_WWZ, rule_WWH, rule_ZZH, rule_HHH]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [gluonThree, ways₃, boseThree, inWp, inWm, inPho, inZed, inHig, glu, wp, wm, StandardFields.zed, pho, hig, WeakVertices.Gam, dot_comm b a, Gluons.Gam] <;> ring

/-- For four bosons, with the factors 2 and 24 that alike ones bring. -/
theorem same_four :
    let F := (fields n).quartic p q r l
    let T := WeakVertices.term n.weak n.V n.m
    Complex.I * F (inWp a) (inWp b) (inWm c) (inWm d) = Complex.I * four (T .WWWW) (inP p a) (inP q b) (inM r c) (inM l d)
      ∧ Complex.I * F (inWp a) (inWm b) (inZed c) (inZed d) = Complex.I * four (T .WWZZ) (inP p a) (inM q b) (inZ r c) (inZ l d)
      ∧ Complex.I * F (inWp a) (inWm b) (inPho c) (inPho d) = Complex.I * four (T .WWAA) (inP p a) (inM q b) (inA r c) (inA l d)
      ∧ Complex.I * F (inWp a) (inWm b) (inPho c) (inZed d) = Complex.I * four (T .WWAZ) (inP p a) (inM q b) (inA r c) (inZ l d)
      ∧ Complex.I * F (inWp a) (inWm b) (inHig h) (inHig h') = Complex.I * four (T .WWHH) (inP p a) (inM q b) (inH r h) (inH l h')
      ∧ Complex.I * F (inZed a) (inZed b) (inHig h) (inHig h') = Complex.I * four (T .ZZHH) (inZ p a) (inZ q b) (inH r h) (inH l h')
      ∧ Complex.I * F (inHig h) (inHig h') (inHig h₂) (inHig h₃) = Complex.I * four (T .HHHH) (inH p h) (inH q h') (inH r h₂) (inH l h₃) := by
  intro F T
  simp only [F, T, quartic_eq, rule_WWWW, rule_WWZZ, rule_WWAA, rule_WWAZ, rule_WWHH, rule_ZZHH, rule_HHHH]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [gluonFour, ways₄, boseFour, inWp, inWm, inPho, inZed, inHig, glu, wp, wm, StandardFields.zed, pho, hig, quad, dot_comm b a, dot_comm d c] <;> ring

/-- A boson between a row at one place and a column at another. -/
theorem meet_single (b : Force) (a a' : Place) (χ ψ : Dirac) : meetForm n b (Pi.single a χ) (Pi.single a' ψ) = cur (grid n b a a') χ ψ := by
  rw [meetForm, sum_eq_single a (fun c _ h => by simp [Pi.single_eq_of_ne h]) (fun h => absurd (mem_univ a) h),
    sum_eq_single a' (fun c _ h => by simp [Pi.single_eq_of_ne h]) (fun h => absurd (mem_univ a') h), Pi.single_eq_same, Pi.single_eq_same]

/-- For matter: photon, Z and Higgs at any place, a W between an up-type and a down-type quark of one colour and between a neutrino and its lepton, both ways, and a gluon between
two colours of a quark. -/
theorem same_matter (x : Place) (i j c₁ c₂ : Fin 3) (s : Bool) (A : Fin 8) :
    let F := fun (b : Force) (x y : Place) => Complex.I * (fields n).meet b (Pi.single x χ) (Pi.single y ψ)
    let T := WeakVertices.term n.weak n.V n.m
    F (inPho a) x x = Complex.I * three (T .ffA) (enter x.species x.gen p ψ) (leave x.species x.gen χ) (inA q a)
      ∧ F (inZed a) x x = Complex.I * three (T .ffZ) (enter x.species x.gen p ψ) (leave x.species x.gen χ) (inZ q a)
      ∧ F (inHig h) x x = Complex.I * three (T .ffH) (enter x.species x.gen p ψ) (leave x.species x.gen χ) (inH q h)
      ∧ F (inWp a) (.inr (true, i, c₁)) (.inr (false, j, c₁)) = Complex.I * three (T .ffW) (enter .dn j p ψ) (leave .up i χ) (inP q a)
      ∧ F (inWm a) (.inr (false, j, c₁)) (.inr (true, i, c₁)) = Complex.I * three (T .ffW) (enter .up i p ψ) (leave .dn j χ) (inM q a)
      ∧ F (inWp a) (.inl (true, i)) (.inl (false, j)) = Complex.I * three (T .ffW) (enter .el j p ψ) (leave .nu i χ) (inP q a)
      ∧ F (inWm a) (.inl (false, j)) (.inl (true, i)) = Complex.I * three (T .ffW) (enter .nu i p ψ) (leave .el j χ) (inM q a)
      ∧ F (StandardTravel.inGlu A a) (.inr (s, i, c₁)) (.inr (s, i, c₂)) = Complex.I * three (Gluons.coupling n.gs Colour.T) (fun k => (Pi.single c₁ 1 : Fin 3 → ℂ) k • χ, 0, 0)
          (0, fun k => (Pi.single c₂ 1 : Fin 3 → ℂ) k • ψ, 0) (0, 0, fun k => (Pi.single A 1 : Fin 8 → ℂ) k • a) := by
  intro F T
  have m0 : ∀ x, mix n x x = 0 := fun x => by rcases x with ⟨s, i⟩ | ⟨s, i, c⟩ <;> cases s <;> rfl
  have z : (n.weak.g : ℂ) / n.weak.cos = n.weak.gz := by exact_mod_cast n.weak.gz_eq.symm
  simp only [F, T, meet_eq, meet_single, rule_ffA, rule_ffZ, rule_ffH, rule_ffW, rule_ffW', rule_lnW, rule_lnW', Gluons.quark_gluon, and_self, ite_true, z]
  have g : ∀ A x, grid n (StandardTravel.inGlu A a) (.inr (s, i, c₁)) x = (n.gs * paint A (.inr (s, i, c₁)) x) • slash a := fun A x => by
    have e : ∀ B, glu B (StandardTravel.inGlu A a) = if B = A then a else 0 := fun B => by simp [glu, StandardTravel.inGlu, Pi.single_apply]
    have o : StandardFields.wp (StandardTravel.inGlu A a) = 0 ∧ StandardFields.wm (StandardTravel.inGlu A a) = 0 ∧ StandardFields.zed (StandardTravel.inGlu A a) = 0
        ∧ pho (StandardTravel.inGlu A a) = 0
        ∧ hig (StandardTravel.inGlu A a) = 0 := by simp [StandardTravel.inGlu, wp, wm, StandardFields.zed, pho, hig]
    simp [grid, still, e, o, apply_ite]
  have o1 : (∀ B, glu B (inPho a) = 0) ∧ wp (inPho a) = 0 ∧ wm (inPho a) = 0 ∧ StandardFields.zed (inPho a) = 0 ∧ pho (inPho a) = a ∧ hig (inPho a) = 0 := ⟨fun _ => rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  have o2 : (∀ B, glu B (inZed a) = 0) ∧ wp (inZed a) = 0 ∧ wm (inZed a) = 0 ∧ StandardFields.zed (inZed a) = a ∧ pho (inZed a) = 0 ∧ hig (inZed a) = 0 := ⟨fun _ => rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  have o3 : (∀ B, glu B (inHig h) = 0) ∧ wp (inHig h) = 0 ∧ wm (inHig h) = 0 ∧ StandardFields.zed (inHig h) = 0 ∧ pho (inHig h) = 0 ∧ hig (inHig h) = h := ⟨fun _ => rfl, rfl,
      rfl, rfl, rfl, rfl⟩
  have o4 : (∀ B, glu B (inWp a) = 0) ∧ wp (inWp a) = a ∧ wm (inWp a) = 0 := ⟨fun _ => rfl, rfl, rfl⟩
  have o5 : (∀ B, glu B (inWm a) = 0) ∧ wp (inWm a) = 0 ∧ wm (inWm a) = a := ⟨fun _ => rfl, rfl, rfl⟩
  have e : ∀ (c : ℂ) (M : Matrix Spin Spin ℂ), cur (c • M) χ ψ = c * cur M χ ψ := fun c M => cur_smul c M χ ψ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [grid, still, m0, o1, ite_true, slash_zero, zero_mul, smul_zero, sum_const_zero, add_zero, mul_zero, zero_smul, e]; ring
  · simp only [grid, still, m0, o2, ite_true, slash_zero, zero_mul, smul_zero, sum_const_zero, add_zero, zero_add, mul_zero, zero_smul, e]; ring
  · simp only [grid, still, m0, o3, ite_true, slash_zero, zero_mul, smul_zero, sum_const_zero, add_zero, zero_add, Numbers.mass, e]; ring
  · simp only [grid, mix, o4, slash_zero, zero_mul, smul_zero, sum_const_zero, add_zero, zero_add, e, ite_false, ite_true, Sum.inr.injEq, Prod.mk.injEq, Bool.true_eq_false,
      false_and]; ring
  · simp only [grid, mix, o5, slash_zero, zero_mul, smul_zero, sum_const_zero, add_zero, zero_add, e, ite_false, ite_true, Sum.inr.injEq, Prod.mk.injEq, Bool.false_eq_true,
      false_and]; ring
  · simp only [grid, mix, o4, slash_zero, zero_mul, smul_zero, sum_const_zero, add_zero, zero_add, e, ite_false, Sum.inl.injEq, Prod.mk.injEq, Bool.true_eq_false, false_and]
    split_ifs <;> ring
  · simp only [grid, mix, o5, slash_zero, zero_mul, smul_zero, sum_const_zero, add_zero, zero_add, e, ite_false, Sum.inl.injEq, Prod.mk.injEq, Bool.false_eq_true, false_and,
      apply_ite conj, map_one, map_zero]
    split_ifs <;> ring
  · rw [g]
    simp [paint, cur_apply, Pi.single_apply, Matrix.smul_mulVec]
    ring

end Single

end

end QMKitChecks.StandardRules
