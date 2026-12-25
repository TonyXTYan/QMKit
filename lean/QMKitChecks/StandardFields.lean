/-
All waves of the Standard Model lab, and what they have to do with each other at a vertex: one object for the diagrams of `Diagrams.lean`.
-/
import QMKitChecks.Diagrams
import QMKitChecks.Gluons
import QMKitChecks.Polarisation
import QMKitChecks.WeakVertices

/-!
# The Standard Model as a theory of waves

`Matter.Fields` asks what a Lagrangian says about two, three and four waves. Here it is filled in for the whole lab, in unitary gauge, with Feynman's gauge term for photon and
gluons. Nothing here has an `i` of a rule: each number is a rule of the lab divided by `i`. That they are what the Lagrangian says is proved in `StandardRules.lean`.

* `Force` : a wave of bosons: eight gluons, W⁺, W⁻, Z and photon, each with a four-vector, and the Higgs with a number. `Place` : the 24 places for matter, 6 leptons and 6 quarks
  of 3 colours.
* `Numbers` : the couplings of the weak and the strong force, the mixing matrix `V`, which may be any matrix, and the masses of matter.
* `gluonThree`, `gluonFour`, `boseThree`, `boseFour` : the vertices of three and four bosons. `ways₃` and `ways₄` put the waves in all orders, so alike bosons need no care.
* `grid` : the matrix between a row at one place and a column at another, for all bosons at once.
* `fields` : all of them as one `Matter.Fields`.
-/

namespace QMKitChecks.StandardFields

open Finset Matrix Minkowski Electroweak WeakVertices
open scoped ComplexConjugate

noncomputable section

/-! ### The waves -/

/-- A wave of bosons: gluons, W⁺, W⁻, Z, photon, Higgs. -/
abbrev Force := (Fin 8 → Vec) × Vec × Vec × Vec × Vec × ℂ

def glu (a : Fin 8) : Force →ₗ[ℂ] Vec := LinearMap.proj a ∘ₗ .fst ℂ _ _
def wp : Force →ₗ[ℂ] Vec := .fst ℂ _ _ ∘ₗ .snd ℂ _ _
def wm : Force →ₗ[ℂ] Vec := .fst ℂ _ _ ∘ₗ .snd ℂ _ _ ∘ₗ .snd ℂ _ _
def zed : Force →ₗ[ℂ] Vec := .fst ℂ _ _ ∘ₗ .snd ℂ _ _ ∘ₗ .snd ℂ _ _ ∘ₗ .snd ℂ _ _
def pho : Force →ₗ[ℂ] Vec := .fst ℂ _ _ ∘ₗ .snd ℂ _ _ ∘ₗ .snd ℂ _ _ ∘ₗ .snd ℂ _ _ ∘ₗ .snd ℂ _ _
def hig : Force →ₗ[ℂ] ℂ := .snd ℂ _ _ ∘ₗ .snd ℂ _ _ ∘ₗ .snd ℂ _ _ ∘ₗ .snd ℂ _ _ ∘ₗ .snd ℂ _ _

/-- A place for matter. Leptons: upper (a neutrino) or lower in its doublet, and the generation. Quarks: the same, and the colour. -/
abbrev Place := (Bool × Fin 3) ⊕ (Bool × Fin 3 × Fin 3)

def Place.species : Place → Species
  | .inl (true, _) => .nu
  | .inl (false, _) => .el
  | .inr (true, _) => .up
  | .inr (false, _) => .dn

def Place.gen : Place → Fin 3
  | .inl (_, i) => i
  | .inr (_, i, _) => i

/-- A row or a column of matter: a spinor for every place. -/
abbrev Stuff := Place → Dirac

/-- A wave with a part for every particle: bosons, rows and columns. -/
abbrev Whole := Matter.Wave Force Stuff Stuff

/-- The numbers of the theory. `V` may be any matrix here, and the masses any numbers. -/
structure Numbers where
  weak : Weak
  gs : ℝ
  V : Matrix (Fin 3) (Fin 3) ℂ
  m : Species → Fin 3 → ℝ

variable (n : Numbers)

/-- The mass of the matter at a place. -/
def Numbers.mass (a : Place) : ℝ := n.m a.species a.gen

/-! ### Two waves -/

/-- The free part for bosons: `y` has the momentum `p` and `x` has `−p`. `W⁺` goes with `W⁻`. -/
def boseTwo (p : Vec) (x y : Force) : ℂ :=
  ∑ a, dot (glu a x) (-dot p p • glu a y) + (dot (wp x) (Polarisation.procaOp p n.weak.mW (wm y)) + dot (wm x) (Polarisation.procaOp p n.weak.mW (wp y)))
    + dot (zed x) (Polarisation.procaOp p n.weak.mZ (zed y)) + dot (pho x) (-dot p p • pho y) + hig x * ((dot p p - (n.weak.mH : ℂ) ^ 2) * hig y)

/-- `χ (p̸ − m) ψ` at every place. -/
def diracTwo (p : Vec) (χ ψ : Stuff) : ℂ := ∑ a, cur (slash p - (n.mass a : ℂ) • 1) (χ a) (ψ a)

/-! ### Three bosons -/

section Ways

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The six ways to put three waves, each with its momentum, into the three places of a form. -/
def ways₃ (F : Vec → Vec → Vec → W → W → W → ℂ) (p q r : Vec) (x y z : W) : ℂ :=
  F p q r x y z + F p r q x z y + F q p r y x z + F q r p y z x + F r p q z x y + F r q p z y x

/-- The 24 ways for four. -/
def ways₄ (F : W → W → W → W → ℂ) (x y z u : W) : ℂ :=
  F x y z u + F x y u z + F x z y u + F x z u y + F x u y z + F x u z y + F y x z u + F y x u z + F y z x u + F y z u x + F y u x z + F y u z x
    + F z x y u + F z x u y + F z y x u + F z y u x + F z u x y + F z u y x + F u x y z + F u x z y + F u y x z + F u y z x + F u z x y + F u z y x

end Ways

/-- Three gluons: `f^abc Γ`, times `−i g_s`. -/
def gluonThree (p q r : Vec) (x y z : Force) : ℂ := ∑ a, ∑ b, ∑ c, -Complex.I * n.gs * Colour.f a b c * Gluons.Gam p q r (glu a x) (glu b y) (glu c z)

/-- `W⁺W⁻γ` and `W⁺W⁻Z` with `Γ`, and the Higgs with W, Z and itself. The numbers in front of alike bosons are those of the Lagrangian, as `ways₃` counts their orders. -/
def boseThree (p q r : Vec) (x y z : Force) : ℂ :=
  n.weak.e * Gam p (wp x) q (wm y) r (pho z) + n.weak.g * n.weak.cos * Gam p (wp x) q (wm y) r (zed z)
    + 2 * n.weak.mW ^ 2 / n.weak.v * dot (wp x) (wm y) * hig z + n.weak.mZ ^ 2 / n.weak.v * dot (zed x) (zed y) * hig z
    + -(n.weak.mH ^ 2 / (2 * n.weak.v)) * hig x * hig y * hig z

/-! ### Four bosons -/

/-- The three pairings of the colours of four gluons, each with its own products of polarisations, times `−g_s²`. -/
def gluonFour (x y z u : Force) : ℂ := ∑ a, ∑ b, ∑ c, ∑ d, -(n.gs : ℂ) ^ 2 *
  ((∑ e, Colour.f a b e * Colour.f c d e) * (dot (glu a x) (glu c z) * dot (glu b y) (glu d u) - dot (glu a x) (glu d u) * dot (glu b y) (glu c z))
    + (∑ e, Colour.f a c e * Colour.f b d e) * (dot (glu a x) (glu b y) * dot (glu c z) (glu d u) - dot (glu a x) (glu d u) * dot (glu b y) (glu c z))
    + (∑ e, Colour.f a d e * Colour.f b c e) * (dot (glu a x) (glu b y) * dot (glu c z) (glu d u) - dot (glu a x) (glu c z) * dot (glu b y) (glu d u)))

/-- `WWWW`, `WWZZ`, `WWγγ`, `WWγZ` with `2gg − gg − gg`, and `WWHH`, `ZZHH`, `HHHH`. Each is the rule over `i`, shared among the orders of alike bosons. -/
def boseFour (x y z u : Force) : ℂ :=
  1 / 4 * n.weak.g ^ 2 * quad (wp x) (wp y) (wm z) (wm u) - 1 / 2 * (n.weak.g * n.weak.cos) ^ 2 * quad (wp x) (wm y) (zed z) (zed u)
    - 1 / 2 * n.weak.e ^ 2 * quad (wp x) (wm y) (pho z) (pho u) - n.weak.e * n.weak.g * n.weak.cos * quad (wp x) (wm y) (pho z) (zed u)
    + n.weak.mW ^ 2 / n.weak.v ^ 2 * dot (wp x) (wm y) * hig z * hig u + 1 / 2 * (n.weak.mZ ^ 2 / n.weak.v ^ 2) * dot (zed x) (zed y) * hig z * hig u
    - 1 / 8 * (n.weak.mH ^ 2 / n.weak.v ^ 2) * hig x * hig y * hig z * hig u

/-! ### Matter with a boson -/

/-- What stands at a W⁺ between the row `a` and the column `b`: `V` for two quarks of one colour, the upper one first, and 1 for a neutrino and its lepton. -/
def mix : Place → Place → ℂ
  | .inl (true, i), .inl (false, j) => if i = j then 1 else 0
  | .inr (true, i, c), .inr (false, j, d) => if c = d then n.V i j else 0
  | _, _ => 0

/-- `T^A` between two quarks of one kind. -/
def paint (A : Fin 8) : Place → Place → ℂ
  | .inr (s, i, c), .inr (t, j, d) => if s = t ∧ i = j then Colour.T A c d else 0
  | _, _ => 0

/-- Photon, Z and Higgs, which change nothing: `−eQ A̸ − (g/cos θ) Z̸ (T₃P_L − Q sin²θ) − (m/v) H`. -/
def still (b : Force) (a : Place) : Matrix Spin Spin ℂ :=
  (-(n.weak.e * a.species.Q)) • slash (pho b) + (-n.weak.gz : ℂ) • (slash (zed b) * (a.species.T3 • PL - (a.species.Q * n.weak.sin ^ 2) • 1)) + (-(n.mass a / n.weak.v) * hig b) • 1

/-- The matrix between the row at `a` and the column at `a'`, for all bosons of a wave together. -/
def grid (b : Force) (a a' : Place) : Matrix Spin Spin ℂ :=
  (if a = a' then still n b a else 0) + (-(n.weak.g / r2) * mix n a a') • (slash (wp b) * PL) + (-(n.weak.g / r2) * conj (mix n a' a)) • (slash (wm b) * PL)
    + ∑ A, (n.gs * paint A a a') • slash (glu A b)

/-- `ψ̄ M(b) ψ` of the whole theory. -/
def meetForm (b : Force) (χ ψ : Stuff) : ℂ := ∑ a, ∑ a', cur (grid n b a a') (χ a) (ψ a')

/-! ### All of them are linear in each wave -/

theorem procaOp_add (p : Vec) (m : ℝ) (a b : Vec) : Polarisation.procaOp p m (a + b) = Polarisation.procaOp p m a + Polarisation.procaOp p m b := by
  funext μ; simp only [Polarisation.procaOp, dot_add_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem procaOp_smul (p : Vec) (m : ℝ) (c : ℂ) (a : Vec) : Polarisation.procaOp p m (c • a) = c • Polarisation.procaOp p m a := by
  funext μ; simp only [Polarisation.procaOp, dot_smul_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Proca's operator can stand on either side. -/
theorem procaOp_turn (p : Vec) (m : ℝ) (a b : Vec) : dot b (Polarisation.procaOp p m a) = dot a (Polarisation.procaOp p m b) := by
  simp only [Polarisation.procaOp, dot]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
theorem procaOp_neg (p : Vec) (m : ℝ) (a : Vec) : Polarisation.procaOp (-p) m a = Polarisation.procaOp p m a := by
  funext μ; simp only [Polarisation.procaOp, dot_neg_left, dot_neg_right, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

def freeMap (p : Vec) : Force →ₗ[ℂ] Force →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (boseTwo n p)
    (fun x x' y => by simp only [boseTwo, map_add, dot_add_left, sum_add_distrib]; ring)
    (fun c x y => by simp only [boseTwo, map_smul, dot_smul_left, smul_eq_mul, mul_add, mul_sum]; ring)
    (fun x y y' => by simp only [boseTwo, map_add, procaOp_add, smul_add, dot_add_right, sum_add_distrib]; ring)
    (fun c x y => by simp only [boseTwo, map_smul, procaOp_smul, smul_comm _ c, dot_smul_right, smul_eq_mul, mul_add, mul_sum]; ring)

def diracMap (p : Vec) : Stuff →ₗ[ℂ] Stuff →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (diracTwo n p) (fun x x' y => by simp only [diracTwo, Pi.add_apply, map_add, LinearMap.add_apply, sum_add_distrib])
    (fun c x y => by simp only [diracTwo, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]) (fun x y y' => by simp only [diracTwo, Pi.add_apply, map_add,
        sum_add_distrib])
    (fun c x y => by simp only [diracTwo, Pi.smul_apply, map_smul, smul_eq_mul, mul_sum])

theorem grid_add (b b' : Force) (a a' : Place) : grid n (b + b') a a' = grid n b a a' + grid n b' a a' := by
  simp only [grid, still, map_add, slash_add, add_mul, smul_add, sum_add_distrib, mul_add, add_smul]
  split_ifs <;> abel
theorem grid_smul (c : ℂ) (b : Force) (a a' : Place) : grid n (c • b) a a' = c • grid n b a a' := by
  simp only [grid, still, map_smul, slash_smul, smul_mul_assoc, smul_add, smul_eq_mul, smul_sum, smul_comm _ c, mul_left_comm _ c, mul_smul]
  split_ifs <;> simp

def meetMap : Force →ₗ[ℂ] Stuff →ₗ[ℂ] Stuff →ₗ[ℂ] ℂ where
  toFun b := LinearMap.mk₂ ℂ (meetForm n b) (fun x x' y => by simp only [meetForm, Pi.add_apply, map_add, LinearMap.add_apply, sum_add_distrib])
    (fun c x y => by simp only [meetForm, Pi.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]) (fun x y y' => by simp only [meetForm, Pi.add_apply, map_add,
        sum_add_distrib])
    (fun c x y => by simp only [meetForm, Pi.smul_apply, map_smul, smul_eq_mul, mul_sum])
  map_add' b b' := LinearMap.ext fun χ => LinearMap.ext fun ψ => by
    change meetForm n (b + b') χ ψ = meetForm n b χ ψ + meetForm n b' χ ψ
    simp only [meetForm, grid_add, cur_add, sum_add_distrib]
  map_smul' c b := LinearMap.ext fun χ => LinearMap.ext fun ψ => by
    change meetForm n (c • b) χ ψ = c • meetForm n b χ ψ
    simp only [meetForm, grid_smul, cur_smul, smul_eq_mul, mul_sum]

section Gam

variable (p q r a a' b b' c c' : Vec) (t : ℂ)

theorem Gam_add₁ : Gam p (a + a') q b r c = Gam p a q b r c + Gam p a' q b r c := by simp only [Gam, dot_add_left, dot_add_right]; ring
theorem Gam_add₂ : Gam p a q (b + b') r c = Gam p a q b r c + Gam p a q b' r c := by simp only [Gam, dot_add_left, dot_add_right]; ring
theorem Gam_add₃ : Gam p a q b r (c + c') = Gam p a q b r c + Gam p a q b r c' := by simp only [Gam, dot_add_left, dot_add_right]; ring
theorem Gam_smul₁ : Gam p (t • a) q b r c = t * Gam p a q b r c := by simp only [Gam, dot_smul_left, dot_smul_right]; ring
theorem Gam_smul₂ : Gam p a q (t • b) r c = t * Gam p a q b r c := by simp only [Gam, dot_smul_left, dot_smul_right]; ring
theorem Gam_smul₃ : Gam p a q b r (t • c) = t * Gam p a q b r c := by simp only [Gam, dot_smul_left, dot_smul_right]; ring

/-- The two files have the same `Γ`, with their arguments in different orders. -/
theorem Gam_same : Gluons.Gam p q r a b c = Gam p a q b r c := rfl

/-- Two lines swapped. -/
theorem Gam_swap : Gam q b p a r c = -Gam p a q b r c := by simp only [Gam, dot]; simp only [Pi.sub_apply]; ring
theorem Gam_swap' : Gam p a r c q b = -Gam p a q b r c := by simp only [Gam, dot]; simp only [Pi.sub_apply]; ring

end Gam

def boseThreeMap (p q r : Vec) : Force →ₗ[ℂ] Force →ₗ[ℂ] Force →ₗ[ℂ] ℂ :=
  Matter.tri (boseThree n p q r)
    (by intros; simp only [boseThree, map_add, Gam_add₁, dot_add_left]; ring) (by intros; simp only [boseThree, map_smul, Gam_smul₁, dot_smul_left, smul_eq_mul]; ring)
    (by intros; simp only [boseThree, map_add, Gam_add₂, dot_add_right]; ring) (by intros; simp only [boseThree, map_smul, Gam_smul₂, dot_smul_right, smul_eq_mul]; ring)
    (by intros; simp only [boseThree, map_add, Gam_add₃]; ring) (by intros; simp only [boseThree, map_smul, Gam_smul₃, smul_eq_mul]; ring)

def gluonThreeMap (p q r : Vec) : Force →ₗ[ℂ] Force →ₗ[ℂ] Force →ₗ[ℂ] ℂ :=
  Matter.tri (gluonThree n p q r)
    (by intros; simp only [gluonThree, Gam_same, map_add, Gam_add₁, mul_add, sum_add_distrib])
    (by intro c x y z; simp only [gluonThree, Gam_same, map_smul, Gam_smul₁, mul_left_comm _ c, ← mul_sum, smul_eq_mul])
    (by intros; simp only [gluonThree, Gam_same, map_add, Gam_add₂, mul_add, sum_add_distrib])
    (by intro c x y z; simp only [gluonThree, Gam_same, map_smul, Gam_smul₂, mul_left_comm _ c, ← mul_sum, smul_eq_mul])
    (by intros; simp only [gluonThree, Gam_same, map_add, Gam_add₃, mul_add, sum_add_distrib])
    (by intro c x y z; simp only [gluonThree, Gam_same, map_smul, Gam_smul₃, mul_left_comm _ c, ← mul_sum, smul_eq_mul])

/-- A form in four places, from its values. -/
def tetra {W : Type*} [AddCommGroup W] [Module ℂ W] (f : W → W → W → W → ℂ) (h1 : ∀ x x' y z u, f (x + x') y z u = f x y z u + f x' y z u) (h1' : ∀ (c : ℂ) x y z u,
    f (c • x) y z u = c • f x y z u)
    (h2 : ∀ x y y' z u, f x (y + y') z u = f x y z u + f x y' z u) (h2' : ∀ (c : ℂ) x y z u, f x (c • y) z u = c • f x y z u)
    (h3 : ∀ x y z z' u, f x y (z + z') u = f x y z u + f x y z' u) (h3' : ∀ (c : ℂ) x y z u, f x y (c • z) u = c • f x y z u)
    (h4 : ∀ x y z u u', f x y z (u + u') = f x y z u + f x y z u') (h4' : ∀ (c : ℂ) x y z u, f x y z (c • u) = c • f x y z u) : W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] ℂ where
  toFun x := Matter.tri (f x) (h2 x) (fun c y z u => h2' c x y z u) (h3 x) (fun c y z u => h3' c x y z u) (h4 x) (fun c y z u => h4' c x y z u)
  map_add' x y := by ext; simp [h1, Matter.tri]
  map_smul' c x := by ext; simp [h1', Matter.tri]

@[simp] theorem tetra_apply {W : Type*} [AddCommGroup W] [Module ℂ W] (f : W → W → W → W → ℂ) (h1 h1' h2 h2' h3 h3' h4 h4') (x y z u : W) :
    tetra f h1 h1' h2 h2' h3 h3' h4 h4' x y z u = f x y z u := rfl
@[simp] theorem tri_apply {W N : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup N] [Module ℂ N] (f : W → W → W → N) (h1 h1' h2 h2' h3 h3') (x y z : W) :
    Matter.tri f h1 h1' h2 h2' h3 h3' x y z = f x y z := rfl

def boseFourMap : Force →ₗ[ℂ] Force →ₗ[ℂ] Force →ₗ[ℂ] Force →ₗ[ℂ] ℂ :=
  tetra (boseFour n)
    (by intros; simp only [boseFour, quad, map_add, dot_add_left]; ring) (by intros; simp only [boseFour, quad, map_smul, dot_smul_left, smul_eq_mul]; ring)
    (by intros; simp only [boseFour, quad, map_add, dot_add_left, dot_add_right]; ring)
    (by intros; simp only [boseFour, quad, map_smul, dot_smul_left, dot_smul_right, smul_eq_mul]; ring)
    (by intros; simp only [boseFour, quad, map_add, dot_add_left, dot_add_right]; ring)
    (by intros; simp only [boseFour, quad, map_smul, dot_smul_left, dot_smul_right, smul_eq_mul]; ring)
    (by intros; simp only [boseFour, quad, map_add, dot_add_right]; ring) (by intros; simp only [boseFour, quad, map_smul, dot_smul_right, smul_eq_mul]; ring)

private theorem sum_four (f g : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, (f a b c d + g a b c d) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d + ∑ a, ∑ b, ∑ c, ∑ d, g a b c d := by
  simp only [sum_add_distrib]
private theorem mul_four (t : ℂ) (f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℂ) : ∑ a, ∑ b, ∑ c, ∑ d, t * f a b c d = t * ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by simp only [mul_sum]
private theorem same_four {f g : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℂ} (h : ∀ a b c d, f a b c d = g a b c d) : ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ b, ∑ c, ∑ d, g a b c d :=
    by simp only [h]

def gluonFourMap : Force →ₗ[ℂ] Force →ₗ[ℂ] Force →ₗ[ℂ] Force →ₗ[ℂ] ℂ :=
  tetra (gluonFour n)
    (by intros; refine (same_four fun a b c d => ?_).trans (sum_four _ _); simp only [map_add, dot_add_left]; ring)
    (by intros; refine (same_four fun a b c d => ?_).trans (mul_four _ _); simp only [map_smul, dot_smul_left]; ring)
    (by intros; refine (same_four fun a b c d => ?_).trans (sum_four _ _); simp only [map_add, dot_add_left, dot_add_right]; ring)
    (by intros; refine (same_four fun a b c d => ?_).trans (mul_four _ _); simp only [map_smul, dot_smul_left, dot_smul_right]; ring)
    (by intros; refine (same_four fun a b c d => ?_).trans (sum_four _ _); simp only [map_add, dot_add_left, dot_add_right]; ring)
    (by intros; refine (same_four fun a b c d => ?_).trans (mul_four _ _); simp only [map_smul, dot_smul_left, dot_smul_right]; ring)
    (by intros; refine (same_four fun a b c d => ?_).trans (sum_four _ _); simp only [map_add, dot_add_right]; ring)
    (by intros; refine (same_four fun a b c d => ?_).trans (mul_four _ _); simp only [map_smul, dot_smul_right]; ring)

section Ways

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

def ways₃Map (T : Vec → Vec → Vec → W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] ℂ) (p q r : Vec) : W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] ℂ :=
  Matter.tri (ways₃ (fun p q r x y z => T p q r x y z) p q r)
    (by intros; simp only [ways₃, map_add, LinearMap.add_apply]; ring) (by intros; simp only [ways₃, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [ways₃, map_add, LinearMap.add_apply]; ring) (by intros; simp only [ways₃, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [ways₃, map_add, LinearMap.add_apply]; ring) (by intros; simp only [ways₃, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

def ways₄Map (T : W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] ℂ) : W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] ℂ :=
  tetra (ways₄ (fun x y z u => T x y z u))
    (by intros; simp only [ways₄, map_add, LinearMap.add_apply]; ring) (by intros; simp only [ways₄, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [ways₄, map_add, LinearMap.add_apply]; ring) (by intros; simp only [ways₄, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [ways₄, map_add, LinearMap.add_apply]; ring) (by intros; simp only [ways₄, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [ways₄, map_add, LinearMap.add_apply]; ring) (by intros; simp only [ways₄, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)

omit [AddCommGroup W] [Module ℂ W] in
theorem ways₃_swap (F : Vec → Vec → Vec → W → W → W → ℂ) (p q r : Vec) (x y z : W) :
    ways₃ F q p r y x z = ways₃ F p q r x y z ∧ ways₃ F p r q x z y = ways₃ F p q r x y z := by constructor <;> simp only [ways₃] <;> ring
omit [AddCommGroup W] [Module ℂ W] in
theorem ways₄_swap (F : W → W → W → W → ℂ) (x y z u : W) :
    ways₄ F y x z u = ways₄ F x y z u ∧ ways₄ F x z y u = ways₄ F x y z u ∧ ways₄ F x y u z = ways₄ F x y z u := by refine ⟨?_, ?_, ?_⟩ <;> simp only [ways₄] <;> ring

end Ways

/-! ### Alike waves can be swapped -/

theorem boseTwo_swap (p : Vec) (x y : Force) : boseTwo n (-p) y x = boseTwo n p x y := by
  simp only [boseTwo, procaOp_neg, dot_neg_left, dot_neg_right, neg_neg, procaOp_turn p _ (wm x) (wp y), procaOp_turn p _ (wp x) (wm y), procaOp_turn p _ (zed x) (zed y),
      dot_smul_right,
    dot_comm (pho y) (pho x)]
  simp only [fun a => dot_comm (glu a y) (glu a x)]
  ring

theorem gluonThree_swap (p q r : Vec) (x y z : Force) : gluonThree n q p r y x z = gluonThree n p q r x y z ∧ gluonThree n p r q x z y = gluonThree n p q r x y z := by
  constructor
  · rw [gluonThree, sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [Gam_same, Gam_swap, Colour.f_swap a b c, Gam_same]; ring
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    rw [Gam_same, Gam_swap', Colour.f_swap' a b c, Gam_same]; ring

theorem gluonFour_swap (x y z u : Force) : gluonFour n y x z u = gluonFour n x y z u ∧ gluonFour n x z y u = gluonFour n x y z u ∧ gluonFour n x y u z = gluonFour n x y z u := by
  have neg : ∀ a b (h : Fin 8 → ℂ), ∑ e, Colour.f b a e * h e = -∑ e, Colour.f a b e * h e := fun a b h => by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun e _ => by rw [Colour.f_swap a b e]; ring
  have neg' : ∀ a b (h : Fin 8 → ℂ), ∑ e, h e * Colour.f b a e = -∑ e, h e * Colour.f a b e := fun a b h => by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun e _ => by rw [Colour.f_swap a b e]; ring
  have comm : ∀ a b c d, ∑ e, Colour.f a b e * Colour.f c d e = ∑ e, Colour.f c d e * Colour.f a b e := fun a b c d => sum_congr rfl fun e _ => mul_comm _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [gluonFour, sum_comm]
    refine same_four fun a b c d => ?_
    rw [neg a b, comm b c a d, comm b d a c, dot_comm (glu b y) (glu a x)]; ring
  · refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [neg' b c, dot_comm (glu c z) (glu b y)]; ring
  · refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [neg' c d, dot_comm (glu d u) (glu c z)]; ring

/-! ### One theory -/

def cubicMap (p q r : Vec) : Force →ₗ[ℂ] Force →ₗ[ℂ] Force →ₗ[ℂ] ℂ := gluonThreeMap n p q r + ways₃Map (boseThreeMap n) p q r
def quarticMap : Force →ₗ[ℂ] Force →ₗ[ℂ] Force →ₗ[ℂ] Force →ₗ[ℂ] ℂ := gluonFourMap n + ways₄Map (boseFourMap n)

theorem cubicMap_apply (p q r : Vec) (x y z : Force) : cubicMap n p q r x y z = gluonThree n p q r x y z + ways₃ (boseThree n) p q r x y z := by
  rw [cubicMap, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply]; exact congrArg₂ (· + ·) (tri_apply _ _ _ _ _ _ _ _ _ _) (tri_apply _ _ _ _ _ _ _ _ _ _)
theorem quarticMap_apply (x y z u : Force) : quarticMap n x y z u = gluonFour n x y z u + ways₄ (boseFour n) x y z u := by
  rw [quarticMap, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply]
  exact congrArg₂ (· + ·) (tetra_apply _ _ _ _ _ _ _ _ _ _ _ _ _) (tetra_apply _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- **The Standard Model** of the lab, as what its Lagrangian says about two, three and four waves. -/
def fields : Matter.Fields Force Stuff Stuff where
  free := freeMap n
  dirac := diracMap n
  meet := meetMap n
  cubic := cubicMap n
  quartic _ _ _ _ := quarticMap n
  free_swap p x y := boseTwo_swap n p x y
  cubic_swap p q r x y z := by rw [cubicMap_apply, cubicMap_apply, (gluonThree_swap n p q r x y z).1, (ways₃_swap (boseThree n) p q r x y z).1]
  cubic_swap' p q r x y z := by rw [cubicMap_apply, cubicMap_apply, (gluonThree_swap n p q r x y z).2, (ways₃_swap (boseThree n) p q r x y z).2]
  quartic_swap _ _ _ _ x y z u := by rw [quarticMap_apply, quarticMap_apply, (gluonFour_swap n x y z u).1, (ways₄_swap (boseFour n) x y z u).1]
  quartic_swap' _ _ _ _ x y z u := by rw [quarticMap_apply, quarticMap_apply, (gluonFour_swap n x y z u).2.1, (ways₄_swap (boseFour n) x y z u).2.1]
  quartic_swap'' _ _ _ _ x y z u := by rw [quarticMap_apply, quarticMap_apply, (gluonFour_swap n x y z u).2.2, (ways₄_swap (boseFour n) x y z u).2.2]

theorem free_eq (p : Vec) (x y : Force) : (fields n).free p x y = boseTwo n p x y := rfl
theorem dirac_eq (p : Vec) (χ ψ : Stuff) : (fields n).dirac p χ ψ = diracTwo n p χ ψ := rfl
theorem meet_eq (b : Force) (χ ψ : Stuff) : (fields n).meet b χ ψ = meetForm n b χ ψ := rfl
theorem cubic_eq (p q r : Vec) (x y z : Force) : (fields n).cubic p q r x y z = gluonThree n p q r x y z + ways₃ (boseThree n) p q r x y z := cubicMap_apply n p q r x y z
theorem quartic_eq (p q r s : Vec) (x y z u : Force) : (fields n).quartic p q r s x y z u = gluonFour n x y z u + ways₄ (boseFour n) x y z u := quarticMap_apply n x y z u

end

end QMKitChecks.StandardFields
