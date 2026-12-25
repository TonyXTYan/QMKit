/-
Bosons and fermions in the diagrams: a Lagrangian with ψ̄ M(boson) ψ gives the lab's sum over diagrams, one sign and ordinary numbers in each.
-/
import QMKitChecks.Signs
import QMKitChecks.Waves

/-!
# Matter in the diagrams

* `Fields`, `theory` : bosons `b` with any vertices of three and four lines among themselves, and fermions that meet them as `ψ̄ M(b) ψ`. All vertices of the lab have one of these forms.
* `Travel`, `lines` : what bosons, columns and rows do between two vertices.
* `inside` : the condition of `Waves.lab_amplitude` holds if each propagator undoes the free part of its particle.
-/

namespace QMKitChecks.Matter

open Finset Partitions Trees Amplitudes Minkowski Waves

noncomputable section

/-- What goes into a Lagrangian with bosons `b` and fermions `ψ` (columns, in `C`) and `ψ̄` (rows, in `R`): a free part for each, vertices of three and four bosons, and `ψ̄ M(b) ψ`. -/
structure Fields (B R C : Type*) [AddCommGroup B] [Module ℂ B] [AddCommGroup R] [Module ℂ R] [AddCommGroup C] [Module ℂ C] where
  free : Vec → B →ₗ[ℂ] B →ₗ[ℂ] ℂ
  dirac : Vec → R →ₗ[ℂ] C →ₗ[ℂ] ℂ
  meet : B →ₗ[ℂ] R →ₗ[ℂ] C →ₗ[ℂ] ℂ
  cubic : Vec → Vec → Vec → B →ₗ[ℂ] B →ₗ[ℂ] B →ₗ[ℂ] ℂ
  quartic : Vec → Vec → Vec → Vec → B →ₗ[ℂ] B →ₗ[ℂ] B →ₗ[ℂ] B →ₗ[ℂ] ℂ
  free_swap : ∀ p x y, free (-p) y x = free p x y
  cubic_swap : ∀ p q r x y z, cubic q p r y x z = cubic p q r x y z
  cubic_swap' : ∀ p q r x y z, cubic p r q x z y = cubic p q r x y z
  quartic_swap : ∀ p q r s x y z u, quartic q p r s y x z u = quartic p q r s x y z u
  quartic_swap' : ∀ p q r s x y z u, quartic p r q s x z y u = quartic p q r s x y z u
  quartic_swap'' : ∀ p q r s x y z u, quartic p q s r x y u z = quartic p q r s x y z u

variable {B R C : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup R] [Module ℂ R] [AddCommGroup C] [Module ℂ C]

/-- A form in three places, from its values. -/
def tri {W N : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup N] [Module ℂ N] (f : W → W → W → N) (h1 : ∀ x x' y z, f (x + x') y z = f x y z + f x' y z) (h1' : ∀ (c : ℂ) x y z, f (c • x) y z = c • f x y z)
    (h2 : ∀ x y y' z, f x (y + y') z = f x y z + f x y' z) (h2' : ∀ (c : ℂ) x y z, f x (c • y) z = c • f x y z)
    (h3 : ∀ x y z z', f x y (z + z') = f x y z + f x y z') (h3' : ∀ (c : ℂ) x y z, f x y (c • z) = c • f x y z) : W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] N where
  toFun x := LinearMap.mk₂ ℂ (f x) (h2 x) (fun c y z => h2' c x y z) (h3 x) (fun c y z => h3' c x y z)
  map_add' x y := by ext; simp [h1]
  map_smul' c x := by ext; simp [h1']

/-- A wave has a part for the bosons, one for rows and one for columns. -/
abbrev Wave (B R C : Type*) := B × R × C

/-- Fermions change their sign. -/
def flip : Wave B R C →ₗ[ℂ] Wave B R C := LinearMap.prodMap .id (LinearMap.prodMap (-.id) (-.id))

@[simp] theorem flip_apply (x : Wave B R C) : flip x = (x.1, -x.2.1, -x.2.2) := rfl

/-- A wave with a sign is a boson's or a fermion's. -/
theorem parts (m : ℕ) (x : Wave B R C) (h : flip x = (-1 : ℂ) ^ m • x) : (Even m ∧ x.2.1 = 0 ∧ x.2.2 = 0) ∨ (Odd m ∧ x.1 = 0) := by
  have half' : x.1 = -x.1 → x.1 = 0 := fun h => by
    have : (2 : ℂ) • x.1 = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
    simpa using this
  have halfR : -x.2.1 = x.2.1 → x.2.1 = 0 := fun h => by
    have : (2 : ℂ) • x.2.1 = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; simp
    simpa using this
  have halfC : -x.2.2 = x.2.2 → x.2.2 = 0 := fun h => by
    have : (2 : ℂ) • x.2.2 = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; simp
    simpa using this
  rcases Nat.even_or_odd m with e | o
  · rw [e.neg_one_pow, one_smul, flip_apply, Prod.ext_iff, Prod.ext_iff] at h
    exact .inl ⟨e, halfR h.2.1, halfC h.2.2⟩
  · rw [o.neg_one_pow, neg_one_smul, flip_apply, Prod.ext_iff] at h
    exact .inr ⟨o, half' h.1⟩

variable (M : Fields B R C)

/-- `ψ̄ M(b) ψ` for three waves in any places, with the signs of anticommuting fields. -/
def meets : Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] ℂ :=
  tri (fun x y z => M.meet x.1 y.2.1 z.2.2 - M.meet x.1 z.2.1 y.2.2 + M.meet y.1 x.2.1 z.2.2 - M.meet y.1 z.2.1 x.2.2 + M.meet z.1 x.2.1 y.2.2 - M.meet z.1 y.2.1 x.2.2)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

/-- Vertices of bosons alone. -/
def bosons₃ (p q r : Vec) : Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] ℂ :=
  tri (fun x y z => M.cubic p q r x.1 y.1 z.1) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

def bosons₄ (p q r s : Vec) : Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] ℂ where
  toFun x := tri (fun y z u => M.quartic p q r s x.1 y.1 z.1 u.1) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  map_add' x y := by ext <;> simp [tri]
  map_smul' c x := by ext <;> simp [tri]

@[simp] theorem meets_apply (x y z : Wave B R C) : meets M x y z = M.meet x.1 y.2.1 z.2.2 - M.meet x.1 z.2.1 y.2.2 + M.meet y.1 x.2.1 z.2.2 - M.meet y.1 z.2.1 x.2.2
    + M.meet z.1 x.2.1 y.2.2 - M.meet z.1 y.2.1 x.2.2 := rfl
@[simp] theorem bosons₃_apply (p q r : Vec) (x y z : Wave B R C) : bosons₃ M p q r x y z = M.cubic p q r x.1 y.1 z.1 := rfl
@[simp] theorem bosons₄_apply (p q r s : Vec) (x y z u : Wave B R C) : bosons₄ M p q r s x y z u = M.quartic p q r s x.1 y.1 z.1 u.1 := rfl

/-- The free part: `ψ̄ (p̸ − m) ψ` with `p` the momentum of the column. -/
def freely (p : Vec) : Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => M.free p x.1 y.1 + M.dirac p x.2.1 y.2.2 - M.dirac (-p) y.2.1 x.2.2) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

@[simp] theorem freely_apply (p : Vec) (x y : Wave B R C) : freely M p x y = M.free p x.1 y.1 + M.dirac p x.2.1 y.2.2 - M.dirac (-p) y.2.1 x.2.2 := rfl

/-- Bosons and fermions as one theory of waves. -/
def theory : Theory (Wave B R C) where
  flip := flip
  K := freely M
  cubic p q r := bosons₃ M p q r + meets M
  quartic := bosons₄ M
  K_swap m n p x y hx hy := by
    rcases parts m x hx with ⟨e, h1, h2⟩ | ⟨o, h1⟩ <;> rcases parts n y hy with ⟨e', h3, h4⟩ | ⟨o', h3⟩
    · rw [(e.mul_right n).neg_one_pow]; simp [h1, h2, h3, h4, M.free_swap]
    · rw [(e.mul_right n).neg_one_pow]; simp [h1, h2, h3]
    · rw [(e'.mul_left m).neg_one_pow]; simp [h1, h3, h4]
    · rw [(o.mul o').neg_one_pow]; simp [h1, h3]
  cubic_swap m n p q r x y z hx hy := by
    rcases parts m x hx with ⟨e, h1, h2⟩ | ⟨o, h1⟩ <;> rcases parts n y hy with ⟨e', h3, h4⟩ | ⟨o', h3⟩
    · rw [(e.mul_right n).neg_one_pow]; simp [h1, h2, h3, h4, M.cubic_swap p q r]
    · rw [(e.mul_right n).neg_one_pow]; simp [h1, h2, h3]
    · rw [(e'.mul_left m).neg_one_pow]; simp [h1, h3, h4]
    · rw [(o.mul o').neg_one_pow]; simp [h1, h3]
  cubic_swap' m n p q r x y z hy hz := by
    rcases parts m y hy with ⟨e, h1, h2⟩ | ⟨o, h1⟩ <;> rcases parts n z hz with ⟨e', h3, h4⟩ | ⟨o', h3⟩
    · rw [(e.mul_right n).neg_one_pow]; simp [h1, h2, h3, h4, M.cubic_swap' p q r]
    · rw [(e.mul_right n).neg_one_pow]; simp [h1, h2, h3]
    · rw [(e'.mul_left m).neg_one_pow]; simp [h1, h3, h4]
    · rw [(o.mul o').neg_one_pow]; simp [h1, h3]
  quartic_swap m n p q r s x y z u hx hy := by
    rcases parts m x hx with ⟨e, h1, h2⟩ | ⟨o, h1⟩ <;> rcases parts n y hy with ⟨e', h3, h4⟩ | ⟨o', h3⟩
    · rw [(e.mul_right n).neg_one_pow]; simp [M.quartic_swap p q r s]
    all_goals simp [h1, h3]
  quartic_swap' m n p q r s x y z u hx hy := by
    rcases parts m y hx with ⟨e, h1, h2⟩ | ⟨o, h1⟩ <;> rcases parts n z hy with ⟨e', h3, h4⟩ | ⟨o', h3⟩
    · rw [(e.mul_right n).neg_one_pow]; simp [M.quartic_swap' p q r s]
    all_goals simp [h1, h3]
  quartic_swap'' m n p q r s x y z u hx hy := by
    rcases parts m z hx with ⟨e, h1, h2⟩ | ⟨o, h1⟩ <;> rcases parts n u hy with ⟨e', h3, h4⟩ | ⟨o', h3⟩
    · rw [(e.mul_right n).neg_one_pow]; simp [M.quartic_swap'' p q r s]
    all_goals simp [h1, h3]
  cubic_flip p q r x y z := by simp
  quartic_flip p q r s x y z u := by simp
  flip_flip x := by simp

variable (Kinds : Type*) [Fintype Kinds]

/-- What goes on between two vertices: a propagator for bosons, for columns and for rows, from what a vertex says about the wave that leaves, and the kinds of particles. -/
structure Travel (B R C : Type*) [AddCommGroup B] [Module ℂ B] [AddCommGroup R] [Module ℂ R] [AddCommGroup C] [Module ℂ C] where
  boson : Vec → Module.Dual ℂ B →ₗ[ℂ] B
  column : Vec → Module.Dual ℂ R →ₗ[ℂ] C
  row : Vec → Module.Dual ℂ C →ₗ[ℂ] R
  onlyB : Kinds → B →ₗ[ℂ] B
  onlyR : Kinds → R →ₗ[ℂ] R
  onlyC : Kinds → C →ₗ[ℂ] C
  allB : ∀ x, ∑ k, onlyB k x = x
  allR : ∀ x, ∑ k, onlyR k x = x
  allC : ∀ x, ∑ k, onlyC k x = x

variable {Kinds} (G : Travel Kinds B R C)

/-- The propagator, from a source to a wave. A source for `ψ̄` makes a column, and one for `ψ` a row. -/
def travel (p : Vec) : Module.Dual ℂ (Wave B R C) →ₗ[ℂ] Wave B R C where
  toFun j := (G.boson p (j ∘ₗ .inl ℂ _ _), G.row p (j ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _), G.column p (j ∘ₗ .inr ℂ _ _ ∘ₗ .inl ℂ _ _))
  map_add' i j := by simp [LinearMap.add_comp]
  map_smul' c j := by simp [LinearMap.smul_comp]

def only (k : Kinds) : Wave B R C →ₗ[ℂ] Wave B R C := (G.onlyB k).prodMap ((G.onlyR k).prodMap (G.onlyC k))

@[simp] theorem only_apply (k : Kinds) (x : Wave B R C) : only G k x = (G.onlyB k x.1, G.onlyR k x.2.1, G.onlyC k x.2.2) := rfl

def lines : Lines (theory M) Kinds where
  D := travel G
  D_flip p j := by
    have h1 : (j ∘ₗ flip) ∘ₗ LinearMap.inl ℂ B (R × C) = j ∘ₗ .inl ℂ _ _ := by ext x; simp [show ((0 : R × C)) = (0, 0) from rfl]
    have h2 : (j ∘ₗ flip) ∘ₗ LinearMap.inr ℂ B (R × C) ∘ₗ .inr ℂ _ _ = -(j ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _) := by
      ext x; simp only [LinearMap.comp_apply, LinearMap.neg_apply, ← map_neg]; simp
    have h3 : (j ∘ₗ flip) ∘ₗ LinearMap.inr ℂ B (R × C) ∘ₗ .inl ℂ _ _ = -(j ∘ₗ .inr ℂ _ _ ∘ₗ .inl ℂ _ _) := by
      ext x; simp only [LinearMap.comp_apply, LinearMap.neg_apply, ← map_neg]; simp
    change flip (travel G p j) = travel G p (j ∘ₗ flip)
    simp only [travel, LinearMap.coe_mk, AddHom.coe_mk, flip_apply, h1, h2, h3, map_neg]
  P := only G
  P_flip k x := by change flip (only G k x) = only G k (flip x); simp
  P_all x := by simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, G.allB, G.allR, G.allC]

/-- Each propagator undoes the free part of its particle at the momentum `p`. For a row the momentum runs against the arrow. -/
structure Undone (p : Vec) : Prop where
  boson : ∀ j x, M.free p x (G.boson p j) = -j x
  column : ∀ j r, M.dirac p r (G.column p j) = -j r
  row : ∀ j c, M.dirac (-p) (G.row p j) c = j c

/-- Where that holds for all lines inside, the diagrams solve the field equations. -/
theorem inside {ι : Type*} [LinearOrder ι] {p : ι → Vec} {N : Finset ι} (h : ∀ S ⊆ N, 2 ≤ S.card → 2 ≤ (N \ S).card → Undone M G (∑ i ∈ S, p i)) : Inside (lines M G) p N := by
  intro S hS c c' j χ
  have u := h S hS c c'
  change freely M _ χ (travel G _ j) = _
  simp only [freely_apply, travel, LinearMap.coe_mk, AddHom.coe_mk, u.boson, u.column, u.row, LinearMap.comp_apply]
  have e : χ = LinearMap.inl ℂ B (R × C) χ.1 + (LinearMap.inr ℂ B (R × C) (LinearMap.inl ℂ R C χ.2.1) + LinearMap.inr ℂ B (R × C) (LinearMap.inr ℂ R C χ.2.2)) := by simp
  have e' := congrArg j e
  rw [map_add, map_add] at e'
  rw [e']
  ring

end

end QMKitChecks.Matter
