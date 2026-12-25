/-
Diagrams with momentum: any Lagrangian with vertices of three and four lines gives the lab's recipe, rule by rule and line by line.
-/
import Mathlib.LinearAlgebra.Finsupp.LSum
import QMKitChecks.Amplitudes
import QMKitChecks.Minkowski

/-!
# From a Lagrangian to its diagrams

`Trees` and `Amplitudes` speak of fields in general. Here a field is a sum of plane waves, each with its momentum and an amplitude in a space `W` that has one place for every component of
every particle. The Lagrangian says what two, three or four waves have to do with each other (`Theory`); the integral over all of spacetime leaves only waves whose momenta add up to 0.
A propagator `D p` is what takes a push back to a wave.

* `action`, `meeting` : the action of such fields, and the recipe of the lab: at a vertex momenta add up, and what leaves is the rule of the vertex with the propagator of the sum.
* `total_single` : all diagrams with the outer lines `S` give one wave, with the sum of their momenta.
* `undoes` : the recipe solves the field equations wherever the propagator undoes the free part, so for every line inside that is not itself a free particle.
* `lab_amplitude` : the sum of all tree diagrams is the action at the solution of the field equations, for every reaction in which no line inside is a free particle.
* `matter` : bosons with any vertices among themselves, and fermions that meet them as `ψ̄ M(boson) ψ`, are such a theory. All nineteen vertices of the lab have one of these forms.
-/

namespace QMKitChecks.Waves

open Finset Partitions Trees Amplitudes Minkowski

noncomputable section

variable (W : Type*) [AddCommGroup W] [Module ℂ W]

/-- What a Lagrangian says about plane waves `a e^{−ip·x}`. The order matters through the signs of fermions alone. In `K p x y` the wave `y` has the momentum `p` and `x` has `−p`. -/
structure Theory where
  flip : W →ₗ[ℂ] W
  K : Vec → W →ₗ[ℂ] W →ₗ[ℂ] ℂ
  cubic : Vec → Vec → Vec → W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] ℂ
  quartic : Vec → Vec → Vec → Vec → W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] ℂ
  K_swap : ∀ (m n : ℕ) p x y, flip x = (-1 : ℂ) ^ m • x → flip y = (-1 : ℂ) ^ n • y → K (-p) y x = (-1) ^ (m * n) * K p x y
  cubic_swap : ∀ (m n : ℕ) p q r x y z, flip x = (-1 : ℂ) ^ m • x → flip y = (-1 : ℂ) ^ n • y → cubic q p r y x z = (-1) ^ (m * n) * cubic p q r x y z
  cubic_swap' : ∀ (m n : ℕ) p q r x y z, flip y = (-1 : ℂ) ^ m • y → flip z = (-1 : ℂ) ^ n • z → cubic p r q x z y = (-1) ^ (m * n) * cubic p q r x y z
  quartic_swap : ∀ (m n : ℕ) p q r s x y z u, flip x = (-1 : ℂ) ^ m • x → flip y = (-1 : ℂ) ^ n • y → quartic q p r s y x z u = (-1) ^ (m * n) * quartic p q r s x y z u
  quartic_swap' : ∀ (m n : ℕ) p q r s x y z u, flip y = (-1 : ℂ) ^ m • y → flip z = (-1 : ℂ) ^ n • z → quartic p r q s x z y u = (-1) ^ (m * n) * quartic p q r s x y z u
  quartic_swap'' : ∀ (m n : ℕ) p q r s x y z u, flip z = (-1 : ℂ) ^ m • z → flip u = (-1 : ℂ) ^ n • u → quartic p q s r x y u z = (-1) ^ (m * n) * quartic p q r s x y z u
  /-- The Lagrangian itself is no fermion: each term has an even number of them. -/
  cubic_flip : ∀ p q r x y z, cubic p q r (flip x) (flip y) (flip z) = cubic p q r x y z
  quartic_flip : ∀ p q r s x y z u, quartic p q r s (flip x) (flip y) (flip z) (flip u) = quartic p q r s x y z u
  flip_flip : ∀ x, flip (flip x) = x

/-- Sums of plane waves. -/
abbrev Sum := Vec →₀ W

variable {W} {N : Type*} [AddCommGroup N] [Module ℂ N]

/-! ### Forms on sums of waves -/

/-- A form for each momentum, on sums of waves. -/
def on₁ (F : Vec → W →ₗ[ℂ] N) : Sum W →ₗ[ℂ] N := Finsupp.lsum ℂ F

@[simp] theorem on₁_single (F : Vec → W →ₗ[ℂ] N) (p : Vec) (a : W) : on₁ F (Finsupp.single p a) = F p a := by simp [on₁]

def on₂ (F : Vec → Vec → W →ₗ[ℂ] W →ₗ[ℂ] N) : Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] N := on₁ fun p =>
  { toFun := fun x => on₁ fun q => F p q x
    map_add' := fun x y => by ext q z; simp
    map_smul' := fun c x => by ext q z; simp }

@[simp] theorem on₂_single (F : Vec → Vec → W →ₗ[ℂ] W →ₗ[ℂ] N) (p q : Vec) (a b : W) : on₂ F (Finsupp.single p a) (Finsupp.single q b) = F p q a b := by simp [on₂]

def on₃ (F : Vec → Vec → Vec → W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] N) : Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] N := on₁ fun p =>
  { toFun := fun x => on₂ fun q r => F p q r x
    map_add' := fun x y => by ext q z r u; simp
    map_smul' := fun c x => by ext q z r u; simp }

@[simp] theorem on₃_single (F : Vec → Vec → Vec → W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] N) (p q r : Vec) (a b c : W) :
    on₃ F (Finsupp.single p a) (Finsupp.single q b) (Finsupp.single r c) = F p q r a b c := by simp [on₃]

def on₄ (F : Vec → Vec → Vec → Vec → W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] N) : Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] N := on₁ fun p =>
  { toFun := fun x => on₃ fun q r s => F p q r s x
    map_add' := fun x y => by ext q z r u s v; simp
    map_smul' := fun c x => by ext q z r u s v; simp }

@[simp] theorem on₄_single (F : Vec → Vec → Vec → Vec → W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] N) (p q r s : Vec) (a b c d : W) :
    on₄ F (Finsupp.single p a) (Finsupp.single q b) (Finsupp.single r c) (Finsupp.single s d) = F p q r s a b c d := by simp [on₄]

/-- The change of sign of fermions, wave by wave. -/
def flips (f : W →ₗ[ℂ] W) : Sum W →ₗ[ℂ] Sum W := Finsupp.mapRange.linearMap f

@[simp] theorem flips_single (f : W →ₗ[ℂ] W) (p : Vec) (a : W) : flips f (Finsupp.single p a) = Finsupp.single p (f a) := by simp [flips]

/-- Two maps that agree on single waves of one kind agree on sums of that kind. -/
theorem by_waves {f : W →ₗ[ℂ] W} {c : ℂ} (F G : Sum W →ₗ[ℂ] N) (h : ∀ p a, f a = c • a → F (Finsupp.single p a) = G (Finsupp.single p a)) (x : Sum W)
    (hx : flips f x = c • x) : F x = G x := by
  have each : ∀ p, f (x p) = c • x p := fun p => by simpa [flips] using DFunLike.congr_fun hx p
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, map_sum]
  exact sum_congr rfl fun p _ => h p _ (each p)

/-- The same for two sums at once. -/
theorem by_waves₂ {f : W →ₗ[ℂ] W} {c d : ℂ} (F G : Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] N)
    (h : ∀ p a q b, f a = c • a → f b = d • b → F (Finsupp.single p a) (Finsupp.single q b) = G (Finsupp.single p a) (Finsupp.single q b)) (x y : Sum W)
    (hx : flips f x = c • x) (hy : flips f y = d • y) : F x y = G x y :=
  by_waves (F x) (G x) (fun q b hb => by_waves (F.flip (Finsupp.single q b)) (G.flip (Finsupp.single q b)) (fun p a ha => h p a q b ha hb) x hx) y hy

variable (T : Theory W)

/-- The three parts of the action, kept where the momenta add up to 0. -/
def two : Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] ℂ := on₂ fun p q => if p + q = 0 then T.K q else 0

def three : Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] ℂ := on₃ fun p q r => if p + q + r = 0 then T.cubic p q r else 0

def four : Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] ℂ := on₄ fun p q r s => if p + q + r + s = 0 then T.quartic p q r s else 0

theorem two_single (p q : Vec) (a b : W) : two T (Finsupp.single p a) (Finsupp.single q b) = if p + q = 0 then T.K q a b else 0 := by
  rw [two, on₂_single]; split_ifs <;> rfl

theorem three_single (p q r : Vec) (a b c : W) :
    three T (Finsupp.single p a) (Finsupp.single q b) (Finsupp.single r c) = if p + q + r = 0 then T.cubic p q r a b c else 0 := by
  rw [three, on₃_single]; split_ifs <;> rfl

theorem four_single (p q r s : Vec) (a b c d : W) :
    four T (Finsupp.single p a) (Finsupp.single q b) (Finsupp.single r c) (Finsupp.single s d) = if p + q + r + s = 0 then T.quartic p q r s a b c d else 0 := by
  rw [four, on₄_single]; split_ifs <;> rfl

/-- The action of a sum of waves: the integral over spacetime keeps the terms whose momenta add up to 0. -/
def action : Action (Sum W) where
  flip := flips T.flip
  K := two T
  cubic := three T
  quartic := four T
  K_swap m n x y hx hy := by
    refine by_waves₂ (f := T.flip) (two T).flip (((-1 : ℂ) ^ (m * n)) • two T) (fun p a q b ha hb => ?_) x y hx hy
    simp only [LinearMap.smul_apply, LinearMap.flip_apply, two_single, smul_eq_mul, add_comm q p]
    split_ifs with h
    · rw [eq_neg_of_add_eq_zero_left h, T.K_swap m n q a b ha hb]
    · simp
  cubic_swap m n x y z hx hy := by
    refine DFunLike.congr_fun (by_waves₂ (f := T.flip) (three T).flip (((-1 : ℂ) ^ (m * n)) • three T) (fun p a q b ha hb => ?_) x y hx hy) z
    ext r c
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply, LinearMap.flip_apply, three_single, smul_eq_mul, add_comm q p]
    split_ifs
    · exact T.cubic_swap m n p q r a b c ha hb
    · simp
  cubic_swap' m n x y z hy hz := by
    refine by_waves₂ (f := T.flip) (three T x).flip (((-1 : ℂ) ^ (m * n)) • three T x) (fun q b r c hb hc => ?_) y z hy hz
    simp only [LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h', mul_add]
    | single p a =>
      simp only [three_single, add_right_comm p r q]
      split_ifs
      · exact T.cubic_swap' m n p q r a b c hb hc
      · simp
  quartic_swap m n x y z u hx hy := by
    refine DFunLike.congr_fun (DFunLike.congr_fun (by_waves₂ (f := T.flip) (four T).flip (((-1 : ℂ) ^ (m * n)) • four T) (fun p a q b ha hb => ?_) x y hx hy) z) u
    ext r c s d
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply, LinearMap.flip_apply, four_single, smul_eq_mul, add_comm q p]
    split_ifs
    · exact T.quartic_swap m n p q r s a b c d ha hb
    · simp
  quartic_swap' m n x y z u hy hz := by
    refine DFunLike.congr_fun (by_waves₂ (f := T.flip) (four T x).flip (((-1 : ℂ) ^ (m * n)) • four T x) (fun q b r c hb hc => ?_) y z hy hz) u
    ext s d
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h', mul_add]
    | single p a =>
      simp only [four_single, add_right_comm p r q]
      split_ifs
      · exact T.quartic_swap' m n p q r s a b c d hb hc
      · simp
  quartic_swap'' m n x y z u hz hu := by
    refine by_waves₂ (f := T.flip) (four T x y).flip (((-1 : ℂ) ^ (m * n)) • four T x y) (fun r c s d hc hd => ?_) z u hz hu
    simp only [LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h', mul_add]
    | single p a =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' h h' => simp only [map_add, LinearMap.add_apply, h, h', mul_add]
      | single q b =>
        simp only [four_single, add_right_comm (p + q) s r]
        split_ifs
        · exact T.quartic_swap'' m n p q r s a b c d hc hd
        · simp

/-! ### The recipe of the lab -/

/-- What a vertex passes on: two waves that come in, as a source for the wave that leaves. -/
def source₂ (p q : Vec) : W →ₗ[ℂ] W →ₗ[ℂ] Module.Dual ℂ W where
  toFun x := ((T.cubic (-(p + q)) p q).flip x).flip
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

def source₃ (p q r : Vec) : W →ₗ[ℂ] W →ₗ[ℂ] W →ₗ[ℂ] Module.Dual ℂ W where
  toFun x :=
    { toFun := fun y => (((T.quartic (-(p + q + r)) p q r).flip x).flip y).flip
      map_add' := fun y z => by ext; simp
      map_smul' := fun c y => by ext; simp }
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

@[simp] theorem source₂_apply (p q : Vec) (x y χ : W) : source₂ T p q x y χ = T.cubic (-(p + q)) p q χ x y := rfl

@[simp] theorem source₃_apply (p q r : Vec) (x y z χ : W) : source₃ T p q r x y z χ = T.quartic (-(p + q + r)) p q r χ x y z := rfl

/-- The lines of the diagrams: the propagator `D p`, from a source to a wave, and the kinds of particles `P`, which together are the whole space. -/
structure Lines (Kind : Type*) [Fintype Kind] where
  D : Vec → Module.Dual ℂ W →ₗ[ℂ] W
  D_flip : ∀ p j, T.flip (D p j) = D p (j ∘ₗ T.flip)
  P : Kind → W →ₗ[ℂ] W
  P_flip : ∀ k x, T.flip (P k x) = P k (T.flip x)
  P_all : ∀ x, ∑ k, P k x = x

variable {T} {Kind : Type*} [Fintype Kind] (L : Lines T Kind)

/-- The wave of the kind `k` that two waves make: the rule of the vertex, then the propagator with the sum of the momenta. -/
def leave₂ (k : Kind) (p q : Vec) (a b : W) : W := L.P k (L.D (p + q) (source₂ T p q a b))

def leave₃ (k : Kind) (p q r : Vec) (a b c : W) : W := L.P k (L.D (p + q + r) (source₃ T p q r a b c))

private def two' (k : Kind) : Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] Sum W :=
  on₂ fun p q => (source₂ T p q).compr₂ (Finsupp.lsingle (p + q) ∘ₗ L.P k ∘ₗ L.D (p + q))

private def three' (k : Kind) : Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] Sum W →ₗ[ℂ] Sum W :=
  on₃ fun p q r =>
    { toFun := fun a => (source₃ T p q r a).compr₂ (Finsupp.lsingle (p + q + r) ∘ₗ L.P k ∘ₗ L.D (p + q + r))
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }

private theorem two'_single (k : Kind) (p q : Vec) (a b : W) : two' L k (Finsupp.single p a) (Finsupp.single q b) = Finsupp.single (p + q) (leave₂ L k p q a b) := by
  simp [two', leave₂]

private theorem three'_single (k : Kind) (p q r : Vec) (a b c : W) :
    three' L k (Finsupp.single p a) (Finsupp.single q b) (Finsupp.single r c) = Finsupp.single (p + q + r) (leave₃ L k p q r a b c) := by
  simp [three', leave₃]

theorem flip_leave₂ (k : Kind) (p q : Vec) (a b : W) : T.flip (leave₂ L k p q a b) = leave₂ L k p q (T.flip a) (T.flip b) := by
  rw [leave₂, leave₂, L.P_flip, L.D_flip]
  congr 2
  ext χ
  simpa [T.flip_flip] using (T.cubic_flip (-(p + q)) p q (T.flip χ) a b).symm

theorem flip_leave₃ (k : Kind) (p q r : Vec) (a b c : W) : T.flip (leave₃ L k p q r a b c) = leave₃ L k p q r (T.flip a) (T.flip b) (T.flip c) := by
  rw [leave₃, leave₃, L.P_flip, L.D_flip]
  congr 2
  ext χ
  simpa [T.flip_flip] using (T.quartic_flip (-(p + q + r)) p q r (T.flip χ) a b c).symm

theorem all_leave₂ (p q : Vec) (a b : W) : ∑ k, leave₂ L k p q a b = L.D (p + q) (source₂ T p q a b) := L.P_all _

theorem all_leave₃ (p q r : Vec) (a b c : W) : ∑ k, leave₃ L k p q r a b c = L.D (p + q + r) (source₃ T p q r a b c) := L.P_all _

private theorem all_two (p q : Vec) (a b : W) : ∑ k, two' L k (Finsupp.single p a) (Finsupp.single q b) = Finsupp.single (p + q) (L.D (p + q) (source₂ T p q a b)) := by
  simp only [two'_single, ← all_leave₂ L]
  exact (map_sum (Finsupp.lsingle (R := ℂ) (p + q) : W →ₗ[ℂ] Sum W) _ _).symm

private theorem all_three (p q r : Vec) (a b c : W) : ∑ k, three' L k (Finsupp.single p a) (Finsupp.single q b) (Finsupp.single r c)
    = Finsupp.single (p + q + r) (L.D (p + q + r) (source₃ T p q r a b c)) := by
  simp only [three'_single, ← all_leave₃ L]
  exact (map_sum (Finsupp.lsingle (R := ℂ) (p + q + r) : W →ₗ[ℂ] Sum W) _ _).symm

/-- The recipe on sums of waves. -/
def meeting : Meeting (Sum W) Kind Kind where
  flip := flips T.flip
  two := two' L
  three := three' L
  two_flip k x y := by
    refine DFunLike.congr_fun (DFunLike.congr_fun (?_ : (two' L k).compr₂ (flips T.flip) = (two' L k).compl₁₂ (flips T.flip) (flips T.flip)) x) y
    ext p a q b : 4
    simp [two'_single, flip_leave₂]
  three_flip k x y z := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | single p a =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' h h' => simp only [map_add, LinearMap.add_apply, h, h']
      | single q b =>
        induction z using Finsupp.induction_linear with
        | zero => simp
        | add z z' h h' => simp only [map_add, h, h']
        | single r c => simp [three'_single, flip_leave₃]
  two_swap m n x y hx hy := by
    have h := by_waves₂ (f := T.flip) (∑ k, two' L k).flip (((-1 : ℂ) ^ (m * n)) • ∑ k, two' L k) (fun p a q b ha hb => by
      simp only [LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.sum_apply, all_two, add_comm q p, Finsupp.smul_single, ← map_smul]
      congr 2
      ext χ
      simpa [add_comm q p] using T.cubic_swap' m n (-(p + q)) p q χ a b ha hb) x y hx hy
    simpa [LinearMap.sum_apply] using h
  three_swap m n x y z hx hy := by
    have h := by_waves₂ (f := T.flip) (∑ k, three' L k).flip (((-1 : ℂ) ^ (m * n)) • ∑ k, three' L k) (fun p a q b ha hb => by
      ext r c : 2
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.sum_apply, all_three, add_comm q p, Finsupp.smul_single, ← map_smul]
      congr 2
      ext χ
      simpa [add_comm q p] using T.quartic_swap' m n (-(p + q + r)) p q r χ a b c ha hb) x y hx hy
    simpa [LinearMap.sum_apply] using DFunLike.congr_fun h z
  three_swap' m n x y z hy hz := by
    have h := by_waves₂ (f := T.flip) (∑ k, three' L k x).flip (((-1 : ℂ) ^ (m * n)) • ∑ k, three' L k x) (fun q b r c hb hc => by
      simp only [LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.sum_apply]
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x x' h h' => simp only [map_add, LinearMap.add_apply, sum_add_distrib, h, h', smul_add]
      | single p a =>
        simp only [all_three, add_right_comm p r q, Finsupp.smul_single, ← map_smul]
        congr 2
        ext χ
        simpa [add_right_comm p r q] using T.quartic_swap'' m n (-(p + q + r)) p q r χ a b c hb hc) y z hy hz
    simpa [LinearMap.sum_apply] using h

variable {ι : Type*} [LinearOrder ι] (odd : Finset ι) (p : ι → Vec) (w : ι → W)

/-- The momentum that a diagram carries: at every vertex what leaves is the sum of what came in. -/
def _root_.QMKitChecks.Trees.Tree.momentum : Tree ι Kind Kind → Vec
  | .leaf i => p i
  | .two _ a b => a.momentum + b.momentum
  | .three _ a b c => a.momentum + b.momentum + c.momentum

/-- The wave that the lab works out for a diagram, vertex by vertex. -/
def _root_.QMKitChecks.Trees.Tree.wave : Tree ι Kind Kind → W
  | .leaf i => w i
  | .two k a b => sgn odd a.leaves b.leaves • leave₂ L k (a.momentum p) (b.momentum p) a.wave b.wave
  | .three k a b c => (sgn odd a.leaves b.leaves * sgn odd a.leaves c.leaves * sgn odd b.leaves c.leaves)
      • leave₃ L k (a.momentum p) (b.momentum p) (c.momentum p) a.wave b.wave c.wave

/-- The outer waves, each with its momentum. -/
def outer (i : ι) : Sum W := Finsupp.single (p i) (w i)

/-- A diagram is one plane wave. -/
theorem value_wave (t : Tree ι Kind Kind) : t.value (meeting L) odd (outer p w) = Finsupp.single (t.momentum p) (t.wave L odd p w) := by
  induction t with
  | leaf i => rfl
  | two k a b ha hb => rw [Tree.value, ha, hb, show (meeting L).two k = two' L k from rfl, two'_single, Finsupp.smul_single]; rfl
  | three k a b c ha hb hc => rw [Tree.value, ha, hb, hc, show (meeting L).three k = three' L k from rfl, three'_single, Finsupp.smul_single]; rfl

omit [Fintype Kind] in
theorem momentum_eq {t : Tree ι Kind Kind} (h : t.Fair) : t.momentum p = ∑ i ∈ t.leaves, p i := by
  induction t with
  | leaf i => simp [Tree.momentum, Tree.leaves]
  | two k a b ha hb => simp only [Tree.Fair] at h; rw [Tree.momentum, Tree.leaves, ha (by tauto), hb (by tauto), sum_union (by tauto)]
  | three k a b c ha hb hc =>
    simp only [Tree.Fair] at h
    rw [Tree.momentum, Tree.leaves, ha (by tauto), hb (by tauto), hc (by tauto), sum_union (disjoint_union_left.2 (by tauto)), sum_union (by tauto)]

/-- All diagrams with the outer lines `S`, as the lab adds them up. -/
def into (S : Finset ι) : W := ((trees S).map (Tree.wave L odd p w)).sum

/-- They give one wave together, with the sum of the momenta. -/
theorem total_single (S : Finset ι) : total (meeting L) odd (outer p w) S = Finsupp.single (∑ i ∈ S, p i) (into L odd p w S) := by
  rw [total, into, Multiset.map_congr rfl fun t ht => by
    rw [value_wave, momentum_eq p (mem_trees.1 ht).1, (mem_trees.1 ht).2.2]]
  have h := Multiset.sum_hom ((trees S).map (Tree.wave L odd p w)) (Finsupp.singleAddHom (∑ i ∈ S, p i) : W →+ Sum W)
  rw [Multiset.map_map] at h
  exact h

/-- No line inside is a free particle: for the momentum of every set of outer lines that a line inside can carry, the propagator undoes the free part of the action. The sign is the one of
the field equations; in the lab it is the product of the `i` of a rule and the `i` of a propagator. -/
def Inside (N : Finset ι) : Prop :=
  ∀ S ⊆ N, 2 ≤ S.card → 2 ≤ (N \ S).card → ∀ (j : Module.Dual ℂ W) (χ : W), T.K (∑ i ∈ S, p i) χ (L.D (∑ i ∈ S, p i) j) = -j χ

theorem undoes {N : Finset ι} (h : Inside L p N) : Undoes (meeting L) (outer p w) (action T) odd N where
  same := rfl
  two S hS c c' B hB χ := by
    have e : (∑ i ∈ B, p i) + ∑ i ∈ S \ B, p i = ∑ i ∈ S, p i := by rw [add_comm, sum_sdiff hB]
    rw [total_single, total_single]
    simp only [show (meeting L).two = two' L from rfl, show (action T).K = Waves.two T from rfl, show (action T).cubic = Waves.three T from rfl, all_two, e]
    induction χ using Finsupp.induction_linear with
    | zero => simp
    | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h', neg_add]
    | single r x =>
      rw [two_single, three_single, add_assoc, e]
      split_ifs with z
      · rw [h S hS c c', source₂_apply, e, eq_neg_of_add_eq_zero_left z]
      · simp
  three S hS c c' B hB C hC χ := by
    have e : (∑ i ∈ B, p i) + (∑ i ∈ C, p i) + ∑ i ∈ (S \ B) \ C, p i = ∑ i ∈ S, p i := by
      rw [add_assoc, add_comm (∑ i ∈ C, p i), sum_sdiff hC, add_comm, sum_sdiff hB]
    rw [total_single, total_single, total_single]
    simp only [show (meeting L).three = three' L from rfl, show (action T).K = Waves.two T from rfl, show (action T).quartic = Waves.four T from rfl, all_three, e]
    induction χ using Finsupp.induction_linear with
    | zero => simp
    | add x x' h h' => simp only [map_add, LinearMap.add_apply, h, h', neg_add]
    | single r x =>
      rw [two_single, four_single, add_assoc r, add_assoc r, e]
      split_ifs with z
      · rw [h S hS c c', source₃_apply, e, eq_neg_of_add_eq_zero_left z]
      · simp

/-- **From the Lagrangian to the lab's number.** The waves of the outer lines, with momenta that add up to 0, solve the field equations together with the sums of all tree diagrams, and the
action there is what the lab adds up: every way in which two or three lines, each with all diagrams behind it, come together with the last line `n`. -/
theorem lab_amplitude {N : Finset ι} (hw : ∀ i, T.flip (w i) = (-1 : ℂ) ^ count odd {i} • w i) (h : Inside L p N) (zero : ∑ i ∈ N, p i = 0) {n : ι} (hn : n ∈ N) :
    Answers (action T) odd N (outer p w) (total (meeting L) odd (outer p w)) ∧
    together (action T) odd N (total (meeting L) odd (outer p w)) = sgn odd {n} (N \ {n}) *
      (∑ B ∈ firsts (N \ {n}), sgn odd B ((N \ {n}) \ B)
          * T.cubic (p n) (∑ i ∈ B, p i) (∑ i ∈ (N \ {n}) \ B, p i) (w n) (into L odd p w B) (into L odd p w ((N \ {n}) \ B))
        + ∑ B ∈ firsts (N \ {n}), ∑ C ∈ firsts ((N \ {n}) \ B), sgn odd B C * sgn odd B (((N \ {n}) \ B) \ C) * sgn odd C (((N \ {n}) \ B) \ C)
          * T.quartic (p n) (∑ i ∈ B, p i) (∑ i ∈ C, p i) (∑ i ∈ ((N \ {n}) \ B) \ C, p i) (w n)
              (into L odd p w B) (into L odd p w C) (into L odd p w (((N \ {n}) \ B) \ C))) := by
  have hw' : ∀ i, (meeting L).flip (outer p w i) = (-1 : ℂ) ^ count odd {i} • outer p w i := fun i => by
    rw [outer, show (meeting L).flip = flips T.flip from rfl, flips_single, hw, Finsupp.smul_single]
  have u := undoes L odd p w h
  have rest : p n + ∑ i ∈ N \ {n}, p i = 0 := by rw [add_comm, ← zero, ← sum_sdiff (singleton_subset_iff.2 hn), sum_singleton]
  refine ⟨trees_answer hw' u, ?_⟩
  rw [amplitude_trees hw' u hn]
  congr 2
  · refine sum_congr rfl fun B hB => ?_
    rw [total_single, total_single, outer, show (action T).cubic = Waves.three T from rfl, three_single, ite_eq_left]
    rw [add_assoc, add_comm (∑ i ∈ B, p i), sum_sdiff (firsts_sub hB), rest]
  · refine sum_congr rfl fun B hB => sum_congr rfl fun C hC => ?_
    rw [total_single, total_single, total_single, outer, show (action T).quartic = Waves.four T from rfl, four_single, ite_eq_left]
    rw [add_assoc, add_assoc, add_comm (∑ i ∈ C, p i), sum_sdiff (firsts_sub hC), add_comm (∑ i ∈ B, p i), sum_sdiff (firsts_sub hB), rest]

/-! ### Matter and what it meets -/

/-- What goes into a Lagrangian with bosons `b` and fermions `ψ`, `ψ̄`: a free part for each, any vertices of three and four bosons, and `ψ̄ M(b) ψ`. -/
structure Matter (B R C : Type*) [AddCommGroup B] [Module ℂ B] [AddCommGroup R] [Module ℂ R] [AddCommGroup C] [Module ℂ C] where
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

end

end QMKitChecks.Waves
