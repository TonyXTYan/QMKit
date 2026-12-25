/-
The gluon vertices of `demos/parts/feynman.js`, from the Lagrangian of the gauge field: `ggg`, `gggg` and `ffg` in `meet`, with their colours.
-/
import QMKitChecks.Colour
import QMKitChecks.Rules

/-!
# The vertices of gluons

The Lagrangian is `−¼ F^a_μν F^aμν + i q̄ γ^μ D_μ q` with `F^a_μν = ∂_μG^a_ν − ∂_νG^a_μ + g f^abc G^b_μ G^c_ν` and `D_μ = ∂_μ − i g T^a G^a_μ`. Here it is a function of the fields and
their slopes at one point. `f` is any table that changes its sign when two indices are swapped, and `T` any matrices, so nothing here depends on the numbers in the code's tables.
A line is a wave with a colour, a polarisation and a momentum that runs into the vertex. The rule of a vertex is `i` times what the Lagrangian has to say about its waves together.

* `at_point`, `quark_at_point`, `lab_at_point` : these functions are the gauge invariant Lagrangian of `GaugeField.lean`, `−½ tr F_μνF^μν + i ψ̄ γ^μ D_μ ψ`, at a point.
* `split`, `quark_split` : they fall into free parts, `−g f^abc (∂_μG^a_ν) G^bμ G^cν`, `−¼ g² f^eab f^ecd G^a_μ G^b_ν G^cμ G^dν` and `g q̄ γ^μ T^a q G^a_μ`: the terms that the lab writes beside its vertices.
* `three_gluons`, `three_rule` : the rule for three gluons is `g f^abc Γ^μνρ` with the guide's `Γ`. `three_leaves` : with two lines given, what `meet` returns for `ggg`, with `crossed`
  for the colours, is what leaves.
* `four_gluons`, `four_rule` : for four it is `−i g² [f^abe f^cde (g^μρ g^νσ − g^μσ g^νρ) + f^ace f^bde (g^μν g^ρσ − g^μσ g^νρ) + f^ade f^bce (g^μν g^ρσ − g^μρ g^νσ)]`. `four_leaves` : the
  three pairings of `meet` and `colourOf` add up to it.
* `quark_gluon`, `quark_leaves` : for a quark, an antiquark and a gluon it is `i g γ^μ T^a`, whichever of the three lines leaves. `quark_colours` : and the colours are those of `colourOf`.
* `Gam_round`, `Gam_swap` : `Γ` stays when its three lines go round, and changes its sign when two are swapped.
* `ward` : with the third line's momentum for its polarisation `Γ` is `(p₂² ε₁·ε₂ − p₂·ε₁ p₂·ε₂) − (p₁² ε₁·ε₂ − p₁·ε₁ p₁·ε₂)`. For two free gluons that is 0.
* `four_ward` : for four gluons the three diagrams with a gluon in the middle and the vertex of four add up to 0 when one polarisation is replaced by its momentum, as one of the lab's tests finds in numbers.
-/

namespace QMKitChecks.Gluons

open Matrix Minkowski Rules

variable {α : Type*} [Fintype α]

/-! ## The Lagrangian at a point -/

/-- `f^abc B_b C_c`. -/
def pair (f : α → α → α → ℂ) (B C : α → ℂ) (a : α) : ℂ := ∑ b, ∑ c, f a b c * (B b * C c)

/-- `F^aμν = ∂^μG^aν − ∂^νG^aμ + g f^abc G^bμ G^cν`. -/
def tensor (g : ℂ) (f : α → α → α → ℂ) (G : α → Field) (μ ν : Fin 4) (a : α) : ℂ :=
  (G a).2 μ ν - (G a).2 ν μ + g * pair f (fun b => (G b).1 μ) (fun c => (G c).1 ν) a

/-- `−¼ F^a_μν F^aμν`. -/
noncomputable def gauge (g : ℂ) (f : α → α → α → ℂ) (G : α → Field) : ℂ := -1 / 4 * ∑ μ, ∑ ν, eta μ * eta ν * ∑ a, tensor g f G μ ν a * tensor g f G μ ν a

/-- Its part that is quadratic: free gluons. -/
noncomputable def free (G : α → Field) : ℂ := -1 / 4 * ∑ μ, ∑ ν, eta μ * eta ν * ∑ a, ((G a).2 μ ν - (G a).2 ν μ) * ((G a).2 μ ν - (G a).2 ν μ)

/-- `−g f^abc (∂_μG^a_ν) G^bμ G^cν`, with a field for each of the three places. -/
def cubicOf (g : ℂ) (f : α → α → α → ℂ) (X Y Z : α → Field) : ℂ := -g * ∑ μ, ∑ ν, eta μ * eta ν * ∑ a, (X a).2 μ ν * pair f (fun b => (Y b).1 μ) (fun c => (Z c).1 ν) a
def cubic (g : ℂ) (f : α → α → α → ℂ) (G : α → Field) : ℂ := cubicOf g f G G G

/-- `−¼ g² f^eab f^ecd G^a_μ G^b_ν G^cμ G^dν`, with a field for each of the four places. -/
noncomputable def quarticOf (g : ℂ) (f : α → α → α → ℂ) (W X Y Z : α → Field) : ℂ :=
  -1 / 4 * g ^ 2 * ∑ μ, ∑ ν, eta μ * eta ν * ∑ e, pair f (fun a => (W a).1 μ) (fun b => (X b).1 ν) e * pair f (fun c => (Y c).1 μ) (fun d => (Z d).1 ν) e
noncomputable def quartic (g : ℂ) (f : α → α → α → ℂ) (G : α → Field) : ℂ := quarticOf g f G G G G

theorem pair_swap {f : α → α → α → ℂ} (anti : ∀ a b c, f a c b = -f a b c) (B C : α → ℂ) (a : α) : pair f C B a = -pair f B C a := by
  simp only [pair, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [anti a b c]; ring

/-- The Lagrangian of the gauge field is that of free gluons and the two terms for three and for four of them. -/
theorem split (g : ℂ) {f : α → α → α → ℂ} (anti : ∀ a b c, f a c b = -f a b c) (G : α → Field) : gauge g f G = free G + cubic g f G + quartic g f G := by
  let D := fun μ ν => ∑ a, (G a).2 μ ν * pair f (fun b => (G b).1 μ) (fun c => (G c).1 ν) a
  let D' := fun μ ν => ∑ a, (G a).2 ν μ * pair f (fun b => (G b).1 μ) (fun c => (G c).1 ν) a
  have h : ∀ μ ν, D' μ ν = -D ν μ := fun μ ν => by
    simp only [D, D', ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [pair_swap anti fun b => (G b).1 ν]; ring
  have e : ∀ μ ν, ∑ a, tensor g f G μ ν a * tensor g f G μ ν a = ∑ a, ((G a).2 μ ν - (G a).2 ν μ) * ((G a).2 μ ν - (G a).2 ν μ) + 2 * g * (D μ ν + D ν μ)
      + g ^ 2 * ∑ a, pair f (fun b => (G b).1 μ) (fun c => (G c).1 ν) a * pair f (fun b => (G b).1 μ) (fun c => (G c).1 ν) a := by
    intro μ ν
    rw [← neg_neg (D ν μ), ← h]
    simp only [D, D', mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [tensor]; ring
  have s : ∑ μ, ∑ ν, eta μ * eta ν * D ν μ = ∑ μ, ∑ ν, eta μ * eta ν * D μ ν := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  simp only [gauge, free, cubic, cubicOf, quartic, quarticOf, e]
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (2 * g), mul_left_comm _ (g ^ 2), ← Finset.mul_sum, s]
  simp only [D]
  ring

/-! ## Waves -/

/-- A line: a wave with the colour `C`, the momentum `p` that runs into the vertex, and the polarisation `ε`. -/
def line (C : α → ℂ) (p ε : Vec) : α → Field := fun a => C a • wave p ε

/-- `f^abc A_a B_b C_c`. -/
def triple (f : α → α → α → ℂ) (A B C : α → ℂ) : ℂ := ∑ a, A a * pair f B C a

theorem pair_add_left (f : α → α → α → ℂ) (B B' C : α → ℂ) (a : α) : pair f (fun b => B b + B' b) C a = pair f B C a + pair f B' C a := by
  simp only [pair, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
theorem pair_add_right (f : α → α → α → ℂ) (B C C' : α → ℂ) (a : α) : pair f B (fun b => C b + C' b) a = pair f B C a + pair f B C' a := by
  simp only [pair, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
theorem pair_scale (f : α → α → α → ℂ) (B C : α → ℂ) (x y : ℂ) (a : α) : pair f (fun b => B b * x) (fun c => C c * y) a = x * y * pair f B C a := by
  simp only [pair, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

section cubic

variable (g : ℂ) (f : α → α → α → ℂ)

theorem cubicOf_line (A B C : α → ℂ) (p q r x y z : Vec) :
    cubicOf g f (line A p x) (line B q y) (line C r z) = Complex.I * g * triple f A B C * (dot p y * dot x z) := by
  have e : ∀ μ ν, ∑ a, ((line A p x) a).2 μ ν * pair f (fun b => ((line B q y) b).1 μ) (fun c => ((line C r z) c).1 ν) a = -Complex.I * triple f A B C * ((p μ * y μ) * (x ν * z ν)) := by
    intro μ ν
    simp only [line, wave, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, pair_scale, triple, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [cubicOf, e, dot_eq_sum, Fin.sum_univ_four]
  ring

/-- `three` takes the six ways to put three lines into the three places. -/
theorem three_cubicOf (x y z : α → Field) :
    three (cubic g f) x y z = cubicOf g f x y z + cubicOf g f x z y + cubicOf g f y x z + cubicOf g f y z x + cubicOf g f z x y + cubicOf g f z y x := by
  have a1 : ∀ u u' v w, cubicOf g f (u + u') v w = cubicOf g f u v w + cubicOf g f u' v w := fun u u' v w => by
    simp only [cubicOf, Pi.add_apply, Prod.snd_add, add_mul, mul_add, Finset.sum_add_distrib]
  have a2 : ∀ u v v' w, cubicOf g f u (v + v') w = cubicOf g f u v w + cubicOf g f u v' w := fun u v v' w => by
    simp only [cubicOf, Pi.add_apply, Prod.fst_add, pair_add_left, mul_add, Finset.sum_add_distrib]
  have a3 : ∀ u v w w', cubicOf g f u v (w + w') = cubicOf g f u v w + cubicOf g f u v w' := fun u v w w' => by
    simp only [cubicOf, Pi.add_apply, Prod.fst_add, pair_add_right, mul_add, Finset.sum_add_distrib]
  simp only [three, cubic, a1, a2, a3]
  ring

end cubic

/-- The guide's `Γ`, with the polarisations of the three lines filled in. -/
def Gam (p₁ p₂ p₃ ε₁ ε₂ ε₃ : Vec) : ℂ := dot ε₁ ε₂ * dot (p₁ - p₂) ε₃ + dot ε₂ ε₃ * dot (p₂ - p₃) ε₁ + dot ε₃ ε₁ * dot (p₃ - p₁) ε₂

theorem Gam_round (p₁ p₂ p₃ ε₁ ε₂ ε₃ : Vec) : Gam p₂ p₃ p₁ ε₂ ε₃ ε₁ = Gam p₁ p₂ p₃ ε₁ ε₂ ε₃ := by simp only [Gam]; ring
theorem Gam_swap (p₁ p₂ p₃ ε₁ ε₂ ε₃ : Vec) : Gam p₂ p₁ p₃ ε₂ ε₁ ε₃ = -Gam p₁ p₂ p₃ ε₁ ε₂ ε₃ := by
  simp only [Gam, dot_sub_left, dot_comm ε₂ ε₁, dot_comm ε₃ ε₁, dot_comm ε₃ ε₂]; ring

theorem triple_swap {f : α → α → α → ℂ} (anti : ∀ a b c, f a c b = -f a b c) (A B C : α → ℂ) : triple f A C B = -triple f A B C := by
  simp only [triple, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by rw [pair_swap anti B C]; ring
theorem triple_swap' {f : α → α → α → ℂ} (anti' : ∀ a b c, f b a c = -f a b c) (A B C : α → ℂ) : triple f B A C = -triple f A B C := by
  simp only [triple, pair, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [anti' a b c]; ring

variable {f : α → α → α → ℂ}

/-- The rule for three gluons: `g f^abc Γ`. The momenta need not add up to 0. -/
theorem three_gluons (g : ℂ) (anti : ∀ a b c, f a c b = -f a b c) (anti' : ∀ a b c, f b a c = -f a b c) (A B C : α → ℂ) (p₁ p₂ p₃ ε₁ ε₂ ε₃ : Vec) :
    Complex.I * three (cubic g f) (line A p₁ ε₁) (line B p₂ ε₂) (line C p₃ ε₃) = g * triple f A B C * Gam p₁ p₂ p₃ ε₁ ε₂ ε₃ := by
  have h1 := triple_swap anti A B C
  have h2 := triple_swap' anti' A B C
  have h3 : triple f B C A = triple f A B C := by rw [triple_swap anti B A C, h2, neg_neg]
  have h4 : triple f C A B = triple f A B C := by rw [triple_swap' anti' A C B, h1, neg_neg]
  have h5 : triple f C B A = -triple f A B C := by rw [triple_swap anti C A B, h4]
  simp only [three_cubicOf, cubicOf_line, h1, h2, h3, h4, h5, Gam, dot_sub_left, dot_comm ε₂ ε₁, dot_comm ε₃ ε₁, dot_comm ε₃ ε₂]
  linear_combination (g * triple f A B C * (dot p₁ ε₂ * dot ε₁ ε₃ - dot p₁ ε₃ * dot ε₁ ε₂ - dot p₂ ε₁ * dot ε₂ ε₃
    + dot p₂ ε₃ * dot ε₁ ε₂ + dot p₃ ε₁ * dot ε₂ ε₃ - dot p₃ ε₂ * dot ε₁ ε₃)) * Complex.I_mul_I

/-- `crossed` in the code, for any `f`: `f^abc A_a B_b`. -/
def cross (f : α → α → α → ℂ) (A B : α → ℂ) (c : α) : ℂ := ∑ a, ∑ b, f a b c * (A a * B b)

theorem cross_lab (A B : Fin 8 → ℂ) : Colour.crossed A B = cross Colour.f A B := by funext c; exact Colour.crossed_eq A B c

theorem cross_sum (f : α → α → α → ℂ) (A B C : α → ℂ) : ∑ c, cross f A B c * C c = triple f A B C := by
  simp only [cross, triple, pair, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- `ggg` in `meet`: lines `a` and `b` with momenta `p`, `q`, and what is left enters with `−(p + q)`. -/
def meetThree (g : ℂ) (p q a b : Vec) : Vec := g • (dot a b • (p - q) + dot a (q - -(p + q)) • b + dot b (-(p + q) - p) • a)

/-- What leaves a vertex of three gluons in the code, times the wave of the third line, is the rule. As it holds for every `ε`, no other vector does this. -/
theorem three_leaves (g : ℂ) (anti : ∀ a b c, f a c b = -f a b c) (anti' : ∀ a b c, f b a c = -f a b c) (A B C : α → ℂ) (p q a b ε : Vec) :
    Complex.I * three (cubic g f) (line A p a) (line B q b) (line C (-(p + q)) ε) = (∑ c, cross f A B c * C c) * dot (meetThree g p q a b) ε := by
  rw [three_gluons g anti anti', cross_sum]
  simp only [Gam, meetThree, dot_smul_left, dot_add_left, dot_comm a, dot_comm b (_ - _)]
  rw [dot_comm ε a]
  ring

/-- The line that leaves can be any of the three, as `Γ` and `f` stay the same when they go round, and swapping two lines changes the sign of both. -/
theorem meetThree_swap (g : ℂ) (p q a b : Vec) : meetThree g q p b a = -meetThree g p q a b := by
  funext μ
  simp only [meetThree, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, dot]
  ring

section quartic

variable (g : ℂ)

theorem quarticOf_line (f : α → α → α → ℂ) (A B C D : α → ℂ) (p q r s w x y z : Vec) :
    quarticOf g f (line A p w) (line B q x) (line C r y) (line D s z) = -1 / 4 * g ^ 2 * (∑ e, pair f A B e * pair f C D e) * (dot w y * dot x z) := by
  have e : ∀ μ ν, ∑ e, pair f (fun a => ((line A p w) a).1 μ) (fun b => ((line B q x) b).1 ν) e * pair f (fun c => ((line C r y) c).1 μ) (fun d => ((line D s z) d).1 ν) e
      = (∑ e, pair f A B e * pair f C D e) * ((w μ * y μ) * (x ν * z ν)) := by
    intro μ ν
    simp only [line, wave, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, pair_scale, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [quarticOf, e, dot_eq_sum, Fin.sum_univ_four]
  ring

/-- `four` takes the 24 ways to put four lines into the four places. -/
theorem four_quarticOf (f : α → α → α → ℂ) (x y z w : α → Field) : four (quartic g f) x y z w =
    quarticOf g f x y z w + quarticOf g f x y w z + quarticOf g f x z y w + quarticOf g f x z w y + quarticOf g f x w y z + quarticOf g f x w z y
      + quarticOf g f y x z w + quarticOf g f y x w z + quarticOf g f y z x w + quarticOf g f y z w x + quarticOf g f y w x z + quarticOf g f y w z x
      + quarticOf g f z x y w + quarticOf g f z x w y + quarticOf g f z y x w + quarticOf g f z y w x + quarticOf g f z w x y + quarticOf g f z w y x
      + quarticOf g f w x y z + quarticOf g f w x z y + quarticOf g f w y x z + quarticOf g f w y z x + quarticOf g f w z x y + quarticOf g f w z y x := by
  have a1 : ∀ t t' u v w, quarticOf g f (t + t') u v w = quarticOf g f t u v w + quarticOf g f t' u v w := fun t t' u v w => by
    simp only [quarticOf, Pi.add_apply, Prod.fst_add, pair_add_left, add_mul, mul_add, Finset.sum_add_distrib]
  have a2 : ∀ t u u' v w, quarticOf g f t (u + u') v w = quarticOf g f t u v w + quarticOf g f t u' v w := fun t u u' v w => by
    simp only [quarticOf, Pi.add_apply, Prod.fst_add, pair_add_right, add_mul, mul_add, Finset.sum_add_distrib]
  have a3 : ∀ t u v v' w, quarticOf g f t u (v + v') w = quarticOf g f t u v w + quarticOf g f t u v' w := fun t u v v' w => by
    simp only [quarticOf, Pi.add_apply, Prod.fst_add, pair_add_left, mul_add, Finset.sum_add_distrib]
  have a4 : ∀ t u v w w', quarticOf g f t u v (w + w') = quarticOf g f t u v w + quarticOf g f t u v w' := fun t u v w w' => by
    simp only [quarticOf, Pi.add_apply, Prod.fst_add, pair_add_right, mul_add, Finset.sum_add_distrib]
  simp only [four, quartic, a1, a2, a3, a4]
  ring

end quartic

/-- The rule for four gluons: `−i g²` times three pairings of the colours, each with its own products of polarisations. -/
theorem four_gluons (g : ℂ) (anti : ∀ a b c, f a c b = -f a b c) (A B C D : α → ℂ) (p₁ p₂ p₃ p₄ a b c d : Vec) :
    Complex.I * four (quartic g f) (line A p₁ a) (line B p₂ b) (line C p₃ c) (line D p₄ d) = -Complex.I * g ^ 2 *
      ((∑ e, pair f A B e * pair f C D e) * (dot a c * dot b d - dot a d * dot b c) + (∑ e, pair f A C e * pair f B D e) * (dot a b * dot c d - dot a d * dot b c)
        + (∑ e, pair f A D e * pair f B C e) * (dot a b * dot c d - dot a c * dot b d)) := by
  have c1 : ∀ X Y : α → ℂ, ∑ e, X e * Y e = ∑ e, Y e * X e := fun X Y => Finset.sum_congr rfl fun e _ => mul_comm _ _
  simp only [four_quarticOf, quarticOf_line, pair_swap anti A B, pair_swap anti A C, pair_swap anti A D, pair_swap anti B C, pair_swap anti B D, pair_swap anti C D, neg_mul, mul_neg,
    Finset.sum_neg_distrib, neg_neg, c1 (pair f C D) (pair f A B), c1 (pair f B D) (pair f A C), c1 (pair f B C) (pair f A D),
    dot_comm b a, dot_comm c a, dot_comm d a, dot_comm c b, dot_comm d b, dot_comm d c]
  ring

/-- `gggg` in `meet`, for lines in the order of a pairing: `−i g² ((a·c) b − (b·c) a)`. -/
noncomputable def meetFour (g : ℂ) (a b c : Vec) : Vec := (-Complex.I * g ^ 2) • (dot a c • b - dot b c • a)

theorem cross_cross (cyc : ∀ a b c, f a b c = f b c a) (A B C D : α → ℂ) : ∑ d, cross f (cross f A B) C d * D d = ∑ e, pair f A B e * pair f C D e := by
  rw [cross_sum, triple]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [cyc e a b]

/-- What leaves a vertex of four gluons in the code: the sum over its three pairings, each with its colours from `colourOf`, is the rule. -/
theorem four_leaves (g : ℂ) (anti : ∀ a b c, f a c b = -f a b c) (cyc : ∀ a b c, f a b c = f b c a) (A B C D : α → ℂ) (p₁ p₂ p₃ p₄ a b c ε : Vec) :
    Complex.I * four (quartic g f) (line A p₁ a) (line B p₂ b) (line C p₃ c) (line D p₄ ε) =
      (∑ d, cross f (cross f A B) C d * D d) * dot (meetFour g a b c) ε + (∑ d, cross f (cross f A C) B d * D d) * dot (meetFour g a c b) ε
        + (∑ d, cross f (cross f B C) A d * D d) * dot (meetFour g b c a) ε := by
  have c1 : ∑ e, pair f A D e * pair f B C e = ∑ e, pair f B C e * pair f A D e := Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [four_gluons g anti]
  simp only [cross_cross cyc, meetFour, dot_smul_left, dot_sub_left, dot_comm b a, dot_comm c a, dot_comm c b, c1]
  ring

/-! ## The rules with their indices -/

/-- `g^μν`. -/
def met (μ ν : Fin 4) : ℂ := if μ = ν then eta μ else 0
/-- A vector with its index lowered. -/
def low (v : Vec) (μ : Fin 4) : ℂ := eta μ * v μ

/-- `Γ^μνρ = g^μν (p₁ − p₂)^ρ + g^νρ (p₂ − p₃)^μ + g^ρμ (p₃ − p₁)^ν`, as the guide has it. -/
def Gamma (p₁ p₂ p₃ : Vec) (μ ν ρ : Fin 4) : ℂ := met μ ν * (p₁ - p₂) ρ + met ν ρ * (p₂ - p₃) μ + met ρ μ * (p₃ - p₁) ν

theorem Gam_eq_sum (p₁ p₂ p₃ ε₁ ε₂ ε₃ : Vec) : Gam p₁ p₂ p₃ ε₁ ε₂ ε₃ = ∑ μ, ∑ ν, ∑ ρ, Gamma p₁ p₂ p₃ μ ν ρ * (low ε₁ μ * low ε₂ ν * low ε₃ ρ) := by
  simp [Fin.sum_univ_four, Gamma, met, low, eta, Gam, dot]
  ring

theorem triple_unit [DecidableEq α] (f : α → α → α → ℂ) (a b c : α) : triple f (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) = f a b c := by
  simp [triple, pair, Pi.single_apply]
theorem pair_unit [DecidableEq α] (f : α → α → α → ℂ) (b c a : α) : pair f (Pi.single b 1) (Pi.single c 1) a = f a b c := by
  simp [pair, Pi.single_apply]

/-- Three gluons of the kinds `a, b, c`: the rule is `g f^abc Γ^μνρ`. -/
theorem three_rule [DecidableEq α] (g : ℂ) (anti : ∀ a b c, f a c b = -f a b c) (anti' : ∀ a b c, f b a c = -f a b c) (a b c : α) (p₁ p₂ p₃ ε₁ ε₂ ε₃ : Vec) :
    Complex.I * three (cubic g f) (line (Pi.single a 1) p₁ ε₁) (line (Pi.single b 1) p₂ ε₂) (line (Pi.single c 1) p₃ ε₃)
      = ∑ μ, ∑ ν, ∑ ρ, g * f a b c * Gamma p₁ p₂ p₃ μ ν ρ * (low ε₁ μ * low ε₂ ν * low ε₃ ρ) := by
  rw [three_gluons g anti anti', triple_unit, Gam_eq_sum]
  simp only [Finset.mul_sum, mul_assoc]

/-- The rule for four gluons, as the guide and the lab's panel have it, with all three of its parts. -/
def fourRule (g : ℂ) (f : α → α → α → ℂ) (a b c d : α) (μ ν ρ σ : Fin 4) : ℂ := -Complex.I * g ^ 2 *
  ((∑ e, f a b e * f c d e) * (met μ ρ * met ν σ - met μ σ * met ν ρ) + (∑ e, f a c e * f b d e) * (met μ ν * met ρ σ - met μ σ * met ν ρ)
    + (∑ e, f a d e * f b c e) * (met μ ν * met ρ σ - met μ ρ * met ν σ))

theorem four_rule [DecidableEq α] (g : ℂ) (anti : ∀ a b c, f a c b = -f a b c) (cyc : ∀ a b c, f a b c = f b c a) (a b c d : α) (p₁ p₂ p₃ p₄ ε₁ ε₂ ε₃ ε₄ : Vec) :
    Complex.I * four (quartic g f) (line (Pi.single a 1) p₁ ε₁) (line (Pi.single b 1) p₂ ε₂) (line (Pi.single c 1) p₃ ε₃) (line (Pi.single d 1) p₄ ε₄)
      = ∑ μ, ∑ ν, ∑ ρ, ∑ σ, fourRule g f a b c d μ ν ρ σ * (low ε₁ μ * low ε₂ ν * low ε₃ ρ * low ε₄ σ) := by
  have h : ∀ x y : Vec, dot x y = ∑ μ, ∑ ν, met μ ν * (low x μ * low y ν) := fun x y => by
    simp [Fin.sum_univ_four, met, low, eta, dot]; ring
  have k : ∀ (X Y Z : ℂ), -Complex.I * g ^ 2 * (X * (dot ε₁ ε₃ * dot ε₂ ε₄ - dot ε₁ ε₄ * dot ε₂ ε₃)
        + Y * (dot ε₁ ε₂ * dot ε₃ ε₄ - dot ε₁ ε₄ * dot ε₂ ε₃) + Z * (dot ε₁ ε₂ * dot ε₃ ε₄ - dot ε₁ ε₃ * dot ε₂ ε₄))
      = ∑ μ, ∑ ν, ∑ ρ, ∑ σ, -Complex.I * g ^ 2 * (X * (met μ ρ * met ν σ - met μ σ * met ν ρ)
          + Y * (met μ ν * met ρ σ - met μ σ * met ν ρ) + Z * (met μ ν * met ρ σ - met μ ρ * met ν σ))
          * (low ε₁ μ * low ε₂ ν * low ε₃ ρ * low ε₄ σ) := by
    intro X Y Z
    have p13 : dot ε₁ ε₃ * dot ε₂ ε₄ = ∑ μ, ∑ ν, ∑ ρ, ∑ σ, met μ ρ * met ν σ * (low ε₁ μ * low ε₂ ν * low ε₃ ρ * low ε₄ σ) := by
      simp only [h, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    have p14 : dot ε₁ ε₄ * dot ε₂ ε₃ = ∑ μ, ∑ ν, ∑ ρ, ∑ σ, met μ σ * met ν ρ * (low ε₁ μ * low ε₂ ν * low ε₃ ρ * low ε₄ σ) := by
      simp only [h, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    have p12 : dot ε₁ ε₂ * dot ε₃ ε₄ = ∑ μ, ∑ ν, ∑ ρ, ∑ σ, met μ ν * met ρ σ * (low ε₁ μ * low ε₂ ν * low ε₃ ρ * low ε₄ σ) := by
      rw [h ε₁ ε₂, h ε₃ ε₄]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
    rw [p13, p14, p12]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => by ring
  have c : ∀ a b c d, ∑ e, f e a b * f e c d = ∑ e, f a b e * f c d e := fun a b c d => Finset.sum_congr rfl fun e _ => by rw [cyc e a b, cyc e c d]
  rw [four_gluons g anti, k]
  simp only [pair_unit, c, fourRule]

/-! ## What gauge invariance says of these vertices -/

/-- `Γ` with the third line's own momentum `p₃ = −(p₁ + p₂)` in place of its polarisation. -/
theorem ward (p₁ p₂ ε₁ ε₂ : Vec) : Gam p₁ p₂ (-(p₁ + p₂)) ε₁ ε₂ (-(p₁ + p₂)) = (dot p₂ p₂ * dot ε₁ ε₂ - dot p₂ ε₁ * dot p₂ ε₂) - (dot p₁ p₁ * dot ε₁ ε₂ - dot p₁ ε₁ * dot p₁ ε₂) := by
  simp only [Gam, dot, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- For two free gluons, `p² = 0` and `p·ε = 0`, it is 0. -/
theorem ward_free {p₁ p₂ ε₁ ε₂ : Vec} (m₁ : dot p₁ p₁ = 0) (m₂ : dot p₂ p₂ = 0) (t₁ : dot p₁ ε₁ = 0) (t₂ : dot p₂ ε₂ = 0) : Gam p₁ p₂ (-(p₁ + p₂)) ε₁ ε₂ (-(p₁ + p₂)) = 0 := by
  rw [ward, m₁, m₂, t₁, t₂]; ring

theorem meetThree_dot (g : ℂ) (p q a b ε : Vec) : dot (meetThree g p q a b) ε = g * Gam p q (-(p + q)) a b ε := by
  simp only [Gam, meetThree, dot_smul_left, dot_add_left, dot_comm a, dot_comm b (_ - _)]
  rw [dot_comm ε a]
  ring

/-- `travel` for a gluon: `−i/p²`. -/
noncomputable def travel (p v : Vec) : Vec := (-Complex.I / dot p p) • v

/-- A diagram of four gluons with a gluon in the middle, without its colour: lines 1 and 2 meet, and what they make meets line 3. The last line has its momentum for its polarisation. -/
theorem through {g : ℂ} {p₁ p₂ p₃ a b c : Vec} (m₁ : dot p₁ p₁ = 0) (m₂ : dot p₂ p₂ = 0) (m₃ : dot p₃ p₃ = 0) (t₁ : dot p₁ a = 0) (t₂ : dot p₂ b = 0) (t₃ : dot p₃ c = 0)
    (s : dot (p₁ + p₂) (p₁ + p₂) ≠ 0) :
    dot (meetThree g (p₁ + p₂) p₃ (travel (p₁ + p₂) (meetThree g p₁ p₂ a b)) c) (-(p₁ + p₂ + p₃)) = Complex.I * g ^ 2 * Gam p₁ p₂ (-(p₁ + p₂)) a b c := by
  have still : dot (p₁ + p₂) (meetThree g p₁ p₂ a b) = 0 := by
    have h : dot (meetThree g p₁ p₂ a b) (-(p₁ + p₂)) = 0 := by rw [meetThree_dot, ward_free m₁ m₂ t₁ t₂, mul_zero]
    rw [dot_comm]
    exact neg_eq_zero.mp (by rwa [dot_neg_right] at h)
  rw [meetThree_dot, ward, m₃, t₃]
  simp only [travel, dot_smul_left, dot_smul_right, still, meetThree_dot]
  field_simp
  ring

/-- Four gluons, three of them free, `p² = 0` and `p·ε = 0`, and the fourth with its momentum for its polarisation. The three diagrams with a gluon in the middle and the vertex of four, each with its
colour, add up to 0. All that is asked of the colours is Jacobi's identity `K₂ = K₁ + K₃`, which `Colour.pairings` has for the code's three pairings. In the last diagram the code has line 1 first, which changes the
sign of its colour (`Colour.pairing3_swap`) and of its amplitude (`meetThree_swap`), so nothing of the product. -/
theorem four_ward {g K₁ K₂ K₃ : ℂ} (jac : K₂ = K₁ + K₃) {p₁ p₂ p₃ a b c : Vec} (m₁ : dot p₁ p₁ = 0) (m₂ : dot p₂ p₂ = 0) (m₃ : dot p₃ p₃ = 0)
    (t₁ : dot p₁ a = 0) (t₂ : dot p₂ b = 0) (t₃ : dot p₃ c = 0)
    (s₁₂ : dot (p₁ + p₂) (p₁ + p₂) ≠ 0) (s₁₃ : dot (p₁ + p₃) (p₁ + p₃) ≠ 0) (s₂₃ : dot (p₂ + p₃) (p₂ + p₃) ≠ 0) :
    let p₄ := -(p₁ + p₂ + p₃)
    K₁ * (dot (meetThree g (p₁ + p₂) p₃ (travel (p₁ + p₂) (meetThree g p₁ p₂ a b)) c) p₄ + dot (meetFour g a b c) p₄)
      + K₂ * (dot (meetThree g (p₁ + p₃) p₂ (travel (p₁ + p₃) (meetThree g p₁ p₃ a c)) b) p₄ + dot (meetFour g a c b) p₄)
      + K₃ * (dot (meetThree g (p₂ + p₃) p₁ (travel (p₂ + p₃) (meetThree g p₂ p₃ b c)) a) p₄ + dot (meetFour g b c a) p₄) = 0 := by
  intro p₄
  have e2 : p₄ = -(p₁ + p₃ + p₂) := by simp only [p₄]; abel
  have e3 : p₄ = -(p₂ + p₃ + p₁) := by simp only [p₄]; abel
  have h1 := through (g := g) m₁ m₂ m₃ t₁ t₂ t₃ s₁₂
  have h2 := through (g := g) m₁ m₃ m₂ t₁ t₃ t₂ s₁₃
  have h3 := through (g := g) m₂ m₃ m₁ t₂ t₃ t₁ s₂₃
  rw [← e2] at h2
  rw [← e3] at h3
  rw [h1, h2, h3, jac]
  simp only [p₄, Gam, meetFour, dot_smul_left, dot_sub_left, dot_add_left, dot_add_right, dot_neg_left, dot_neg_right, dot_comm b a, dot_comm c a, dot_comm c b,
    dot_comm a p₁, dot_comm a p₂, dot_comm a p₃, dot_comm b p₁, dot_comm b p₂, dot_comm b p₃, dot_comm c p₁, dot_comm c p₂, dot_comm c p₃, t₁, t₂, t₃]
  ring

/-! ## A quark, an antiquark and a gluon -/

section quark

variable {m : Type*} [Fintype m]

/-- `i q̄ γ^μ D_μ q` at a point, with `D_μ = ∂_μ − i g T^a G^a_μ`: `q̄` and `q` have a colour and a spin index, and `dq μ` is `∂^μ q`. -/
noncomputable def quark (g : ℂ) (T : α → Matrix m m ℂ) (qbar q : m → Spin → ℂ) (dq : Fin 4 → m → Spin → ℂ) (G : α → Vec) : ℂ :=
  Complex.I * ∑ μ, eta μ * ∑ i, qbar i ⬝ᵥ (gam μ *ᵥ (dq μ i - (Complex.I * g) • ∑ a, ∑ j, (T a i j * G a μ) • q j))

/-- `g q̄ γ^μ T^a q G^a_μ`. -/
def coupling (g : ℂ) (T : α → Matrix m m ℂ) (F : (m → Spin → ℂ) × (m → Spin → ℂ) × (α → Vec)) : ℂ :=
  g * ∑ a, ∑ i, ∑ j, T a i j * (F.1 i ⬝ᵥ (slash (F.2.2 a) *ᵥ F.2.1 j))

/-- The Lagrangian of a quark is that of a free one and its coupling to the gluons. -/
theorem quark_split (g : ℂ) (T : α → Matrix m m ℂ) (qbar q : m → Spin → ℂ) (dq : Fin 4 → m → Spin → ℂ) (G : α → Vec) :
    quark g T qbar q dq G = Complex.I * ∑ μ, eta μ * ∑ i, qbar i ⬝ᵥ (gam μ *ᵥ dq μ i) + coupling g T (qbar, q, G) := by
  have h : ∀ a i j, qbar i ⬝ᵥ (slash (G a) *ᵥ q j) = ∑ μ, eta μ * G a μ * (qbar i ⬝ᵥ (gam μ *ᵥ q j)) := by
    intro a i j
    rw [slash_eq_sum, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have k : ∀ μ i, qbar i ⬝ᵥ (gam μ *ᵥ (dq μ i - (Complex.I * g) • ∑ a, ∑ j, (T a i j * G a μ) • q j))
      = qbar i ⬝ᵥ (gam μ *ᵥ dq μ i) - Complex.I * g * ∑ a, ∑ j, T a i j * G a μ * (qbar i ⬝ᵥ (gam μ *ᵥ q j)) := by
    intro μ i
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum, dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  have w : ∑ μ, eta μ * ∑ i, ∑ a, ∑ j, T a i j * G a μ * (qbar i ⬝ᵥ (gam μ *ᵥ q j)) = ∑ a, ∑ i, ∑ j, T a i j * ∑ μ, eta μ * G a μ * (qbar i ⬝ᵥ (gam μ *ᵥ q j)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => by ring
  simp only [quark, coupling, k, h, ← w, Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, mul_left_comm (eta _) (Complex.I * g)]
  linear_combination (-g * ∑ μ, eta μ * ∑ i, ∑ a, ∑ j, T a i j * G a μ * (qbar i ⬝ᵥ (gam μ *ᵥ q j))) * Complex.I_mul_I

/-- The rule for a quark that comes in, one that leaves and a gluon: `i g γ^μ T^a`. The colours are `r`, `c` and `C`, the spinors `row` and `col`, and `ε` is the gluon's polarisation. -/
theorem quark_gluon (g : ℂ) (T : α → Matrix m m ℂ) (r c : m → ℂ) (C : α → ℂ) (row col : Spin → ℂ) (ε : Vec) :
    Complex.I * three (coupling g T) (fun i => r i • row, 0, 0) (0, fun j => c j • col, 0) (0, 0, fun a => C a • ε)
      = (∑ a, ∑ i, ∑ j, C a * (r i * T a i j * c j)) * (row ⬝ᵥ (((Complex.I * g) • slash ε) *ᵥ col)) := by
  have z1 : ∀ y w, coupling g T (0, y, w) = 0 := fun y w => by simp [coupling]
  have z2 : ∀ x w, coupling g T (x, 0, w) = 0 := fun x w => by simp [coupling]
  have z3 : ∀ x y, coupling g T (x, y, 0) = 0 := fun x y => by simp [coupling]
  simp only [three, Prod.mk_add_mk, add_zero, zero_add, z1, z2, z3, sub_zero]
  simp only [coupling, slash_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `meet` for `ff` and a boson when the boson leaves, with the strength 1 for both hands and before the last factor `i`: `χ₀, χ₁` and `ψ₀, ψ₁` are the halves of the row and the column that meet. -/
def current (row col : Spin → ℂ) : Vec :=
  let part := fun (s χ₀ χ₁ ψ₀ ψ₁ : ℂ) => (![χ₀ * ψ₀ + χ₁ * ψ₁, s * (χ₀ * ψ₁ + χ₁ * ψ₀), s * (-Complex.I * (χ₀ * ψ₁) + Complex.I * (χ₁ * ψ₀)), s * (χ₀ * ψ₀ - χ₁ * ψ₁)] : Vec)
  part (-1) (row (.inr 0)) (row (.inr 1)) (col (.inl 0)) (col (.inl 1)) + part 1 (row (.inl 0)) (row (.inl 1)) (col (.inr 0)) (col (.inr 1))

/-- It is `ψ̄ γ^μ ψ`. -/
theorem current_dot (row col : Spin → ℂ) (ε : Vec) : dot (current row col) ε = row ⬝ᵥ (slash ε *ᵥ col) := by
  simp [current, dot, slash, sig, bar, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks]
  ring

/-- What leaves a vertex of a quark, an antiquark and a gluon in the code, for each of the three lines that can: the gluon with `i g ψ̄γ^μψ`, the quark with `i g ε̸ ψ`, or the antiquark with
`i g ψ̄ ε̸`. Put together with the wave of that line each is the rule. -/
theorem quark_leaves (g : ℂ) (row col : Spin → ℂ) (ε : Vec) :
    dot ((Complex.I * g) • current row col) ε = row ⬝ᵥ (((Complex.I * g) • slash ε) *ᵥ col) ∧ ((Complex.I * g) • (slash ε *ᵥ col)) ⬝ᵥ row = row ⬝ᵥ (((Complex.I * g) • slash ε) *ᵥ col) ∧
      ((Complex.I * g) • (row ᵥ* slash ε)) ⬝ᵥ col = row ⬝ᵥ (((Complex.I * g) • slash ε) *ᵥ col) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dot_smul_left, current_dot, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  · rw [dotProduct_comm, Matrix.smul_mulVec]
  · rw [smul_dotProduct, ← Matrix.dotProduct_mulVec, Matrix.smul_mulVec, dotProduct_smul]

/-- The colours of that rule are what `colourOf` finds for `ffg`, whichever line leaves. -/
theorem quark_colours (r c : Fin 3 → ℂ) (C : Fin 8 → ℂ) :
    ∑ a, Colour.toGluon r c a * C a = ∑ a, ∑ i, ∑ j, C a * (r i * Colour.T a i j * c j) ∧ ∑ i, Colour.toQuark c C i * r i = ∑ a, ∑ i, ∑ j, C a * (r i * Colour.T a i j * c j) ∧
      ∑ j, Colour.toAntiquark r C j * c j = ∑ a, ∑ i, ∑ j, C a * (r i * Colour.T a i j * c j) := by
  simp only [Colour.toGluon_eq, Colour.toQuark_eq, Colour.toAntiquark_eq, Finset.sum_mul]
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end quark

/-! ## The gauge invariant Lagrangian at a point -/

section point

open GaugeField

variable {R : Type*} [CommRing R] [Algebra ℂ R] (x : R →ₐ[ℂ] ℂ) (d : Fin 4 → Derivation ℂ R R)

/-- The fields `G^a_μ` and their slopes at the point `x`, with both indices raised. -/
def here (G : Fin 4 → α → R) (a : α) : Field := (fun ν => eta ν * x (G ν a), fun μ ν => eta μ * eta ν * x (d μ (G ν a)))

theorem eta_sq (μ : Fin 4) : eta μ * eta μ = 1 := by fin_cases μ <;> simp [eta]

/-- `−¼ F^a_μν F^aμν` with the `F` of `GaugeField.components`, at a point, is `gauge`. -/
theorem at_point (g : ℂ) (f : α → α → α → ℂ) (G : Fin 4 → α → R) :
    x ((-1 / 4 : ℂ) • ∑ μ, ∑ ν, (eta μ * eta ν) • ∑ a, part g f d G μ ν a * part g f d G μ ν a) = gauge g f (here x d G) := by
  have h : ∀ μ ν a, tensor g f (here x d G) μ ν a = eta μ * eta ν * x (part g f d G μ ν a) := by
    intro μ ν a
    simp only [tensor, here, pair, part, map_add, map_sub, map_smul, map_sum, map_mul, smul_eq_mul, mul_add, mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  rw [gauge, map_smul, smul_eq_mul]
  congr 1
  simp only [map_sum x]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, h]
  generalize x (part g f d G μ ν a) = y
  linear_combination (-(y * y)) * (eta ν * eta ν * eta_sq μ + eta_sq ν)

/-- `i ψ̄ γ^μ D_μ ψ` with the `D_μ` of `GaugeField.cov`, at a point, is `quark`. -/
theorem quark_at_point {m : Type*} [Fintype m] (g : ℂ) (T : α → Matrix m m ℂ) (ψbar : Matrix Spin m R) (ψ : Matrix m Spin R) (G : Fin 4 → α → R) :
    x (Complex.I • matter gam (-Complex.I * g) d (fun μ => along T (G μ)) ψbar ψ)
      = quark g T (fun i s => x (ψbar s i)) (fun j s => x (ψ j s)) (fun μ i s => eta μ * x (d μ (ψ i s))) fun a μ => eta μ * x (G μ a) := by
  simp only [matter, quark, map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h : ∀ i t, x (cov (-Complex.I * g) (d μ) (along T (G μ)) ψ i t) = x (d μ (ψ i t)) - Complex.I * g * ∑ a, ∑ j, T a i j * x (G μ a) * x (ψ j t) := by
    intro i t
    simp only [cov, GaugeField.slope, along, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sum_apply, smul_eq_mul, map_add, map_smul, map_sum, map_mul, AlgHom.commutes,
      Finset.sum_mul, Algebra.algebraMap_self_apply]
    rw [Finset.sum_comm]
    simp only [mul_comm (x (G μ _)) (T _ _ _)]
    ring
  have k : ∀ i, (fun s => eta μ * x (d μ (ψ i s))) - (Complex.I * g) • ∑ a, ∑ j, (T a i j * (eta μ * x (G μ a))) • (fun s => x (ψ j s))
      = eta μ • fun t => x (cov (-Complex.I * g) (d μ) (along T (G μ)) ψ i t) := by
    intro i
    funext t
    simp only [h, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [k]
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← Finset.mul_sum, ← mul_assoc, eta_sq, one_mul]
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => by ring

/-- With the lab's tables: the gauge invariant `−½ tr F_μνF^μν` of `GaugeField.lean`, at a point, is that of free gluons and the two terms that the vertices of three and four gluons come from. -/
theorem lab_at_point (g : ℂ) (G : Fin 4 → Fin 8 → R) :
    x ((-1 / 2 : ℂ) • ∑ μ, ∑ ν, (eta μ * eta ν) • trace (strength (-Complex.I * g) d (fun κ => along Colour.T (G κ)) μ ν * strength (-Complex.I * g) d (fun κ => along Colour.T (G κ)) μ ν))
      = free (here x d G) + cubic g Colour.f (here x d G) + quartic g Colour.f (here x d G) := by
  rw [lagrangian_components g Colour.T Colour.f Colour.algebra Colour.f_turn Colour.norm, at_point, split g Colour.f_swap']

/-- The value of a smooth function at a point of spacetime is such an `x`, so all this holds for smooth gluon and quark fields. -/
noncomputable def spot (y : Fin 4 → ℝ) : Smooth →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : Fin 4 → ℝ => ℂ) y).comp Smooth.toSubalgebra.val

theorem spot_slope (y : Fin 4 → ℝ) (μ : Fin 4) (u : Smooth) : spot y (partialAt μ u) = fderiv ℝ u.1 y (Pi.single μ 1) := rfl

end point

end QMKitChecks.Gluons
