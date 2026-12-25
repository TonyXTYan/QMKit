/-
The lab's sum over diagrams, with ordinary numbers and one sign in front of each, is the amplitude of a Lagrangian with bosons and fermions.
-/
import QMKitChecks.Matter

/-!
# Diagrams with ordinary numbers

* `plainAll` : what waves have to do with each other at a vertex, as the lab works it out: rows, columns and bosons are ordinary numbers and nothing knows of a sign for a swap.
* `plain`, `ending` : fields that anticommute give the same, up to the sign that `Signs.order` gives a vertex.
* `lab_sum` : so the sum over the lab's list of diagrams, each with its one sign, is the action at the solution of the field equations.
-/

namespace QMKitChecks.Diagrams

open Finset Partitions Trees Amplitudes Minkowski Waves Matter Signs

noncomputable section

variable {B R C : Type*} [AddCommGroup B] [Module ℂ B] [AddCommGroup R] [Module ℂ R] [AddCommGroup C] [Module ℂ C]

/-- The part of a wave that a line of one kind can have. -/
def part : Kind → Wave B R C →ₗ[ℂ] Wave B R C
  | .column => LinearMap.prodMap 0 (LinearMap.prodMap 0 .id)
  | .row => LinearMap.prodMap 0 (LinearMap.prodMap .id 0)
  | .boson => LinearMap.prodMap .id 0

theorem of_column {x : Wave B R C} (h : part .column x = x) : x.1 = 0 ∧ x.2.1 = 0 := by simp [part, Prod.ext_iff] at h; exact ⟨h.1.symm, h.2.symm⟩
theorem of_row {x : Wave B R C} (h : part .row x = x) : x.1 = 0 ∧ x.2.2 = 0 := by simp [part, Prod.ext_iff] at h; exact ⟨h.1.symm, h.2.symm⟩
theorem of_boson {x : Wave B R C} (h : part .boson x = x) : x.2.1 = 0 ∧ x.2.2 = 0 := by simp [part, Prod.ext_iff] at h; exact ⟨h.1.symm, h.2.symm⟩

/-- Sums of waves of one kind. -/
def space (k : Kind) : Submodule ℂ (Sum (Wave B R C)) := LinearMap.eqLocus (flips (part k)) .id

theorem mem_space {k : Kind} {x : Sum (Wave B R C)} : x ∈ space k ↔ flips (part k) x = x := by simp [space]

theorem single_mem {k : Kind} {p : Vec} {a : Wave B R C} (h : part k a = a) : Finsupp.single p a ∈ space (B := B) (R := R) (C := C) k := by rw [mem_space, flips_single, h]

section Extend

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {k l m n : Kind} {x y z u : Sum (Wave B R C)}

theorem by_one (F G : Sum (Wave B R C) →ₗ[ℂ] N) (h : ∀ p a, part k a = a → F (Finsupp.single p a) = G (Finsupp.single p a)) (hx : x ∈ space k) : F x = G x :=
  by_waves (f := part k) (c := 1) F G (fun p a ha => h p a (by simpa using ha)) x (by simpa using mem_space.1 hx)

theorem by_two (F G : Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] N)
    (h : ∀ p a q b, part k a = a → part l b = b → F (Finsupp.single p a) (Finsupp.single q b) = G (Finsupp.single p a) (Finsupp.single q b)) (hx : x ∈ space k) (hy : y ∈ space l) :
    F x y = G x y :=
  by_one (F x) (G x) (fun q b hb => by_one (F.flip (Finsupp.single q b)) (G.flip (Finsupp.single q b)) (fun p a ha => h p a q b ha hb) hx) hy

theorem by_three (F G : Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] N)
    (h : ∀ p a q b r c, part k a = a → part l b = b → part m c = c →
      F (Finsupp.single p a) (Finsupp.single q b) (Finsupp.single r c) = G (Finsupp.single p a) (Finsupp.single q b) (Finsupp.single r c))
    (hx : x ∈ space k) (hy : y ∈ space l) (hz : z ∈ space m) : F x y z = G x y z :=
  by_two (F x) (G x) (fun q b r c hb hc => by_one ((F.flip (Finsupp.single q b)).flip (Finsupp.single r c)) ((G.flip (Finsupp.single q b)).flip (Finsupp.single r c))
    (fun p a ha => h p a q b r c ha hb hc) hx) hy hz

theorem by_four (F G : Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] N)
    (h : ∀ p a q b r c s d, part k a = a → part l b = b → part m c = c → part n d = d →
      F (Finsupp.single p a) (Finsupp.single q b) (Finsupp.single r c) (Finsupp.single s d) = G (Finsupp.single p a) (Finsupp.single q b) (Finsupp.single r c) (Finsupp.single s d))
    (hx : x ∈ space k) (hy : y ∈ space l) (hz : z ∈ space m) (hu : u ∈ space n) : F x y z u = G x y z u :=
  by_three (F x) (G x) (fun q b r c s d hb hc hd =>
    by_one (((F.flip (Finsupp.single q b)).flip (Finsupp.single r c)).flip (Finsupp.single s d)) (((G.flip (Finsupp.single q b)).flip (Finsupp.single r c)).flip (Finsupp.single s d))
      (fun p a ha => h p a q b r c s d ha hb hc hd) hx) hy hz hu

end Extend

variable (M : Fields B R C) {Kinds : Type*} [Fintype Kinds] (G : Travel Kinds B R C)

/-- A vertex in ordinary numbers. The first line is the one that leaves; what goes into it is a source, and a source for `ψ` makes a row, with `−` as `Undone.row` has it. -/
def plainAll (r p q : Vec) : Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] ℂ :=
  tri (fun χ x y => M.cubic r p q χ.1 x.1 y.1 + (M.meet χ.1 x.2.1 y.2.2 + M.meet χ.1 y.2.1 x.2.2) + (M.meet x.1 χ.2.1 y.2.2 + M.meet y.1 χ.2.1 x.2.2)
      - (M.meet x.1 y.2.1 χ.2.2 + M.meet y.1 x.2.1 χ.2.2))
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

/-- The last vertex in ordinary numbers, where nothing is left to go on. -/
def plainLast (r p q : Vec) : Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] ℂ :=
  tri (fun χ x y => M.cubic r p q χ.1 x.1 y.1 + (M.meet χ.1 x.2.1 y.2.2 + M.meet χ.1 y.2.1 x.2.2) + (M.meet x.1 χ.2.1 y.2.2 + M.meet y.1 χ.2.1 x.2.2)
      + (M.meet x.1 y.2.1 χ.2.2 + M.meet y.1 x.2.1 χ.2.2))
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

@[simp] theorem plainAll_apply (r p q : Vec) (χ x y : Wave B R C) : plainAll M r p q χ x y = M.cubic r p q χ.1 x.1 y.1 + (M.meet χ.1 x.2.1 y.2.2 + M.meet χ.1 y.2.1 x.2.2)
    + (M.meet x.1 χ.2.1 y.2.2 + M.meet y.1 χ.2.1 x.2.2) - (M.meet x.1 y.2.1 χ.2.2 + M.meet y.1 x.2.1 χ.2.2) := rfl

@[simp] theorem plainLast_apply (r p q : Vec) (χ x y : Wave B R C) : plainLast M r p q χ x y = M.cubic r p q χ.1 x.1 y.1 + (M.meet χ.1 x.2.1 y.2.2 + M.meet χ.1 y.2.1 x.2.2)
    + (M.meet x.1 χ.2.1 y.2.2 + M.meet y.1 χ.2.1 x.2.2) + (M.meet x.1 y.2.1 χ.2.2 + M.meet y.1 x.2.1 χ.2.2) := rfl

/-- The wave that leaves: `meet`, then `travel`, for a particle of the kind `k`. -/
def plainSource (p q : Vec) : Wave B R C →ₗ[ℂ] Wave B R C →ₗ[ℂ] Module.Dual ℂ (Wave B R C) where
  toFun x := ((plainAll M (-(p + q)) p q).flip x).flip
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

@[simp] theorem plainSource_apply (p q : Vec) (x y χ : Wave B R C) : plainSource M p q x y χ = plainAll M (-(p + q)) p q χ x y := rfl

def plainLeave (k : Kinds) (p q : Vec) (x y : Wave B R C) : Wave B R C := only G k (travel G (p + q) (plainSource M p q x y))

def plainTwo (k : Kinds) : Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) :=
  on₂ fun p q => (plainSource M p q).compr₂ (Finsupp.lsingle (p + q) ∘ₗ only G k ∘ₗ travel G (p + q))

theorem plainTwo_single (k : Kinds) (p q : Vec) (a b : Wave B R C) : plainTwo M G k (Finsupp.single p a) (Finsupp.single q b) = Finsupp.single (p + q) (plainLeave M G k p q a b) := by
  simp [plainTwo, plainLeave]

/-- A source that says nothing to a part of a wave makes nothing of that part. -/
theorem travel_part (p : Vec) (j : Module.Dual ℂ (Wave B R C)) (k : Kind) (h : match k with
    | .column => (∀ b, j (b, 0, 0) = 0) ∧ ∀ c, j (0, 0, c) = 0
    | .row => (∀ b, j (b, 0, 0) = 0) ∧ ∀ r, j (0, r, 0) = 0
    | .boson => (∀ r, j (0, r, 0) = 0) ∧ ∀ c, j (0, 0, c) = 0) (l : Kinds) : part k (only G l (travel G p j)) = only G l (travel G p j) := by
  have z : ((0 : R × C)) = (0, 0) := rfl
  cases k <;> obtain ⟨h1, h2⟩ := h
  · have e1 : j ∘ₗ LinearMap.inl ℂ B (R × C) = 0 := by ext x; simpa [z] using h1 x
    have e2 : j ∘ₗ LinearMap.inr ℂ B (R × C) ∘ₗ .inr ℂ _ _ = 0 := by ext x; simpa using h2 x
    simp [part, travel, e1, e2]
  · have e1 : j ∘ₗ LinearMap.inl ℂ B (R × C) = 0 := by ext x; simpa [z] using h1 x
    have e2 : j ∘ₗ LinearMap.inr ℂ B (R × C) ∘ₗ .inl ℂ _ _ = 0 := by ext x; simpa using h2 x
    simp [part, travel, e1, e2]
  · have e1 : j ∘ₗ LinearMap.inr ℂ B (R × C) ∘ₗ .inl ℂ _ _ = 0 := by ext x; simpa using h1 x
    have e2 : j ∘ₗ LinearMap.inr ℂ B (R × C) ∘ₗ .inr ℂ _ _ = 0 := by ext x; simpa using h2 x
    simp [part, travel, e1, e2, z]

theorem plainLeave_part (k : Kinds) (p q : Vec) {a b : Kind} {x y : Wave B R C} (hx : part a x = x) (hy : part b y = y) (f : fits [a, b]) :
    part (out [a, b]) (plainLeave M G k p q x y) = plainLeave M G k p q x y := by
  refine travel_part G _ _ _ ?_ k
  cases a <;> cases b <;> try exact absurd f (by decide)
  · simp [of_column hx, of_row hy, out, fermions]
  · simp [of_column hx, of_boson hy, out, fermions]
  · simp [of_row hx, of_column hy, out, fermions]
  · simp [of_row hx, of_boson hy, out, fermions]
  · simp [of_boson hx, of_column hy, out, fermions]
  · simp [of_boson hx, of_row hy, out, fermions]
  · simp [of_boson hx, of_boson hy, out, fermions]

theorem leave_plain (k : Kinds) (p q : Vec) {a b : Kind} {x y : Wave B R C} (hx : part a x = x) (hy : part b y = y) :
    leave₂ (lines M G) k p q x y = if fits [a, b] then (order [a, b] : ℂ) • plainLeave M G k p q x y else 0 := by
  have e : source₂ (theory M) p q x y = (if fits [a, b] then (order [a, b] : ℂ) else 0) • plainSource M p q x y := by
    refine LinearMap.ext fun χ => ?_
    rw [source₂_apply, LinearMap.smul_apply, plainSource_apply, smul_eq_mul]
    change bosons₃ M _ _ _ χ x y + meets M χ x y = _
    cases a <;> cases b
    · simp [of_column hx, of_column hy, fits, fermions]
    · simp [of_column hx, of_row hy, fits, fermions, order]
    · simp [of_column hx, of_boson hy, fits, fermions, order]
    · simp [of_row hx, of_column hy, fits, fermions, order]
    · simp [of_row hx, of_row hy, fits, fermions]
    · simp [of_row hx, of_boson hy, fits, fermions, order]
    · simp [of_boson hx, of_column hy, fits, fermions, order]
    · simp [of_boson hx, of_row hy, fits, fermions, order]
    · simp [of_boson hx, of_boson hy, fits, fermions, order]
  change only G k (travel G _ _) = _
  rw [e, map_smul, map_smul]
  split_ifs
  · rfl
  · simp

theorem leave_three (k : Kinds) (p q r : Vec) {a b c : Kind} {x y z : Wave B R C} (hx : part a x = x) (hy : part b y = y) (hz : part c z = z) (h : ¬(a = .boson ∧ b = .boson ∧ c = .boson)) :
    leave₃ (lines M G) k p q r x y z = 0 := by
  have e : source₃ (theory M) p q r x y z = 0 := by
    refine LinearMap.ext fun χ => ?_
    change M.quartic _ _ _ _ χ.1 x.1 y.1 z.1 = 0
    cases a
    · simp [of_column hx]
    · simp [of_row hx]
    · cases b
      · simp [of_column hy]
      · simp [of_row hy]
      · cases c
        · simp [of_column hz]
        · simp [of_row hz]
        · simp at h
  change only G k (travel G _ _) = _
  rw [e, map_zero, map_zero]

theorem leave_three_part (k : Kinds) (p q r : Vec) (x y z : Wave B R C) : part .boson (leave₃ (lines M G) k p q r x y z) = leave₃ (lines M G) k p q r x y z :=
  travel_part G _ (source₃ (theory M) p q r x y z) .boson ⟨fun r => by change M.quartic _ _ _ _ _ _ _ _ = 0; simp, fun c => by change M.quartic _ _ _ _ _ _ _ _ = 0; simp⟩ k

/-- With ordinary numbers a diagram gives the same up to the signs of its vertices. -/
def plain : Plain (meeting (lines M G)) (space (B := B) (R := R) (C := C)) where
  two k x y := plainTwo M G k x y
  three k x y z := (meeting (lines M G)).three k x y z
  two_mem k a b x hx y hy f := by
    rw [mem_space]
    refine by_two ((plainTwo M G k).compr₂ (flips (part (out [a, b])))) (plainTwo M G k) (fun p u q v hu hv => ?_) hx hy
    rw [LinearMap.compr₂_apply, plainTwo_single, flips_single, plainLeave_part M G k p q hu hv f]
  three_mem k a b c x hx y hy z hz f := by
    rw [mem_space]
    refine by_three (((meeting (lines M G)).three k).compr₂ (LinearMap.llcomp ℂ _ _ _ (flips (part (out [a, b, c]))))) ((meeting (lines M G)).three k)
      (fun p u q v r w hu hv hw => ?_) hx hy hz
    change flips _ ((meeting (lines M G)).three k _ _ _) = _
    rw [meeting_three, flips_single]
    by_cases h : a = .boson ∧ b = .boson ∧ c = .boson
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [show out [Kind.boson, .boson, .boson] = .boson from rfl, leave_three_part]
    · rw [leave_three M G k p q r hu hv hw h, map_zero]
  two_eq k a b x hx y hy := by
    refine (by_two ((meeting (lines M G)).two k) (if fits [a, b] then (order [a, b] : ℂ) • plainTwo M G k else 0) (fun p u q v hu hv => ?_) hx hy).trans (by split_ifs <;> rfl)
    rw [meeting_two, leave_plain M G k p q hu hv]
    split_ifs
    · rw [LinearMap.smul_apply, LinearMap.smul_apply, plainTwo_single, Finsupp.smul_single]
    · simp
  three_eq k a b c x hx y hy z hz := by
    by_cases h : a = .boson ∧ b = .boson ∧ c = .boson
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp [fits, order, fermions]
    · have e : (meeting (lines M G)).three k x y z = 0 := by
        refine (by_three ((meeting (lines M G)).three k) 0 (fun p u q v r w hu hv hw => ?_) hx hy hz).trans rfl
        rw [meeting_three, leave_three M G k p q r hu hv hw h]; simp
      rw [e]; simp

def lastTwo (k : Kinds) : Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] ℂ :=
  on₃ fun r p q => if r + p + q = 0 then plainLast M r p q ∘ₗ only G k else 0

def lastThree (k : Kinds) : Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] Sum (Wave B R C) →ₗ[ℂ] ℂ :=
  on₄ fun s p q r => if s + p + q + r = 0 then bosons₄ M s p q r ∘ₗ only G k else 0

theorem lastTwo_single (k : Kinds) (r p q : Vec) (χ x y : Wave B R C) :
    lastTwo M G k (Finsupp.single r χ) (Finsupp.single p x) (Finsupp.single q y) = if r + p + q = 0 then plainLast M r p q (only G k χ) x y else 0 := by
  rw [lastTwo, on₃_single]; split_ifs <;> rfl

theorem lastThree_single (k : Kinds) (s p q r : Vec) (χ x y z : Wave B R C) :
    lastThree M G k (Finsupp.single s χ) (Finsupp.single p x) (Finsupp.single q y) (Finsupp.single r z)
      = if s + p + q + r = 0 then M.quartic s p q r (G.onlyB k χ.1) x.1 y.1 z.1 else 0 := by
  rw [lastThree, on₄_single]; split_ifs <;> rfl

include M in
theorem all_only (χ : Wave B R C) : ∑ k, only G k χ = χ := (lines M G).P_all χ

/-- The last vertex too. -/
def ending : Ending (action (theory M)) (space (B := B) (R := R) (C := C)) Kinds Kinds where
  two k x y χ := lastTwo M G k χ x y
  three k x y z χ := lastThree M G k χ x y z
  cubic_eq d a b χ hχ x hx y hy := by
    refine (by_three (Waves.three (theory M)) (if closes [d, a, b] then (order [d, a, b] : ℂ) • ∑ k, lastTwo M G k else 0) (fun r u p v q w hu hv hw => ?_) hχ hx hy).trans
      (by split_ifs <;> simp)
    rw [three_single]
    have e : ∑ k, lastTwo M G k (Finsupp.single r u) (Finsupp.single p v) (Finsupp.single q w) = if r + p + q = 0 then plainLast M r p q u v w else 0 := by
      simp only [lastTwo_single]
      split_ifs
      · nth_rewrite 2 [← all_only M G u]
        simp only [map_sum, LinearMap.sum_apply]
      · simp
    have g : (if closes [d, a, b] then (order [d, a, b] : ℂ) • ∑ k, lastTwo M G k else 0) (Finsupp.single r u) (Finsupp.single p v) (Finsupp.single q w)
        = if closes [d, a, b] then (order [d, a, b] : ℂ) * (if r + p + q = 0 then plainLast M r p q u v w else 0) else 0 := by
      rw [← e]; split_ifs <;> simp
    rw [g]
    by_cases z : r + p + q = 0
    · simp only [z, ite_true]
      change bosons₃ M _ _ _ u v w + meets M u v w = _
      cases d <;> cases a <;> cases b <;>
        simp [closes, fermions, order, of_column, of_row, of_boson, *]
    · simp [z]
  quartic_eq d a b c χ hχ x hx y hy z hz := by
    refine (by_four (Waves.four (theory M)) (if closes [d, a, b, c] then (order [d, a, b, c] : ℂ) • ∑ k, lastThree M G k else 0) (fun s t p u q v r w ht hu hv hw => ?_) hχ hx hy hz).trans
      (by split_ifs <;> simp)
    rw [four_single]
    have e : ∑ k, lastThree M G k (Finsupp.single s t) (Finsupp.single p u) (Finsupp.single q v) (Finsupp.single r w)
        = if s + p + q + r = 0 then M.quartic s p q r t.1 u.1 v.1 w.1 else 0 := by
      simp only [lastThree_single]
      split_ifs
      · nth_rewrite 2 [← G.allB t.1]
        simp only [map_sum, LinearMap.sum_apply]
      · simp
    have g : (if closes [d, a, b, c] then (order [d, a, b, c] : ℂ) • ∑ k, lastThree M G k else 0) (Finsupp.single s t) (Finsupp.single p u) (Finsupp.single q v) (Finsupp.single r w)
        = if closes [d, a, b, c] then (order [d, a, b, c] : ℂ) * (if s + p + q + r = 0 then M.quartic s p q r t.1 u.1 v.1 w.1 else 0) else 0 := by
      rw [← e]; split_ifs <;> simp
    rw [g]
    by_cases m : s + p + q + r = 0
    · simp only [m, ite_true]
      change M.quartic _ _ _ _ t.1 u.1 v.1 w.1 = _
      by_cases h : d = .boson ∧ a = .boson ∧ b = .boson ∧ c = .boson
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        simp [closes, order, fermions]
      · have zero : M.quartic s p q r t.1 u.1 v.1 w.1 = 0 := by
          have none : ∀ {k : Kind} {x : Wave B R C}, part k x = x → k ≠ .boson → x.1 = 0 := by
            intro k x hx hk; cases k
            · exact (of_column hx).1
            · exact (of_row hx).1
            · exact absurd rfl hk
          by_cases h1 : d = .boson
          · by_cases h2 : a = .boson
            · by_cases h3 : b = .boson
              · simp [none hw fun h4 => h ⟨h1, h2, h3, h4⟩]
              · simp [none hv h3]
            · simp [none hu h2]
          · simp [none ht h1]
        rw [zero]; simp
    · simp [m]

/-! ### The lab's sum -/

variable {ι : Type*} [LinearOrder ι] (p : ι → Vec) (w : ι → Wave B R C)

/-- `lineOf` of the code: the wave that leaves a diagram, vertex by vertex, in ordinary numbers. -/
def number : Tree ι Kinds Kinds → Wave B R C
  | .leaf i => w i
  | .two k a b => plainLeave M G k (a.momentum p) (b.momentum p) (number a) (number b)
  | .three k a b c => leave₃ (lines M G) k (a.momentum p) (b.momentum p) (c.momentum p) (number a) (number b) (number c)

/-- A whole diagram: its last vertex with the wave of the line `n`. -/
def close (n : ι) : Tree ι Kinds Kinds → ℂ
  | .leaf _ => 0
  | .two k a b => plainLast M (p n) (a.momentum p) (b.momentum p) (only G k (w n)) (number M G p w a) (number M G p w b)
  | .three k a b c => M.quartic (p n) (a.momentum p) (b.momentum p) (c.momentum p) (G.onlyB k (w n).1) (number M G p w a).1 (number M G p w b).1 (number M G p w c).1

omit [LinearOrder ι] in
theorem line_number (t : Tree ι Kinds Kinds) : (plain M G).line (outer p w) t = Finsupp.single (t.momentum p) (number M G p w t) := by
  induction t with
  | leaf i => rfl
  | two k a b ha hb => rw [Plain.line, ha, hb]; exact plainTwo_single M G k _ _ _ _
  | three k a b c ha hb hc => rw [Plain.line, ha, hb, hc]; exact meeting_three (lines M G) k _ _ _ _ _ _

omit [LinearOrder ι] in
theorem finish_close (n : ι) (t : Tree ι Kinds Kinds) (zero : p n + t.momentum p = 0) : finish (plain M G) (ending M G) (outer p w) n t = close M G p w n t := by
  cases t with
  | leaf i => rfl
  | two k a b =>
    rw [finish, line_number, line_number]
    refine (lastTwo_single M G k _ _ _ _ _ _).trans ?_
    rw [ite_eq_left (by rw [add_assoc]; exact zero)]; rfl
  | three k a b c =>
    rw [finish, line_number, line_number, line_number]
    refine (lastThree_single M G k _ _ _ _ _ _ _ _).trans ?_
    rw [ite_eq_left (by rw [add_assoc, add_assoc, ← add_assoc (a.momentum p)]; exact zero)]; rfl

/-- **The lab's amplitude is that of the Lagrangian.** Take any Lagrangian of bosons and fermions of the form in `Fields`, outer waves with momenta that add up to 0, and no line inside that is
itself a free particle. Then the sum that the lab makes, over its list of diagrams, each in ordinary numbers and with its one sign, is the part of the action, at the solution of the field
equations, that goes with all outer lines together. -/
theorem lab_sum {N : Finset ι} {n : ι} (hn : n ∈ N) (kinds : ι → Kind) (hw : ∀ i, part (kinds i) (w i) = w i) {odd : Finset ι} (hodd : ∀ i, i ∈ odd ↔ kinds i ≠ .boson)
    (zero : ∑ i ∈ N, p i = 0) (h : ∀ S ⊆ N, 2 ≤ S.card → 2 ≤ (N \ S).card → Undone M G (∑ i ∈ S, p i)) :
    Answers (action (theory M)) odd N (outer p w) (total (meeting (lines M G)) odd (outer p w)) ∧
    together (action (theory M)) odd N (total (meeting (lines M G)) odd (outer p w)) = ((diagrams kinds N n).map fun t => (sign kinds t n : ℂ) * close M G p w n t).sum := by
  have hf : ∀ i, Matter.flip (w i) = (-1 : ℂ) ^ count odd {i} • w i := fun i => by
    rw [count_single]
    have hi := hw i
    cases e : kinds i <;> rw [e] at hi
    · rw [ite_eq_left ((hodd i).2 (by simp [e]))]; simp [Prod.ext_iff, of_column hi]
    · rw [ite_eq_left ((hodd i).2 (by simp [e]))]; simp [Prod.ext_iff, of_row hi]
    · rw [ite_eq_right (fun h => (hodd i).1 h e)]; simp [Prod.ext_iff, of_boson hi]
  have a := lab_amplitude (lines M G) odd p w hf (inside M G h) zero hn
  refine ⟨a.1, ?_⟩
  have hf' : ∀ i, (meeting (lines M G)).flip (outer p w i) = (-1 : ℂ) ^ count odd {i} • outer p w i := fun i => by
    rw [Waves.outer, show (meeting (lines M G)).flip = flips Matter.flip from rfl, flips_single, hf, Finsupp.smul_single]
  rw [amplitude_code (plain M G) (ending M G) (outer := kinds) (w := outer p w) (fun i => single_mem (hw i)) hodd n hf' (undoes (lines M G) odd p w (inside M G h)) hn]
  refine congrArg _ (Multiset.map_congr rfl fun t ht => ?_)
  have m := (Multiset.mem_filter.1 ht).1
  rw [finish_close]
  rw [momentum_eq p (mem_trees.1 m).1, (mem_trees.1 m).2.2, add_comm, ← zero, ← sum_sdiff (singleton_subset_iff.2 hn), sum_singleton]

end

end QMKitChecks.Diagrams
