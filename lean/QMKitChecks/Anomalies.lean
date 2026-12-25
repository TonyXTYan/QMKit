/-
`anomalies` in `js/gauge.js`: which sums over the fermions have to be 0 for a gauge group with any number of simple factors and U(1)s, and that no other sum is needed.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Which anomalies there are

A field with charges under several groups has one state for each choice of a state in each of them, and a generator of the whole group acts on it as `X₁ ⊗ 1 ⊗ … + 1 ⊗ X₂ ⊗ … + q`.
A triangle diagram with three gauge bosons gives `tr X{Y, Z}` over all left-handed fermions, one with two gravitons gives `tr X`. That these have to vanish is where this file starts.

* `tr_both`, `sq_both`, `cube_both` : the traces of `X`, `X²` and `X³` on a product of two representations, for any matrices.
* `line_field`, `square_field`, `cube_field` : on a field with any number of simple factors and a charge `q`, in which `tr X = 0` for each simple one, `tr X³` is
  `D (Σ tr Xᵢ³/dᵢ + 3 q Σ tr Xᵢ²/dᵢ + q³)`, where `D` counts all states and `dᵢ` those of one factor. Nothing joins two or three simple factors.
* `triangle_iff_cube` : all triangles vanish exactly if the cube of every generator has no trace.
* `conditions_iff`, `free_iff` : **the list is complete.** For any number of fields, simple factors and U(1)s, all triangles vanish exactly if the sums that the code calls `cubic`, `mixed` and
  `charges` are 0, and `gravity_iff` says the same of `gravity`.
* `conj_cube`, `beside_conj` : a conjugate representation has the opposite cube, so fermions that come with their conjugates bring nothing.
* `real_cube` : a representation that is equivalent to its conjugate has no cube.
-/

namespace QMKitChecks.Anomalies

open Matrix
open scoped Kronecker

variable {K : Type*} [Field K]

section products

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (X : Matrix m m K) (Y : Matrix n n K)

theorem kron_line : trace (X ⊗ₖ (1 : Matrix n n K) + (1 : Matrix m m K) ⊗ₖ Y) = trace X * Fintype.card n + Fintype.card m * trace Y := by
  simp only [trace_add, trace_kronecker, trace_one]

theorem kron_square : trace ((X ⊗ₖ (1 : Matrix n n K) + (1 : Matrix m m K) ⊗ₖ Y) * (X ⊗ₖ 1 + 1 ⊗ₖ Y)) =
    trace (X * X) * Fintype.card n + 2 * (trace X * trace Y) + Fintype.card m * trace (Y * Y) := by
  simp only [add_mul, mul_add, ← mul_kronecker_mul, trace_add, trace_kronecker, trace_one, mul_one, one_mul]
  ring

theorem kron_cube : trace ((X ⊗ₖ (1 : Matrix n n K) + (1 : Matrix m m K) ⊗ₖ Y) * (X ⊗ₖ 1 + 1 ⊗ₖ Y) * (X ⊗ₖ 1 + 1 ⊗ₖ Y)) =
    trace (X * X * X) * Fintype.card n + 3 * (trace (X * X) * trace Y) + 3 * (trace X * trace (Y * Y)) + Fintype.card m * trace (Y * Y * Y) := by
  simp only [add_mul, mul_add, ← mul_kronecker_mul, trace_add, trace_kronecker, trace_one, mul_one, one_mul]
  ring

omit [DecidableEq m] [DecidableEq n] in
theorem blocks_cube : trace (fromBlocks X 0 0 Y * fromBlocks X 0 0 Y * fromBlocks X 0 0 Y) = trace (X * X * X) + trace (Y * Y * Y) := by
  simp [fromBlocks_multiply, trace, Fintype.sum_sum_type]

omit [DecidableEq m] in
theorem neg_square : trace (-Xᵀ * -Xᵀ) = trace (X * X) := by
  rw [neg_mul_neg, ← transpose_mul, trace_transpose]

omit [DecidableEq m] in
theorem neg_cube : trace (-Xᵀ * -Xᵀ * -Xᵀ) = -trace (X * X * X) := by
  rw [neg_mul_neg, ← transpose_mul, mul_neg, ← transpose_mul, trace_neg, trace_transpose, Matrix.mul_assoc]

end products

/-- What one generator does to a finite set of states. -/
structure Act (K : Type*) where
  /-- the states -/
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  /-- the matrix of the generator -/
  X : Matrix ι ι K

attribute [instance] Act.fin Act.dec

namespace Act

/-- How many states. -/
def dim (A : Act K) : K := Fintype.card A.ι
/-- `tr X`. -/
def line (A : Act K) : K := trace A.X
/-- `tr X²`. -/
def square (A : Act K) : K := trace (A.X * A.X)
/-- `tr X³`. -/
def cube (A : Act K) : K := trace (A.X * A.X * A.X)

/-- A field with charges under two groups: `X ⊗ 1 + 1 ⊗ Y`. -/
def both (A B : Act K) : Act K := ⟨A.ι × B.ι, A.X ⊗ₖ (1 : Matrix B.ι B.ι K) + (1 : Matrix A.ι A.ι K) ⊗ₖ B.X⟩

/-- A charge under a U(1) alone. -/
def charge (q : K) : Act K := ⟨Unit, fun _ _ => q⟩

/-- Two fields beside each other. -/
def beside (A B : Act K) : Act K := ⟨A.ι ⊕ B.ι, fromBlocks A.X 0 0 B.X⟩

/-- The conjugate representation, in which the antiparticles are. -/
def conj (A : Act K) : Act K := ⟨A.ι, -A.Xᵀ⟩

/-- A field with charges under every group of a list, and `q` under the U(1)s together. -/
def field (q : K) : List (Act K) → Act K
  | [] => charge q
  | A :: l => both A (field q l)

theorem dim_both (A B : Act K) : (both A B).dim = A.dim * B.dim :=
  (congrArg _ (Fintype.card_prod A.ι B.ι)).trans (Nat.cast_mul _ _)

theorem tr_both (A B : Act K) : (both A B).line = A.line * B.dim + A.dim * B.line := kron_line A.X B.X

theorem sq_both (A B : Act K) : (both A B).square = A.square * B.dim + 2 * (A.line * B.line) + A.dim * B.square := kron_square A.X B.X

theorem cube_both (A B : Act K) :
    (both A B).cube = A.cube * B.dim + 3 * (A.square * B.line) + 3 * (A.line * B.square) + A.dim * B.cube := kron_cube A.X B.X

@[simp] theorem dim_charge (q : K) : (charge q).dim = 1 := Nat.cast_one
@[simp] theorem line_charge (q : K) : (charge q).line = q := by
  change ∑ _i : Unit, q = q
  simp
@[simp] theorem square_charge (q : K) : (charge q).square = q ^ 2 := by
  change ∑ _i : Unit, ∑ _j : Unit, q * q = q ^ 2
  simp [sq]
@[simp] theorem cube_charge (q : K) : (charge q).cube = q ^ 3 := by
  change ∑ _i : Unit, ∑ _j : Unit, (∑ _k : Unit, q * q) * q = q ^ 3
  simp [pow_succ]

theorem cube_beside (A B : Act K) : (beside A B).cube = A.cube + B.cube := blocks_cube A.X B.X

theorem conj_line (A : Act K) : (conj A).line = -A.line := (trace_neg _).trans (congrArg _ (trace_transpose _))

theorem conj_square (A : Act K) : (conj A).square = A.square := neg_square A.X

/-- The conjugate has the opposite cube. -/
theorem conj_cube (A : Act K) : (conj A).cube = -A.cube := neg_cube A.X

/-- Fermions that come with their conjugates, such as those whose left- and right-handed parts have the same charges, bring no anomaly. -/
theorem beside_conj (A : Act K) : (beside A (conj A)).cube = 0 := by rw [cube_beside, conj_cube, add_neg_cancel]

/-- A representation that a change of basis turns into its conjugate has no cube: `real` and `pseudoreal` ones, so all of SU(2), SO(2n + 1), SO(4n), Sp(2n), G₂, F₄, E₇ and E₈, and every adjoint. -/
theorem real_cube [CharZero K] (A : Act K) (S T : Matrix A.ι A.ι K) (h : T * S = 1) (same : S * A.X * T = -A.Xᵀ) : A.cube = 0 := by
  have e : (conj A).cube = A.cube := by
    change trace (-A.Xᵀ * -A.Xᵀ * -A.Xᵀ) = trace (A.X * A.X * A.X)
    rw [← same, show S * A.X * T * (S * A.X * T) * (S * A.X * T) = S * (A.X * (T * S) * A.X * (T * S) * A.X * T) by simp only [Matrix.mul_assoc], h, trace_mul_comm]
    simp only [Matrix.mul_assoc, h, Matrix.mul_one]
  have := conj_cube A
  rw [e] at this
  have two : (2 : K) * A.cube = 0 := by linear_combination this
  simpa using two

/-! ## Any number of factors -/

theorem dim_field (q : K) (l : List (Act K)) : (field q l).dim = (l.map dim).prod := by
  induction l with
  | nil => simp [field]
  | cons A l ih => simp [field, dim_both, ih]

theorem line_field (q : K) (l : List (Act K)) (h : ∀ A ∈ l, A.line = 0) : (field q l).line = (field q l).dim * q := by
  induction l with
  | nil => simp [field]
  | cons A l ih =>
    rw [field, tr_both, dim_both, ih fun B hB => h B (List.mem_cons_of_mem _ hB), h A List.mem_cons_self]
    ring

/-- `tr X²` over all states of a field: what `index` counts for each group, once for each state of the other groups. -/
theorem square_field (q : K) (l : List (Act K)) (h : ∀ A ∈ l, A.line = 0) (d : ∀ A ∈ l, A.dim ≠ 0) :
    (field q l).square = (field q l).dim * ((l.map fun A => A.square / A.dim).sum + q ^ 2) := by
  induction l with
  | nil => simp [field]
  | cons A l ih =>
    have hA := h A List.mem_cons_self
    have dA := d A List.mem_cons_self
    rw [field, sq_both, dim_both, ih (fun B hB => h B (List.mem_cons_of_mem _ hB)) fun B hB => d B (List.mem_cons_of_mem _ hB), hA, List.map_cons, List.sum_cons]
    field_simp
    ring

/-- **`tr X³` over all states of a field.** No term has two different simple groups in it. -/
theorem cube_field (q : K) (l : List (Act K)) (h : ∀ A ∈ l, A.line = 0) (d : ∀ A ∈ l, A.dim ≠ 0) :
    (field q l).cube = (field q l).dim * ((l.map fun A => A.cube / A.dim).sum + 3 * q * (l.map fun A => A.square / A.dim).sum + q ^ 3) := by
  induction l with
  | nil => simp [field]
  | cons A l ih =>
    have hA := h A List.mem_cons_self
    have dA := d A List.mem_cons_self
    have hl : ∀ B ∈ l, B.line = 0 := fun B hB => h B (List.mem_cons_of_mem _ hB)
    rw [field, cube_both, dim_both, ih hl fun B hB => d B (List.mem_cons_of_mem _ hB), line_field q l hl, hA, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    field_simp
    ring

end Act

/-! ## From cubes to triangles -/

section triangles

variable [CharZero K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A triangle with three generators, in both directions. -/
def triangle (ρ : V →ₗ[K] Matrix ι ι K) (x y z : V) : K := trace (ρ x * (ρ y * ρ z + ρ z * ρ y))

/-- All triangles vanish exactly if no generator has a cube with a trace. -/
theorem triangle_iff_cube (ρ : V →ₗ[K] Matrix ι ι K) : (∀ x y z, triangle ρ x y z = 0) ↔ ∀ x, trace (ρ x * ρ x * ρ x) = 0 := by
  constructor
  · intro h x
    have := h x x x
    simp only [triangle, mul_add, trace_add, ← mul_assoc] at this
    have two : (2 : K) * trace (ρ x * ρ x * ρ x) = 0 := by linear_combination this
    simpa using two
  · intro h x y z
    have r (a b c : V) : trace (ρ a * ρ b * ρ c) = trace (ρ b * ρ c * ρ a) := (trace_mul_cycle _ _ _).trans (trace_mul_cycle _ _ _)
    have e := h (x + y + z)
    have e1 := h (x + y)
    have e2 := h (y + z)
    have e3 := h (x + z)
    simp only [map_add, add_mul, mul_add, trace_add] at e e1 e2 e3
    simp only [triangle, mul_add, trace_add, ← mul_assoc]
    have six : (3 : K) * (trace (ρ x * ρ y * ρ z) + trace (ρ x * ρ z * ρ y)) = 0 := by
      linear_combination e - e1 - e2 - e3 + h x + h y + h z + (r x y z) + (r x z y) - (r z x y) - (r y x z)
    simpa using six

end triangles

/-! ## The list of conditions -/

section conditions

variable [CharZero K] {F S U : Type*} [Fintype F] [Fintype S] [Fintype U] [DecidableEq S] [DecidableEq U]
  {G : S → Type*} [∀ i, Zero (G i)]

/-- A cubic form in any number of variables is 0 everywhere only if every coefficient is. -/
theorem cubic_form (t : U → U → U → K) (s1 : ∀ a b c, t a b c = t b a c) (s2 : ∀ a b c, t a b c = t a c b)
    (h : ∀ y : U → K, ∑ a, ∑ b, ∑ c, t a b c * (y a * y b * y c) = 0) (a b c : U) : t a b c = 0 := by
  set T : (U → K) → (U → K) → (U → K) → K := fun x y z => ∑ a, ∑ b, ∑ c, t a b c * (x a * y b * z c) with hT
  have add1 (x x' y z) : T (x + x') y z = T x y z + T x' y z := by
    simp only [hT, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [Pi.add_apply]; ring
  have sw1 (x y z) : T x y z = T y x z := by
    simp only [hT]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [s1 b a c]; ring
  have sw2 (x y z) : T x y z = T x z y := by
    simp only [hT]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [s2 a c b]; ring
  have add2 (x y y' z) : T x (y + y') z = T x y z + T x y' z := by rw [sw1, add1, sw1 y, sw1 y']
  have add3 (x y z z') : T x y (z + z') = T x y z + T x y z' := by rw [sw2, add2, sw2 x z, sw2 x z']
  have zero (x) : T x x x = 0 := h x
  have all (x y z) : T x y z = 0 := by
    have e := zero (x + y + z)
    have e1 := zero (x + y)
    have e2 := zero (y + z)
    have e3 := zero (x + z)
    simp only [add1, add2, add3, zero] at e e1 e2 e3
    have six : (6 : K) * T x y z = 0 := by
      linear_combination e - e1 - e2 - e3 + sw2 x y z + 2 * sw1 x y z + 2 * sw1 x z y + sw2 y x z + 0 * sw1 z x y + (sw2 z x y) + 2 * sw2 x y z
    simpa using six
  have := all (Pi.single a 1) (Pi.single b 1) (Pi.single c 1)
  simpa [hT, Pi.single_apply] using this

/-- **The conditions that the code goes through are all there are.** Each field `f` comes `n f` times, has `D f` states and the charge `q f a` under each U(1). Of each simple factor `i` it has a
representation with `d f i` states, `tr X² = T κ(X)` and `tr X³ = A c(X)`, where `κ` and `c` belong to the group. By `Act.cube_field` its `tr X³` is what stands behind `n f` here. Over all
fermions that adds up to 0 for every generator exactly if the sums of `A`, of `T q` and of `q q′ q″` are 0, each over states. A group whose `c` is 0, such as SU(2), has no first condition. -/
theorem conditions_iff (n D : F → K) (d A T : F → S → K) (q : F → U → K) (κ c : (i : S) → G i → K)
    (κ0 : ∀ i, κ i 0 = 0) (c0 : ∀ i, c i 0 = 0) (κne : ∀ i, ∃ x, κ i x ≠ 0) :
    (∀ (x : (i : S) → G i) (y : U → K), ∑ f, n f * (D f * (∑ i, A f i * c i (x i) / d f i + 3 * (∑ a, q f a * y a) * ∑ i, T f i * κ i (x i) / d f i + (∑ a, q f a * y a) ^ 3)) = 0) ↔
      (∀ i, (∃ x, c i x ≠ 0) → ∑ f, n f * (A f i * (D f / d f i)) = 0) ∧ (∀ i a, ∑ f, n f * (T f i * q f a * (D f / d f i)) = 0) ∧
        ∀ a b c, ∑ f, n f * (q f a * q f b * q f c * D f) = 0 := by
  have expand (x : (i : S) → G i) (y : U → K) :
      ∑ f, n f * (D f * (∑ i, A f i * c i (x i) / d f i + 3 * (∑ a, q f a * y a) * ∑ i, T f i * κ i (x i) / d f i + (∑ a, q f a * y a) ^ 3)) =
        ∑ i, (∑ f, n f * (A f i * (D f / d f i))) * c i (x i) + ∑ i, ∑ a, (∑ f, n f * (T f i * q f a * (D f / d f i))) * (3 * y a * κ i (x i)) +
          ∑ a, ∑ b, ∑ e, (∑ f, n f * (q f a * q f b * q f e * D f)) * (y a * y b * y e) := by
    have one : ∑ i, (∑ f, n f * (A f i * (D f / d f i))) * c i (x i) = ∑ f, ∑ i, n f * (A f i * (D f / d f i)) * c i (x i) := by
      simp only [Finset.sum_mul]; exact Finset.sum_comm
    have two : ∑ i, ∑ a, (∑ f, n f * (T f i * q f a * (D f / d f i))) * (3 * y a * κ i (x i)) = ∑ f, ∑ i, ∑ a, n f * (T f i * q f a * (D f / d f i)) * (3 * y a * κ i (x i)) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]; exact Finset.sum_comm
    have three : ∑ a, ∑ b, ∑ e, (∑ f, n f * (q f a * q f b * q f e * D f)) * (y a * y b * y e) = ∑ f, ∑ a, ∑ b, ∑ e, n f * (q f a * q f b * q f e * D f) * (y a * y b * y e) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_congr rfl fun a _ => (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans Finset.sum_comm]; exact Finset.sum_comm
    rw [one, two, three, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h1 : ∑ i, n f * (A f i * (D f / d f i)) * c i (x i) = n f * D f * ∑ i, A f i * c i (x i) / d f i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, ∑ a, n f * (T f i * q f a * (D f / d f i)) * (3 * y a * κ i (x i)) = n f * D f * (3 * (∑ a, q f a * y a) * ∑ i, T f i * κ i (x i) / d f i) := by
      rw [mul_assoc 3, Finset.sum_mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : ∑ a, ∑ b, ∑ e, n f * (q f a * q f b * q f e * D f) * (y a * y b * y e) = n f * D f * (∑ a, q f a * y a) ^ 3 := by
      rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    rw [h1, h2, h3]; ring
  simp only [expand]
  constructor
  · intro h
    have first (i) (x : G i) : (∑ f, n f * (A f i * (D f / d f i))) * c i x = 0 := by
      have := h (Pi.single i x) 0
      simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] at this
      rwa [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, c0, mul_zero]) (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same] at this
    have last : ∀ a b e, ∑ f, n f * (q f a * q f b * q f e * D f) = 0 := by
      refine cubic_form _ (fun a b e => Finset.sum_congr rfl fun f _ => by ring) (fun a b e => Finset.sum_congr rfl fun f _ => by ring) fun y => ?_
      have := h 0 y
      simpa only [Pi.zero_apply, κ0, c0, mul_zero, Finset.sum_const_zero, zero_add] using this
    refine ⟨fun i ⟨x, hx⟩ => (mul_eq_zero.1 (first i x)).resolve_right hx, fun i a => ?_, last⟩
    obtain ⟨x, hx⟩ := κne i
    have := h (Pi.single i x) (Pi.single a 1)
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, c0, mul_zero]) (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, first i x,
      Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj, κ0]) (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same,
      Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (fun hi => absurd (Finset.mem_univ a) hi), Pi.single_eq_same] at this
    simp only [last, zero_mul, Finset.sum_const_zero, add_zero, zero_add, mul_one] at this
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero (by norm_num) hx)
  · rintro ⟨h1, h2, h3⟩ x y
    simp only [h2, h3, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hc : ∃ x, c i x ≠ 0
    · rw [h1 i hc, zero_mul]
    · push Not at hc
      rw [hc, mul_zero]

omit [CharZero K] in
/-- The same for `tr X`, which has to vanish where gravity is: only the U(1)s count, and each on its own. -/
theorem gravity_iff (n D : F → K) (q : F → U → K) : (∀ y : U → K, ∑ f, n f * (D f * ∑ a, q f a * y a) = 0) ↔ ∀ a, ∑ f, n f * (q f a * D f) = 0 := by
  have expand (y : U → K) : ∑ f, n f * (D f * ∑ a, q f a * y a) = ∑ a, (∑ f, n f * (q f a * D f)) * y a := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun f _ => by ring
  simp only [expand]
  constructor
  · intro h a
    have := h (Pi.single a 1)
    rwa [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (fun hi => absurd (Finset.mem_univ a) hi), Pi.single_eq_same, mul_one] at this
  · intro h y
    exact Finset.sum_eq_zero fun a _ => by rw [h a, zero_mul]

/-- **The verdict, from the matrices on.** `rep f i x` is what the generator `x` of the simple factor `i` does to the field `f`. All triangles over all fermions vanish, for every generator of the
whole group, exactly if the code's sums do. -/
theorem free_iff (n : F → K) (rep : F → (i : S) → G i → Act K) (A T : F → S → K) (q : F → U → K) (κ c : (i : S) → G i → K)
    (κ0 : ∀ i, κ i 0 = 0) (c0 : ∀ i, c i 0 = 0) (κne : ∀ i, ∃ x, κ i x ≠ 0) (d : F → S → K) (hd : ∀ f i x, (rep f i x).dim = d f i) (d0 : ∀ f i, d f i ≠ 0)
    (traceless : ∀ f i x, (rep f i x).line = 0) (sq : ∀ f i x, (rep f i x).square = T f i * κ i x) (cu : ∀ f i x, (rep f i x).cube = A f i * c i x) :
    (∀ (x : (i : S) → G i) (y : U → K), ∑ f, n f * (Act.field (∑ a, q f a * y a) (Finset.univ.toList.map fun i => rep f i (x i))).cube = 0) ↔
      (∀ i, (∃ x, c i x ≠ 0) → ∑ f, n f * (A f i * ((∏ j, d f j) / d f i)) = 0) ∧ (∀ i a, ∑ f, n f * (T f i * q f a * ((∏ j, d f j) / d f i)) = 0) ∧
        ∀ a b c, ∑ f, n f * (q f a * q f b * q f c * ∏ j, d f j) = 0 := by
  rw [← conditions_iff n (fun f => ∏ j, d f j) d A T q κ c κ0 c0 κne]
  refine forall₂_congr fun x y => ?_
  have one (f : F) : (Act.field (∑ a, q f a * y a) (Finset.univ.toList.map fun i => rep f i (x i))).cube =
      (∏ j, d f j) * (∑ i, A f i * c i (x i) / d f i + 3 * (∑ a, q f a * y a) * ∑ i, T f i * κ i (x i) / d f i + (∑ a, q f a * y a) ^ 3) := by
    rw [Act.cube_field _ _ (by simp [traceless]) (by simp [hd, d0]), Act.dim_field]
    simp only [List.map_map, Function.comp_def, hd, sq, cu, Finset.prod_map_toList, Finset.sum_map_toList]
  simp only [one]

end conditions

end QMKitChecks.Anomalies
