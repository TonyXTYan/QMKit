/-
Colour in `demos/parts/feynman.js`: the tables `T` and `F` are the generators and structure constants of SU(3), and what `crossed`, `colourOf` and `colourTable` make of them.
-/
import Mathlib.Analysis.Real.Sqrt
import QMKitChecks.GaugeField

/-!
# The colours of quarks and gluons

The two tables of the code are copied here entry by entry, with colours and gluons counted from 0. Statements about them are checked entry by entry in exact numbers
`a + b√3 + c i + d i√3` with rational `a, b, c, d`, and carried over to ℂ.

* `hermitian`, `traceless`, `norm` : `T^a† = T^a`, `tr T^a = 0`, `tr T^aT^b = ½ δ^ab`.
* `algebra` : `[T^a, T^b] = i f^abc T^c` with the code's `F`, and `f_listed`, `f_other` : `f^abc` is the listed number for the 54 triples of `F`, each of which is there once (`once`), and 0 for the others.
* `f_swap`, `f_swap'`, `f_turn` : `f` changes its sign when two of its indices are swapped.
* `jacobi` : `f^abe f^ecd + f^bce f^ead + f^cae f^ebd = 0`. It holds for any matrices with the two properties `norm` and `algebra`.
* `casimir_quark`, `casimir_gluon`, `fierz` : `T^aT^a = 4/3`, `f^acd f^bcd = 3 δ^ab`, `T^a_ij T^a_kl = ½ (δ_il δ_jk − ⅓ δ_ij δ_kl)`.
* `complete`, `gluons_turn` : the eight `T^a` span all traceless matrices, so a gauge transformation of SU(3) takes eight real gluon fields to eight real gluon fields.
* `crossed_eq`, `toGluon_eq`, `toQuark_eq`, `toAntiquark_eq` : what the loops of `crossed` and `colourOf` add up: `f^abc A_a B_b`, `r T^a q`, `g_a T^a q` and `r T^a g_a`.
* `quark_quark`, `quarks_to_gluons`, `four_gluons` : the entries of `colourTable`, summed over all colours: 2 and −2/3 for four quarks, 16/3, −2/3, 12 and ±6i for two quarks and two gluons,
  72 and ±36 for four gluons.
-/

namespace QMKitChecks.Colour

open Matrix GaugeField

/-! ## The tables -/

section tables

variable {S S' : Type*} [CommRing S] [CommRing S']

/-- `T` in the code: the entries of `T^a` that are not 0, as row, column, value. `h`, `r` and `i` stand for `1/2`, `1/√3` and the imaginary unit. -/
def generators (h r i : S) : Fin 8 → List (Fin 3 × Fin 3 × S) :=
  ![[(0, 1, h), (1, 0, h)], [(0, 1, -(h * i)), (1, 0, h * i)], [(0, 0, h), (1, 1, -h)], [(0, 2, h), (2, 0, h)],
    [(0, 2, -(h * i)), (2, 0, h * i)], [(1, 2, h), (2, 1, h)], [(1, 2, -(h * i)), (2, 1, h * i)], [(0, 0, r * h), (1, 1, r * h), (2, 2, -r)]]

/-- The nine numbers that `F` is made from. `h` and `q` stand for `1/2` and `√3/2`. -/
def nine (h q : S) : List (Fin 8 × Fin 8 × Fin 8 × S) :=
  [(0, 1, 2, 1), (0, 3, 6, h), (0, 4, 5, -h), (1, 3, 5, h), (1, 4, 6, h), (2, 3, 4, h), (2, 5, 6, -h), (3, 4, 7, q), (5, 6, 7, q)]

/-- `F` in the code: all six orders of each, with their signs. -/
def orders (l : List (Fin 8 × Fin 8 × Fin 8 × S)) : List (Fin 8 × Fin 8 × Fin 8 × S) :=
  l.flatMap fun (a, b, c, v) => [(a, b, c, v), (b, c, a, v), (c, a, b, v), (b, a, c, -v), (a, c, b, -v), (c, b, a, -v)]

/-- The matrix that a list of entries stands for. -/
def matrixOf (l : List (Fin 3 × Fin 3 × S)) : Matrix (Fin 3) (Fin 3) S := fun i j => (l.map fun e => if e.1 = i ∧ e.2.1 = j then e.2.2 else 0).sum

/-- What a list of triples has to say about `a, b, c`: 0 if it is not there. -/
def valueOf (l : List (Fin 8 × Fin 8 × Fin 8 × S)) (a b c : Fin 8) : S := (l.map fun e => if e.1 = a ∧ e.2.1 = b ∧ e.2.2.1 = c then e.2.2.2 else 0).sum

/-- The first triple that fits. -/
def firstOf : List (Fin 8 × Fin 8 × Fin 8 × S) → Fin 8 → Fin 8 → Fin 8 → S
  | [], _, _, _ => 0
  | (x, y, z, v) :: l, a, b, c => bif x == a && (y == b && z == c) then v else firstOf l a b c

theorem valueOf_absent (l : List (Fin 8 × Fin 8 × Fin 8 × S)) (a b c : Fin 8) (h : (a, b, c) ∉ l.map fun e => (e.1, e.2.1, e.2.2.1)) : valueOf l a b c = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have : ¬(e.1 = a ∧ e.2.1 = b ∧ e.2.2.1 = c) := fun ⟨h1, h2, h3⟩ => h.1 (by rw [h1, h2, h3])
    simpa [valueOf, this] using ih h.2

/-- If each triple is there at most once, the sum has at most one term, the first that fits. -/
theorem valueOf_eq_first (l : List (Fin 8 × Fin 8 × Fin 8 × S)) (once : (l.map fun e => (e.1, e.2.1, e.2.2.1)).Nodup) (a b c : Fin 8) : valueOf l a b c = firstOf l a b c := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨x, y, z, v⟩ := e
    rw [List.map_cons, List.nodup_cons] at once
    by_cases h : x = a ∧ y = b ∧ z = c
    · obtain ⟨rfl, rfl, rfl⟩ := h
      have := valueOf_absent l x y z once.1
      simp only [valueOf] at this
      simp [valueOf, firstOf, this]
    · have : (x == a && (y == b && z == c)) = false := by simpa [and_assoc] using h
      rw [firstOf, this, Bool.cond_false, ← ih once.2]
      simp [valueOf, h]

theorem generators_map (φ : S →+* S') (h r i : S) (a : Fin 8) : (matrixOf (generators h r i a)).map φ = matrixOf (generators (φ h) (φ r) (φ i) a) := by
  ext j k
  fin_cases a <;> simp [matrixOf, generators, apply_ite φ]

theorem orders_map (φ : S →+* S') (h q : S) (a b c : Fin 8) : φ (valueOf (orders (nine h q)) a b c) = valueOf (orders (nine (φ h) (φ q))) a b c := by
  simp only [valueOf, orders, nine, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, map_add, map_zero,
    apply_ite φ, map_neg, map_one]

end tables

/-! ## Exact numbers -/

/-- `a + b√3 + c i + d i√3` with whole numbers. -/
@[ext] structure Num where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

namespace Num

instance : Zero Num := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Num := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Num := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg Num := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Mul Num := ⟨fun x y => ⟨x.a * y.a + 3 * (x.b * y.b) - x.c * y.c - 3 * (x.d * y.d), x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
  x.a * y.c + x.c * y.a + 3 * (x.b * y.d) + 3 * (x.d * y.b), x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩⟩

@[simp] theorem zero_def : (0 : Num) = ⟨0, 0, 0, 0⟩ := rfl
@[simp] theorem one_def : (1 : Num) = ⟨1, 0, 0, 0⟩ := rfl
@[simp] theorem add_def (x y : Num) : x + y = ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩ := rfl
@[simp] theorem neg_def (x : Num) : -x = ⟨-x.a, -x.b, -x.c, -x.d⟩ := rfl
@[simp] theorem mul_def (x y : Num) : x * y = ⟨x.a * y.a + 3 * (x.b * y.b) - x.c * y.c - 3 * (x.d * y.d), x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
  x.a * y.c + x.c * y.a + 3 * (x.b * y.d) + 3 * (x.d * y.b), x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩ := rfl

instance : CommRing Num where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The conjugate. -/
def conj (x : Num) : Num := ⟨x.a, x.b, -x.c, -x.d⟩

theorem root : ((√3 : ℝ) : ℂ) * ((√3 : ℝ) : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem root_ne : ((√3 : ℝ) : ℂ) ≠ 0 := fun z => by simpa [z] using root

/-- The complex number that it stands for. -/
noncomputable def toC : Num →+* ℂ where
  toFun x := x.a + x.b * (√3 : ℝ) + x.c * Complex.I + x.d * (Complex.I * (√3 : ℝ))
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [mul_def, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linear_combination (-(x.b * y.b : ℂ) - (x.b * y.d + x.d * y.b) * Complex.I - x.d * y.d * Complex.I ^ 2) * root
      - (x.c * y.c + 3 * (x.d * y.d : ℂ) + (x.c * y.d + x.d * y.c) * (√3 : ℝ)) * Complex.I_mul_I

theorem toC_mk (a b c d : ℤ) : toC ⟨a, b, c, d⟩ = a + b * (√3 : ℝ) + c * Complex.I + d * (Complex.I * (√3 : ℝ)) := rfl

theorem toC_conj (x : Num) : toC (conj x) = star (toC x) := by
  obtain ⟨a, b, c, d⟩ := x
  simp [toC_mk, conj]

end Num

/-- The tables without fractions: `2√3 T^a` and `2 f^abc`. -/
def T' : Fin 8 → Matrix (Fin 3) (Fin 3) Num :=
  let r : Num := ⟨0, 1, 0, 0⟩
  let i : Num := ⟨0, 0, 0, 1⟩
  ![!![0, r, 0; r, 0, 0; 0, 0, 0], !![0, -i, 0; i, 0, 0; 0, 0, 0], !![r, 0, 0; 0, -r, 0; 0, 0, 0], !![0, 0, r; 0, 0, 0; r, 0, 0],
    !![0, 0, -i; 0, 0, 0; i, 0, 0], !![0, 0, 0; 0, 0, r; 0, r, 0], !![0, 0, 0; 0, 0, -i; 0, i, 0], !![1, 0, 0; 0, 1, 0; 0, 0, -⟨2, 0, 0, 0⟩]]
def f' : Fin 8 → Fin 8 → Fin 8 → Num := firstOf (orders ((0, 1, 2, ⟨2, 0, 0, 0⟩) :: (nine (1 : Num) ⟨0, 1, 0, 0⟩).tail))

theorem hermitian' : ∀ a, (T' a)ᵀ.map Num.conj = T' a := by decide +kernel
theorem traceless' : ∀ a, trace (T' a) = 0 := by decide +kernel
theorem norm' : ∀ a b, trace (T' a * T' b) = if a = b then ⟨6, 0, 0, 0⟩ else 0 := by decide +kernel
theorem algebra' : ∀ a b, a < b → T' a * T' b - T' b * T' a = ∑ c, ((⟨0, 0, 0, 1⟩ : Num) * f' a b c) • T' c := by decide +kernel
theorem f_swap'' : ∀ a b c, f' b a c = -f' a b c ∧ f' a c b = -f' a b c := by decide +kernel
theorem casimir_quark' : ∑ a, T' a * T' a = (⟨16, 0, 0, 0⟩ : Num) • 1 := by decide +kernel
theorem casimir_gluon' : ∀ a b, ∑ c, ∑ d, f' a c d * f' b c d = if a = b then ⟨12, 0, 0, 0⟩ else 0 := by decide +kernel
theorem fierz' : ∀ i j k l, ∑ a, T' a i j * T' a k l = (if i = l ∧ j = k then ⟨6, 0, 0, 0⟩ else 0) - (if i = j ∧ k = l then ⟨2, 0, 0, 0⟩ else 0) := by decide +kernel

/-! ## The generators and the structure constants -/

/-- `T^a`, with the numbers that the code has. -/
noncomputable def T (a : Fin 8) : Matrix (Fin 3) (Fin 3) ℂ := matrixOf (generators (1 / 2) (1 / (√3 : ℝ)) Complex.I a)

/-- `F`, all 54 of them. -/
noncomputable def F : List (Fin 8 × Fin 8 × Fin 8 × ℂ) := orders (nine (1 / 2) ((√3 : ℝ) / 2))

theorem F_length : F.length = 54 := by simp [F, orders, nine]

/-- `f^abc`. -/
noncomputable def f : Fin 8 → Fin 8 → Fin 8 → ℂ := valueOf F

/-- `1/(2√3)`, the scale of the whole numbers. -/
noncomputable def k : ℂ := 1 / (2 * (√3 : ℝ))

theorem k_root : k * (√3 : ℝ) = 1 / 2 := by have := Num.root_ne; rw [k]; field_simp
theorem k_sq : k * k = 1 / 12 := by have := Num.root_ne; rw [k]; field_simp; linear_combination -4 * Num.root

theorem T_eq (a : Fin 8) : T a = k • (T' a).map Num.toC := by
  have h : (1 : ℂ) / (√3 : ℝ) = 2 * k := by have := Num.root_ne; rw [k]; field_simp
  have h1 := k_root
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [T, T', matrixOf, generators, Num.toC_mk, h, -one_div] <;>
    first | done | linear_combination -h1 | linear_combination h1 | linear_combination Complex.I * h1 | linear_combination -Complex.I * h1 | ring

theorem once (h q : ℂ) : ((orders (nine h q)).map fun e => (e.1, e.2.1, e.2.2.1)).Nodup := by
  simp only [orders, nine, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil]
  decide

/-- A number of the table is `f^abc` at its own place. -/
theorem f_listed {a b c : Fin 8} {v : ℂ} (h : (a, b, c, v) ∈ F) : f a b c = v := by
  have g : ∀ l : List (Fin 8 × Fin 8 × Fin 8 × ℂ), (l.map fun e => (e.1, e.2.1, e.2.2.1)).Nodup → (a, b, c, v) ∈ l → valueOf l a b c = v := by
    intro l
    induction l with
    | nil => simp
    | cons e l ih =>
      intro n m
      rw [List.map_cons, List.nodup_cons] at n
      rcases List.mem_cons.mp m with rfl | m
      · have := valueOf_absent l a b c n.1
        simp only [valueOf] at this
        simp [valueOf, this]
      · have : ¬(e.1 = a ∧ e.2.1 = b ∧ e.2.2.1 = c) := fun ⟨h1, h2, h3⟩ => n.1 (List.mem_map.mpr ⟨_, m, by simp [h1, h2, h3]⟩)
        simpa [valueOf, this] using ih n.2 m
  exact g F (once _ _) h

/-- and at all other places `f` is 0. -/
theorem f_other {a b c : Fin 8} (h : ∀ v, (a, b, c, v) ∉ F) : f a b c = 0 := by
  refine valueOf_absent _ _ _ _ fun m => ?_
  obtain ⟨⟨x, y, z, v⟩, hm, e⟩ := List.mem_map.mp m
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact h v hm

theorem f_eq (a b c : Fin 8) : f a b c = 1 / 2 * Num.toC (f' a b c) := by
  have g : ∀ l : List (Fin 8 × Fin 8 × Fin 8 × Num), firstOf (l.map fun e => (e.1, e.2.1, e.2.2.1, 1 / 2 * Num.toC e.2.2.2)) a b c = 1 / 2 * Num.toC (firstOf l a b c) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, firstOf, map_zero, mul_zero]
    | cons e l ih =>
      simp only [List.map_cons, firstOf, ih]
      cases (e.1 == a && (e.2.1 == b && e.2.2.1 == c)) <;> rfl
  rw [f, F, valueOf_eq_first _ (once _ _), f', ← g]
  congr 1
  simp [orders, nine, Num.toC_mk, div_eq_inv_mul]

theorem f_real (a b c : Fin 8) : star (f a b c) = f a b c := by
  have := orders_map (starRingEnd ℂ) (1 / 2) ((√3 : ℝ) / 2) a b c
  rw [map_div₀, map_div₀, Complex.conj_ofReal, map_one, Complex.conj_ofNat] at this
  exact this

theorem hermitian (a : Fin 8) : (T a)ᴴ = T a := by
  have k_real : star k = k := by simp [k]
  rw [T_eq, conjTranspose_smul, k_real]
  congr 1
  ext i j
  have := congrFun (congrFun (hermitian' a) i) j
  simp only [conjTranspose_apply, Matrix.map_apply]
  rw [← this]
  simp [Num.toC_conj]

theorem traceless (a : Fin 8) : trace (T a) = 0 := by
  rw [T_eq, trace_smul, ← AddMonoidHom.map_trace Num.toC, traceless', map_zero, smul_zero]

theorem norm (a b : Fin 8) : trace (T a * T b) = if a = b then 1 / 2 else 0 := by
  rw [T_eq, T_eq, smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, trace_smul, ← AddMonoidHom.map_trace Num.toC, norm', k_sq]
  split <;> simp only [Num.toC_mk, map_zero, smul_eq_mul] <;> push_cast <;> ring

theorem f_swap (a b c : Fin 8) : f b a c = -f a b c := by rw [f_eq, f_eq, (f_swap'' a b c).1, map_neg]; ring
theorem f_swap' (a b c : Fin 8) : f a c b = -f a b c := by rw [f_eq, f_eq, (f_swap'' a b c).2, map_neg]; ring
theorem f_turn (a b c : Fin 8) : f a b c = f b c a := by rw [f_swap' b a c, f_swap a b c, neg_neg]

/-- `[T^a, T^b] = i f^abc T^c`. -/
theorem algebra (a b : Fin 8) : T a * T b - T b * T a = ∑ c, (Complex.I * f a b c) • T c := by
  have lt : ∀ a b, a < b → T a * T b - T b * T a = ∑ c, (Complex.I * f a b c) • T c := by
    intro a b h
    have e := congrArg (fun M => (M : Matrix (Fin 3) (Fin 3) Num).map Num.toC) (algebra' a b h)
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul] at e
    have l : T a * T b - T b * T a = (k * k) • ((T' a).map Num.toC * (T' b).map Num.toC - (T' b).map Num.toC * (T' a).map Num.toC) := by
      simp only [T_eq, smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
    rw [l, e]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply, map_sum, smul_eq_mul, map_mul, Finset.mul_sum, T_eq, f_eq, Num.toC_mk]
    refine Finset.sum_congr rfl fun c _ => ?_
    push_cast
    linear_combination (Complex.I * Num.toC (f' a b c) * Num.toC (T' c i j) * k) * k_root
  rcases lt_trichotomy a b with h | rfl | h
  · exact lt a b h
  · have z : ∀ c, f a a c = 0 := fun c => by have := f_swap a a c; linear_combination this / 2
    simp [z]
  · rw [← neg_sub, lt b a h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [f_swap b a c, ← neg_smul]
    congr 1; ring

/-- `Σ T^aT^a = 4/3`. -/
theorem casimir_quark : ∑ a, T a * T a = (4 / 3 : ℂ) • 1 := by
  have e := congrArg (fun M => (M : Matrix (Fin 3) (Fin 3) Num).map Num.toC) casimir_quark'
  ext i j
  have := congrFun (congrFun e i) j
  simp only [T_eq, smul_mul, Matrix.mul_smul, smul_smul, k_sq, ← Finset.smul_sum, ← Matrix.map_mul, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, map_sum] at this ⊢
  rw [this]
  rcases eq_or_ne i j with rfl | h
  · simp only [Matrix.one_apply_eq, smul_eq_mul, map_mul, map_one, Num.toC_mk]; push_cast; ring
  · simp only [Matrix.one_apply_ne h, smul_eq_mul, map_zero, mul_zero]

/-- `Σ f^acd f^bcd = 3 δ^ab`. -/
theorem casimir_gluon (a b : Fin 8) : ∑ c, ∑ d, f a c d * f b c d = if a = b then 3 else 0 := by
  have e := congrArg Num.toC (casimir_gluon' a b)
  simp only [map_sum, map_mul] at e
  have h : ∀ c d, f a c d * f b c d = 1 / 4 * (Num.toC (f' a c d) * Num.toC (f' b c d)) := fun c d => by rw [f_eq, f_eq]; ring
  simp only [h, ← Finset.mul_sum, e]
  split <;> simp only [Num.toC_mk, map_zero] <;> push_cast <;> ring

/-- Fierz's identity for colour. -/
theorem fierz (i j l m : Fin 3) : ∑ a, T a i j * T a l m = 1 / 2 * ((if i = m ∧ j = l then 1 else 0) - 1 / 3 * if i = j ∧ l = m then 1 else 0) := by
  have e := congrArg Num.toC (fierz' i j l m)
  simp only [map_sum, map_mul, map_sub, apply_ite Num.toC, map_zero] at e
  have h : ∀ a, T a i j * T a l m = 1 / 12 * (Num.toC (T' a i j) * Num.toC (T' a l m)) := fun a => by
    rw [T_eq]; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; linear_combination (Num.toC (T' a i j) * Num.toC (T' a l m)) * k_sq
  simp only [h, ← Finset.mul_sum, e, Num.toC_mk]
  split <;> split <;> push_cast <;> ring

/-! ## What follows for any matrices like these -/

section any

variable {α n : Type*} [Fintype α] [DecidableEq α] [Fintype n] {t : α → Matrix n n ℂ} {φ : α → α → α → ℂ}

/-- `Σ_e f^abe f^ecd = −2 tr [[T^a, T^b], T^c] T^d`. -/
theorem double (alg : ∀ a b, t a * t b - t b * t a = ∑ c, (Complex.I * φ a b c) • t c) (nrm : ∀ a b, trace (t a * t b) = if a = b then 1 / 2 else 0) (a b c d : α) :
    ∑ e, φ a b e * φ e c d = -2 * trace (((t a * t b - t b * t a) * t c - t c * (t a * t b - t b * t a)) * t d) := by
  have h : ∀ e, trace ((t e * t c - t c * t e) * t d) = Complex.I * φ e c d * (1 / 2) := by
    intro e
    simp [alg, Finset.sum_mul, trace_sum, nrm]
  rw [alg a b, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul, trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_mul, Matrix.mul_smul, ← smul_sub, smul_mul, trace_smul, h, smul_eq_mul]
  linear_combination (φ a b e * φ e c d) * Complex.I_mul_I

/-- Jacobi's identity for `f` is that for the double commutators. -/
theorem jacobi_of (alg : ∀ a b, t a * t b - t b * t a = ∑ c, (Complex.I * φ a b c) • t c) (nrm : ∀ a b, trace (t a * t b) = if a = b then 1 / 2 else 0) (a b c d : α) :
    ∑ e, φ a b e * φ e c d + ∑ e, φ b c e * φ e a d + ∑ e, φ c a e * φ e b d = 0 := by
  rw [double alg nrm, double alg nrm, double alg nrm, ← mul_add, ← mul_add, ← trace_add, ← trace_add, ← Matrix.add_mul, ← Matrix.add_mul]
  have : (t a * t b - t b * t a) * t c - t c * (t a * t b - t b * t a) + ((t b * t c - t c * t b) * t a - t a * (t b * t c - t c * t b))
      + ((t c * t a - t a * t c) * t b - t b * (t c * t a - t a * t c)) = 0 := by noncomm_ring
  rw [this, Matrix.zero_mul, trace_zero, mul_zero]

end any

theorem jacobi (a b c d : Fin 8) : ∑ e, f a b e * f e c d + ∑ e, f b c e * f e a d + ∑ e, f c a e * f e b d = 0 := jacobi_of algebra norm a b c d

/-! ## The eight are all of SU(3) -/

section turn

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Every matrix of functions without a trace is `T^a G^a`, with `G^a = 2 tr T^a M`. -/
theorem complete (M : Matrix (Fin 3) (Fin 3) R) (h : trace M = 0) : along T (fun a => (2 : ℂ) • trace ((T a).map (algebraMap ℂ R) * M)) = M := by
  ext i j
  have e : ∀ l m, ∑ a, algebraMap ℂ R (T a i j) * algebraMap ℂ R (T a l m) = algebraMap ℂ R (1 / 2 * ((if i = m ∧ j = l then 1 else 0) - 1 / 3 * if i = j ∧ l = m then 1 else 0)) := by
    intro l m; rw [← fierz, map_sum]; simp only [map_mul]
  have w : along T (fun a => (2 : ℂ) • trace ((T a).map (algebraMap ℂ R) * M)) i j
      = algebraMap ℂ R 2 * ∑ l, ∑ m, (∑ a, algebraMap ℂ R (T a i j) * algebraMap ℂ R (T a l m)) * M m l := by
    simp only [along, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, trace, diag, Matrix.mul_apply, smul_eq_mul]
    simp only [Algebra.smul_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by ring
  have t : M 0 0 + M 1 1 + M 2 2 = 0 := by simpa [trace, Fin.sum_univ_three] using h
  have two : algebraMap ℂ R 2 * algebraMap ℂ R (1 / 2) = 1 := by rw [← map_mul, ← map_one (algebraMap ℂ R)]; norm_num
  simp only [w, e, map_mul, map_sub]
  rw [show ∀ F : Fin 3 → Fin 3 → R, algebraMap ℂ R 2 * ∑ l, ∑ m, algebraMap ℂ R (1 / 2) * F l m * M m l = ∑ l, ∑ m, F l m * M m l from fun F => by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by linear_combination (F l m * M m l) * two]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three] <;> linear_combination (-algebraMap ℂ R 3⁻¹) * t

/-- Eight real gluon fields turn into eight real gluon fields under any gauge transformation of SU(3), for a real strength `g`. -/
theorem gluons_turn {ι : Type*} [StarRing R] [StarModule ℂ R] (g : ℝ) {U : Matrix (Fin 3) (Fin 3) R} (unit : Uᴴ * U = 1) (one : U.det = 1) (d : ι → Derivation ℂ R R)
    (real : ∀ μ q, d μ (star q) = star (d μ q)) (G : ι → Fin 8 → R) (hG : ∀ μ a, star (G μ a) = G μ a) :
    ∃ G' : ι → Fin 8 → R, (∀ μ a, star (G' μ a) = G' μ a) ∧ ∀ μ, turned (-Complex.I * g) (d μ) U Uᴴ (along T (G μ)) = along T (G' μ) := by
  have alg_star : ∀ z : ℂ, star (algebraMap ℂ R z) = algebraMap ℂ R (star z) := fun z => (algebraMap_star_comm z).symm
  have Th : ∀ a, ((T a).map (algebraMap ℂ R))ᴴ = (T a).map (algebraMap ℂ R) := by
    intro a
    conv_rhs => rw [← hermitian a]
    ext i j; simp [alg_star]
  have herm : ∀ μ, (along T (G μ))ᴴ = along T (G μ) := by
    intro μ; simp only [along, conjTranspose_sum, conjTranspose_smul, Th, hG]
  have tr0 : ∀ μ, trace (along T (G μ)) = 0 := by
    intro μ
    simp only [along, trace_sum, trace_smul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← AddMonoidHom.map_trace (algebraMap ℂ R), traceless, map_zero, smul_zero]
  let M := fun μ => turned (-Complex.I * g) (d μ) U Uᴴ (along T (G μ))
  have hM : ∀ μ, (M μ)ᴴ = M μ := fun μ => stays_hermitian (by simp) (mul_eq_one_comm.mp unit) (d μ) (real μ) (herm μ)
  refine ⟨fun μ a => (2 : ℂ) • trace ((T a).map (algebraMap ℂ R) * M μ), fun μ a => ?_, fun μ => (complete _ (stays_traceless unit one (d μ) (tr0 μ))).symm⟩
  rw [star_smul, ← trace_conjTranspose, conjTranspose_mul, hM, Th, trace_mul_comm]
  simp

end turn

/-! ## What the code adds up -/

/-- `crossed`: for each entry `x, y, z, v` of `F` it adds `v A_x B_y` to the component `z`. -/
noncomputable def crossed (A B : Fin 8 → ℂ) (c : Fin 8) : ℂ := (F.map fun e => if e.2.2.1 = c then e.2.2.2 * (A e.1 * B e.2.1) else 0).sum

/-- `f^abc A_a B_b`. -/
theorem crossed_eq (A B : Fin 8 → ℂ) (c : Fin 8) : crossed A B c = ∑ a, ∑ b, f a b c * (A a * B b) := by
  have g : ∀ l : List (Fin 8 × Fin 8 × Fin 8 × ℂ), (l.map fun e => if e.2.2.1 = c then e.2.2.2 * (A e.1 * B e.2.1) else 0).sum = ∑ a, ∑ b, valueOf l a b c * (A a * B b) := by
    intro l
    induction l with
    | nil => simp [valueOf]
    | cons e l ih =>
      have : ∀ a b, valueOf (e :: l) a b c = (if e.1 = a ∧ e.2.1 = b ∧ e.2.2.1 = c then e.2.2.2 else 0) + valueOf l a b c := fun a b => by simp [valueOf]
      simp only [List.map_cons, List.sum_cons, ih, this, add_mul, Finset.sum_add_distrib]
      congr 1
      by_cases h : e.2.2.1 = c <;> simp [h, ite_and, ite_mul]
  exact g F

/-- The entries of `T^a` that the code goes through. -/
noncomputable def entries (a : Fin 8) : List (Fin 3 × Fin 3 × ℂ) := generators (1 / 2) (1 / (√3 : ℝ)) Complex.I a

/-- `ffg` in `colourOf` with a quark and an antiquark: the colour of the gluon that they make. -/
noncomputable def toGluon (r q : Fin 3 → ℂ) (a : Fin 8) : ℂ := ((entries a).map fun e => r e.1 * q e.2.1 * e.2.2).sum

/-- With a quark and a gluon: the colour of the quark that leaves. -/
noncomputable def toQuark (q : Fin 3 → ℂ) (g : Fin 8 → ℂ) (i : Fin 3) : ℂ := ∑ a, ((entries a).map fun e => if e.1 = i then q e.2.1 * (e.2.2 * g a) else 0).sum

/-- With an antiquark and a gluon. -/
noncomputable def toAntiquark (r : Fin 3 → ℂ) (g : Fin 8 → ℂ) (j : Fin 3) : ℂ := ∑ a, ((entries a).map fun e => if e.2.1 = j then r e.1 * (e.2.2 * g a) else 0).sum

theorem matrixOf_sum (l : List (Fin 3 × Fin 3 × ℂ)) (w : Fin 3 → Fin 3 → ℂ) : (l.map fun e => w e.1 e.2.1 * e.2.2).sum = ∑ i, ∑ j, w i j * matrixOf l i j := by
  induction l with
  | nil => simp [matrixOf]
  | cons e l ih =>
    have : ∀ i j, matrixOf (e :: l) i j = (if e.1 = i ∧ e.2.1 = j then e.2.2 else 0) + matrixOf l i j := fun i j => by simp [matrixOf]
    simp [ih, this, mul_add, Finset.sum_add_distrib, ite_and]

/-- `r_i T^a_ij q_j`. -/
theorem toGluon_eq (r q : Fin 3 → ℂ) (a : Fin 8) : toGluon r q a = ∑ i, ∑ j, r i * T a i j * q j := by
  rw [toGluon, matrixOf_sum _ fun i j => r i * q j]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [T, entries]; ring

/-- `g_a T^a_ij q_j`. -/
theorem toQuark_eq (q : Fin 3 → ℂ) (g : Fin 8 → ℂ) (i : Fin 3) : toQuark q g i = ∑ a, ∑ j, g a * T a i j * q j := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have := matrixOf_sum (entries a) fun i' j => if i' = i then q j * g a else 0
  simp only [ite_mul, zero_mul] at this
  rw [Finset.sum_comm] at this
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [Finset.sum_congr rfl fun j _ => show g a * T a i j * q j = q j * g a * matrixOf (entries a) i j by simp only [T, entries]; ring, ← this]
  congr 2; ext e; split <;> ring

/-- `r_i T^a_ij g_a`. -/
theorem toAntiquark_eq (r : Fin 3 → ℂ) (g : Fin 8 → ℂ) (j : Fin 3) : toAntiquark r g j = ∑ a, ∑ i, g a * T a i j * r i := by
  refine Finset.sum_congr rfl fun a _ => ?_
  have := matrixOf_sum (entries a) fun i j' => if j' = j then r i * g a else 0
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
  rw [Finset.sum_congr rfl fun i _ => show g a * T a i j * r i = r i * g a * matrixOf (entries a) i j by simp only [T, entries]; ring, ← this]
  congr 2; ext e; split <;> ring

/-! ## Sums over all colours -/

attribute [local irreducible] T f

/-- One colour, or one gluon, as `colourTable` puts it in. -/
abbrev unit {n : ℕ} (i : Fin n) : Fin n → ℂ := Pi.single i 1

theorem crossed_unit (a b : Fin 8) : crossed (unit a) (unit b) = f a b := by funext c; simp [crossed_eq, Pi.single_apply]
theorem crossed_left (A : Fin 8 → ℂ) (b c : Fin 8) : crossed A (unit b) c = ∑ e, A e * f e b c := by simp [crossed_eq, Pi.single_apply, mul_comm]
theorem crossed_swap (A B : Fin 8 → ℂ) (c : Fin 8) : crossed B A c = -crossed A B c := by
  rw [crossed_eq, crossed_eq, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [f_swap a b c]; ring
@[simp] theorem toGluon_unit (i j : Fin 3) (a : Fin 8) : toGluon (unit i) (unit j) a = T a i j := by simp [toGluon_eq, Pi.single_apply]
@[simp] theorem toQuark_unit (j : Fin 3) (g : Fin 8 → ℂ) (i : Fin 3) : toQuark (unit j) g i = ∑ a, g a * T a i j := by simp [toQuark_eq, Pi.single_apply]
@[simp] theorem toAntiquark_unit (i : Fin 3) (g : Fin 8 → ℂ) (j : Fin 3) : toAntiquark (unit i) g j = ∑ a, g a * T a i j := by simp [toAntiquark_eq, Pi.single_apply]

/-- A gluon from a quark `j` that becomes `i` to a quark `m` that becomes `l`: the colour of one diagram for four quarks, `Σ_a T^a_ij T^a_lm`, whichever quark is worked out last. -/
theorem exchange (i j l m : Fin 3) : toQuark (unit m) (toGluon (unit i) (unit j)) l = ∑ a, T a i j * T a l m ∧ toAntiquark (unit l) (toGluon (unit i) (unit j)) m = ∑ a, T a i j * T a l m := by
  simp

/-- Four quarks. The square of one diagram, summed over all colours, is 2, so 2/9 is left after the average over the nine pairs of colours that come in.
For two diagrams, with the two quarks that go out swapped, it is −2/3. -/
theorem quark_quark :
    ∑ i, ∑ j, ∑ l, ∑ m, toQuark (unit m) (toGluon (unit i) (unit j)) l * star (toQuark (unit m) (toGluon (unit i) (unit j)) l) = 2 ∧
    ∑ i, ∑ j, ∑ l, ∑ m, toQuark (unit m) (toGluon (unit i) (unit j)) l * star (toQuark (unit m) (toGluon (unit l) (unit j)) i) = -2 / 3 := by
  simp only [(exchange _ _ _ _).1, fierz]
  constructor <;> simp [Fin.sum_univ_three, Complex.conj_ofNat] <;> norm_num

/-- Two quarks and two gluons `c`, `d`: the quark `j` meets `c` first, then ends with the antiquark `i` in `d`. -/
noncomputable def viaQuark (c d : Fin 8) (i j : Fin 3) : ℂ := toGluon (unit i) (toQuark (unit j) (unit c)) d
/-- The antiquark meets `c` first. -/
noncomputable def viaAntiquark (c d : Fin 8) (i j : Fin 3) : ℂ := toGluon (toAntiquark (unit i) (unit c)) (unit j) d
/-- The two make a gluon, which meets `c`. -/
noncomputable def viaGluon (c d : Fin 8) (i j : Fin 3) : ℂ := crossed (toGluon (unit i) (unit j)) (unit c) d

theorem viaQuark_eq (c d : Fin 8) (i j : Fin 3) : viaQuark c d i j = (T d * T c) i j := by
  simp [viaQuark, toGluon_eq, Pi.single_apply, Matrix.mul_apply]
theorem viaAntiquark_eq (c d : Fin 8) (i j : Fin 3) : viaAntiquark c d i j = (T c * T d) i j := by
  simp [viaAntiquark, toGluon_eq, Pi.single_apply, Matrix.mul_apply]

/-- `f^ecd T^e = i (T^dT^c − T^cT^d)`: the colour of the diagram with three gluons is the difference of the other two. Without that their sum could not be gauge invariant. -/
theorem viaGluon_eq (c d : Fin 8) (i j : Fin 3) : viaGluon c d i j = Complex.I * (viaQuark c d i j - viaAntiquark c d i j) := by
  have h := congrFun (congrFun (algebra c d) i) j
  rw [viaQuark_eq, viaAntiquark_eq, viaGluon, crossed_left]
  simp only [toGluon_unit, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h ⊢
  have e : ∑ a, T a i j * f a c d = ∑ a, f c d a * T a i j := Finset.sum_congr rfl fun a _ => by rw [f_turn a c d, mul_comm]
  rw [e]
  linear_combination Complex.I * h + (∑ a, f c d a * T a i j) * Complex.I_mul_I

/-- When two gluons come in and make a quark and an antiquark, the code goes through the lines in another order and finds the same three numbers. -/
theorem gluons_to_quarks (a b : Fin 8) (i j : Fin 3) :
    toAntiquark (toAntiquark (unit i) (unit a)) (unit b) j = viaAntiquark a b i j ∧ toAntiquark (toAntiquark (unit i) (unit b)) (unit a) j = viaQuark a b i j ∧
      toAntiquark (unit i) (crossed (unit a) (unit b)) j = viaGluon a b i j := by
  refine ⟨?_, ?_, ?_⟩
  · simp [viaAntiquark_eq, toAntiquark_eq, Pi.single_apply, Matrix.mul_apply, mul_comm]
  · simp [viaQuark_eq, toAntiquark_eq, Pi.single_apply, Matrix.mul_apply, mul_comm]
  · rw [crossed_unit, viaGluon, crossed_left, toAntiquark_unit]
    simp only [toGluon_unit]
    exact Finset.sum_congr rfl fun e _ => by rw [f_turn e a b, mul_comm]

/-- `Σ_a T^a M T^a = ½ tr M − M/6`. -/
theorem squeeze (M : Matrix (Fin 3) (Fin 3) ℂ) : ∑ a, T a * M * T a = (1 / 2 * trace M) • 1 - (1 / 6 : ℂ) • M := by
  ext i m
  have e : (∑ a, T a * M * T a) i m = ∑ l, ∑ j, (∑ a, T a i j * T a l m) * M j l := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring
  simp only [e, fierz]
  fin_cases i <;> fin_cases m <;> simp [Fin.sum_univ_three, trace, diag] <;> first | ring1 | (left; norm_num)

/-- `Σ tr T^dT^cT^cT^d = 16/3` and `Σ tr T^dT^cT^dT^c = −2/3`. -/
theorem traces : ∑ c, ∑ d, trace (T d * T c * (T c * T d)) = 16 / 3 ∧ ∑ c, ∑ d, trace (T d * T c * (T d * T c)) = -2 / 3 := by
  have four : ∑ c, trace (T c * T c) = 4 := by simp [norm]; norm_num
  constructor
  · have : ∀ c d, trace (T d * T c * (T c * T d)) = trace (T c * T c * (T d * T d)) := by
      intro c d
      rw [Matrix.mul_assoc, trace_mul_comm]
      congr 1; simp only [Matrix.mul_assoc]
    simp only [this, ← trace_sum, ← Finset.mul_sum, ← Finset.sum_mul, casimir_quark]
    simp [trace]; norm_num
  · have : ∀ c, ∑ d, trace (T d * T c * (T d * T c)) = -1 / 6 * trace (T c * T c) := by
      intro c
      have e : ∀ d, trace (T d * T c * (T d * T c)) = trace (T d * T c * T d * T c) := fun d => congrArg trace (Matrix.mul_assoc (T d * T c) (T d) (T c)).symm
      rw [Finset.sum_congr rfl fun d _ => e d, ← trace_sum, ← Finset.sum_mul, squeeze, traceless]
      simp [neg_div]
    simp only [this, ← Finset.mul_sum, four]; norm_num

/-- Two quarks and two gluons, summed over all colours: 16/3 for the square of each diagram with a quark in the middle, −2/3 for the two together, 12 for the square of the one with a gluon,
and `6i` and `−6i` for that one with the others. Averages over the colours that come in are not taken yet, as in `colourTable`. -/
theorem quarks_to_gluons :
    ∑ c, ∑ d, ∑ i, ∑ j, viaQuark c d i j * star (viaQuark c d i j) = 16 / 3 ∧ ∑ c, ∑ d, ∑ i, ∑ j, viaAntiquark c d i j * star (viaAntiquark c d i j) = 16 / 3 ∧
    ∑ c, ∑ d, ∑ i, ∑ j, viaQuark c d i j * star (viaAntiquark c d i j) = -2 / 3 ∧ ∑ c, ∑ d, ∑ i, ∑ j, viaGluon c d i j * star (viaGluon c d i j) = 12 ∧
    ∑ c, ∑ d, ∑ i, ∑ j, viaGluon c d i j * star (viaQuark c d i j) = 6 * Complex.I ∧ ∑ c, ∑ d, ∑ i, ∑ j, viaGluon c d i j * star (viaAntiquark c d i j) = -6 * Complex.I := by
  have sq : ∀ M N : Matrix (Fin 3) (Fin 3) ℂ, ∑ i, ∑ j, M i j * star (N i j) = trace (M * Nᴴ) := fun M N => by simp [trace, diag, Matrix.mul_apply]
  have h1 : ∑ c, ∑ d, ∑ i, ∑ j, viaQuark c d i j * star (viaQuark c d i j) = 16 / 3 := by
    simp only [viaQuark_eq, sq, conjTranspose_mul, hermitian]; exact traces.1
  have h2 : ∑ c, ∑ d, ∑ i, ∑ j, viaAntiquark c d i j * star (viaAntiquark c d i j) = 16 / 3 := by
    simp only [viaAntiquark_eq, sq, conjTranspose_mul, hermitian]; rw [Finset.sum_comm]; exact traces.1
  have h3 : ∑ c, ∑ d, ∑ i, ∑ j, viaQuark c d i j * star (viaAntiquark c d i j) = -2 / 3 := by
    simp only [viaQuark_eq, viaAntiquark_eq, sq, conjTranspose_mul, hermitian]; exact traces.2
  have h4 : ∑ c, ∑ d, ∑ i, ∑ j, viaAntiquark c d i j * star (viaQuark c d i j) = -2 / 3 := by
    simp only [viaQuark_eq, viaAntiquark_eq, sq, conjTranspose_mul, hermitian]; rw [Finset.sum_comm]; exact traces.2
  have h5 : ∑ c, ∑ d, ∑ i, ∑ j, viaGluon c d i j * star (viaQuark c d i j) = 6 * Complex.I := by
    simp only [viaGluon_eq, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, h1, h4]; ring
  have h6 : ∑ c, ∑ d, ∑ i, ∑ j, viaGluon c d i j * star (viaAntiquark c d i j) = -6 * Complex.I := by
    simp only [viaGluon_eq, mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, h2, h3]; ring
  refine ⟨h1, h2, h3, ?_, h5, h6⟩
  have e : ∀ c d i j, viaGluon c d i j * star (viaGluon c d i j) = -Complex.I * (viaGluon c d i j * star (viaQuark c d i j) - viaGluon c d i j * star (viaAntiquark c d i j)) := by
    intro c d i j
    conv_lhs => rw [viaGluon_eq c d i j]
    rw [viaGluon_eq c d i j, star_mul', star_sub, Complex.star_def, Complex.conj_I]; ring
  simp only [e, ← Finset.mul_sum, Finset.sum_sub_distrib, h5, h6]
  linear_combination (-12) * Complex.I_mul_I

/-- Four gluons, with the colours `a b c` of three lines and `d` of the last, in the three pairings of the code. The first two are the colours of the diagrams with a gluon in the middle that joins
`a b` and `a c`. For the third the code has `crossed a (crossed b c)`, which is minus this one, and so is its amplitude. -/
noncomputable def pairing1 (a b c d : Fin 8) : ℂ := crossed (crossed (unit a) (unit b)) (unit c) d
noncomputable def pairing2 (a b c d : Fin 8) : ℂ := crossed (crossed (unit a) (unit c)) (unit b) d
noncomputable def pairing3 (a b c d : Fin 8) : ℂ := crossed (crossed (unit b) (unit c)) (unit a) d

theorem pairing1_eq (a b c d : Fin 8) : pairing1 a b c d = ∑ e, f a b e * f e c d := by rw [pairing1, crossed_unit, crossed_left]
theorem pairing3_swap (a b c d : Fin 8) : crossed (unit a) (crossed (unit b) (unit c)) d = -pairing3 a b c d := crossed_swap _ _ _

/-- Jacobi's identity, as the code's three pairings have it. -/
theorem pairings (a b c d : Fin 8) : pairing2 a b c d = pairing1 a b c d + pairing3 a b c d := by
  have h := jacobi a b c d
  have e : ∑ e, f c a e * f e b d = -∑ e, f a c e * f e b d := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun e _ => by rw [f_swap a c e]; ring
  simp only [pairing1, pairing2, pairing3, crossed_unit]
  simp only [crossed_left]
  linear_combination -h + e

theorem pairing_real (a b c d : Fin 8) : star (pairing1 a b c d) = pairing1 a b c d := by simp only [pairing1_eq, star_sum, star_mul', f_real]

/-- Six sums in another order. -/
theorem past (H : Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ x, ∑ y, H a b c d x y = ∑ x, ∑ y, ∑ a, ∑ b, ∑ c, ∑ d, H a b c d x y := by
  have one : ∀ h : Fin 8 → Fin 8 → Fin 8 → ℂ, ∑ a, ∑ x, ∑ y, h a x y = ∑ x, ∑ y, ∑ a, h a x y := fun h => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => one (H a b c),
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => one fun c x y => ∑ d, H a b c d x y,
    Finset.sum_congr rfl fun a _ => one fun b x y => ∑ c, ∑ d, H a b c d x y, one fun a x y => ∑ b, ∑ c, ∑ d, H a b c d x y]

theorem gram (A B : Fin 8 → Fin 8 → Fin 8 → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, (∑ x, A x a b * B x c d) * (∑ x, A x a b * B x c d) = ∑ x, ∑ y, (∑ a, ∑ b, A x a b * A y a b) * ∑ c, ∑ d, B x c d * B y c d := by
  have l : ∀ a b c d, (∑ x, A x a b * B x c d) * (∑ x, A x a b * B x c d) = ∑ x, ∑ y, A x a b * A y a b * (B x c d * B y c d) := fun a b c d => by
    rw [Finset.sum_mul_sum]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have m : ∀ x y, (∑ a, ∑ b, A x a b * A y a b) * ∑ c, ∑ d, B x c d * B y c d = ∑ a, ∑ b, ∑ c, ∑ d, A x a b * A y a b * (B x c d * B y c d) := fun x y => by
    simp only [Finset.sum_mul]; simp only [Finset.mul_sum]
  simp only [l, m]
  exact past fun a b c d x y => A x a b * A y a b * (B x c d * B y c d)

/-- Four gluons, summed over all colours: 72 for the square of each, 36 or −36 for two of them together. -/
theorem four_gluons :
    ∑ a, ∑ b, ∑ c, ∑ d, pairing1 a b c d * star (pairing1 a b c d) = 72 ∧ ∑ a, ∑ b, ∑ c, ∑ d, pairing2 a b c d * star (pairing2 a b c d) = 72 ∧
    ∑ a, ∑ b, ∑ c, ∑ d, pairing3 a b c d * star (pairing3 a b c d) = 72 ∧ ∑ a, ∑ b, ∑ c, ∑ d, pairing1 a b c d * star (pairing2 a b c d) = 36 ∧
    ∑ a, ∑ b, ∑ c, ∑ d, pairing1 a b c d * star (pairing3 a b c d) = -36 ∧ ∑ a, ∑ b, ∑ c, ∑ d, pairing2 a b c d * star (pairing3 a b c d) = 36 := by
  have r2 : ∀ a b c d, star (pairing2 a b c d) = pairing2 a b c d := fun a b c d => pairing_real a c b d
  have r3 : ∀ a b c d, star (pairing3 a b c d) = pairing3 a b c d := fun a b c d => pairing_real b c a d
  simp only [pairing_real, r2, r3]
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, pairing1 a b c d * pairing1 a b c d = 72 := by
    have e : ∀ a b c d, pairing1 a b c d = ∑ x, f x a b * f x c d := by
      intro a b c d
      rw [pairing1_eq]; exact Finset.sum_congr rfl fun x _ => by rw [f_turn x a b]
    simp only [e]
    rw [gram f f]
    simp only [casimir_gluon]
    simp; norm_num
  have h2 : ∑ a, ∑ b, ∑ c, ∑ d, pairing2 a b c d * pairing2 a b c d = 72 := by
    rw [← h1]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h3 : ∑ a, ∑ b, ∑ c, ∑ d, pairing3 a b c d * pairing3 a b c d = 72 := by
    rw [← h1, Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have h4 : ∑ a, ∑ b, ∑ c, ∑ d, pairing1 a b c d * pairing3 a b c d = -36 := by
    have : ∀ a b c d, pairing1 a b c d * pairing3 a b c d = 1 / 2 * (pairing2 a b c d * pairing2 a b c d - pairing1 a b c d * pairing1 a b c d - pairing3 a b c d * pairing3 a b c d) := by
      intro a b c d; rw [pairings]; ring
    simp only [this, ← Finset.mul_sum, Finset.sum_sub_distrib, h1, h2, h3]; norm_num
  refine ⟨h1, h2, h3, ?_, h4, ?_⟩
  · simp only [pairings, mul_add, Finset.sum_add_distrib, h1, h4]; norm_num
  · simp only [pairings, add_mul, Finset.sum_add_distrib, h3, h4]; norm_num

end QMKitChecks.Colour
