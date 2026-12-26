/-
Perturbation theory to any order for a small Hermitian matrix: `perturb` in every track, and the two levels of the lab.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Perturbation theory

`H₀` is diagonal, with the levels `e`, as `expand` has it after `eigh`. `own` says which of them are taken together, and none of the others is equal to one of these.

* `order_by_order`, `solves` : the recursion of `expand` gives `Ω` and `a` with `(H₀ + sV) Ω = Ω a`, in every power of `s`.
* `root_square`, `root_hermitian`, `root_inverse` : its second loop gives a Hermitian root `x` of `Ω†Ω`, and `x⁻¹`.
* `orthonormal`, `hermitian`, `solves_hermitian` : so `states = Ω x⁻¹` has orthonormal columns, `h = x a x⁻¹` is Hermitian and `(H₀ + sV) states = states h`, in every power of `s`.
  `energies` : and the traces of `h` are those of `a`.
* `first_order`, `second_order`, `first_state` : for one level the first two orders are the sums of the textbooks, which `mixing` gives part by part.
  `second_lowers` : the second lowers the lowest level. `first_above` : `H₀ + sV` has a level that is not above the first order.
* `close` : an energy of the sum up to the order `N`, which `at` gives, is within `C |s|^(N+1)` of a level of `H₀ + sV`, for every strength up to some `δ`.
* `two_levels`, `two_apart`, `two_meet`, `two_reach` : the levels of a two by two matrix. They never meet at a real strength, and at a complex one they do so at the distance
  `1/√(b² + 4v²)` from 0.

Not here: that the series of a level converges up to the nearest strength at which levels meet and not beyond, which is Kato's theorem, and how good the estimate `radius` is.
-/

open Finset Matrix

namespace QMKitChecks.Perturbation

variable {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

/-! ### The recursion -/

/-- The first loop of `expand`: `omega` and `a`, order by order, for the levels `e` of `H0` and `V` between its states. -/
structure Bloch (e : n → ℝ) (V : Matrix n n ℂ) (own : p → n) (Ω : ℕ → Matrix n p ℂ) (a : ℕ → Matrix p p ℂ) : Prop where
  start : ∀ i j, Ω 0 i j = if i = own j then 1 else 0
  first : a 0 = diagonal fun j => (e (own j) : ℂ)
  next : ∀ k i j, a (k + 1) i j = (V * Ω k) (own i) j
  inside : ∀ k i j, Ω (k + 1) (own i) j = 0
  outside : ∀ k i j, i ∉ Set.range own → Ω (k + 1) i j = ((V * Ω k) i j - ∑ m ∈ range k, (Ω (m + 1) * a (k - m)) i j) / (e (own j) - e i)

/-- No level outside the group is equal to one in it. -/
def Apart (e : n → ℝ) (own : p → n) : Prop := ∀ i, i ∉ Set.range own → ∀ j, e (own j) ≠ e i

/-- `H₀ + sV`. -/
def whole (e : n → ℝ) (V : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ := diagonal (fun i => (e i : ℂ)) + (s : ℂ) • V

section bloch
variable {e : n → ℝ} {V : Matrix n n ℂ} {own : p → n} {Ω : ℕ → Matrix n p ℂ} {a : ℕ → Matrix p p ℂ}

omit [Fintype n] [DecidableEq p] in
lemma start_mul (h0 : ∀ i j, Ω 0 i j = if i = own j then 1 else 0) (hi : Function.Injective own) (M : Matrix p p ℂ) (i : p) (j : p) : (Ω 0 * M) (own i) j = M i j := by
  rw [Matrix.mul_apply, sum_eq_single i]
  · simp [h0]
  · intro l _ hl; rw [h0, ite_eq_right (fun h => hl (hi h).symm), zero_mul]
  · simp

omit [Fintype n] [DecidableEq p] in
lemma start_mul_out (h0 : ∀ i j, Ω 0 i j = if i = own j then 1 else 0) (M : Matrix p p ℂ) {i : n} (hi : i ∉ Set.range own) (j : p) : (Ω 0 * M) i j = 0 := by
  rw [Matrix.mul_apply]
  exact sum_eq_zero fun l _ => by rw [h0, ite_eq_right (fun h => hi ⟨l, h.symm⟩), zero_mul]

/-- **Every order of `(H₀ + sV) Ω = Ω a`.** The one of power 0 is `start_order`. -/
theorem order_by_order (h : Bloch e V own Ω a) (hi : Function.Injective own) (hg : Apart e own) (k : ℕ) :
    diagonal (fun i => (e i : ℂ)) * Ω (k + 1) + V * Ω k = ∑ m ∈ range (k + 2), Ω m * a (k + 1 - m) := by
  rw [sum_range_succ, sum_range_succ', Nat.sub_self, Nat.sub_zero]
  simp only [Nat.add_sub_add_right]
  ext i j
  simp only [Matrix.add_apply, Matrix.sum_apply]
  rw [diagonal_mul, h.first, mul_diagonal]
  by_cases hr : i ∈ Set.range own
  · obtain ⟨l, rfl⟩ := hr
    rw [h.inside, start_mul h.start hi, h.next, mul_zero, zero_mul, zero_add, add_zero, sum_eq_zero, zero_add]
    intro m _
    rw [Matrix.mul_apply]; exact sum_eq_zero fun q _ => by rw [h.inside, zero_mul]
  · have hne : ((e (own j) : ℂ) - e i) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hg i hr j)
    have := h.outside k i j hr
    rw [eq_div_iff hne] at this
    rw [start_mul_out h.start _ hr]
    linear_combination (-1 : ℂ) * this

lemma start_order (h : Bloch e V own Ω a) : diagonal (fun i => (e i : ℂ)) * Ω 0 = Ω 0 * a 0 := by
  ext i j
  rw [diagonal_mul, h.first, mul_diagonal, h.start]
  split_ifs with hij
  · rw [hij]; ring
  · ring

end bloch

/-! ### The same as power series -/

open PowerSeries in
/-- A list of matrices, one for each power, as a matrix of power series. -/
noncomputable def ser {m q : Type*} (M : ℕ → Matrix m q ℂ) : Matrix m q (PowerSeries ℂ) := of fun i j => PowerSeries.mk fun k => M k i j

/-- `H₀ + sV` with `s` as the variable. -/
noncomputable def formal (e : n → ℝ) (V : Matrix n n ℂ) : Matrix n n (PowerSeries ℂ) := ser fun k => if k = 0 then diagonal (fun i => (e i : ℂ)) else if k = 1 then V else 0

lemma ser_ext {m q : Type*} {A B : Matrix m q (PowerSeries ℂ)} (h : ∀ i j k, PowerSeries.coeff k (A i j) = PowerSeries.coeff k (B i j)) : A = B := by
  ext i j k; exact h i j k

/-- A product of series, power by power: what `_product` works out. -/
lemma coeff_ser_mul {m q r : Type*} [Fintype q] (M : ℕ → Matrix m q ℂ) (N : ℕ → Matrix q r ℂ) (k : ℕ) (i : m) (j : r) :
    PowerSeries.coeff k ((ser M * ser N) i j) = (∑ u ∈ range (k + 1), M u * N (k - u)) i j := by
  rw [Matrix.mul_apply, map_sum, Matrix.sum_apply]
  simp only [PowerSeries.coeff_mul, ser, of_apply, PowerSeries.coeff_mk, Matrix.mul_apply]
  rw [sum_comm]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v => ∑ l, M u i l * N v l j) k

lemma ser_mul {m q r : Type*} [Fintype q] (M : ℕ → Matrix m q ℂ) (N : ℕ → Matrix q r ℂ) : ser M * ser N = ser fun k => ∑ u ∈ range (k + 1), M u * N (k - u) :=
  ser_ext fun i j k => by rw [coeff_ser_mul]; simp [ser]

section bloch
variable {e : n → ℝ} {V : Matrix n n ℂ} {own : p → n} {Ω : ℕ → Matrix n p ℂ} {a : ℕ → Matrix p p ℂ}

omit [Fintype p] [DecidableEq p] in
lemma formal_mul (M : ℕ → Matrix n p ℂ) (k : ℕ) : (∑ u ∈ range (k + 2), (if u = 0 then diagonal (fun i => (e i : ℂ)) else if u = 1 then V else 0) * M (k + 1 - u))
    = diagonal (fun i => (e i : ℂ)) * M (k + 1) + V * M k := by
  rw [sum_range_succ', sum_range_succ']
  rw [sum_eq_zero (fun u _ => by simp)]
  simp [add_comm]

/-- **The recursion solves the equation for the eigenvectors**, as series in the strength: `(H₀ + sV) Ω = Ω a`. -/
theorem solves (h : Bloch e V own Ω a) (hi : Function.Injective own) (hg : Apart e own) : formal e V * ser Ω = ser Ω * ser a := by
  rw [formal, ser_mul, ser_mul]
  congr 1; funext k
  cases k with
  | zero => simp [start_order h]
  | succ k => rw [formal_mul, order_by_order h hi hg k]

end bloch

/-! ### Made Hermitian -/

/-- Complex conjugates of all coefficients. The strength is a real number. -/
noncomputable def bar : PowerSeries ℂ →+* PowerSeries ℂ := PowerSeries.map (starRingEnd ℂ)

/-- The conjugate transpose, order by order. -/
noncomputable def dag {m q : Type*} (M : Matrix m q (PowerSeries ℂ)) : Matrix q m (PowerSeries ℂ) := (M.map bar)ᵀ

omit [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] in
lemma dag_ser (M : ℕ → Matrix n p ℂ) : dag (ser M) = ser fun k => (M k)ᴴ :=
  ser_ext fun i j k => by simp [dag, ser, bar]

lemma dag_mul {m q r : Type*} [Fintype q] (M : Matrix m q (PowerSeries ℂ)) (N : Matrix q r (PowerSeries ℂ)) : dag (M * N) = dag N * dag M := by
  rw [dag, Matrix.map_mul, transpose_mul]; rfl

omit [Fintype p] in
lemma dag_one : dag (1 : Matrix p p (PowerSeries ℂ)) = 1 := by
  rw [dag, Matrix.map_one _ (map_zero _) (map_one _), transpose_one]

/-- The second loop of `expand`: `x`, the root of `overlap`, and `y`, what undoes it. -/
structure Root (G x y : ℕ → Matrix p p ℂ) : Prop where
  one : x 0 = 1
  next : ∀ k, x (k + 1) = (2⁻¹ : ℂ) • (G (k + 1) - ∑ m ∈ range k, x (m + 1) * x (k - m))
  back : y 0 = 1
  undo : ∀ k, y (k + 1) = -∑ m ∈ range (k + 1), x (m + 1) * y (k - m)

section root
variable {G x y : ℕ → Matrix p p ℂ}

omit [Fintype p] in
lemma ser_one : ser (fun k => if k = 0 then (1 : Matrix p p ℂ) else 0) = 1 := by
  refine ser_ext fun i j k => ?_
  by_cases hij : i = j
  · subst hij; by_cases hk : k = 0 <;> simp [ser, hk, PowerSeries.coeff_one]
  · by_cases hk : k = 0 <;> simp [ser, hk, hij]

/-- **`x` is a root of the overlap**, in every order. -/
theorem root_square (h : Root G x y) (h0 : G 0 = 1) : ser x * ser x = ser G := by
  rw [ser_mul]; congr 1; funext k
  cases k with
  | zero => simp [h.one, h0]
  | succ k =>
    rw [sum_range_succ, sum_range_succ', Nat.sub_self, Nat.sub_zero, h.one, one_mul, mul_one]
    simp only [Nat.add_sub_add_right]
    have := h.next k
    have e2 : (2 : ℂ) • x (k + 1) = G (k + 1) - ∑ m ∈ range k, x (m + 1) * x (k - m) := by rw [this, smul_smul]; norm_num
    rw [two_smul] at e2
    rw [add_assoc, e2]; abel

/-- **`x` is Hermitian**, as the overlap is. -/
theorem root_hermitian (h : Root G x y) (hG : ∀ k, (G k)ᴴ = G k) (k : ℕ) : (x k)ᴴ = x k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero => rw [h.one, conjTranspose_one]
    | succ k =>
      rw [h.next, conjTranspose_smul, conjTranspose_sub, conjTranspose_sum, hG]
      have hs : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
      rw [hs]; congr 2
      rw [← sum_range_reflect]
      refine sum_congr rfl fun m hm => ?_
      have hm := mem_range.mp hm
      rw [conjTranspose_mul, ih _ (by omega), ih _ (by omega)]
      congr 2 <;> omega

/-- **`y` undoes `x`**, in every order. -/
theorem root_inverse (h : Root G x y) : ser x * ser y = 1 := by
  rw [ser_mul, ← ser_one]; congr 1; funext k
  cases k with
  | zero => simp [h.one, h.back]
  | succ k =>
    rw [sum_range_succ', h.one, one_mul, Nat.sub_zero, h.undo]
    simp only [Nat.add_sub_add_right]
    simp

end root

section whole
variable {e : n → ℝ} {V : Matrix n n ℂ} {own : p → n} {Ω : ℕ → Matrix n p ℂ} {a x y : ℕ → Matrix p p ℂ}

/-- `overlap`: the products of the columns of `Ω` with each other. -/
def overlap (Ω : ℕ → Matrix n p ℂ) (k : ℕ) : Matrix p p ℂ := ∑ u ∈ range (k + 1), (Ω u)ᴴ * Ω (k - u)

omit [DecidableEq n] [DecidableEq p] [Fintype p] in
lemma overlap_hermitian (k : ℕ) : (overlap Ω k)ᴴ = overlap Ω k := by
  rw [overlap, conjTranspose_sum, ← sum_range_reflect]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.mp hm
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  congr 3; omega

omit [DecidableEq n] [DecidableEq p] [Fintype p] in
lemma ser_overlap : ser (overlap Ω) = dag (ser Ω) * ser Ω := by rw [dag_ser, ser_mul]; rfl

lemma overlap_zero (h : Bloch e V own Ω a) (hi : Function.Injective own) : overlap Ω 0 = 1 := by
  ext i j
  simp only [overlap, zero_add, range_one, sum_singleton, Nat.sub_self]
  rw [Matrix.mul_apply, sum_eq_single (own i)]
  · rw [conjTranspose_apply, h.start, h.start, ite_eq_left rfl, Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij]
    · rw [ite_eq_right (fun hq => hij (hi hq)), ite_eq_right hij, mul_zero]
  · intro l _ hl; rw [conjTranspose_apply, h.start, ite_eq_right hl, star_zero, zero_mul]
  · simp

/-- `states`: `Ω x⁻¹`. -/
noncomputable def states (Ω : ℕ → Matrix n p ℂ) (y : ℕ → Matrix p p ℂ) (k : ℕ) : Matrix n p ℂ := ∑ u ∈ range (k + 1), Ω u * y (k - u)
/-- `h`: `x a x⁻¹`. -/
noncomputable def energy (x a y : ℕ → Matrix p p ℂ) (k : ℕ) : Matrix p p ℂ := ∑ u ∈ range (k + 1), (∑ w ∈ range (u + 1), x w * a (u - w)) * y (k - u)

omit [Fintype n] [DecidableEq n] [DecidableEq p] in
lemma ser_states : ser (states Ω y) = ser Ω * ser y := by rw [ser_mul]; rfl
omit [DecidableEq p] in
lemma ser_energy : ser (energy x a y) = ser x * ser a * ser y := by rw [ser_mul, ser_mul]; rfl

variable (hB : Bloch e V own Ω a) (hi : Function.Injective own) (hR : Root (overlap Ω) x y)
include hB hi hR

omit [DecidableEq n] hB hi in
/-- What the root does: `y† x = 1`. -/
lemma dag_undo : dag (ser y) * ser x = 1 := by
  have h1 : dag (ser x) = ser x := by rw [dag_ser]; congr 1; funext k; exact root_hermitian hR overlap_hermitian k
  rw [← dag_one, ← root_inverse hR, dag_mul, h1]

/-- **The states are at right angles and of length 1**, in every order of the strength. -/
theorem orthonormal : dag (ser (states Ω y)) * ser (states Ω y) = 1 := by
  have hs := root_square hR (overlap_zero hB hi)
  calc dag (ser (states Ω y)) * ser (states Ω y) = dag (ser y) * (dag (ser Ω) * ser Ω) * ser y := by rw [ser_states, dag_mul]; simp only [Matrix.mul_assoc]
    _ = (dag (ser y) * ser x) * (ser x * ser y) := by rw [← ser_overlap, ← hs]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [dag_undo hR, root_inverse hR, Matrix.mul_one]

/-- **`h` belongs to the states**: `(H₀ + sV) states = states h`, in every order. -/
theorem solves_hermitian (hg : Apart e own) : formal e V * ser (states Ω y) = ser (states Ω y) * ser (energy x a y) := by
  have hyx : ser y * ser x = 1 := mul_eq_one_comm.mp (root_inverse hR)
  calc formal e V * ser (states Ω y) = ser Ω * ser a * ser y := by rw [ser_states, ← Matrix.mul_assoc, solves hB hi hg]
    _ = ser Ω * (ser y * ser x) * ser a * ser y := by rw [hyx, Matrix.mul_one]
    _ = _ := by rw [ser_states, ser_energy]; simp only [Matrix.mul_assoc]

/-- **`h` is Hermitian**, in every order. -/
theorem hermitian (hg : Apart e own) (hV : V.IsHermitian) (k : ℕ) : (energy x a y k)ᴴ = energy x a y k := by
  have hH : dag (formal e V) = formal e V := by
    rw [formal, dag_ser]; congr 1; funext k
    split_ifs
    · rw [diagonal_conjTranspose]; congr 1
    · exact hV
    · simp
  have hU := orthonormal hB hi hR
  have hS := solves_hermitian hB hi hR hg
  have h1 : dag (ser (states Ω y)) * formal e V * ser (states Ω y) = ser (energy x a y) := by rw [Matrix.mul_assoc, hS, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h2 : dag (ser (energy x a y)) = ser (energy x a y) := by
    have hdd : dag (dag (ser (states Ω y))) = ser (states Ω y) := by rw [dag_ser, dag_ser]; congr 1; funext k; exact conjTranspose_conjTranspose _
    rw [← h1, dag_mul, dag_mul, hdd, hH, Matrix.mul_assoc]
  rw [dag_ser] at h2
  ext i j
  have := congrArg (fun M => PowerSeries.coeff k (M i j)) h2
  simpa [ser] using this

/-- The states at strength 0 are the old ones, so `close` holds for them. -/
theorem start_unit : (states Ω y 0)ᴴ * states Ω y 0 = 1 := by
  have h0 : states Ω y 0 = Ω 0 := by simp [states, hR.back]
  rw [h0]; simpa [overlap] using overlap_zero hB hi

omit [Fintype n] [DecidableEq n] hB hi hR in
/-- **`energies`**: the traces of `h` are those of `a`. -/
theorem energies (hR : ser x * ser y = 1) (k : ℕ) : (energy x a y k).trace = (a k).trace := by
  have h1 : (ser (energy x a y)).trace = (ser a).trace := by rw [ser_energy, trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp hR, Matrix.one_mul]
  have := congrArg (PowerSeries.coeff k) h1
  simpa [trace, ser, map_sum] using this

end whole

/-! ### The orders of the textbooks -/

section single
variable {e : n → ℝ} {V : Matrix n n ℂ} {N : n} {Ω : ℕ → Matrix n Unit ℂ} {a : ℕ → Matrix Unit Unit ℂ}

lemma start_apply (h : Bloch e V (fun _ => N) Ω a) (i : n) : (V * Ω 0) i () = V i N := by
  rw [Matrix.mul_apply, sum_eq_single N]
  · simp [h.start]
  · intro l _ hl; rw [h.start, ite_eq_right hl, mul_zero]
  · simp

/-- **The first order is the mean of the change** in the old state. -/
theorem first_order (h : Bloch e V (fun _ => N) Ω a) : a 1 () () = V N N := by rw [h.next, start_apply h]

/-- **What the first order mixes in**: the amplitudes of `mixing`. -/
theorem first_state (h : Bloch e V (fun _ => N) Ω a) {i : n} (hi : i ≠ N) : Ω 1 i () = V i N / (e N - e i) := by
  rw [h.outside 0 i () (by rintro ⟨_, rfl⟩; exact hi rfl), start_apply h]; simp

/-- **The second order is the sum over the other states**: the parts of `mixing`. -/
theorem second_order (h : Bloch e V (fun _ => N) Ω a) (hV : V.IsHermitian) :
    a 2 () () = ((∑ i ∈ univ.erase N, Complex.normSq (V i N) / (e N - e i) : ℝ) : ℂ) := by
  rw [h.next, Matrix.mul_apply, ← add_sum_erase _ _ (mem_univ N), h.inside 0 (), mul_zero, zero_add, Complex.ofReal_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [first_state h (ne_of_mem_erase hi), ← hV.apply N i, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, Complex.ofReal_sub, mul_div_assoc]; rfl

/-- **The second order lowers the lowest level**, or leaves it where it is. -/
theorem second_lowers (hl : ∀ i, i ≠ N → e N < e i) : ∑ i ∈ univ.erase N, Complex.normSq (V i N) / (e N - e i) ≤ 0 :=
  sum_nonpos fun i hi => div_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (sub_nonpos.mpr (hl i (ne_of_mem_erase hi)).le)

end single

/-! ### How near a finite sum is -/

omit [Fintype n] in
lemma whole_hermitian {e : n → ℝ} {V : Matrix n n ℂ} (hV : V.IsHermitian) (s : ℝ) : (whole e V s).IsHermitian := by
  unfold whole
  refine IsHermitian.add ?_ ?_
  · rw [IsHermitian, diagonal_conjTranspose]; congr 1
  · rw [IsHermitian, conjTranspose_smul, hV]; simp

/-- `H₀ + sV` has a level that is not above the first order of any other: so the lowest level is never above it. -/
theorem first_above {e : n → ℝ} {V : Matrix n n ℂ} (hV : V.IsHermitian) (s : ℝ) (N : n) : ∃ i, (whole_hermitian (e := e) hV s).eigenvalues i ≤ e N + s * (V N N).re := by
  set hH := whole_hermitian (e := e) hV s
  by_contra! hc
  have hb := hH.eigenvectorBasis.sum_sq_norm_inner_right (EuclideanSpace.single N (1 : ℂ))
  simp only [EuclideanSpace.inner_single_right, one_mul, RCLike.norm_conj, PiLp.norm_single, norm_one, one_pow] at hb
  have hd : (whole e V s N N).re = ∑ i, hH.eigenvalues i * ‖hH.eigenvectorBasis i N‖ ^ 2 := by
    conv_lhs => rw [hH.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, Complex.star_def, Complex.mul_conj, Function.comp_apply, Complex.normSq_eq_norm_sq]
    rw [Complex.re_ofReal_mul]; exact mul_comm _ _
  have hw : (whole e V s N N).re = e N + s * (V N N).re := by simp [whole]
  have hs : ∑ i, (e N + s * (V N N).re) * ‖hH.eigenvectorBasis i N‖ ^ 2 < ∑ i, hH.eigenvalues i * ‖hH.eigenvectorBasis i N‖ ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, hH.eigenvectorBasis i N ≠ 0 := by
      by_contra! h0
      simp [h0] at hb
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hc j).le (sq_nonneg _)) ⟨i, mem_univ i, mul_lt_mul_of_pos_right (hc i) (pow_pos (norm_pos_iff.mpr hi) 2)⟩
  rw [← mul_sum, hb, mul_one, ← hd, hw] at hs
  exact lt_irrefl _ hs

open WithLp in
/-- A level lies as near to `E` as `v` is from solving the equation with it. -/
lemma level_near {H : Matrix n n ℂ} (hH : H.IsHermitian) {E : ℝ} {v : n → ℂ} (hv : v ≠ 0) {D : ℝ} (hD : ‖toLp 2 (H *ᵥ v - (E : ℂ) • v)‖ ≤ D * ‖toLp 2 v‖) :
    ∃ i, |hH.eigenvalues i - E| ≤ D := by
  by_contra! hc
  have hpos : 0 < ‖toLp 2 v‖ := norm_pos_iff.mpr (by simpa using hv)
  have hD0 : 0 ≤ D := by
    by_contra! h; exact absurd (hD.trans_lt (mul_neg_of_neg_of_pos h hpos)) (not_lt.mpr (norm_nonneg _))
  have hin : ∀ i, inner ℂ (hH.eigenvectorBasis i) (toLp 2 (H *ᵥ v - (E : ℂ) • v)) = ((hH.eigenvalues i - E : ℝ) : ℂ) * inner ℂ (hH.eigenvectorBasis i) (toLp 2 v) := fun i => by
    have h1 : star (ofLp (hH.eigenvectorBasis i)) ᵥ* H = (hH.eigenvalues i : ℂ) • star (ofLp (hH.eigenvectorBasis i)) := by
      have := congrArg star (hH.mulVec_eigenvectorBasis i)
      rw [star_mulVec, hH.eq] at this
      rw [this]; ext j; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct_comm _ (star _), dotProduct_sub, dotProduct_smul, dotProduct_mulVec, h1, smul_dotProduct, smul_eq_mul, Complex.ofReal_sub]
    ring
  have h1 := hH.eigenvectorBasis.sum_sq_norm_inner_right (toLp 2 (H *ᵥ v - (E : ℂ) • v))
  have h2 := hH.eigenvectorBasis.sum_sq_norm_inner_right (toLp 2 v)
  have h3 : ∑ i, D ^ 2 * ‖inner ℂ (hH.eigenvectorBasis i) (toLp 2 v)‖ ^ 2 < ∑ i, ‖inner ℂ (hH.eigenvectorBasis i) (toLp 2 (H *ᵥ v - (E : ℂ) • v))‖ ^ 2 := by
    have key : ∀ i, D ^ 2 < (hH.eigenvalues i - E) ^ 2 := fun i => by rw [← sq_abs (hH.eigenvalues i - E)]; exact pow_lt_pow_left₀ (hc i) hD0 two_ne_zero
    obtain ⟨i, hi⟩ : ∃ i, inner ℂ (hH.eigenvectorBasis i) (toLp 2 v) ≠ 0 := by
      by_contra! h0
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at h2
      exact absurd h2.symm (pow_pos hpos 2).ne'
    have hn : ∀ i, ‖inner ℂ (hH.eigenvectorBasis i) (toLp 2 (H *ᵥ v - (E : ℂ) • v))‖ ^ 2 = (hH.eigenvalues i - E) ^ 2 * ‖inner ℂ (hH.eigenvectorBasis i) (toLp 2 v)‖ ^ 2 := fun i => by
      rw [hin, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [hn]
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (key j).le (sq_nonneg _)) ⟨i, mem_univ i, mul_lt_mul_of_pos_right (key i) (pow_pos (norm_pos_iff.mpr hi) 2)⟩
  rw [← mul_sum, h1, h2, ← mul_pow] at h3
  exact absurd (pow_le_pow_left₀ (norm_nonneg _) hD 2) (not_le.mpr h3)

/-- `at`: the sum up to the order `N`. -/
noncomputable def upTo {m q : Type*} (M : ℕ → Matrix m q ℂ) (N : ℕ) (s : ℝ) : Matrix m q ℂ := ∑ k ∈ range (N + 1), (s : ℂ) ^ k • M k

lemma ser_injective {m q : Type*} {A B : ℕ → Matrix m q ℂ} (h : ser A = ser B) : A = B := by
  funext k; ext i j
  have := congrArg (fun M => PowerSeries.coeff k (M i j)) h
  simpa [ser] using this

omit [DecidableEq p] in
/-- What a sum up to an order leaves over: only powers above that order. -/
lemma left_over {e : n → ℝ} {V : Matrix n n ℂ} {U : ℕ → Matrix n p ℂ} {h : ℕ → Matrix p p ℂ} (hU : formal e V * ser U = ser U * ser h) (N : ℕ) (s : ℝ) :
    whole e V s * upTo U N s - upTo U N s * upTo h N s = (s : ℂ) ^ (N + 1) • (V * U N)
      - ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1) with N < i + j, (s : ℂ) ^ (i + j) • (U i * h j) := by
  have hc : ∀ k, (∑ u ∈ range (k + 1), (if u = 0 then diagonal (fun i => (e i : ℂ)) else if u = 1 then V else 0) * U (k - u)) = ∑ u ∈ range (k + 1), U u * h (k - u) := by
    rw [formal, ser_mul, ser_mul] at hU
    exact fun k => congrFun (ser_injective hU) k
  have h0 : diagonal (fun i => (e i : ℂ)) * U 0 = U 0 * h 0 := by simpa using hc 0
  have hs : ∀ k, diagonal (fun i => (e i : ℂ)) * U (k + 1) + V * U k = ∑ u ∈ range (k + 2), U u * h (k + 1 - u) := fun k => by rw [← formal_mul, ← hc (k + 1)]
  have hl : ∀ M, whole e V s * upTo U M s = ∑ k ∈ range (M + 1), (s : ℂ) ^ k • (∑ u ∈ range (k + 1), U u * h (k - u)) + (s : ℂ) ^ (M + 1) • (V * U M) := by
    intro M
    induction M with
    | zero => simp [whole, upTo, Matrix.add_mul, h0]
    | succ M ih =>
      rw [upTo, sum_range_succ, Matrix.mul_add, ← upTo, ih, sum_range_succ _ (M + 1), ← hs M]
      simp only [whole, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
      rw [← pow_succ]; abel
  have hp : upTo U N s * upTo h N s = ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1), (s : ℂ) ^ (i + j) • (U i * h j) := by
    rw [upTo, upTo, Matrix.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum]
    exact sum_congr rfl fun j _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]
  have hd : ∑ k ∈ range (N + 1), (s : ℂ) ^ k • (∑ u ∈ range (k + 1), U u * h (k - u)) = ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1) with ¬ N < i + j, (s : ℂ) ^ (i + j) • (U i * h j) := by
    simp only [smul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun x _ => ⟨x.2, x.1 - x.2⟩) (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, u⟩ hx; simp only [mem_sigma, mem_range, mem_filter] at hx ⊢; omega
    · rintro ⟨i, j⟩ hx; simp only [mem_sigma, mem_range, mem_filter] at hx ⊢; omega
    · rintro ⟨k, u⟩ hx; simp only [mem_sigma, mem_range] at hx; simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
    · rintro ⟨i, j⟩ hx; simp
    · rintro ⟨k, u⟩ hx; simp only [mem_sigma, mem_range] at hx; simp only; rw [show u + (k - u) = k by omega]
  rw [hl, hp, hd]
  have : ∀ i ∈ range (N + 1), ∑ j ∈ range (N + 1), (s : ℂ) ^ (i + j) • (U i * h j)
      = ∑ j ∈ range (N + 1) with N < i + j, (s : ℂ) ^ (i + j) • (U i * h j) + ∑ j ∈ range (N + 1) with ¬ N < i + j, (s : ℂ) ^ (i + j) • (U i * h j) :=
    fun i _ => (sum_filter_add_sum_filter_not _ _ _).symm
  rw [sum_congr rfl this, sum_add_distrib]; abel

open WithLp in
open scoped Matrix.Norms.L2Operator in
/-- **How near a finite sum comes.** Each energy `E` of the sum up to the order `N` is within `C |s|^(N+1)` of a level of `H₀ + sV`, for every strength up to `δ`. -/
theorem close {e : n → ℝ} {V : Matrix n n ℂ} {U : ℕ → Matrix n p ℂ} {h : ℕ → Matrix p p ℂ} (hV : V.IsHermitian) (hU : formal e V * ser U = ser U * ser h)
    (h1 : (U 0)ᴴ * U 0 = 1) (N : ℕ) :
    ∃ C : ℝ, ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → ∀ (E : ℝ) (z : p → ℂ), z ≠ 0 → upTo h N s *ᵥ z = (E : ℂ) • z → ∃ i, |(whole_hermitian (e := e) hV s).eigenvalues i - E| ≤ C * |s| ^ (N + 1) := by
  set K := ‖V * U N‖ + ∑ i ∈ range (N + 1), ∑ j ∈ range (N + 1) with N < i + j, ‖U i * h j‖ with hK
  set B := ∑ k ∈ range N, ‖U (k + 1)‖ with hB
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => norm_nonneg _
  have hK0 : 0 ≤ K := add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨2 * K, min 1 (1 / (2 * (B + 1))), lt_min one_pos (by positivity), fun s hs E z hz hE => ?_⟩
  have hs1 : |s| ≤ 1 := hs.trans (min_le_left _ _)
  have hs2 : |s| * B ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right (hs.trans (min_le_right _ _)) (by linarith : (0 : ℝ) ≤ B + 1)
    have h3 : 1 / (2 * (B + 1)) * (B + 1) = 1 / 2 := by field_simp
    nlinarith [abs_nonneg s]
  have hp : ∀ k, ‖(s : ℂ) ^ k‖ = |s| ^ k := fun k => by rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  -- the states are nearly as long as `z`
  have hz0 : ‖toLp 2 (U 0 *ᵥ z)‖ = ‖toLp 2 z‖ := by
    have : inner ℂ (toLp 2 (U 0 *ᵥ z)) (toLp 2 (U 0 *ᵥ z)) = inner ℂ (toLp 2 z) (toLp 2 z) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct_comm _ (star _)]
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have h4 : ‖toLp 2 (U 0 *ᵥ z)‖ ^ 2 = ‖toLp 2 z‖ ^ 2 := by exact_mod_cast this
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h4
  have hrest : upTo U N s = ∑ k ∈ range N, (s : ℂ) ^ (k + 1) • U (k + 1) + U 0 := by rw [upTo, sum_range_succ']; simp
  have hsmall : ‖∑ k ∈ range N, (s : ℂ) ^ (k + 1) • U (k + 1)‖ ≤ 1 / 2 := by
    refine (norm_sum_le _ _).trans (le_trans ?_ hs2)
    rw [hB, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [norm_smul, hp, pow_succ]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hs1)) (norm_nonneg _)
  have hlong : ‖toLp 2 z‖ ≤ 2 * ‖toLp 2 (upTo U N s *ᵥ z)‖ := by
    have h5 : toLp 2 (U 0 *ᵥ z) = toLp 2 (upTo U N s *ᵥ z) - toLp 2 ((∑ k ∈ range N, (s : ℂ) ^ (k + 1) • U (k + 1)) *ᵥ z) := by
      rw [hrest, Matrix.add_mulVec, ← WithLp.toLp_sub, add_sub_cancel_left]
    have h6 := (l2_opNorm_mulVec (∑ k ∈ range N, (s : ℂ) ^ (k + 1) • U (k + 1)) (toLp 2 z)).trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
    have h7 := norm_sub_le (toLp 2 (upTo U N s *ᵥ z)) (toLp 2 ((∑ k ∈ range N, (s : ℂ) ^ (k + 1) • U (k + 1)) *ᵥ z))
    rw [← h5, hz0] at h7
    have h8 : ‖toLp 2 ((∑ k ∈ range N, (s : ℂ) ^ (k + 1) • U (k + 1)) *ᵥ z)‖ ≤ 1 / 2 * ‖toLp 2 z‖ := h6
    linarith
  -- and miss the equation by the powers left out
  have hR : ‖whole e V s * upTo U N s - upTo U N s * upTo h N s‖ ≤ K * |s| ^ (N + 1) := by
    rw [left_over hU, hK, add_mul, sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_smul, hp, mul_comm]) ((norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)))
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_smul, hp, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hs1 (mem_filter.mp hj).2) (norm_nonneg _)
  have hne : upTo U N s *ᵥ z ≠ 0 := fun h0 => by
    rw [h0, WithLp.toLp_zero, norm_zero, mul_zero] at hlong
    exact hz (by simpa using le_antisymm hlong (norm_nonneg _))
  refine level_near _ hne ?_
  have he : whole e V s *ᵥ (upTo U N s *ᵥ z) - (E : ℂ) • (upTo U N s *ᵥ z) = (whole e V s * upTo U N s - upTo U N s * upTo h N s) *ᵥ z := by
    rw [Matrix.sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hE, mulVec_smul]
  rw [he]
  calc _ ≤ ‖whole e V s * upTo U N s - upTo U N s * upTo h N s‖ * ‖toLp 2 z‖ := l2_opNorm_mulVec _ (toLp 2 z)
    _ ≤ (K * |s| ^ (N + 1)) * (2 * ‖toLp 2 (upTo U N s *ᵥ z)‖) := mul_le_mul hR hlong (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-! ### Two levels -/

/-- The levels of the matrix with 0 and 1 + bs on its diagonal and sv beside it: `(1 + bs ∓ √((1 + bs)² + 4s²v²))/2`. -/
theorem two_levels (b v s : ℝ) (E : ℝ) :
    (!![0, s * v; s * v, 1 + b * s] - E • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0
      ↔ E = (1 + b * s - √((1 + b * s) ^ 2 + 4 * s ^ 2 * v ^ 2)) / 2 ∨ E = (1 + b * s + √((1 + b * s) ^ 2 + 4 * s ^ 2 * v ^ 2)) / 2 := by
  have hq : √((1 + b * s) ^ 2 + 4 * s ^ 2 * v ^ 2) ^ 2 = (1 + b * s) ^ 2 + 4 * s ^ 2 * v ^ 2 := Real.sq_sqrt (by positivity)
  set q := √((1 + b * s) ^ 2 + 4 * s ^ 2 * v ^ 2)
  have hd : (!![0, s * v; s * v, 1 + b * s] - E • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (E - (1 + b * s - q) / 2) * (E - (1 + b * s + q) / 2) := by
    rw [det_fin_two]; simp; linear_combination (1 / 4 : ℝ) * hq
  rw [hd, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- They never meet at a real strength, as long as they are coupled. -/
theorem two_apart {b v : ℝ} (hv : v ≠ 0) (s : ℝ) : 0 < (1 + b * s) ^ 2 + 4 * s ^ 2 * v ^ 2 := by
  by_cases hs : s = 0
  · simp [hs]
  · have : 0 < s ^ 2 * v ^ 2 := by positivity
    nlinarith [sq_nonneg (1 + b * s)]

/-- **At a complex strength they do**, at `−1/(b ± 2iv)` and nowhere else. -/
theorem two_meet {b v : ℝ} (hv : v ≠ 0) (s : ℂ) :
    (1 + b * s) ^ 2 + 4 * s ^ 2 * v ^ 2 = 0 ↔ s = -1 / (b + 2 * v * Complex.I) ∨ s = -1 / (b - 2 * v * Complex.I) := by
  have h1 : (b + 2 * v * Complex.I : ℂ) ≠ 0 := fun h => hv (by simpa using congrArg Complex.im h)
  have h2 : (b - 2 * v * Complex.I : ℂ) ≠ 0 := fun h => hv (by simpa using congrArg Complex.im h)
  have hf : (1 + b * s) ^ 2 + 4 * s ^ 2 * v ^ 2 = (s * (b + 2 * v * Complex.I) + 1) * (s * (b - 2 * v * Complex.I) + 1) := by
    linear_combination (4 * s ^ 2 * v ^ 2 : ℂ) * Complex.I_sq
  rw [hf, mul_eq_zero, eq_div_iff h1, eq_div_iff h2, eq_neg_iff_add_eq_zero, eq_neg_iff_add_eq_zero]

/-- **Which is how far the series can reach**: both lie `1/√(b² + 4v²)` from 0. -/
theorem two_reach (b v : ℝ) : ‖(-1 / (b + 2 * v * Complex.I) : ℂ)‖ = 1 / √(b ^ 2 + 4 * v ^ 2) ∧ ‖(-1 / (b - 2 * v * Complex.I) : ℂ)‖ = 1 / √(b ^ 2 + 4 * v ^ 2) := by
  constructor <;>
  · rw [norm_div, norm_neg, norm_one, Complex.norm_def, Complex.normSq_apply]
    congr 2
    simp; ring

end QMKitChecks.Perturbation
