/-
# Number states: counting quanta in one mode or several

`python/qmkit/fock.py` and the same in `js/qmkit.js`. Matrices are functions of a row and a column, laid out as NumPy does it, so that `kron` here is
`np.kron` with its places.

* `counts`, `commutator` : for the matrix of `lower`, `a†a` counts the quanta and `[a, a†] = 1`, but for `−(size − 1)` in the last state.
* `amplitude_eq`, `poisson_eq`, `coherent_eq` : the loop of `_amplitudes` gives `e^{−|α|²/2} |α|ⁿ/√n!`, and so `poisson` and `coherent` give what they
  promise.
* `coherent_lowered` : `lower` makes `α` times itself of a coherent state, up to the last place below the cut.
* `lost_rest`, `tailRun_eq`, `lost_tail`, `tail_stops`, `coherent_whole` : the two ways to work out `lost` both give the weight from `size` on, the loop to
  within its own rule for stopping, and with what is kept it makes 1.
* `modes_commute`, `mode_commutator` : the matrices of `modes` for any number of modes: different ones commute, with each other's adjoints too, and each has
  the commutator of `lower`.
* `anticommute`, `anticommute_adjoint` : the matrices of `fermions` obey `{c_i, c_j} = 0` and `{c_i, c_j†} = δ_ij` for any number of modes.
* `fermion_bits` : `js/qmkit.js`, which sets each entry by the bits of its place, makes the same matrices.
* `split_norm` : in `beam_splitter` what comes out and `lost` make up what came in.
* `block_eq`, `split_exact` : it is `e^{−iθ(e^{iφ} a†b + e^{−iφ} a b†)}` on the states of each total, and what stays below the sizes is exact.
* `first_quantum`, `second_quantum` : it takes `a†` to `cos θ a† − i e^{−iφ} sin θ b†` and `b†` to `cos θ b† − i e^{iφ} sin θ a†`.

Not here: rounding, and that `lost` of `beam_splitter` is left out where a total has nothing in it, which adds nothing.
-/
import QMKitChecks.Recurrence
import QMKitChecks.SpinTurn
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.List.GetD
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Real Finset

namespace QMKitChecks.Fock

/-!
 ### Matrices as the code lays them out

An entry is found by its row and its column, counted from 0, and a product runs over the places below the size.
-/

/-- `np.eye`. -/
def eye (x y : ℕ) : ℝ := if x = y then 1 else 0

/-- `A @ B` for matrices of the size `n`. -/
def mul (n : ℕ) (A B : ℕ → ℕ → ℝ) (x z : ℕ) : ℝ := ∑ y ∈ range n, A x y * B y z

/-- `A.T`, the adjoint of a real matrix. -/
def tr (A : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ := A y x

/-- `np.kron(A, B)`, where `B` has the size `p`: the place `i·p + k` is the place `i` of the one and `k` of the other. -/
def kron (p : ℕ) (A B : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ := A (x / p) (y / p) * B (x % p) (y % p)

/-- `lower(size)`: the roots of 1, 2, … on the line above the diagonal. -/
noncomputable def lower (size x y : ℕ) : ℝ := if y = x + 1 ∧ y < size then √y else 0

theorem mul_tr (n : ℕ) (A B : ℕ → ℕ → ℝ) (x z : ℕ) : tr (mul n A B) x z = mul n (tr B) (tr A) x z := by
  simp only [tr, mul]; exact sum_congr rfl fun y _ => mul_comm _ _

theorem kron_tr (p : ℕ) (A B : ℕ → ℕ → ℝ) : tr (kron p A B) = kron p (tr A) (tr B) := rfl

theorem eye_tr : tr eye = eye := by funext x y; simp [tr, eye, eq_comm]

theorem mul_eye {n z : ℕ} (A : ℕ → ℕ → ℝ) (x : ℕ) (hz : z < n) : mul n A eye x z = A x z := by simp [mul, eye, hz]

theorem eye_mul {n x : ℕ} (A : ℕ → ℕ → ℝ) (z : ℕ) (hx : x < n) : mul n eye A x z = A x z := by simp [mul, eye, hx]

/-- A sum over all places of a product is one over the places of both. -/
theorem sum_places (m p : ℕ) (f : ℕ → ℝ) : ∑ y ∈ range (m * p), f y = ∑ i ∈ range m, ∑ k ∈ range p, f (i * p + k) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- **Products of Kronecker products are taken factor by factor.** -/
theorem mul_kron (m p : ℕ) (hp : 0 < p) (A B C D : ℕ → ℕ → ℝ) (x z : ℕ) :
    mul (m * p) (kron p A B) (kron p C D) x z = kron p (mul m A C) (mul p B D) x z := by
  simp only [mul, kron]
  rw [sum_places m p, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  rw [show (i * p + k) / p = i by rw [mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hk, add_zero],
    show (i * p + k) % p = k by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]]
  ring

/-- Three factors may be put together from either end. -/
theorem kron_assoc (p q : ℕ) (A B C : ℕ → ℕ → ℝ) : kron p (kron q A B) C = kron (q * p) A (kron p B C) := by
  funext x y
  have h (x : ℕ) : x % (q * p) / p = x / p % q := by rw [mul_comm]; exact Nat.mod_mul_right_div_self x p q
  simp only [kron, h, Nat.mod_mul_left_mod, Nat.div_div_eq_div_mul]
  rw [mul_comm p q]; ring

theorem kron_eye (p : ℕ) : kron p eye eye = eye := by
  funext x y
  simp only [kron, eye]
  by_cases h : x = y
  · simp [h]
  · rw [ite_eq_right h]
    by_cases h1 : x / p = y / p
    · have : x % p ≠ y % p := fun h2 => h (by rw [← Nat.div_add_mod x p, ← Nat.div_add_mod y p, h1, h2])
      simp [this]
    · simp [h1]

/-! ### One mode -/

theorem lower_up (size x z : ℕ) : mul size (lower size) (tr (lower size)) x z = if x = z ∧ x + 1 < size then (x : ℝ) + 1 else 0 := by
  simp only [mul, tr, lower]
  by_cases h : x + 1 < size
  · rw [sum_eq_single (x + 1)]
    · by_cases hz : x = z
      · subst hz; simp only [h, and_self, ite_true]; rw [mul_self_sqrt (by positivity)]; push_cast; ring
      · rw [ite_eq_right (c := x = z ∧ x + 1 < size) (fun e => hz e.1), ite_eq_right (c := x + 1 = z + 1 ∧ x + 1 < size) (fun e => hz (by omega)), mul_zero]
    · intro y _ hy; rw [ite_eq_right (fun e => hy e.1), zero_mul]
    · intro hn; exact absurd (mem_range.2 h) hn
  · rw [ite_eq_right (fun e => h e.2)]
    exact sum_eq_zero fun y hy => by rw [ite_eq_right (fun e => h (by omega)), zero_mul]

/-- **`a†a` counts**: `lower.T @ lower` has the numbers 0, 1, 2, … on its diagonal and nothing beside it. -/
theorem counts {size x z : ℕ} (hx : x < size) : mul size (tr (lower size)) (lower size) x z = if x = z then (x : ℝ) else 0 := by
  simp only [mul, tr, lower]
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h
    rw [sum_eq_zero fun y _ => by rw [ite_eq_right (by omega), zero_mul]]; simp
  · rw [sum_eq_single (x - 1)]
    · rw [ite_eq_left ⟨by omega, hx⟩]
      by_cases hz : x = z
      · subst hz; rw [ite_eq_left ⟨by omega, hx⟩, ite_eq_left rfl, mul_self_sqrt (by positivity)]
      · rw [ite_eq_right (by omega), ite_eq_right hz, mul_zero]
    · intro y _ hy; rw [ite_eq_right (by omega), zero_mul]
    · intro hn; exact absurd (mem_range.2 (by omega)) hn

/-- **`[a, a†] = 1` but for the last state**, where the cut leaves `−(size − 1)`. -/
theorem commutator {size x z : ℕ} (hx : x < size) :
    mul size (lower size) (tr (lower size)) x z - mul size (tr (lower size)) (lower size) x z
      = if x = z then (if x + 1 = size then -((size : ℝ) - 1) else 1) else 0 := by
  rw [lower_up, counts hx]
  by_cases h : x = z
  · by_cases h1 : x + 1 = size
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_left h, ite_eq_left h1, ← h1]; push_cast; ring
    · rw [ite_eq_left ⟨h, by omega⟩, ite_eq_left h, ite_eq_left h, ite_eq_right h1]; ring
  · rw [ite_eq_right (fun e => h e.1), ite_eq_right h, ite_eq_right h]; ring

/-! ### Several modes -/

/-- The entry `j` of `modes(sizes)`: `kron(kron(eye, lower(s)), eye)`, where `after` is the product of the sizes that follow. -/
noncomputable def mode (sizes : List ℕ) (j : ℕ) : ℕ → ℕ → ℝ :=
  kron (sizes.drop (j + 1)).prod (kron (sizes.getD j 1) eye (lower (sizes.getD j 1))) eye

/-- Two modes, the first before the second, in the same two factors: one acts on the one, and the other on the other. -/
theorem split {sizes : List ℕ} {i j : ℕ} (hij : i < j) (hj : j < sizes.length) : ∃ L R : ℕ → ℕ → ℝ,
    mode sizes i = kron (sizes.drop (i + 1)).prod L eye ∧ mode sizes j = kron (sizes.drop (i + 1)).prod eye R := by
  -- What follows `i`: what is between the two, then the size of `j`, then what follows `j`.
  have key : (sizes.drop (i + 1)).prod = ((sizes.drop (i + 1)).take (j - (i + 1))).prod * (sizes.getD j 1 * (sizes.drop (j + 1)).prod) := by
    conv_lhs => rw [← List.take_append_drop (j - (i + 1)) (sizes.drop (i + 1)), List.prod_append, List.drop_drop, show i + 1 + (j - (i + 1)) = j by omega,
      List.drop_eq_getElem_cons hj, List.prod_cons]
    rw [List.getD_eq_getElem _ _ hj]
  refine ⟨_, kron (sizes.getD j 1 * (sizes.drop (j + 1)).prod) eye (kron (sizes.drop (j + 1)).prod (lower (sizes.getD j 1)) eye), rfl, ?_⟩
  rw [key, ← kron_assoc, kron_eye, mode, kron_assoc]

theorem prod_split {sizes : List ℕ} {i : ℕ} (hi : i < sizes.length) :
    sizes.prod = ((sizes.take i).prod * sizes.getD i 1) * (sizes.drop (i + 1)).prod := by
  conv_lhs => rw [← List.take_append_drop i sizes, List.prod_append, List.drop_eq_getElem_cons hi, List.prod_cons]
  rw [List.getD_eq_getElem _ _ hi]; ring

theorem factors_commute {m p : ℕ} (hp : 0 < p) (L R : ℕ → ℕ → ℝ) {x z : ℕ} (hx : x < m * p) (hz : z < m * p) :
    mul (m * p) (kron p L eye) (kron p eye R) x z = mul (m * p) (kron p eye R) (kron p L eye) x z := by
  have hd {x : ℕ} (hx : x < m * p) : x / p < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hm (x : ℕ) : x % p < p := Nat.mod_lt _ hp
  rw [mul_kron _ _ hp, mul_kron _ _ hp]
  simp only [kron]
  rw [mul_eye _ _ (hd hz), eye_mul _ _ (hm _), eye_mul _ _ (hd hx), mul_eye _ _ (hm _)]

/-- **Operators of different modes commute**, `a_i a_j = a_j a_i` and `a_i a_j† = a_j† a_i`, for any number of modes of any sizes. -/
theorem modes_commute {sizes : List ℕ} (pos : ∀ s ∈ sizes, 0 < s) {i j : ℕ} (hij : i ≠ j) (hi : i < sizes.length) (hj : j < sizes.length)
    {x z : ℕ} (hx : x < sizes.prod) (hz : z < sizes.prod) :
    mul sizes.prod (mode sizes i) (mode sizes j) x z = mul sizes.prod (mode sizes j) (mode sizes i) x z ∧
      mul sizes.prod (mode sizes i) (tr (mode sizes j)) x z = mul sizes.prod (tr (mode sizes j)) (mode sizes i) x z := by
  have pp (i : ℕ) : 0 < (sizes.drop (i + 1)).prod := List.prod_pos fun s hs => pos s (List.mem_of_mem_drop hs)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · obtain ⟨L, R, h1, h2⟩ := split h hj
    rw [h1, h2, kron_tr, eye_tr]
    rw [prod_split hi] at hx hz ⊢
    exact ⟨factors_commute (pp i) L R hx hz, factors_commute (pp i) L (tr R) hx hz⟩
  · obtain ⟨L, R, h1, h2⟩ := split h hi
    rw [h1, h2, kron_tr, eye_tr]
    rw [prod_split hj] at hx hz ⊢
    exact ⟨(factors_commute (pp j) L R hx hz).symm, (factors_commute (pp j) (tr L) R hx hz).symm⟩

/-- Each mode has the commutator of `lower` alone: 1, but where that mode is in its last state. The place `x` holds `x / after % s` quanta of the mode. -/
theorem mode_commutator {sizes : List ℕ} (pos : ∀ s ∈ sizes, 0 < s) {j : ℕ} (hj : j < sizes.length) {x : ℕ} (hx : x < sizes.prod) (z : ℕ) :
    mul sizes.prod (mode sizes j) (tr (mode sizes j)) x z - mul sizes.prod (tr (mode sizes j)) (mode sizes j) x z
      = if x = z then (if x / (sizes.drop (j + 1)).prod % sizes.getD j 1 + 1 = sizes.getD j 1 then -((sizes.getD j 1 : ℝ) - 1) else 1) else 0 := by
  set s := sizes.getD j 1 with hs
  set p := (sizes.drop (j + 1)).prod with hp
  have pp : 0 < p := List.prod_pos fun s hs => pos s (List.mem_of_mem_drop hs)
  have ps : 0 < s := by rw [hs, List.getD_eq_getElem _ _ hj]; exact pos _ (List.getElem_mem hj)
  rw [mode, ← hs, ← hp, kron_tr, kron_tr, eye_tr]
  rw [prod_split hj, ← hs, ← hp] at hx ⊢
  have hd {x : ℕ} (hx : x < (sizes.take j).prod * s * p) : x / p / s < (sizes.take j).prod :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
  rw [mul_kron _ _ pp, mul_kron _ _ pp, kron, kron, mul_kron _ _ ps, mul_kron _ _ ps, kron, kron, eye_mul _ _ (hd hx), eye_mul _ _ (Nat.mod_lt _ pp)]
  have c := commutator (size := s) (x := x / p % s) (z := z / p % s) (Nat.mod_lt _ ps)
  have e : eye x z = eye (x / p / s) (z / p / s) * eye (x / p % s) (z / p % s) * eye (x % p) (z % p) := by
    have h1 := congrFun (congrFun (kron_eye p) x) z
    have h2 := congrFun (congrFun (kron_eye s) (x / p)) (z / p)
    rw [← h1, kron, ← h2, kron]
  have f : (if x = z then (if x / p % s + 1 = s then -((s : ℝ) - 1) else 1) else 0) = eye x z * (if x / p % s + 1 = s then -((s : ℝ) - 1) else 1) := by
    unfold eye; split <;> simp
  rw [f, e]
  have g : eye (x / p % s) (z / p % s) * (if x / p % s + 1 = s then -((s : ℝ) - 1) else 1)
      = mul s (lower s) (tr (lower s)) (x / p % s) (z / p % s) - mul s (tr (lower s)) (lower s) (x / p % s) (z / p % s) := by
    rw [c]; unfold eye; split <;> simp
  linear_combination (-(eye (x / p / s) (z / p / s) * eye (x % p) (z % p))) * g

/-! ### Fermions -/

/-- `np.diag([1.0, -1.0])`. -/
def sign (x y : ℕ) : ℝ := if x = y then (if x = 0 then 1 else -1) else 0

/-- The loop of `fermions`: from `np.ones((1, 1))`, one factor of the size 2 after the other. -/
def string (X : ℕ → ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun _ _ => 1
  | k + 1 => kron 2 (string X k) (X k)

/-- What the loop puts at the mode `k` for the operator of the mode `j`: the sign before it, `lower(2)` at it, nothing after it. -/
noncomputable def factor (j k : ℕ) : ℕ → ℕ → ℝ := if k < j then sign else if k = j then lower 2 else eye

/-- `fermions(modes)[j]`. -/
noncomputable def fermion (modes j : ℕ) : ℕ → ℕ → ℝ := string (factor j) modes

/-- Two matrices of two rows are the same. -/
def Same (A B : ℕ → ℕ → ℝ) : Prop := ∀ x < 2, ∀ y < 2, A x y = B x y

theorem string_congr {X Y : ℕ → ℕ → ℕ → ℝ} {n : ℕ} (h : ∀ k < n, Same (X k) (Y k)) : string X n = string Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x y
    simp only [string, kron]
    rw [ih fun k hk => h k (by omega), h n (by omega) _ (Nat.mod_lt _ two_pos) _ (Nat.mod_lt _ two_pos)]

theorem string_mul (X Y : ℕ → ℕ → ℕ → ℝ) (n x z : ℕ) : mul (2 ^ n) (string X n) (string Y n) x z = string (fun k => mul 2 (X k) (Y k)) n x z := by
  induction n generalizing x z with
  | zero => simp [string, mul]
  | succ n ih => simp only [string]; rw [pow_succ, mul_kron _ _ two_pos, kron, kron, ih]

theorem string_tr (X : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : tr (string X n) = string (fun k => tr (X k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [string]; rw [kron_tr, ih]

/-- A string of matrices is linear in each of them. -/
theorem string_add {X Y Z : ℕ → ℕ → ℕ → ℝ} {n i : ℕ} (hi : i < n) (hX : ∀ k < n, k ≠ i → Same (X k) (Z k)) (hY : ∀ k < n, k ≠ i → Same (Y k) (Z k))
    (h : ∀ x < 2, ∀ y < 2, X i x y + Y i x y = Z i x y) (x y : ℕ) : string X n x y + string Y n x y = string Z n x y := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    have mx := Nat.mod_lt x two_pos
    have my := Nat.mod_lt y two_pos
    simp only [string, kron]
    by_cases e : i = n
    · subst e
      rw [string_congr fun k hk => hX k (by omega) (by omega), string_congr fun k hk => hY k (by omega) (by omega), ← mul_add, h _ mx _ my]
    · rw [hX n (by omega) (by omega) _ mx _ my, hY n (by omega) (by omega) _ mx _ my, ← add_mul,
        ih (by omega) (fun k hk => hX k (by omega)) (fun k hk => hY k (by omega))]

theorem string_eye {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : string (fun _ => eye) n x y = eye x y := by
  induction n generalizing x y with
  | zero => simp at hx hy; simp [string, eye, hx, hy]
  | succ n ih =>
    simp only [string, kron]
    rw [ih (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hx)) (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hy))]
    exact congrFun (congrFun (kron_eye 2) x) y

theorem string_zero {Z : ℕ → ℕ → ℕ → ℝ} {n i : ℕ} (hi : i < n) (h : Same (Z i) fun _ _ => 0) (x y : ℕ) : string Z n x y = 0 := by
  induction n generalizing x y with
  | zero => omega
  | succ n ih =>
    simp only [string, kron]
    by_cases e : i = n
    · subst e; rw [h _ (Nat.mod_lt _ two_pos) _ (Nat.mod_lt _ two_pos), mul_zero]
    · rw [ih (by omega), zero_mul]

theorem pair_table : Same (mul 2 sign sign) eye ∧ (Same (mul 2 (lower 2) (tr sign)) fun x y => -mul 2 (tr sign) (lower 2) x y) ∧
    (Same (mul 2 (lower 2) sign) fun x y => -mul 2 sign (lower 2) x y) ∧ (Same (mul 2 sign (tr (lower 2))) fun x y => -mul 2 (tr (lower 2)) sign x y) ∧
    Same (mul 2 (lower 2) (lower 2)) (fun _ _ => 0) ∧ Same (fun x y => mul 2 (lower 2) (tr (lower 2)) x y + mul 2 (tr (lower 2)) (lower 2) x y) eye := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x hx y hy <;> interval_cases x <;> interval_cases y <;>
    simp [mul, sign, lower, tr, eye, sum_range_succ]

theorem sign_tr : tr sign = sign := by
  funext x y; simp only [tr, sign]
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

theorem commute_eye (A : ℕ → ℕ → ℝ) : Same (mul 2 A eye) (mul 2 eye A) := fun x hx y hy => by rw [mul_eye _ _ hy, eye_mul _ _ hx]

/-- **`{c_i, c_j} = 0`**, for any two modes among any number, one mode with itself among them: no state holds two in one mode. -/
theorem anticommute {n i j : ℕ} (hi : i < n) (hj : j < n) (x z : ℕ) :
    mul (2 ^ n) (fermion n i) (fermion n j) x z + mul (2 ^ n) (fermion n j) (fermion n i) x z = 0 := by
  wlog h : i ≤ j generalizing i j
  · rw [add_comm]; exact this hj hi (by omega)
  obtain ⟨_, _, t3, _, t5, _⟩ := pair_table
  simp only [fermion, string_mul]
  rw [string_add (Z := fun k => if k = i then fun _ _ => 0 else mul 2 (factor j k) (factor i k)) hi]
  · exact string_zero hi (by rw [ite_eq_left rfl]; intro _ _ _ _; rfl) x z
  · intro k _ hk
    rw [ite_eq_right hk]
    simp only [factor]
    rcases Nat.lt_or_gt_of_ne hk with h1 | h1
    · rw [ite_eq_left h1, ite_eq_left (by omega)]; exact fun _ _ _ _ => rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact fun x hx y hy => (commute_eye _ x hx y hy).symm
  · intro k _ hk
    rw [ite_eq_right hk]; exact fun _ _ _ _ => rfl
  · intro x hx y hy
    simp only [factor, lt_irrefl, ite_true, ite_false]
    rcases Nat.eq_or_lt_of_le h with h1 | h1
    · subst h1; simp only [lt_irrefl, ite_true, ite_false]; rw [t5 x hx y hy, add_zero]
    · rw [ite_eq_left h1, t3 x hx y hy, neg_add_cancel]

/-- **`{c_i, c_j†} = δ_ij`.** Without the signs of the loop two different modes would commute instead. -/
theorem anticommute_adjoint {n i j : ℕ} (hi : i < n) (hj : j < n) {x z : ℕ} (hx : x < 2 ^ n) (hz : z < 2 ^ n) :
    mul (2 ^ n) (fermion n i) (tr (fermion n j)) x z + mul (2 ^ n) (tr (fermion n j)) (fermion n i) x z = if i = j then eye x z else 0 := by
  obtain ⟨t1, t2, _, t4, _, t6⟩ := pair_table
  simp only [fermion, string_tr, string_mul]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, ← string_eye hx hz]
    have one (k : ℕ) (hk : k ≠ i) : Same (mul 2 (factor i k) (tr (factor i k))) eye ∧ Same (mul 2 (tr (factor i k)) (factor i k)) eye := by
      simp only [factor]
      by_cases h1 : k < i
      · rw [ite_eq_left h1, sign_tr]; exact ⟨t1, t1⟩
      · rw [ite_eq_right h1, ite_eq_right hk, eye_tr]
        exact ⟨fun _ _ _ hy => mul_eye _ _ hy, fun _ _ _ hy => mul_eye _ _ hy⟩
    refine string_add hi (fun k _ hk => (one k hk).1) (fun k _ hk => (one k hk).2) (fun x hx y hy => ?_) x z
    simp only [factor, lt_irrefl, ite_true, ite_false]
    exact t6 x hx y hy
  · rw [ite_eq_right h, string_add (i := min i j) (Z := fun k => if k = min i j then fun _ _ => 0 else mul 2 (tr (factor j k)) (factor i k)) (by omega)]
    · exact string_zero (i := min i j) (by omega) (by rw [ite_eq_left rfl]; intro _ _ _ _; rfl) x z
    · intro k _ hk
      rw [ite_eq_right hk]
      simp only [factor]
      by_cases a1 : k < i
      · by_cases a2 : k < j
        · rw [ite_eq_left a1, ite_eq_left a2, sign_tr]; exact fun _ _ _ _ => rfl
        · rw [ite_eq_right a2, ite_eq_right (c := k = j) (by omega), eye_tr]; exact commute_eye _
      · rw [ite_eq_right a1]
        by_cases a3 : k = i
        · have : ¬k < j := by omega
          rw [ite_eq_right this, ite_eq_right (t := lower 2) (c := k = j) (by omega), eye_tr]; exact commute_eye _
        · rw [ite_eq_right a3]; exact fun x hx y hy => (commute_eye _ x hx y hy).symm
    · intro k _ hk
      rw [ite_eq_right hk]; exact fun _ _ _ _ => rfl
    · intro x hx y hy
      rw [ite_eq_left rfl]
      rcases Nat.lt_or_gt_of_ne h with h1 | h1
      · rw [show min i j = i by omega]
        simp only [factor, lt_irrefl, ite_true, ite_false]
        rw [ite_eq_left h1, t2 x hx y hy, neg_add_cancel]
      · rw [show min i j = j by omega]
        simp only [factor, lt_irrefl, ite_true, ite_false]
        rw [ite_eq_left h1, t4 x hx y hy, neg_add_cancel]

/-! `js/qmkit.js` makes the same matrices without a Kronecker product: it goes through the places `from`, looks at the bit of the mode `j`, and counts the bits before it. -/

/-- The loop `for (; before; before >>= 1) if (before & 1) sign = -sign`. -/
def flips : ℕ → ℝ
  | 0 => 1
  | b + 1 => (if (b + 1) % 2 = 1 then -1 else 1) * flips ((b + 1) / 2)

/-- `out.re[(from − bit)·size + from]` of `fermions` in `js/qmkit.js`, with `bit = 2^(modes − 1 − j)`, at the row `x` and the column `y`. -/
def fermionByBits (n j x y : ℕ) : ℝ :=
  if y / 2 ^ (n - 1 - j) % 2 = 1 ∧ x + 2 ^ (n - 1 - j) = y then flips (y / (2 * 2 ^ (n - 1 - j))) else 0

theorem flips_eq (x : ℕ) : flips x = (if x % 2 = 1 then -1 else 1) * flips (x / 2) := by
  cases x with
  | zero => simp [flips]
  | succ b => rw [flips]

theorem string_sign {n x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : string (fun _ => sign) n x y = if x = y then flips x else 0 := by
  induction n generalizing x y with
  | zero => simp at hx hy; simp [string, hx, hy, flips]
  | succ n ih =>
    simp only [string, kron]
    rw [ih (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hx)) (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at hy))]
    by_cases h : x = y
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, flips_eq x, sign, ite_eq_left rfl, mul_comm]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    · rw [ite_eq_right h]
      by_cases h1 : x / 2 = y / 2
      · rw [sign, ite_eq_right (c := x % 2 = y % 2) (by omega), mul_zero]
      · rw [ite_eq_right h1, zero_mul]

/-- **Both ways to make the matrices give the same.** -/
theorem fermion_bits {n j : ℕ} (hj : j < n) {x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) : fermion n j x y = fermionByBits n j x y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = j + 1 + m := ⟨n - j - 1, by omega⟩
  rw [fermionByBits, show j + 1 + m - 1 - j = m by omega]
  induction m generalizing x y with
  | zero =>
    have hx' : x / 2 < 2 ^ j := Nat.div_lt_of_lt_mul (by rw [pow_add] at hx; omega)
    have hy' : y / 2 < 2 ^ j := Nat.div_lt_of_lt_mul (by rw [pow_add] at hy; omega)
    have s : string (factor j) j = string (fun _ => sign) j := string_congr fun k hk => by
      simp only [factor]; rw [ite_eq_left hk]; exact fun _ _ _ _ => rfl
    simp only [fermion, string, kron, s]
    rw [string_sign hx' hy']
    simp only [factor, lt_irrefl, ite_true, ite_false, lower, pow_zero, Nat.div_one, mul_one]
    by_cases h : y % 2 = 1 ∧ x + 1 = y
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega), h.1]; simp; congr 1; omega
    · rw [ite_eq_right h]
      by_cases h1 : x / 2 = y / 2
      · rw [ite_eq_right (c := y % 2 = x % 2 + 1 ∧ y % 2 < 2) (by omega), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  | succ m ih =>
    have hx' : x / 2 < 2 ^ (j + 1 + m) := Nat.div_lt_of_lt_mul (by rw [← add_assoc, pow_succ] at hx; omega)
    have hy' : y / 2 < 2 ^ (j + 1 + m) := Nat.div_lt_of_lt_mul (by rw [← add_assoc, pow_succ] at hy; omega)
    have step : fermion (j + 1 + (m + 1)) j x y = fermion (j + 1 + m) j (x / 2) (y / 2) * eye (x % 2) (y % 2) := by
      have : factor j (j + 1 + m) = eye := by simp only [factor]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [← this]; rfl
    rw [step, ih (by omega) hx' hy']
    have e1 : y / 2 / 2 ^ m = y / 2 ^ (m + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    have e2 : y / 2 / (2 * 2 ^ m) = y / (2 * 2 ^ (m + 1)) := by rw [Nat.div_div_eq_div_mul, pow_succ]; congr 1; ring
    have p : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    rw [e1, e2]
    by_cases h : y / 2 ^ (m + 1) % 2 = 1 ∧ x + 2 ^ (m + 1) = y
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, by omega⟩, eye, ite_eq_left (by omega), mul_one]
    · rw [ite_eq_right h]
      by_cases h1 : x % 2 = y % 2
      · rw [ite_eq_right (fun e => h ⟨e.1, by omega⟩), zero_mul]
      · rw [eye, ite_eq_right h1, mul_zero]

/-! ### A coherent state -/

open Recurrence in
/-- The loop of `_amplitudes`, with `_` for the member that it throws away. -/
noncomputable def amplitudeRun (root : ℝ) : ℕ → Triple
  | 0 => ⟨0, 1, -root * root / 2⟩
  | n + 1 => tame ⟨0, (amplitudeRun root n).now * root / √(n + 1), (amplitudeRun root n).power⟩

/-- `_amplitudes(root, count)[n]`. -/
noncomputable def amplitude (root : ℝ) (n : ℕ) : ℝ := Recurrence.whole (amplitudeRun root n).now (amplitudeRun root n).power

/-- **The loop gives `e^{−root²/2} rootⁿ/√n!`**, wherever `tame` steps in. -/
theorem amplitude_eq (root : ℝ) (n : ℕ) : amplitude root n = exp (-root ^ 2 / 2) * root ^ n / √(n.factorial) := by
  induction n with
  | zero => simp only [amplitude, amplitudeRun, Recurrence.whole_eq]; simp [sq]
  | succ n ih =>
    rw [amplitude, Recurrence.whole_eq] at ih
    simp only [amplitude, amplitudeRun]
    rw [Recurrence.whole_tame, Recurrence.whole_eq]
    calc _ = (amplitudeRun root n).now * exp (amplitudeRun root n).power * root / √(n + 1) := by ring
      _ = _ := by
        rw [ih, Nat.factorial_succ, Nat.cast_mul, sqrt_mul (by positivity)]
        push_cast
        have : √((n : ℝ) + 1) ≠ 0 := by positivity
        have : √(n.factorial : ℝ) ≠ 0 := by positivity
        field_simp
        ring

/-- `poisson(mean, n)`. -/
noncomputable def poisson (mean : ℝ) (n : ℕ) : ℝ := amplitude (√mean) n ^ 2

/-- **`poisson` is `e^{−mean} meanⁿ/n!`.** -/
theorem poisson_eq {mean : ℝ} (h : 0 ≤ mean) (n : ℕ) : poisson mean n = exp (-mean) * mean ^ n / n.factorial := by
  rw [poisson, amplitude_eq, div_pow, mul_pow, ← exp_nat_mul, ← pow_mul, mul_comm n 2, pow_mul, sq_sqrt h, sq_sqrt (Nat.cast_nonneg _)]
  congr 3; push_cast; ring

/-- `coherent(alpha, size)["psi"][n]`. -/
noncomputable def coherent (α : ℂ) (n : ℕ) : ℂ := amplitude ‖α‖ n * Complex.exp (Complex.I * Complex.arg α * n)

/-- **The amplitudes are `e^{−|α|²/2} αⁿ/√n!`.** -/
theorem coherent_eq (α : ℂ) (n : ℕ) : coherent α n = Real.exp (-‖α‖ ^ 2 / 2) * α ^ n / (√(n.factorial) : ℝ) := by
  have h : (‖α‖ : ℂ) ^ n * Complex.exp (Complex.I * Complex.arg α * n) = α ^ n := by
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I α, mul_pow, ← Complex.exp_nat_mul]
    congr 2; ring
  rw [coherent, amplitude_eq, ← h]; push_cast; ring

/-- **Lowered, the state is `α` times itself**, up to the last place below the cut, which nothing reaches from above. -/
theorem coherent_lowered (α : ℂ) {size x : ℕ} :
    ∑ y ∈ range size, (lower size x y : ℂ) * coherent α y = if x + 1 < size then α * coherent α x else 0 := by
  by_cases h : x + 1 < size
  · rw [ite_eq_left h, sum_eq_single (x + 1)]
    · rw [lower, ite_eq_left ⟨rfl, h⟩, coherent_eq, coherent_eq, Nat.factorial_succ, Nat.cast_mul, sqrt_mul (by positivity)]
      have h1 : (√((x + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 (by positivity)).ne'
      have h2 : (√(x.factorial : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 (by positivity)).ne'
      rw [Complex.ofReal_mul]; field_simp; ring
    · intro y _ hy; rw [lower, ite_eq_right (fun e => hy e.1)]; simp
    · intro hn; exact absurd (mem_range.2 h) hn
  · rw [ite_eq_right h]
    exact sum_eq_zero fun y hy => by rw [lower, ite_eq_right (fun e => h (by omega))]; simp

/-- The chance of `n` quanta in it. -/
theorem coherent_chance (α : ℂ) (n : ℕ) : ‖coherent α n‖ ^ 2 = poisson (‖α‖ ^ 2) n := by
  have : Complex.I * Complex.arg α * n = ((Complex.arg α * n : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [coherent, this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs, sq_abs, poisson, sqrt_sq (norm_nonneg _)]

theorem poisson_nonneg (mean : ℝ) (n : ℕ) : 0 ≤ poisson mean n := sq_nonneg _

theorem poisson_sum {mean : ℝ} (h : 0 ≤ mean) : HasSum (poisson mean) 1 := by
  have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) mean).mul_left (exp (-mean))
  rw [← congrFun Real.exp_eq_exp_ℝ mean, ← exp_add, neg_add_cancel, exp_zero] at this
  refine this.congr_fun fun n => ?_
  rw [poisson_eq h]; ring

/-- The weight from `size` on. -/
noncomputable def beyond (mean : ℝ) (size : ℕ) : ℝ := ∑' i, poisson mean (size + i)

/-- It is what the places below leave: the second way of `coherent` to work out `lost`, for `mean ≥ size`, in which `max(…, 0)` has nothing to do. -/
theorem lost_rest {mean : ℝ} (h : 0 ≤ mean) (size : ℕ) : max (1 - ∑ n ∈ range size, poisson mean n) 0 = beyond mean size := by
  have hs := poisson_sum h
  have : ∑ n ∈ range size, poisson mean n + ∑' i, poisson mean (i + size) = 1 := by rw [hs.summable.sum_add_tsum_nat_add, hs.tsum_eq]
  have e : beyond mean size = ∑' i, poisson mean (i + size) := tsum_congr fun i => by rw [add_comm]
  have p : 0 ≤ beyond mean size := tsum_nonneg fun _ => poisson_nonneg _ _
  rw [e] at p ⊢
  rw [max_eq_left (by linarith)]; linarith

/-- The first way, for `mean < size`: `(lost, term)` after `j` passes through the loop, in which `n = size + j`. -/
noncomputable def tailRun (mean : ℝ) (size : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0, amplitude (√mean) size ^ 2)
  | j + 1 => ((tailRun mean size j).1 + (tailRun mean size j).2, (tailRun mean size j).2 * (mean / (size + j + 1 : ℕ)))

/-- **The loop adds up the chances from `size` on**, one after the other. -/
theorem tailRun_eq {mean : ℝ} (h : 0 ≤ mean) (size j : ℕ) :
    tailRun mean size j = (∑ i ∈ range j, poisson mean (size + i), poisson mean (size + j)) := by
  induction j with
  | zero => simp [tailRun, poisson]
  | succ j ih =>
    simp only [tailRun, ih, sum_range_succ, Prod.mk.injEq, true_and]
    rw [poisson_eq h, poisson_eq h, ← add_assoc, Nat.factorial_succ, pow_succ, Nat.cast_mul]
    have : ((size + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp

/-- **When the loop stops, `lost` is the weight from `size` on** but for less than `1e-17·(n + 1)/(n + 1 − mean)` of it, where `n` is the place it has come
to. -/
theorem lost_tail {mean : ℝ} (h : 0 ≤ mean) {size : ℕ} (hm : mean < size) {j : ℕ} (stop : (tailRun mean size j).2 ≤ 1e-17 * (tailRun mean size j).1) :
    (tailRun mean size j).1 ≤ beyond mean size ∧
      beyond mean size - (tailRun mean size j).1 ≤ 1e-17 * ((size + j + 1 : ℕ) / ((size + j + 1 : ℕ) - mean)) * (tailRun mean size j).1 := by
  rw [tailRun_eq h] at stop ⊢
  simp only at stop ⊢
  have hs : Summable fun i => poisson mean (size + i) := by
    have := (summable_nat_add_iff size).2 (poisson_sum h).summable
    exact this.congr fun i => by rw [add_comm]
  have e : beyond mean size = ∑ i ∈ range j, poisson mean (size + i) + ∑' i, poisson mean (size + (i + j)) := (hs.sum_add_tsum_nat_add j).symm
  set r := mean / (size + j + 1 : ℕ) with hr
  have hn : (0 : ℝ) < (size + j + 1 : ℕ) := by positivity
  have hd : mean < (size + j + 1 : ℕ) := hm.trans_le (by exact_mod_cast (by omega : size ≤ size + j + 1))
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := (div_lt_one hn).2 hd
  have term (i : ℕ) : poisson mean (size + (i + j)) ≤ poisson mean (size + j) * r ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have s : poisson mean (size + (i + 1 + j)) = poisson mean (size + (i + j)) * (mean / (size + (i + j) + 1 : ℕ)) := by
        rw [poisson_eq h, poisson_eq h, show size + (i + 1 + j) = size + (i + j) + 1 by ring, Nat.factorial_succ, pow_succ, Nat.cast_mul]
        have : ((size + (i + j) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [s, pow_succ, ← mul_assoc]
      refine mul_le_mul ih ?_ (by positivity) (mul_nonneg (poisson_nonneg _ _) (by positivity))
      exact div_le_div_of_nonneg_left h hn (by exact_mod_cast (by omega : size + j + 1 ≤ size + (i + j) + 1))
  have g := (hasSum_geometric_of_lt_one r0 r1).mul_left (poisson mean (size + j))
  have hs' : Summable fun i => poisson mean (size + (i + j)) := (summable_nat_add_iff j).2 hs
  have b : ∑' i, poisson mean (size + (i + j)) ≤ poisson mean (size + j) * (1 - r)⁻¹ := by
    rw [← g.tsum_eq]; exact hs'.tsum_le_tsum term g.summable
  have q : (1 - r)⁻¹ = (size + j + 1 : ℕ) / ((size + j + 1 : ℕ) - mean) := by
    have : ((size + j + 1 : ℕ) : ℝ) - mean ≠ 0 := (sub_pos.2 hd).ne'
    rw [hr]; field_simp
  constructor
  · have : 0 ≤ ∑' i, poisson mean (size + (i + j)) := tsum_nonneg fun i => poisson_nonneg _ _
    rw [e]; linarith
  · rw [e, add_sub_cancel_left]
    refine b.trans ?_
    rw [q]
    have := mul_le_mul_of_nonneg_right stop (div_nonneg hn.le (sub_pos.2 hd).le)
    linarith

/-- And it does stop. -/
theorem tail_stops {mean : ℝ} (h : 0 ≤ mean) {size : ℕ} (hs : 0 < size) : ∃ j, (tailRun mean size j).2 ≤ 1e-17 * (tailRun mean size j).1 := by
  rcases h.eq_or_lt with h0 | h0
  · refine ⟨0, ?_⟩
    rw [tailRun_eq h, ← h0]; simp [poisson_eq le_rfl, hs.ne']
  · have p0 : 0 < poisson mean size := by rw [poisson_eq h]; positivity
    have z : Filter.Tendsto (fun j => poisson mean (size + j)) Filter.atTop (nhds 0) := by
      have := (Filter.tendsto_add_atTop_iff_nat size).2 (poisson_sum h).summable.tendsto_atTop_zero
      exact this.congr fun j => by rw [add_comm]
    obtain ⟨j, hj, h1⟩ := ((z.eventually_lt_const (mul_pos (by norm_num) p0 : 0 < 1e-17 * poisson mean size)).and (Filter.eventually_ge_atTop 1)).exists
    refine ⟨j, ?_⟩
    rw [tailRun_eq h]
    have := single_le_sum (s := range j) (f := fun i => poisson mean (size + i)) (fun _ _ => poisson_nonneg _ _) (mem_range.2 h1)
    simp only [add_zero] at this
    exact hj.le.trans (mul_le_mul_of_nonneg_left this (by norm_num))

/-- What is kept and what is beyond the cut are the whole state. -/
theorem coherent_whole (α : ℂ) (size : ℕ) : ∑ n ∈ range size, ‖coherent α n‖ ^ 2 + beyond (‖α‖ ^ 2) size = 1 := by
  have hs := poisson_sum (sq_nonneg ‖α‖)
  rw [sum_congr rfl fun n _ => coherent_chance α n, beyond, tsum_congr fun i => by rw [add_comm size i], hs.summable.sum_add_tsum_nat_add, hs.tsum_eq]

/-! ### The beam splitter -/

/-- The places of `n` quanta in the second mode, out of `total`, that both modes have room for: `fits`. -/
def fits (first second total : ℕ) : Finset ℕ := (range (total + 1)).filter fun n => n < second ∧ total - n < first

/-- `turn[n]`. -/
noncomputable def phase (φ : ℝ) (n : ℕ) : ℂ := Complex.exp (Complex.I * (φ + π / 2) * n)

/-- `mixed[n]`: what the matrix grown with `cos θ` and `sin θ` makes of the part of the state with `total` quanta, between the two phases. `ψ a b` is the
entry `a·second + b` of `psi`. -/
noncomputable def mixed (first second : ℕ) (θ φ : ℝ) (ψ : ℕ → ℕ → ℂ) (total n : ℕ) : ℂ :=
  (starRingEnd ℂ) (phase φ n) * ∑ k ∈ fits first second total, (Spin.grown (cos θ) (sin θ) total n k : ℂ) * (phase φ k * ψ (total - k) k)

/-- `beam_splitter(…)["psi"]`, at the place `a·second + b`. -/
noncomputable def splitOut (first second : ℕ) (θ φ : ℝ) (ψ : ℕ → ℕ → ℂ) (a b : ℕ) : ℂ := mixed first second θ φ ψ (a + b) b

/-- `beam_splitter(…)["lost"]`. -/
noncomputable def splitLost (first second : ℕ) (θ φ : ℝ) (ψ : ℕ → ℕ → ℂ) : ℝ :=
  ∑ total ∈ range (first + second - 1), ∑ n ∈ (range (total + 1)).filter fun n => ¬(n < second ∧ total - n < first), ‖mixed first second θ φ ψ total n‖ ^ 2

/-- The part of the state with `total` quanta: 0 where there is no room. -/
noncomputable def share (first second : ℕ) (ψ : ℕ → ℕ → ℂ) (total n : ℕ) : ℂ := if n < second ∧ total - n < first then ψ (total - n) n else 0

theorem mixed_eq (first second : ℕ) (θ φ : ℝ) (ψ : ℕ → ℕ → ℂ) (total n : ℕ) : mixed first second θ φ ψ total n
    = (starRingEnd ℂ) (phase φ n) * ∑ k ∈ range (total + 1), (Spin.grown (cos θ) (sin θ) total n k : ℂ) * (phase φ k * share first second ψ total k) := by
  rw [mixed, fits, sum_filter]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [share]; split <;> simp

theorem phase_norm (φ : ℝ) (n : ℕ) : ‖phase φ n‖ = 1 := by
  have : Complex.I * (φ + π / 2) * n = (((φ + π / 2) * n : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [phase, this, Complex.norm_exp_ofReal_mul_I]

theorem phase_conj (φ : ℝ) (n : ℕ) : (starRingEnd ℂ) (phase φ n) * phase φ n = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm]; simp

/-- A real orthogonal matrix keeps the length of a complex state. -/
theorem keeps_length {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℝ) (h : D.transpose * D = 1) (v : ι → ℂ) :
    ∑ a, ‖∑ b, (D a b : ℂ) * v b‖ ^ 2 = ∑ b, ‖v b‖ ^ 2 := by
  have real (u : ι → ℝ) : ∑ a, (∑ b, D a b * u b) ^ 2 = ∑ b, u b ^ 2 := by
    have : (D.mulVec u) ⬝ᵥ (D.mulVec u) = u ⬝ᵥ u := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec, h, Matrix.one_mulVec]
    simpa [dotProduct, Matrix.mulVec, sq] using this
  have split (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [split, sum_add_distrib, Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul, real]

/-- On each total the mixing keeps the length. -/
theorem mixed_norm (first second : ℕ) (θ φ : ℝ) (ψ : ℕ → ℕ → ℂ) (total : ℕ) :
    ∑ n ∈ range (total + 1), ‖mixed first second θ φ ψ total n‖ ^ 2 = ∑ n ∈ range (total + 1), ‖share first second ψ total n‖ ^ 2 := by
  have h := keeps_length _ (Spin.turn_orthogonal total (2 * θ)).1 fun k => phase φ k * share first second ψ total k
  simp only [norm_mul, phase_norm, one_mul] at h
  rw [sum_range fun n => ‖share first second ψ total n‖ ^ 2, ← h, sum_range]
  refine sum_congr rfl fun n _ => ?_
  rw [mixed_eq, norm_mul, RCLike.norm_conj, phase_norm, one_mul, sum_range]
  simp [Spin.turn]

/-- The places of two modes, counted by their total. -/
theorem by_total (first second : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ total ∈ range (first + second - 1), ∑ n ∈ (range (total + 1)).filter (fun n => n < second ∧ total - n < first), g (total - n) n
      = ∑ a ∈ range first, ∑ b ∈ range second, g a b := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨p.1 - p.2, p.2⟩) (fun p => ⟨p.1 + p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, n⟩ h; simp only [mem_sigma, mem_filter, mem_range] at h ⊢; omega
  · rintro ⟨a, b⟩ h; simp only [mem_sigma, mem_filter, mem_range] at h ⊢; omega
  · rintro ⟨t, n⟩ h; simp only [mem_sigma, mem_filter, mem_range] at h; simp only [Sigma.mk.injEq, heq_eq_eq, and_true]; omega
  · rintro ⟨a, b⟩ h; simp
  · rintro ⟨t, n⟩ h; rfl

/-- **Nothing goes missing in `beam_splitter`**: the state that comes out and `lost` make up what came in. -/
theorem split_norm (first second : ℕ) (θ φ : ℝ) (ψ : ℕ → ℕ → ℂ) :
    ∑ a ∈ range first, ∑ b ∈ range second, ‖splitOut first second θ φ ψ a b‖ ^ 2 + splitLost first second θ φ ψ
      = ∑ a ∈ range first, ∑ b ∈ range second, ‖ψ a b‖ ^ 2 := by
  rw [← by_total first second fun a b => ‖ψ a b‖ ^ 2, ← by_total first second fun a b => ‖splitOut first second θ φ ψ a b‖ ^ 2, splitLost, ← sum_add_distrib]
  refine sum_congr rfl fun total _ => ?_
  have e : ∑ n ∈ (range (total + 1)).filter (fun n => n < second ∧ total - n < first), ‖splitOut first second θ φ ψ (total - n) n‖ ^ 2
      = ∑ n ∈ (range (total + 1)).filter (fun n => n < second ∧ total - n < first), ‖mixed first second θ φ ψ total n‖ ^ 2 := by
    refine sum_congr rfl fun n hn => ?_
    simp only [mem_filter, mem_range] at hn
    rw [splitOut, show total - n + n = total by omega]
  rw [e, sum_filter_add_sum_filter_not, mixed_norm, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  rw [share]; split <;> simp

/-- All that `beam_splitter` does to the states of `total` quanta, as a matrix: row `m` and column `n` are the quanta in the second mode. -/
noncomputable def block (total : ℕ) (θ φ : ℝ) : Matrix (Fin (total + 1)) (Fin (total + 1)) ℂ :=
  Matrix.of fun m n => (starRingEnd ℂ) (phase φ m) * Spin.grown (cos θ) (sin θ) total m n * phase φ n

/-- `e^{iφ} a†b + e^{−iφ} a b†` on the states of `total` quanta, with the roots that `a` and `a†` bring: `a†b` takes a quantum out of the `n` in the second
mode and makes `total − m` of the first, and `a b†` the other way. -/
noncomputable def exchange (total : ℕ) (φ : ℝ) : Matrix (Fin (total + 1)) (Fin (total + 1)) ℂ :=
  Matrix.of fun m n => Complex.exp (Complex.I * φ) * (if (n : ℕ) = m + 1 then (√((total : ℝ) - (m : ℕ)) * √((n : ℕ) : ℝ) : ℝ) else 0)
    + Complex.exp (-(Complex.I * φ)) * (if (m : ℕ) = n + 1 then (√((total : ℝ) - (n : ℕ)) * √((m : ℕ) : ℝ) : ℝ) else 0)

theorem phase_conj' (φ : ℝ) (n : ℕ) : phase φ n * (starRingEnd ℂ) (phase φ n) = 1 := by rw [mul_comm, phase_conj]

theorem phase_next (φ : ℝ) (n : ℕ) : phase φ (n + 1) = Complex.I * Complex.exp (Complex.I * φ) * phase φ n := by
  have : phase φ (n + 1) = Complex.exp (π / 2 * Complex.I) * Complex.exp (Complex.I * φ) * phase φ n := by
    rw [phase, phase, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, Complex.exp_pi_div_two_mul_I]

theorem phase_back (φ : ℝ) (n : ℕ) : (starRingEnd ℂ) (phase φ (n + 1)) * (Complex.I * Complex.exp (Complex.I * φ)) = (starRingEnd ℂ) (phase φ n) := by
  have h := phase_conj φ (n + 1)
  rw [phase_next φ n] at h
  rw [phase_next φ n]
  linear_combination (-((starRingEnd ℂ) (Complex.I * Complex.exp (Complex.I * φ) * phase φ n) * (Complex.I * Complex.exp (Complex.I * φ)))) * phase_conj φ n
    + (starRingEnd ℂ) (phase φ n) * h

theorem quarter (φ : ℝ) (n : ℕ) : (starRingEnd ℂ) (phase φ n) * phase φ (n + 1) = Complex.I * Complex.exp (Complex.I * φ) ∧
    (starRingEnd ℂ) (phase φ (n + 1)) * phase φ n = -Complex.I * Complex.exp (-(Complex.I * φ)) := by
  constructor
  · rw [phase_next]; linear_combination (Complex.I * Complex.exp (Complex.I * φ)) * phase_conj φ n
  · have h := phase_conj φ (n + 1)
    rw [phase_next φ n] at h
    have o : Complex.exp (Complex.I * φ) * Complex.exp (-(Complex.I * φ)) = 1 := by rw [← Complex.exp_add]; simp
    rw [phase_next φ n]
    set q := (starRingEnd ℂ) (Complex.I * Complex.exp (Complex.I * φ) * phase φ n)
    linear_combination (-Complex.I * Complex.exp (-(Complex.I * φ))) * h - (q * phase φ n) * o
      + (q * Complex.exp (Complex.I * φ) * Complex.exp (-(Complex.I * φ)) * phase φ n) * Complex.I_mul_I

/-- **`beam_splitter` is `e^{−iθ(e^{iφ} a†b + e^{−iφ} a b†)}`** on the states of each total, with nothing cut off. -/
theorem block_eq (total : ℕ) (θ φ : ℝ) : block total θ φ = NormedSpace.exp ((-(Complex.I * θ)) • exchange total φ) := by
  set T : Matrix (Fin (total + 1)) (Fin (total + 1)) ℂ := Matrix.diagonal fun n => phase φ n with hT
  set T' : Matrix (Fin (total + 1)) (Fin (total + 1)) ℂ := Matrix.diagonal fun n => (starRingEnd ℂ) (phase φ n) with hT'
  have h1 : T' * T = 1 := by rw [hT, hT', Matrix.diagonal_mul_diagonal]; simp [phase_conj]
  have h2 : T * T' = 1 := by rw [hT, hT', Matrix.diagonal_mul_diagonal]; simp [phase_conj']
  have e : block total θ φ = T' * Spin.cplx (Spin.turn total (2 * θ)) * T := by
    ext m n
    rw [hT, hT', Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp [block, Spin.turn]
  have x : T' * ((-(Complex.I * (2 * θ : ℝ))) • Spin.Jy total) * T = (-(Complex.I * θ)) • exchange total φ := by
    ext m n
    rw [hT, hT', Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.smul_apply, Spin.Jy, Matrix.map_apply, Matrix.sub_apply, Spin.down, Spin.up, Matrix.of_apply, exchange, smul_eq_mul]
    have hm := m.2
    have hn := n.2
    by_cases a1 : (n : ℕ) = m + 1
    · obtain ⟨q, _⟩ := quarter φ m
      have b : Spin.beside total m = √((total : ℝ) - (m : ℕ)) * √((m + 1 : ℕ) : ℝ) / 2 := by
        rw [Spin.beside, sqrt_mul (by positivity)]; push_cast; ring
      rw [ite_eq_left a1, ite_eq_left a1, ite_eq_right (by omega), ite_eq_right (by omega), a1, b]
      push_cast
      linear_combination (Complex.I * θ * Complex.I * (√((total : ℝ) - (m : ℕ)) : ℂ) * (√(((m : ℕ) : ℝ) + 1) : ℂ)) * q
        + (Complex.I * θ * Complex.exp (Complex.I * φ) * (√((total : ℝ) - (m : ℕ)) : ℂ) * (√(((m : ℕ) : ℝ) + 1) : ℂ)) * Complex.I_mul_I
    · by_cases a2 : (m : ℕ) = n + 1
      · obtain ⟨_, q⟩ := quarter φ n
        have b : Spin.beside total n = √((total : ℝ) - (n : ℕ)) * √((n + 1 : ℕ) : ℝ) / 2 := by
          rw [Spin.beside, sqrt_mul (by positivity)]; push_cast; ring
        rw [ite_eq_left a2, ite_eq_left a2, ite_eq_right a1, ite_eq_right a1, a2, b]
        push_cast
        linear_combination (-(Complex.I * θ * Complex.I * (√((total : ℝ) - (n : ℕ)) : ℂ) * (√(((n : ℕ) : ℝ) + 1) : ℂ))) * q
          + (Complex.I * θ * Complex.exp (-(Complex.I * φ)) * (√((total : ℝ) - (n : ℕ)) : ℂ) * (√(((n : ℕ) : ℝ) + 1) : ℂ)) * Complex.I_mul_I
      · simp [a1, a2]
  have inv : T⁻¹ = T' := Matrix.inv_eq_left_inv h1
  rw [e, Spin.rotation_eq, ← x, ← inv, Matrix.exp_conj' _ _ ⟨⟨T, T', h2, h1⟩, rfl⟩]

/-- What stays below the sizes is exact: each amplitude that comes out is that of the whole, uncut splitter on what came in. -/
theorem split_exact (first second : ℕ) (θ φ : ℝ) (ψ : ℕ → ℕ → ℂ) (a b : ℕ) :
    splitOut first second θ φ ψ a b = ∑ n : Fin (a + b + 1), block (a + b) θ φ ⟨b, by omega⟩ n * share first second ψ (a + b) n := by
  rw [splitOut, mixed_eq, sum_range, mul_sum]
  exact sum_congr rfl fun n _ => by simp only [block, Matrix.of_apply]; ring

/-- **`a† → cos θ a† − i e^{−iφ} sin θ b†`**, the map of `spec/api.md`: a quantum put into the first mode before the splitter, whatever else is there, comes
out as one that is in either. The left side is `U a†` on the state with `n` quanta in the second mode of `total`, the right side
`(cos θ a† − i e^{−iφ} sin θ b†) U` on it, at the place `m`. -/
theorem first_quantum (total : ℕ) (θ φ : ℝ) {m n : ℕ} (hm : m ≤ total + 1) (hn : n ≤ total) :
    √((total : ℝ) + 1 - n) * block (total + 1) θ φ ⟨m, by omega⟩ ⟨n, by omega⟩
      = cos θ * √((total : ℝ) + 1 - m) * (if h : m ≤ total then block total θ φ ⟨m, by omega⟩ ⟨n, by omega⟩ else 0)
        - Complex.I * Complex.exp (-(Complex.I * φ)) * sin θ * √(m : ℝ) * block total θ φ ⟨m - 1, by omega⟩ ⟨n, by omega⟩ := by
  have h := Spin.more_up total (2 * θ) hm hn
  rw [mul_div_cancel_left₀ _ (two_ne_zero)] at h
  have h' := congrArg Complex.ofReal h
  push_cast at h'
  have first : (if h : m ≤ total then block total θ φ ⟨m, by omega⟩ ⟨n, by omega⟩ else 0)
      = (starRingEnd ℂ) (phase φ m) * Spin.grown (cos θ) (sin θ) total m n * phase φ n := by
    split
    · rfl
    · rw [Spin.grown_outside _ _ _ _ _ (by omega)]; simp
  have second : (√(m : ℝ) : ℂ) * (starRingEnd ℂ) (phase φ m) = √(m : ℝ) * (-Complex.I * Complex.exp (-(Complex.I * φ)) * (starRingEnd ℂ) (phase φ (m - 1))) := by
    rcases Nat.eq_zero_or_pos m with z | z
    · subst z; simp
    · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      have q := (quarter φ i).2
      have c := phase_conj φ i
      rw [Nat.add_sub_cancel]
      linear_combination (√((i + 1 : ℕ) : ℝ) * (starRingEnd ℂ) (phase φ i) : ℂ) * q - (√((i + 1 : ℕ) : ℝ) * (starRingEnd ℂ) (phase φ (i + 1)) : ℂ) * c
  rw [first]
  simp only [block, Matrix.of_apply]
  push_cast
  linear_combination (-((starRingEnd ℂ) (phase φ m) * phase φ n)) * h' + (Complex.sin θ * Spin.grown (cos θ) (sin θ) total (m - 1) n * phase φ n) * second

/-- **`b† → cos θ b† − i e^{iφ} sin θ a†`**, and the same for a quantum put into the second mode. -/
theorem second_quantum (total : ℕ) (θ φ : ℝ) {m n : ℕ} (hm : m ≤ total + 1) (hn : n ≤ total) :
    √((n + 1 : ℕ) : ℝ) * block (total + 1) θ φ ⟨m, by omega⟩ ⟨n + 1, by omega⟩
      = cos θ * √(m : ℝ) * block total θ φ ⟨m - 1, by omega⟩ ⟨n, by omega⟩
        - Complex.I * Complex.exp (Complex.I * φ) * sin θ * √((total : ℝ) + 1 - m)
          * (if h : m ≤ total then block total θ φ ⟨m, by omega⟩ ⟨n, by omega⟩ else 0) := by
  have h := Spin.more_down total (2 * θ) hm hn
  rw [mul_div_cancel_left₀ _ (two_ne_zero)] at h
  have h' := congrArg Complex.ofReal h
  push_cast at h'
  have first : (if h : m ≤ total then block total θ φ ⟨m, by omega⟩ ⟨n, by omega⟩ else 0)
      = (starRingEnd ℂ) (phase φ m) * Spin.grown (cos θ) (sin θ) total m n * phase φ n := by
    split
    · rfl
    · rw [Spin.grown_outside _ _ _ _ _ (by omega)]; simp
  have second : (√(m : ℝ) : ℂ) * (starRingEnd ℂ) (phase φ m) * phase φ (n + 1) = √(m : ℝ) * (starRingEnd ℂ) (phase φ (m - 1)) * phase φ n := by
    rcases Nat.eq_zero_or_pos m with z | z
    · subst z; simp
    · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      rw [Nat.add_sub_cancel, phase_next φ n]
      linear_combination (√((i + 1 : ℕ) : ℝ) * phase φ n : ℂ) * phase_back φ i
  rw [first]
  simp only [block, Matrix.of_apply]
  push_cast
  linear_combination (-((starRingEnd ℂ) (phase φ m) * phase φ (n + 1))) * h' + (Complex.cos θ * Spin.grown (cos θ) (sin θ) total (m - 1) n) * second
    - (Complex.sin θ * (√((total : ℝ) + 1 - m) : ℝ) * Spin.grown (cos θ) (sin θ) total m n * (starRingEnd ℂ) (phase φ m)) * phase_next φ n

end QMKitChecks.Fock
