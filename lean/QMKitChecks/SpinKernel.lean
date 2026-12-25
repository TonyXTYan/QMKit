/-
The downward recurrence in `spin.kernel` gives the multipoles of a spin along its axis: they solve their difference equation at every `m` and are orthonormal, so
the numbers of the kernel add up to 1.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The kernel of a big spin

`kernel` in `python/qmkit/spin.py` adds up `n + 1` multipoles of a spin `j = n/2`. Each one is a list of numbers over `m`, here over `i = j - m = 0, …, n`. The code
starts at the top, `i = 0`,
goes down to the middle by the difference equation of the multipole, and fills in the rest by symmetry (`multipole`).

* `solves` : the list solves the difference equation at every `i`, the last one included, where the code never looks.
* `orthonormal` : the lists of `k` and `k'` have the product 1 for `k = k'` and 0 for any other pair.
* `kernel_sum` : the numbers of the kernel add up to 1, for every `s`.
* `kernel_husimi` : at `s = -1` only the first is left, and it is 1. That is the Husimi function.

That these lists are the diagonals of the spherical tensors, `⟨j m; k 0 | j m⟩` up to a factor, follows from the equation and is not proved here. Nor are the closed
form for `s = 1` and what the
picture on the sphere means.
-/

open Real

namespace QMKitChecks.SpinKernel

/-! ### What the code computes -/

/-- `down[i]`, which is `(j + m)(j - m + 1)`: the weight of the step from `i` to `i + 1`. -/
def down (n i : ℕ) : ℝ := ((n : ℝ) - i) * (i + 1)

/-- `back[i]`, which is `(j - m)(j + m + 1)`: the weight of the step from `i` to `i - 1`. -/
def back (n i : ℕ) : ℝ := i * ((n : ℝ) - i + 1)

/-- `share` in turn `k`. -/
noncomputable def share (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => share n k * √(((n : ℝ) - k) / (n + k + 2))

/-- `t[i - 1]` and `t[i]` from the top down, before the weight. The code has no `t[i - 1]` for `i = 0`, where its factor is 0. -/
noncomputable def fromTop (n k : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0, share n k * √((2 * k + 1) / (n + 1)))
  | i + 1 => ((fromTop n k i).2, ((down n i + back n i - k * (k + 1)) * (fromTop n k i).2 - back n i * (fromTop n k i).1) / down n i)

/-- The whole list: down to the middle by the recurrence, and from there on the same numbers in the other order, with the sign `(-1)^k`. -/
noncomputable def multipole (n k i : ℕ) : ℝ := if i ≤ n / 2 then (fromTop n k i).2 else (-1) ^ k * (fromTop n k (n - i)).2

/-- `kernel`. -/
noncomputable def kernel (n : ℕ) (s : ℝ) (i : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), multipole n k i * (√((2 * k + 1) / (n + 1)) * share n k ^ (-s))

/-! ### The polynomials behind it -/

/-- `(n + 1)² - k²`. -/
def gap (n : ℝ) (k : ℕ) : ℝ := (n + 1) ^ 2 - k ^ 2

/-- A polynomial in `y = 2m` for each `k`, and `k gap(k)` times the one below. -/
noncomputable def gram (n y : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 => ((k + 1) * gap n (k + 1) * (gram n y k).2, ((2 * k + 1) * y * (gram n y k).2 - (gram n y k).1) / (k + 1))

lemma gram_succ (n y : ℝ) (k : ℕ) : (k + 1) * (gram n y (k + 1)).2 = (2 * k + 1) * y * (gram n y k).2 - (gram n y k).1 := by
  rw [gram]; field_simp

/-- One step down in `m`. -/
lemma step (n y : ℝ) (k : ℕ) : (n - y + 2) * (n + y) * ((gram n (y - 2) k).2 - (gram n y k).2) = 2 * k * (y - k - 1) * (gram n y k).2 - 2 * (gram n y k).1
    ∧ (n - y + 2) * (n + y) * ((gram n (y - 2) k).1 - (gram n y k).1) = -2 * k * (y + k - 1) * (gram n y k).1 + 2 * k ^ 2 * gap n k * (gram n y k).2 := by
  induction k with
  | zero => simp [gram]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have s1 := gram_succ n y k
    have s2 := gram_succ n (y - 2) k
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    have e (y : ℝ) : (gram n y (k + 1)).1 = (k + 1) * gap n (k + 1) * (gram n y k).2 := rfl
    constructor
    · apply mul_left_cancel₀ hk
      rw [e]
      push_cast
      simp only [gap] at *
      push_cast at *
      linear_combination (n - y + 2) * (n + y) * s2 - ((n - y + 2) * (n + y) + 2 * (k + 1) * (y - k - 2)) * s1 + (2 * k + 1) * (y - 2) * h1 - h2
    · rw [e, e]
      push_cast
      linear_combination (k + 1) * gap n (k + 1) * h1 - 2 * (k + 1) * gap n (k + 1) * s1

lemma flip (n y : ℝ) (k : ℕ) : (gram n (-y) k).2 = (-1) ^ k * (gram n y k).2 ∧ (gram n (-y) k).1 = -(-1) ^ k * (gram n y k).1 := by
  induction k with
  | zero => simp [gram]
  | succ k ih => constructor <;> rw [gram, gram, ih.1] <;> simp only [ih.2] <;> rw [pow_succ] <;> ring

/-- One step up. -/
lemma step' (n y : ℝ) (k : ℕ) : (n + y + 2) * (n - y) * ((gram n (y + 2) k).2 - (gram n y k).2) = -2 * k * (y + k + 1) * (gram n y k).2 + 2 * (gram n y k).1 := by
  have h := (step n (-y) k).1
  have hs : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [show -y - 2 = -(y + 2) by ring, (flip n (y + 2) k).1, (flip n y k).1, (flip n y k).2] at h
  linear_combination (-1) ^ k * h - ((n + y + 2) * (n - y) * ((gram n (y + 2) k).2 - (gram n y k).2) + 2 * k * (y + k + 1) * (gram n y k).2 - 2 * (gram n y k).1) * hs

/-- The polynomial at place `i`. -/
noncomputable def at' (n k i : ℕ) : ℝ := (gram n ((n : ℝ) - 2 * i) k).2

/-- The difference equation, for `i ≥ 1`. -/
lemma equation (n k i : ℕ) : down n (i + 1) * at' n k (i + 2) + back n (i + 1) * at' n k i = (down n (i + 1) + back n (i + 1) - k * (k + 1)) * at' n k (i + 1) := by
  have h1 := (step n ((n : ℝ) - 2 * (i + 1 : ℕ)) k).1
  have h2 := step' n ((n : ℝ) - 2 * (i + 1 : ℕ)) k
  rw [show (n : ℝ) - 2 * (i + 1 : ℕ) - 2 = n - 2 * (i + 2 : ℕ) by push_cast; ring] at h1
  rw [show (n : ℝ) - 2 * (i + 1 : ℕ) + 2 = n - 2 * (i : ℕ) by push_cast; ring] at h2
  simp only [down, back, at'] at *
  push_cast at *
  linear_combination (1 / 4 : ℝ) * h1 + (1 / 4 : ℝ) * h2

/-- And for `i = 0`. -/
lemma equation_zero (n k : ℕ) : down n 0 * at' n k 1 = (down n 0 - k * (k + 1)) * at' n k 0 := by
  have h1 := (step n ((n : ℝ) - 2 * (0 : ℕ)) k).1
  have h2 := step' n ((n : ℝ) - 2 * (0 : ℕ)) k
  rw [show (n : ℝ) - 2 * (0 : ℕ) - 2 = n - 2 * (1 : ℕ) by push_cast; ring] at h1
  simp only [down, at'] at *
  push_cast at *
  simp only [mul_zero, sub_zero, sub_self, zero_mul] at *
  linear_combination (1 / 4 : ℝ) * h1 + (1 / 4 : ℝ) * h2

/-- At the top the polynomials are `n (n - 1) … (n - k + 1)`. -/
lemma top (n k : ℕ) : at' n (k + 1) 0 = ((n : ℝ) - k) * at' n k 0 := by
  have h (k : ℕ) : (gram n (n : ℝ) k).1 = k * (n + 1 + k) * (gram n n k).2 := by
    induction k with
    | zero => simp [gram]
    | succ k ih =>
      have := gram_succ n n k
      rw [ih] at this
      rw [show (gram (n : ℝ) n (k + 1)).1 = (k + 1) * gap n (k + 1) * (gram n n k).2 from rfl, gap]
      push_cast
      linear_combination -((n : ℝ) + k + 2) * this
  have := gram_succ n n k
  rw [h] at this
  simp only [at', Nat.cast_zero, mul_zero, sub_zero]
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  linear_combination this

lemma top_pos {n k : ℕ} (h : k ≤ n) : 0 < at' n k 0 := by
  induction k with
  | zero => simp [at', gram]
  | succ k ih =>
    rw [top]
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
    exact mul_pos (by linarith) (ih (by omega))

/-! ### The sums -/

/-- `∑ᵢ` of two polynomials. -/
noncomputable def dot (n k l : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), at' n k i * at' n l i

lemma dot_comm (n k l : ℕ) : dot n k l = dot n l k := Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dot_apart (n : ℕ) {k l : ℕ} (h : k ≠ l) : dot n k l = 0 := by
  set K : ℕ → ℝ := fun i => back n i * (at' n k i * at' n l (i - 1) - at' n k (i - 1) * at' n l i) with hK
  have e (i : ℕ) : K (i + 1) - K i = ((l : ℝ) * (l + 1) - k * (k + 1)) * (at' n k i * at' n l i) := by
    cases i with
    | zero =>
      have h1 := equation_zero n k
      have h2 := equation_zero n l
      simp only [hK, back, down, Nat.zero_sub, zero_add, Nat.sub_self] at *
      push_cast at *
      linear_combination at' n l 0 * h1 - at' n k 0 * h2
    | succ i =>
      have h1 := equation n k i
      have h2 := equation n l i
      simp only [hK, back, down, Nat.add_sub_cancel] at *
      push_cast at *
      linear_combination at' n l (i + 1) * h1 - at' n k (i + 1) * h2
  have hs := Finset.sum_range_sub K (n + 1)
  simp_rw [e] at hs
  rw [← Finset.mul_sum] at hs
  have h0 : K 0 = 0 := by simp [hK, back]
  have h1 : K (n + 1) = 0 := by simp [hK, back]
  rw [h0, h1, sub_zero] at hs
  refine (mul_eq_zero.1 hs).resolve_left fun hz => h ?_
  have : ((l : ℝ) - k) * (l + k + 1) = 0 := by linear_combination hz
  have := (mul_eq_zero.1 this).resolve_right (by positivity)
  exact_mod_cast (sub_eq_zero.1 this).symm

/-- `∑ᵢ` of two polynomials with `y = 2m` between them. -/
noncomputable def between (n k l : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), ((n : ℝ) - 2 * i) * (at' n k i * at' n l i)

lemma between_comm (n k l : ℕ) : between n k l = between n l k := Finset.sum_congr rfl fun _ _ => by ring

lemma ladder (n k l : ℕ) : (2 * (k : ℝ) + 3) * between n l (k + 1) = (k + 2) * dot n l (k + 2) + (k + 1) * gap n (k + 1) * dot n l k := by
  rw [between, dot, dot, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := gram_succ n ((n : ℝ) - 2 * i) (k + 1)
  rw [show (gram n ((n : ℝ) - 2 * i) (k + 1)).1 = (k + 1) * gap n (k + 1) * (gram n ((n : ℝ) - 2 * i) k).2 from rfl] at this
  simp only [at']
  push_cast at this
  linear_combination -(gram n ((n : ℝ) - 2 * i) l).2 * this

lemma ladder_zero (n l : ℕ) : between n l 0 = dot n l 1 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [at', gram]; ring

lemma dot_succ (n k : ℕ) : (2 * (k : ℝ) + 3) * dot n (k + 1) (k + 1) = (2 * k + 1) * gap n (k + 1) * dot n k k := by
  have h1 := ladder n k k
  rw [dot_apart n (by omega : k ≠ k + 2), mul_zero, zero_add] at h1
  have h2 : (2 * (k : ℝ) + 1) * between n (k + 1) k = (k + 1) * dot n (k + 1) (k + 1) := by
    cases k with
    | zero => rw [ladder_zero]; simp
    | succ k =>
      have := ladder n k (k + 1 + 1)
      rw [dot_apart n (by omega : k + 1 + 1 ≠ k), mul_zero, add_zero] at this
      push_cast
      linear_combination this
  rw [between_comm] at h2
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  linear_combination (2 * (k : ℝ) + 1) * h1 - (2 * k + 3) * h2

/-! ### Back to the code -/

lemma share_pos {n k : ℕ} (h : k ≤ n) : 0 < share n k := by
  induction k with
  | zero => exact one_pos
  | succ k ih =>
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
    exact mul_pos (ih (by omega)) (sqrt_pos.2 (div_pos (by linarith) (by positivity)))

/-- The factor between the code's list and the polynomial. -/
noncomputable def scale (n k : ℕ) : ℝ := share n k * √((2 * k + 1) / (n + 1)) / at' n k 0

lemma scale_dot {n k : ℕ} (h : k ≤ n) : scale n k ^ 2 * dot n k k = 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have key (k : ℕ) (h : k ≤ n) : share n k ^ 2 * ((2 * k + 1) / (n + 1)) * dot n k k = at' n k 0 ^ 2 := by
    induction k with
    | zero =>
      simp only [share, dot, at', gram]
      simp
      field_simp
    | succ k ih =>
      have ih := ih (by omega)
      have hs := dot_succ n k
      have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [share, mul_pow, sq_sqrt (div_nonneg (by linarith) (by positivity)), top, mul_pow, ← ih]
      have e : dot n (k + 1) (k + 1) = (2 * k + 1) * gap n (k + 1) * dot n k k / (2 * k + 3) := by rw [eq_div_iff (by positivity)]; linear_combination hs
      rw [e, gap]
      push_cast
      field_simp
      ring
  rw [scale, div_pow, mul_pow, sq_sqrt (by positivity), div_mul_eq_mul_div, key k h, div_self (pow_pos (top_pos h) 2).ne']

lemma fromTop_eq {n k : ℕ} (h : k ≤ n) {i : ℕ} (hi : i ≤ n) : (fromTop n k i).2 = scale n k * at' n k i := by
  have h0 : (fromTop n k 0).2 = scale n k * at' n k 0 := by rw [scale, div_mul_cancel₀ _ (top_pos h).ne']; rfl
  have hd {i : ℕ} (hi : i < n) : down n i ≠ 0 := by
    have : (i : ℝ) < n := by exact_mod_cast hi
    exact (mul_pos (by linarith) (by positivity)).ne'
  induction i using Nat.twoStepInduction with
  | zero => exact h0
  | one =>
    have := equation_zero n k
    have hd := hd (by omega : 0 < n)
    rw [fromTop, h0]
    rw [div_eq_iff hd, show back n 0 = 0 by simp [back]]
    linear_combination -scale n k * this
  | more i i0 i1 =>
    have := equation n k i
    have hd := hd (by omega : i + 1 < n)
    rw [fromTop, i1 (by omega), show (fromTop n k (i + 1)).1 = (fromTop n k i).2 from rfl, i0 (by omega), div_eq_iff hd]
    linear_combination -scale n k * this

lemma multipole_eq {n k : ℕ} (h : k ≤ n) {i : ℕ} (hi : i ≤ n) : multipole n k i = scale n k * at' n k i := by
  rw [multipole]
  split_ifs with hh
  · exact fromTop_eq h hi
  · rw [fromTop_eq h (by omega), at', at', Nat.cast_sub hi, show (n : ℝ) - 2 * (n - i) = -(n - 2 * i) by ring, (flip _ _ _).1]
    have hs : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    linear_combination (scale n k * (gram n ((n : ℝ) - 2 * i) k).2) * hs

/-- **Every list solves its difference equation at every place**, also below the middle, where the code fills it in by symmetry, and at the last one, where nothing
follows. -/
theorem solves {n k : ℕ} (h : k ≤ n) {i : ℕ} (hi : i ≤ n) :
    (if i < n then down n i * multipole n k (i + 1) else 0) + (if 0 < i then back n i * multipole n k (i - 1) else 0) = (down n i + back n i - k * (k + 1)) * multipole n k i := by
  have hl : ¬i < n → down n i = 0 := fun hc => by rw [show i = n by omega, down]; ring
  have e1 : (if i < n then down n i * multipole n k (i + 1) else 0) = down n i * (scale n k * at' n k (i + 1)) := by
    split_ifs with hc
    · rw [multipole_eq h (by omega)]
    · rw [hl hc, zero_mul]
  rw [e1, multipole_eq h hi]
  cases i with
  | zero =>
    have := equation_zero n k
    rw [ite_eq_right (lt_irrefl 0), show back n 0 = 0 by simp [back]]
    linear_combination scale n k * this
  | succ i =>
    have := equation n k i
    rw [ite_eq_left (Nat.succ_pos i), Nat.add_sub_cancel, multipole_eq h (by omega)]
    linear_combination scale n k * this

/-- **The lists are orthonormal** over `m`. -/
theorem orthonormal {n k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) : ∑ i ∈ Finset.range (n + 1), multipole n k i * multipole n l i = if k = l then 1 else 0 := by
  have e : ∑ i ∈ Finset.range (n + 1), multipole n k i * multipole n l i = scale n k * scale n l * dot n k l := by
    rw [dot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
    rw [multipole_eq hk hi, multipole_eq hl hi]; ring
  rw [e]
  split_ifs with h
  · subst h; rw [← scale_dot hk]; ring
  · rw [dot_apart n h, mul_zero]

lemma first (n i : ℕ) (hi : i ≤ n) : multipole n 0 i = 1 / √(n + 1) := by
  rw [multipole_eq (Nat.zero_le n) hi, scale]
  simp [at', gram, share]

/-- **The numbers of the kernel add up to 1**, for every `s`. -/
theorem kernel_sum (n : ℕ) (s : ℝ) : ∑ i ∈ Finset.range (n + 1), kernel n s i = 1 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hp : 0 < √((n : ℝ) + 1) := sqrt_pos.2 hn
  simp only [kernel]
  rw [Finset.sum_comm]
  have e (k : ℕ) (hk : k ∈ Finset.range (n + 1)) : ∑ i ∈ Finset.range (n + 1), multipole n k i * (√((2 * k + 1) / (n + 1)) * share n k ^ (-s)) = if k = 0 then 1 else 0 := by
    have hk : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [← Finset.sum_mul]
    have h : ∑ i ∈ Finset.range (n + 1), multipole n k i = √(n + 1) * if k = 0 then 1 else 0 := by
      rw [← orthonormal hk (Nat.zero_le n), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [first n i (by simpa [Nat.lt_succ_iff] using hi)]
      field_simp
    rw [h]
    split_ifs with h0
    · subst h0
      simp only [share, one_rpow, Nat.cast_zero, mul_zero, zero_add, mul_one]
      rw [← sqrt_mul hn.le, mul_one_div_cancel hn.ne', sqrt_one]
    · simp
  rw [Finset.sum_congr rfl e]
  simp

/-- **At `s = -1` the kernel is 1 at the top and 0 below it**, so the picture on the sphere is the chance to find the spin along each direction, the Husimi
function. -/
theorem kernel_husimi (n : ℕ) {i : ℕ} (hi : i ≤ n) : kernel n (-1) i = if i = 0 then 1 else 0 := by
  obtain ⟨T, hT⟩ : ∃ T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ∀ k i, T k i = multipole n k i := ⟨fun k i => multipole n k i, fun _ _ => rfl⟩
  have h1 : T * T.transpose = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, hT]
    rw [Fin.sum_univ_eq_sum_range (fun i => multipole n k i * multipole n l i) (n + 1), orthonormal (by omega) (by omega)]
    simp [Fin.ext_iff]
  have h1' : T.transpose * T = 1 := mul_eq_one_comm.1 h1
  have h2 := congrFun (congrFun h1' ⟨i, by omega⟩) ⟨0, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  simp only [Matrix.transpose_apply, hT, Fin.mk.injEq] at h2
  rw [Fin.sum_univ_eq_sum_range (fun k => multipole n k i * multipole n k 0) (n + 1)] at h2
  rw [kernel, ← h2]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_neg, rpow_one]
  congr 1
  rw [multipole, ite_eq_left (Nat.zero_le _), fromTop]; ring

end QMKitChecks.SpinKernel
