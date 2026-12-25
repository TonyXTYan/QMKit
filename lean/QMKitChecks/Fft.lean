/-
The fast transforms of `js/qmkit.js`: radix 2, radix 4 and Bluestein's way to any length. All of them give the sum `dft`.
-/
import QMKitChecks.Dft
import Mathlib.Tactic.IntervalCases

/-!
# The fast transforms are the slow one

Arrays are functions of the index here, and what a stage of a transform does to all pairs at once is one map.

* `radix2` : `fftRadix2`, which puts the numbers in bit-reversed order and then joins blocks of 1, 2, 4, …, gives `dft` (`radix2_eq`).
* `down` : the transform along the rows of `evolve2d`. It splits blocks of `n`, `n / 2`, …, and leaves its output in bit-reversed order (`down_eq`).
* `up` : the way back, which takes that order as it is. After it every number is `n` times what it was (`up_down`), so with the factor `1 / n` that the
  kinetic phases carry, the two of them are the plain transform there and back, whatever is done to the output in between (`up_eq`).
* `fourDown`, `fourUp` : the loops do two of these stages in one, with three factors in place of four. That is the same (`fourDown_eq`, `fourUp_eq`).
* `bluestein` : for any other length, `jm = (j² + m² - (m - j)²) / 2` makes the sum a convolution, which goes by a transform of a length of a power
  of 2 that is at least `2n - 1`. That is `dft` too (`bluestein_eq`).
-/

namespace QMKitChecks.Fft

open Complex Finset
open scoped Real ComplexConjugate

/-! ### Roots of 1 -/

/-- `e^{-2πi a/N}`. -/
noncomputable def W (N a : ℕ) : ℂ := exp (-(2 * π * I * a / N))

lemma W_zero (N : ℕ) : W N 0 = 1 := by simp [W]
lemma W_add (N a b : ℕ) : W N (a + b) = W N a * W N b := by rw [W, W, W, ← exp_add]; congr 1; push_cast; ring
lemma W_ne (N a : ℕ) : W N a ≠ 0 := exp_ne_zero _

lemma W_double (N a : ℕ) (hN : N ≠ 0) : W (2 * N) (2 * a) = W N a := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [W, W]; congr 1; push_cast; field_simp

lemma W_turn (N a : ℕ) (hN : N ≠ 0) : W N (N * a) = 1 := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [W, exp_eq_one_iff]; exact ⟨-a, by push_cast; field_simp⟩

lemma W_half (N : ℕ) (hN : N ≠ 0) : W (2 * N) N = -1 := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [W, show -(2 * (π : ℂ) * I * N / (2 * N : ℕ)) = -(π * I) by push_cast; field_simp, exp_neg, exp_pi_mul_I]; norm_num

lemma W_quarter (N : ℕ) (hN : N ≠ 0) : W (2 * (2 * N)) N = -I := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [W, show -(2 * (π : ℂ) * I * N / (2 * (2 * N) : ℕ)) = -(π / 2 * I) by push_cast; field_simp, exp_neg, exp_pi_div_two_mul_I, inv_I]

lemma W_conj (N a : ℕ) : W N a * conj (W N a) = 1 := by
  rw [W, ← exp_conj, ← exp_add, exp_eq_one_iff]
  refine ⟨0, ?_⟩
  simp only [map_neg, map_div₀, map_mul, conj_I, conj_ofReal, map_natCast, map_ofNat]; push_cast; ring

/-! ### Bit reversal -/

/-- The last `q` binary digits of `b` in reverse, as the loop over `b` in `radix2Plan` puts them together. -/
def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | q + 1, b => b % 2 * 2 ^ q + rev q (b / 2)

lemma rev_lt (q b : ℕ) : rev q b < 2 ^ q := by
  induction q generalizing b with
  | zero => simp [rev]
  | succ q ih =>
    have h1 := ih (b / 2)
    have h2 : b % 2 * 2 ^ q ≤ 1 * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
    rw [rev, pow_succ]; omega

/-- The first digit comes last. -/
lemma rev_top (q : ℕ) {e r : ℕ} (hr : r < 2 ^ q) (he : e < 2) : rev (q + 1) (e * 2 ^ q + r) = 2 * rev q r + e := by
  induction q generalizing r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp [rev]; omega
  | succ q ih =>
    have h1 : (e * 2 ^ (q + 1) + r) % 2 = r % 2 := by rw [pow_succ, ← mul_assoc]; omega
    have h2 : (e * 2 ^ (q + 1) + r) / 2 = e * 2 ^ q + r / 2 := by rw [pow_succ, ← mul_assoc]; omega
    have h3 : r / 2 < 2 ^ q := by rw [pow_succ] at hr; omega
    rw [rev, h1, h2, ih h3, rev, pow_succ]; ring

/-- Twice reversed is as before. -/
lemma rev_rev (q : ℕ) {r : ℕ} (hr : r < 2 ^ q) : rev q (rev q r) = r := by
  induction q generalizing r with
  | zero => simp at hr; simp [rev, hr]
  | succ q ih =>
    have h3 : r / 2 < 2 ^ q := by rw [pow_succ] at hr; omega
    rw [show rev (q + 1) r = r % 2 * 2 ^ q + rev q (r / 2) from rfl, rev_top q (rev_lt _ _) (by omega), ih h3]; omega

/-- The other way to get it, digit by digit from the table itself, as in `rowsPlan`. -/
lemma rev_table (q : ℕ) {k : ℕ} (hk : k < 2 ^ (q + 1)) : rev (q + 1) k = rev (q + 1) (k / 2) / 2 + k % 2 * 2 ^ q := by
  have h3 : k / 2 < 2 ^ q := by rw [pow_succ] at hk; omega
  have := rev_top q (e := 0) h3 (by omega)
  rw [zero_mul, zero_add, add_zero] at this
  rw [this, rev]; omega

/-- A sum in reversed order. -/
lemma sum_rev (q : ℕ) (f : ℕ → ℂ) : ∑ j ∈ range (2 ^ q), f (rev q j) = ∑ j ∈ range (2 ^ q), f j :=
  Finset.sum_nbij' (rev q) (rev q) (fun _ _ => mem_range.mpr (rev_lt _ _)) (fun _ _ => mem_range.mpr (rev_lt _ _))
    (fun _ h => rev_rev q (mem_range.mp h)) (fun _ h => rev_rev q (mem_range.mp h)) fun _ _ => rfl

/-! ### One stage -/

/-- Blocks of `2^s` joined in pairs: `x ± w y`, with `w = e^{-2πik/2^(s+1)}` at the place `k` of the block. -/
noncomputable def join (s : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i / 2 ^ s % 2 = 0 then x i + x (i + 2 ^ s) * W (2 ^ (s + 1)) (i % 2 ^ s) else x (i - 2 ^ s) - x i * W (2 ^ (s + 1)) (i % 2 ^ s)

/-- Blocks of `2^(s+1)` cut in two: `x + y` and `(x - y) w`. -/
noncomputable def cut (s : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i / 2 ^ s % 2 = 0 then x i + x (i + 2 ^ s) else (x (i - 2 ^ s) - x i) * W (2 ^ (s + 1)) (i % 2 ^ s)

/-- `join` with the conjugate factors, for the way back. -/
noncomputable def joinBack (s : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ :=
  if i / 2 ^ s % 2 = 0 then x i + x (i + 2 ^ s) * conj (W (2 ^ (s + 1)) (i % 2 ^ s)) else x (i - 2 ^ s) - x i * conj (W (2 ^ (s + 1)) (i % 2 ^ s))

section stages
variable {s : ℕ}

lemma place {b k : ℕ} (hk : k < 2 ^ s) : (b * 2 ^ s + k) / 2 ^ s = b ∧ (b * 2 ^ s + k) % 2 ^ s = k := by
  have h : 0 < 2 ^ s := by positivity
  constructor
  · rw [add_comm, Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt hk, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]

lemma at_even {b k : ℕ} (hk : k < 2 ^ s) : (2 * b * 2 ^ s + k) / 2 ^ s % 2 = 0 ∧ (2 * b * 2 ^ s + k) % 2 ^ s = k ∧ 2 * b * 2 ^ s + k + 2 ^ s = (2 * b + 1) * 2 ^ s + k := by
  obtain ⟨h1, h2⟩ := place (b := 2 * b) hk
  exact ⟨by rw [h1]; omega, h2, by ring⟩

lemma at_odd {b k : ℕ} (hk : k < 2 ^ s) : ¬ ((2 * b + 1) * 2 ^ s + k) / 2 ^ s % 2 = 0 ∧ ((2 * b + 1) * 2 ^ s + k) % 2 ^ s = k ∧ (2 * b + 1) * 2 ^ s + k - 2 ^ s = 2 * b * 2 ^ s + k := by
  obtain ⟨h1, h2⟩ := place (b := 2 * b + 1) hk
  refine ⟨by rw [h1]; omega, h2, ?_⟩
  rw [show (2 * b + 1) * 2 ^ s + k = 2 * b * 2 ^ s + k + 2 ^ s by ring, Nat.add_sub_cancel]

/-- Every index is a place in an even block or in an odd one. -/
lemma index_cases (s i : ℕ) : ∃ b k, k < 2 ^ s ∧ (i = 2 * b * 2 ^ s + k ∨ i = (2 * b + 1) * 2 ^ s + k) := by
  have h : 0 < 2 ^ s := by positivity
  refine ⟨i / 2 ^ s / 2, i % 2 ^ s, Nat.mod_lt _ h, ?_⟩
  have h1 := Nat.div_add_mod i (2 ^ s)
  rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ s) with h2 | h2
  · left
    rw [show 2 * (i / 2 ^ s / 2) = i / 2 ^ s by omega]; linarith
  · right
    rw [show 2 * (i / 2 ^ s / 2) + 1 = i / 2 ^ s by omega]; linarith

lemma sum_halves (f : ℕ → ℂ) : ∑ j ∈ range (2 ^ (s + 1)), f j = ∑ j ∈ range (2 ^ s), f j + ∑ j ∈ range (2 ^ s), f (2 ^ s + j) := by
  rw [pow_succ, mul_two, Finset.sum_range_add]

/-- **The way back undoes a stage**, but for a factor 2. -/
lemma joinBack_cut (x : ℕ → ℂ) : joinBack s (cut s x) = fun i => 2 * x i := by
  funext i
  obtain ⟨b, k, hk, rfl | rfl⟩ := index_cases s i
  · obtain ⟨a1, a2, a3⟩ := at_even (b := b) hk
    obtain ⟨b1, b2, b3⟩ := at_odd (b := b) hk
    rw [joinBack, ite_eq_left a1, a2, a3, cut, cut, ite_eq_left a1, ite_eq_right b1, a3, b2, b3]
    linear_combination (x (2 * b * 2 ^ s + k) - x ((2 * b + 1) * 2 ^ s + k)) * W_conj (2 ^ (s + 1)) k
  · obtain ⟨a1, a2, a3⟩ := at_even (b := b) hk
    obtain ⟨b1, b2, b3⟩ := at_odd (b := b) hk
    rw [joinBack, ite_eq_right b1, b2, b3, cut, cut, ite_eq_left a1, ite_eq_right b1, a3, b2, b3]
    linear_combination -(x (2 * b * 2 ^ s + k) - x ((2 * b + 1) * 2 ^ s + k)) * W_conj (2 ^ (s + 1)) k

end stages

/-! ### All stages -/

/-- Joined up from single numbers to blocks of `2^s`. -/
noncomputable def joined : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, x => x
  | s + 1, x => join s (joined s x)

/-- `fftRadix2` on `2^p` numbers. -/
noncomputable def radix2 (p : ℕ) (x : ℕ → ℂ) : ℕ → ℂ := joined p fun i => x (rev p i)

/-- The transform along the rows in `evolve2d`: cut down from one block of `2^s` to single numbers. -/
noncomputable def down : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, x => x
  | s + 1, x => down s (cut s x)

/-- And the way back. -/
noncomputable def up : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, x => x
  | s + 1, x => joinBack s (up s x)

lemma joined_eq (s : ℕ) (x : ℕ → ℂ) (b : ℕ) {m : ℕ} (hm : m < 2 ^ s) :
    joined s x (b * 2 ^ s + m) = ∑ j ∈ range (2 ^ s), x (b * 2 ^ s + j) * W (2 ^ s) (rev s j * m) := by
  induction s generalizing b m with
  | zero =>
    obtain rfl : m = 0 := by simpa using hm
    simp [joined, W_zero, rev]
  | succ s ih =>
    have h2 : 2 ^ s ≠ 0 := by positivity
    rw [sum_halves]
    -- the two halves of the sum
    have first : ∀ j ∈ range (2 ^ s), x (b * 2 ^ (s + 1) + j) * W (2 ^ (s + 1)) (rev (s + 1) j * m) = x (2 * b * 2 ^ s + j) * W (2 ^ s) (rev s j * m) := fun j hj => by
      have := rev_top s (e := 0) (mem_range.mp hj) (by omega)
      rw [zero_mul, zero_add, add_zero] at this
      rw [this, show b * 2 ^ (s + 1) = 2 * b * 2 ^ s by ring, pow_succ', show 2 * rev s j * m = 2 * (rev s j * m) by ring, W_double _ _ h2]
    have second : ∀ j ∈ range (2 ^ s), x (b * 2 ^ (s + 1) + (2 ^ s + j)) * W (2 ^ (s + 1)) (rev (s + 1) (2 ^ s + j) * m)
        = x ((2 * b + 1) * 2 ^ s + j) * W (2 ^ s) (rev s j * m) * W (2 ^ (s + 1)) m := fun j hj => by
      have := rev_top s (e := 1) (mem_range.mp hj) (by omega)
      rw [one_mul] at this
      rw [this, show b * 2 ^ (s + 1) + (2 ^ s + j) = (2 * b + 1) * 2 ^ s + j by ring, show (2 * rev s j + 1) * m = 2 * (rev s j * m) + m by ring, W_add,
        pow_succ', W_double _ _ h2]
      ring
    rw [Finset.sum_congr rfl first, Finset.sum_congr rfl second, ← Finset.sum_mul, joined]
    rcases lt_or_ge m (2 ^ s) with h | h
    · obtain ⟨a1, a2, a3⟩ := at_even (b := b) h
      rw [show b * 2 ^ (s + 1) + m = 2 * b * 2 ^ s + m by ring, join, ite_eq_left a1, a2, a3, ih _ h, ih _ h]
    · obtain ⟨k, rfl⟩ : ∃ k, m = 2 ^ s + k := ⟨m - 2 ^ s, by omega⟩
      have hk : k < 2 ^ s := by rw [pow_succ] at hm; omega
      obtain ⟨b1, b2, b3⟩ := at_odd (b := b) hk
      have e1 : ∀ j, W (2 ^ s) (rev s j * (2 ^ s + k)) = W (2 ^ s) (rev s j * k) := fun j => by
        rw [show rev s j * (2 ^ s + k) = 2 ^ s * rev s j + rev s j * k by ring, W_add, W_turn _ _ h2, one_mul]
      have e2 : W (2 ^ (s + 1)) (2 ^ s + k) = -W (2 ^ (s + 1)) k := by rw [W_add, pow_succ', W_half _ h2]; ring
      simp only [e1]
      rw [show b * 2 ^ (s + 1) + (2 ^ s + k) = (2 * b + 1) * 2 ^ s + k by ring, join, ite_eq_right b1, b2, b3, ih _ hk, ih _ hk, e2]
      ring

lemma sum_to_range {n : ℕ} (x : ℕ → ℂ) (m : ℕ) : ∑ j : Fin n, x j * exp (-(2 * π * I * (j : ℕ) * (m : ℕ) / n)) = ∑ j ∈ range n, x j * W n (j * m) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => x j * W n (j * m))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [W]; congr 3; push_cast; ring

/-- **`fftRadix2` gives the sum.** -/
theorem radix2_eq (p : ℕ) (x : ℕ → ℂ) (m : Fin (2 ^ p)) : radix2 p x m = dft (fun j : Fin (2 ^ p) => x j) m := by
  have h := joined_eq p (fun i => x (rev p i)) 0 m.2
  simp only [zero_mul, zero_add] at h
  rw [radix2, h, sum_rev p fun j => x j * W (2 ^ p) (j * m), dft, sum_to_range]

lemma down_block (s : ℕ) (x : ℕ → ℂ) (b : ℕ) {r : ℕ} (hr : r < 2 ^ s) :
    down s x (b * 2 ^ s + r) = ∑ j ∈ range (2 ^ s), x (b * 2 ^ s + j) * W (2 ^ s) (j * rev s r) := by
  induction s generalizing x b r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp [down, W_zero]
  | succ s ih =>
    have h2 : 2 ^ s ≠ 0 := by positivity
    rw [sum_halves, down]
    rcases lt_or_ge r (2 ^ s) with h | h
    · have e := rev_top s (e := 0) h (by omega)
      rw [zero_mul, zero_add, add_zero] at e
      rw [show b * 2 ^ (s + 1) + r = 2 * b * 2 ^ s + r by ring, ih _ _ h, e, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨a1, a2, a3⟩ := at_even (b := b) (mem_range.mp hj)
      rw [cut, ite_eq_left a1, a3, show j * (2 * rev s r) = 2 * (j * rev s r) by ring, show (2 ^ s + j) * (2 * rev s r) = 2 * (2 ^ s * rev s r + j * rev s r) by ring,
        pow_succ', W_double _ _ h2, W_double _ _ h2, W_add, W_turn _ _ h2, show b * (2 * 2 ^ s) + j = 2 * b * 2 ^ s + j by ring,
        show b * (2 * 2 ^ s) + (2 ^ s + j) = (2 * b + 1) * 2 ^ s + j by ring]
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, r = 2 ^ s + k := ⟨r - 2 ^ s, by omega⟩
      have hk : k < 2 ^ s := by rw [pow_succ] at hr; omega
      have e := rev_top s (e := 1) hk (by omega)
      rw [one_mul] at e
      rw [show b * 2 ^ (s + 1) + (2 ^ s + k) = (2 * b + 1) * 2 ^ s + k by ring, ih _ _ hk, e, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨b1, b2, b3⟩ := at_odd (b := b) (mem_range.mp hj)
      rw [cut, ite_eq_right b1, b2, b3, show j * (2 * rev s k + 1) = 2 * (j * rev s k) + j by ring,
        show (2 ^ s + j) * (2 * rev s k + 1) = 2 * (2 ^ s * rev s k + j * rev s k) + 2 ^ s + j by ring, W_add, W_add, W_add,
        pow_succ', W_double _ _ h2, W_double _ _ h2, W_half _ h2, W_add, W_turn _ _ h2, show b * (2 * 2 ^ s) + j = 2 * b * 2 ^ s + j by ring,
        show b * (2 * 2 ^ s) + (2 ^ s + j) = (2 * b + 1) * 2 ^ s + j by ring]
      ring

/-- **The transform along the rows gives the sum too**, at the reversed index. -/
theorem down_eq (p : ℕ) (x : ℕ → ℂ) (r : Fin (2 ^ p)) : down p x r = dft (fun j : Fin (2 ^ p) => x j) ⟨rev p r, rev_lt p r⟩ := by
  have h := down_block p x 0 r.2
  simp only [zero_mul, zero_add] at h
  rw [h, dft, sum_to_range]

lemma joinBack_smul (s : ℕ) (a : ℂ) (x : ℕ → ℂ) : joinBack s (fun i => a * x i) = fun i => a * joinBack s x i := by
  funext i; simp only [joinBack]; split_ifs <;> ring

/-- **There and back** is `2^p` times what it was. -/
theorem up_down (p : ℕ) (x : ℕ → ℂ) : up p (down p x) = fun i => 2 ^ p * x i := by
  induction p generalizing x with
  | zero => simp [up, down]
  | succ p ih =>
    rw [up, down, ih, joinBack_smul, joinBack_cut]
    funext i; rw [pow_succ]; ring

/-- `up` only looks at the block that it is asked about. -/
lemma up_congr (p : ℕ) {x y : ℕ → ℂ} (h : ∀ i < 2 ^ p, x i = y i) : ∀ i < 2 ^ p, up p x i = up p y i := by
  -- for every block of the size that is reached
  have : ∀ s ≤ p, ∀ i < 2 ^ p, up s x i = up s y i := by
    intro s
    induction s with
    | zero => exact fun _ i hi => h i hi
    | succ s ih =>
      intro hs i hi
      have ih := ih (by omega)
      have hd : 2 ^ (s + 1) ∣ 2 ^ p := pow_dvd_pow 2 hs
      obtain ⟨q, hq⟩ := hd
      obtain ⟨b, k, hk, rfl | rfl⟩ := index_cases s i
      · obtain ⟨a1, a2, a3⟩ := at_even (b := b) hk
        have hb : b < q := by
          rw [hq, pow_succ] at hi
          by_contra! hb
          have : 2 ^ s * 2 * q ≤ 2 ^ s * 2 * b := Nat.mul_le_mul_left _ hb
          have e : 2 * b * 2 ^ s = 2 ^ s * 2 * b := by ring
          omega
        have : (2 * b + 1) * 2 ^ s + k < 2 ^ p := by
          have e : 2 ^ s * 2 * (b + 1) ≤ 2 ^ s * 2 * q := Nat.mul_le_mul_left _ hb
          have e2 : (2 * b + 1) * 2 ^ s + 2 ^ s = 2 ^ s * 2 * (b + 1) := by ring
          rw [hq, pow_succ]; omega
        rw [up, up, joinBack, joinBack, ite_eq_left a1, ite_eq_left a1, a3, ih _ hi, ih _ this]
      · obtain ⟨b1, b2, b3⟩ := at_odd (b := b) hk
        have : 2 * b * 2 ^ s ≤ (2 * b + 1) * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
        rw [up, up, joinBack, joinBack, ite_eq_right b1, ite_eq_right b1, b3, ih _ hi, ih _ (by omega)]
  exact this p le_rfl

/-- **The way back is the inverse transform**, times `2^p`: numbers `z` in reversed order come out as `2^p · idft z`, in order. So the phases may be
put on in reversed order, and nothing has to be sorted. -/
theorem up_eq (p : ℕ) (z : Fin (2 ^ p) → ℂ) (j : Fin (2 ^ p)) : up p (fun i => z ⟨rev p i, rev_lt p i⟩) j = 2 ^ p * idft z j := by
  let x : ℕ → ℂ := fun i => if h : i < 2 ^ p then idft z ⟨i, h⟩ else 0
  have hx : (fun j : Fin (2 ^ p) => x j) = idft z := by funext j; simp [x]
  have h1 : ∀ i < 2 ^ p, (fun i => z ⟨rev p i, rev_lt p i⟩) i = down p x i := fun i hi => by
    rw [down_eq p x ⟨i, hi⟩, hx, dft_idft]
  rw [up_congr p h1 j j.2, up_down]
  simp [x]

/-! ### Two stages in one -/

/-- One turn of the loop in `forwardRows`, on blocks of `4 · 2^s`. -/
noncomputable def fourDown (s : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ :=
  let q := 2 ^ s
  let k := i % q
  let o := i - i / q % 4 * q
  let s0 := x o + x (o + 2 * q); let d0 := x o - x (o + 2 * q)
  let s1 := x (o + q) + x (o + 3 * q); let d1 := x (o + q) - x (o + 3 * q)
  if i / q % 4 = 0 then s0 + s1
  else if i / q % 4 = 1 then (s0 - s1) * W (4 * q) (2 * k)
  else if i / q % 4 = 2 then (d0 - I * d1) * W (4 * q) k
  else (d0 + I * d1) * W (4 * q) (3 * k)

/-- And of the one in `inverseRows`. -/
noncomputable def fourUp (s : ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ :=
  let q := 2 ^ s
  let k := i % q
  let o := i - i / q % 4 * q
  let c1 := x (o + q) * conj (W (4 * q) (2 * k)); let c2 := x (o + 2 * q) * conj (W (4 * q) k); let c3 := x (o + 3 * q) * conj (W (4 * q) (3 * k))
  if i / q % 4 = 0 then x o + c1 + (c2 + c3)
  else if i / q % 4 = 1 then x o - c1 + I * (c2 - c3)
  else if i / q % 4 = 2 then x o + c1 - (c2 + c3)
  else x o - c1 - I * (c2 - c3)

section four
variable {s : ℕ}

lemma four_place (i : ℕ) : ∃ b k e, k < 2 ^ s ∧ e < 4 ∧ i = (4 * b + e) * 2 ^ s + k ∧ i / 2 ^ s % 4 = e ∧ i % 2 ^ s = k ∧ i - i / 2 ^ s % 4 * 2 ^ s = 4 * b * 2 ^ s + k := by
  have h : 0 < 2 ^ s := by positivity
  have h1 := Nat.div_add_mod i (2 ^ s)
  have h2 := Nat.div_add_mod (i / 2 ^ s) 4
  have h3 : i = (4 * (i / 2 ^ s / 4) + i / 2 ^ s % 4) * 2 ^ s + i % 2 ^ s := by rw [h2]; linarith
  refine ⟨i / 2 ^ s / 4, i % 2 ^ s, i / 2 ^ s % 4, Nat.mod_lt _ h, Nat.mod_lt _ (by omega), h3, rfl, rfl, ?_⟩
  have h4 : (4 * (i / 2 ^ s / 4) + i / 2 ^ s % 4) * 2 ^ s = 4 * (i / 2 ^ s / 4) * 2 ^ s + i / 2 ^ s % 4 * 2 ^ s := by ring
  omega

/-- The place `e` of a block of four, seen by the stage on `2^s`. -/
lemma seen_small {b k e : ℕ} (hk : k < 2 ^ s) : ((4 * b + e) * 2 ^ s + k) / 2 ^ s % 2 = e % 2 ∧ ((4 * b + e) * 2 ^ s + k) % 2 ^ s = k := by
  obtain ⟨h1, h2⟩ := place (b := 4 * b + e) hk
  exact ⟨by rw [h1]; omega, h2⟩

/-- And by the one on `2^(s+1)`. -/
lemma seen_large {b k e : ℕ} (hk : k < 2 ^ s) (he : e < 4) :
    ((4 * b + e) * 2 ^ s + k) / 2 ^ (s + 1) % 2 = e / 2 ∧ ((4 * b + e) * 2 ^ s + k) % 2 ^ (s + 1) = e % 2 * 2 ^ s + k := by
  have h : e % 2 * 2 ^ s + k < 2 ^ (s + 1) := by
    have : e % 2 * 2 ^ s ≤ 1 * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
    rw [pow_succ]; omega
  have h3 : (4 * b + e) * 2 ^ s + k = (2 * b + e / 2) * 2 ^ (s + 1) + (e % 2 * 2 ^ s + k) := by
    have : 4 * b + e = (2 * b + e / 2) * 2 + e % 2 := by omega
    rw [this, pow_succ]; ring
  obtain ⟨h1, h2⟩ := place (s := s + 1) (b := 2 * b + e / 2) h
  rw [h3]
  exact ⟨by rw [h1]; omega, h2⟩

/-- **The loop does two stages in one.** -/
theorem fourDown_eq (x : ℕ → ℂ) : fourDown s x = cut s (cut (s + 1) x) := by
  have hq : 2 ^ s ≠ 0 := by positivity
  have p2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
  have p4 : 2 ^ (s + 1 + 1) = 2 * (2 * 2 ^ s) := by ring
  have w2 : ∀ k, W (2 * 2 ^ s) k = W (2 * (2 * 2 ^ s)) (2 * k) := fun k => (W_double _ _ (by positivity)).symm
  have wq : ∀ k, W (2 * (2 * 2 ^ s)) (2 ^ s + k) = -I * W (2 * (2 * 2 ^ s)) k := fun k => by rw [W_add, W_quarter _ hq]
  have w3 : ∀ k, W (2 * (2 * 2 ^ s)) (3 * k) = W (2 * (2 * 2 ^ s)) k * W (2 * (2 * 2 ^ s)) (2 * k) := fun k => by rw [← W_add]; congr 1; ring
  have big : ∀ b k, k < 2 ^ s → cut (s + 1) x (4 * b * 2 ^ s + k) = x (4 * b * 2 ^ s + k) + x (4 * b * 2 ^ s + k + 2 * 2 ^ s) ∧
      cut (s + 1) x (4 * b * 2 ^ s + k + 2 ^ s) = x (4 * b * 2 ^ s + k + 2 ^ s) + x (4 * b * 2 ^ s + k + 3 * 2 ^ s) ∧
      cut (s + 1) x (4 * b * 2 ^ s + k + 2 * 2 ^ s) = (x (4 * b * 2 ^ s + k) - x (4 * b * 2 ^ s + k + 2 * 2 ^ s)) * W (2 * (2 * 2 ^ s)) k ∧
      cut (s + 1) x (4 * b * 2 ^ s + k + 3 * 2 ^ s) = (x (4 * b * 2 ^ s + k + 2 ^ s) - x (4 * b * 2 ^ s + k + 3 * 2 ^ s)) * W (2 * (2 * 2 ^ s)) (2 ^ s + k) := by
    intro b k hk
    have e0 := seen_large (b := b) (e := 0) hk (by omega)
    have e1 := seen_large (b := b) (e := 1) hk (by omega)
    have e2 := seen_large (b := b) (e := 2) hk (by omega)
    have e3 := seen_large (b := b) (e := 3) hk (by omega)
    rw [show (4 * b + 0) * 2 ^ s + k = 4 * b * 2 ^ s + k by ring] at e0
    rw [show (4 * b + 1) * 2 ^ s + k = 4 * b * 2 ^ s + k + 2 ^ s by ring] at e1
    rw [show (4 * b + 2) * 2 ^ s + k = 4 * b * 2 ^ s + k + 2 * 2 ^ s by ring] at e2
    rw [show (4 * b + 3) * 2 ^ s + k = 4 * b * 2 ^ s + k + 3 * 2 ^ s by ring] at e3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [cut, e0.1, ite_eq_left (by norm_num), p2]
    · rw [cut, e1.1, ite_eq_left (by norm_num), p2, show 4 * b * 2 ^ s + k + 2 ^ s + 2 * 2 ^ s = 4 * b * 2 ^ s + k + 3 * 2 ^ s by ring]
    · rw [cut, e2.1, ite_eq_right (by norm_num), e2.2, p4, p2, Nat.add_sub_cancel]; norm_num
    · rw [cut, e3.1, ite_eq_right (by norm_num), e3.2, p4, p2, show 4 * b * 2 ^ s + k + 3 * 2 ^ s = 4 * b * 2 ^ s + k + 2 ^ s + 2 * 2 ^ s by ring, Nat.add_sub_cancel]; norm_num
  funext i
  obtain ⟨b, k, e, hk, he, hi, h1, h2, h3⟩ := four_place (s := s) i
  obtain ⟨c0, c1, c2, c3⟩ := big b k hk
  obtain ⟨t1, t2⟩ := seen_small (b := b) (e := e) hk
  simp only [fourDown]
  rw [h2, h3, h1, show 4 * 2 ^ s = 2 * (2 * 2 ^ s) by ring, cut, hi, t1, t2, p2]
  interval_cases e
  · rw [ite_eq_left rfl, ite_eq_left (by norm_num), show (4 * b + 0) * 2 ^ s + k = 4 * b * 2 ^ s + k by ring, c0, c1]
  · rw [ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num), show (4 * b + 1) * 2 ^ s + k = 4 * b * 2 ^ s + k + 2 ^ s by ring, Nat.add_sub_cancel, c0, c1, w2]
  · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_left (by norm_num), show (4 * b + 2) * 2 ^ s + k = 4 * b * 2 ^ s + k + 2 * 2 ^ s by ring,
      show 4 * b * 2 ^ s + k + 2 * 2 ^ s + 2 ^ s = 4 * b * 2 ^ s + k + 3 * 2 ^ s by ring, c2, c3, wq]
    ring
  · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      show (4 * b + 3) * 2 ^ s + k = 4 * b * 2 ^ s + k + 2 * 2 ^ s + 2 ^ s by ring, Nat.add_sub_cancel, c2,
      show 4 * b * 2 ^ s + k + 2 * 2 ^ s + 2 ^ s = 4 * b * 2 ^ s + k + 3 * 2 ^ s by ring, c3, wq, w2, w3]
    ring

/-- The same for the way back. -/
theorem fourUp_eq (x : ℕ → ℂ) : fourUp s x = joinBack (s + 1) (joinBack s x) := by
  have hq : 2 ^ s ≠ 0 := by positivity
  have p2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
  have p4 : 2 ^ (s + 1 + 1) = 2 * (2 * 2 ^ s) := by ring
  have w2 : ∀ k, W (2 * 2 ^ s) k = W (2 * (2 * 2 ^ s)) (2 * k) := fun k => (W_double _ _ (by positivity)).symm
  have wq : ∀ k, conj (W (2 * (2 * 2 ^ s)) (2 ^ s + k)) = I * conj (W (2 * (2 * 2 ^ s)) k) := fun k => by rw [W_add, W_quarter _ hq]; simp
  have w3 : ∀ k, conj (W (2 * (2 * 2 ^ s)) (3 * k)) = conj (W (2 * (2 * 2 ^ s)) k) * conj (W (2 * (2 * 2 ^ s)) (2 * k)) := fun k => by
    rw [← map_mul, ← W_add]; congr 2; ring
  have small : ∀ b k, k < 2 ^ s → joinBack s x (4 * b * 2 ^ s + k) = x (4 * b * 2 ^ s + k) + x (4 * b * 2 ^ s + k + 2 ^ s) * conj (W (2 * 2 ^ s) k) ∧
      joinBack s x (4 * b * 2 ^ s + k + 2 ^ s) = x (4 * b * 2 ^ s + k) - x (4 * b * 2 ^ s + k + 2 ^ s) * conj (W (2 * 2 ^ s) k) ∧
      joinBack s x (4 * b * 2 ^ s + k + 2 * 2 ^ s) = x (4 * b * 2 ^ s + k + 2 * 2 ^ s) + x (4 * b * 2 ^ s + k + 3 * 2 ^ s) * conj (W (2 * 2 ^ s) k) ∧
      joinBack s x (4 * b * 2 ^ s + k + 3 * 2 ^ s) = x (4 * b * 2 ^ s + k + 2 * 2 ^ s) - x (4 * b * 2 ^ s + k + 3 * 2 ^ s) * conj (W (2 * 2 ^ s) k) := by
    intro b k hk
    have e0 := seen_small (b := b) (e := 0) hk
    have e1 := seen_small (b := b) (e := 1) hk
    have e2 := seen_small (b := b) (e := 2) hk
    have e3 := seen_small (b := b) (e := 3) hk
    rw [show (4 * b + 0) * 2 ^ s + k = 4 * b * 2 ^ s + k by ring] at e0
    rw [show (4 * b + 1) * 2 ^ s + k = 4 * b * 2 ^ s + k + 2 ^ s by ring] at e1
    rw [show (4 * b + 2) * 2 ^ s + k = 4 * b * 2 ^ s + k + 2 * 2 ^ s by ring] at e2
    rw [show (4 * b + 3) * 2 ^ s + k = 4 * b * 2 ^ s + k + 3 * 2 ^ s by ring] at e3
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [joinBack, e0.1, ite_eq_left (by norm_num), e0.2, p2]
    · rw [joinBack, e1.1, ite_eq_right (by norm_num), e1.2, p2, Nat.add_sub_cancel]
    · rw [joinBack, e2.1, ite_eq_left (by norm_num), e2.2, p2, show 4 * b * 2 ^ s + k + 2 * 2 ^ s + 2 ^ s = 4 * b * 2 ^ s + k + 3 * 2 ^ s by ring]
    · rw [joinBack, e3.1, ite_eq_right (by norm_num), e3.2, p2, show 4 * b * 2 ^ s + k + 3 * 2 ^ s = 4 * b * 2 ^ s + k + 2 * 2 ^ s + 2 ^ s by ring, Nat.add_sub_cancel]
  funext i
  obtain ⟨b, k, e, hk, he, hi, h1, h2, h3⟩ := four_place (s := s) i
  obtain ⟨c0, c1, c2, c3⟩ := small b k hk
  obtain ⟨t1, t2⟩ := seen_large (b := b) hk he
  simp only [fourUp]
  rw [h2, h3, h1, show 4 * 2 ^ s = 2 * (2 * 2 ^ s) by ring, joinBack, hi, t1, t2, p4, p2]
  interval_cases e
  · rw [ite_eq_left rfl, ite_eq_left (by norm_num), show (4 * b + 0) * 2 ^ s + k = 4 * b * 2 ^ s + k by ring, c0, c2, w2, w3, show 0 % 2 * 2 ^ s + k = k by simp]
    ring
  · rw [ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_left (by norm_num), show (4 * b + 1) * 2 ^ s + k = 4 * b * 2 ^ s + k + 2 ^ s by ring,
      show 4 * b * 2 ^ s + k + 2 ^ s + 2 * 2 ^ s = 4 * b * 2 ^ s + k + 3 * 2 ^ s by ring, c1, c3, w2, w3, show 1 % 2 * 2 ^ s + k = 2 ^ s + k by simp, wq]
    ring
  · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num), show (4 * b + 2) * 2 ^ s + k = 4 * b * 2 ^ s + k + 2 * 2 ^ s by ring,
      Nat.add_sub_cancel, c0, c2, w2, w3, show 2 % 2 * 2 ^ s + k = k by simp]
    ring
  · rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
      show (4 * b + 3) * 2 ^ s + k = 4 * b * 2 ^ s + k + 2 ^ s + 2 * 2 ^ s by ring, Nat.add_sub_cancel, c1,
      show 4 * b * 2 ^ s + k + 2 ^ s + 2 * 2 ^ s = 4 * b * 2 ^ s + k + 3 * 2 ^ s by ring, c3, w2, w3, show 3 % 2 * 2 ^ s + k = 2 ^ s + k by simp, wq]
    ring

/-- `forwardRows` on `2^p` numbers: two stages at a time from the top, and a single one at the end where `p` is odd. -/
noncomputable def forwardRows : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, x => x
  | 1, x => cut 0 x
  | p + 2, x => forwardRows p (fourDown p x)

/-- `inverseRows`: the same from the bottom. -/
noncomputable def inverseRows : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, x => x
  | 1, x => joinBack 0 x
  | p + 2, x => fourUp p (inverseRows p x)

theorem forwardRows_eq : ∀ (p : ℕ) (x : ℕ → ℂ), forwardRows p x = down p x
  | 0, _ => rfl
  | 1, _ => rfl
  | p + 2, x => by rw [forwardRows, forwardRows_eq p, fourDown_eq]; rfl

theorem inverseRows_eq : ∀ (p : ℕ) (x : ℕ → ℂ), inverseRows p x = up p x
  | 0, _ => rfl
  | 1, _ => rfl
  | p + 2, x => by rw [inverseRows, inverseRows_eq p, fourUp_eq]; rfl

end four

/-! ### Any length -/

/-- **A product of transforms is the transform of a convolution** that runs round. -/
theorem convolve {M : ℕ} (a b : Fin M → ℂ) (k : Fin M) :
    idft (fun m => dft a m * dft b m) k = ∑ j : Fin M, a j * b ⟨((k : ℕ) + (M - j)) % M, Nat.mod_lt _ k.pos⟩ := by
  have hM : M ≠ 0 := k.pos.ne'
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have e : ∀ m : Fin M, dft a m * dft b m * exp (2 * π * I * (k : ℕ) * (m : ℕ) / M)
      = ∑ j : Fin M, ∑ l : Fin M, a j * b l * exp (2 * π * I * (m : ℕ) * (((k : ℕ) : ℤ) - (j : ℕ) - (l : ℕ) : ℤ) / M) := fun m => by
    rw [dft, dft, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show a j * exp (-(2 * π * I * (j : ℕ) * (m : ℕ) / M)) * (b l * exp (-(2 * π * I * (l : ℕ) * (m : ℕ) / M))) * exp (2 * π * I * (k : ℕ) * (m : ℕ) / M)
      = a j * b l * (exp (-(2 * π * I * (j : ℕ) * (m : ℕ) / M)) * exp (-(2 * π * I * (l : ℕ) * (m : ℕ) / M)) * exp (2 * π * I * (k : ℕ) * (m : ℕ) / M)) by ring,
      ← exp_add, ← exp_add]
    congr 2; push_cast; ring
  rw [idft, Finset.sum_congr rfl fun m _ => e m, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have one : ∀ l : Fin M, ∑ m : Fin M, a j * b l * exp (2 * π * I * (m : ℕ) * (((k : ℕ) : ℤ) - (j : ℕ) - (l : ℕ) : ℤ) / M)
      = if l = ⟨((k : ℕ) + (M - j)) % M, Nat.mod_lt _ k.pos⟩ then a j * b l * M else 0 := fun l => by
    rw [← Finset.mul_sum, sum_roots hM]
    have hj := j.2; have hl := l.2; have hk := k.2
    have : ((M : ℤ) ∣ ((k : ℕ) : ℤ) - (j : ℕ) - (l : ℕ)) ↔ l = ⟨((k : ℕ) + (M - j)) % M, Nat.mod_lt _ k.pos⟩ := by
      rw [Fin.ext_iff]
      simp only
      rw [show ((k : ℕ) : ℤ) - (j : ℕ) - (l : ℕ) = (((k : ℕ) + (M - j) : ℕ) : ℤ) - ((l : ℕ) : ℤ) - M by push_cast [Nat.cast_sub hj.le]; ring,
        dvd_sub_self_right, ← Int.modEq_iff_dvd, Int.natCast_modEq_iff, Nat.ModEq, Nat.mod_eq_of_lt hl]
    simp only [this]
    split_ifs <;> simp
  simp only [one]
  rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
  field_simp

/-- The chirp `e^{-iπk²/n}`, with `k²` reduced as in the code. -/
noncomputable def chirp (n k : ℕ) : ℂ := exp (-(π * I * ((k * k % (2 * n) : ℕ) : ℂ) / n))

/-- Reducing `k²` changes nothing. -/
lemma chirp_eq {n : ℕ} (hn : n ≠ 0) (k : ℕ) : chirp n k = exp (-(π * I * (k : ℂ) ^ 2 / n)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [chirp, exp_eq_exp_iff_exists_int]
  refine ⟨((k * k / (2 * n) : ℕ) : ℤ), ?_⟩
  have h := Nat.div_add_mod (k * k) (2 * n)
  have h' : (2 * n : ℂ) * ((k * k / (2 * n) : ℕ) : ℂ) + ((k * k % (2 * n) : ℕ) : ℂ) = (k : ℂ) ^ 2 := by
    rw [sq]; exact_mod_cast h
  rw [← h', Int.cast_natCast]
  generalize k * k / (2 * n) = d
  generalize k * k % (2 * n) = e
  field_simp; ring

/-- Bluestein's transform of `n` numbers, by way of one of the length `M`. -/
noncomputable def bluestein (n M : ℕ) (x : ℕ → ℂ) (m : ℕ) : ℂ :=
  let a : Fin M → ℂ := fun k => if (k : ℕ) < n then x k * chirp n k else 0
  let b : Fin M → ℂ := fun k => if (k : ℕ) < n then conj (chirp n k) else if M - k < n then conj (chirp n (M - k)) else 0
  if h : m < M then idft (fun l => dft a l * dft b l) ⟨m, h⟩ * chirp n m else 0

/-- **Bluestein's way gives the sum**, for any length `n`, as long as `M` is at least `2n - 1`. -/
theorem bluestein_eq {n M : ℕ} (hM : 2 * n - 1 ≤ M) (x : ℕ → ℂ) (m : Fin n) : bluestein n M x m = dft (fun j : Fin n => x j) m := by
  have hm := m.2
  have hn : n ≠ 0 := m.pos.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hmM : (m : ℕ) < M := by omega
  simp only [bluestein]
  rw [dite_eq_left hmM, convolve, Finset.sum_mul, dft]
  simp only
  -- only the first `n` count
  let f : ℕ → ℂ := fun j => if j < n then x j * exp (-(2 * π * I * j * (m : ℕ) / n)) else 0
  have hf : ∑ j : Fin n, x j * exp (-(2 * π * I * (j : ℕ) * (m : ℕ) / n)) = ∑ j ∈ range M, f j := by
    rw [← Finset.sum_subset (Finset.range_mono (show n ≤ M by omega)) fun j _ hj => ite_eq_right (by simpa using hj), ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => (ite_eq_left j.2).symm
  rw [hf, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j : ℕ) < n
  swap
  · rw [ite_eq_right hj, zero_mul, zero_mul]; exact (ite_eq_right hj).symm
  rw [ite_eq_left hj]
  have hf : f j = x j * exp (-(2 * π * I * (j : ℕ) * (m : ℕ) / n)) := ite_eq_left hj
  rw [hf]
  -- the chirp at the distance of the two, whichever comes first
  have cc : ∀ k : ℕ, conj (chirp n k) = exp (π * I * (k : ℂ) ^ 2 / n) := fun k => by
    rw [chirp_eq hn, ← exp_conj]; congr 1
    simp only [map_neg, map_div₀, map_mul, map_pow, conj_I, conj_ofReal, map_natCast]; ring
  have mid : (if ((m : ℕ) + (M - j)) % M < n then conj (chirp n (((m : ℕ) + (M - j)) % M)) else
      if M - ((m : ℕ) + (M - j)) % M < n then conj (chirp n (M - ((m : ℕ) + (M - j)) % M)) else 0) = exp (π * I * (((m : ℕ) : ℂ) - (j : ℕ)) ^ 2 / n) := by
    have hjM := j.2
    rcases le_or_gt (j : ℕ) m with h | h
    · have e : ((m : ℕ) + (M - j)) % M = m - j := by rw [show (m : ℕ) + (M - j) = (m - j) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [e, ite_eq_left (by omega), cc, Nat.cast_sub h]
    · have e : ((m : ℕ) + (M - j)) % M = M - (j - m) := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [e, ite_eq_right (by omega), ite_eq_left (by omega), show M - (M - ((j : ℕ) - m)) = j - m by omega, cc, Nat.cast_sub h.le]
      congr 2; ring
  rw [mid, chirp_eq hn, chirp_eq hn, mul_assoc (x j), mul_assoc (x j), ← exp_add, ← exp_add]
  congr 2
  field_simp; ring

end QMKitChecks.Fft
