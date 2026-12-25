/-
Counting photons with atoms: `yes`, `after`, `added`, `taken`, `leaked`, `worth` and `best` in `demos/number-states.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# How many photons are in the box

The lab keeps one chance for each number of photons below `S = 128`. Here they are a function `p` on the numbers, summed below `S`.

* `yes_right` : the comb is the chance of an atom that is in two states while each photon turns the phase between them by `2π/period`, read wrongly now and then.
* `after_mean` : the answers do not favour any number: weighed with their chances, what the two of them leave is what there was before.
* `worth_right` : **what the lab calls the worth of a question is what is known more after it on average**, in bits, and `worth_mem` : it lies between 0 and 1.
* `half_period` : half a period on yes and no change places and the worth stays, so `best` may stop there.
* `leaked_right`, `leaked_whole`, `leaked_mean`, `leaked_twice` : the sum with logarithms has every photon stay by itself with the chance `stay`. All chances still add
  up to 1, the mean goes down by that share, and two beats are one beat of both, so it does not matter how the time is cut.
* `taken_mean` : after one photon is taken the mean is `m − 1 + variance/m`: less by one for an exact number, the same for laser light, and more for a lamp's.
* `taken_added`, `added_taken` : first in and then out weighs each number by `(n + 1)²`, first out and then in by `n²`, which leaves no chance of an empty box.
-/

namespace QMKitChecks.Photons

open Finset Real

variable {S : ℕ} {p q : ℕ → ℝ}

/-- `scaled`. -/
noncomputable def scaled (S : ℕ) (p : ℕ → ℝ) (n : ℕ) : ℝ := p n / ∑ k ∈ range S, p k

/-- `meanOf`. -/
noncomputable def meanOf (S : ℕ) (p : ℕ → ℝ) : ℝ := ∑ n ∈ range S, n * p n

/-- `varianceOf`. -/
noncomputable def varianceOf (S : ℕ) (p : ℕ → ℝ) : ℝ := ∑ n ∈ range S, (n : ℝ) * n * p n - meanOf S p ^ 2

/-- `bitsOf`: what is not known, in bits. The lab leaves the numbers with chance 0 out, which here count 0. -/
noncomputable def bitsOf (S : ℕ) (p : ℕ → ℝ) : ℝ := ∑ n ∈ range S, negMulLog (p n) / log 2

/-- `yes`. -/
noncomputable def yes (period shift wrong : ℝ) (n : ℕ) : ℝ := wrong + (1 - 2 * wrong) * cos (π * (n - shift) / period) ^ 2

/-- `after`, for `q n` the chance of the answer that came with `n` photons. -/
noncomputable def after (S : ℕ) (p q : ℕ → ℝ) : ℕ → ℝ := scaled S fun n => p n * q n

/-- How likely an answer is. -/
noncomputable def chance (S : ℕ) (p q : ℕ → ℝ) : ℝ := ∑ n ∈ range S, p n * q n

/-- `bits`. -/
noncomputable def bits (x : ℝ) : ℝ := (negMulLog x + negMulLog (1 - x)) / log 2

/-- `worth`. -/
noncomputable def worth (S : ℕ) (p q : ℕ → ℝ) : ℝ := bits (chance S p q) - ∑ n ∈ range S, p n * bits (q n)

/-! ### The question -/

/-- **The comb is what the atom says**: it is in both its states alike while it crosses, each photon turns the phase between them by `2π/period`, and then it is asked
whether they are still alike, from the place `shift` on. A share `wrong` of all answers is read the other way. -/
theorem yes_right (period shift wrong : ℝ) (n : ℕ) : yes period shift wrong n =
    (1 - wrong) * ‖(1 + Complex.exp (Complex.I * (2 * π / period * (n - shift) : ℝ))) / 2‖ ^ 2 +
      wrong * ‖(1 - Complex.exp (Complex.I * (2 * π / period * (n - shift) : ℝ))) / 2‖ ^ 2 := by
  have h : 2 * π / period * (n - shift) = 2 * (π * (n - shift) / period) := by ring
  rw [h, yes, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.normSq_div, Complex.normSq_div]
  simp only [Complex.normSq_apply]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have h1 := sin_sq_add_cos_sq (2 * (π * (n - shift) / period))
  have h2 := cos_sq (π * (n - shift) / period)
  linear_combination (1 - 2 * wrong) * h2 - (1 / 4) * h1

theorem yes_mem {period shift wrong : ℝ} (h0 : 0 ≤ wrong) (h1 : wrong ≤ 1 / 2) (n : ℕ) : 0 ≤ yes period shift wrong n ∧ yes period shift wrong n ≤ 1 := by
  have := sq_nonneg (cos (π * (n - shift) / period)); have := cos_sq_le_one (π * (n - shift) / period)
  constructor <;> rw [yes] <;> nlinarith

/-- **Before it is known what the atom said, nothing has changed**: the two results, weighed with their chances, give back what there was. -/
theorem after_mean (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1) {n : ℕ} (hn : n < S) :
    chance S p q * after S p q n + chance S p (fun k => 1 - q k) * after S p (fun k => 1 - q k) n = p n := by
  have key (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) : chance S p r * after S p r n = p n * r n := by
    rw [after, scaled, ← chance]
    by_cases h : chance S p r = 0
    · have := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hp k) (hr k)).1 h n (mem_range.2 hn)
      rw [h, this]; simp
    · field_simp
  rw [key q fun n => (hq n).1, key _ fun n => sub_nonneg.2 (hq n).2]; ring

theorem chances_add (h : ∑ n ∈ range S, p n = 1) : chance S p (fun k => 1 - q k) = 1 - chance S p q := by
  simp only [chance, mul_sub, mul_one, sum_sub_distrib, h]

theorem after_bits (hp : ∀ n, 0 ≤ p n) (hq : ∀ n, 0 ≤ q n) :
    chance S p q * bitsOf S (after S p q) = (∑ n ∈ range S, negMulLog (p n * q n) - negMulLog (chance S p q)) / log 2 := by
  by_cases h : chance S p q = 0
  · have h0 : ∀ n ∈ range S, p n * q n = 0 := (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hp k) (hq k)).1 h
    rw [h, sum_eq_zero fun n hn => by rw [h0 n hn, negMulLog_zero]]; simp
  · have e (n : ℕ) : negMulLog (p n * q n) = after S p q n * negMulLog (chance S p q) + chance S p q * negMulLog (after S p q n) := by
      rw [← negMulLog_mul, after, scaled, ← chance, mul_div_cancel₀ _ h]
    have one : ∑ n ∈ range S, after S p q n = 1 := by
      have e (n : ℕ) : after S p q n = p n * q n * (chance S p q)⁻¹ := by rw [after, scaled, ← chance, div_eq_mul_inv]
      simp only [e]
      rw [← sum_mul, ← chance, mul_inv_cancel₀ h]
    simp only [e, sum_add_distrib, ← sum_mul, ← mul_sum, one, one_mul, add_sub_cancel_left, bitsOf, div_eq_mul_inv, mul_assoc]

/-- **The worth of a question is what is known more after its answer, on average**: the bits that are open before, less those that are open after each answer, weighed
with how likely the answers are. -/
theorem worth_right (hp : ∀ n, 0 ≤ p n) (h1 : ∑ n ∈ range S, p n = 1) (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1) :
    worth S p q = bitsOf S p - (chance S p q * bitsOf S (after S p q) + (1 - chance S p q) * bitsOf S (after S p fun k => 1 - q k)) := by
  have e : ∑ n ∈ range S, negMulLog (p n * q n) + ∑ n ∈ range S, negMulLog (p n * (1 - q n)) =
      ∑ n ∈ range S, negMulLog (p n) + ∑ n ∈ range S, p n * (negMulLog (q n) + negMulLog (1 - q n)) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun n _ => by rw [negMulLog_mul, negMulLog_mul]; ring
  have e2 : ∑ n ∈ range S, p n * bits (q n) = (∑ n ∈ range S, p n * (negMulLog (q n) + negMulLog (1 - q n))) / log 2 := by
    simp only [bits, div_eq_mul_inv, sum_mul, mul_assoc]
  have e3 : bitsOf S p = (∑ n ∈ range S, negMulLog (p n)) / log 2 := by simp only [bitsOf, div_eq_mul_inv, sum_mul]
  rw [after_bits hp fun n => (hq n).1, ← chances_add h1, after_bits hp fun n => sub_nonneg.2 (hq n).2, worth, e2, e3, bits, chances_add h1]
  linear_combination (1 / log 2) * e

/-- **An atom tells something between nothing and one bit.** -/
theorem worth_mem (hp : ∀ n, 0 ≤ p n) (h1 : ∑ n ∈ range S, p n = 1) (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1) : 0 ≤ worth S p q ∧ worth S p q ≤ 1 := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have jensen (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) : ∑ n ∈ range S, p n * negMulLog (r n) ≤ negMulLog (∑ n ∈ range S, p n * r n) := by
    simpa only [smul_eq_mul] using concaveOn_negMulLog.le_map_sum (fun n _ => hp n) h1 fun n _ => Set.mem_Ici.2 (hr n)
  have hc : 0 ≤ chance S p q ∧ chance S p q ≤ 1 :=
    ⟨sum_nonneg fun n _ => mul_nonneg (hp n) (hq n).1, h1 ▸ sum_le_sum fun n _ => mul_le_of_le_one_right (hp n) (hq n).2⟩
  have a := jensen q fun n => (hq n).1
  have b := jensen (fun n => 1 - q n) fun n => sub_nonneg.2 (hq n).2
  rw [show ∑ n ∈ range S, p n * q n = chance S p q from rfl] at a
  rw [show ∑ n ∈ range S, p n * (1 - q n) = 1 - chance S p q from chances_add h1] at b
  constructor
  · rw [worth, sub_nonneg]
    simp only [bits, div_eq_mul_inv, ← mul_assoc, ← sum_mul, mul_add, sum_add_distrib]
    exact mul_le_mul_of_nonneg_right (add_le_add a b) (inv_nonneg.2 hl.le)
  · have top : negMulLog (chance S p q) + negMulLog (1 - chance S p q) ≤ log 2 := by
      have h := concaveOn_negMulLog.2 (Set.mem_Ici.2 hc.1) (Set.mem_Ici.2 (sub_nonneg.2 hc.2)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at h
      rw [show 1 / 2 * chance S p q + 1 / 2 * (1 - chance S p q) = 1 / 2 by ring, show negMulLog (1 / 2 : ℝ) = 1 / 2 * log 2 by rw [negMulLog, one_div, log_inv]; ring] at h
      linarith
    have low : 0 ≤ ∑ n ∈ range S, p n * bits (q n) := sum_nonneg fun n _ => mul_nonneg (hp n)
      (div_nonneg (add_nonneg (negMulLog_nonneg (hq n).1 (hq n).2) (negMulLog_nonneg (sub_nonneg.2 (hq n).2) (by linarith [(hq n).1]))) hl.le)
    have : bits (chance S p q) ≤ 1 := by rw [bits, div_le_one hl]; exact top
    rw [worth]; linarith

/-- **Half a period on, yes and no change places**, and a question is worth as much. -/
theorem half_period {period : ℝ} (h : period ≠ 0) (shift wrong : ℝ) (h1 : ∑ n ∈ range S, p n = 1) :
    (∀ n, yes period (shift + period / 2) wrong n = 1 - yes period shift wrong n) ∧
      worth S p (yes period (shift + period / 2) wrong) = worth S p (yes period shift wrong) := by
  have e (n : ℕ) : yes period (shift + period / 2) wrong n = 1 - yes period shift wrong n := by
    have : π * (n - (shift + period / 2)) / period = π * (n - shift) / period - π / 2 := by field_simp; ring
    rw [yes, yes, this, cos_sub_pi_div_two, sin_sq]; ring
  refine ⟨e, ?_⟩
  have e' : yes period (shift + period / 2) wrong = fun n => 1 - yes period shift wrong n := funext e
  rw [worth, worth, e', chances_add h1]
  simp only [bits, sub_sub_cancel, add_comm]

/-! ### Leaks -/

/-- `LOGS`: the logarithms of the factorials. -/
noncomputable def logs : ℕ → ℝ
  | 0 => 0
  | n + 1 => logs n + log (n + 1)

/-- `leaked`, without its rule to leave out what is below `10⁻¹⁸`. -/
noncomputable def leaked (S : ℕ) (p : ℕ → ℝ) (stay : ℝ) (m : ℕ) : ℝ :=
  ∑ n ∈ range S, if m ≤ n then p n * exp (logs n - logs m - logs (n - m) + m * log stay + (n - m : ℕ) * log (1 - stay)) else 0

theorem logs_eq (n : ℕ) : logs n = log n.factorial := by
  induction n with
  | zero => simp [logs]
  | succ n ih =>
    rw [logs, ih, Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity)]; push_cast; ring

/-- **The sum with logarithms counts the ways in which `m` of `n` photons stay**, each with the chance `stay`. -/
theorem leaked_right (p : ℕ → ℝ) {stay : ℝ} (h0 : 0 < stay) (h1 : stay < 1) (m : ℕ) :
    leaked S p stay m = ∑ n ∈ range S, p n * (n.choose m * stay ^ m * (1 - stay) ^ (n - m)) := by
  refine sum_congr rfl fun n _ => ?_
  split_ifs with h
  · have hc : (n.choose m : ℝ) = n.factorial / (m.factorial * (n - m).factorial) := by rw [Nat.cast_choose ℝ h]
    have hp : (0 : ℝ) < n.factorial ∧ (0 : ℝ) < m.factorial ∧ (0 : ℝ) < (n - m).factorial := by refine ⟨?_, ?_, ?_⟩ <;> positivity
    rw [exp_add, exp_add, exp_sub, exp_sub, logs_eq, logs_eq, logs_eq, exp_log hp.1, exp_log hp.2.1, exp_log hp.2.2, exp_nat_mul, exp_nat_mul, exp_log h0,
      exp_log (sub_pos.2 h1), hc, div_div]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- What `leaked` stands for, for any `stay`. -/
noncomputable def thinned (S : ℕ) (p : ℕ → ℝ) (stay : ℝ) (m : ℕ) : ℝ := ∑ n ∈ range S, p n * (n.choose m * stay ^ m * (1 - stay) ^ (n - m))

theorem binomial_whole (stay : ℝ) {n : ℕ} (hn : n < S) : ∑ m ∈ range S, (n.choose m : ℝ) * stay ^ m * (1 - stay) ^ (n - m) = 1 := by
  have h := add_pow stay (1 - stay) n
  rw [add_sub_cancel, one_pow] at h
  refine (sum_subset (range_subset_range.2 hn) fun m _ hm => ?_).symm.trans ((sum_congr rfl fun m _ => by ring).trans h.symm)
  rw [Nat.choose_eq_zero_of_lt (by simpa using hm)]; simp

/-- **No chance is lost** when photons leak out. -/
theorem leaked_whole (p : ℕ → ℝ) (stay : ℝ) : ∑ m ∈ range S, thinned S p stay m = ∑ n ∈ range S, p n := by
  simp only [thinned]
  rw [sum_comm]
  exact sum_congr rfl fun n hn => by rw [← mul_sum, binomial_whole stay (mem_range.1 hn), mul_one]

/-- **The mean number goes down by the share that leaves.** -/
theorem leaked_mean (p : ℕ → ℝ) (stay : ℝ) : meanOf S (thinned S p stay) = stay * meanOf S p := by
  simp only [meanOf, thinned, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hn := mem_range.1 hn
  cases n with
  | zero => exact (sum_eq_zero fun m _ => by cases m <;> simp).trans (by simp)
  | succ n =>
    obtain ⟨S, rfl⟩ : ∃ T, S = T + 1 := ⟨S - 1, by omega⟩
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have e (m : ℕ) : ((m + 1 : ℕ) : ℝ) * (p (n + 1) * (((n + 1).choose (m + 1) : ℕ) * stay ^ (m + 1) * (1 - stay) ^ (n + 1 - (m + 1)))) =
        p (n + 1) * (n + 1) * stay * ((n.choose m : ℝ) * stay ^ m * (1 - stay) ^ (n - m)) := by
      have h : ((n + 1).choose (m + 1) : ℝ) * (m + 1) = (n + 1) * n.choose m := by exact_mod_cast (Nat.add_one_mul_choose_eq n m).symm
      rw [Nat.add_sub_add_right, pow_succ]; push_cast
      linear_combination p (n + 1) * stay ^ m * stay * (1 - stay) ^ (n - m) * h
    rw [sum_congr rfl fun m _ => e m, ← mul_sum, binomial_whole stay (by omega)]
    push_cast; ring

/-- **Two leaks one after the other are one of both**: how the time is cut into beats changes nothing. -/
theorem leaked_twice (p : ℕ → ℝ) (s t : ℝ) (m : ℕ) : thinned S (thinned S p s) t m = thinned S p (s * t) m := by
  simp only [thinned, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  have hn := mem_range.1 hn
  have e : ∑ k ∈ range S, (n.choose k : ℝ) * s ^ k * (1 - s) ^ (n - k) * ((k.choose m : ℝ) * t ^ m * (1 - t) ^ (k - m)) =
      (n.choose m : ℝ) * (s * t) ^ m * (1 - s * t) ^ (n - m) := by
    by_cases h : n < m
    · rw [Nat.choose_eq_zero_of_lt h]
      simp only [Nat.cast_zero, zero_mul]
      refine sum_eq_zero fun k _ => ?_
      rcases lt_or_ge n k with hk | hk
      · rw [Nat.choose_eq_zero_of_lt hk]; simp
      · rw [Nat.choose_eq_zero_of_lt (show k < m by omega)]; simp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
      rw [← sum_subset (range_subset_range.2 hn) fun k _ hk => by rw [Nat.choose_eq_zero_of_lt (by simpa using hk)]; simp,
        show (m + d).succ = m + (d + 1) by omega, sum_range_add, sum_eq_zero fun k hk => by rw [Nat.choose_eq_zero_of_lt (mem_range.1 hk)]; simp, zero_add,
        show 1 - s * t = s * (1 - t) + (1 - s) by ring, Nat.add_sub_cancel_left, add_pow, mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk : k ≤ d := by simpa [Nat.lt_succ_iff] using hk
      have hc : ((m + d).choose (m + k) : ℝ) * (m + k).choose m = (m + d).choose m * d.choose k := by
        have := Nat.choose_mul (n := m + d) (k := m + k) (s := m) (by omega)
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
        exact_mod_cast this
      rw [show m + d - (m + k) = d - k by omega, Nat.add_sub_cancel_left, mul_pow, mul_pow, pow_add]
      linear_combination s ^ m * s ^ k * (1 - s) ^ (d - k) * t ^ m * (1 - t) ^ k * hc
  rw [← e, mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-! ### One photon in, one photon out -/

/-- `added`, up to its scale: `a†` on the light. -/
def more (p : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else n * p (n - 1)

/-- `taken`, up to its scale: `a` on the light. -/
noncomputable def fewer (S : ℕ) (p : ℕ → ℝ) (n : ℕ) : ℝ := if n + 1 < S then (n + 1) * p (n + 1) else 0

theorem fewer_sum (S : ℕ) (p g : ℕ → ℝ) : ∑ n ∈ range S, g n * fewer S p n = ∑ n ∈ range S, n * g (n - 1) * p n := by
  cases S with
  | zero => simp
  | succ S =>
    rw [sum_range_succ, sum_range_succ']
    simp only [fewer, lt_self_iff_false, ite_false, mul_zero, add_zero, Nat.cast_zero, zero_mul, Nat.add_sub_cancel]
    exact sum_congr rfl fun n hn => by rw [ite_eq_left (by have := mem_range.1 hn; omega)]; push_cast; ring

/-- **The mean number after one photon was taken is `m − 1 + variance/m`.** It is one less only for an exact number. -/
theorem taken_mean (hm : meanOf S p ≠ 0) :
    meanOf S (scaled S (fewer S p)) = meanOf S p - 1 + varianceOf S p / meanOf S p := by
  have hs : ∑ n ∈ range S, fewer S p n = meanOf S p := by
    have := fewer_sum S p fun _ => 1
    simpa [meanOf] using this
  have hn : ∑ n ∈ range S, (n : ℝ) * fewer S p n = ∑ n ∈ range S, (n : ℝ) * n * p n - meanOf S p := by
    rw [fewer_sum, meanOf, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    cases n <;> simp; ring
  have : meanOf S (scaled S (fewer S p)) = (∑ n ∈ range S, (n : ℝ) * fewer S p n) / meanOf S p := by
    simp only [meanOf, scaled] at hs ⊢
    rw [hs, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun n _ => by ring
  rw [this, hn, varianceOf]
  field_simp; ring

/-- **First one in and then one out**: each number is weighed by `(n + 1)²`, as long as the box has room. -/
theorem taken_added (p : ℕ → ℝ) (n : ℕ) (hn : n + 1 < S) : fewer S (more p) n = ((n : ℝ) + 1) ^ 2 * p n := by
  rw [fewer, ite_eq_left hn, more, ite_eq_right (by omega), Nat.add_sub_cancel]; push_cast; ring

/-- **First one out and then one in**: each number is weighed by `n²`, so the box cannot be empty. -/
theorem added_taken (p : ℕ → ℝ) (n : ℕ) (hn : n < S) : more (fewer S p) n = (n : ℝ) ^ 2 * p n := by
  cases n with
  | zero => simp [more]
  | succ n => rw [more, ite_eq_right (by omega), Nat.add_sub_cancel, fewer, ite_eq_left hn]; push_cast; ring

end QMKitChecks.Photons
