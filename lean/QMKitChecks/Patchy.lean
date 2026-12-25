/-
Looks that sometimes see nothing: `patchy` in `demos/zeno.js`.
-/
import QMKitChecks.Watching
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# An atom that is watched by a detector that misses

In a round there are `n` looks. All but the last see nothing with the chance `miss`, and after a look that saw nothing the atom goes on along its curve. The
lab does not try out all `2ⁿ⁻¹` patterns of looks that work and looks that fail. It has a sum over which look worked last. Here the patterns are written out.

* `patchy_eq` : what the lab's sum gives is the mean over all patterns, each with its chance, of the chance to be found in place at every look that works.
* `at_eq` : the same for the curve between two looks.
* `never_misses`, `always_misses` : without misses it is the chance of one stretch to the power `n`, and if all but the last miss, that of the whole round.
* `pattern_driven` : for the driven atom the chance of a pattern is what the pulses and the looks leave of its two amplitudes.
* `pattern_back` : for the driven atom `(1 + patchy)/2` with the cosine of the turn is the chance to find it in place at the last look, whatever the others said.
-/

namespace QMKitChecks.Patchy

open Finset Matrix Watching

variable {f h : ℕ → ℝ} {miss : ℝ}

/-- `since(n, h)` with the list `g` as it stands then: a sum over the look `j` that worked last, with a failure for each look after it. -/
def since (g : ℕ → ℝ) (miss : ℝ) (h : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, g j * miss ^ (n - 1 - j) * h (n - j)

/-- The list `g`: the chance that the `n`-th look works and has found the atom in place, like all that worked before it. `f k` is the chance to stay through
`k` stretches of time. -/
def worked (miss : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (1 - miss) * ∑ j : Fin (n + 1), worked miss f j * miss ^ (n - j) * f (n + 1 - j)
decreasing_by exact j.2

theorem worked_succ (miss : ℝ) (f : ℕ → ℝ) (n : ℕ) : worked miss f (n + 1) = (1 - miss) * since (worked miss f) miss f (n + 1) := by
  rw [worked, since, ← Fin.sum_univ_eq_sum_range (fun j => worked miss f j * miss ^ (n + 1 - 1 - j) * f (n + 1 - j))]
  simp

/-- `end` of `patchy(chance, n, miss)`, with `f k = chance(k / n)`. -/
def patchy (miss : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ := since (worked miss f) miss f n

/-- The chance to be found in place at every look that works, for one pattern: `true` for a look that works. `k` stretches have gone by since the last that
did, and the pattern ends with one more stretch, for which `h` counts. -/
def pattern (f h : ℕ → ℝ) : List Bool → ℕ → ℝ
  | [], k => h (k + 1)
  | true :: rest, k => f (k + 1) * pattern f h rest 0
  | false :: rest, k => pattern f h rest (k + 1)

/-- The chance of a pattern. -/
def odds (miss : ℝ) {m : ℕ} (w : Fin m → Bool) : ℝ := ∏ i, if w i then 1 - miss else miss

/-- The mean over all patterns of `m` looks. -/
def mean (miss : ℝ) (f h : ℕ → ℝ) (m k : ℕ) : ℝ := ∑ w : Fin m → Bool, odds miss w * pattern f h (List.ofFn w) k

theorem odds_sum (miss : ℝ) (m : ℕ) : ∑ w : Fin m → Bool, odds miss w = 1 := by
  simp only [odds]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then 1 - miss else miss)]
  simp

theorem mean_zero (k : ℕ) : mean miss f h 0 k = h (k + 1) := by simp [mean, odds, pattern]

theorem mean_succ (m k : ℕ) : mean miss f h (m + 1) k = (1 - miss) * f (k + 1) * mean miss f h m 0 + miss * mean miss f h m (k + 1) := by
  rw [mean, ← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.consEquiv, Equiv.coe_fn_mk, odds, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ, pattern, mean, mul_sum]
  congr 1 <;> refine sum_congr rfl fun w _ => ?_
  · simp only [ite_true]; ring
  · simp only [Bool.false_eq_true, ite_false]; ring

/-- The mean from the start, parted by the look among the first `i` that worked last. -/
theorem mean_parted (n i : ℕ) (hi : i ≤ n) :
    mean miss f h n 0 = ∑ j ∈ range (i + 1), worked miss f j * miss ^ (i - j) * mean miss f h (n - i) (i - j) := by
  induction i with
  | zero => simp [worked]
  | succ i ih =>
    rw [ih (by omega), sum_range_succ _ (i + 1), worked_succ, since, show n - i = n - (i + 1) + 1 by omega]
    simp only [mean_succ, Nat.sub_self, pow_zero, mul_one, mul_add, sum_add_distrib, mul_sum, sum_mul, Nat.add_sub_cancel]
    rw [add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) (sum_congr rfl fun j hj => ?_) <;>
      rw [show i + 1 - j = i - j + 1 by have := mem_range.mp hj; omega]
    · rw [pow_succ]; ring
    · ring

/-- **The curve between two looks**: `at(i, x)`, with `h k = chance((k − 1 + x)/n)`, is the mean over all patterns of the `i` looks so far of the chance to have been
found in place at those that worked and to be there still. -/
theorem at_eq (miss : ℝ) (f h : ℕ → ℝ) (i : ℕ) : since (worked miss f) miss h (i + 1) = mean miss f h i 0 := by
  rw [mean_parted i i le_rfl, since]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.sub_self, mean_zero, show i + 1 - 1 - j = i - j by omega, show i + 1 - j = i - j + 1 by have := mem_range.mp hj; omega]

/-- **`patchy` is the mean over all patterns of looks that work and looks that see nothing**, of the chance to be found in place at each that works. The last always
does. -/
theorem patchy_eq (miss : ℝ) (f : ℕ → ℝ) (n : ℕ) : patchy miss f (n + 1) = ∑ w : Fin n → Bool, odds miss w * pattern f f (List.ofFn w) 0 :=
  at_eq miss f f n

theorem never_misses (f : ℕ → ℝ) (n : ℕ) : patchy 0 f (n + 1) = f 1 ^ (n + 1) := by
  rw [patchy_eq, ← mean]
  induction n with
  | zero => simp [mean_zero]
  | succ n ih => rw [mean_succ, ih]; ring

theorem always_misses (f : ℕ → ℝ) (n : ℕ) : patchy 1 f (n + 1) = f (n + 1) := by
  have key (n k : ℕ) : mean 1 f f n k = f (k + n + 1) := by
    induction n generalizing k with
    | zero => rw [mean_zero]
    | succ n ih => rw [mean_succ, ih, ih, show k + 1 + n + 1 = k + (n + 1) + 1 by omega]; ring
  rw [patchy_eq, ← mean, key, zero_add]

/-! ### The driven atom -/

/-- A pattern on the two amplitudes: a stretch of the pulse before each look, which projects if it works. The last one does. -/
noncomputable def watch (θ : ℝ) : List Bool → (Fin 2 → ℂ) → Fin 2 → ℂ
  | [], ψ => found *ᵥ (pulse θ *ᵥ ψ)
  | true :: rest, ψ => watch θ rest (found *ᵥ (pulse θ *ᵥ ψ))
  | false :: rest, ψ => watch θ rest (pulse θ *ᵥ ψ)

/-- What `k` stretches of the pulse make of the first state, times a number. -/
noncomputable def turned (θ : ℝ) (k : ℕ) (z : ℂ) : Fin 2 → ℂ := ![z * Real.cos (k * θ / 2), z * (-Complex.I * Real.sin (k * θ / 2))]

theorem turned_succ (θ : ℝ) (k : ℕ) (z : ℂ) : pulse θ *ᵥ turned θ k z = turned θ (k + 1) z := by
  have hs : ((k + 1 : ℕ) : ℝ) * θ / 2 = k * θ / 2 + θ / 2 := by push_cast; ring
  ext i
  fin_cases i <;> simp only [pulse, turned, hs, Real.cos_add, Real.sin_add, mulVec, dotProduct, Fin.sum_univ_two, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul] <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination (z * (Real.sin (θ / 2) : ℂ) * (Real.sin (k * θ / 2) : ℂ)) * Complex.I_sq
  · ring

theorem turned_found (θ : ℝ) (k : ℕ) (z : ℂ) : found *ᵥ turned θ k z = turned θ 0 (z * Real.cos (k * θ / 2)) := by
  ext i; fin_cases i <;> simp [found, turned, mulVec, dotProduct, Fin.sum_univ_two]

/-- **For the driven atom the chance of a pattern is the weight that the pulses and the looks leave.** `f` is the lab's `cos²(πs/2)`, `θ` the turn in one stretch. -/
theorem pattern_driven (θ : ℝ) (w : List Bool) (k : ℕ) (z : ℂ) :
    ∑ i, ‖watch θ w (turned θ k z) i‖ ^ 2 = ‖z‖ ^ 2 * pattern (fun k => Real.cos (k * θ / 2) ^ 2) (fun k => Real.cos (k * θ / 2) ^ 2) w k := by
  induction w generalizing k z with
  | nil => rw [watch, turned_succ, turned_found]; simp [turned, pattern, Fin.sum_univ_two, mul_pow, -Complex.ofReal_cos, Complex.norm_real]
  | cons b w ih =>
    cases b
    · rw [watch, turned_succ, ih, pattern]
    · rw [watch, turned_succ, turned_found, ih, pattern, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]; ring

/-- A pattern on the density matrix when nobody keeps what the looks say. -/
noncomputable def unread (θ : ℝ) : List Bool → Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | [], ρ => looked (pulse θ * ρ * (pulse θ)ᴴ)
  | true :: rest, ρ => unread θ rest (looked (pulse θ * ρ * (pulse θ)ᴴ))
  | false :: rest, ρ => unread θ rest (pulse θ * ρ * (pulse θ)ᴴ)

/-- The state whose arrow of length `z` has turned from the first state for `k` stretches. -/
noncomputable def leaning (θ : ℝ) (k : ℕ) (z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((1 + z * Real.cos (k * θ)) / 2 : ℝ) : ℂ), Complex.I * ((z * Real.sin (k * θ) / 2 : ℝ) : ℂ);
    -Complex.I * ((z * Real.sin (k * θ) / 2 : ℝ) : ℂ), (((1 - z * Real.cos (k * θ)) / 2 : ℝ) : ℂ)]

theorem leaning_succ (θ : ℝ) (k : ℕ) (z : ℝ) : pulse θ * leaning θ k z * (pulse θ)ᴴ = leaning θ (k + 1) z := by
  have hk : ((k + 1 : ℕ) : ℝ) * θ = k * θ + (θ / 2 + θ / 2) := by push_cast; ring
  have h1 : (Real.sin (θ / 2) : ℂ) ^ 2 + (Real.cos (θ / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq (θ / 2)
  have hI := Complex.I_sq
  simp only [leaning, hk, Real.cos_add, Real.sin_add]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pulse, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    generalize (Real.sin (θ / 2) : ℂ) = s at * <;> generalize (Real.cos (θ / 2) : ℂ) = c at * <;>
    generalize (Real.sin (k * θ) : ℂ) = S at * <;> generalize (Real.cos (k * θ) : ℂ) = C at *
  · linear_combination (1 / 2) * h1 + (z * S * s * c - (1 - z * C) / 2 * s ^ 2) * hI
  · linear_combination (z * Complex.I * s ^ 2 * S / 2) * hI
  · linear_combination (-(z * Complex.I * s ^ 2 * S / 2)) * hI
  · linear_combination (1 / 2) * h1 + (-z * S * s * c - (1 + z * C) / 2 * s ^ 2) * hI

theorem leaning_looked (θ : ℝ) (k : ℕ) (z : ℝ) : looked (leaning θ k z) = leaning θ 0 (z * Real.cos (k * θ)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [looked, leaning]

/-- **The chance to find the driven atom in place at the last look, if nobody keeps what the others said**: `(1 + p)/2`, with `p` the same pattern of `cos` of the
turn. Its mean over the patterns is the lab's `back`. -/
theorem pattern_back (θ : ℝ) (w : List Bool) (k : ℕ) (z : ℝ) :
    unread θ w (leaning θ k z) 0 0 = (((1 + z * pattern (fun k => Real.cos (k * θ)) (fun k => Real.cos (k * θ)) w k) / 2 : ℝ) : ℂ) := by
  induction w generalizing k z with
  | nil => rw [unread, leaning_succ, leaning_looked]; simp [leaning, pattern]
  | cons b w ih =>
    cases b
    · rw [unread, leaning_succ, ih, pattern]
    · rw [unread, leaning_succ, leaning_looked, ih, pattern, mul_assoc]

/-- `back` is the mean over all patterns of that chance, since the patterns' chances add up to 1. -/
theorem back_eq (θ : ℝ) (n : ℕ) : (((1 + patchy miss (fun k => Real.cos (k * θ)) (n + 1)) / 2 : ℝ) : ℂ) =
    ∑ w : Fin n → Bool, (odds miss w : ℂ) * unread θ (List.ofFn w) !![1, 0; 0, 0] 0 0 := by
  have h0 : (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) = leaning θ 0 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [leaning]
  simp only [h0, pattern_back, one_mul, patchy_eq]
  rw [show (1 + ∑ w : Fin n → Bool, odds miss w * pattern (fun k => Real.cos (k * θ)) (fun k => Real.cos (k * θ)) (List.ofFn w) 0) / 2 =
    ∑ w : Fin n → Bool, odds miss w * ((1 + pattern (fun k => Real.cos (k * θ)) (fun k => Real.cos (k * θ)) (List.ofFn w) 0) / 2) by
      conv_lhs => rw [← odds_sum miss n, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun w _ => by ring]
  push_cast
  rfl

end QMKitChecks.Patchy
