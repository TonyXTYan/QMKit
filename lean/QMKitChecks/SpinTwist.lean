/-
# Squeezing a spin about one axis

`spin.twisted`, `spin.moments`, `spin.squeezing` and `spin.twist` in `python/qmkit/spin.py` and in `js/qmkit.js`: the state of `n` spins of one half that a
twist `e^{−i·angle·Jz²}` has squeezed, how the noise across its arrow is worked out from any state, and the closed forms for this one (Kitagawa and Ueda,
Physical Review A 47, 5138 (1993)).

* `sizes_sq`, `twisted_norm`, `all_along_x` : the weights that `twisted` grows are `C(n, k)/2ⁿ`, the state has norm 1, and without a twist all its spins point
  along x.
* `moments_eq` : for any state but 0, `moments` gives the means and the covariances of the matrices of `spin.matrices`.
* `spread_nonneg` : no variance is below 0.
* `along_bounds`, `along_tilt` : in a plane no direction is quieter or noisier than `(aa + bb)/2 ∓ hypot((aa − bb)/2, ab)`, and at the angle `tilt` the most
  is reached.
* `squeezing_eq` : so `squeezing` gives the least and the most of the variance over all directions across the arrow, for any state.
* `twisted_moments`, `twist_eq` : the moments of the twisted state for every `n` from 2 on and every angle, and from them `twist`: `mean`, `least` in its
  three ways, `most` and `tilt`.

`fisher` is in `Zener.lean`, but for the eigenvalue itself, which comes from LAPACK or from the script's own search. Not here: `wineland`, which is `least/mean²` in both, and rounding.
-/
import QMKitChecks.SpinTurn
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Nat.Choose.Sum

open Real Matrix Finset
open scoped ComplexConjugate

namespace QMKitChecks.Twist

/-! ### The state -/

/-- The recurrence for `size` in `spin.twisted`: from `2^(−n/2)`, times `√((n − k)/(k + 1))` at every step down. -/
noncomputable def sizes (n : ℕ) : ℕ → ℝ
  | 0 => 2 ^ (-(n : ℝ) / 2)
  | k + 1 => sizes n k * √((n - k) / (k + 1))

/-- `m` at the place `k`. -/
noncomputable def height (n k : ℕ) : ℝ := n / 2 - k

/-- `twisted(n, angle)`: `size · e^{−i·angle·m²}`. -/
noncomputable def twisted (n : ℕ) (χ : ℝ) (k : ℕ) : ℂ := sizes n k * Complex.exp (-Complex.I * χ * height n k * height n k)

/-- What `J₊` makes of the state `k + 1` places from the top, `_ladder(n)`. -/
noncomputable def ladder (n k : ℕ) : ℝ := √((k + 1) * (n - k))

theorem sizes_nonneg (n k : ℕ) : 0 ≤ sizes n k := by
  induction k with
  | zero => simp only [sizes]; positivity
  | succ k ih => simp only [sizes]; positivity

/-- **The weights are those of `n` coins**: `size² = C(n, k)/2ⁿ`. -/
theorem sizes_sq {n k : ℕ} (h : k ≤ n) : sizes n k ^ 2 = n.choose k / 2 ^ n := by
  induction k with
  | zero =>
    simp only [sizes]
    rw [← rpow_natCast, ← rpow_mul (by norm_num), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num), rpow_neg (by norm_num), rpow_natCast]; simp
  | succ k ih =>
    have hk : (0 : ℝ) ≤ n - k := sub_nonneg.2 (by exact_mod_cast (by omega : k ≤ n))
    have c : ((n.choose (k + 1) : ℕ) : ℝ) * (k + 1) = n.choose k * (n - k) := by
      have := Nat.choose_succ_right_eq n k
      rw [← Nat.cast_sub (by omega)]
      exact_mod_cast this
    simp only [sizes]
    rw [mul_pow, ih (by omega), sq_sqrt (by positivity)]
    field_simp
    linarith

theorem ladder_sq {n k : ℕ} (h : k ≤ n) : ladder n k ^ 2 = (k + 1) * (n - k) := by
  have : (0 : ℝ) ≤ n - k := sub_nonneg.2 (by exact_mod_cast h)
  exact sq_sqrt (by positivity)

/-- A step of the ladder between two weights: `√((k+1)(n−k))` times the ratio of the two is `n − k`. -/
theorem step_down {n k : ℕ} (h : k ≤ n) : sizes n (k + 1) * ladder n k = sizes n k * (n - k) := by
  have : (0 : ℝ) ≤ n - k := sub_nonneg.2 (by exact_mod_cast h)
  simp only [sizes, ladder]
  rw [mul_assoc, ← sqrt_mul (by positivity), show ((n : ℝ) - k) / (k + 1) * ((k + 1) * (n - k)) = (n - k) ^ 2 by field_simp, sqrt_sq this]

/-! ### Sums over coins -/

/-- `Σ k C(N, k) x^(N−k) y^k = N y (x + y)^(N−1)`. -/
theorem sum_mul_choose (N : ℕ) (x y : ℂ) :
    ∑ k ∈ range (N + 1 + 1), (k : ℂ) * ((N + 1).choose k * (x ^ (N + 1 - k) * y ^ k)) = (N + 1) * y * (x + y) ^ N := by
  rw [sum_range_succ', add_comm x y, add_pow, mul_sum]
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have h : (((N + 1).choose (k + 1) : ℕ) : ℂ) * (k + 1) = (N + 1) * N.choose k := by exact_mod_cast (Nat.add_one_mul_choose_eq N k).symm
  rw [Nat.add_sub_add_right, pow_succ y k]
  push_cast
  linear_combination (x ^ (N - k) * y ^ k * y) * h

theorem sum_choose (N : ℕ) (x y : ℂ) : ∑ k ∈ range (N + 1), (N.choose k : ℂ) * (x ^ (N - k) * y ^ k) = (x + y) ^ N := by
  rw [add_comm x y, add_pow]
  exact sum_congr rfl fun k _ => by ring

/-- One coin is a step down: `(n − k) C(n, k) = n C(n − 1, k)`. -/
theorem choose_less (N k : ℕ) (h : k ≤ N + 1) : ((N + 1).choose k : ℝ) * ((N + 1 : ℕ) - k) = (N + 1 : ℕ) * N.choose k := by
  have := Nat.choose_mul_succ_eq N k
  have e : (((N + 1 : ℕ) : ℝ) - k) = ((N + 1 - k : ℕ) : ℝ) := (Nat.cast_sub h).symm
  rw [e, mul_comm ((N + 1 : ℕ) : ℝ)]
  exact_mod_cast this.symm

/-! ### The sums that the moments need -/

/-- The two phases that every sum is made of. -/
theorem phases (χ : ℝ) : Complex.exp (χ * Complex.I) * Complex.exp (-(χ * Complex.I)) = 1
    ∧ Complex.exp (χ * Complex.I) + Complex.exp (-(χ * Complex.I)) = 2 * (cos χ : ℝ)
    ∧ Complex.exp (χ * Complex.I) - Complex.exp (-(χ * Complex.I)) = 2 * (sin χ : ℝ) * Complex.I := by
  refine ⟨by rw [← Complex.exp_add]; simp, ?_, ?_⟩
  · rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]; push_cast; simp; ring
  · rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I]; push_cast; simp; ring

theorem phase_pow (χ : ℝ) {N k : ℕ} (h : k ≤ N) :
    Complex.exp (χ * Complex.I) ^ (N - k) * Complex.exp (-(χ * Complex.I)) ^ k = Complex.exp (χ * (N - 2 * k) * Complex.I) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.cast_sub h]
  congr 1; ring

theorem conj_twisted (n : ℕ) (χ : ℝ) (k : ℕ) : conj (twisted n χ k) = sizes n k * Complex.exp (Complex.I * χ * height n k * height n k) := by
  rw [twisted, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  simp

/-- What `J₊` picks up between neighbours: `√((k+1)(n−k)) ψ*(k) ψ(k+1) = n C(n−1, k)/2ⁿ · e^{iχ(n−1−2k)}`. -/
theorem neighbours (N : ℕ) (χ : ℝ) {k : ℕ} (h : k ≤ N) : ladder (N + 1) k * conj (twisted (N + 1) χ k) * twisted (N + 1) χ (k + 1)
    = ((N + 1 : ℕ) / 2 ^ (N + 1) : ℝ) * (N.choose k * (Complex.exp (χ * Complex.I) ^ (N - k) * Complex.exp (-(χ * Complex.I)) ^ k)) := by
  have w : sizes (N + 1) k * (sizes (N + 1) (k + 1) * ladder (N + 1) k) = (N + 1 : ℕ) / 2 ^ (N + 1) * N.choose k := by
    rw [step_down (by omega)]
    have := sizes_sq (n := N + 1) (k := k) (by omega)
    have c := choose_less N k (by omega)
    calc _ = sizes (N + 1) k ^ 2 * ((N + 1 : ℕ) - k) := by ring
      _ = _ := by rw [this, div_mul_eq_mul_div, c]; ring
  have w' := congrArg (Complex.ofReal) w
  push_cast at w'
  rw [conj_twisted, twisted, phase_pow χ h]
  have e : Complex.exp (Complex.I * χ * height (N + 1) k * height (N + 1) k) * Complex.exp (-Complex.I * χ * height (N + 1) (k + 1) * height (N + 1) (k + 1))
      = Complex.exp (χ * (N - 2 * k) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [height]; push_cast; ring
  rw [← e]
  push_cast
  linear_combination (Complex.exp (Complex.I * χ * height (N + 1) k * height (N + 1) k)
    * Complex.exp (-Complex.I * χ * height (N + 1) (k + 1) * height (N + 1) (k + 1))) * w'

/-- And between places two apart: `n(n−1) C(n−2, k)/2ⁿ · e^{2iχ(n−2−2k)}`. -/
theorem two_apart (N : ℕ) (χ : ℝ) {k : ℕ} (h : k ≤ N) :
    ladder (N + 2) k * ladder (N + 2) (k + 1) * conj (twisted (N + 2) χ k) * twisted (N + 2) χ (k + 2)
    = ((N + 2 : ℕ) * (N + 1 : ℕ) / 2 ^ (N + 2) : ℝ) *
      (N.choose k * (Complex.exp ((2 * χ : ℝ) * Complex.I) ^ (N - k) * Complex.exp (-((2 * χ : ℝ) * Complex.I)) ^ k)) := by
  have w : sizes (N + 2) k * (ladder (N + 2) k * (sizes (N + 2) (k + 2) * ladder (N + 2) (k + 1))) = (N + 2 : ℕ) * (N + 1 : ℕ) / 2 ^ (N + 2) * N.choose k := by
    have := sizes_sq (n := N + 2) (k := k) (by omega)
    have c := choose_less (N + 1) k (by omega)
    have c' := choose_less N k (by omega)
    have s := step_down (n := N + 2) (k := k) (by omega)
    rw [step_down (k := k + 1) (by omega)]
    calc _ = sizes (N + 2) k * (sizes (N + 2) (k + 1) * ladder (N + 2) k) * ((N + 2 : ℕ) - (k + 1 : ℕ)) := by ring
      _ = sizes (N + 2) k ^ 2 * ((N + 1 + 1 : ℕ) - k) * ((N + 1 : ℕ) - k) := by rw [s]; push_cast; ring
      _ = _ := by
        rw [this, div_mul_eq_mul_div, c, div_mul_eq_mul_div, mul_assoc, c']; push_cast; ring
  have w' := congrArg (Complex.ofReal) w
  push_cast at w'
  rw [conj_twisted, twisted, phase_pow (2 * χ) h]
  have e : Complex.exp (Complex.I * χ * height (N + 2) k * height (N + 2) k) * Complex.exp (-Complex.I * χ * height (N + 2) (k + 2) * height (N + 2) (k + 2))
      = Complex.exp ((2 * χ : ℝ) * (N - 2 * k) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [height]; push_cast; ring
  rw [← e]
  push_cast
  linear_combination (Complex.exp (Complex.I * χ * height (N + 2) k * height (N + 2) k)
    * Complex.exp (-Complex.I * χ * height (N + 2) (k + 2) * height (N + 2) (k + 2))) * w'

/-- `⟨J₊⟩ = (n/2) cosⁿ⁻¹ χ`. -/
theorem sum_one (N : ℕ) (χ : ℝ) :
    ∑ k ∈ range (N + 1), ladder (N + 1) k * conj (twisted (N + 1) χ k) * twisted (N + 1) χ (k + 1) = (((N + 1 : ℕ) : ℝ) / 2 * cos χ ^ N : ℝ) := by
  rw [sum_congr rfl fun k hk => neighbours N χ (by rw [mem_range] at hk; omega), ← mul_sum, sum_choose, (phases χ).2.1, mul_pow, pow_succ]
  push_cast; field_simp

/-- `⟨J₊²⟩ = (n(n−1)/4) cosⁿ⁻² 2χ`. -/
theorem sum_two (N : ℕ) (χ : ℝ) :
    ∑ k ∈ range (N + 1), ladder (N + 2) k * ladder (N + 2) (k + 1) * conj (twisted (N + 2) χ k) * twisted (N + 2) χ (k + 2)
      = (((N + 2 : ℕ) : ℝ) * (N + 1 : ℕ) / 4 * cos (2 * χ) ^ N : ℝ) := by
  rw [sum_congr rfl fun k hk => two_apart N χ (by rw [mem_range] at hk; omega), ← mul_sum, sum_choose, (phases (2 * χ)).2.1, mul_pow, pow_add]
  push_cast; field_simp; norm_num; ring

/-- `Σ k C(N, k) z^(N−2k)`, with the phase `z`, in what `cos` and `sin` have. -/
theorem sum_height (N : ℕ) (χ : ℝ) :
    ∑ k ∈ range (N + 1 + 1), ((N + 1 : ℕ) / 2 - k : ℂ) * ((N + 1).choose k * (Complex.exp (χ * Complex.I) ^ (N + 1 - k) * Complex.exp (-(χ * Complex.I)) ^ k))
      = (N + 1) * 2 ^ N * (sin χ : ℝ) * (cos χ : ℝ) ^ N * Complex.I := by
  simp only [sub_mul]
  rw [sum_sub_distrib, sum_mul_choose, ← mul_sum, sum_choose]
  obtain ⟨_, hp, hm⟩ := phases χ
  have e : Complex.exp (-(χ * Complex.I)) = (cos χ : ℝ) - (sin χ : ℝ) * Complex.I := by linear_combination (1 / 2) * hp - (1 / 2) * hm
  rw [hp, e, pow_succ, mul_pow]
  push_cast; ring

/-- `Σ √((k+1)(n−k)) (m − ½) ψ*(k) ψ(k+1)`, with `m` that of the place `k`: `m` halfway between the two. -/
theorem sum_between (N : ℕ) (χ : ℝ) :
    ∑ k ∈ range (N + 1 + 1), (height (N + 2) k - 1 / 2 : ℂ) * (ladder (N + 2) k * conj (twisted (N + 2) χ k) * twisted (N + 2) χ (k + 1))
      = (((N + 2 : ℕ) : ℝ) * (N + 1 : ℕ) / 4 * sin χ * cos χ ^ N : ℝ) * Complex.I := by
  have h (k : ℕ) (hk : k ∈ range (N + 1 + 1)) : (height (N + 2) k - 1 / 2 : ℂ) * (ladder (N + 2) k * conj (twisted (N + 2) χ k) * twisted (N + 2) χ (k + 1))
      = ((N + 2 : ℕ) / 2 ^ (N + 2) : ℝ) * (((N + 1 : ℕ) / 2 - k : ℂ) * ((N + 1).choose k *
        (Complex.exp (χ * Complex.I) ^ (N + 1 - k) * Complex.exp (-(χ * Complex.I)) ^ k))) := by
    rw [neighbours (N + 1) χ (by rw [mem_range] at hk; omega)]
    simp only [height]; push_cast; ring
  rw [sum_congr rfl h, ← mul_sum, sum_height, pow_add]
  push_cast; field_simp; norm_num; ring

/-- The weights and the ladder, without a phase: `Σ (k+1)(n−k) |ψ(k)|² = n(n+1)/4`. -/
theorem norm_sq_twisted (n : ℕ) (χ : ℝ) (k : ℕ) : ‖twisted n χ k‖ ^ 2 = sizes n k ^ 2 := by
  have : -Complex.I * χ * height n k * height n k = ((-(χ * height n k * height n k) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [twisted, this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs, sq_abs]

/-- **The state is normalised.** -/
theorem twisted_norm (n : ℕ) (χ : ℝ) : ∑ k ∈ range (n + 1), ‖twisted n χ k‖ ^ 2 = 1 := by
  rw [sum_congr rfl fun k hk => (norm_sq_twisted n χ k).trans (sizes_sq (by rw [mem_range] at hk; omega))]
  simp only [div_eq_mul_inv]
  rw [← sum_mul]
  have : (∑ k ∈ range (n + 1), (n.choose k : ℝ)) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
  rw [this]; exact mul_inv_cancel₀ (by positivity)

/-- `Σ k C(N, k) = N 2^(N−1)`. -/
theorem sum_places (N : ℕ) : ∑ k ∈ range (N + 1 + 1), (k : ℝ) * (N + 1).choose k = (N + 1) * 2 ^ N := by
  have := sum_mul_choose N 1 1
  simp only [one_pow, mul_one] at this
  rw [show (1 : ℂ) + 1 = 2 by norm_num] at this
  exact_mod_cast this

/-- `Σ k (n − k) |ψ(k)|² = n(n−1)/4`. -/
theorem sum_spread (N : ℕ) (χ : ℝ) : ∑ k ∈ range (N + 2 + 1), (k : ℝ) * ((N + 2 : ℕ) - k) * ‖twisted (N + 2) χ k‖ ^ 2 = (N + 2 : ℕ) * (N + 1 : ℕ) / 4 := by
  rw [sum_range_succ, sub_self, mul_zero, zero_mul, add_zero]
  have h (k : ℕ) (hk : k ∈ range (N + 1 + 1)) : (k : ℝ) * ((N + 2 : ℕ) - k) * ‖twisted (N + 2) χ k‖ ^ 2
      = (N + 2 : ℕ) / 2 ^ (N + 2) * ((k : ℝ) * (N + 1).choose k) := by
    rw [mem_range] at hk
    rw [norm_sq_twisted, sizes_sq (by omega)]
    have := choose_less (N + 1) k (by omega)
    linear_combination ((k : ℝ) / 2 ^ (N + 2)) * this
  rw [sum_congr rfl h, ← mul_sum, sum_places, pow_add]
  push_cast; field_simp; norm_num

/-- `Σ k |ψ(k)|² = n/2`: the arrow has no part along z. -/
theorem sum_middle (N : ℕ) (χ : ℝ) : ∑ k ∈ range (N + 1 + 1), (k : ℝ) * ‖twisted (N + 1) χ k‖ ^ 2 = (N + 1 : ℕ) / 2 := by
  have h (k : ℕ) (hk : k ∈ range (N + 1 + 1)) : (k : ℝ) * ‖twisted (N + 1) χ k‖ ^ 2 = (1 / 2 ^ (N + 1)) * ((k : ℝ) * (N + 1).choose k) := by
    rw [mem_range] at hk
    rw [norm_sq_twisted, sizes_sq (by omega)]; ring
  rw [sum_congr rfl h, ← mul_sum, sum_places, pow_succ]
  push_cast; field_simp

/-! ### The moments, as the code takes them -/

/-- `psi / np.linalg.norm(psi)`, for the places 0 to `n`. -/
noncomputable def normed (n : ℕ) (ψ : ℕ → ℂ) (k : ℕ) : ℂ := ψ k / (√(∑ i ∈ range (n + 1), ‖ψ i‖ ^ 2) : ℝ)

/-- `up` in `spin.moments`: what `J₊` makes of the state. -/
noncomputable def upward (n : ℕ) (ψ : ℕ → ℂ) (k : ℕ) : ℂ := if k < n then ladder n k * ψ (k + 1) else 0

/-- `down` there: what `J₋` makes of it. -/
noncomputable def downward (n : ℕ) (ψ : ℕ → ℂ) (k : ℕ) : ℂ := if k = 0 then 0 else ladder n (k - 1) * ψ (k - 1)

/-- `turned`: the state after `Jx`, `Jy` and `Jz`. -/
noncomputable def turned (n : ℕ) (ψ : ℕ → ℂ) : Fin 3 → ℕ → ℂ :=
  ![fun k => (upward n ψ k + downward n ψ k) / 2, fun k => (upward n ψ k - downward n ψ k) / (2 * Complex.I), fun k => height n k * ψ k]

theorem turned_x (n : ℕ) (ψ : ℕ → ℂ) (k : ℕ) : turned n ψ 0 k = (upward n ψ k + downward n ψ k) / 2 := rfl

theorem turned_y (n : ℕ) (ψ : ℕ → ℂ) (k : ℕ) : turned n ψ 1 k = (upward n ψ k - downward n ψ k) / (2 * Complex.I) := rfl

theorem turned_z (n : ℕ) (ψ : ℕ → ℂ) (k : ℕ) : turned n ψ 2 k = height n k * ψ k := rfl

/-- `arrow`, before it is divided by `n/2`. -/
noncomputable def arrow (n : ℕ) (ψ : ℕ → ℂ) (i : Fin 3) : ℝ := (∑ k ∈ range (n + 1), turned n ψ i k * conj (ψ k)).re

/-- `rest`: what is left of `J ψ` across `ψ`. -/
noncomputable def rest (n : ℕ) (ψ : ℕ → ℂ) (i : Fin 3) (k : ℕ) : ℂ := turned n ψ i k - arrow n ψ i * ψ k

/-- `spread` in its first form, the products of what is left. -/
noncomputable def products (n : ℕ) (ψ : ℕ → ℂ) (i j : Fin 3) : ℝ := (∑ k ∈ range (n + 1), conj (rest n ψ i k) * rest n ψ j k).re

/-- `moments(state)["arrow"]`. -/
noncomputable def momentsArrow (n : ℕ) (ψ : ℕ → ℂ) (i : Fin 3) : ℝ := arrow n (normed n ψ) i / (n / 2)

/-- `moments(state)["spread"]`. -/
noncomputable def momentsSpread (n : ℕ) (ψ : ℕ → ℂ) (i j : Fin 3) : ℝ :=
  (products n (normed n ψ) i j + products n (normed n ψ) j i) / 2 / (n / 4)

/-- The three matrices of `spin.matrices`. -/
noncomputable def J (n : ℕ) : Fin 3 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ![Spin.Jx n, Spin.Jy n, Spin.Jz n]

/-- A state as a vector with `n + 1` places. -/
def vec (n : ℕ) (ψ : ℕ → ℂ) : Fin (n + 1) → ℂ := fun k => ψ k

theorem up_vec (n : ℕ) (ψ : ℕ → ℂ) (a : Fin (n + 1)) : (Spin.cplx (Spin.up n) *ᵥ vec n ψ) a = upward n ψ a / 2 := by
  have ha := a.2
  rw [mulVec, dotProduct, upward]
  split
  · rename_i h
    rw [sum_eq_single ⟨(a : ℕ) + 1, by omega⟩]
    · simp [Spin.up, vec, Spin.beside, ladder]; ring
    · intro c _ hc
      have : (c : ℕ) ≠ a + 1 := fun e => hc (Fin.ext e)
      simp [Spin.up, this]
    · simp
  · refine (sum_eq_zero fun c _ => ?_).trans (by simp)
    have : (c : ℕ) ≠ a + 1 := by omega
    simp [Spin.up, this]

theorem down_vec (n : ℕ) (ψ : ℕ → ℂ) (a : Fin (n + 1)) : (Spin.cplx (Spin.down n) *ᵥ vec n ψ) a = downward n ψ a / 2 := by
  rw [mulVec, dotProduct, downward]
  split
  · refine (sum_eq_zero fun c _ => ?_).trans (by simp)
    have : (a : ℕ) ≠ c + 1 := by omega
    simp [Spin.down, this]
  · have ha : (a : ℕ) - 1 < n + 1 := by omega
    rw [sum_eq_single ⟨(a : ℕ) - 1, ha⟩]
    · have : (a : ℕ) = a - 1 + 1 := by omega
      simp [Spin.down, ← this, vec, Spin.beside, ladder]; ring
    · intro c _ hc
      have : (a : ℕ) ≠ c + 1 := fun e => hc (Fin.ext (by simp [e]))
      simp [Spin.down, this]
    · simp

/-- **`turned` is what the matrices of `spin.matrices` make of the state.** -/
theorem turned_eq (n : ℕ) (ψ : ℕ → ℂ) (i : Fin 3) (a : Fin (n + 1)) : turned n ψ i a = (J n i *ᵥ vec n ψ) a := by
  fin_cases i
  · simp only [turned, J, Spin.Jx, Fin.zero_eta, cons_val_zero, Spin.cplx_add, add_mulVec, Pi.add_apply, up_vec, down_vec]; ring
  · simp only [turned, J, Spin.Jy, Fin.mk_one, cons_val_one, cons_val_zero, Spin.cplx_sub, smul_mulVec, sub_mulVec, Pi.smul_apply, Pi.sub_apply, up_vec, down_vec,
      smul_eq_mul]
    have : (1 : ℂ) / (2 * Complex.I) = -(Complex.I / 2) := by field_simp; simp
    rw [div_eq_mul_one_div, this]; ring
  · simp [turned, J, Spin.Jz, Spin.level, mulVec, dotProduct, diagonal_apply, vec, height, Finset.sum_ite_eq]

theorem J_hermitian (n : ℕ) (i : Fin 3) : (J n i).IsHermitian := by
  fin_cases i
  · exact (Spin.hermitian n).1
  · exact (Spin.hermitian n).2.1
  · exact (Spin.hermitian n).2.2

theorem sum_products (n : ℕ) (ψ : ℕ → ℂ) (i j : Fin 3) :
    ∑ k ∈ range (n + 1), conj (turned n ψ i k) * turned n ψ j k = star (vec n ψ) ⬝ᵥ (J n i * J n j) *ᵥ vec n ψ := by
  have h : star (vec n ψ) ⬝ᵥ (J n i * J n j) *ᵥ vec n ψ = star (J n i *ᵥ vec n ψ) ⬝ᵥ (J n j *ᵥ vec n ψ) := by
    rw [star_mulVec, (J_hermitian n i).eq, ← dotProduct_mulVec, mulVec_mulVec]
  rw [h, sum_range, dotProduct]
  exact sum_congr rfl fun k _ => by rw [turned_eq, turned_eq]; rfl

theorem sum_means (n : ℕ) (ψ : ℕ → ℂ) (i : Fin 3) :
    ∑ k ∈ range (n + 1), turned n ψ i k * conj (ψ k) = star (vec n ψ) ⬝ᵥ J n i *ᵥ vec n ψ := by
  rw [sum_range, dotProduct]
  exact sum_congr rfl fun k _ => by rw [turned_eq, mul_comm]; rfl

/-- The mean of a Hermitian matrix is a real number, so taking the real part of it loses nothing. -/
theorem means_real (n : ℕ) (ψ : ℕ → ℂ) (i : Fin 3) : ∑ k ∈ range (n + 1), turned n ψ i k * conj (ψ k) = arrow n ψ i := by
  apply Complex.ext
  · simp [arrow]
  · rw [Complex.ofReal_im, sum_means, ← Complex.conj_eq_iff_im]
    have : star (star (vec n ψ) ⬝ᵥ J n i *ᵥ vec n ψ) = star (vec n ψ) ⬝ᵥ J n i *ᵥ vec n ψ := by
      rw [← star_dotProduct, star_mulVec, (J_hermitian n i).eq, ← dotProduct_mulVec]
    exact this

/-- For a state of norm 1 the products of the rests are the products of `J ψ` less those of the means. -/
theorem products_eq (n : ℕ) (ψ : ℕ → ℂ) (h : ∑ k ∈ range (n + 1), ‖ψ k‖ ^ 2 = 1) (i j : Fin 3) :
    products n ψ i j = (∑ k ∈ range (n + 1), conj (turned n ψ i k) * turned n ψ j k).re - arrow n ψ i * arrow n ψ j := by
  have h1 : ∑ k ∈ range (n + 1), conj (ψ k) * ψ k = 1 := by
    have := congrArg Complex.ofReal h
    push_cast at this
    rw [← this]; exact sum_congr rfl fun k _ => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h2 := means_real n ψ j
  have h3 : ∑ k ∈ range (n + 1), conj (turned n ψ i k) * ψ k = arrow n ψ i := by
    have := congrArg conj (means_real n ψ i)
    rw [map_sum, Complex.conj_ofReal] at this
    rw [← this]; exact sum_congr rfl fun k _ => by simp
  have : ∑ k ∈ range (n + 1), conj (rest n ψ i k) * rest n ψ j k
      = ∑ k ∈ range (n + 1), conj (turned n ψ i k) * turned n ψ j k - arrow n ψ j * ∑ k ∈ range (n + 1), conj (turned n ψ i k) * ψ k
        - arrow n ψ i * ∑ k ∈ range (n + 1), turned n ψ j k * conj (ψ k) + arrow n ψ i * arrow n ψ j * ∑ k ∈ range (n + 1), conj (ψ k) * ψ k := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [rest, map_sub, map_mul, Complex.conj_ofReal]; ring
  rw [products, this, h1, h2, h3]
  simp; ring

theorem normed_norm (n : ℕ) (ψ : ℕ → ℂ) (h : ∑ k ∈ range (n + 1), ‖ψ k‖ ^ 2 ≠ 0) : ∑ k ∈ range (n + 1), ‖normed n ψ k‖ ^ 2 = 1 := by
  have h0 : 0 ≤ ∑ k ∈ range (n + 1), ‖ψ k‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  simp only [normed, norm_div, div_pow, Complex.norm_real, norm_eq_abs, sq_abs, sq_sqrt h0]
  simp only [div_eq_mul_inv]
  rw [← sum_mul]; exact mul_inv_cancel₀ h

theorem normed_self {n : ℕ} {ψ : ℕ → ℂ} (h : ∑ k ∈ range (n + 1), ‖ψ k‖ ^ 2 = 1) : normed n ψ = ψ := by
  funext k; simp [normed, h]

/-- **What `spin.moments` gives is what it promises, for every state but 0**: `⟨Ja⟩/j`, and the covariances `½⟨Ja Jb + Jb Ja⟩ − ⟨Ja⟩⟨Jb⟩` over `n/4`, in the
normalised state and with the matrices of `spin.matrices`. -/
theorem moments_eq (n : ℕ) (ψ : ℕ → ℂ) (h : ∑ k ∈ range (n + 1), ‖ψ k‖ ^ 2 ≠ 0) (i j : Fin 3) :
    let v := vec n (normed n ψ)
    momentsArrow n ψ i = (star v ⬝ᵥ J n i *ᵥ v).re / (n / 2) ∧
      momentsSpread n ψ i j = ((star v ⬝ᵥ (J n i * J n j + J n j * J n i) *ᵥ v).re / 2 - (star v ⬝ᵥ J n i *ᵥ v).re * (star v ⬝ᵥ J n j *ᵥ v).re) / (n / 4) := by
  intro v
  have hn := normed_norm n ψ h
  have e (i : Fin 3) : (star v ⬝ᵥ J n i *ᵥ v).re = arrow n (normed n ψ) i := by rw [arrow, sum_means]
  refine ⟨by rw [momentsArrow, e], ?_⟩
  rw [momentsSpread, products_eq n _ hn, products_eq n _ hn, sum_products, sum_products, e, e, add_mulVec, dotProduct_add, Complex.add_re]
  ring

/-- Variances are not negative: along any direction `d`, `Σ d(a) d(b) spread(a, b) ≥ 0`. -/
theorem spread_nonneg (n : ℕ) (ψ : ℕ → ℂ) (d : Fin 3 → ℝ) : 0 ≤ ∑ i, ∑ j, d i * momentsSpread n ψ i j * d j := by
  set φ := normed n ψ
  have h : ∑ i, ∑ j, d i * momentsSpread n ψ i j * d j = (∑ k ∈ range (n + 1), ‖∑ i, d i * rest n φ i k‖ ^ 2) / (n / 4) := by
    have e : (∑ k ∈ range (n + 1), ‖∑ i, d i * rest n φ i k‖ ^ 2) = ∑ i, ∑ j, d i * products n φ i j * d j := by
      simp only [products, Complex.re_sum, mul_sum, sum_mul, Fin.sum_univ_three, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.im_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [e]
    simp only [momentsSpread, Fin.sum_univ_three]; ring
  rw [h]; positivity

/-- Before the twist all the spins point along x: the state is its own under `Jx`, with the greatest value `n/2`. -/
theorem all_along_x {n k : ℕ} (h : k ≤ n) : turned n (twisted n 0) 0 k = n / 2 * twisted n 0 k := by
  have z (i : ℕ) : twisted n 0 i = sizes n i := by simp [twisted]
  have hu : upward n (twisted n 0) k = (sizes n k * (n - k) : ℝ) := by
    rw [upward, z, ← step_down h]
    split
    · push_cast; ring
    · obtain rfl : k = n := by omega
      simp [ladder]
  have hd : downward n (twisted n 0) k = (sizes n k * k : ℝ) := by
    rw [downward, z]
    split
    · rename_i h0; simp [h0]
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      have hi : (0 : ℝ) ≤ n - i := sub_nonneg.2 (by exact_mod_cast (by omega : i ≤ n))
      have : ladder n i = √((n - i) / (i + 1)) * (i + 1) := by
        rw [ladder, ← sqrt_sq (by positivity : (0 : ℝ) ≤ i + 1), ← sqrt_mul (by positivity), sqrt_sq (by positivity)]; congr 1; field_simp
      simp only [Nat.add_sub_cancel, sizes, this]; push_cast; ring
  rw [turned_x, hu, hd, z]; push_cast; ring

/-! ### The moments of a twisted state -/

section
variable (N : ℕ) (χ : ℝ)

/-- `⟨J⟩` of a twisted state points along x, with the length `(n/2) cosⁿ⁻¹ χ`. -/
theorem twisted_arrow : arrow (N + 2) (twisted (N + 2) χ) = ![((N + 2 : ℕ) : ℝ) / 2 * cos χ ^ (N + 1), 0, 0] := by
  set ψ := twisted (N + 2) χ with hψ
  have hu : ∑ k ∈ range (N + 2 + 1), upward (N + 2) ψ k * conj (ψ k) = (((N + 2 : ℕ) : ℝ) / 2 * cos χ ^ (N + 1) : ℝ) := by
    rw [sum_range_succ, ← sum_one (N + 1) χ]
    simp only [upward, lt_irrefl, ite_false, zero_mul, add_zero]
    exact sum_congr rfl fun k hk => by rw [ite_eq_left (mem_range.1 hk)]; ring
  have hd : ∑ k ∈ range (N + 2 + 1), downward (N + 2) ψ k * conj (ψ k) = (((N + 2 : ℕ) : ℝ) / 2 * cos χ ^ (N + 1) : ℝ) := by
    rw [sum_range_succ', ← Complex.conj_ofReal, ← sum_one (N + 1) χ, map_sum]
    simp only [downward, ite_true, zero_mul, add_zero]
    exact sum_congr rfl fun k _ => by simp [← hψ]
  funext i
  fin_cases i
  · have : ∑ k ∈ range (N + 2 + 1), turned (N + 2) ψ 0 k * conj (ψ k) = (((N + 2 : ℕ) : ℝ) / 2 * cos χ ^ (N + 1) : ℝ) := by
      calc _ = (∑ k ∈ range (N + 2 + 1), upward (N + 2) ψ k * conj (ψ k) + ∑ k ∈ range (N + 2 + 1), downward (N + 2) ψ k * conj (ψ k)) / 2 := by
            rw [← sum_add_distrib, div_eq_mul_inv, sum_mul]; exact sum_congr rfl fun k _ => by rw [turned_x]; ring
        _ = _ := by rw [hu, hd]; ring
    simp only [arrow, Fin.zero_eta]; rw [this, Complex.ofReal_re]; rfl
  · have : ∑ k ∈ range (N + 2 + 1), turned (N + 2) ψ 1 k * conj (ψ k) = 0 := by
      calc _ = (∑ k ∈ range (N + 2 + 1), upward (N + 2) ψ k * conj (ψ k) - ∑ k ∈ range (N + 2 + 1), downward (N + 2) ψ k * conj (ψ k)) / (2 * Complex.I) := by
            rw [← sum_sub_distrib, div_eq_mul_inv, sum_mul]; exact sum_congr rfl fun k _ => by rw [turned_y]; ring
        _ = _ := by rw [hu, hd]; simp
    simp only [arrow, Fin.mk_one]; rw [this]; rfl
  · have : ∑ k ∈ range (N + 2 + 1), turned (N + 2) ψ 2 k * conj (ψ k) = ((∑ k ∈ range (N + 2 + 1), height (N + 2) k * ‖ψ k‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact sum_congr rfl fun k _ => by
        rw [turned_z, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have h0 : ∑ k ∈ range (N + 2 + 1), height (N + 2) k * ‖ψ k‖ ^ 2 = 0 := by
      simp only [height, sub_mul]
      rw [sum_sub_distrib, ← mul_sum, twisted_norm, sum_middle]; ring
    simp only [arrow, Fin.reduceFinMk]; rw [this, h0]; rfl

/-- `⟨Jz²⟩ = n/4`, which the twist leaves as it was. -/
theorem raw_zz : (∑ k ∈ range (N + 2 + 1), conj (turned (N + 2) (twisted (N + 2) χ) 2 k) * turned (N + 2) (twisted (N + 2) χ) 2 k).re = (N + 2 : ℕ) / 4 := by
  rw [Complex.re_sum]
  have h (k : ℕ) (_ : k ∈ range (N + 2 + 1)) : (conj (turned (N + 2) (twisted (N + 2) χ) 2 k) * turned (N + 2) (twisted (N + 2) χ) 2 k).re
      = ((N + 2 : ℕ) : ℝ) ^ 2 / 4 * ‖twisted (N + 2) χ k‖ ^ 2 - (k : ℝ) * ((N + 2 : ℕ) - k) * ‖twisted (N + 2) χ k‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [turned_z, norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, height]; ring
  rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, twisted_norm, sum_spread]
  push_cast; ring

/-- `⟨Jy²⟩ = (n/4)(1 + (n−1)(1 − cosⁿ⁻² 2χ)/2)`. -/
theorem raw_yy : (∑ k ∈ range (N + 2 + 1), conj (turned (N + 2) (twisted (N + 2) χ) 1 k) * turned (N + 2) (twisted (N + 2) χ) 1 k).re
    = (N + 2 : ℕ) / 4 * (1 + (N + 1 : ℕ) / 2 * (1 - cos (2 * χ) ^ N)) := by
  set ψ := twisted (N + 2) χ with hψ
  rw [Complex.re_sum]
  have h (k : ℕ) (_ : k ∈ range (N + 2 + 1)) : (conj (turned (N + 2) ψ 1 k) * turned (N + 2) ψ 1 k).re
      = ‖upward (N + 2) ψ k‖ ^ 2 / 4 + ‖downward (N + 2) ψ k‖ ^ 2 / 4 - (upward (N + 2) ψ k * conj (downward (N + 2) ψ k)).re / 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have := Complex.normSq_sub (upward (N + 2) ψ k) (downward (N + 2) ψ k)
    simp only [turned_y, map_div₀, map_mul, Complex.normSq_I]
    rw [this]; simp; ring
  have hu : ∑ k ∈ range (N + 2 + 1), ‖upward (N + 2) ψ k‖ ^ 2 = ∑ k ∈ range (N + 2 + 1), (k : ℝ) * ((N + 2 : ℕ) - k + 1) * ‖ψ k‖ ^ 2 := by
    rw [sum_range_succ, sum_range_succ' _ (N + 2)]
    simp only [upward, lt_irrefl, ite_false, norm_zero, Nat.cast_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [ite_eq_left hk, norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, ladder_sq hk.le]; push_cast; ring
  have hd : ∑ k ∈ range (N + 2 + 1), ‖downward (N + 2) ψ k‖ ^ 2 = ∑ k ∈ range (N + 2 + 1), ((k : ℝ) + 1) * ((N + 2 : ℕ) - k) * ‖ψ k‖ ^ 2 := by
    rw [sum_range_succ', sum_range_succ (fun k : ℕ => ((k : ℝ) + 1) * ((N + 2 : ℕ) - k) * ‖ψ k‖ ^ 2) (N + 2)]
    simp only [downward, ite_true, norm_zero, sub_self, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [ite_eq_right (by omega), norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, Nat.add_sub_cancel, ladder_sq hk.le]
  have hc : ∑ k ∈ range (N + 2 + 1), upward (N + 2) ψ k * conj (downward (N + 2) ψ k) = (((N + 2 : ℕ) : ℝ) * (N + 1 : ℕ) / 4 * cos (2 * χ) ^ N : ℝ) := by
    rw [sum_range_succ, sum_range_succ', ← sum_two]
    simp only [upward, downward, lt_irrefl, ite_true, ite_false, map_zero, mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [ite_eq_left (by omega), ite_eq_right (by omega), map_mul, Complex.conj_ofReal, Nat.add_sub_cancel]; ring
  have both : ∑ k ∈ range (N + 2 + 1), (k : ℝ) * ((N + 2 : ℕ) - k + 1) * ‖ψ k‖ ^ 2 + ∑ k ∈ range (N + 2 + 1), ((k : ℝ) + 1) * ((N + 2 : ℕ) - k) * ‖ψ k‖ ^ 2
      = 2 * (((N + 2 : ℕ) : ℝ) * (N + 1 : ℕ) / 4) + (N + 2 : ℕ) := by
    calc _ = 2 * ∑ k ∈ range (N + 2 + 1), (k : ℝ) * ((N + 2 : ℕ) - k) * ‖ψ k‖ ^ 2 + (N + 2 : ℕ) * ∑ k ∈ range (N + 2 + 1), ‖ψ k‖ ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
      _ = _ := by rw [sum_spread, twisted_norm, mul_one]
  have hc' : ∑ k ∈ range (N + 2 + 1), (upward (N + 2) ψ k * conj (downward (N + 2) ψ k)).re = ((N + 2 : ℕ) : ℝ) * (N + 1 : ℕ) / 4 * cos (2 * χ) ^ N := by
    rw [← Complex.re_sum, hc, Complex.ofReal_re]
  simp only [div_eq_mul_inv] at h ⊢
  rw [sum_congr rfl h, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, hu, hd, hc']
  push_cast at both ⊢
  linear_combination (1 / 4) * both

omit N χ in
theorem sum_half (s : Finset ℕ) (f : ℕ → ℂ) : (∑ k ∈ s, f k) / 2 = ∑ k ∈ s, f k / 2 := by simp only [div_eq_mul_inv, sum_mul]

/-- `½⟨Jy Jz + Jz Jy⟩ = (n/4)(n−1) sin χ cosⁿ⁻² χ`. -/
theorem raw_yz : (∑ k ∈ range (N + 2 + 1), conj (turned (N + 2) (twisted (N + 2) χ) 1 k) * turned (N + 2) (twisted (N + 2) χ) 2 k).re
    = (N + 2 : ℕ) / 4 * ((N + 1 : ℕ) * sin χ * cos χ ^ N) := by
  set ψ := twisted (N + 2) χ with hψ
  set S := ∑ k ∈ range (N + 1 + 1), (height (N + 2) k - 1 / 2 : ℂ) * (ladder (N + 2) k * conj (ψ k) * ψ (k + 1)) with hS
  set P := ∑ k ∈ range (N + 1 + 1), ladder (N + 2) k * conj (ψ k) * ψ (k + 1) with hP
  have hu : ∑ k ∈ range (N + 2 + 1), conj (upward (N + 2) ψ k) * (height (N + 2) k * ψ k) = conj S + conj P / 2 := by
    rw [sum_range_succ, hS, hP, map_sum, map_sum, sum_half, ← sum_add_distrib]
    simp only [upward, lt_irrefl, ite_false, map_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_left (mem_range.1 hk)]; simp only [map_mul, map_sub, map_div₀, map_one, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_ofNat]; ring
  have hd : ∑ k ∈ range (N + 2 + 1), conj (downward (N + 2) ψ k) * (height (N + 2) k * ψ k) = S - P / 2 := by
    rw [sum_range_succ', hS, hP, sum_half, ← sum_sub_distrib]
    simp only [downward, ite_true, map_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]; simp [height]; ring
  have e : ∑ k ∈ range (N + 2 + 1), conj (turned (N + 2) ψ 1 k) * turned (N + 2) ψ 2 k = Complex.I / 2 * ((conj S + conj P / 2) - (S - P / 2)) := by
    rw [← hu, ← hd, ← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have : (1 : ℂ) / (2 * -Complex.I) = Complex.I / 2 := by field_simp; simp
    simp only [turned_y, turned_z, map_div₀, map_mul, map_sub, Complex.conj_I, Complex.conj_ofNat]
    rw [div_eq_mul_one_div, this]; ring
  have eS : S = (((N + 2 : ℕ) : ℝ) * (N + 1 : ℕ) / 4 * sin χ * cos χ ^ N : ℝ) * Complex.I := sum_between N χ
  have eP : P = (((N + 1 + 1 : ℕ) : ℝ) / 2 * cos χ ^ (N + 1) : ℝ) := sum_one (N + 1) χ
  rw [e, eS, eP, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  have f (σ p : ℝ) : (Complex.I / 2 * ((σ * -Complex.I + p / 2) - (σ * Complex.I - p / 2)) : ℂ) = σ + (p / 2 : ℝ) * Complex.I := by
    push_cast; linear_combination (-(σ : ℂ)) * Complex.I_mul_I
  rw [f, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re]; ring

end

/-- **The moments of a twisted state**, as `spin.moments(spin.twisted(n, angle))` takes them: the arrow along x with the length `cosⁿ⁻¹`, and the variances
and the covariance across it, for every `n` from 2 on and every angle. -/
theorem twisted_moments {n : ℕ} (hn : 2 ≤ n) (χ : ℝ) :
    momentsArrow n (twisted n χ) = ![cos χ ^ (n - 1), 0, 0] ∧
      momentsSpread n (twisted n χ) 1 1 = 1 + (n - 1) / 2 * (1 - cos (2 * χ) ^ (n - 2)) ∧
      momentsSpread n (twisted n χ) 2 2 = 1 ∧
      momentsSpread n (twisted n χ) 1 2 = (n - 1) * sin χ * cos χ ^ (n - 2) ∧
      momentsSpread n (twisted n χ) 2 1 = (n - 1) * sin χ * cos χ ^ (n - 2) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  have hs := twisted_norm (N + 2) χ
  have h0 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have e : (((N + 1 : ℕ) : ℝ)) = (N + 2 : ℕ) - 1 := by push_cast; ring
  have a := twisted_arrow N χ
  have a1 : arrow (N + 2) (twisted (N + 2) χ) 1 = 0 := by rw [a]; rfl
  have a2 : arrow (N + 2) (twisted (N + 2) χ) 2 = 0 := by rw [a]; rfl
  have sym : (∑ k ∈ range (N + 2 + 1), conj (turned (N + 2) (twisted (N + 2) χ) 2 k) * turned (N + 2) (twisted (N + 2) χ) 1 k).re
      = (∑ k ∈ range (N + 2 + 1), conj (turned (N + 2) (twisted (N + 2) χ) 1 k) * turned (N + 2) (twisted (N + 2) χ) 2 k).re := by
    rw [← Complex.conj_re, map_sum]
    exact congrArg _ (sum_congr rfl fun k _ => by rw [map_mul, Complex.conj_conj, mul_comm])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext i
    rw [momentsArrow, normed_self hs, a]
    fin_cases i
    · simp only [Fin.zero_eta, cons_val_zero, show N + 2 - 1 = N + 1 by omega]; field_simp
    · simp
    · simp
  all_goals simp only [momentsSpread, normed_self hs, products_eq _ _ hs, a1, a2, raw_yy, raw_zz, raw_yz, sym, Nat.add_sub_cancel, e]; field_simp; ring

/-! ### The quietest and the noisiest direction -/

/-- `math.atan2(y, x)`. -/
noncomputable def atan2 (y x : ℝ) : ℝ := Complex.arg ⟨x, y⟩

/-- `math.hypot(x, y)`. -/
noncomputable def hypot (x y : ℝ) : ℝ := √(x ^ 2 + y ^ 2)

theorem hypot_sq (x y : ℝ) : hypot x y ^ 2 = x ^ 2 + y ^ 2 := sq_sqrt (by positivity)

theorem hypot_nonneg (x y : ℝ) : 0 ≤ hypot x y := sqrt_nonneg _

/-- The variance along the direction `(p, q)` of a plane, with the variances `aa` and `bb` along its axes and the covariance `ab`. -/
def along (aa bb ab p q : ℝ) : ℝ := aa * p ^ 2 + 2 * ab * (p * q) + bb * q ^ 2

/-- **No direction is quieter or noisier than `(aa + bb)/2 ∓ hypot((aa − bb)/2, ab)`.** -/
theorem along_bounds (aa bb ab : ℝ) {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) :
    (aa + bb) / 2 - hypot ((aa - bb) / 2) ab ≤ along aa bb ab p q ∧ along aa bb ab p q ≤ (aa + bb) / 2 + hypot ((aa - bb) / 2) ab := by
  have e : along aa bb ab p q - (aa + bb) / 2 = (aa - bb) / 2 * (p ^ 2 - q ^ 2) + ab * (2 * (p * q)) := by
    unfold along; linear_combination ((aa + bb) / 2) * h
  have one : (p ^ 2 - q ^ 2) ^ 2 + (2 * (p * q)) ^ 2 = 1 := by linear_combination (p ^ 2 + q ^ 2 + 1) * h
  have : (along aa bb ab p q - (aa + bb) / 2) ^ 2 ≤ hypot ((aa - bb) / 2) ab ^ 2 := by
    rw [e, hypot_sq]
    nlinarith [sq_nonneg ((aa - bb) / 2 * (2 * (p * q)) - ab * (p ^ 2 - q ^ 2))]
  have := abs_le.1 (abs_le_of_sq_le_sq this (hypot_nonneg _ _))
  constructor <;> linarith [this.1, this.2]

/-- The cosine and the sine of twice the `tilt` of `spin.squeezing`, times `hypot((aa − bb)/2, ab)`. -/
theorem twice_tilt (aa bb ab : ℝ) : hypot ((aa - bb) / 2) ab * cos (2 * (atan2 (2 * ab) (aa - bb) / 2)) = (aa - bb) / 2 ∧
    hypot ((aa - bb) / 2) ab * sin (2 * (atan2 (2 * ab) (aa - bb) / 2)) = ab := by
  rw [mul_div_cancel₀ _ (two_ne_zero)]
  have n : ‖(⟨aa - bb, 2 * ab⟩ : ℂ)‖ = 2 * hypot ((aa - bb) / 2) ab := by
    rw [Complex.norm_def, Complex.normSq_mk, hypot, show (2 : ℝ) = √(2 ^ 2) by rw [sqrt_sq (by norm_num)], ← sqrt_mul (by positivity)]
    congr 1; rw [sqrt_sq (by norm_num)]; ring
  by_cases h : (⟨aa - bb, 2 * ab⟩ : ℂ) = 0
  · have h1 : aa - bb = 0 := congrArg Complex.re h
    have h2 : 2 * ab = 0 := congrArg Complex.im h
    have h3 : ab = 0 := by linarith
    simp [h1, h3, hypot]
  · have h0 : hypot ((aa - bb) / 2) ab ≠ 0 := by
      intro z; rw [z, mul_zero, norm_eq_zero] at n; exact h n
    rw [atan2, Complex.cos_arg h, Complex.sin_arg, n]
    constructor <;> field_simp

/-- **The noisiest direction is at `tilt`, the quietest at a right angle to it**, and there the two bounds are reached. -/
theorem along_tilt (aa bb ab : ℝ) :
    let t := atan2 (2 * ab) (aa - bb) / 2
    along aa bb ab (cos t) (sin t) = (aa + bb) / 2 + hypot ((aa - bb) / 2) ab ∧
      along aa bb ab (cos (t + π / 2)) (sin (t + π / 2)) = (aa + bb) / 2 - hypot ((aa - bb) / 2) ab := by
  intro t
  obtain ⟨hc, hs⟩ := twice_tilt aa bb ab
  have c2 : cos (2 * t) = cos t ^ 2 - sin t ^ 2 := cos_two_mul' t
  have s2 : sin (2 * t) = 2 * (cos t * sin t) := by rw [sin_two_mul]; ring
  have o := sin_sq_add_cos_sq (2 * t)
  have o' := sin_sq_add_cos_sq t
  have k : (aa - bb) / 2 * cos (2 * t) + ab * sin (2 * t) = hypot ((aa - bb) / 2) ab := by
    linear_combination (-cos (2 * t)) * hc - sin (2 * t) * hs + hypot ((aa - bb) / 2) ab * o
  rw [cos_add_pi_div_two, sin_add_pi_div_two]
  unfold along
  constructor
  · rw [← k, c2, s2]; linear_combination ((aa + bb) / 2) * o'
  · rw [← k, c2, s2]; linear_combination ((aa + bb) / 2) * o'

/-! ### `spin.squeezing` -/

/-- The length of the arrow. -/
noncomputable def meanOf (w : Fin 3 → ℝ) : ℝ := √(w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)

/-- `u`: the direction of the arrow, or x where it is shorter than `1e-9`. -/
noncomputable def axis (w : Fin 3 → ℝ) : Fin 3 → ℝ := if 1e-9 < meanOf w then fun i => w i / meanOf w else ![1, 0, 0]

/-- `a`: the first direction across it, `ẑ × u` made whole, or y where `u` is along z. -/
noncomputable def first (u : Fin 3 → ℝ) : Fin 3 → ℝ := if 1e-9 < hypot (u 0) (u 1) then ![-u 1 / hypot (u 0) (u 1), u 0 / hypot (u 0) (u 1), 0] else ![0, 1, 0]

/-- `np.cross`. -/
def cross (u v : Fin 3 → ℝ) : Fin 3 → ℝ := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- `a @ v @ b`. -/
def between (a : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (b : Fin 3 → ℝ) : ℝ := ∑ i, ∑ j, a i * v i j * b j

/-- What `spin.squeezing` works out from an arrow and a spread: `mean`, `least`, `most` and `tilt`. -/
structure Squeezing where
  /-- The length of the arrow. -/
  mean : ℝ
  /-- The least variance across it. -/
  least : ℝ
  /-- The most. -/
  most : ℝ
  /-- Where the most is. -/
  tilt : ℝ

/-- `squeezing(state)`, from what `moments(state)` gives. -/
noncomputable def squeezing (w : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) : Squeezing :=
  let u := axis w
  let a := first u
  let b := cross u a
  let aa := between a v a
  let bb := between b v b
  let ab := between a v b
  let root := hypot ((aa - bb) / 2) ab
  ⟨meanOf w, max ((aa + bb) / 2 - root) 0, (aa + bb) / 2 + root, atan2 (2 * ab) (aa - bb) / 2⟩

/-- A direction in the plane of `a` and `b` has the variance that `along` gives. -/
theorem between_along (a b : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ) (sym : ∀ i j, v i j = v j i) (p q : ℝ) :
    between (fun i => p * a i + q * b i) v (fun i => p * a i + q * b i) = along (between a v a) (between b v b) (between a v b) p q := by
  simp only [between, along, Fin.sum_univ_three]
  rw [sym 1 0, sym 2 0, sym 2 1]; ring

/-- `u` is a unit vector. -/
theorem axis_unit (w : Fin 3 → ℝ) : axis w 0 ^ 2 + axis w 1 ^ 2 + axis w 2 ^ 2 = 1 := by
  unfold axis
  split
  · rename_i h
    have h0 : meanOf w ≠ 0 := by intro z; rw [z] at h; norm_num at h
    have : meanOf w ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := sq_sqrt (by positivity)
    field_simp; exact this.symm
  · simp

/-- **The two directions `a` and `b` and the arrow are at right angles**, so that `a cos t + b sin t` runs through all the directions across the arrow. The
one case left out is an arrow that is off the z axis by less than `1e-9`, but not on it. -/
theorem across {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (hz : 1e-9 < hypot (u 0) (u 1) ∨ u 0 = 0 ∧ u 1 = 0) {d : Fin 3 → ℝ}
    (hd : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1) (ho : d 0 * u 0 + d 1 * u 1 + d 2 * u 2 = 0) :
    ∃ p q : ℝ, p ^ 2 + q ^ 2 = 1 ∧ d = fun i => p * first u i + q * cross u (first u) i := by
  unfold first
  split
  · rename_i h
    set f := hypot (u 0) (u 1) with hf
    have f0 : f ≠ 0 := by intro z; rw [z] at h; norm_num at h
    have f2 : f ^ 2 = u 0 ^ 2 + u 1 ^ 2 := hypot_sq _ _
    have hq : d 2 * f ^ 2 = -u 2 * (d 0 * u 0 + d 1 * u 1) + d 2 * (u 0 ^ 2 + u 1 ^ 2) + u 2 * (d 0 * u 0 + d 1 * u 1) := by rw [f2]; ring
    have h22 : u 2 ^ 2 = 1 - f ^ 2 := by rw [f2]; linarith
    have hdu : d 0 * u 0 + d 1 * u 1 = -(d 2 * u 2) := by linarith
    refine ⟨(-u 1 * d 0 + u 0 * d 1) / f, d 2 / f, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 f0)]
      have : (-u 1 * d 0 + u 0 * d 1) ^ 2 + (d 0 * u 0 + d 1 * u 1) ^ 2 = (d 0 ^ 2 + d 1 ^ 2) * f ^ 2 := by rw [f2]; ring
      rw [hdu] at this
      linear_combination this + f ^ 2 * hd - d 2 ^ 2 * h22
    · funext i
      fin_cases i
      · simp [cross]; field_simp
        linear_combination (d 0) * f2 + u 0 * hdu
      · simp [cross]; field_simp
        linear_combination (d 1) * f2 + u 1 * hdu
      · simp [cross]; field_simp
        linear_combination (d 2) * f2
  · rename_i h
    obtain ⟨h0, h1⟩ := hz.resolve_left h
    have h2 : u 2 ^ 2 = 1 := by rw [h0, h1] at hu; linarith
    have hd2 : d 2 = 0 := by
      rw [h0, h1] at ho
      have : u 2 ≠ 0 := by intro z; rw [z] at h2; norm_num at h2
      have h3 : d 2 * u 2 = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_right this
    refine ⟨d 1, -(d 0 * u 2), ?_, ?_⟩
    · rw [hd2] at hd; linear_combination hd + d 0 ^ 2 * h2
    · funext i
      fin_cases i
      · simp [cross]; linear_combination (-d 0) * h2
      · simp [cross, h0]
      · simp [cross, h0, hd2]

/-- **`least` and `most` are the least and the most of the variance over all directions across the arrow**, for any state: no direction `d` across it does
better or worse, `most` is found at the angle `tilt` from `a` towards `b`, and `least` a quarter turn on. -/
theorem squeezing_eq (n : ℕ) (ψ : ℕ → ℂ) :
    let w := momentsArrow n ψ
    let v := momentsSpread n ψ
    let u := axis w
    let s := squeezing w v
    let at_ := fun (t : ℝ) (i : Fin 3) => cos t * first u i + sin t * cross u (first u) i
    ((1e-9 < hypot (u 0) (u 1) ∨ u 0 = 0 ∧ u 1 = 0) → ∀ d : Fin 3 → ℝ, d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 → d 0 * u 0 + d 1 * u 1 + d 2 * u 2 = 0 →
      s.least ≤ between d v d ∧ between d v d ≤ s.most) ∧
      between (at_ s.tilt) v (at_ s.tilt) = s.most ∧ between (at_ (s.tilt + π / 2)) v (at_ (s.tilt + π / 2)) = s.least := by
  intro w v u s at_
  have sym (i j : Fin 3) : v i j = v j i := by simp only [v, momentsSpread]; ring
  have pos (d : Fin 3 → ℝ) : 0 ≤ between d v d := spread_nonneg n ψ d
  obtain ⟨h1, h2⟩ := along_tilt (between (first u) v (first u)) (between (cross u (first u)) v (cross u (first u))) (between (first u) v (cross u (first u)))
  refine ⟨fun hz d hd ho => ?_, ?_, ?_⟩
  · obtain ⟨p, q, hpq, e⟩ := across (axis_unit w) hz hd ho
    have b := along_bounds (between (first u) v (first u)) (between (cross u (first u)) v (cross u (first u))) (between (first u) v (cross u (first u))) hpq
    rw [← between_along _ _ _ sym] at b
    have p0 := pos d
    change d = fun i => p * first u i + q * cross u (first u) i at e
    rw [← e] at b
    exact ⟨max_le b.1 p0, b.2⟩
  · rw [between_along _ _ _ sym]; exact h1
  · have := pos (at_ (s.tilt + π / 2))
    rw [between_along _ _ _ sym] at this ⊢
    change _ = max _ _
    rw [max_eq_left]
    · exact h2
    · rw [← h2]; exact this

/-! ### `spin.twist` -/

/-- `a` in `spin.twist`. -/
noncomputable def twistA (n : ℕ) (χ : ℝ) : ℝ := 1 - cos (2 * χ) ^ (n - 2)

/-- `b` there. -/
noncomputable def twistB (n : ℕ) (χ : ℝ) : ℝ := 4 * sin χ * cos χ ^ (n - 2)

/-- `twist(n, angle)`, with its three ways to write `least` and the two for `tilt`. -/
noncomputable def twist (n : ℕ) (χ : ℝ) : Squeezing :=
  let a := twistA n χ
  let b := twistB n χ
  let root := hypot a b
  let q := ((n : ℝ) - 1) / 4
  let mean := cos χ ^ (n - 1)
  ⟨mean, if n = 2 then mean * mean / (1 + |sin χ|) else if 0 < a + root then 1 - q * b * b / (a + root) else 1, 1 + q * (a + root),
    if 0 < root then atan2 b a / 2 else π / 4⟩

theorem twistA_nonneg (n : ℕ) (χ : ℝ) : 0 ≤ twistA n χ :=
  sub_nonneg.2 ((le_abs_self _).trans (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)))

/-- The three ways to write `least` are all `1 + (n−1)/4 · (a − root)`. -/
theorem twist_least {n : ℕ} (χ : ℝ) :
    (twist n χ).least = 1 + ((n : ℝ) - 1) / 4 * (twistA n χ - hypot (twistA n χ) (twistB n χ)) := by
  have hr := hypot_sq (twistA n χ) (twistB n χ)
  have h0 := hypot_nonneg (twistA n χ) (twistB n χ)
  have ha := twistA_nonneg n χ
  simp only [twist]
  split
  · rename_i h; subst h
    have e : hypot (twistA 2 χ) (twistB 2 χ) = 4 * |sin χ| := by
      rw [hypot, twistA, twistB, ← sqrt_sq (by positivity : 0 ≤ 4 * |sin χ|)]
      congr 1; rw [show (4 * |sin χ|) ^ 2 = 16 * |sin χ| ^ 2 by ring, sq_abs]; simp; ring
    rw [e, twistA]
    have : 1 + |sin χ| ≠ 0 := by positivity
    have s : |sin χ| ^ 2 = sin χ ^ 2 := sq_abs _
    field_simp
    simp
    linear_combination 4 * sin_sq_add_cos_sq χ + 4 * s
  · split
    · rename_i h
      field_simp
      linear_combination ((n : ℝ) - 1) * hr
    · rename_i h
      have h1 : twistA n χ = 0 := by linarith
      have h2 : hypot (twistA n χ) (twistB n χ) = 0 := by linarith
      rw [h1, ← h1, h2, h1]; ring

theorem atan2_scale {r : ℝ} (hr : 0 < r) (y x : ℝ) : atan2 (r * y) (r * x) = atan2 y x := by
  rw [atan2, atan2, ← Complex.arg_real_mul ⟨x, y⟩ hr]; congr 1; apply Complex.ext <;> simp

theorem hypot_scale {r : ℝ} (hr : 0 < r) (x y : ℝ) : hypot (r * x) (r * y) = r * hypot x y := by
  rw [hypot, hypot, show (r * x) ^ 2 + (r * y) ^ 2 = r ^ 2 * (x ^ 2 + y ^ 2) by ring, sqrt_mul (by positivity), sqrt_sq hr.le]

/-- **`spin.twist` is `spin.squeezing` of `spin.twisted`**, for every `n` from 2 on and every angle: the closed forms of Kitagawa and Ueda follow from the
state. `mean` has a sign in the one and is a length in the other. `tilt` is the same where the arrow points along x or is as good as gone, and has the other
sign where it points along −x, since there `squeezing` counts from −y. Where all directions are alike, `root = 0`, any angle would do, and the two choose
differently. -/
theorem twist_eq {n : ℕ} (hn : 2 ≤ n) (χ : ℝ) :
    let s := squeezing (momentsArrow n (twisted n χ)) (momentsSpread n (twisted n χ))
    s.mean = |(twist n χ).mean| ∧ s.least = (twist n χ).least ∧ s.most = (twist n χ).most ∧
      (0 < hypot (twistA n χ) (twistB n χ) → s.tilt = if (twist n χ).mean < -1e-9 then -(twist n χ).tilt else (twist n χ).tilt) := by
  obtain ⟨hw, hyy, hzz, hyz, hzy⟩ := twisted_moments hn χ
  set w := momentsArrow n (twisted n χ)
  set v := momentsSpread n (twisted n χ) with hv
  set c := cos χ ^ (n - 1) with hc
  have hq : (0 : ℝ) < ((n : ℝ) - 1) / 4 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmean : meanOf w = |c| := by rw [meanOf, hw]; simp [sqrt_sq_eq_abs]
  -- The frame: along ±x, with a = ±y and b = z.
  have frame : ∃ ε : ℝ, ε = (if c < -1e-9 then -1 else 1) ∧ axis w = ![ε, 0, 0] := by
    refine ⟨_, rfl, ?_⟩
    rw [axis, hmean, hw]
    by_cases h1 : c < -1e-9
    · have h0 : c < 0 := h1.trans (by norm_num)
      rw [ite_eq_left h1, ite_eq_left (by rw [abs_of_neg h0]; linarith), abs_of_neg h0]
      funext i; fin_cases i
      · simp only [Fin.zero_eta, cons_val_zero]; rw [div_neg, div_self h0.ne]
      · simp
      · simp
    · rw [ite_eq_right h1]
      split
      · rename_i h2
        have h0 : 0 < c := by
          by_contra h; rw [abs_of_nonpos (not_lt.1 h)] at h2; linarith
        rw [abs_of_pos h0]
        funext i; fin_cases i
        · simp only [Fin.zero_eta, cons_val_zero]; exact div_self h0.ne'
        · simp
        · simp
      · rfl
  obtain ⟨ε, he, hu⟩ := frame
  have e2 : ε ^ 2 = 1 := by rw [he]; split <;> norm_num
  have hf : hypot ε 0 = 1 := by rw [hypot, e2]; simp
  have hfirst : first (axis w) = ![0, ε, 0] := by
    rw [first, hu]; simp only [cons_val_zero, cons_val_one, hf]; rw [ite_eq_left (by norm_num)]; simp
  have hcross : cross (axis w) (first (axis w)) = ![0, 0, 1] := by
    rw [hfirst, hu]; simp [cross, ← sq, e2]
  have aa : between (first (axis w)) v (first (axis w)) = 1 + 2 * (((n : ℝ) - 1) / 4 * twistA n χ) := by
    rw [hfirst]; simp only [between, Fin.sum_univ_three]; simp [hyy, twistA]
    linear_combination (1 + ((n : ℝ) - 1) / 2 * (1 - cos (2 * χ) ^ (n - 2))) * e2
  have bb : between (cross (axis w) (first (axis w))) v (cross (axis w) (first (axis w))) = 1 := by
    rw [hcross]; simp [between, Fin.sum_univ_three, hzz]
  have ab : between (first (axis w)) v (cross (axis w) (first (axis w))) = ((n : ℝ) - 1) / 4 * (ε * twistB n χ) := by
    rw [hcross, hfirst]; simp [between, Fin.sum_univ_three, hyz, twistB]; ring
  have root : hypot ((1 + 2 * (((n : ℝ) - 1) / 4 * twistA n χ) - 1) / 2) (((n : ℝ) - 1) / 4 * (ε * twistB n χ))
      = ((n : ℝ) - 1) / 4 * hypot (twistA n χ) (twistB n χ) := by
    rw [show (1 + 2 * (((n : ℝ) - 1) / 4 * twistA n χ) - 1) / 2 = ((n : ℝ) - 1) / 4 * twistA n χ by ring, hypot_scale hq]
    congr 1; rw [hypot, hypot, mul_pow, e2, one_mul]
  have least0 : 0 ≤ (1 + 2 * (((n : ℝ) - 1) / 4 * twistA n χ) + 1) / 2 - ((n : ℝ) - 1) / 4 * hypot (twistA n χ) (twistB n χ) := by
    have sym (i j : Fin 3) : v i j = v j i := by simp only [hv, momentsSpread]; ring
    have h2 := (along_tilt (between (first (axis w)) v (first (axis w))) (between (cross (axis w) (first (axis w))) v (cross (axis w) (first (axis w))))
      (between (first (axis w)) v (cross (axis w) (first (axis w))))).2
    rw [← between_along _ _ _ sym, aa, bb, ab, root] at h2
    rw [← h2]
    exact spread_nonneg n (twisted n χ) _
  refine ⟨hmean, ?_, ?_, ?_⟩
  · simp only [squeezing, aa, bb, ab, root]
    rw [max_eq_left least0, twist_least]; ring
  · simp only [squeezing, aa, bb, ab, root, twist]; ring
  · intro hr
    have tl : (squeezing w v).tilt = atan2 (ε * twistB n χ) (twistA n χ) / 2 := by
      simp only [squeezing, aa, bb, ab]
      rw [show 2 * (((n : ℝ) - 1) / 4 * (ε * twistB n χ)) = (2 * (((n : ℝ) - 1) / 4)) * (ε * twistB n χ) by ring,
        show 1 + 2 * (((n : ℝ) - 1) / 4 * twistA n χ) - 1 = (2 * (((n : ℝ) - 1) / 4)) * twistA n χ by ring, atan2_scale (by linarith)]
    have tw : (twist n χ).tilt = atan2 (twistB n χ) (twistA n χ) / 2 := ite_eq_left hr
    rw [tl, tw]
    by_cases h : (twist n χ).mean < -1e-9
    · rw [ite_eq_left h, he, ite_eq_left (show c < -1e-9 from h)]
      have : (⟨twistA n χ, -1 * twistB n χ⟩ : ℂ) = conj ⟨twistA n χ, twistB n χ⟩ := by apply Complex.ext <;> simp
      rw [atan2, atan2, this, Complex.arg_conj, ite_eq_right, neg_div]
      intro hp
      have := (Complex.arg_eq_pi_iff.1 hp).1
      exact absurd this (not_lt.2 (twistA_nonneg n χ))
    · rw [ite_eq_right h, he, ite_eq_right (show ¬c < -1e-9 from h), one_mul]

end QMKitChecks.Twist
