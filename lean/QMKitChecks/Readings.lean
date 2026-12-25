/-
How the squeezing lab reads a large spin: `results` and `measuring` in `demos/squeezing.js`.
-/
import QMKitChecks.SpinTurn
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Reading a spin, at once and little by little

The bars under the ball are the chances of each result along an axis across the arrow. And one of the ways to squeeze is to read `J_z` weakly for ever longer: the
lab draws the result that a perfect reading would give first, adds noise that grows like a walk, and works the state out from the record alone.

* `axis_turned`, `results_right` : each bar is the overlap with the eigenstate of `cos a · J_y + sin a · J_z` for its value, and `results_whole` : they add up to 1.
* `record_right` : a record drawn as the lab draws it is as likely as the weight that the measurement leaves of the state, and `read_right` : the state after it is what
  the measurement leaves, at length 1.
* `read_on` : what is read later goes by the whole record so far. Reading in two goes is reading once.
* `blurs` : if nobody keeps the record, two values of `J_z` that lie `d` apart lose their phase as `e^{−u²d²/8}`, and nothing else changes.
-/

namespace QMKitChecks.Readings

open Matrix Finset Spin ComplexConjugate
open scoped Matrix.Norms.Operator

variable {n : ℕ}

/-! ### Along an axis -/

/-- **A turn about y takes the axis z to `cos θ · z + sin θ · x`**, for a spin of any size. -/
theorem axis_turned (n : ℕ) (θ : ℝ) : (Real.cos θ • level n + Real.sin θ • (up n + down n)) * turn n θ = turn n θ * level n := by
  have hG : (down n - up n) * level n - level n * (down n - up n) = up n + down n := by
    rw [show (down n - up n) * level n - level n * (down n - up n) = (level n * up n - up n * level n) - (level n * down n - down n * level n) by noncomm_ring,
      level_up, level_down, sub_neg_eq_add]
  have hX : (down n - up n) * (up n + down n) - (up n + down n) * (down n - up n) = -level n := by
    calc _ = -((2 : ℝ) • (up n * down n - down n * up n)) := by rw [two_smul]; noncomm_ring
      _ = _ := by rw [up_down, smul_smul]; norm_num
  have h (θ : ℝ) : HasDerivAt (fun θ => (Real.cos θ • level n + Real.sin θ • (up n + down n)) * turn n θ)
      ((down n - up n) * ((Real.cos θ • level n + Real.sin θ • (up n + down n)) * turn n θ)) θ := by
    refine ((((Real.hasDerivAt_cos θ).smul_const (level n)).add ((Real.hasDerivAt_sin θ).smul_const (up n + down n))).mul (turn_derivative n θ)).congr_deriv ?_
    have e : (down n - up n) * (Real.cos θ • level n + Real.sin θ • (up n + down n)) =
        (-Real.sin θ • level n + Real.cos θ • (up n + down n)) + (Real.cos θ • level n + Real.sin θ • (up n + down n)) * (down n - up n) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, sub_eq_iff_eq_add.1 hG, sub_eq_iff_eq_add.1 hX]
      module
    conv_rhs => rw [← Matrix.mul_assoc (down n - up n), e, Matrix.add_mul, Matrix.mul_assoc _ (down n - up n)]
    rfl
  rw [solves h θ, turn_zero, Matrix.mul_one, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, turn_eq]

/-- The state with the value `n/2 − k` along the axis: column `k` of the rotation by `π/2 − a`, with a factor `i` for each step down. -/
noncomputable def along (n : ℕ) (a : ℝ) (k m : Fin (n + 1)) : ℂ := Complex.I ^ (m : ℕ) * turn n (Real.pi / 2 - a) m k

/-- `results(state, n, a)`: the factors `(−i)^m` are those of the list `[1, 0], [0, −1], [−1, 0], [0, 1]`. -/
noncomputable def results (n : ℕ) (a : ℝ) (ψ : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℝ :=
  ‖∑ m, (turn n (Real.pi / 2 - a) m k : ℂ) * ((-Complex.I) ^ (m : ℕ) * ψ m)‖ ^ 2

/-- **Each bar belongs to a result**: it is the overlap of the state with the eigenstate of `cos a · J_y + sin a · J_z` for the value `n/2 − k`. -/
theorem results_right (n : ℕ) (a : ℝ) (k : Fin (n + 1)) :
    ((Real.cos a : ℂ) • Jy n + (Real.sin a : ℂ) • Jz n) *ᵥ along n a k = ((n : ℂ) / 2 - (k : ℕ)) • along n a k ∧
      ∀ ψ, results n a ψ k = ‖∑ m, conj (along n a k m) * ψ m‖ ^ 2 := by
  refine ⟨?_, fun ψ => ?_⟩
  · have h := axis_turned n (Real.pi / 2 - a)
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at h
    ext i
    have hi := congrArg (fun x : ℝ => (x : ℂ)) (congrFun (congrFun h i) k)
    simp only [Matrix.mul_apply, level, Complex.ofReal_sum, Complex.ofReal_mul] at hi
    have e (m : Fin (n + 1)) : ((Real.cos a : ℂ) • Jy n + (Real.sin a : ℂ) • Jz n) i m * along n a k m =
        Complex.I ^ (i : ℕ) * (((Real.sin a • (diagonal fun a : Fin (n + 1) => (n : ℝ) / 2 - (a : ℕ)) + Real.cos a • (up n + down n)) i m : ℝ) *
          (turn n (Real.pi / 2 - a) m k : ℂ)) := by
      have step : Complex.I * ((down n - up n) i m : ℝ) * Complex.I ^ (m : ℕ) = Complex.I ^ (i : ℕ) * ((up n + down n) i m : ℝ) := by
        simp only [Matrix.sub_apply, Matrix.add_apply, up, down, of_apply]
        by_cases h1 : (i : ℕ) = m + 1
        · have h2 : ¬(m : ℕ) = m + 1 + 1 := by omega
          simp only [h1, h2, pow_succ, ite_true, ite_false]; push_cast; ring
        · by_cases h2 : (m : ℕ) = i + 1
          · have := Complex.I_sq
            rw [ite_eq_right h1, ite_eq_left h2, h2, pow_succ]; push_cast; linear_combination (-(beside n i : ℂ) * Complex.I ^ (i : ℕ)) * this
          · simp [h1, h2]
      have flat : ((diagonal fun a : Fin (n + 1) => (n : ℝ) / 2 - (a : ℕ)) i m : ℂ) * Complex.I ^ (m : ℕ) =
          Complex.I ^ (i : ℕ) * ((diagonal fun a : Fin (n + 1) => (n : ℝ) / 2 - (a : ℕ)) i m : ℝ) := by
        by_cases h : i = m
        · subst h; rw [mul_comm]
        · simp [h]
      simp only [Jy, Jz, level, along, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      simp only [Matrix.add_apply, Complex.ofReal_add] at step
      linear_combination (Real.cos a : ℂ) * (turn n (Real.pi / 2 - a) m k : ℂ) * step + (Real.sin a : ℂ) * (turn n (Real.pi / 2 - a) m k : ℂ) * flat
    rw [mulVec, dotProduct, sum_congr rfl fun m _ => e m, ← mul_sum, hi, sum_eq_single k (fun x _ hx => by simp [hx]) (by simp),
      diagonal_apply_eq, Pi.smul_apply, smul_eq_mul, along]
    push_cast; ring
  · rw [results]
    congr 2
    refine sum_congr rfl fun m _ => ?_
    rw [along, map_mul, map_pow, Complex.conj_I, Complex.conj_ofReal]; ring

/-- **The bars add up to 1** for a state of length 1. -/
theorem results_whole (n : ℕ) (a : ℝ) (ψ : Fin (n + 1) → ℂ) : ∑ k, results n a ψ k = ∑ m, ‖ψ m‖ ^ 2 := by
  have h := (turn_orthogonal n (Real.pi / 2 - a)).2
  have hz (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * conj z := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have key : ((∑ k, results n a ψ k : ℝ) : ℂ) = ((∑ m, ‖ψ m‖ ^ 2 : ℝ) : ℂ) := by
    push_cast [results]
    simp only [hz, map_sum, sum_mul_sum, map_mul, map_pow, map_neg, Complex.conj_I, Complex.conj_ofReal]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, sum_eq_single i]
    · have one := congrFun (congrFun h i) i
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, ite_true] at one
      have one' : ∑ x, (turn n (Real.pi / 2 - a) i x : ℂ) * (turn n (Real.pi / 2 - a) i x : ℂ) = 1 := by exact_mod_cast one
      have hI : (-Complex.I) ^ (i : ℕ) * (- -Complex.I) ^ (i : ℕ) = 1 := by rw [← mul_pow]; simp
      calc _ = (∑ x, (turn n (Real.pi / 2 - a) i x : ℂ) * (turn n (Real.pi / 2 - a) i x : ℂ)) * ((-Complex.I) ^ (i : ℕ) * (- -Complex.I) ^ (i : ℕ)) * (ψ i * conj (ψ i)) := by
            rw [sum_mul, sum_mul]; exact sum_congr rfl fun x _ => by ring
        _ = _ := by rw [one', hI]; ring
    · intro j _ hj
      have zero := congrFun (congrFun h i) j
      simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply, ite_eq_right hj.symm] at zero
      have zero' : ∑ x, (turn n (Real.pi / 2 - a) i x : ℂ) * (turn n (Real.pi / 2 - a) j x : ℂ) = 0 := by exact_mod_cast zero
      calc _ = (∑ x, (turn n (Real.pi / 2 - a) i x : ℂ) * (turn n (Real.pi / 2 - a) j x : ℂ)) *
              ((-Complex.I) ^ (i : ℕ) * ψ i * ((- -Complex.I) ^ (j : ℕ) * conj (ψ j))) := by
            rw [sum_mul]; exact sum_congr rfl fun x _ => by ring
        _ = _ := by rw [zero', zero_mul]
    · simp
  exact_mod_cast key

/-! ### Little by little -/

/-- What a reading of the information `s = u²` with the record `r` does to the amplitude of a value `m`, up to a factor that all values share: `e^{−s(m − r/s)²/4}`. -/
noncomputable def kraus (s r m : ℝ) : ℝ := Real.exp (-(s * (m - r / s) ^ 2) / 4) / (2 * Real.pi * s) ^ (1 / 4 : ℝ)

/-- How likely the record `r` is if a perfect reading would have given `m`: the lab adds a walk whose variance is `s` to `m·s`. -/
noncomputable def drawn (s m r : ℝ) : ℝ := Real.exp (-(r - m * s) ^ 2 / (2 * s)) / √(2 * Real.pi * s)

theorem kraus_sq {s : ℝ} (hs : 0 < s) (r m : ℝ) : kraus s r m ^ 2 = drawn s m r := by
  rw [kraus, drawn, div_pow, ← Real.exp_nat_mul, ← Real.rpow_mul_natCast (by positivity), Real.sqrt_eq_rpow]
  congr 2
  · push_cast; field_simp; ring
  · norm_num

/-- **Every record comes as often as nature gives it.** Drawing the value first, with the chances of the state, and then the noise makes a record as likely as the
weight that the measurement leaves of the state. -/
theorem record_right {ι : Type*} (t : Finset ι) (c m : ι → ℝ) {s : ℝ} (hs : 0 < s) (r : ℝ) :
    ∑ k ∈ t, c k ^ 2 * drawn s (m k) r = ∑ k ∈ t, (kraus s r (m k) * c k) ^ 2 :=
  sum_congr rfl fun k _ => by rw [mul_pow, kraus_sq hs]; ring

/-- `state(u)` of `measuring` for `s = u²`: logarithms, less a number that all share, and then the length made 1. -/
noncomputable def read {ι : Type*} (t : Finset ι) (c m : ι → ℝ) (s r most : ℝ) (k : ι) : ℝ :=
  Real.exp (Real.log (c k) - s * m k ^ 2 / 4 + m k * r / 2 - most) / √(∑ i ∈ t, Real.exp (Real.log (c i) - s * m i ^ 2 / 4 + m i * r / 2 - most) ^ 2)

/-- What the logarithms come to: the measurement times a number that all values share. -/
theorem read_out {s : ℝ} (hs : 0 < s) (r most : ℝ) : ∃ q : ℝ, 0 < q ∧ ∀ c m : ℝ, 0 < c →
    Real.exp (Real.log c - s * m ^ 2 / 4 + m * r / 2 - most) = q * (kraus s r m * c) := by
  refine ⟨Real.exp (r ^ 2 / (4 * s) - most) * (2 * Real.pi * s) ^ (1 / 4 : ℝ), by positivity, fun c m hc => ?_⟩
  have hp : (2 * Real.pi * s) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have e : Real.log c - s * m ^ 2 / 4 + m * r / 2 - most = (r ^ 2 / (4 * s) - most) + -(s * (m - r / s) ^ 2) / 4 + Real.log c := by field_simp; ring
  rw [e, Real.exp_add, Real.exp_add, Real.exp_log hc, kraus]
  field_simp

theorem lengths {ι : Type*} (t : Finset ι) (f g : ι → ℝ) {q : ℝ} (hq : 0 < q) (h : ∀ i ∈ t, f i = q * g i) {k : ι} (hk : k ∈ t) :
    f k / √(∑ i ∈ t, f i ^ 2) = g k / √(∑ i ∈ t, g i ^ 2) := by
  have : ∑ i ∈ t, f i ^ 2 = q ^ 2 * ∑ i ∈ t, g i ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [h i hi]; ring
  rw [this, h k hk, Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq.le, mul_div_mul_left _ _ hq.ne']

/-- **The state after a record is what the measurement leaves**, at length 1, whatever number is taken off all logarithms. -/
theorem read_right {ι : Type*} (t : Finset ι) (c m : ι → ℝ) (hc : ∀ k ∈ t, 0 < c k) {s : ℝ} (hs : 0 < s) (r most : ℝ) {k : ι} (hk : k ∈ t) :
    read t c m s r most k = kraus s r (m k) * c k / √(∑ i ∈ t, (kraus s r (m i) * c i) ^ 2) := by
  obtain ⟨q, hq, h⟩ := read_out hs r most
  exact lengths t _ _ hq (fun i hi => h (c i) (m i) (hc i hi)) hk

/-- **Reading on is reading once**: the state after the information `s` and the record `r`, read further by `s'` with `r'` more on the record, is the state for `s + s'`
and `r + r'`. -/
theorem read_on {ι : Type*} (t : Finset ι) (c m : ι → ℝ) (s s' r r' most most' : ℝ) {k : ι} (hk : k ∈ t) :
    read t (read t c m s r most) m s' r' most' k = read t c m (s + s') (r + r') (most + most') k := by
  have pos : ∀ i ∈ t, 0 < read t c m s r most i := fun i hi => div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (sum_pos (fun _ _ => by positivity) ⟨i, hi⟩))
  have hN : 0 < √(∑ i ∈ t, Real.exp (Real.log (c i) - s * m i ^ 2 / 4 + m i * r / 2 - most) ^ 2) := Real.sqrt_pos.2 (sum_pos (fun _ _ => by positivity) ⟨k, hk⟩)
  refine lengths t (fun i => Real.exp (Real.log (read t c m s r most i) - s' * m i ^ 2 / 4 + m i * r' / 2 - most')) _ (inv_pos.2 hN) (fun i hi => ?_) hk
  rw [read, Real.log_div (Real.exp_pos _).ne' hN.ne', Real.log_exp, ← Real.exp_log (inv_pos.2 hN), Real.log_inv, ← Real.exp_add]
  congr 1; ring

/-- **If nobody keeps the record**, the values `a` and `b` lose their phase as `e^{−s(a − b)²/8}`, and each value by itself keeps its chance: the light takes nothing
else away. -/
theorem blurs {s : ℝ} (hs : 0 < s) (a b : ℝ) : ∫ r : ℝ, kraus s r a * kraus s r b = Real.exp (-(s * (a - b) ^ 2) / 8) := by
  have hq : (2 * Real.pi * s) ^ (1 / 4 : ℝ) * (2 * Real.pi * s) ^ (1 / 4 : ℝ) = √(2 * Real.pi * s) := by
    rw [← Real.rpow_add (by positivity), Real.sqrt_eq_rpow]; norm_num
  have e (r : ℝ) : kraus s r a * kraus s r b = Real.exp (-(s * (a - b) ^ 2) / 8) / √(2 * Real.pi * s) * Real.exp (-(1 / (2 * s)) * (r - (a + b) / 2 * s) ^ 2) := by
    rw [kraus, kraus, div_mul_div_comm, hq, ← Real.exp_add, div_mul_eq_mul_div, ← Real.exp_add]
    congr 2; field_simp; ring
  simp only [e]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub_right_eq_self (fun r => Real.exp (-(1 / (2 * s)) * r ^ 2)), integral_gaussian,
    show Real.pi / (1 / (2 * s)) = 2 * Real.pi * s by field_simp]
  have : √(2 * Real.pi * s) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp

end QMKitChecks.Readings
