/-
A free field on a line: `field.scalar` of QMKit, and the race with light in `demos/quantum-field.js`.
-/
import QMKitChecks.Sums

/-!
# A field of springs, its waves and its particles

`Scalar` is a field with a mass, `freq` its `ω(k) = √(c²k² + (mc²/ħ)²)` and `speed` the `c²k/ω` of `velocity`.

* `einstein` : `(ħω)² = (ħkc)² + (mc²)²`. `speed_slope` : `speed` is the slope of `freq`, so the speed of a packet.
* `slower`, `level`, `level_iff` : **with a mass every packet is slower than light, and without one every wave travels at exactly `c`.** `behind` : at a given `k` the lag
  is at most `c (mc/ħk)²/2`, so it goes to zero with the mass, as its square. `crests` : packet times crest is `c²`, so with a mass the crests outrun light.
* `turn_moves`, `push_moves`, `turn_starts`, `turn_only` : what `evolve` does to each wave is the motion of an oscillator, and the only one from that start.
  `solves` : added up, the waves solve `∂²φ/∂t² = c²∂²φ/∂x² − ω₀²φ` at every place and time, not only on the grid.
* `energy_wave`, `energy_whole` : no wave loses energy, and the density of `energy` adds up to the energy of the waves.
* `quanta_of`, `ripple_turns`, `ripple_energy`, `particle_energy` : `quanta` finds the particles that `ripple` put in, which move as `evolve` says, and each costs `ħω`.
* `least`, `least_iff` : no Gaussian in a wave's oscillator has less than `ħω/2`, and only the variance `ħ/2ω` of `correlation` and `sample` has as little.
  `correlation_eq`, `sample_spread` : what `sample` makes of independent normal numbers has the correlations that `correlation` gives.
* `rest_grows` : `zero_point` is above a bound that grows as the square of the number of points.
* `chain_moves`, `chain_slope`, `chain_slower`, `chain_below` : real balls on springs, `dx` apart, have waves too, but the short ones are slower than light without any mass.
  That is why the code turns each wave at `freq` and not at `chain`.

Not here: that a poke stays inside the ring of light, which the tests of the lab check by numbers, and the FFT, which is in `Fft.lean`.
-/

namespace QMKitChecks.Field

open Finset

/-- What `field.scalar` is made of. -/
structure Scalar where
  m : ℝ
  c : ℝ
  hbar : ℝ
  m_nonneg : 0 ≤ m
  c_pos : 0 < c
  hbar_pos : 0 < hbar

variable (f : Scalar)

namespace Scalar

/-- `gap`. -/
noncomputable def gap : ℝ := f.m * f.c ^ 2 / f.hbar
/-- `frequency`. -/
noncomputable def freq (k : ℝ) : ℝ := √((f.c * k) ^ 2 + f.gap ^ 2)
/-- `velocity`. Lean's `x / 0` is 0, as in the code. -/
noncomputable def speed (k : ℝ) : ℝ := f.c ^ 2 * k / f.freq k

end Scalar

open Scalar

lemma gap_nonneg : 0 ≤ f.gap := div_nonneg (mul_nonneg f.m_nonneg (sq_nonneg _)) f.hbar_pos.le

lemma gap_pos (h : 0 < f.m) : 0 < f.gap := div_pos (mul_pos h (pow_pos f.c_pos 2)) f.hbar_pos

lemma freq_nonneg (k : ℝ) : 0 ≤ f.freq k := Real.sqrt_nonneg _

lemma freq_sq (k : ℝ) : f.freq k ^ 2 = (f.c * k) ^ 2 + f.gap ^ 2 := Real.sq_sqrt (by positivity)

lemma freq_pos {k : ℝ} (h : 0 < f.m ∨ k ≠ 0) : 0 < f.freq k := by
  refine Real.sqrt_pos.2 ?_
  rcases h with h | h
  · have := gap_pos f h; positivity
  · have := f.c_pos; have : 0 < (f.c * k) ^ 2 := by positivity
    positivity

lemma light_le (k : ℝ) : f.c * |k| ≤ f.freq k := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, sq_abs, ← mul_pow]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- **`E² = p²c² + m²c⁴`** for `E = ħω` and `p = ħk`. -/
theorem einstein (k : ℝ) : (f.hbar * f.freq k) ^ 2 = (f.hbar * k * f.c) ^ 2 + (f.m * f.c ^ 2) ^ 2 := by
  have := f.hbar_pos.ne'
  rw [mul_pow, freq_sq, gap]; field_simp

/-- `velocity` is the slope of `frequency`. -/
theorem speed_slope {k : ℝ} (h : 0 < f.m ∨ k ≠ 0) : HasDerivAt f.freq (f.speed k) k := by
  have h0 : (f.c * k) ^ 2 + f.gap ^ 2 ≠ 0 := by rw [← freq_sq]; exact (pow_pos (freq_pos f h) 2).ne'
  have h1 : HasDerivAt (fun k => (f.c * k) ^ 2 + f.gap ^ 2) (2 * (f.c * k) * f.c) k := by
    simpa using (((hasDerivAt_id k).const_mul f.c).pow 2).add_const (f.gap ^ 2)
  refine (h1.sqrt h0).congr_deriv ?_
  have := (freq_pos f h).ne'
  rw [speed, ← Scalar.freq]; field_simp

/-- **With a mass nothing keeps up with light.** -/
theorem slower (h : 0 < f.m) (k : ℝ) : |f.speed k| < f.c := by
  have hω := freq_pos f (k := k) (.inl h)
  have hc := f.c_pos
  rw [speed, abs_div, abs_of_pos hω, div_lt_iff₀ hω, abs_mul, abs_of_pos (pow_pos hc 2), pow_two, mul_assoc]
  refine mul_lt_mul_of_pos_left (Real.lt_sqrt_of_sq_lt ?_) hc
  rw [mul_pow, sq_abs, ← mul_pow]; exact lt_add_of_pos_right _ (pow_pos (gap_pos f h) 2)

lemma freq_light (h : f.m = 0) (k : ℝ) : f.freq k = f.c * |k| := by
  rw [Scalar.freq, gap, h, zero_mul, zero_div, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos f.c_pos]

/-- **Without a mass every wave travels at exactly the speed of light**, short or long. -/
theorem level (h : f.m = 0) {k : ℝ} (hk : k ≠ 0) : |f.speed k| = f.c := by
  have hc := f.c_pos
  have := abs_pos.2 hk
  rw [speed, freq_light f h, abs_div, abs_mul, abs_mul, abs_abs, abs_of_pos hc, abs_of_pos (pow_pos hc 2)]; field_simp

/-- Only a wave without a mass does. -/
theorem level_iff {k : ℝ} (hk : k ≠ 0) : |f.speed k| = f.c ↔ f.m = 0 :=
  ⟨fun h => by_contra fun hm => (slower f (lt_of_le_of_ne f.m_nonneg (Ne.symm hm)) k).ne h, fun h => level f h hk⟩

/-- **How far behind**: as the mass goes to zero, the lag does too, and as the square of the mass. -/
theorem behind {k : ℝ} (hk : k ≠ 0) : f.c - |f.speed k| ≤ f.c * (f.m * f.c / (f.hbar * k)) ^ 2 / 2 := by
  have hc := f.c_pos
  have hh := f.hbar_pos
  have ha := abs_pos.2 hk
  have hω := freq_pos f (k := k) (.inr hk)
  have hl := light_le f k
  have hq := freq_sq f k
  have e : |f.speed k| = f.c ^ 2 * |k| / f.freq k := by rw [speed, abs_div, abs_mul, abs_of_pos hω, abs_of_pos (pow_pos hc 2)]
  have g2 : f.gap ^ 2 = (f.m * f.c / (f.hbar * k)) ^ 2 * (f.c * |k|) ^ 2 := by
    rw [mul_pow, sq_abs, gap]; field_simp
  have hq' : (f.freq k - f.c * |k|) * (f.freq k + f.c * |k|) = (f.m * f.c / (f.hbar * k)) ^ 2 * (f.c * |k|) ^ 2 := by
    rw [← g2]; have := sq_abs k; linear_combination hq - f.c ^ 2 * this
  set r := (f.m * f.c / (f.hbar * k)) ^ 2 with hr
  have hr0 : 0 ≤ r := sq_nonneg _
  have hp : 0 < f.c * |k| := by positivity
  rw [e, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hω]
  -- (c − c r/2) ω ≤ c · c|k|
  have key : (f.freq k - f.c * |k|) * 2 ≤ r * f.freq k := by
    have h1 : (f.freq k - f.c * |k|) * (2 * (f.c * |k|)) ≤ r * (f.c * |k|) ^ 2 := by
      rw [← hq']; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : (f.freq k - f.c * |k|) * 2 ≤ r * (f.c * |k|) := by
      refine le_of_mul_le_mul_right ?_ hp
      calc _ = (f.freq k - f.c * |k|) * (2 * (f.c * |k|)) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    exact h2.trans (mul_le_mul_of_nonneg_left hl hr0)
  nlinarith

/-- The crests of a wave run at `ω/k`: the faster they are above `c`, the slower the packet. -/
theorem crests {k : ℝ} (hk : k ≠ 0) : f.speed k * (f.freq k / k) = f.c ^ 2 := by
  have := (freq_pos f (k := k) (.inr hk)).ne'
  rw [speed]; field_simp

theorem crests_faster (h : 0 < f.m) {k : ℝ} (hk : 0 < k) : f.c < f.freq k / k := by
  rw [lt_div_iff₀ hk]
  refine Real.lt_sqrt_of_sq_lt ?_
  exact lt_add_of_pos_right _ (pow_pos (gap_pos f h) 2)

/-! ### Every wave is an oscillator -/

/-- `sin(ωt)/ω`, and `t` for a wave that nothing pulls back. -/
noncomputable def over (w t : ℝ) : ℝ := if w = 0 then t else Real.sin (w * t) / w

/-- What `evolve` makes of the wave `a` with the speed `b`. -/
noncomputable def turn (w : ℝ) (a b : ℂ) (t : ℝ) : ℂ := a * (Real.cos (w * t) : ℝ) + b * (over w t : ℝ)
/-- And of its speed. -/
noncomputable def push (w : ℝ) (a b : ℂ) (t : ℝ) : ℂ := b * (Real.cos (w * t) : ℝ) - a * (w * Real.sin (w * t) : ℝ)

lemma mul_over (w t : ℝ) : w * over w t = Real.sin (w * t) := by
  unfold over; split_ifs with h
  · simp [h]
  · field_simp

lemma over_slope (w t : ℝ) : HasDerivAt (over w) (Real.cos (w * t)) t := by
  by_cases h : w = 0
  · have : over w = fun t => t := by funext t; simp [over, h]
    rw [this, h, zero_mul, Real.cos_zero]; exact hasDerivAt_id t
  · have e : over w = fun t => Real.sin (w * t) / w := by funext t; simp [over, h]
    rw [e]
    refine ((((hasDerivAt_id t).const_mul w).sin).div_const w).congr_deriv ?_
    simp only [id, mul_one]; field_simp

lemma cos_slope (w t : ℝ) : HasDerivAt (fun t => Real.cos (w * t)) (-(w * Real.sin (w * t))) t := by
  refine (((hasDerivAt_id t).const_mul w).cos).congr_deriv ?_
  simp only [id, mul_one]; ring

lemma sin_slope (w t : ℝ) : HasDerivAt (fun t => w * Real.sin (w * t)) (w ^ 2 * Real.cos (w * t)) t := by
  refine ((((hasDerivAt_id t).const_mul w).sin).const_mul w).congr_deriv ?_
  simp only [id, mul_one]; ring

theorem turn_moves (w : ℝ) (a b : ℂ) (t : ℝ) : HasDerivAt (turn w a b) (push w a b t) t := by
  refine (((cos_slope w t).ofReal_comp.const_mul a).add ((over_slope w t).ofReal_comp.const_mul b)).congr_deriv ?_
  simp only [push]; push_cast; ring

theorem push_moves (w : ℝ) (a b : ℂ) (t : ℝ) : HasDerivAt (push w a b) (-(w ^ 2 : ℝ) * turn w a b t) t := by
  refine (((cos_slope w t).ofReal_comp.const_mul b).sub ((sin_slope w t).ofReal_comp.const_mul a)).congr_deriv ?_
  have h : ((w * over w t : ℝ) : ℂ) = (Real.sin (w * t) : ℝ) := by rw [mul_over]
  simp only [turn]; push_cast at h ⊢; linear_combination ((w : ℂ) * b) * h

theorem turn_starts (w : ℝ) (a b : ℂ) : turn w a b 0 = a ∧ push w a b 0 = b := by
  constructor <;> simp [turn, push, over]

/-- **There is no other motion from the same start.** -/
theorem turn_only {w : ℝ} {φ ϖ : ℝ → ℂ} (h1 : ∀ t, HasDerivAt φ (ϖ t) t) (h2 : ∀ t, HasDerivAt ϖ (-(w ^ 2 : ℝ) * φ t) t) (t : ℝ) :
    φ t = turn w (φ 0) (ϖ 0) t := by
  have hs : ∀ t, ((w : ℝ) : ℂ) * (over w t : ℝ) = (Real.sin (w * t) : ℝ) := fun t => by rw [← mul_over]; push_cast; ring
  -- going back by the same time must lead to the start
  have A : ∀ t, HasDerivAt (fun t => φ t * (Real.cos (w * t) : ℝ) - ϖ t * (over w t : ℝ)) 0 t := fun t => by
    refine (((h1 t).mul (cos_slope w t).ofReal_comp).sub ((h2 t).mul (over_slope w t).ofReal_comp)).congr_deriv ?_
    have := hs t; push_cast at this ⊢; linear_combination ((w : ℂ) * φ t) * this
  have B : ∀ t, HasDerivAt (fun t => ϖ t * (Real.cos (w * t) : ℝ) + φ t * (w * Real.sin (w * t) : ℝ)) 0 t := fun t => by
    refine (((h2 t).mul (cos_slope w t).ofReal_comp).add ((h1 t).mul (sin_slope w t).ofReal_comp)).congr_deriv ?_
    push_cast; ring
  have a := is_const_of_deriv_eq_zero (fun t => (A t).differentiableAt) (fun t => (A t).deriv) t 0
  have b := is_const_of_deriv_eq_zero (fun t => (B t).differentiableAt) (fun t => (B t).deriv) t 0
  have o0 : over w 0 = 0 := by simp [over]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, o0, Complex.ofReal_one, Complex.ofReal_zero, mul_one, sub_zero, add_zero] at a b
  have p : ((Real.cos (w * t) : ℝ) : ℂ) ^ 2 + ((Real.sin (w * t) : ℝ) : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have s := hs t
  rw [turn, ← a, ← b]
  rw [Complex.ofReal_mul]
  linear_combination (-φ t) * p - φ t * (Real.sin (w * t) : ℝ) * s

/-- The energy of a wave stays. -/
theorem energy_wave (w : ℝ) (a b : ℂ) (t : ℝ) :
    Complex.normSq (push w a b t) + w ^ 2 * Complex.normSq (turn w a b t) = Complex.normSq b + w ^ 2 * Complex.normSq a := by
  have s := mul_over w t
  have p := Real.sin_sq_add_cos_sq (w * t)
  simp only [push, turn, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.re_mul_ofReal, Complex.im_mul_ofReal]
  rw [← s] at p ⊢
  linear_combination (b.re ^ 2 + b.im ^ 2 + w ^ 2 * (a.re ^ 2 + a.im ^ 2)) * p

/-! ### The field -/

variable {n : ℕ} (k : Fin n → ℝ) (a b : Fin n → ℂ) (s : ℂ)

/-- The waves added up at a place and a time, `s` being the measure. -/
noncomputable def field (x t : ℝ) : ℂ := s * ∑ m, turn (f.freq (k m)) (a m) (b m) t * Complex.exp (Complex.I * k m * x)
/-- `pi`. -/
noncomputable def rate (x t : ℝ) : ℂ := s * ∑ m, push (f.freq (k m)) (a m) (b m) t * Complex.exp (Complex.I * k m * x)
noncomputable def slope (x t : ℝ) : ℂ := s * ∑ m, (Complex.I * k m) * turn (f.freq (k m)) (a m) (b m) t * Complex.exp (Complex.I * k m * x)
noncomputable def bend (x t : ℝ) : ℂ := s * ∑ m, (Complex.I * k m) * (Complex.I * k m) * turn (f.freq (k m)) (a m) (b m) t * Complex.exp (Complex.I * k m * x)

lemma wave_slope (q x : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * q * x)) ((Complex.I * q) * Complex.exp (Complex.I * q * x)) x := by
  refine ((((hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * (q : ℂ)))).cexp).congr_deriv ?_
  simp only [id, Complex.ofReal_one, mul_one]; ring

/-- **The field equation**, at every place and time: the second slope in time is `c²` times that in space, less `ω₀²φ`. -/
theorem solves (x t : ℝ) :
    HasDerivAt (fun t => field f k a b s x t) (rate f k a b s x t) t ∧
    HasDerivAt (fun t => rate f k a b s x t) ((f.c ^ 2 : ℝ) * bend f k a b s x t - (f.gap ^ 2 : ℝ) * field f k a b s x t) t ∧
    HasDerivAt (fun x => field f k a b s x t) (slope f k a b s x t) x ∧
    HasDerivAt (fun x => slope f k a b s x t) (bend f k a b s x t) x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (HasDerivAt.fun_sum fun m _ => (turn_moves _ (a m) (b m) t).mul_const _).const_mul s
  · refine ((HasDerivAt.fun_sum fun m _ => (push_moves _ (a m) (b m) t).mul_const _).const_mul s).congr_deriv ?_
    simp only [bend, field, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    have h : ((f.freq (k m) ^ 2 : ℝ) : ℂ) = (((f.c * k m) ^ 2 + f.gap ^ 2 : ℝ) : ℂ) := by rw [freq_sq]
    rw [h]; push_cast
    linear_combination (-(s * (f.c : ℂ) ^ 2 * (k m : ℂ) ^ 2 * turn (f.freq (k m)) (a m) (b m) t * Complex.exp (Complex.I * k m * x))) * Complex.I_sq
  · refine ((HasDerivAt.fun_sum fun m _ => (wave_slope (k m) x).const_mul (turn (f.freq (k m)) (a m) (b m) t)).const_mul s).congr_deriv ?_
    simp only [slope]; congr 1; exact sum_congr rfl fun m _ => by ring
  · refine ((HasDerivAt.fun_sum fun m _ => (wave_slope (k m) x).const_mul (Complex.I * k m * turn (f.freq (k m)) (a m) (b m) t)).const_mul s).congr_deriv ?_
    simp only [bend]; congr 1; exact sum_congr rfl fun m _ => by ring

section Grid

variable (g : Grid)

/-- Two waves of the grid have nothing in common, unless they are the same. -/
lemma apart (p q : Fin g.n) : ∑ l, Complex.exp (Complex.I * g.k p * g.x l) * Complex.exp (-(Complex.I * g.k q * g.x l)) = if p = q then (g.n : ℂ) else 0 := by
  have h : ∀ l, Complex.exp (Complex.I * g.k p * g.x l) * Complex.exp (-(Complex.I * g.k q * g.x l))
      = Complex.exp (Complex.I * g.k p * g.x₀) * Complex.exp (-(Complex.I * g.k q * g.x₀)) *
        (Complex.exp (2 * Real.pi * Complex.I * (l : ℕ) * ((src p : Fin g.n) : ℕ) / g.n) * Complex.exp (-(2 * Real.pi * Complex.I * (l : ℕ) * ((src q : Fin g.n) : ℕ) / g.n))) := fun l => by
    have hq := congrArg (fun z => z⁻¹) (g.exp_kx q l)
    simp only [mul_inv, ← Complex.exp_neg] at hq
    rw [g.exp_kx p l, hq]; ring
  simp_rw [h]
  rw [← mul_sum, sum_rows g.n_pos.ne']
  by_cases hpq : p = q
  · rw [ite_eq_left (by rw [hpq]), ite_eq_left hpq, hpq, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  · rw [ite_eq_right (fun h => hpq (src_injective h)), ite_eq_right hpq, mul_zero]

/-- `fromK` and then `toK` changes nothing either. -/
lemma toK_fromK (u : Fin g.n → ℂ) : g.toK (g.fromK u) = u := by
  funext m
  have hs : ((√(2 * Real.pi) : ℝ) : ℂ) * (√(2 * Real.pi) : ℝ) = 2 * Real.pi := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have hs0 : ((√(2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.two_pi_pos).ne'
  have hn : (g.n : ℂ) ≠ 0 := by exact_mod_cast g.n_pos.ne'
  have hL : (g.L : ℂ) ≠ 0 := by exact_mod_cast g.L_pos.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : ∀ j, g.fromK u j * Complex.exp (-(Complex.I * g.k m * g.x j))
      = (g.dk / √(2 * Real.pi) : ℝ) * ∑ p, u p * (Complex.exp (Complex.I * g.k p * g.x j) * Complex.exp (-(Complex.I * g.k m * g.x j))) := fun j => by
    rw [Sums.fromK_eq, mul_assoc, sum_mul]
    exact congrArg _ (sum_congr rfl fun p _ => mul_assoc _ _ _)
  rw [Grid.toK_eq]
  simp_rw [h]
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, apart, mul_ite, mul_zero]
  rw [sum_ite_eq', ite_eq_left (mem_univ m), Grid.dk, Grid.dx]
  push_cast
  field_simp
  rw [sq, hs]

/-- What `evolve` gives at the points of the grid is `field` there. -/
theorem evolve_eq (φ ϖ : Fin g.n → ℂ) (t : ℝ) (j : Fin g.n) :
    g.fromK (fun m => turn (f.freq (g.k m)) (g.toK φ m) (g.toK ϖ m) t) j
      = field f g.k (g.toK φ) (g.toK ϖ) ((g.dk / √(2 * Real.pi) : ℝ) : ℂ) (g.x j) t := by
  rw [Sums.fromK_eq]; rfl

lemma adds {n : ℕ} {A B C P Q K : Fin n → ℝ} {c o d q : ℝ} (h1 : (∑ m, P m) * q = (∑ j, A j) * d) (h2 : (∑ m, Q m) * q = (∑ j, C j) * d)
    (h3 : (∑ m, K m * Q m) * q = (∑ j, B j) * d) : (∑ j, (A j + c * B j + o * C j) / 2) * d = (∑ m, (P m + (c * K m + o) * Q m) / 2) * q := by
  simp only [← sum_div, sum_add_distrib, add_mul, mul_assoc c, ← mul_sum]
  linear_combination -(h1 + o * h2 + c * h3) / 2

/-- **The density of `energy` adds up to the energy of the waves**, with `slope` as the code takes it. -/
theorem energy_whole (φ ϖ : Fin g.n → ℂ) :
    (∑ j, (Complex.normSq (ϖ j) + f.c ^ 2 * Complex.normSq (g.fromK (fun m => Complex.I * g.k m * g.toK φ m) j) + f.gap ^ 2 * Complex.normSq (φ j)) / 2) * g.dx
      = (∑ m, (Complex.normSq (g.toK ϖ m) + f.freq (g.k m) ^ 2 * Complex.normSq (g.toK φ m)) / 2) * g.dk := by
  have h1 := g.toK_parseval ϖ
  have h2 := g.toK_parseval φ
  have h3 := g.toK_parseval (g.fromK fun m => Complex.I * g.k m * g.toK φ m)
  rw [toK_fromK] at h3
  simp only [sumSq] at h1 h2 h3
  have e : ∀ m, Complex.normSq (Complex.I * g.k m * g.toK φ m) = g.k m ^ 2 * Complex.normSq (g.toK φ m) := fun m => by
    simp only [map_mul, Complex.normSq_I, Complex.normSq_ofReal]; ring
  simp only [e] at h3
  have := adds (c := f.c ^ 2) (o := f.gap ^ 2) h1 h2 h3
  simp only [freq_sq, mul_pow]
  exact this

end Grid

/-! ### Particles -/

/-- `√(ħ/2ω)`, the place of one quantum. -/
noncomputable def root (w : ℝ) : ℝ := √(f.hbar / 2 / w)

lemma root_sq {w : ℝ} (hw : 0 < w) : 2 * w * root f w ^ 2 = f.hbar := by
  have := f.hbar_pos
  rw [root, Real.sq_sqrt (by positivity)]; field_simp

/-- The part of `ripple` in the wave `k`: `a` is the amplitude there, `b` that of `−k`, from `φ = 2 Re u`. -/
noncomputable def ripplePhi (w : ℝ) (a b : ℂ) : ℂ := root f w * (a + starRingEnd ℂ b)
noncomputable def ripplePi (w : ℝ) (a b : ℂ) : ℂ := root f w * (-Complex.I * w * a + Complex.I * w * starRingEnd ℂ b)

/-- **`quanta` finds the amplitude that `ripple` put in**: `|a|²` particles in the wave. -/
theorem quanta_of {w : ℝ} (hw : 0 < w) (a b : ℂ) :
    (w * ripplePhi f w a b + Complex.I * ripplePi f w a b) * root f w / f.hbar = a := by
  have h : ((2 * w * root f w ^ 2 : ℝ) : ℂ) = f.hbar := by rw [root_sq f hw]
  have hh : (f.hbar : ℂ) ≠ 0 := by exact_mod_cast f.hbar_pos.ne'
  rw [div_eq_iff hh, ← h, ripplePhi, ripplePi]; push_cast
  linear_combination (w * (root f w : ℂ) ^ 2 * (starRingEnd ℂ b - a)) * Complex.I_sq

lemma turned (w t : ℝ) : Complex.exp (-Complex.I * w * t) = (Real.cos (w * t) : ℝ) - Complex.I * (Real.sin (w * t) : ℝ) := by
  rw [show -Complex.I * (w : ℂ) * t = ((-(w * t) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- **The ripple moves as `evolve` says**, if every particle's amplitude turns by `e^{−iωt}`. -/
theorem ripple_turns (w : ℝ) (a b : ℂ) (t : ℝ) :
    ripplePhi f w (a * Complex.exp (-Complex.I * w * t)) (b * Complex.exp (-Complex.I * w * t)) = turn w (ripplePhi f w a b) (ripplePi f w a b) t ∧
    ripplePi f w (a * Complex.exp (-Complex.I * w * t)) (b * Complex.exp (-Complex.I * w * t)) = push w (ripplePhi f w a b) (ripplePi f w a b) t := by
  have s : ((w : ℝ) : ℂ) * (over w t : ℝ) = (Real.sin (w * t) : ℝ) := by rw [← mul_over]; push_cast; ring
  rw [turned]
  simp only [ripplePhi, ripplePi, turn, push, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
  constructor
  · linear_combination ((root f w : ℂ) * Complex.I * (a - starRingEnd ℂ b)) * s
  · push_cast; linear_combination ((root f w : ℂ) * w * (Complex.sin (w * t)) * (a + starRingEnd ℂ b)) * Complex.I_sq

/-- The energy that a ripple has in the waves `k` and `−k` together is `ħω` for each of its particles. -/
theorem ripple_energy {w : ℝ} (hw : 0 < w) (a b : ℂ) :
    (Complex.normSq (ripplePi f w a b) + w ^ 2 * Complex.normSq (ripplePhi f w a b)) / 2 + (Complex.normSq (ripplePi f w b a) + w ^ 2 * Complex.normSq (ripplePhi f w b a)) / 2
      = f.hbar * w * (Complex.normSq a + Complex.normSq b) := by
  have h := root_sq f hw
  simp only [ripplePhi, ripplePi, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  rw [← h]; ring

/-- So does one particle: the three parts of `particle`'s density, wave by wave. -/
theorem particle_energy {k : ℝ} (h : 0 < f.m ∨ k ≠ 0) (a : ℂ) :
    Complex.normSq (f.freq k * (root f (f.freq k) * a)) + Complex.normSq (f.c * k * (root f (f.freq k) * a)) + Complex.normSq (f.gap * (root f (f.freq k) * a))
      = f.hbar * f.freq k * Complex.normSq a := by
  have r := root_sq f (freq_pos f h)
  have q := freq_sq f k
  simp only [map_mul, Complex.normSq_ofReal]
  linear_combination (f.freq k * Complex.normSq a) * r - (root f (f.freq k) ^ 2 * Complex.normSq a) * q

/-! ### Empty space -/

/-- The energy of a Gaussian of variance `v` in an oscillator without a mass of its own, as each wave is one: half from its slope and half from the spring. -/
noncomputable def still (w v : ℝ) : ℝ := f.hbar ^ 2 / (8 * v) + w ^ 2 * v / 2

lemma still_eq {w v : ℝ} (hv : 0 < v) : still f w v - f.hbar * w / 2 = (2 * w * v - f.hbar) ^ 2 / (8 * v) := by rw [still]; field_simp; ring

/-- **No wave comes to rest**: `ħω/2` is the least. -/
theorem least (w : ℝ) {v : ℝ} (hv : 0 < v) : f.hbar * w / 2 ≤ still f w v := by
  have := still_eq f (w := w) hv
  have : 0 ≤ (2 * w * v - f.hbar) ^ 2 / (8 * v) := by positivity
  linarith

/-- Only the spread that `sample` gives a wave has as little. -/
theorem least_iff {w v : ℝ} (hw : 0 < w) (hv : 0 < v) : still f w v = f.hbar * w / 2 ↔ v = root f w ^ 2 := by
  have e := still_eq f (w := w) hv
  have r := root_sq f hw
  rw [← sub_eq_zero, e, div_eq_zero_iff, or_iff_left (by positivity), sq_eq_zero_iff, sub_eq_zero, ← r]
  constructor
  · intro h; exact mul_left_cancel₀ (by positivity) h
  · intro h; rw [h]

section Vacuum

variable (g : Grid) (r : Fin g.n → ℝ)

/-- What `sample` makes of the number at the point `l`, seen at the point `j`. `r` is `√(ħ/2ω)` for each wave, 0 for one that is left out. -/
noncomputable def share (j l : Fin g.n) : ℂ := g.fromK (fun m => r m * g.toK (Pi.single l 1) m) j / (√g.dx : ℝ)

/-- `correlation`, before the real part is taken. -/
noncomputable def alike (d : Fin g.n) : ℂ := g.fromK (fun m => (r m : ℂ) ^ 2 * Complex.exp (-(Complex.I * g.k m * g.x₀))) d / (√(2 * Real.pi) : ℝ)

/-- `correlation` is the sum over waves of `spec/api.md`. -/
theorem correlation_eq (d : Fin g.n) : alike g r d = (1 / g.L : ℝ) * ∑ m, (r m : ℂ) ^ 2 * Complex.exp (Complex.I * g.k m * (g.dx * (d : ℕ))) := by
  have hs : ((√(2 * Real.pi) : ℝ) : ℂ) * (√(2 * Real.pi) : ℝ) = 2 * Real.pi := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have hs0 : ((√(2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by have : √(2 * Real.pi) ≠ 0 := by positivity
                                                  exact_mod_cast this
  have hL : (g.L : ℂ) ≠ 0 := by exact_mod_cast g.L_pos.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : ∀ m, (r m : ℂ) ^ 2 * Complex.exp (-(Complex.I * g.k m * g.x₀)) * Complex.exp (Complex.I * g.k m * g.x d)
      = (r m : ℂ) ^ 2 * Complex.exp (Complex.I * g.k m * (g.dx * (d : ℕ))) := fun m => by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; simp only [Grid.x]; push_cast; ring
  rw [alike, Sums.fromK_eq]
  simp_rw [e]
  rw [mul_div_right_comm]; congr 1
  rw [Grid.dk]; push_cast
  rw [div_div, hs]; field_simp

/-- **What `sample` makes of independent normal numbers has the correlations of the vacuum**: the covariance of two points is `Σ share · share*` over the numbers, and that is
`1/L Σ ħ/2ω e^{ik(x_i − x_j)}`. -/
theorem sample_spread (i j : Fin g.n) :
    ∑ l, share g r i l * starRingEnd ℂ (share g r j l) = (1 / g.L : ℝ) * ∑ m, (r m : ℂ) ^ 2 * Complex.exp (Complex.I * g.k m * (g.x i - g.x j)) := by
  have hdx := g.dx_pos
  have hn : (g.n : ℂ) ≠ 0 := by exact_mod_cast g.n_pos.ne'
  have hL : (g.L : ℂ) ≠ 0 := by exact_mod_cast g.L_pos.ne'
  have hroot : ((√g.dx : ℝ) : ℂ) * (√g.dx : ℝ) = g.dx := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdx.le]
  have hroot0 : ((√g.dx : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hdx).ne'
  have hs : ((√(2 * Real.pi) : ℝ) : ℂ) * (√(2 * Real.pi) : ℝ) = 2 * Real.pi := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have hs0 : ((√(2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by have : √(2 * Real.pi) ≠ 0 := by positivity
                                                  exact_mod_cast this
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have S : ∀ i l, share g r i l = (1 / (g.n * √g.dx) : ℝ) * ∑ m, (r m : ℂ) * Complex.exp (Complex.I * g.k m * g.x i) * Complex.exp (-(Complex.I * g.k m * g.x l)) := fun i l => by
    have t : ∀ m, g.toK (Pi.single l 1) m = (g.dx / √(2 * Real.pi) : ℝ) * Complex.exp (-(Complex.I * g.k m * g.x l)) := fun m => by
      rw [Grid.toK_eq, sum_eq_single l (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul]) (fun h => absurd (mem_univ l) h), Pi.single_eq_same, one_mul]
    rw [share, Sums.fromK_eq]
    simp_rw [t]
    rw [mul_sum, mul_sum, sum_div]
    refine sum_congr rfl fun m _ => ?_
    rw [Grid.dk, Grid.dx] at *
    push_cast
    field_simp
    rw [show ((√(2 * Real.pi) : ℝ) : ℂ) ^ 2 = 2 * Real.pi by rw [sq, hs]]
  have C : ∀ j l, starRingEnd ℂ (share g r j l) = (1 / (g.n * √g.dx) : ℝ) * ∑ m, (r m : ℂ) * Complex.exp (-(Complex.I * g.k m * g.x j)) * Complex.exp (Complex.I * g.k m * g.x l) := fun j l => by
    rw [S, map_mul, map_sum, Complex.conj_ofReal]
    refine congrArg _ (sum_congr rfl fun m _ => ?_)
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_mul, neg_neg]
  have D : ∀ l, share g r i l * starRingEnd ℂ (share g r j l) = ((1 / (g.n * √g.dx) : ℝ) : ℂ) ^ 2 * ∑ p, ∑ q,
      ((r p : ℂ) * r q * Complex.exp (Complex.I * g.k q * g.x i) * Complex.exp (-(Complex.I * g.k p * g.x j))) *
        (Complex.exp (Complex.I * g.k p * g.x l) * Complex.exp (-(Complex.I * g.k q * g.x l))) := fun l => by
    rw [S, C, sum_comm, mul_mul_mul_comm, sum_mul_sum, ← sq]
    exact congrArg _ (sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring)
  simp_rw [D]
  rw [← mul_sum, sum_comm]
  have F : ∀ p, ∑ l, ∑ q, ((r p : ℂ) * r q * Complex.exp (Complex.I * g.k q * g.x i) * Complex.exp (-(Complex.I * g.k p * g.x j))) *
        (Complex.exp (Complex.I * g.k p * g.x l) * Complex.exp (-(Complex.I * g.k q * g.x l))) = g.n * ((r p : ℂ) ^ 2 * Complex.exp (Complex.I * g.k p * (g.x i - g.x j))) := fun p => by
    rw [sum_comm]
    simp_rw [← mul_sum, apart, mul_ite, mul_zero]
    rw [sum_ite_eq, ite_eq_left (mem_univ p), mul_sub, Complex.exp_sub, Complex.exp_neg]
    ring
  simp_rw [F]
  rw [← mul_sum, ← mul_assoc]; congr 1
  push_cast
  have hn' : ((√g.dx : ℝ) : ℂ) ^ 2 = g.L / g.n := by rw [sq, hroot, Grid.dx]; push_cast; ring
  rw [div_pow, mul_pow, hn']; field_simp

/-- `zero_point`. -/
noncomputable def atRest : ℝ := f.hbar / 2 * ∑ m, f.freq (g.k m)

lemma below_middle (h : ℕ) : ∑ i ∈ range h, ((h : ℝ) - i) = h * (h + 1) / 2 := by
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have : ∑ i ∈ range h, (i : ℝ) = h * (h - 1) / 2 := by
    induction h with
    | zero => simp
    | succ h ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [this]; ring

/-- **The energy at rest has no end**: on a line of a given length it grows at least as the square of the number of points. -/
theorem rest_grows : f.hbar * f.c * g.dk * ((g.n / 2 : ℕ) * ((g.n / 2 : ℕ) + 1)) / 4 ≤ atRest f g := by
  have hc := f.c_pos; have hh := f.hbar_pos; have hd := g.dk_pos
  have h1 : ∑ i ∈ range (g.n / 2), (((g.n / 2 : ℕ) : ℝ) - i) * g.dk * f.c ≤ ∑ m, f.freq (g.k m) := by
    have e : ∀ m : Fin g.n, f.freq (g.k m) = (fun i : ℕ => f.freq (((i : ℝ) - (g.n / 2 : ℕ)) * g.dk)) m := fun m => rfl
    simp_rw [e]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f.freq (((i : ℝ) - (g.n / 2 : ℕ)) * g.dk))]
    refine le_trans (sum_le_sum fun i hi => ?_) (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_le_self g.n 2)) fun i _ _ => freq_nonneg f _)
    refine le_trans (le_of_eq ?_) (light_le f _)
    have hi' : (i : ℝ) ≤ ((g.n / 2 : ℕ) : ℝ) := by exact_mod_cast (mem_range.1 hi).le
    rw [abs_mul, abs_of_pos hd, abs_of_nonpos (by linarith)]; ring
  rw [← sum_mul, ← sum_mul, below_middle] at h1
  rw [atRest]
  calc _ = f.hbar / 2 * (((g.n / 2 : ℕ) : ℝ) * ((g.n / 2 : ℕ) + 1) / 2 * g.dk * f.c) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end Vacuum

/-! ### Real balls on springs -/

/-- `ω` for balls `d` apart, each joined to its neighbours and to its own place. -/
noncomputable def chain (d k : ℝ) : ℝ := √((2 * f.c / d * Real.sin (k * d / 2)) ^ 2 + f.gap ^ 2)

/-- **The waves of the chain swing by themselves**: what the springs do to the ball `j` of a wave is `−chain²` times its place. -/
theorem chain_moves (d k : ℝ) (j : ℤ) :
    let φ : ℤ → ℂ := fun j => Complex.exp (Complex.I * k * (j * d))
    (f.c ^ 2 / d ^ 2 : ℝ) * (φ (j + 1) - 2 * φ j + φ (j - 1)) - (f.gap ^ 2 : ℝ) * φ j = -(chain f d k ^ 2 : ℝ) * φ j := by
  intro φ
  have h1 : φ (j + 1) = φ j * Complex.exp ((k * d : ℝ) * Complex.I) := by simp only [φ, ← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : φ (j - 1) = φ j * Complex.exp (-(k * d : ℝ) * Complex.I) := by simp only [φ, ← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : Complex.exp ((k * d : ℝ) * Complex.I) + Complex.exp (-(k * d : ℝ) * Complex.I) = (2 * Real.cos (k * d) : ℝ) := by
    rw [← Complex.two_cos, ← Complex.ofReal_cos]; push_cast; ring
  have h4 : Real.cos (k * d) = 1 - 2 * Real.sin (k * d / 2) ^ 2 := by
    rw [show k * d = 2 * (k * d / 2) by ring, Real.cos_two_mul, Real.cos_sq']; ring_nf
  have h5 : chain f d k ^ 2 = (2 * f.c / d * Real.sin (k * d / 2)) ^ 2 + f.gap ^ 2 := Real.sq_sqrt (by positivity)
  rw [h1, h2, h5]
  rw [h4] at h3
  push_cast at h3 ⊢
  linear_combination (φ j * ((f.c : ℂ) ^ 2 / (d : ℂ) ^ 2)) * h3

/-- Without a mass a wave of the chain, shorter than none and longer than two balls, travels at `c cos(kd/2)`. -/
theorem chain_slope (h : f.m = 0) {d k : ℝ} (hd : 0 < d) (h0 : 0 < k * d) (h1 : k * d < 2 * Real.pi) : HasDerivAt (chain f d) (f.c * Real.cos (k * d / 2)) k := by
  have hg : f.gap = 0 := by rw [gap, h, zero_mul, zero_div]
  have hc := f.c_pos
  have hs : 0 < Real.sin (k * d / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hin : HasDerivAt (fun k => 2 * f.c / d * Real.sin (k * d / 2)) (f.c * Real.cos (k * d / 2)) k := by
    refine ((((hasDerivAt_id k).mul_const d).div_const 2).sin.const_mul (2 * f.c / d)).congr_deriv ?_
    simp only [id]; field_simp
  refine hin.congr_of_eventuallyEq ?_
  have : ∀ᶠ q in nhds k, 0 < Real.sin (q * d / 2) :=
    (Continuous.continuousAt (by fun_prop : Continuous fun q : ℝ => Real.sin (q * d / 2))).eventually (lt_mem_nhds hs)
  filter_upwards [this] with q hq
  rw [chain, hg, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]

/-- **So even without a mass it is slower than light.** -/
theorem chain_slower {d k : ℝ} (h0 : 0 < k * d) (h1 : k * d ≤ Real.pi) : f.c * Real.cos (k * d / 2) < f.c := by
  have : Real.cos (k * d / 2) < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by linarith)
  nlinarith [f.c_pos]

/-- No wave of the chain swings faster than the field's. -/
theorem chain_below {d : ℝ} (hd : 0 < d) (k : ℝ) : chain f d k ≤ f.freq k := by
  refine Real.sqrt_le_sqrt (add_le_add_left ?_ _)
  have h : |Real.sin (k * d / 2)| ≤ |k * d / 2| := Real.abs_sin_le_abs
  rw [sq_le_sq, abs_mul, abs_mul, abs_of_pos f.c_pos, abs_of_pos (by have := f.c_pos; positivity : 0 < 2 * f.c / d)]
  calc _ ≤ 2 * f.c / d * |k * d / 2| := mul_le_mul_of_nonneg_left h (by have := f.c_pos; positivity)
    _ = _ := by rw [abs_div, abs_mul, abs_of_pos hd, abs_two]; field_simp

end QMKitChecks.Field
