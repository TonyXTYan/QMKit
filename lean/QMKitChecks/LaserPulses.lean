/-
The laser lab in pulses, `demos/parts/pulses.js`: what a giant pulse leaves of the gain, the pulse of a laser whose modes run in step, and the comb.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A laser in pulses

**Held back and let go.** The gain `y` is counted against threshold.

* `left_once` : a pulse that finds the gain `g > 1` leaves exactly one `f` with `0 < f < 1` and `g − f = ln(g/f)`, which is where `left` ends.
* `left_less` : the more it finds, the less it leaves.
* `one_rhythm` : so there is at most one excitation to which a laser that is let go again and again returns, and `giant` looks for it by halving.
* `burst_right` : `strong` goes with the gain as the two rate equations say, and `burst_top` : it is highest where the gain is that of threshold.

**Modes in step.** `pulse β T t = sech(t/T)^(1 + iβ)`.

* `pulse_bends` : its second derivative is `((1 + iβ)² − (1 + iβ)(2 + iβ) sech²)/T²` times itself.
* `haus` : hence it comes back to itself, but for one factor, if `(D_g + iD)(1 + iβ)(2 + iβ)/T² = q/2 − iφ`, the equation of `locked`.
* `soliton` : without a filter and without a locker that is `|D₂| = φT²`. `plain` : without dispersion and phase it is `T² = 4D_g/q`.
* `chirp_right` : both roots that `chirp` has give the angle asked for. `half_wide` : the spectrum is down to half where `wide` says.

**The comb.** `doubled` : twice line `n` lies above line `2n` by the offset. `counted` : the offset and the spacing give every line.
-/

namespace QMKitChecks.LaserPulses

open Complex Set
open scoped Real

/-! ## Held back and let go -/

/-- `y − ln y`, which is the same before and after a pulse. -/
noncomputable def kept (y : ℝ) : ℝ := y - Real.log y

theorem kept_slope {y : ℝ} (hy : y ≠ 0) : HasDerivAt kept (1 - y⁻¹) y := (hasDerivAt_id y).sub (Real.hasDerivAt_log hy)

theorem kept_falls : StrictAntiOn kept (Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
  · exact fun y hy => (kept_slope hy.1.ne').continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    rw [(kept_slope hy.1.ne').deriv, sub_neg]
    exact (one_lt_inv₀ hy.1).2 hy.2

theorem kept_rises : StrictMonoOn kept (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 1)
  · exact fun y hy => (kept_slope (by linarith [mem_Ici.1 hy] : y ≠ 0)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have h : (1 : ℝ) < y := hy
    rw [(kept_slope (by linarith)).deriv, sub_pos]
    exact inv_lt_one_of_one_lt₀ h

/-- A pulse leaves exactly one share of the gain. -/
theorem left_once {g : ℝ} (hg : 1 < g) : ∃! f, f ∈ Ioo (0 : ℝ) 1 ∧ g - f = Real.log (g / f) := by
  have hg0 : 0 < g := by linarith
  have same : ∀ f, 0 < f → (g - f = Real.log (g / f) ↔ kept f = kept g) := by
    intro f hf
    rw [Real.log_div hg0.ne' hf.ne', kept, kept]
    constructor <;> intro h <;> linarith
  have h1 : kept 1 < kept g := kept_rises (mem_Ici.2 le_rfl) (mem_Ici.2 hg.le) hg
  -- Far enough down `kept` is above anything: at `e^(−kept g)` it is more than `kept g`.
  set a := Real.exp (-kept g) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have hk : 1 < kept g := by simpa [kept] using h1
  have ha1 : a < 1 := by rw [ha, Real.exp_lt_one_iff]; linarith
  have hfar : kept g < kept a := by
    have : kept a = a + kept g := by rw [kept, ha, Real.log_exp]; ring
    linarith
  have hc : ContinuousOn kept (Icc a 1) := fun y hy => (kept_slope (by linarith [hy.1] : y ≠ 0)).continuousAt.continuousWithinAt
  obtain ⟨f, hf, hfe⟩ := intermediate_value_Icc' ha1.le hc ⟨h1.le, hfar.le⟩
  have hf0 : 0 < f := lt_of_lt_of_le ha0 hf.1
  have hf1 : f < 1 := lt_of_le_of_ne hf.2 (by rintro rfl; exact absurd hfe h1.ne)
  refine ⟨f, ⟨⟨hf0, hf1⟩, (same f hf0).2 hfe⟩, ?_⟩
  rintro e ⟨⟨he0, he1⟩, hee⟩
  exact kept_falls.injOn ⟨he0, he1.le⟩ ⟨hf0, hf1.le⟩ (((same e he0).1 hee).trans hfe.symm)

/-- The more gain a pulse finds, the less it leaves. -/
theorem left_less {g g' f f' : ℝ} (hg : 1 < g) (h : g < g') (hf : f ∈ Ioc (0 : ℝ) 1) (hf' : f' ∈ Ioc (0 : ℝ) 1) (e : kept f = kept g) (e' : kept f' = kept g') : f' < f := by
  by_contra hn
  have h1 : kept f' ≤ kept f := kept_falls.antitoneOn hf hf' (not_lt.1 hn)
  have h2 : kept g < kept g' := kept_rises (mem_Ici.2 hg.le) (mem_Ici.2 (hg.trans h).le) h
  linarith

/-- What a wait makes of what a pulse left, `r − (r − leaves x)·fades`, comes back to the same excitation for at most one `x`, since `leaves` never rises. -/
theorem one_rhythm {leaves : ℝ → ℝ} (hl : Antitone leaves) {r fades : ℝ} (hf : 0 ≤ fades) {x y : ℝ} (hx : r - (r - leaves x) * fades = x) (hy : r - (r - leaves y) * fades = y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · nlinarith [hl h.le, mul_le_mul_of_nonneg_right (hl h.le) hf]
  · exact h
  · nlinarith [hl h.le, mul_le_mul_of_nonneg_right (hl h.le) hf]

/-- `strong`: the light when the gain has come down from `g` to `y`. `b` stands for `τ/(kτ')`. -/
noncomputable def strong (b g y : ℝ) : ℝ := b * (g - y - Real.log (g / y))

/-- With no pump in so short a time, `dy/dt = −kys/τ` and `ds/dt = (y − 1)s/τ'`. So the light has to go with the gain by `ds/dy = −b(y − 1)/y`, and it does. -/
theorem burst_right {b g y : ℝ} (hg : 0 < g) (hy : 0 < y) : HasDerivAt (strong b g) (-b * (y - 1) / y) y := by
  have h : HasDerivAt (fun z => b * (g - z - (Real.log g - Real.log z))) (b * (0 - 1 - (0 - y⁻¹))) y :=
    ((((hasDerivAt_const y g).sub (hasDerivAt_id y)).sub ((hasDerivAt_const y (Real.log g)).sub (Real.hasDerivAt_log hy.ne'))).const_mul b)
  have e : strong b g =ᶠ[nhds y] fun z => b * (g - z - (Real.log g - Real.log z)) := by
    filter_upwards [lt_mem_nhds hy] with z hz
    rw [strong, Real.log_div hg.ne' (ne_of_gt hz)]
  exact (h.congr_of_eventuallyEq e).congr_deriv (by field_simp; ring)

/-- The rate equations themselves give that slope. -/
theorem burst_rates {k τ τ' s y : ℝ} (hk : k ≠ 0) (hτ : τ ≠ 0) (hτ' : τ' ≠ 0) (hs : s ≠ 0) (hy : y ≠ 0) : ((y - 1) * s / τ') / (-k * y * s / τ) = -(τ / (k * τ')) * (y - 1) / y := by
  field_simp

/-- The light is strongest where the gain is that of threshold. -/
theorem burst_top {b g y : ℝ} (hb : 0 ≤ b) (hg : 0 < g) (hy : 0 < y) : strong b g y ≤ strong b g 1 := by
  rw [strong, strong, Real.log_div hg.ne' hy.ne', div_one]
  have := Real.log_le_sub_one_of_pos hy
  exact mul_le_mul_of_nonneg_left (by linarith) hb

/-! ## Modes in step -/

/-- `sech(t/T)^(1 + iβ)`. -/
noncomputable def pulse (β T t : ℝ) : ℂ := cexp (-(1 + β * I) * (Real.log (Real.cosh (t / T)) : ℝ))

/-- `tanh` and `sech²` of `t/T`. -/
noncomputable def th (T t : ℝ) : ℝ := Real.sinh (t / T) / Real.cosh (t / T)

theorem th_sq (T t : ℝ) : 1 - th T t ^ 2 = (Real.cosh (t / T))⁻¹ ^ 2 := by
  have h := (Real.cosh_pos (t / T)).ne'
  rw [th]; field_simp; linarith [Real.cosh_sq (t / T)]

theorem log_cosh_slope (T t : ℝ) : HasDerivAt (fun x => Real.log (Real.cosh (x / T))) (th T t / T) t := by
  have h := (((hasDerivAt_id t).div_const T).cosh).log (Real.cosh_pos (id t / T)).ne'
  exact h.congr_deriv (by simp only [id, th]; ring)

theorem th_slope (T t : ℝ) : HasDerivAt (th T) ((1 - th T t ^ 2) / T) t := by
  have hc := (Real.cosh_pos (t / T)).ne'
  have h := (((hasDerivAt_id t).div_const T).sinh).div (((hasDerivAt_id t).div_const T).cosh) (Real.cosh_pos (id t / T)).ne'
  refine h.congr_deriv ?_
  simp only [id, th]
  field_simp

theorem pulse_slope (β T t : ℝ) : HasDerivAt (pulse β T) (-(1 + β * I) * (th T t / T : ℝ) * pulse β T t) t := by
  have h := (((log_cosh_slope T t).ofReal_comp).const_mul (-(1 + β * I))).cexp
  exact h.congr_deriv (by rw [pulse]; ring)

theorem pulse_bends (β T t : ℝ) (hT : T ≠ 0) :
    HasDerivAt (fun x => -(1 + β * I) * (th T x / T : ℝ) * pulse β T x) (((1 + β * I) ^ 2 - (1 + β * I) * (2 + β * I) * (1 - th T t ^ 2 : ℝ)) / T ^ 2 * pulse β T t) t := by
  have h1 : HasDerivAt (fun x => ((th T x / T : ℝ) : ℂ)) (((1 - th T t ^ 2) / T / T : ℝ) : ℂ) t := ((th_slope T t).div_const T).ofReal_comp
  have h := (h1.const_mul (-(1 + β * I))).mul (pulse_slope β T t)
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

/-- `|pulse|² = sech²`. -/
theorem pulse_sq (β T t : ℝ) : normSq (pulse β T t) = 1 - th T t ^ 2 := by
  have hc := Real.cosh_pos (t / T)
  rw [th_sq, normSq_eq_norm_sq, pulse, Complex.norm_exp]
  have : (-(1 + β * I) * (Real.log (Real.cosh (t / T)) : ℝ)).re = -Real.log (Real.cosh (t / T)) := by simp
  rw [this, Real.exp_neg, Real.exp_log hc]

/-- Haus's equation for a round trip: what dispersion, filter, locker and the crystal's push on the phase do to this pulse is to multiply it by one number, `(D_g + iD)(1 + iβ)²/T²`. The code solves the condition. -/
theorem haus {β T filter D q φ : ℝ} (h : (filter + D * I) * ((1 + β * I) * (2 + β * I)) / T ^ 2 = (q / 2 - φ * I : ℂ)) (t : ℝ) :
    (filter + D * I) * (((1 + β * I) ^ 2 - (1 + β * I) * (2 + β * I) * (1 - th T t ^ 2 : ℝ)) / T ^ 2 * pulse β T t) + (q / 2 - φ * I) * (normSq (pulse β T t) : ℝ) * pulse β T t
      = (filter + D * I) * (1 + β * I) ^ 2 / T ^ 2 * pulse β T t := by
  rw [pulse_sq, ← h]
  ring

/-- No filter and no locker: the soliton, for dispersion of the other sign than the push. `D` is half the dispersion of a round trip. -/
theorem soliton {T D φ : ℝ} (hT : T ≠ 0) (h : -(2 * D) = φ * T ^ 2) : ((0 : ℝ) + D * I) * ((1 + (0 : ℝ) * I) * (2 + (0 : ℝ) * I)) / T ^ 2 = (((0 : ℝ) : ℂ) / 2 - φ * I : ℂ) := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have h' : -(2 * (D : ℂ)) = φ * T ^ 2 := by exact_mod_cast h
  push_cast
  field_simp
  linear_combination -2 * I * h'

/-- No dispersion and no push: the filter and the locker alone. -/
theorem plain {T filter q : ℝ} (hT : T ≠ 0) (h : 4 * filter = q * T ^ 2) : (filter + (0 : ℝ) * I) * ((1 + (0 : ℝ) * I) * (2 + (0 : ℝ) * I)) / T ^ 2 = (q / 2 - (0 : ℝ) * I : ℂ) := by
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  have h' : 4 * (filter : ℂ) = q * T ^ 2 := by exact_mod_cast h
  push_cast
  field_simp
  linear_combination h'

/-- `(1 + iβ)(2 + iβ)` has the parts `2 − β²` and `3β`, and both roots of the code have `2 − β² = 3cβ`, where `c` is the cotangent of the angle asked for. -/
theorem chirp_right (c : ℝ) {β : ℝ} (hβ : β = -(3 / 2) * c + √(9 / 4 * c ^ 2 + 2) ∨ β = -(3 / 2) * c - √(9 / 4 * c ^ 2 + 2)) :
    ((1 + β * I) * (2 + β * I)).re = 2 - β ^ 2 ∧ ((1 + β * I) * (2 + β * I)).im = 3 * β ∧ 2 - β ^ 2 = c * (3 * β) := by
  have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 9 / 4 * c ^ 2 + 2)
  refine ⟨by simp; ring, by simp; ring, ?_⟩
  rcases hβ with rfl | rfl <;> nlinarith

/-- The spectrum `(1 + ch)/(cosh πωT + ch)` is a half exactly where `cosh πωT = 2 + ch`. `ch` is `cosh πβ`. -/
theorem half_wide {ch x : ℝ} (hc : 0 < ch) : (1 + ch) / (Real.cosh x + ch) = 1 / 2 ↔ Real.cosh x = 2 + ch := by
  have := Real.cosh_pos x
  rw [div_eq_div_iff (by positivity) two_ne_zero]
  constructor <;> intro h <;> linarith

/-! ## The comb -/

/-- Line `n` of a comb. -/
def line (spacing offset : ℝ) (n : ℤ) : ℝ := n * spacing + offset

theorem doubled (spacing offset : ℝ) (n : ℤ) : 2 * line spacing offset n - line spacing offset (2 * n) = offset := by
  simp only [line]; push_cast; ring

/-- Two lines and how many lie between them give the spacing and the offset, hence all. -/
theorem counted {a b c d : ℝ} {n m : ℤ} (hn : n ≠ m) (h1 : line a b n = line c d n) (h2 : line a b m = line c d m) : a = c ∧ b = d := by
  simp only [line] at h1 h2
  have hne : ((n : ℝ) - m) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
  have h : ((n : ℝ) - m) * (a - c) = 0 := by linear_combination h1 - h2
  have hac : a = c := sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hne)
  subst hac
  exact ⟨rfl, by linarith⟩

end QMKitChecks.LaserPulses
