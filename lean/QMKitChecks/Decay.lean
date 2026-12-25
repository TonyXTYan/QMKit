/-
A level that decays into a band of finite width: `Decay` in `python/qmkit/zeno.py` and in `js/qmkit.js`.
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A decay that starts slowly

The atom leaks into a band whose strength is a Lorentz curve of half-width `width`, its centre `detuning` away. Such a band remembers what it got for a time of
about `1/width`, so it is as good as one more level that leaks. `μ = width − i·detuning` and `D² = μ² − 2·rate·width`, and `amplitude(t)` is worked out from
these.

* `amplitude_moves`, `amplitude_unique` : `amplitude` is the solution of the two equations for the atom and for what sits in the band, and the only one.
  `remembers` : it is that of one equation with a memory, `A'(t) = −(rate·width/2) ∫₀ᵗ e^{−μ(t−s)} A(s) ds`.
* `band_shape` : a memory of this kind is what a Lorentz-shaped band has, and `golden` is its strength where the level lies.
* `second_order`, `amplitude_cosh`, `slow_eq`, `root_free` : the same as one equation of the second order and as the formula of `spec/api.md`; both ways to
  write `a` agree, and it does not matter which root `D` is.
* `survival_ge`, `survival_le`, `zeno_time_eq` : `survival` falls below 1 by `(t/zeno_time)²` at most, and by just that at first.
* `golden_limit` : as the band gets wider and its centre goes out in step, what is left is `e^{−golden·t}`.
-/

namespace QMKitChecks.Decay

open Complex Filter Topology MeasureTheory Set

/-! ### What the code works out -/

/-- What `_fraction` stands for: `(1 − e^{−x})/x`, and 1 at 0. -/
noncomputable def fraction (x : ℂ) : ℂ := if x = 0 then 1 else (1 - exp (-x)) / x

/-- `μ = width − i·detuning`. -/
noncomputable def mu (width detuning : ℝ) : ℂ := ⟨width, -detuning⟩

/-- `a` in `_slow`: `(μ − D)/2`, written as a fraction where the decay is slow. -/
noncomputable def slow (μ d : ℂ) (pull : ℝ) : ℂ := if 2 * pull < ‖μ‖ ^ 2 then pull / (μ + d) else (μ - d) / 2

/-- `amplitude(t)`, with `d` for the root `D`. -/
noncomputable def amplitude (μ d : ℂ) (pull t : ℝ) : ℂ := exp (-(slow μ d pull * t)) * (1 + slow μ d pull * t * fraction (d * t))

/-- What sits in the band: `t·(1 − e^{−Dt})/(Dt)·e^{−at}`. -/
noncomputable def band (μ d : ℂ) (pull t : ℝ) : ℂ := t * fraction (d * t) * exp (-(slow μ d pull * t))

/-- `cmath.sqrt(mu * mu - 2 * pull)`. -/
noncomputable def root (μ : ℂ) (pull : ℝ) : ℂ := (μ * μ - 2 * pull) ^ (1 / 2 : ℂ)

theorem root_sq (μ : ℂ) (pull : ℝ) : root μ pull ^ 2 = μ ^ 2 - 2 * pull := by
  rw [root, one_div, ← Nat.cast_ofNat, cpow_nat_inv_pow _ two_ne_zero]; ring

/-- Both ways to write `a` are the same number. -/
theorem slow_eq {μ d : ℂ} {pull : ℝ} (hp : pull ≠ 0) (hd : d ^ 2 = μ ^ 2 - 2 * pull) : slow μ d pull = (μ - d) / 2 := by
  rw [slow]
  split
  · have h : μ + d ≠ 0 := by
      intro h
      have : (pull : ℂ) = 0 := by linear_combination (1 / 2) * hd + (1 / 2) * (μ - d) * h
      exact hp (by exact_mod_cast this)
    rw [div_eq_div_iff h two_ne_zero]; linear_combination hd
  · rfl

/-! ### It solves the equations of the decay -/

theorem exp_line (c : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => exp (-(c * t))) (-c * exp (-(c * t))) t := by
  have h : HasDerivAt (fun t : ℝ => -(c * (t : ℂ))) (-(c * 1)) t := ((hasDerivAt_id t).ofReal_comp.const_mul c).neg
  exact h.cexp.congr_deriv (by ring)

theorem fraction_deriv (d : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ) * fraction (d * t)) (exp (-(d * t))) t ∧ exp (-(d * t)) = 1 - d * (t * fraction (d *
    t)) := by
  have hexp := exp_line d t
  by_cases h : d = 0
  · subst h; simpa [fraction] using (hasDerivAt_id t).ofReal_comp
  · have e : (fun t : ℝ => (t : ℂ) * fraction (d * t)) = fun t : ℝ => (1 - exp (-(d * t))) / d := by
      funext s
      by_cases hs : s = 0
      · subst hs; simp
      · have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
        rw [fraction, ite_eq_right (mul_ne_zero h hs')]; field_simp
    have e1 : (t : ℂ) * fraction (d * t) = (1 - exp (-(d * t))) / d := congrFun e t
    rw [e]
    refine ⟨?_, ?_⟩
    · have := (hexp.const_sub 1).div_const d
      convert this using 1; field_simp
    · rw [e1]; field_simp; ring

/-- **The level and the band**: the level feeds what sits in the band, that feeds back with half of `rate·width`, and leaks out of reach at `width`, while it
turns with the detuning: `A' = −(rate·width/2) B` and `B' = A − μB`. -/
theorem amplitude_moves {μ d : ℂ} {pull : ℝ} (hp : pull ≠ 0) (hd : d ^ 2 = μ ^ 2 - 2 * pull) (t : ℝ) :
    HasDerivAt (amplitude μ d pull) (-(pull / 2) * band μ d pull t) t ∧ HasDerivAt (band μ d pull) (amplitude μ d pull t - μ * band μ d pull t) t := by
  obtain ⟨h1, h2⟩ := fraction_deriv d t
  have h3 := exp_line (slow μ d pull) t
  have ha := slow_eq hp hd
  have h4 := h1.mul h3
  have h5 := h3.mul ((h1.const_mul (slow μ d pull)).const_add 1)
  constructor
  · have e : amplitude μ d pull = (fun t : ℝ => exp (-(slow μ d pull * t))) * fun t : ℝ => 1 + slow μ d pull * (t * fraction (d * t)) := by
      funext s; simp only [amplitude, Pi.mul_apply]; ring
    rw [e]
    refine h5.congr_deriv ?_
    rw [h2, band, ha]
    linear_combination ((1 / 4) * exp (-((μ - d) / 2 * t)) * (t * fraction (d * t))) * hd
  · have e : band μ d pull = (fun t : ℝ => (t : ℂ) * fraction (d * t)) * fun t : ℝ => exp (-(slow μ d pull * t)) := by
      funext s; simp only [band, Pi.mul_apply]
    rw [e]
    refine h4.congr_deriv ?_
    rw [h2, Pi.mul_apply, amplitude, ha]; ring

theorem amplitude_start (μ d : ℂ) (pull : ℝ) : amplitude μ d pull 0 = 1 ∧ band μ d pull 0 = 0 := by simp [amplitude, band]

/-- **Nothing else solves them**: whoever starts with an atom that is excited and an empty band gets this amplitude, at all later times. -/
theorem amplitude_unique {μ d : ℂ} {pull : ℝ} (hp : pull ≠ 0) (hd : d ^ 2 = μ ^ 2 - 2 * pull) {A B : ℝ → ℂ}
    (hA : ∀ t, HasDerivAt A (-(pull / 2) * B t) t) (hB : ∀ t, HasDerivAt B (A t - μ * B t) t) (h0 : A 0 = 1) (h1 : B 0 = 0) :
    A = amplitude μ d pull ∧ B = band μ d pull := by
  let L : ℂ × ℂ →L[ℂ] ℂ × ℂ := ((-(pull / 2 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ - μ • ContinuousLinearMap.snd ℂ ℂ ℂ)
  have h : (fun t => (A t, B t)) = fun t => (amplitude μ d pull t, band μ d pull t) := by
    refine ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => univ) (t₀ := 0) (K := ‖L‖₊) (fun _ => L.lipschitzWith.lipschitzOnWith) (fun t => ⟨?_,
      trivial⟩) (fun t => ⟨?_, trivial⟩) ?_
    · convert (hA t).prodMk (hB t) using 1; simp [L]
    · convert (amplitude_moves hp hd t).1.prodMk (amplitude_moves hp hd t).2 using 1; simp [L]
    · simp [h0, h1, amplitude_start μ d pull]
  exact ⟨funext fun t => congrArg Prod.fst (congrFun h t), funext fun t => congrArg Prod.snd (congrFun h t)⟩

/-- It does not matter which of the two roots `D` is. -/
theorem root_free {μ d e : ℂ} {pull : ℝ} (hp : pull ≠ 0) (hd : d ^ 2 = μ ^ 2 - 2 * pull) (he : e ^ 2 = μ ^ 2 - 2 * pull) : amplitude μ d pull =
    amplitude μ e pull :=
  (amplitude_unique hp he (fun t => (amplitude_moves hp hd t).1) (fun t => (amplitude_moves hp hd t).2)
    (amplitude_start μ d pull).1 (amplitude_start μ d pull).2).1

/-- The equation of the second order: `A'' + μA' + (rate·width/2) A = 0`, from rest. -/
theorem second_order {μ d : ℂ} {pull : ℝ} (hp : pull ≠ 0) (hd : d ^ 2 = μ ^ 2 - 2 * pull) (t : ℝ) :
    deriv (deriv (amplitude μ d pull)) t + μ * deriv (amplitude μ d pull) t + pull / 2 * amplitude μ d pull t = 0 ∧ deriv (amplitude μ d pull) 0 = 0 := by
  have h (t : ℝ) := (amplitude_moves hp hd t).1.deriv
  have h' : deriv (amplitude μ d pull) = fun t => -(pull / 2) * band μ d pull t := funext h
  rw [h', ((amplitude_moves hp hd t).2.const_mul _).deriv]
  refine ⟨by ring, by simp [amplitude_start μ d pull]⟩

/-- The form in `spec/api.md`: `e^{−μt/2}(cosh(Dt/2) + (μ/D) sinh(Dt/2))`. -/
theorem amplitude_cosh {μ d : ℂ} {pull : ℝ} (hp : pull ≠ 0) (hd : d ^ 2 = μ ^ 2 - 2 * pull) (h : d ≠ 0) (t : ℝ) :
    amplitude μ d pull t = exp (-(μ * t / 2)) * (cosh (d * t / 2) + μ / d * sinh (d * t / 2)) := by
  have h1 : exp (-((μ - d) / 2 * t)) = exp (-(μ * t / 2)) * exp (d * t / 2) := by rw [← exp_add]; congr 1; ring
  have h2 : exp (-(d * t)) = exp (-(d * t / 2)) * exp (-(d * t / 2)) := by rw [← exp_add]; congr 1; ring
  have h3 : exp (d * t / 2) * exp (-(d * t / 2)) = 1 := by rw [← exp_add]; simp
  have h4 := (fraction_deriv d t).2
  have h5 : t * fraction (d * t) = (1 - exp (-(d * t / 2)) * exp (-(d * t / 2))) / d := by rw [← h2, h4]; field_simp; ring
  rw [amplitude, slow_eq hp hd, h1, mul_assoc ((μ - d) / 2), h5, cosh, sinh]
  generalize exp (d * t / 2) = E at *
  generalize exp (-(d * t / 2)) = F at *
  field_simp
  linear_combination (-(μ - d) * F) * h3

/-! ### The band behind it -/

/-- **One equation with a memory** in place of two: the band gives back at `t` what it got at `s`, less by `e^{−μ(t−s)}`. -/
theorem remembers {μ d : ℂ} {pull : ℝ} (hp : pull ≠ 0) (hd : d ^ 2 = μ ^ 2 - 2 * pull) (t : ℝ) :
    HasDerivAt (amplitude μ d pull) (-∫ s in (0 : ℝ)..t, (pull / 2) * exp (-(μ * (t - s : ℝ))) * amplitude μ d pull s) t := by
  refine (amplitude_moves hp hd t).1.congr_deriv ?_
  have h (s : ℝ) : HasDerivAt (fun s : ℝ => exp (-(-μ * s)) * band μ d pull s) (exp (-(-μ * s)) * amplitude μ d pull s) s :=
    ((exp_line (-μ) s).mul (amplitude_moves hp hd s).2).congr_deriv (by ring)
  have hc : Continuous (amplitude μ d pull) := continuous_iff_continuousAt.2 fun s => (amplitude_moves hp hd s).1.continuousAt
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun s _ => h s) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [(amplitude_start μ d pull).2, mul_zero, sub_zero] at h1
  have h2 : ∀ s : ℝ, (pull / 2 : ℂ) * exp (-(μ * (t - s : ℝ))) * amplitude μ d pull s = pull / 2 * exp (-(μ * t)) * (exp (-(-μ * s)) *
    amplitude μ d pull s) := fun s => by
    have : exp (-(μ * (t - s : ℝ))) = exp (-(μ * t)) * exp (-(-μ * s)) := by rw [← exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  simp only [h2]
  rw [intervalIntegral.integral_const_mul, h1]
  have h3 : exp (-(μ * t)) * exp (-(-μ * t)) = 1 := by rw [← exp_add]; simp
  linear_combination (pull / 2 * band μ d pull t) * h3

/-- `golden`. -/
noncomputable def golden (rate width detuning : ℝ) : ℝ := rate / (1 + (detuning / width) ^ 2)

/-- **The strength of the band** at the distance `ω` from the level, from its memory: a Lorentz curve of the half-width `width`, centred at `detuning`, that is
`rate` at its top. -/
theorem band_shape (rate : ℝ) {width : ℝ} (hw : 0 < width) (detuning ω : ℝ) :
    2 * (∫ τ in Ioi (0 : ℝ), ((rate * width : ℝ) / 2 : ℂ) * exp (-(mu width detuning * τ)) * exp (-(ω * I * τ))).re = rate * width ^ 2 / (width ^ 2 +
      (ω - detuning) ^ 2) := by
  have h (τ : ℝ) : ((rate * width : ℝ) / 2 : ℂ) * exp (-(mu width detuning * τ)) * exp (-(ω * I * τ)) = (rate * width : ℝ) / 2 * exp (-(mu width detuning +
    ω * I) * τ) := by
    rw [mul_assoc, ← exp_add]; congr 2; ring
  simp only [h]
  have hre : (-(mu width detuning + ω * I)).re = -width := by simp [mu]
  have hz : mu width detuning + ω * I = ⟨width, ω - detuning⟩ := by apply Complex.ext <;> simp [mu]; ring
  have hn : normSq (⟨width, ω - detuning⟩ : ℂ) = width ^ 2 + (ω - detuning) ^ 2 := by rw [normSq_mk]; ring
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by rw [hre]; linarith), hz, ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq, ← ofReal_ofNat,
    ← ofReal_div, re_ofReal_mul,
    one_div, inv_re, hn]
  have : 0 < width ^ 2 + (ω - detuning) ^ 2 := by positivity
  field_simp

/-- **`golden` is the golden rule**: the strength of the band where the level lies. -/
theorem golden_eq (rate : ℝ) {width : ℝ} (hw : 0 < width) (detuning : ℝ) :
    golden rate width detuning = 2 * (∫ τ in Ioi (0 : ℝ), ((rate * width : ℝ) / 2 : ℂ) * exp (-(mu width detuning * τ)) * exp (-((0 : ℝ) * I * τ))).re := by
  rw [band_shape rate hw, golden]
  have : 0 < width ^ 2 + (0 - detuning) ^ 2 := by positivity
  field_simp; ring

/-! ### How it starts -/

/-- `survival(t)`. -/
noncomputable def survival (μ d : ℂ) (pull t : ℝ) : ℝ := ‖amplitude μ d pull t‖ ^ 2

/-- `zeno_time`. -/
noncomputable def zenoTime (rate width : ℝ) : ℝ := √(2 / (rate * width))

theorem survival_deriv {μ d : ℂ} {pull : ℝ} (hp : pull ≠ 0) (hd : d ^ 2 = μ ^ 2 - 2 * pull) (t : ℝ) :
    HasDerivAt (survival μ d pull) (-(pull * (band μ d pull t * (starRingEnd ℂ) (amplitude μ d pull t)).re)) t := by
  refine (amplitude_moves hp hd t).1.norm_sq.congr_deriv ?_
  rw [Complex.inner, mul_assoc, show (-(pull / 2) : ℂ) = ((-(pull / 2) : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]; ring

/-- What the level and the band hold together only ever falls, since the band leaks. So neither gets above what there was. -/
theorem held {μ d : ℂ} {pull : ℝ} (hp : 0 < pull) (hμ : 0 ≤ μ.re) (hd : d ^ 2 = μ ^ 2 - 2 * pull) {t : ℝ} (ht : 0 ≤ t) :
    survival μ d pull t + pull / 2 * ‖band μ d pull t‖ ^ 2 ≤ 1 := by
  have h (t : ℝ) : HasDerivAt (fun t => survival μ d pull t + pull / 2 * ‖band μ d pull t‖ ^ 2) (-(pull * μ.re * ‖band μ d pull t‖ ^ 2)) t := by
    refine ((survival_deriv hp.ne' hd t).add ((amplitude_moves hp.ne' hd t).2.norm_sq.const_mul (pull / 2))).congr_deriv ?_
    rw [Complex.inner, ← normSq_eq_norm_sq, normSq_apply]
    simp only [mul_re, mul_im, sub_re, sub_im, conj_re, conj_im]; ring
  have h1 := antitone_of_deriv_nonpos (fun t => (h t).differentiableAt) (fun t => by rw [(h t).deriv]; exact neg_nonpos.2 (by positivity)) ht
  simpa [survival, amplitude_start μ d pull] using h1

theorem survival_le {μ d : ℂ} {pull : ℝ} (hp : 0 < pull) (hμ : 0 ≤ μ.re) (hd : d ^ 2 = μ ^ 2 - 2 * pull) {t : ℝ} (ht : 0 ≤ t) : survival μ d pull t ≤ 1 :=
  le_trans (le_add_of_nonneg_right (by positivity)) (held hp hμ hd ht)

/-- What sits in the band grows no faster than it is fed. -/
theorem band_le {μ d : ℂ} {pull : ℝ} (hp : 0 < pull) (hμ : 0 ≤ μ.re) (hd : d ^ 2 = μ ^ 2 - 2 * pull) {t : ℝ} (ht : 0 ≤ t) : ‖band μ d pull t‖ ≤ t := by
  have h (s : ℝ) : HasDerivAt (fun s : ℝ => exp (-(-μ * s)) * band μ d pull s) (exp (-(-μ * s)) * amplitude μ d pull s) s :=
    ((exp_line (-μ) s).mul (amplitude_moves hp.ne' hd s).2).congr_deriv (by ring)
  have hn (s : ℝ) : ‖exp (-(-μ * s))‖ = Real.exp (μ.re * s) := by rw [norm_exp]; simp
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (C := Real.exp (μ.re * t)) (fun s _ => (h s).hasDerivWithinAt) (fun s hs => by
    rw [norm_mul, hn]
    have h2 : ‖amplitude μ d pull s‖ ≤ 1 := by
      have := survival_le hp hμ hd hs.1
      rw [survival] at this
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
    calc _ ≤ Real.exp (μ.re * s) * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hs.2.le hμ)) t ⟨ht, le_rfl⟩
  rw [(amplitude_start μ d pull).2, mul_zero, sub_zero, norm_mul, hn, sub_zero] at h1
  exact le_of_mul_le_mul_left h1 (Real.exp_pos _)

/-- **The decay starts slowly**: up to `t` no more than `(t/zeno_time)²` is lost. -/
theorem survival_ge {μ d : ℂ} {rate width : ℝ} (hr : 0 < rate) (hw : 0 < width) (hμ : 0 ≤ μ.re) (hd : d ^ 2 = μ ^ 2 - 2 * (rate *
    width : ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    1 - (t / zenoTime rate width) ^ 2 ≤ survival μ d (rate * width) t := by
  have hp : 0 < rate * width := by positivity
  have h (t : ℝ) : HasDerivAt (fun t => survival μ d (rate * width) t + rate * width / 2 * t ^ 2)
      (rate * width * (t - (band μ d (rate * width) t * (starRingEnd ℂ) (amplitude μ d (rate * width) t)).re)) t :=
    ((survival_deriv hp.ne' hd t).add ((hasDerivAt_pow 2 t).const_mul (rate * width / 2))).congr_deriv (by push_cast; ring)
  have h1 : MonotoneOn (fun t => survival μ d (rate * width) t + rate * width / 2 * t ^ 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    have hs' : 0 ≤ s := (mem_Ioi.1 hs).le
    rw [(h s).deriv]
    refine mul_nonneg hp.le (sub_nonneg.2 ((re_le_norm _).trans ?_))
    rw [norm_mul, norm_conj]
    have h2 : ‖amplitude μ d (rate * width) s‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (survival_le hp hμ hd hs')
    calc _ ≤ s * 1 := by gcongr; exact band_le hp hμ hd hs'
      _ = s := mul_one s
  have h3 := h1 (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [survival, (amplitude_start μ d (rate * width)).1, norm_one] at h3
  have h4 : (t / zenoTime rate width) ^ 2 = rate * width / 2 * t ^ 2 := by rw [div_pow, zenoTime, Real.sq_sqrt (by positivity)]; field_simp
  rw [h4, survival]; linarith

/-- **`zeno_time` is how it starts**: what is lost, over `t²`, goes to `1/zeno_time²` as `t` goes to 0. -/
theorem zeno_time_eq {μ d : ℂ} {rate width : ℝ} (hr : 0 < rate) (hw : 0 < width) (hd : d ^ 2 = μ ^ 2 - 2 * (rate * width : ℝ)) :
    Tendsto (fun t => (1 - survival μ d (rate * width) t) / t ^ 2) (𝓝[≠] 0) (𝓝 (1 / zenoTime rate width ^ 2)) := by
  have hp : rate * width ≠ 0 := by positivity
  have hS := fun t => survival_deriv hp hd t
  have hB : Tendsto (fun t : ℝ => t⁻¹ • band μ d (rate * width) t) (𝓝[≠] 0) (𝓝 1) := by
    have := (amplitude_moves hp hd 0).2.tendsto_slope_zero
    simpa [amplitude_start μ d (rate * width)] using this
  have hA : Tendsto (amplitude μ d (rate * width)) (𝓝[≠] 0) (𝓝 1) := by
    have := (amplitude_moves hp hd 0).1.continuousAt.tendsto
    rw [(amplitude_start μ d _).1] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun t => rate * width * (band μ d (rate * width) t * (starRingEnd ℂ) (amplitude μ d (rate * width) t)).re)
    (g' := fun t => 2 * t)
    (Eventually.of_forall fun t => ((hS t).const_sub 1).congr_deriv (by ring)) (Eventually.of_forall fun t => by simpa using hasDerivAt_pow 2 t)
    (eventually_mem_nhdsWithin.mono fun t ht => mul_ne_zero two_ne_zero ht) ?_ ?_ ?_
  · have := ((hS 0).const_sub 1).continuousAt.tendsto
    simp only [survival, (amplitude_start μ d (rate * width)).1, norm_one, one_pow, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have h1 := (continuous_re.tendsto _).comp (hB.mul ((continuous_conj.tendsto _).comp hA))
    have h2 := h1.const_mul (rate * width / 2)
    have e : 1 / zenoTime rate width ^ 2 = rate * width / 2 * (1 * (starRingEnd ℂ) 1).re := by rw [zenoTime, Real.sq_sqrt (by positivity)]; simp
    rw [e]
    refine h2.congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    have ht' : t ≠ 0 := ht
    simp only [Function.comp, real_smul]
    rw [mul_assoc ((t⁻¹ : ℝ) : ℂ), re_ofReal_mul]; field_simp

/-! ### A wide band -/

/-- The direction of `μ` when the centre lies at the share `x` of the width. -/
noncomputable def way (x : ℝ) : ℂ := ⟨1, -x⟩

/-- A root `D`, over the width. -/
noncomputable def share (rate x w : ℝ) : ℂ := (way x ^ 2 - ((2 * rate / w : ℝ) : ℂ)) ^ (1 / 2 : ℂ)

theorem share_sq (rate x w : ℝ) : share rate x w ^ 2 = way x ^ 2 - ((2 * rate / w : ℝ) : ℂ) := by rw [share, one_div, cpow_ofNat_inv_pow]

theorem share_limit (rate x : ℝ) : Tendsto (share rate x) atTop (𝓝 (way x)) := by
  have h1 : Tendsto (fun w : ℝ => way x ^ 2 - ((2 * rate / w : ℝ) : ℂ)) atTop (𝓝 (way x ^ 2 - (0 : ℝ))) :=
    tendsto_const_nhds.sub ((continuous_ofReal.tendsto _).comp (tendsto_const_nhds.div_atTop tendsto_id))
  rw [ofReal_zero, sub_zero] at h1
  have h2 : way x ^ 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    by_cases hx : x = 0
    · left; simp [way, hx, sq]
    · right; simp [way, sq, hx]
  have h3 : (way x ^ 2) ^ (1 / 2 : ℂ) = way x := by rw [one_div]; exact sq_cpow_two_inv (by simp [way])
  have h4 := (continuousAt_cpow_const (b := (1 / 2 : ℂ)) h2).tendsto.comp h1
  rw [h3] at h4
  exact h4

/-- What sits in the band has no time to grow. -/
theorem share_band (rate x : ℝ) {t : ℝ} (ht : 0 ≤ t) : Tendsto (fun w : ℝ => (t : ℂ) * fraction (w * share rate x w * t)) atTop (𝓝 0) := by
  have hreal : ∀ᶠ w in atTop, 1 / 2 < (share rate x w).re :=
    ((continuous_re.tendsto _).comp (share_limit rate x)).eventually_const_lt (by simp [way]; norm_num)
  refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun w : ℝ => 4 / id w) atTop (𝓝 0))
  filter_upwards [hreal, eventually_gt_atTop 0] with w h1 hw
  generalize share rate x w = s at *
  have hn : w / 2 ≤ ‖(w * s : ℂ)‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hw.le]
    nlinarith [re_le_norm s]
  have h0 : (w * s : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
  have h2 := (fraction_deriv (w * s) t).2
  have h3 : t * fraction (w * s * t) = (1 - exp (-(w * s * t))) / (w * s) := by rw [h2, eq_div_iff h0]; ring
  have h4 : ‖exp (-(w * s * t))‖ ≤ 1 := by
    rw [norm_exp, Real.exp_le_one_iff, neg_re, neg_nonpos, mul_assoc, re_ofReal_mul, re_mul_ofReal]
    have : 0 < s.re := by linarith
    positivity
  rw [h3, norm_div, id, div_le_div_iff₀ (by linarith) hw]
  have h5 := norm_sub_le (1 : ℂ) (exp (-(w * s * t)))
  rw [norm_one] at h5
  nlinarith

/-- `survival` in terms of the root over the width. -/
theorem wide_form {rate w : ℝ} (hr : 0 < rate) (hw : 0 < w) (x t : ℝ) :
    survival (mu w (x * w)) (root (mu w (x * w)) (rate * w)) (rate * w) t =
      ‖exp (-(rate / (way x + share rate x w) * t)) * (1 + rate / (way x + share rate x w) * (t * fraction (w * share rate x w * t)))‖ ^ 2 := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hp : rate * w ≠ 0 := by positivity
  have hμ : mu w (x * w) = w * way x := by apply Complex.ext <;> simp [mu, way]; ring
  have h0 := share_sq rate x w
  have hd : (w * share rate x w : ℂ) ^ 2 = mu w (x * w) ^ 2 - 2 * (rate * w : ℝ) := by rw [mul_pow, h0, hμ]; push_cast; field_simp
  rw [survival, root_free hp (root_sq _ _) hd, amplitude, slow_eq hp hd, hμ]
  generalize share rate x w = s at *
  generalize way x = m at *
  have h1 : (w * m - w * s) / 2 * (m + s) = rate := by
    push_cast at h0
    have h2 : (w : ℂ) * s ^ 2 = w * m ^ 2 - 2 * rate := by rw [h0]; field_simp
    linear_combination (-1 / 2 : ℂ) * h2
  have h3 : m + s ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact hr.ne' (by exact_mod_cast h1.symm)
  rw [← (eq_div_iff h3).2 h1, mul_assoc ((w * m - w * s) / 2) (t : ℂ)]

theorem over_sum {s : ℝ → ℂ} {m : ℂ} (hs : Tendsto s atTop (𝓝 m)) (hm : m ≠ 0) (r : ℂ) : Tendsto (fun w => r / (m + s w)) atTop (𝓝 (r / (m + m))) := by
  have h : m + m ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hm
  have h1 : Tendsto (fun w => (m + s w)⁻¹) atTop (𝓝 (m + m)⁻¹) := (hs.const_add m).inv₀ h
  exact h1.const_mul r

theorem left_over {f g : ℝ → ℂ} {a : ℂ} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 0)) (t : ℂ) :
    Tendsto (fun w => ‖exp (-(f w * t)) * (1 + f w * g w)‖ ^ 2) atTop (𝓝 (Real.exp (-(a * t).re) ^ 2)) := by
  have h1 : Tendsto (fun w => exp (-(f w * t))) atTop (𝓝 (exp (-(a * t)))) := (continuous_exp.tendsto _).comp (hf.mul_const t).neg
  have h2 : Tendsto (fun w => 1 + f w * g w) atTop (𝓝 (1 + a * 0)) := tendsto_const_nhds.add (hf.mul hg)
  have h3 := ((h1.mul h2).norm).pow 2
  rwa [mul_zero, add_zero, mul_one, norm_exp, neg_re] at h3

/-- **The golden rule**: let the band get wider while its centre stays at the same share `x` of its width. Then the atom decays as `e^{−golden·t}`, from the
start on. -/
theorem golden_limit {rate : ℝ} (hr : 0 < rate) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun w : ℝ => survival (mu w (x * w)) (root (mu w (x * w)) (rate * w)) (rate * w) t) atTop (𝓝 (Real.exp (-(rate / (1 + x ^ 2)) * t))) := by
  have hm0 : way x ≠ 0 := fun h => by simpa [way] using congrArg re h
  have hsum := over_sum (share_limit rate x) hm0 rate
  have h1 : (rate / (way x + way x) * t : ℂ) = ((rate * t / 2 : ℝ) : ℂ) * (way x)⁻¹ := by push_cast; field_simp; ring
  have h2 : ((way x)⁻¹).re = 1 / (1 + x ^ 2) := by rw [inv_re, way, normSq_mk]; ring_nf
  have h3 : Real.exp (-(rate / (way x + way x) * t : ℂ).re) ^ 2 = Real.exp (-(rate / (1 + x ^ 2)) * t) := by
    rw [← Real.exp_nat_mul, h1, re_ofReal_mul, h2]; congr 1; push_cast; ring
  rw [← h3]
  refine (left_over hsum (share_band rate x ht) t).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  exact (wide_form hr hw x t).symm

theorem golden_wide (rate x : ℝ) {w : ℝ} (hw : 0 < w) : golden rate w (x * w) = rate / (1 + x ^ 2) := by rw [golden, mul_div_assoc, div_self hw.ne', mul_one]

end QMKitChecks.Decay
