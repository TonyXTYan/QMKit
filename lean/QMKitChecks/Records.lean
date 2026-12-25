/-
A record of the path, and answers that a pair carries along: `python/qmkit/eraser.py` and `bell.py`, and the same in `js/qmkit.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A quantum eraser and a Bell test

* `slit_wave` : far behind a slit the wave is the Fourier transform of the slit, and its square is `total(x)`, wherever the slit is.
* `joint_eq` : `joint` gives the chance to find the particle at `x` and its partner in one state or the other, from the waves of the two slits. The fringes come
  from the cross term, which `coherence` multiplies.
* `joint_sum`, `budget`, `names_slit` : both halves add up to `total(x)`, `V² + D² ≤ 1`, and the partner's answer names the slit with the chance `(1 + D)/2`.
* `local_eq` : `local_correlation` is the mean over a hidden arrow that points anywhere in the plane, each side telling which half it lies in, with opposite
  signs.
* `local_chsh` : so at any four settings `chsh` of it is 2 at most.
* `estimate_eq` : `sigma_E` is the spread that is left for the correlation after the counts, if every chance was as good as any other before them.

That `total` adds up to 1 over the screen is in `Zener.lean`. Not here: that the errors of the four correlations add up as squares, which is so for any four numbers that have
nothing to do with each other.
-/

namespace QMKitChecks.Records

open Complex MeasureTheory
open scoped ComplexConjugate

/-! ### Two slits and a partner -/

/-- `total(x)`, with `np.sinc(z) = sin(πz)/(πz)`. -/
noncomputable def total (width wavelength distance x : ℝ) : ℝ :=
  width / (wavelength * distance) * Real.sinc (Real.pi * (width / (wavelength * distance) * x)) ^ 2

/-- `fringe`. -/
noncomputable def fringe (separation wavelength distance : ℝ) : ℝ := wavelength * distance / separation

/-- `joint(x, theta, phase, coherence)`, `plus` and `minus`. -/
noncomputable def joint (separation width wavelength distance x theta phase coherence : ℝ) : ℝ × ℝ :=
  let half := total width wavelength distance x / 2
  let wave := half * (coherence * Real.sin theta * Real.cos (2 * Real.pi * x / fringe separation wavelength distance - phase))
  (half + wave, half - wave)

/-- The wave at `x` on a far screen from a slit round `centre`: every place in the slit sends its own arrow, and the slit's own wave has the weight 1. -/
noncomputable def slitWave (width wavelength distance centre x : ℝ) : ℂ :=
  1 / (√(width * (wavelength * distance)) : ℝ) *
    ∫ y in (centre - width / 2)..(centre + width / 2), exp ((-(2 * Real.pi * x / (wavelength * distance)) : ℝ) * I * y)

/-- **The transform of a slit**: a phase that tells where the slit is, and `√(total)` up to its sign. -/
theorem slit_wave {width wavelength distance : ℝ} (hw : 0 < width) (hl : 0 < wavelength) (hd : 0 < distance) (centre x : ℝ) :
    slitWave width wavelength distance centre x = (√(width / (wavelength * distance)) * Real.sinc (Real.pi * (width / (wavelength * distance) * x)) : ℝ) *
      exp ((-(2 * Real.pi * x / (wavelength * distance) * centre) : ℝ) * I) := by
  have hL : 0 < wavelength * distance := by positivity
  rw [slitWave]
  generalize wavelength * distance = L at *
  have h1 : (1 / (√(width * L) : ℝ) : ℂ) * width = (√(width / L) : ℝ) := by
    rw [← ofReal_one, ← ofReal_div, ← ofReal_mul]; congr 1
    rw [Real.sqrt_div hw.le, Real.sqrt_mul hw.le]
    have : √width ≠ 0 := by positivity
    have : √L ≠ 0 := by positivity
    field_simp; rw [Real.sq_sqrt hw.le]
  have key : ∫ y in (centre - width / 2)..(centre + width / 2), exp ((-(2 * Real.pi * x / L) : ℝ) * I * y) =
      width * (Real.sinc (Real.pi * (width / L * x)) : ℝ) * exp ((-(2 * Real.pi * x / L * centre) : ℝ) * I) := by
    by_cases hx : x = 0
    · subst hx; simp [Real.sinc_zero]
    · have hc : ((-(2 * Real.pi * x / L) : ℝ) : ℂ) * I ≠ 0 := by
        refine mul_ne_zero ?_ I_ne_zero
        exact_mod_cast neg_ne_zero.2 (by positivity)
      have hs : Real.pi * (width / L * x) ≠ 0 := by positivity
      rw [integral_exp_mul_complex hc, Real.sinc_of_ne_zero hs]
      have e1 : exp ((-(2 * Real.pi * x / L) : ℝ) * I * (centre + width / 2 : ℝ)) =
          exp ((-(2 * Real.pi * x / L * centre) : ℝ) * I) * exp (-((Real.pi * (width / L * x) : ℝ) : ℂ) * I) := by rw [← exp_add]; congr 1; push_cast; ring
      have e2 : exp ((-(2 * Real.pi * x / L) : ℝ) * I * (centre - width / 2 : ℝ)) =
          exp ((-(2 * Real.pi * x / L * centre) : ℝ) * I) * exp (((Real.pi * (width / L * x) : ℝ) : ℂ) * I) := by rw [← exp_add]; congr 1; push_cast; ring
      have e3 : ((Real.sin (Real.pi * (width / L * x)) : ℝ) : ℂ) = (exp (-((Real.pi * (width / L * x) : ℝ) : ℂ) * I) - exp (((Real.pi * (width / L *
        x) : ℝ) : ℂ) * I)) * I / 2 := by
        rw [ofReal_sin, Complex.sin]
      rw [e1, e2, ofReal_div, e3]
      have : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      have : (x : ℂ) ≠ 0 := by exact_mod_cast hx
      have : (width : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hI := I_sq
      generalize exp (-((Real.pi * (width / L * x) : ℝ) : ℂ) * I) = F, exp (((Real.pi * (width / L * x) : ℝ) : ℂ) * I) = E
      push_cast; field_simp; linear_combination (E - F) * hI
  rw [key, ← mul_assoc, ← mul_assoc, h1]; push_cast; ring

/-- The chance to find the particle at a place where the two ways have the amplitudes `A` and `B`, together with a partner in the state `u|0⟩ + v|1⟩`: the pair
was made as `(|A⟩|0⟩ + |B⟩|1⟩)/√2`, and a share `coherence` of the cross term is left. -/
noncomputable def found (coherence : ℝ) (u v A B : ℂ) : ℝ :=
  (‖conj u * A‖ ^ 2 + ‖conj v * B‖ ^ 2 + coherence * (2 * (conj u * A * conj (conj v * B)).re)) / 2

/-- With all of the coherence left it is the square of the sum. -/
theorem found_whole (u v A B : ℂ) : found 1 u v A B = ‖(conj u * A + conj v * B) / (√2 : ℝ)‖ ^ 2 := by
  rw [norm_div, div_pow, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num), found, one_mul, ← normSq_eq_norm_sq (_ + _), normSq_add,
    normSq_eq_norm_sq, normSq_eq_norm_sq]

/-- **`joint` is the pair at the two slits**, with the partner asked for `cos(θ/2)|0⟩ + e^{iφ} sin(θ/2)|1⟩` or for the state across it. -/
theorem joint_eq {separation width wavelength distance : ℝ} (hs : 0 < separation) (hw : 0 < width) (hl : 0 < wavelength) (hd : 0 < distance)
    (x theta phase coherence : ℝ) :
    let A := slitWave width wavelength distance (separation / 2) x
    let B := slitWave width wavelength distance (-separation / 2) x
    (joint separation width wavelength distance x theta phase coherence).1 =
        found coherence (Real.cos (theta / 2)) (exp (phase * I) * Real.sin (theta / 2)) A B ∧
      (joint separation width wavelength distance x theta phase coherence).2 =
        found coherence (Real.sin (theta / 2)) (-(exp (phase * I) * Real.cos (theta / 2))) A B := by
  intro A B
  have hL : 0 < wavelength * distance := by positivity
  set r := √(width / (wavelength * distance)) * Real.sinc (Real.pi * (width / (wavelength * distance) * x)) with hr
  have hr2 : r ^ 2 = total width wavelength distance x := by rw [hr, mul_pow, Real.sq_sqrt (by positivity), total]
  set turn := 2 * Real.pi * x / fringe separation wavelength distance with ht
  have hA : A = r * exp ((-(turn / 2) : ℝ) * I) := by
    show slitWave _ _ _ _ _ = _
    rw [slit_wave hw hl hd]; congr 4; rw [ht, fringe]; field_simp
  have hB : B = r * exp ((turn / 2 : ℝ) * I) := by
    show slitWave _ _ _ _ _ = _
    rw [slit_wave hw hl hd]; congr 4; rw [ht, fringe]; field_simp
  have hn (z : ℝ) : ‖exp (z * I)‖ = 1 := norm_exp_ofReal_mul_I z
  have nA : ‖A‖ ^ 2 = total width wavelength distance x := by rw [hA, norm_mul, hn, mul_one, norm_real, Real.norm_eq_abs, sq_abs, hr2]
  have nB : ‖B‖ ^ 2 = total width wavelength distance x := by rw [hB, norm_mul, hn, mul_one, norm_real, Real.norm_eq_abs, sq_abs, hr2]
  have cross : (A * conj B * exp (phase * I)).re = total width wavelength distance x * Real.cos (turn - phase) := by
    have : A * conj B * exp (phase * I) = ((r ^ 2 : ℝ) : ℂ) * exp ((-(turn - phase) : ℝ) * I) := by
      have h1 : exp ((-(turn - phase) : ℝ) * I) = exp ((-(turn / 2) : ℝ) * I) * exp ((-(turn / 2) : ℝ) * I) * exp (phase * I) := by
        rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
      have h2 : conj (exp ((turn / 2 : ℝ) * I)) = exp ((-(turn / 2) : ℝ) * I) := by
        rw [← exp_conj, map_mul, conj_ofReal, conj_I]; congr 1; push_cast; ring
      rw [hA, hB, map_mul, conj_ofReal, h2, h1]; push_cast; ring
    rw [this, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg, hr2]
  have h1 := Real.sin_sq_add_cos_sq (theta / 2)
  have h2 : Real.sin theta = 2 * Real.sin (theta / 2) * Real.cos (theta / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  constructor
  · have h3 : conj (Real.cos (theta / 2) : ℂ) * A * conj (conj (exp (phase * I) * Real.sin (theta / 2)) * B) =
        ((Real.cos (theta / 2) * Real.sin (theta / 2) : ℝ) : ℂ) * (A * conj B * exp (phase * I)) := by
      simp only [map_mul, conj_conj, conj_ofReal]; push_cast; ring
    rw [found, h3, re_ofReal_mul, cross, joint, h2]
    simp only [norm_mul, norm_conj, hn, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, nA, nB]
    linear_combination (-total width wavelength distance x / 2) * h1
  · have h3 : conj (Real.sin (theta / 2) : ℂ) * A * conj (conj (-(exp (phase * I) * Real.cos (theta / 2))) * B) =
        ((-(Real.cos (theta / 2) * Real.sin (theta / 2)) : ℝ) : ℂ) * (A * conj B * exp (phase * I)) := by
      simp only [map_mul, map_neg, conj_conj, conj_ofReal]; push_cast; ring
    rw [found, h3, re_ofReal_mul, cross, joint, h2]
    simp only [norm_mul, norm_neg, norm_conj, hn, norm_real, Real.norm_eq_abs, mul_pow, sq_abs, nA, nB]
    linear_combination (-total width wavelength distance x / 2) * h1

/-- The screen alone never tells what the partner was asked. -/
theorem joint_sum (separation width wavelength distance x theta phase coherence : ℝ) :
    (joint separation width wavelength distance x theta phase coherence).1 + (joint separation width wavelength distance x theta phase coherence).2 =
      total width wavelength distance x := by
  simp only [joint]; ring

/-- `visibility(theta, coherence)`. -/
noncomputable def visibility (theta coherence : ℝ) : ℝ := coherence * |Real.sin theta|

/-- `distinguishability(theta)`. -/
noncomputable def distinguishability (theta : ℝ) : ℝ := |Real.cos theta|

/-- **Fringes and knowledge share one budget**, and use it up if the pair is coherent. -/
theorem budget {coherence : ℝ} (h0 : 0 ≤ coherence) (h1 : coherence ≤ 1) (theta : ℝ) : visibility theta coherence ^ 2 + distinguishability theta ^ 2 ≤ 1 ∧
    visibility theta 1 ^ 2 + distinguishability theta ^ 2 = 1 := by
  have h := Real.sin_sq_add_cos_sq theta
  have h2 : coherence ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  rw [visibility, visibility, distinguishability, mul_pow, mul_pow, sq_abs, sq_abs]
  exact ⟨by nlinarith [sq_nonneg (Real.sin theta)], by linarith⟩

/-- **What the partner's answer is worth**: whoever names the likelier slit after each answer is right with the chance `(1 + D)/2`. The answer `+` comes from
the slit A with the chance `cos²(θ/2)`, and `−` with `sin²(θ/2)`, and from B the other way round. -/
theorem names_slit (theta : ℝ) : max (Real.cos (theta / 2) ^ 2 / 2) (Real.sin (theta / 2) ^ 2 / 2) + max (Real.sin (theta / 2) ^ 2 / 2) (Real.cos (theta /
    2) ^ 2 / 2) =
    (1 + distinguishability theta) / 2 := by
  have h1 := Real.sin_sq_add_cos_sq (theta / 2)
  have h2 : Real.cos theta = Real.cos (theta / 2) ^ 2 - Real.sin (theta / 2) ^ 2 := by rw [← Real.cos_two_mul']; congr 1; ring
  rw [distinguishability, h2]
  rcases le_total (Real.sin (theta / 2) ^ 2) (Real.cos (theta / 2) ^ 2) with h | h
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; linarith

/-! ### Answers that a pair carries along -/

/-- `math.remainder(x, 2π)`. Half way between two whole turns Python goes to the even one and this goes up, which gives `π` or `−π` and the same size. -/
noncomputable def remainder (x : ℝ) : ℝ := x - 2 * Real.pi * round (x / (2 * Real.pi))

/-- `local_correlation(a, b)`. -/
noncomputable def localCorrelation (a b : ℝ) : ℝ := -1 + 2 * |remainder (a - b)| / Real.pi

/-- `chsh(E)`. -/
def chsh (E₀ E₁ E₂ E₃ : ℝ) : ℝ := |E₀ - E₁ + E₂ + E₃|

/-- Which half round the setting `a` the hidden arrow at the angle `h` lies in. -/
noncomputable def half (a h : ℝ) : ℝ := if 0 ≤ Real.cos (h - a) then 1 else -1

theorem half_cases (a h : ℝ) : half a h = 1 ∨ half a h = -1 := by unfold half; split <;> simp

theorem half_measurable (a : ℝ) : Measurable (half a) :=
  Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const measurable_const

theorem half_integrable (a b s t : ℝ) : IntervalIntegrable (fun h => half a h * half b h) volume s t := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ((half_measurable a).mul (half_measurable b)).aestronglyMeasurable (Filter.Eventually.of_forall fun h => ?_)
  rcases half_cases a h with h1 | h1 <;> rcases half_cases b h with h2 | h2 <;> simp [h1, h2]

/-- A stretch on which a product of two answers does not change. -/
theorem stretch {f : ℝ → ℝ} {s t c : ℝ} (hst : s ≤ t) (h : ∀ x, s < x → x < t → f x = c) : ∫ x in s..t, f x = c * (t - s) := by
  have h1 : ∫ x in s..t, f x = ∫ _ in s..t, c := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume t] with x hx hm
    rw [Set.uIoc_of_le hst] at hm
    exact h x hm.1 (lt_of_le_of_ne hm.2 hx)
  rw [h1, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Settings `d` apart, up to half a turn: the two halves differ on two stretches of the length `d`. -/
theorem halves {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ Real.pi) :
    ∫ h in (-(Real.pi / 2))..(-(Real.pi / 2) + 2 * Real.pi), half 0 h * half (-d) h = 2 * Real.pi - 4 * d := by
  have hp := Real.pi_pos
  have up {x : ℝ} (h1 : -(Real.pi / 2) < x) (h2 : x < Real.pi / 2) : 0 ≤ Real.cos x := (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩).le
  have dn {x : ℝ} (h1 : Real.pi / 2 < x) (h2 : x < Real.pi + Real.pi / 2) : ¬0 ≤ Real.cos x := not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt h1 h2)
  have up' {x : ℝ} (h1 : Real.pi + Real.pi / 2 < x) (h2 : x < 2 * Real.pi + Real.pi / 2) : 0 ≤ Real.cos x := by
    rw [← Real.cos_sub_two_pi]; exact up (by linarith) (by linarith)
  have i := half_integrable 0 (-d)
  rw [← intervalIntegral.integral_add_adjacent_intervals (i _ (Real.pi / 2 - d)) (i _ _), ← intervalIntegral.integral_add_adjacent_intervals (i (Real.pi /
    2 - d) (Real.pi / 2)) (i _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (i (Real.pi / 2) (Real.pi + Real.pi / 2 - d)) (i _ _)]
  rw [stretch (c := 1) (by linarith), stretch (c := -1) (by linarith), stretch (c := 1) (by linarith), stretch (c := -1) (by linarith)]
  · ring
  · intro x h2 h3
    simp only [half, sub_zero, sub_neg_eq_add]
    rw [ite_eq_right (dn (by linarith) (by linarith)), ite_eq_left (up' (by linarith) (by linarith))]; norm_num
  · intro x h2 h3
    simp only [half, sub_zero, sub_neg_eq_add]
    rw [ite_eq_right (dn (by linarith) (by linarith)), ite_eq_right (dn (by linarith) (by linarith))]; norm_num
  · intro x h2 h3
    simp only [half, sub_zero, sub_neg_eq_add]
    rw [ite_eq_left (up (by linarith) (by linarith)), ite_eq_right (dn (by linarith) (by linarith))]; norm_num
  · intro x h2 h3
    simp only [half, sub_zero, sub_neg_eq_add]
    rw [ite_eq_left (up (by linarith) (by linarith)), ite_eq_left (up (by linarith) (by linarith))]; norm_num

/-- The same for any two settings, in terms of the one that comes first. -/
theorem halves_from (a : ℝ) {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ Real.pi) (n : ℤ) :
    ∫ h in (0 : ℝ)..(2 * Real.pi), half a h * half (a - d - n * (2 * Real.pi)) h = 2 * Real.pi - 4 * d := by
  have e (h : ℝ) : half a h * half (a - d - n * (2 * Real.pi)) h = half 0 (h - a) * half (-d) (h - a) := by
    have : Real.cos (h - (a - d - n * (2 * Real.pi))) = Real.cos (h - a - -d) := by rw [← Real.cos_add_int_mul_two_pi (h - a - -d) n]; congr 1; ring
    simp only [half, this, sub_zero]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_right (fun h => half 0 h * half (-d) h), ← halves h0 h1]
  have hper : Function.Periodic (fun h => half 0 h * half (-d) h) (2 * Real.pi) := fun h => by
    simp only [half, sub_zero, show h + 2 * Real.pi - -d = h - -d + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have := hper.intervalIntegral_add_eq (-a) (-(Real.pi / 2))
  rw [← this]; congr 1 <;> ring

/-- **`local_correlation` is that of a pair that carries its answers**: the mean over a hidden arrow, any angle `h` as likely as any other, of what one side
tells times the opposite of what the other would. -/
theorem local_eq (a b : ℝ) : localCorrelation a b = 1 / (2 * Real.pi) * ∫ h in (0 : ℝ)..(2 * Real.pi), half a h * -half b h := by
  have hp := Real.pi_pos
  have hr : |remainder (a - b)| ≤ Real.pi := by
    have h := abs_sub_round ((a - b) / (2 * Real.pi))
    have e : remainder (a - b) = 2 * Real.pi * ((a - b) / (2 * Real.pi) - round ((a - b) / (2 * Real.pi))) := by rw [remainder]; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith
  have key : ∫ h in (0 : ℝ)..(2 * Real.pi), half a h * half b h = 2 * Real.pi - 4 * |remainder (a - b)| := by
    set n := round ((a - b) / (2 * Real.pi)) with hn
    have h : remainder (a - b) = a - b - 2 * Real.pi * n := rfl
    rcases le_total 0 (remainder (a - b)) with h0 | h0
    · rw [abs_of_nonneg h0] at hr ⊢
      rw [← halves_from a h0 hr n, h]; congr! 5; ring
    · rw [abs_of_nonpos h0] at hr ⊢
      rw [← halves_from b (neg_nonneg.2 h0) hr (-n), h]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [mul_comm]; congr 2; push_cast; ring
  simp_rw [mul_neg]
  rw [intervalIntegral.integral_neg, key, localCorrelation]; field_simp; ring

/-- **At any four settings the pair that carries its answers stays within 2.** -/
theorem local_chsh (a a' b b' : ℝ) : chsh (localCorrelation a b) (localCorrelation a b') (localCorrelation a' b) (localCorrelation a' b') ≤ 2 := by
  have hp := Real.pi_pos
  have i (a b : ℝ) : IntervalIntegrable (fun h => half a h * -half b h) volume 0 (2 * Real.pi) := by
    simp only [mul_neg]; exact (half_integrable a b 0 (2 * Real.pi)).neg
  rw [chsh, local_eq, local_eq, local_eq, local_eq, ← mul_sub, ← mul_add, ← mul_add, ← intervalIntegral.integral_sub (i _ _) (i _ _),
    ← intervalIntegral.integral_add ((i _ _).sub (i _ _)) (i _ _), ← intervalIntegral.integral_add (((i _ _).sub (i _ _)).add (i _ _)) (i _ _), abs_mul,
      abs_of_pos (by positivity)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := 2)
    (f := fun h => half a h * -half b h - half a h * -half b' h + half a' h * -half b h + half a' h * -half b' h) (fun h _ => by
      rcases half_cases a h with h1 | h1 <;> rcases half_cases a' h with h2 | h2 <;> rcases half_cases b h with h3 | h3 <;>
        rcases half_cases b' h with h4 | h4 <;>
        simp only [h1, h2, h3, h4] <;> norm_num)
  rw [sub_zero, abs_of_pos (by positivity), Real.norm_eq_abs] at h
  calc _ ≤ 1 / (2 * Real.pi) * (2 * (2 * Real.pi)) := by gcongr
    _ = 2 := by field_simp

/-! ### The error of a correlation -/

/-- `sigma_E` of `estimate` for the four counts of one pair of settings. -/
noncomputable def sigma (pp pm mp mm : ℕ) : ℝ :=
  √((1 - (((pp : ℝ) + mm - pm - mp) / ((pp + pm + mp + mm : ℕ) + 2)) ^ 2) / ((pp + pm + mp + mm : ℕ) + 3))

/-- How likely `k` equal and `m` opposite answers are if equal ones have the chance `p`, summed over all `p`, but for the number of orders. -/
noncomputable def weight (k m : ℕ) : ℝ := ∫ p in (0 : ℝ)..1, p ^ k * (1 - p) ^ m

theorem weight_int (k m : ℕ) : IntervalIntegrable (fun p : ℝ => p ^ k * (1 - p) ^ m) volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _

theorem weight_pos (k m : ℕ) : 0 < weight k m :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (weight_int k m) (fun _ hp => mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.2 hp.2) _)) one_pos

/-- One more equal answer. -/
theorem weight_succ (k m : ℕ) : weight (k + 1) m * (k + m + 2) = (k + 1) * weight k m := by
  have h (p : ℝ) : HasDerivAt (fun p : ℝ => p ^ (k + 1) * (1 - p) ^ (m + 1)) ((k + 1) * (p ^ k * (1 - p) ^ m) - (k + m + 2) * (p ^ (k + 1) *
    (1 - p) ^ m)) p := by
    have := (hasDerivAt_pow (k + 1) p).mul (((hasDerivAt_id p).const_sub 1).pow (m + 1))
    refine this.congr_deriv ?_
    simp only [Pi.pow_apply, id, Nat.add_sub_cancel]; push_cast; ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun p _ => h p) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub ((weight_int k m).const_mul _) ((weight_int (k + 1) m).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h1
  simp at h1
  rw [weight, weight]; linarith

/-- **`sigma_E` is the spread that the counts leave**: if before them every chance `p` for equal answers was as good as any other, then after them the
correlation `2p − 1` has the mean `(same − different)/(N + 2)`, and its spread round that is `sigma_E`. -/
theorem estimate_eq (pp pm mp mm : ℕ) :
    let k := pp + mm
    let m := pm + mp
    let centre := ((pp : ℝ) + mm - pm - mp) / ((pp + pm + mp + mm : ℕ) + 2)
    (∫ p in (0 : ℝ)..1, (2 * p - 1) * (p ^ k * (1 - p) ^ m)) / weight k m = centre ∧
      √((∫ p in (0 : ℝ)..1, (2 * p - 1 - centre) ^ 2 * (p ^ k * (1 - p) ^ m)) / weight k m) = sigma pp pm mp mm := by
  intro k m centre
  have h0 := (weight_pos k m).ne'
  have h1 := weight_succ k m
  have h2 := weight_succ (k + 1) m
  have hk : (k : ℝ) = pp + mm := by simp [k]
  have hm : (m : ℝ) = pm + mp := by simp [m]
  have hN : ((pp + pm + mp + mm : ℕ) : ℝ) = k + m := by rw [hk, hm]; push_cast; ring
  have hc : centre = (k - m) / (k + m + 2) := by show _ / _ = _; rw [hN, hk, hm]; congr 1; ring
  have hp : (0 : ℝ) < k + m + 2 := by positivity
  have hq : (0 : ℝ) < k + m + 3 := by positivity
  have w1 : weight (k + 1) m = (k + 1) / (k + m + 2) * weight k m := by field_simp; linarith
  have w2 : weight (k + 2) m = (k + 2) / (k + m + 3) * ((k + 1) / (k + m + 2) * weight k m) := by
    rw [← w1]; push_cast at h2; field_simp; linarith
  have i (a b c : ℝ) : ∫ p in (0 : ℝ)..1, (a * (p ^ (k + 2) * (1 - p) ^ m) + b * (p ^ (k + 1) * (1 - p) ^ m) + c * (p ^ k * (1 - p) ^ m)) =
      a * weight (k + 2) m + b * weight (k + 1) m + c * weight k m := by
    rw [intervalIntegral.integral_add (((weight_int _ _).const_mul _).add ((weight_int _ _).const_mul _)) ((weight_int _ _).const_mul _),
      intervalIntegral.integral_add ((weight_int _ _).const_mul _) ((weight_int _ _).const_mul _)]
    simp only [intervalIntegral.integral_const_mul, weight]
  constructor
  · have e : ∫ p in (0 : ℝ)..1, (2 * p - 1) * (p ^ k * (1 - p) ^ m) = 0 * weight (k + 2) m + 2 * weight (k + 1) m + -1 * weight k m := by
      rw [← i]; exact intervalIntegral.integral_congr fun p _ => by ring
    rw [e, w1, hc]; field_simp; ring
  · have e : ∫ p in (0 : ℝ)..1, (2 * p - 1 - centre) ^ 2 * (p ^ k * (1 - p) ^ m) =
        4 * weight (k + 2) m + (-4 * (1 + centre)) * weight (k + 1) m + (1 + centre) ^ 2 * weight k m := by
      rw [← i]; exact intervalIntegral.integral_congr fun p _ => by ring
    have hs : sigma pp pm mp mm = √((1 - centre ^ 2) / (k + m + 3)) := by
      rw [sigma, hN, show (pp : ℝ) + mm - pm - mp = k - m by rw [hk, hm]; ring, hc]
    rw [e, w1, w2, hs, hc]; congr 1; field_simp; ring

end QMKitChecks.Records
