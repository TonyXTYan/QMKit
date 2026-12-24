/-
The filter in the loop with a camera of QMKit's quantum fluid, `steadyGains` in `js/fluid.js`, and the loop around it.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import QMKitChecks.FluidLoop

/-!
# A wave that is looked at every `τ`

Between two looks a wave of the density swings freely, with the frequency `ω`. At each look the light takes a picture, whose noise has the variance `N`, and
then kicks the rate, by `J` in the mean square. `X`, `C` and `V` are the variances of what the filter has wrong just before a look: of the place, of place and rate
together, and of the rate. With `c = cos ωτ` and `s = sin ωτ`:

* `steadyGains_rest` : with the gains of the code the three stay as they are from look to look, and they are variances that can be.
* `error_shrinks` : but for new noise, what the filter has wrong dies out as `ρʲ` over `j` looks, `ρ < 1`, however strong the light is. That is the size of both eigenvalues,
  not a bound for each look: from one look to the next an error may grow.
* `error_alone` : and it does so whatever the loop does, because the filter reckons with the push that has stood still since the last look.
* `camera_loop` : so the loop with a camera cools a wave up to the same `Γ` as one that knows the rate.

That these are the best gains is not proved: they are those at which the Kalman filter for this noise and these kicks stands still.
-/

namespace QMKitChecks.Camera

open Matrix FluidLoop

/-- `(1 − ρ²)²/4ρ²` in the end: `over` in the code, from its `m`. -/
noncomputable def over (m c s : ℝ) : ℝ :=
  (m + (2 * m * (1 + c * c) + m * m) / (√(s ^ 4 + 2 * m * (1 + c * c) + m * m) + s * s)) / 2

noncomputable def shrink (m c s : ℝ) : ℝ := 1 / (√(1 + over m c s) + √(over m c s))

/-- What `steadyGains` gives for the place and for the rate. -/
noncomputable def gainPlace (m c s : ℝ) : ℝ := 1 - shrink m c s * shrink m c s
noncomputable def gainRate (ω m c s : ℝ) : ℝ := 2 * shrink m c s * c * ω * over m c s / (s * √(1 + over m c s))

/-- `m = (known·τ·s/2ω)²`, with `known² = (J/τ)/(N·τ)`. -/
noncomputable def strength (ω s J N : ℝ) : ℝ := J / N * s ^ 2 / (4 * ω ^ 2)

/-- The variances before a look, as functions of `ρ`. -/
noncomputable def wrong (ω c s N ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![N * (1 - ρ ^ 2) / ρ ^ 2, N * (c * ω * (1 - ρ ^ 2) ^ 2 / (s * (1 + ρ ^ 2))) / ρ ^ 2;
    N * (c * ω * (1 - ρ ^ 2) ^ 2 / (s * (1 + ρ ^ 2))) / ρ ^ 2,
    N * ω ^ 2 * (1 - ρ ^ 2) * ((1 - ρ ^ 2) ^ 2 + s ^ 2 * (3 * ρ ^ 2 - 1)) / (ρ ^ 2 * s ^ 2 * (1 + ρ ^ 2))]

/-- Free flight from one look to the next, and what a look leaves of an error with the gains `K` and `L`. -/
noncomputable def swing (ω c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c, s / ω; -ω * s, c]
def left (K L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - K, 0; -L, 1]

/-- `P` is what the filter for the noise `N` and the kicks `J` has wrong before every look alike, and `K` and `L` are its gains. -/
structure Steady (ω c s N J K L : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  place : K * (P 0 0 + N) = P 0 0
  rate : L * (P 0 0 + N) = P 1 0
  stays : swing ω c s * (left K L * P + !![0, 0; 0, J]) * (swing ω c s)ᵀ = P
  sound : 0 < P 0 0 ∧ 0 < P 1 1 ∧ 0 < P 0 0 * P 1 1 - P 0 1 * P 1 0

/-- With a given `ρ` everything is rational. -/
theorem steady_of_shrink {ω c s N ρ : ℝ} (hω : 0 < ω) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hN : 0 < N) (h0 : 0 < ρ) (h1 : ρ < 1) :
    Steady ω c s N (N * ω ^ 2 * (1 - ρ ^ 2) ^ 2 * ((1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * s ^ 2) / (s ^ 2 * ρ ^ 2 * (1 + ρ ^ 2) ^ 2))
      (1 - ρ ^ 2) (c * ω * (1 - ρ ^ 2) ^ 2 / (s * (1 + ρ ^ 2))) (wrong ω c s N ρ) := by
  have hw := hω.ne'
  have hr := h0.ne'
  have hq : (1 + ρ ^ 2) ≠ 0 := by positivity
  have hq1 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith
  have hc4 : c ^ 4 = (1 - s ^ 2) ^ 2 := by rw [← hc]; ring
  have hc3 : c ^ 3 = c * (1 - s ^ 2) := by rw [← hc]; ring
  have hs2 : 0 < s ^ 2 := by positivity
  have hs1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [wrong]; field_simp; ring
  · simp [wrong]; field_simp; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [wrong, swing, left, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring_nf <;>
      simp only [hc, hc3, hc4] <;> ring
  · simp [wrong]; positivity
  · have : 0 < (1 - ρ ^ 2) ^ 2 + s ^ 2 * (3 * ρ ^ 2 - 1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sq_nonneg (1 - ρ ^ 2)), mul_pos hs2 (pow_pos h0 2), mul_pos hs2 (pow_pos h0 4)]
    simp only [wrong, of_apply, cons_val', cons_val_one, cons_val_fin_one]
    positivity
  · have e : wrong ω c s N ρ 0 0 * wrong ω c s N ρ 1 1 - wrong ω c s N ρ 0 1 * wrong ω c s N ρ 1 0
        = N ^ 2 * ω ^ 2 * (1 - ρ ^ 2) ^ 2 * ((1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * s ^ 2) / (ρ ^ 2 * s ^ 2 * (1 + ρ ^ 2) ^ 2) := by
      simp [wrong]
      field_simp
      ring_nf
      simp only [hc]
      ring
    rw [e]
    positivity

private lemma under_root {m : ℝ} (c s : ℝ) (hm : 0 < m) : 0 < s ^ 4 + 2 * m * (1 + c * c) + m * m := by
  nlinarith [sq_nonneg (s ^ 2), mul_pos hm hm, mul_nonneg hm.le (mul_self_nonneg c)]

/-- The square roots of the code: `ρ` lies between 0 and 1, and `over` and `√(1 + over)` in it. -/
lemma shrink_spec {m c s : ℝ} (hm : 0 < m) :
    let ρ := shrink m c s
    0 < ρ ∧ ρ < 1 ∧ over m c s = (1 - ρ ^ 2) ^ 2 / (4 * ρ ^ 2) ∧ √(1 + over m c s) = (1 + ρ ^ 2) / (2 * ρ) := by
  intro ρ
  have hE : 0 < over m c s := by
    have h1 := Real.sqrt_pos.2 (under_root c s hm)
    have h2 := mul_self_nonneg s
    have h3 : 0 ≤ 2 * m * (1 + c * c) + m * m := by nlinarith [mul_pos hm hm, mul_nonneg hm.le (mul_self_nonneg c)]
    have h4 := div_nonneg h3 (add_nonneg h1.le h2)
    unfold over; linarith
  set E := over m c s with hEd
  have a := Real.sq_sqrt hE.le
  have b := Real.sq_sqrt (show 0 ≤ 1 + E by linarith)
  have ha : 0 < √E := Real.sqrt_pos.2 hE
  have hb : 1 < √(1 + E) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by simp; exact hE)
  have hr : ρ = √(1 + E) - √E := by
    show 1 / (√(1 + E) + √E) = _
    rw [div_eq_iff (by positivity)]
    linear_combination a - b
  have hr0 : 0 < ρ := one_div_pos.2 (by positivity)
  have hinv : ρ * (√(1 + E) + √E) = 1 := one_div_mul_cancel (by positivity)
  refine ⟨hr0, ?_, ?_, ?_⟩
  · show 1 / (√(1 + E) + √E) < 1
    rw [div_lt_one (by positivity)]; linarith
  · rw [eq_div_iff (by positivity)]
    have h1 : 1 - ρ ^ 2 = 2 * ρ * √E := by linear_combination (-1 : ℝ) * hinv - ρ * hr
    rw [h1]
    linear_combination (-4 * ρ ^ 2) * a
  · rw [eq_div_iff (by positivity)]
    linear_combination hinv - ρ * hr

/-- The equation behind the root in `over`. -/
lemma over_eq {m c s : ℝ} (hm : 0 < m) (hcs : c ^ 2 + s ^ 2 = 1) :
    m * (1 + over m c s) = over m c s * (over m c s + s ^ 2) := by
  have hR := (under_root c s hm).le
  have hq := Real.sq_sqrt hR
  have hp : 0 < √(s ^ 4 + 2 * m * (1 + c * c) + m * m) + s * s :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 (under_root c s hm)) (mul_self_nonneg s)
  set R := √(s ^ 4 + 2 * m * (1 + c * c) + m * m)
  have h : over m c s = (m - s ^ 2 + R) / 2 := by
    unfold over
    have : (2 * m * (1 + c * c) + m * m) / (R + s * s) = R - s ^ 2 := by
      rw [div_eq_iff hp.ne']; linear_combination (-1 : ℝ) * hq
    rw [this]; ring
  rw [h]
  linear_combination (-1 / 4 : ℝ) * hq - m * hcs / 2

lemma gainRate_eq {ω m c s : ℝ} (hs : s ≠ 0) (hm : 0 < m) :
    gainRate ω m c s = c * ω * (1 - shrink m c s ^ 2) ^ 2 / (s * (1 + shrink m c s ^ 2)) := by
  obtain ⟨h0, -, hE, hh⟩ := shrink_spec (c := c) (s := s) hm
  unfold gainRate
  rw [hh, hE]
  set ρ := shrink m c s
  have := h0.ne'
  field_simp
  ring

/-- **The gains of `steadyGains` are those at which the filter stands still**, for any light, any noise and any time between looks but a whole number of
half turns. -/
theorem steadyGains_rest {ω c s N J : ℝ} (hω : 0 < ω) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hN : 0 < N) (hJ : 0 < J) :
    let m := strength ω s J N
    Steady ω c s N J (gainPlace m c s) (gainRate ω m c s) (wrong ω c s N (shrink m c s)) := by
  intro m
  have hm : 0 < m := by simp only [m, strength]; positivity
  obtain ⟨h0, h1, hE, hh⟩ := shrink_spec (c := c) (s := s) hm
  have ho := over_eq hm hcs
  have hq : 0 < 1 + shrink m c s ^ 2 := by positivity
  have hK : gainPlace m c s = 1 - shrink m c s ^ 2 := by unfold gainPlace; ring
  have hL := gainRate_eq (ω := ω) (c := c) hs hm
  have hJ' : J = N * ω ^ 2 * (1 - shrink m c s ^ 2) ^ 2 * ((1 - shrink m c s ^ 2) ^ 2 + 4 * shrink m c s ^ 2 * s ^ 2)
      / (s ^ 2 * shrink m c s ^ 2 * (1 + shrink m c s ^ 2) ^ 2) := by
    have hJm : J = 4 * N * ω ^ 2 * m / s ^ 2 := by simp only [m, strength]; field_simp
    rw [hE] at ho
    set ρ := shrink m c s
    have hr := h0.ne'
    have hm' : m = (1 - ρ ^ 2) ^ 2 * ((1 - ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * s ^ 2) / (4 * ρ ^ 2 * (1 + ρ ^ 2) ^ 2) := by
      rw [eq_div_iff (by positivity)]
      field_simp at ho
      linear_combination ho
    rw [hJm, hm']
    field_simp
  rw [hK, hL]
  conv => arg 5; rw [hJ']
  exact steady_of_shrink hω hs hcs hN h0 h1

/-- What the filter has wrong after one look is this times what it had wrong after the one before. -/
noncomputable def passes (ω c s K L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := left K L * swing ω c s

/-- **An error dies out as `ρʲ` over `j` looks:** both eigenvalues of `passes` have the size `ρ`, which is below 1 in light of any strength. A single look may still lengthen
an error, since `passes` is not normal. -/
theorem error_shrinks {ω m c s : ℝ} (hω : 0 < ω) (hs : s ≠ 0) (hcs : c ^ 2 + s ^ 2 = 1) (hm : 0 < m) {z : ℂ}
    (h : ((passes ω c s (gainPlace m c s) (gainRate ω m c s)).map ((↑) : ℝ → ℂ)).charpoly.IsRoot z) :
    ‖z‖ = shrink m c s ∧ shrink m c s < 1 := by
  obtain ⟨h0, h1, hE, hh⟩ := shrink_spec (c := c) (s := s) hm
  refine ⟨?_, h1⟩
  set ρ := shrink m c s with hρ
  have hr := h0.ne'
  have hw := hω.ne'
  set M := passes ω c s (gainPlace m c s) (gainRate ω m c s) with hM
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith
  have ht : M.trace = 4 * c * ρ ^ 2 / (1 + ρ ^ 2) := by
    rw [hM, Matrix.trace_fin_two]
    simp [passes, left, swing, Matrix.mul_apply, Fin.sum_univ_two, gainPlace, gainRate_eq hs hm, ← hρ]
    field_simp
    ring
  have hd : M.det = ρ ^ 2 := by
    rw [hM, passes, det_mul, left, swing, det_fin_two_of, det_fin_two_of, gainPlace, ← hρ]
    field_simp
    linear_combination ρ ^ 2 * hcs
  have hz : z ^ 2 - (M.trace : ℂ) * z + (M.det : ℂ) = 0 := by
    rw [Polynomial.IsRoot.def, Matrix.eval_charpoly, det_fin_two] at h
    rw [Matrix.trace_fin_two, Matrix.det_fin_two]
    simp at h
    push_cast
    linear_combination h
  have hlt : M.trace ^ 2 < 4 * M.det := by
    rw [ht, hd, div_pow, div_lt_iff₀ (by positivity)]
    have hc1 : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have h2 : 0 < (1 - ρ ^ 2) ^ 2 := by have : 0 < 1 - ρ ^ 2 := by nlinarith
                                        positivity
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (pow_pos h0 4).le, mul_pos (pow_pos h0 2) h2]
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two] at hre him
  have hy : z.im ≠ 0 := by
    intro hy
    rw [hy] at hre
    nlinarith [sq_nonneg (2 * z.re - M.trace)]
  have hx : 2 * z.re = M.trace := by
    have : z.im * (2 * z.re - M.trace) = 0 := by linear_combination him
    linarith [(mul_eq_zero.1 this).resolve_left hy]
  have hn : ‖z‖ ^ 2 = ρ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← hd]
    linear_combination (-1 : ℝ) * hre + z.re * hx
  exact (pow_left_inj₀ (norm_nonneg z) h0.le two_ne_zero).1 hn

/-- One look later: the wave `(x, v)` has swung under the push `2Γv'` that the loop held, and the filter, which had `(x', v')`, has reckoned with the same push and
then put itself right. What it has wrong obeys `passes`, and `Γ` is not in it. -/
theorem error_alone {ω : ℝ} (Γ τ K L x v x' v' : ℝ) :
    let X := held ω x v (2 * Γ * v') τ
    let Y := heldRate ω x v (2 * Γ * v') τ
    let X' := held ω x' v' (2 * Γ * v') τ
    let Y' := heldRate ω x' v' (2 * Γ * v') τ
    ![X - (X' + K * (X - X')), Y - (Y' + L * (X - X'))]
      = passes ω (Real.cos (ω * τ)) (Real.sin (ω * τ)) K L *ᵥ ![x - x', v - v'] := by
  intro X Y X' Y'
  ext i
  fin_cases i <;>
    simp [X, Y, X', Y', held, heldRate, passes, left, swing, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- What an error of the filter does to the wave through the loop, on `(x, v)`. -/
noncomputable def strays (ω Γ τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 2 * Γ * (1 - Real.cos (ω * τ)) / ω ^ 2; 0, 2 * Γ * Real.sin (ω * τ) / ω]

theorem wave_follows {ω : ℝ} (Γ τ x v x' v' : ℝ) :
    ![held ω x v (2 * Γ * v') τ, heldRate ω x v (2 * Γ * v') τ]
      = strays ω Γ τ *ᵥ ![x - x', v - v'] + followed ω Γ τ *ᵥ ![x, v] := by
  ext i
  fin_cases i <;> simp [held, heldRate, strays, followed] <;> ring

/-- **The loop with a camera** on the errors of its filter and the wave together: it fades both exactly if `Γ` is below the limit of a loop that knows the rate. -/
theorem camera_loop {ω Γ τ m : ℝ} (hω : 0 < ω) (hτ : 0 < τ) (hΓ : 0 < Γ) (h : ω * τ < Real.pi) (hm : 0 < m) :
    let c := Real.cos (ω * τ)
    let s := Real.sin (ω * τ)
    (∀ z : ℂ, ((fromBlocks (passes ω c s (gainPlace m c s) (gainRate ω m c s)) 0 (strays ω Γ τ) (followed ω Γ τ)).map
      ((↑) : ℝ → ℂ)).charpoly.IsRoot z → ‖z‖ < 1) ↔ Γ < ω / 2 * (Real.cos (ω * τ / 2) / Real.sin (ω * τ / 2)) := by
  intro c s
  have hs : s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hω hτ) h).ne'
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  rw [← followed_fades hω hτ hΓ h, fromBlocks_map]
  have e0 : (0 : Matrix (Fin 2) (Fin 2) ℝ).map ((↑) : ℝ → ℂ) = 0 := by ext; simp
  rw [e0, charpoly_fromBlocks_zero₁₂]
  constructor
  · intro H z hz
    exact H z (by rw [Polynomial.IsRoot.def, Polynomial.eval_mul, hz.eq_zero, mul_zero])
  · intro H z hz
    rw [Polynomial.IsRoot.def, Polynomial.eval_mul] at hz
    rcases mul_eq_zero.1 hz with h1 | h1
    · have := error_shrinks hω hs hcs hm h1
      rw [this.1]; exact this.2
    · exact H z h1

end QMKitChecks.Camera
