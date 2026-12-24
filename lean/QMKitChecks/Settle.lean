/-
The filter of QMKit's `feedback.oscillator` settles at `variances` from every start, and how fast.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import QMKitChecks.Feedback

/-!
# From every start

`Atom.apart` measures how far two states are from each other: `tr(V⁻¹V') + tr(V'⁻¹V) - 4` for their matrices `V`, `V'` of variances.
It is 0 only for equal ones. Along any solution of the filter's equation the distance from `variances` falls at the rate `4ηk·xx` at least
(`Atom.apart_le`), so the variances tend to them (`Atom.settles`). That the equation has a solution is not proved.
-/

namespace QMKitChecks.Feedback

open Real Filter Topology Set

namespace Atom

variable (A : Atom)

/-- The variances move as the filter has them, and stay those of a state. -/
structure Filters (X P C : ℝ → ℝ) : Prop where
  x : ∀ t, 0 ≤ t → HasDerivAt X (2 * C t / A.m - A.seen * X t ^ 2) t
  p : ∀ t, 0 ≤ t → HasDerivAt P (-2 * A.spring * C t + A.kick - A.seen * C t ^ 2) t
  xp : ∀ t, 0 ≤ t → HasDerivAt C (P t / A.m - A.spring * X t - A.seen * X t * C t) t
  pos : ∀ t, 0 ≤ t → 0 < X t
  det_pos : ∀ t, 0 ≤ t → 0 < X t * P t - C t ^ 2

noncomputable def det₀ : ℝ := A.xx * A.pp - A.xp ^ 2

lemma det₀_pos : 0 < A.det₀ := by
  unfold det₀; rw [det_eq]; exact div_pos A.kick_pos A.seen_pos

/-- How far a state is from the settled one. -/
noncomputable def apart (X P C : ℝ) : ℝ :=
  (A.pp * X + A.xx * P - 2 * A.xp * C) * (1 / A.det₀ + 1 / (X * P - C ^ 2)) - 4

/-- The distance as a sum of squares. -/
lemma apart_eq {X P C : ℝ} (hX : 0 < X) (hD : 0 < X * P - C ^ 2) :
    A.apart X P C = ((A.xx * C - A.xp * X) ^ 2 * (A.det₀ + (X * P - C ^ 2))
      + (X * A.det₀ - A.xx * (X * P - C ^ 2)) ^ 2 + A.det₀ * (X * P - C ^ 2) * (X - A.xx) ^ 2)
      / (A.xx * X * A.det₀ * (X * P - C ^ 2)) := by
  have hx := A.xx_pos
  have hd := A.det₀_pos
  have e : A.pp = (A.det₀ + A.xp ^ 2) / A.xx := by unfold det₀; field_simp; ring
  have e' : P = ((X * P - C ^ 2) + C ^ 2) / X := by field_simp; ring
  unfold apart
  generalize hD' : X * P - C ^ 2 = D at *
  rw [e, e']
  generalize A.det₀ = d at *
  field_simp
  ring

/-- The rate at which the distance changes: `-4ηk·xx` times itself, less something that is not negative. -/
lemma hasDerivAt_apart {X P C : ℝ → ℝ} (h : A.Filters X P C) {t : ℝ} (ht : 0 ≤ t) :
    ∃ q, 0 ≤ q ∧ HasDerivAt (fun t => A.apart (X t) (P t) (C t))
      (-(A.seen * A.xx) * A.apart (X t) (P t) (C t) - q) t := by
  have hS := A.seen_pos
  have hx := A.xx_pos
  have hd := A.det₀_pos
  have hc := A.xp_pos
  have hm := A.m_pos
  have hX := h.pos t ht
  have hD := h.det_pos t ht
  set D := X t * P t - C t ^ 2 with hDdef
  set W1 := (X t - A.xx) * -(C t) + (C t - A.xp) * X t
  set W2 := (C t - A.xp) * -(C t) + (P t - A.pp) * X t
  refine ⟨A.kick / D ^ 2 * (((A.xx * W2 - A.xp * W1) ^ 2 + A.det₀ * W1 ^ 2) / (A.det₀ * A.xx))
    + A.seen * (((A.xx * (C t - A.xp) - A.xp * (X t - A.xx)) ^ 2 + A.det₀ * (X t - A.xx) ^ 2) / (A.det₀ * A.xx)), ?_, ?_⟩
  · have := A.kick_pos; positivity
  have h1 := (((h.x t ht).const_mul A.pp).add ((h.p t ht).const_mul A.xx)).sub ((h.xp t ht).const_mul (2 * A.xp))
  have h2 := ((h.x t ht).mul (h.p t ht)).sub ((h.xp t ht).pow 2)
  have h3 := ((h2.inv hD.ne').const_add (1 / A.det₀))
  have h4 := (h1.mul h3).sub_const 4
  have hf : (fun t => A.apart (X t) (P t) (C t)) = fun t => (A.pp * X t + A.xx * P t - 2 * A.xp * C t)
      * (1 / A.det₀ + (X t * P t - C t ^ 2)⁻¹) - 4 := by
    funext s; simp [apart]
  rw [hf]
  convert h4 using 1
  -- everything in terms of what is free: `seen`, `xx`, `xp` and the determinant
  have em : 1 / A.m = A.seen * A.xx ^ 2 / (2 * A.xp) := by
    have := A.xx_eq; field_simp; linarith
  have ek : A.kick = A.seen * A.det₀ := by unfold det₀; rw [det_eq]; field_simp
  have ep : A.pp = (A.det₀ + A.xp ^ 2) / A.xx := by unfold det₀; field_simp; ring
  have es : A.spring = A.pp * (1 / A.m) / A.xx - A.seen * A.xp := by
    have := A.settled.xp; field_simp at this ⊢; linarith
  have eP : P t = (D + C t ^ 2) / X t := by rw [hDdef]; field_simp; ring
  simp only [div_eq_mul_one_div (2 * C t) A.m, div_eq_mul_one_div (P t) A.m, W1, W2, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.inv_apply]
  unfold apart
  rw [← hDdef, es, em, ek, ep, eP]
  clear_value D
  field_simp
  ring

/-- What the filter had wrong at the start is forgotten at the rate `4ηk·xx` at least. -/
theorem apart_le {X P C : ℝ → ℝ} (h : A.Filters X P C) {t : ℝ} (ht : 0 ≤ t) :
    A.apart (X t) (P t) (C t) ≤ A.apart (X 0) (P 0) (C 0) * exp (-(A.seen * A.xx) * t) := by
  set r := A.seen * A.xx
  have hf : ∀ s, 0 ≤ s → ∃ q, 0 ≤ q ∧ HasDerivAt (fun s => A.apart (X s) (P s) (C s) * exp (r * s)) (-q * exp (r * s)) s := by
    intro s hs
    obtain ⟨q, hq, hd⟩ := A.hasDerivAt_apart h hs
    refine ⟨q, hq, ?_⟩
    have he : HasDerivAt (fun s => exp (r * s)) (exp (r * s) * r) s := by
      simpa using ((hasDerivAt_id s).const_mul r).exp
    convert hd.mul he using 1
    ring
  have hanti : AntitoneOn (fun s => A.apart (X s) (P s) (C s) * exp (r * s)) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun s hs => ?_) (fun s hs => ?_) fun s hs => ?_
    · obtain ⟨_, _, hd⟩ := hf s hs; exact hd.continuousAt.continuousWithinAt
    · obtain ⟨_, _, hd⟩ := hf s (interior_subset hs); exact hd.differentiableAt.differentiableWithinAt
    · obtain ⟨q, hq, hd⟩ := hf s (interior_subset hs)
      rw [hd.deriv]
      have := exp_pos (r * s)
      nlinarith
  have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [mul_zero, exp_zero, mul_one] at h1
  have h2 : exp (r * t) * exp (-r * t) = 1 := by rw [← exp_add]; simp
  calc A.apart (X t) (P t) (C t) = A.apart (X t) (P t) (C t) * exp (r * t) * exp (-r * t) := by rw [mul_assoc, h2, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (exp_pos _).le

/-- Two positive numbers whose square distance is a small share `a` of their product are close. -/
private lemma close {a u v : ℝ} (hv : 0 < v) (hu : 0 < u) (ha : a ≤ 1) (h : (u - v) ^ 2 ≤ a * (u * v)) :
    (u - v) ^ 2 ≤ 3 * v ^ 2 * a := by
  have ha0 : 0 ≤ a := by
    by_contra hn; push Not at hn
    nlinarith [mul_pos hu hv, sq_nonneg (u - v)]
  have h1 : u ≤ 3 * v := by
    by_contra hn; push Not at hn
    nlinarith [mul_le_mul_of_nonneg_right ha (mul_pos hu hv).le, mul_pos hu hv]
  calc (u - v) ^ 2 ≤ a * (u * v) := h
    _ ≤ a * (3 * v * v) := by gcongr
    _ = 3 * v ^ 2 * a := by ring

private lemma tendsto_of_sq_le {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (h : ∀ᶠ t in atTop, g t ^ 2 ≤ f t) :
    Tendsto g atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => g t ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) h hf
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2

/-- Whatever the filter knew at the start, its variances tend to `variances`. The record does not come into it. -/
theorem settles {X P C : ℝ → ℝ} (h : A.Filters X P C) :
    Tendsto X atTop (𝓝 A.xx) ∧ Tendsto P atTop (𝓝 A.pp) ∧ Tendsto C atTop (𝓝 A.xp) := by
  have hx := A.xx_pos
  have hd := A.det₀_pos
  have hr : 0 < A.seen * A.xx := mul_pos A.seen_pos hx
  set f : ℝ → ℝ := fun t => A.apart (X 0) (P 0) (C 0) * exp (-(A.seen * A.xx) * t) with hf
  have hf0 : Tendsto f atTop (𝓝 0) := by
    have : Tendsto (fun t => exp (-(A.seen * A.xx) * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have := this.const_mul (A.apart (X 0) (P 0) (C 0))
    rwa [mul_zero] at this
  have h1 : ∀ᶠ t in atTop, f t ≤ 1 := hf0.eventually (eventually_le_nhds one_pos)
  -- each square in `apart` is small
  have key : ∀ t, 0 ≤ t → let D := X t * P t - C t ^ 2
      (X t - A.xx) ^ 2 ≤ f t * (X t * A.xx) ∧ (A.xx * D - A.det₀ * X t) ^ 2 ≤ f t * ((A.xx * D) * (A.det₀ * X t))
        ∧ (A.xx * C t - A.xp * X t) ^ 2 ≤ f t * (X t * A.xx) * A.det₀ := by
    intro t ht D
    have hX := h.pos t ht
    have hD : 0 < D := h.det_pos t ht
    have h2 := A.apart_le h ht
    rw [A.apart_eq hX hD, div_le_iff₀ (by positivity)] at h2
    change _ ≤ f t * _ at h2
    change (A.xx * C t - A.xp * X t) ^ 2 * (A.det₀ + D) + (X t * A.det₀ - A.xx * D) ^ 2 + A.det₀ * D * (X t - A.xx) ^ 2
      ≤ f t * (A.xx * X t * A.det₀ * D) at h2
    have s1 : 0 ≤ (A.xx * C t - A.xp * X t) ^ 2 * (A.det₀ + D) := by positivity
    have s2 : 0 ≤ (X t * A.det₀ - A.xx * D) ^ 2 := sq_nonneg _
    have s3 : 0 ≤ A.det₀ * D * (X t - A.xx) ^ 2 := by positivity
    have s4 : 0 ≤ (A.xx * C t - A.xp * X t) ^ 2 * A.det₀ := by positivity
    refine ⟨?_, ?_, ?_⟩
    · refine le_of_mul_le_mul_left ?_ (mul_pos hd hD)
      nlinarith
    · nlinarith
    · refine le_of_mul_le_mul_left ?_ hD
      nlinarith
  have hX : Tendsto X atTop (𝓝 A.xx) := by
    have : Tendsto (fun t => X t - A.xx) atTop (𝓝 0) := by
      refine tendsto_of_sq_le (f := fun t => 3 * A.xx ^ 2 * f t) (by simpa using hf0.const_mul (3 * A.xx ^ 2)) ?_
      filter_upwards [h1, eventually_ge_atTop 0] with t ht ht0
      exact close hx (h.pos t ht0) ht (key t ht0).1
    simpa using this.add_const A.xx
  have hprod : Tendsto (fun t => f t * (X t * A.xx) * A.det₀) atTop (𝓝 0) := by
    simpa using (hf0.mul (hX.mul_const A.xx)).mul_const A.det₀
  have hC : Tendsto C atTop (𝓝 A.xp) := by
    have h2 : Tendsto (fun t => A.xx * C t - A.xp * X t) atTop (𝓝 0) := by
      refine tendsto_of_sq_le hprod ?_
      filter_upwards [eventually_ge_atTop 0] with t ht0
      exact (key t ht0).2.2
    have h3 := (h2.add (hX.const_mul A.xp)).div_const A.xx
    have e : (0 + A.xp * A.xx) / A.xx = A.xp := by field_simp; ring
    rw [e] at h3
    refine h3.congr fun t => ?_
    field_simp
    ring
  have hD : Tendsto (fun t => X t * P t - C t ^ 2) atTop (𝓝 A.det₀) := by
    have h2 : Tendsto (fun t => A.xx * (X t * P t - C t ^ 2) - A.det₀ * X t) atTop (𝓝 0) := by
      have h4 : Tendsto (fun t => 3 * (A.det₀ * X t) ^ 2 * f t) atTop (𝓝 0) := by
        simpa using (((hX.const_mul A.det₀).pow 2).const_mul 3).mul hf0
      refine tendsto_of_sq_le h4 ?_
      filter_upwards [h1, eventually_ge_atTop 0] with t ht ht0
      exact close (mul_pos hd (h.pos t ht0)) (mul_pos hx (h.det_pos t ht0)) ht (key t ht0).2.1
    have h3 := (h2.add (hX.const_mul A.det₀)).div_const A.xx
    have e : (0 + A.det₀ * A.xx) / A.xx = A.det₀ := by field_simp; ring
    rw [e] at h3
    refine h3.congr fun t => ?_
    field_simp
    ring
  refine ⟨hX, ?_, hC⟩
  have h2 := (hD.add (hC.pow 2)).div hX hx.ne'
  have e : (A.det₀ + A.xp ^ 2) / A.xx = A.pp := by unfold det₀; field_simp; ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht0
  have := (h.pos t ht0).ne'
  change (X t * P t - C t ^ 2 + C t ^ 2) / X t = P t
  field_simp
  ring

end Atom

end QMKitChecks.Feedback
