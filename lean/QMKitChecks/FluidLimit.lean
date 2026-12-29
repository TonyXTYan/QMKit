import QMKitChecks.FluidCurvatureError
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Refinement of the density stencil

When the two mesh errors and the error at the centre tend to zero, the
remaining condition is that sample noise be little-o of the smaller
spacing squared. The aspect ratio may change. At a positive definite
true Hessian the estimates converge and the guard eventually accepts
at any fixed positive tolerance. A fixed positive noise allowance instead
forces eventual refusal as a spacing shrinks, provided the measured
leading entry stays bounded above.
-/

namespace QMKitChecks.FluidLimit
open Filter Topology FluidCore FluidCurvature FluidResponse

variable {hx hy η err e : ℕ → ℝ} {h mesh : ℕ → Hessian ℝ} {t : Hessian ℝ}

private theorem noise_limit {x y : ℕ → ℝ}
    (px : ∀ n, 0 < hx n) (py : ∀ n, 0 < hy n) (pn : ∀ n, 0 ≤ η n)
    (lx : ∀ n, min (hx n) (hy n) ≤ x n) (ly : ∀ n, min (hx n) (hy n) ≤ y n)
    (small : Tendsto (fun n => η n / min (hx n) (hy n) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => η n / (x n * y n)) atTop (𝓝 0) := by
  have pos (n) := lt_min (px n) (py n)
  exact squeeze_zero (fun n => div_nonneg (pn n)
    (mul_nonneg ((pos n).le.trans (lx n)) ((pos n).le.trans (ly n))))
    (fun n => div_le_div_of_nonneg_left (pn n) (sq_pos_of_pos (pos n))
      (by rw [sq]; exact mul_le_mul (lx n) (ly n) (pos n).le ((pos n).le.trans (lx n)))) small

/-- The actual maximum of the three error budgets goes to zero. -/
theorem allowance_limit (px : ∀ n, 0 < hx n) (py : ∀ n, 0 < hy n) (pn : ∀ n, 0 ≤ η n)
    (small : Tendsto (fun n => η n / min (hx n) (hy n) ^ 2) atTop (𝓝 0))
    (off : Tendsto err atTop (𝓝 0))
    (xx : Tendsto (fun n => (mesh n).xx) atTop (𝓝 0))
    (xy : Tendsto (fun n => (mesh n).xy) atTop (𝓝 0))
    (yy : Tendsto (fun n => (mesh n).yy) atTop (𝓝 0)) :
    Tendsto (fun n => allowance (hx n) (hy n) (η n) (err n) (mesh n)) atTop (𝓝 0) := by
  have l (n) := min_le_left (hx n) (hy n)
  have r (n) := min_le_right (hx n) (hy n)
  have nx := (noise_limit px py pn l l small).const_mul 4
  have nm := noise_limit px py pn l r small
  have ny := (noise_limit px py pn r r small).const_mul 4
  simpa only [allowance, Pi.add_apply, sq, mul_div_assoc, mul_zero, add_zero, max_self] using
    off.add ((xx.add nx).max ((xy.add nm).max (yy.add ny)))

private theorem entry_limit {x : ℕ → ℝ} {a : ℝ}
    (w : ∀ n, |a - x n| ≤ e n) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [Real.dist_eq, abs_sub_comm]; exact w n) he

/-- For any positive tolerance the guard eventually returns the estimates,
which converge to the specified response. Orientation is held fixed. -/
theorem response_limit (w : ∀ n, Within (h n) t (e n))
    (he : Tendsto e atTop (𝓝 0)) (px : 0 < t.xx) (pd : 0 < det t)
    (s b : ℝ) {tol : ℝ} (htol : 0 < tol) :
    Tendsto (fun n => response (h n) s b) atTop (𝓝 (response t s b)) ∧
    ∀ᶠ n in atTop, estimateResponse (h n) s (e n) b tol = some (response (h n) s b) := by
  have x := entry_limit (fun n => (w n).1) he
  have y := entry_limit (fun n => (w n).2.1) he
  have z := entry_limit (fun n => (w n).2.2) he
  have d : Tendsto (fun n => det (h n)) atTop (𝓝 (det t)) :=
    (x.mul z).sub (y.pow 2)
  have E : Tendsto (fun n => budget (h n) (e n)) atTop (𝓝 0) := by
    simpa only [budget, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (((x.abs.add z.abs).add (y.abs.const_mul 2)).mul he).add ((he.pow 2).const_mul 2)
  have L : Tendsto (fun n => lower (h n) (e n)) atTop (𝓝 (det t)) := by
    simpa only [lower, sub_zero] using d.sub E
  have sqrtpos := Real.sqrt_pos.mpr pd
  have rad {q : ℕ → ℝ} {a : ℝ} (l : Tendsto q atTop (𝓝 a)) :
      Tendsto (fun n => radius (q n) (e n) (budget (h n) (e n)) (lower (h n) (e n)) b)
        atTop (𝓝 0) := by
    simpa only [radius, Pi.div_apply, zero_div, mul_zero, add_zero] using
      ((he.div L.sqrt sqrtpos.ne').add ((l.abs.mul E).div
        ((L.const_mul 2).mul L.sqrt) (by positivity))).const_mul |b|
  constructor
  · exact ((y.neg.div d.sqrt sqrtpos.ne').const_mul (s*b)).prodMk_nhds
      ((x.div d.sqrt sqrtpos.ne').const_mul (s*b))
  · filter_upwards [he.eventually_lt x px, tendsto_const_nhds.eventually_lt L pd,
      (rad y.neg).eventually_lt tendsto_const_nhds htol,
      (rad x).eventually_lt tendsto_const_nhds htol] with n hx' hl ry rx
    have ha : accept (h n) (e n) b tol := accept_iff.mpr
      ⟨(abs_nonneg _).trans (w n).1, htol.le, hx', hl, ry.le, rx.le⟩
    simp [estimateResponse, ha]


/-- With a fixed positive allowance for sample noise, the necessary
positivity margin eventually fails even for bounded measurements.
The threshold follows from the sharp diagonal noise factor. -/
theorem noise_floor {η C : ℝ} (pn : 0 < η) (px : ∀ n, 0 < hx n)
    (small : Tendsto hx atTop (𝓝 0)) (bounded : ∀ n, (h n).xx ≤ C)
    (cost : ∀ n, 4 * η / hx n ^ 2 ≤ e n) (b tol : ℝ) :
    ∀ᶠ n in atTop, accept (h n) (e n) b tol = false := by
  have mul : Tendsto (fun n => C * hx n ^ 2) atTop (𝓝 0) := by
    simpa using (small.pow 2).const_mul C
  filter_upwards [mul.eventually_lt tendsto_const_nhds
    (show 0 < 4 * η by positivity)] with n hn
  have le : (h n).xx ≤ e n :=
    (bounded n).trans (((lt_div_iff₀ (sq_pos_of_pos (px n))).mpr hn).le.trans (cost n))
  exact Bool.eq_false_iff.mpr fun ha => le.not_gt (accept_iff.mp ha).2.2.1

/-- A fixed error floor can be harmless at one spacing yet force refusal
at the next, even when the measured curvature is always the identity. -/
theorem noise_example :
    accept (R := ℚ) ⟨1,0,1⟩ (4 * (1/32) / 1^2) 1 2 = true ∧
    accept (R := ℚ) ⟨1,0,1⟩ (4 * (1/32) / (1/2)^2) 1 2 = false := by
  norm_num [accept, fits, lower, budget, det]

/-- A sequence of noisy patches with uniform fourth derivative bounds.
The true Hessian is fixed. The centre error can, for example, be supplied
by `FluidCurvatureError.centre_error` with a shrinking location error. -/
theorem refinement {f : ℕ → ℝ → ℝ → ℝ} {seen : ℕ → Pixel → ℝ}
    {A B C D : ℝ} (px : ∀ n, 0 < hx n) (py : ∀ n, 0 < hy n) (pn : ∀ n, 0 ≤ η n)
    (sx : Tendsto hx atTop (𝓝 0)) (sy : Tendsto hy atTop (𝓝 0))
    (small : Tendsto (fun n => η n / min (hx n) (hy n) ^ 2) atTop (𝓝 0))
    (off : Tendsto err atTop (𝓝 0))
    (centre : ∀ n, Within (FluidCurvatureError.curvature (f n) 0 0) t (err n))
    (xx : ∀ n, FluidCurvatureError.LineBound 4 (fun x => f n x 0) (hx n) A)
    (xy : ∀ n, FluidCurvatureError.CornerBound (f n) (hx n) (hy n) B C)
    (yy : ∀ n, FluidCurvatureError.LineBound 4 (f n 0) (hy n) D)
    (data : ∀ n i, |sample (hx n) (hy n) (f n) i - seen n i| ≤ η n)
    (pos : 0 < t.xx) (pd : 0 < det t) (s b : ℝ) {tol : ℝ} (htol : 0 < tol) :
    let H := fun n => stencil (hx n) (hy n) (seen n)
    let E := fun n => allowance (hx n) (hy n) (η n) (err n)
      (FluidCurvatureError.mesh (hx n) (hy n) A B C D)
    Tendsto (fun n => response (H n) s b) atTop (𝓝 (response t s b)) ∧
      ∀ᶠ n in atTop, estimateResponse (H n) s (E n) b tol = some (response (H n) s b) := by
  intro H E
  have w (n) : Within (H n) t (E n) :=
    within_patch (px n) (py n) (data n)
      (FluidCurvatureError.consistent (px n) (py n) (xx n) (xy n) (yy n)) (centre n)
  apply response_limit w _ pos pd s b htol
  apply allowance_limit (mesh := fun n => FluidCurvatureError.mesh (hx n) (hy n) A B C D)
    px py pn small off
  · simpa [FluidCurvatureError.mesh] using ((sx.pow 2).const_mul A).div_const 12
  · simpa [FluidCurvatureError.mesh] using
      (((sx.pow 2).const_mul B).div_const 6).add (((sy.pow 2).const_mul C).div_const 6)
  · simpa [FluidCurvatureError.mesh] using ((sy.pow 2).const_mul D).div_const 12

end QMKitChecks.FluidLimit
