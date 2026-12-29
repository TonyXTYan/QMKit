import QMKitChecks.FluidCore
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Curvature errors from the mesh and the choice of centre

The density `f` is written in coordinates relative to the centre of a
rectangular patch. `consistent` bounds the clean stencil error from fourth
derivatives. For the corner difference take one central difference in each
direction. A mean value bound in the other direction controls the third
derivative of the first difference, so no inverse power of the aspect
ratio enters the mixed error.

`centre_error` bounds the change of the true Hessian between this centre
and the point of interest. These two statements supply the mesh and
centring hypotheses of `FluidCore.patch_enclosure`. Derivative and position
bounds must be supplied separately from the nine measured values.
-/

namespace QMKitChecks.FluidCurvatureError
open FluidCurvature FluidResponse FluidCore Set

/-- Smoothness and a bound on one derivative along a sampled line.
The derivatives are ordinary, including at the endpoints. -/
structure LineBound (n : ℕ) (f : ℝ → ℝ) (h M : ℝ) : Prop where
  smooth : ∀ x ∈ Icc (-h) h, ContDiffAt ℝ n f x
  bound : ∀ x ∈ Icc (-h) h, |iteratedDeriv n f x| ≤ M

variable {g : ℝ → ℝ} {h M : ℝ}

private theorem remainder {n : ℕ} (hg : LineBound (n+1) g h M)
    (hh : 0 < h) {x : ℝ} (hx : |x| = h) :
    |g x - taylorWithinEval g n univ 0 x| ≤ M * h ^ (n+1) / (n+1).factorial := by
  have h0 : (0 : ℝ) ∈ Icc (-h) h := ⟨neg_nonpos.mpr hh.le, hh.le⟩
  have hin : uIcc 0 x ⊆ Icc (-h) h := uIcc_subset_Icc h0 (abs_le.mp hx.le)
  have hn : 0 ≠ x := (abs_pos.mp (hx ▸ hh : 0 < |x|)).symm
  have hc : ContDiffOn ℝ (↑n + 1) g (uIcc 0 x) := by
    rw [← Nat.cast_add_one]
    exact fun y hy => (hg.smooth y (hin hy)).contDiffWithinAt
  have same : taylorWithinEval g n (uIcc 0 x) 0 x = taylorWithinEval g n univ 0 x := by
    rw [taylor_within_apply, taylor_within_apply]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [iteratedDerivWithin_univ,
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hn)
        ((hg.smooth 0 h0).of_le (Nat.cast_le.mpr (Finset.mem_range.mp hk).le)) left_mem_uIcc]
  obtain ⟨c, hc', lag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hn hc
  rw [← same, lag, sub_zero, abs_div, abs_mul, abs_pow, hx,
    abs_of_nonneg (show (0 : ℝ) ≤ (↑((n+1).factorial) : ℝ) by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hg.bound c (hin (uIoo_subset_uIcc_self hc'))) (by positivity))
    (by positivity)

/-- Central first difference, using a third derivative bound. -/
theorem first_error (hh : 0 < h) (hg : LineBound 3 g h M) :
    |deriv g 0 - (g h - g (-h)) / (2 * h)| ≤ M * h ^ 2 / 6 := by
  have p := remainder (n := 2) hg hh (abs_of_pos hh)
  have m := remainder (n := 2) hg hh (show |-h| = h by rw [abs_neg, abs_of_pos hh])
  norm_num [taylorWithinEval_succ, Nat.factorial, iteratedDerivWithin_univ, iteratedDeriv_one,
    smul_eq_mul, abs_le] at p m
  rw [abs_le]
  constructor <;> field_simp <;> linarith

/-- Central second difference. The two cubic terms cancel. -/
theorem second_error (hh : 0 < h) (hg : LineBound 4 g h M) :
    |iteratedDeriv 2 g 0 - (g h - 2 * g 0 + g (-h)) / h ^ 2| ≤ M * h ^ 2 / 12 := by
  have p := remainder (n := 3) hg hh (abs_of_pos hh)
  have m := remainder (n := 3) hg hh (show |-h| = h by rw [abs_neg, abs_of_pos hh])
  norm_num [taylorWithinEval_succ, Nat.factorial, iteratedDerivWithin_univ, iteratedDeriv_one,
    smul_eq_mul, abs_le] at p m
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private theorem span_error (hh : 0 < h) (hg : LineBound 1 g h M) :
    |g h - g (-h)| ≤ M * (2 * h) := by
  have d : ∀ x ∈ Icc (-h) h, DifferentiableAt ℝ g x :=
    fun x hx => (hg.smooth x hx).differentiableAt (by norm_num)
  obtain ⟨c, hc, eq⟩ := exists_deriv_eq_slope g (show -h < h by linarith)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  have b := hg.bound c (Ioo_subset_Icc_self hc)
  rw [iteratedDeriv_one, eq, show h - -h = 2 * h by ring, abs_div,
      abs_of_pos (show 0 < 2 * h by positivity), div_le_iff₀ (by positivity)] at b
  exact b

/-- The Hessian of the density, taking the `x` derivative first for the mixed entry. -/
noncomputable def curvature (f : ℝ → ℝ → ℝ) (x y : ℝ) : Hessian ℝ :=
  ⟨iteratedDeriv 2 (fun u => f u y) x,
    deriv (fun v => deriv (fun u => f u v) x) y, iteratedDeriv 2 (f x) y⟩

/-- Hypotheses for the mixed derivative. Bound `∂y ∂x³ f` across the rectangle
and `∂y³ ∂x f` on its centre line. No change of derivative order is used. -/
structure CornerBound (f : ℝ → ℝ → ℝ) (hx hy Mxxxy Mxyyy : ℝ) : Prop where
  rows : ∀ y ∈ Icc (-hy) hy, ∀ x ∈ Icc (-hx) hx, ContDiffAt ℝ 3 (fun u => f u y) x
  xxxy : ∀ x ∈ Icc (-hx) hx,
    LineBound 1 (fun y => iteratedDeriv 3 (fun u => f u y) x) hy Mxxxy
  xyyy : LineBound 3 (fun y => deriv (fun u => f u y) 0) hy Mxyyy

variable {f : ℝ → ℝ → ℝ} {hx hy Mxxxx Mxxxy Mxyyy Myyyy : ℝ}

/-- The mixed error pays a third derivative bound for each of the
two successive central differences. -/
theorem mixed_error (px : 0 < hx) (py : 0 < hy) (hf : CornerBound f hx hy Mxxxy Mxyyy) :
    |(curvature f 0 0).xy -
      (f hx hy - f (-hx) hy - f hx (-hy) + f (-hx) (-hy)) / (4 * hx * hy)| ≤
      Mxxxy * hx ^ 2 / 6 + Mxyyy * hy ^ 2 / 6 := by
  have hpm : -hy ≤ hy := by linarith
  have plus := hf.rows hy (right_mem_Icc.mpr hpm)
  have minus := hf.rows (-hy) (left_mem_Icc.mpr hpm)
  let d := (fun x => f x hy) - (fun x => f x (-hy))
  have hd : LineBound 3 d hx (Mxxxy * (2 * hy)) := by
    constructor
    · exact fun x hx' => (plus x hx').sub (minus x hx')
    · intro x hx'
      unfold d
      rw [iteratedDeriv_sub (n := 3) (plus x hx') (minus x hx')]
      exact span_error (g := fun y => iteratedDeriv 3 (fun u => f u y) x) py (hf.xxxy x hx')
  have h0 : (0 : ℝ) ∈ Icc (-hx) hx := ⟨neg_nonpos.mpr px.le, px.le⟩
  have xd := first_error px hd
  have yd := first_error py hf.xyyy
  unfold d at xd
  rw [deriv_sub ((plus 0 h0).differentiableAt (by norm_num))
    ((minus 0 h0).differentiableAt (by norm_num)), Pi.sub_apply, Pi.sub_apply] at xd
  let u := deriv (fun x => f x hy) 0 - deriv (fun x => f x (-hy)) 0
  rw [add_comm (Mxxxy * hx ^ 2 / 6)]
  refine (abs_sub_le _ (u / (2 * hy)) _).trans (add_le_add yd ?_)
  rw [show (f hx hy - f (-hx) hy - f hx (-hy) + f (-hx) (-hy)) / (4 * hx * hy) =
      ((d hx - d (-hx)) / (2 * hx)) / (2 * hy) by
        simp only [d, Pi.sub_apply]
        field_simp
        ring,
    ← sub_div, abs_div, abs_of_pos (show 0 < 2 * hy by positivity),
    div_le_iff₀ (by positivity)]
  rw [show Mxxxy * hx ^ 2 / 6 * (2 * hy) = Mxxxy * (2 * hy) * hx ^ 2 / 6 by ring]
  exact xd

/-- Error allowances in the same order as the stencil. -/
noncomputable def mesh (hx hy Mxxxx Mxxxy Mxyyy Myyyy : ℝ) : Hessian ℝ :=
  ⟨Mxxxx * hx ^ 2 / 12, Mxxxy * hx ^ 2 / 6 + Mxyyy * hy ^ 2 / 6, Myyyy * hy ^ 2 / 12⟩

/-- Derive the three clean mesh errors from ordinary derivative bounds.
The spacings may differ. -/
theorem consistent (px : 0 < hx) (py : 0 < hy)
    (xx : LineBound 4 (fun x => f x 0) hx Mxxxx)
    (xy : CornerBound f hx hy Mxxxy Mxyyy)
    (yy : LineBound 4 (f 0) hy Myyyy) :
    Consistent (sample hx hy f) hx hy (curvature f 0 0) (mesh hx hy Mxxxx Mxxxy Mxyyy Myyyy) := by
  exact ⟨second_error px xx, mixed_error px py xy, second_error py yy⟩

/-- Variation of a scalar Hessian entry along the displacement from
the centre of the patch to `z`. The product norm is the maximum norm. -/
def Variation (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (K : ℝ) : Prop :=
  (∀ w ∈ segment ℝ 0 z, DifferentiableAt ℝ g w) ∧
  (∀ w ∈ segment ℝ 0 z, ‖fderiv ℝ g w‖ ≤ K)

variable {z : ℝ × ℝ} {K δ : ℝ}

private theorem drift {a : ℝ × ℝ → ℝ} (p : Variation a z K) (hz : ‖z‖ ≤ δ) :
    |a z - a 0| ≤ K * δ := by
  have hk := (norm_nonneg _).trans (p.2 0 (left_mem_segment ℝ _ _))
  have h := (convex_segment (𝕜 := ℝ) 0 z).norm_image_sub_le_of_norm_fderiv_le
    p.1 p.2 (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [Real.norm_eq_abs, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left hz hk)

/-- From an error of at most `δ` in each centre coordinate and a bound `K`
on each entry's derivative in the maximum norm, obtain the centring budget. -/
theorem centre_error (hz : ‖z‖ ≤ δ)
    (xx : Variation (fun p => (curvature f p.1 p.2).xx) z K)
    (xy : Variation (fun p => (curvature f p.1 p.2).xy) z K)
    (yy : Variation (fun p => (curvature f p.1 p.2).yy) z K) :
    Within (curvature f 0 0) (curvature f z.1 z.2) (K * δ) := by
  have a := drift xx hz
  have b := drift xy hz
  have c := drift yy hz
  simp only [Prod.fst_zero, Prod.snd_zero] at a b c
  exact ⟨a, b, c⟩

/-- A bound of `K` on each of the two directional derivatives of an entry
along the segment, in the coordinate directions. -/
def CoordinateBound (g : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (K : ℝ) : Prop :=
  ∀ w ∈ segment ℝ 0 z, DifferentiableAt ℝ g w ∧
    |fderiv ℝ g w (1, 0)| ≤ K ∧ |fderiv ℝ g w (0, 1)| ≤ K

private theorem along (D : (ℝ × ℝ) →L[ℝ] ℝ)
    (dx : |D (1, 0)| ≤ K) (dy : |D (0, 1)| ≤ K) (v : ℝ × ℝ) :
    |D v| ≤ K * (|v.1| + |v.2|) := by
  have linear : D v = D (1, 0) * v.1 + D (0, 1) * v.2 := by
    rw [mul_comm _ v.1, mul_comm _ v.2, ← smul_eq_mul, ← smul_eq_mul, ← map_smul,
      ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [linear, mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right dx (abs_nonneg _))
    (mul_le_mul_of_nonneg_right dy (abs_nonneg _))

private theorem drift_l1 {a : ℝ × ℝ → ℝ} (p : CoordinateBound a z K) :
    |a z - a 0| ≤ K * (|z.1| + |z.2|) := by
  have mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • z ∈ segment ℝ 0 z := by
    rw [segment_eq_image]
    exact ⟨t, ht, by simp⟩
  have rate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => a (u • z)) (fderiv ℝ a (t • z) z) t := by
    have line : HasDerivAt (fun u : ℝ => u • z) z t := by
      simpa only [one_smul] using (hasDerivAt_id' t).smul_const z
    exact (p _ (mem t ht)).1.hasFDerivAt.comp_hasDerivAt t line
  obtain ⟨c, hc, rate_eq⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => a (u • z))
    (fun u : ℝ => fderiv ℝ a (u • z) z) zero_lt_one
    (fun u hu => (rate u hu).continuousAt.continuousWithinAt)
    (fun u hu => rate u (Ioo_subset_Icc_self hu))
  simp only [one_smul, zero_smul, sub_zero, div_one] at rate_eq
  obtain ⟨_, dx, dy⟩ := p _ (mem c (Ioo_subset_Icc_self hc))
  rw [← rate_eq]
  exact along _ dx dy z

/-- When each coordinate derivative of each Hessian entry has magnitude
at most `K`, the cost of displacement is at most `K` times its ℓ¹ length. -/
theorem centre_error_l1
    (xx : CoordinateBound (fun p => (curvature f p.1 p.2).xx) z K)
    (xy : CoordinateBound (fun p => (curvature f p.1 p.2).xy) z K)
    (yy : CoordinateBound (fun p => (curvature f p.1 p.2).yy) z K) :
    Within (curvature f 0 0) (curvature f z.1 z.2) (K * (|z.1| + |z.2|)) := by
  have a := drift_l1 xx
  have b := drift_l1 xy
  have c := drift_l1 yy
  simp only [Prod.fst_zero, Prod.snd_zero] at a b c
  exact ⟨a, b, c⟩

/-- A density with a positive definite Hessian at its zero. The quartic
correction to `x² + y²` attains the predicted pure mesh error exactly. -/
theorem quartic (px : 0 < hx) (py : 0 < hy) :
    let p := fun x y : ℝ => x ^ 4 + x ^ 2 + y ^ 2
    Consistent (sample hx hy p) hx hy (curvature p 0 0) (mesh hx hy 24 0 0 0) ∧
    curvature p 0 0 = ⟨2, 0, 2⟩ ∧
    |(curvature p 0 0).xx - (stencil hx hy (sample hx hy p)).xx| =
      (mesh hx hy 24 0 0 0).xx := by
  intro p
  have dxs (n : ℕ) (x y : ℝ) :
      iteratedDeriv n (fun u => p u y) x =
        (↑(Nat.descFactorial 4 n) * x ^ (4-n) + ↑(Nat.descFactorial 2 n) * x ^ (2-n)) +
          if n = 0 then y ^ 2 else 0 := by
    unfold p
    rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_const, iteratedDeriv_pow, iteratedDeriv_pow]
  have dx : (fun y => deriv (fun u => p u y) 0) = fun _ => 0 := by
    funext y
    have r := dxs 1 0 y
    norm_num [iteratedDeriv_one] at r
    exact r
  have py0 : p 0 = fun y => y ^ 2 := by funext y; simp [p]
  have hess : curvature p 0 0 = ⟨2, 0, 2⟩ := by
    unfold curvature
    rw [dxs, dx, py0, deriv_const, iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  refine ⟨consistent px py ?_ ?_ ?_, hess, ?_⟩
  · refine ⟨by unfold p; intros; fun_prop, fun x _ => ?_⟩
    rw [dxs]
    norm_num [Nat.descFactorial]
  · constructor
    · unfold p
      intros
      fun_prop
    · intro x _
      have dx3 : (fun y => iteratedDeriv 3 (fun u => p u y) x) = fun _ => 24 * x := by
        funext y
        rw [dxs]
        norm_num [Nat.descFactorial]
      rw [dx3]
      exact ⟨fun _ _ => contDiffAt_const, fun _ _ => by simp [iteratedDeriv_const]⟩
    · rw [dx]
      exact ⟨fun _ _ => contDiffAt_const, fun _ _ => by simp⟩
  · rw [py0]
    exact ⟨by intros; fun_prop, fun _ _ => by norm_num [iteratedDeriv_pow, Nat.descFactorial]⟩
  · rw [hess]
    simp only [mesh, stencil, sample, shift, p]
    rw [show 2 - (hx ^ 4 + hx ^ 2 + 0 ^ 2 - 2 * (0 ^ 4 + 0 ^ 2 + 0 ^ 2) +
      ((-hx) ^ 4 + (-hx) ^ 2 + 0 ^ 2)) / hx ^ 2 = -(2 * hx ^ 2) by field_simp; ring]
    rw [abs_neg, abs_of_nonneg (by positivity)]
    ring

end QMKitChecks.FluidCurvatureError
