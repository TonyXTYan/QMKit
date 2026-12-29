import QMKitChecks.FluidIntervalFit
import QMKitChecks.FluidSampleBounds

/-!
# From component errors to a uniform contraction bound

A row sum controls one component of a derivative in the maximum norm.
The two row sums apply to the same fixed matrix across the interval,
even when the two fitted levels and the true derivative vary.
-/

noncomputable section
namespace QMKitChecks.FluidInterval
open FluidCentre
open FluidInclusion (Point trial gain residualAt correction slopes)
open FluidSampleBounds (Observed)

variable {a b c d : Corners ℝ} {t E Lx Ly r : ℝ} {x z : Point} {J : Point →L[ℝ] Point}

/-- The two tangent planes at a single space-time point. -/
structure LocalFit (a b c d : Corners ℝ) (t E Lx Ly : ℝ) (x z : Point)
    (J : Point →L[ℝ] Point) : Prop where
  re : Observed (blend t a c) x.1 x.2 z.1 (J (1,0)).1 (J (0,1)).1 E Lx Ly
  im : Observed (blend t b d) x.1 x.2 z.2 (J (1,0)).2 (J (0,1)).2 E Lx Ly

private theorem row_bound (p q : ℝ) (w : Point) :
    |w.1*p + w.2*q| ≤ (|p|+|q|)*‖w‖ := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul, mul_comm |p|, mul_comm |q|]
  exact add_le_add (mul_le_mul_of_nonneg_right (by simpa using norm_fst_le w) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (by simpa using norm_snd_le w) (abs_nonneg _))

private theorem op_bound (A : Point →L[ℝ] Point) {k : ℝ}
    (h₁ : |(A (1,0)).1| + |(A (0,1)).1| ≤ k)
    (h₂ : |(A (1,0)).2| + |(A (0,1)).2| ≤ k) : ‖A‖ ≤ k := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans (by positivity) h₁)
  intro w
  have eq : A w = w.1 • A (1,0) + w.2 • A (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp [Prod.smul_mk, Prod.mk_add_mk]
  rw [eq, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le ((row_bound _ _ w).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg w)))
    ((row_bound _ _ w).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg w)))

theorem LocalFit.derivative (h : LocalFit a b c d t E Lx Ly x z J)
    (ok : accept a b c d E Lx Ly r) (hx : ‖x‖ ≤ 1/2) :
    ‖J - slopes (fit a) (fit b)‖ ≤ rateError E Lx Ly := by
  obtain ⟨_,lx,ly,ha,hb,_⟩ := accept_iff.mp ok
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hx
  apply op_bound
  · simpa [sub_apply, FluidInclusion.slopes_apply, ha.blend_eq, rateError] using
      h.re.slope_bound hx.1 hx.2 lx ly
  · simpa [sub_apply, FluidInclusion.slopes_apply, hb.blend_eq, rateError] using
      h.im.slope_bound hx.1 hx.2 lx ly

theorem LocalFit.initial (h : LocalFit a b c d t E Lx Ly (centre a b c d t) z J)
    (ok : accept a b c d E Lx Ly r) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖correction (fit a) (fit b) z‖ ≤
      (1 - gain (fit a) (fit b) * rateError E Lx Ly) * r := by
  obtain ⟨_,lx,ly,_,_,hk,_⟩ := accept_iff.mp ok
  have hr := (FluidInclusion.accept_iff.mp hk).2.2.2.1
  have hx : ‖centre a b c d t‖ ≤ 1/2 := by linarith [room ok ht]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hx
  apply first_step ok ht
  · refine (h.re.value_bound hx.1 hx.2 lx ly).trans ?_
    unfold budget
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (by norm_num)
    change |mixed (blend t a c)| ≤ _
    rw [mixed_blend]
    exact (mix_max ht _ _).trans (le_max_left _ _)
  · refine (h.im.value_bound hx.1 hx.2 lx ly).trans ?_
    unfold budget
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ (by norm_num)
    change |mixed (blend t b d)| ≤ _
    rw [mixed_blend]
    exact (mix_max ht _ _).trans (le_max_right _ _)

end QMKitChecks.FluidInterval
