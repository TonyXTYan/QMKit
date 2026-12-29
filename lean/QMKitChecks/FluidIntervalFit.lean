import QMKitChecks.FluidInterval

/-!
# A single correction across two frames

Interpolating the clipped estimates need not give the clipped estimate
of the interpolated data. Use the former path. With fixed slopes both
the residual at that path and each coordinate interpolate linearly.
The endpoint checks then control every intermediate square.
-/

noncomputable section
namespace QMKitChecks.FluidInterval
open FluidCentre
open FluidInclusion (Point trial gain residualAt correction)

def mix (t u v : ℝ) := (1-t)*u + t*v

def blend (t : ℝ) (a c : Corners ℝ) : Corners ℝ :=
  ⟨mix t a.sw c.sw, mix t a.se c.se, mix t a.ne c.ne, mix t a.nw c.nw⟩

def centre (a b c d : Corners ℝ) (t : ℝ) : Point :=
  (mix t (trial a b).1 (trial c d).1, mix t (trial a b).2 (trial c d).2)

variable {t u v w E Lx Ly r : ℝ} {a b c d : Corners ℝ}

theorem mix_bound (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : |u| ≤ w) (hv : |v| ≤ w) :
    |mix t u v| ≤ w := by
  have left := sub_nonneg.mpr ht.2
  unfold mix
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg left]
  linarith [mul_le_mul_of_nonneg_left hu left, mul_le_mul_of_nonneg_left hv ht.1]

theorem mix_max (ht : t ∈ Set.Icc (0:ℝ) 1) (u v : ℝ) :
    |mix t u v| ≤ max |u| |v| := mix_bound ht (le_max_left _ _) (le_max_right _ _)

theorem mixed_blend (t : ℝ) (a c : Corners ℝ) :
    mixed (blend t a c) = mix t (mixed a) (mixed c) := by
  simp only [mixed, blend, mix]
  ring

theorem fit_blend (t : ℝ) (a c : Corners ℝ) :
    fit (blend t a c) = ⟨mix t (fit a).level (fit c).level,
      mix t (fit a).east (fit c).east, mix t (fit a).north (fit c).north⟩ := by
  simp only [fit, blend, mix]
  congr 1 <;> ring

theorem parallelFit.blend_eq (ha : parallelFit a c) (t : ℝ) :
    fit (blend t a c) = ⟨mix t (fit a).level (fit c).level, (fit a).east, (fit a).north⟩ := by
  rw [fit_blend, ← ha.1, ← ha.2]
  congr 1 <;> unfold mix <;> ring

theorem parallelFit.value_mix (ha : parallelFit a c) (t x y u v : ℝ) :
    value (fit (blend t a c)) (mix t x u) (mix t y v) =
    mix t (value (fit a) x y) (value (fit c) u v) := by
  rw [ha.blend_eq]
  simp only [value, ← ha.1, ← ha.2, mix]
  ring

theorem residual_bound (ha : parallelFit a c) (hb : parallelFit b d)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    residualAt (fit (blend t a c)) (fit (blend t b d)) (centre a b c d t) ≤
      max (residualAt (fit a) (fit b) (trial a b))
          (residualAt (fit c) (fit d) (trial c d)) := by
  simp only [residualAt, centre, ha.value_mix, hb.value_mix]
  exact max_le (mix_bound ht ((le_max_left _ _).trans (le_max_left _ _))
    ((le_max_left _ _).trans (le_max_right _ _)))
    (mix_bound ht ((le_max_right _ _).trans (le_max_left _ _))
    ((le_max_right _ _).trans (le_max_right _ _)))

theorem room (ok : accept a b c d E Lx Ly r) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖centre a b c d t‖ + r ≤ 1/2 := by
  obtain ⟨_,_,_,_,_,h,k⟩ := accept_iff.mp ok
  have hu := le_sub_iff_add_le.mpr (FluidInclusion.accept_iff.mp h).2.2.2.2.1
  have hv := le_sub_iff_add_le.mpr (FluidInclusion.accept_iff.mp k).2.2.2.2.1
  apply le_sub_iff_add_le.mp
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (mix_bound ht (max_le_iff.mp hu).1 (max_le_iff.mp hv).1)
    (mix_bound ht (max_le_iff.mp hu).2 (max_le_iff.mp hv).2)

theorem first_step (ok : accept a b c d E Lx Ly r) (ht : t ∈ Set.Icc (0:ℝ) 1)
    {z : Point}
    (hz : |z.1 - value (fit (blend t a c)) (centre a b c d t).1 (centre a b c d t).2| ≤
      budget a b c d E Lx Ly)
    (hw : |z.2 - value (fit (blend t b d)) (centre a b c d t).1 (centre a b c d t).2| ≤
      budget a b c d E Lx Ly) :
    ‖correction (fit a) (fit b) z‖ ≤
      (1 - gain (fit a) (fit b) * rateError E Lx Ly) * r := by
  obtain ⟨_,_,_,ha,hb,h,k⟩ := accept_iff.mp ok
  have h₀ := (FluidInclusion.accept_iff.mp h).2.2.2.2.2.2
  have h₁ := (FluidInclusion.accept_iff.mp k).2.2.2.2.2.2
  have eq : gain (fit c) (fit d) = gain (fit a) (fit b) := by
    simp only [gain, det, ← ha.1, ← ha.2, ← hb.1, ← hb.2]
  rw [eq] at h₁
  have hk := FluidInclusion.initial_bound (c := centre a b c d t) hz hw
  have he : gain (fit (blend t a c)) (fit (blend t b d)) = gain (fit a) (fit b) := by
    rw [ha.blend_eq, hb.blend_eq]
    rfl
  have hc : correction (fit (blend t a c)) (fit (blend t b d)) = correction (fit a) (fit b) := by
    rw [ha.blend_eq, hb.blend_eq]
    rfl
  rw [he, hc] at hk
  refine hk.trans ((mul_le_mul_of_nonneg_left (add_le_add_left
    (residual_bound ha hb ht) _) (FluidInclusion.gain_nonneg _ _)).trans ?_)
  rcases max_choice (residualAt (fit a) (fit b) (trial a b))
    (residualAt (fit c) (fit d) (trial c d)) with hmax | hmax
  · rw [hmax]; exact h₀
  · rw [hmax]; exact h₁

end QMKitChecks.FluidInterval
