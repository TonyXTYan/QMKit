import QMKitChecks.FluidIntervalCheck

/-!
# Excluding zeros from a whole cell between two frames

If all eight readings of one component clear the error margin on the
same side of zero, then the entire closed cell is free of zeros for
the full interval. The argument uses bilinear interpolation in space
and linear interpolation in time. There is no requirement on the two
fitted slope matrices.

As for the interval check, use unit cell and time coordinates. Supply
bounds valid for this cell, including mixed spatial variation. A failed
test leaves the cell unresolved.
-/

namespace QMKitChecks.FluidExclusion
open FluidCentre (Corners)
open FluidInclusion (Point realCorners)
open FluidInterval (Model mix blend times cell)
open FluidSampleBounds (bilinear)

section
variable {R : Type*}

/-- Each reading lies in the same set. -/
def inside (s : Set R) (a : Corners R) : Prop :=
  a.sw ∈ s ∧ a.se ∈ s ∧ a.ne ∈ s ∧ a.nw ∈ s

variable [Field R] [LinearOrder R]

def separated (a c : Corners R) (m : R) : Prop :=
  (inside (Set.Ioi m) a ∧ inside (Set.Ioi m) c) ∨
  (inside (Set.Iio (-m)) a ∧ inside (Set.Iio (-m)) c)

instance (a c : Corners R) (m : R) : Decidable (separated a c m) := by
  simp only [separated, inside, Set.mem_Ioi, Set.mem_Iio]
  infer_instance

/-- A strict margin on the real component or on the imaginary one.
The input `E` includes both reading and temporal interpolation errors. -/
def exclude (a b c d : Corners R) (E Lx Ly : R) : Bool :=
  let m := E + (Lx+Ly)/8
  decide (0 ≤ E ∧ 0 ≤ Lx ∧ 0 ≤ Ly ∧ (separated a c m ∨ separated b d m))

theorem exclude_iff {a b c d : Corners R} {E Lx Ly : R} :
    exclude a b c d E Lx Ly ↔
      0 ≤ E ∧ 0 ≤ Lx ∧ 0 ≤ Ly ∧
        (separated a c (E+(Lx+Ly)/8) ∨ separated b d (E+(Lx+Ly)/8)) := by
  simp [exclude]

end

theorem exclude_rat (a b c d : Corners ℚ) (E Lx Ly : ℚ) :
    exclude (realCorners a) (realCorners b) (realCorners c) (realCorners d) E Lx Ly =
      exclude a b c d E Lx Ly := by
  have m : (E : ℝ) + ((Lx : ℝ) + Ly)/8 = (↑(E+(Lx+Ly)/8) : ℝ) := by push_cast; rfl
  rw [Bool.eq_iff_iff, exclude_iff, exclude_iff, m]
  simp only [separated, inside, realCorners, Set.mem_Ioi, Set.mem_Iio]
  norm_cast

variable {a b c d : Corners ℝ} {t ε T Lx Ly : ℝ} {x : Point}

/-- Interpolation preserves membership even in an open half-line.
The weights may vanish on a cell face or at an endpoint in time. -/
theorem interpolate {s : Set ℝ} (hs : Convex ℝ s) (ha : inside s a) (hc : inside s c)
    (ht : t ∈ times) (hx : x ∈ cell) : bilinear (blend t a c) x.1 x.2 ∈ s := by
  have time {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) : mix t u v ∈ s :=
    hs hu hv (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have space {u v y : ℝ} (hy : |y| ≤ 1/2) (hu : u ∈ s) (hv : v ∈ s) :
      (1/2-y)*u + (1/2+y)*v ∈ s :=
    hs hu hv (sub_nonneg.mpr (abs_le.mp hy).2)
      (show 0 ≤ 1/2+y by linarith [(abs_le.mp hy).1]) (by ring)
  simp only [cell, Metric.mem_closedBall, dist_zero_right, Prod.norm_def,
    Real.norm_eq_abs, max_le_iff] at hx
  obtain ⟨p,q,r,w⟩ := ha
  obtain ⟨p',q',r',w'⟩ := hc
  exact space hx.2 (space hx.1 (time p p') (time q q')) (space hx.1 (time w w') (time r r'))

private theorem nonzero {z m : ℝ} (h : separated a c m) (ht : t ∈ times)
    (hx : x ∈ cell) (err : |z - bilinear (blend t a c) x.1 x.2| ≤ m) : z ≠ 0 := by
  intro eq
  rw [eq, zero_sub, abs_neg, abs_le] at err
  rcases h with ⟨p,q⟩ | ⟨p,q⟩
  · exact (not_lt.mpr err.2) (interpolate (convex_Ioi m) p q ht hx)
  · exact (not_lt.mpr err.1) (interpolate (convex_Iio (-m)) p q ht hx)

/-- The decision rules out any zero, including a zero of vanishing
Jacobian or a pair whose total winding would be zero. -/
theorem zero_free {F : ℝ → Point → Point} (m : Model F a b c d ε T Lx Ly)
    (ok : exclude a b c d (ε+T/8) Lx Ly) :
    ∀ t ∈ times, ∀ x ∈ cell, F t x ≠ 0 := by
  obtain ⟨_,lx,ly,h⟩ := exclude_iff.mp ok
  intro t ht x hx eq
  have f := m.atPoint ht hx
  have coord : |x.1| ≤ 1/2 ∧ |x.2| ≤ 1/2 := by
    simpa only [cell, Metric.mem_closedBall, dist_zero_right, Prod.norm_def,
      Real.norm_eq_abs, max_le_iff] using hx
  rcases h with h | h
  · exact nonzero h ht hx (f.re.bilinear_bound coord.1 coord.2 lx ly) (congrArg Prod.fst eq)
  · exact nonzero h ht hx (f.im.bilinear_bound coord.1 coord.2 lx ly) (congrArg Prod.snd eq)

/-- At the margin every real reading of `(x²,y)` is exactly 1/4.
The origin is still a zero at every time, with no reading error. -/
theorem equality_case :
    let F : ℝ → Point → Point := fun _ w => (w.1*w.1, w.2)
    let a : Corners ℝ := ⟨1/4,1/4,1/4,1/4⟩
    let b : Corners ℝ := ⟨-1/2,-1/2,1/2,1/2⟩
    Model F a b a b 0 0 2 0 ∧ exclude a b a b 0 2 0 = false ∧
      (0 : Point) ∈ cell ∧ ∀ t ∈ times, F t 0 = 0 := by
  intro F a b
  refine ⟨?_, ?_, by simp [cell], by simp [F]⟩
  · let X := ContinuousLinearMap.fst ℝ ℝ ℝ
    let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
    let derivative := fun w : Point =>
      let dx := X.hasFDerivAt (x := w)
      (dx.mul dx).prodMk (Y.hasFDerivAt (x := w))
    refine ⟨le_rfl, le_rfl, ?_, ?_, fun _ _ w _ => (derivative w).differentiableAt, ?_, ?_⟩
    · constructor <;> constructor
      all_goals first | intro t ht; exact ⟨0, by simp [F], by simp [F]⟩
                      | norm_num [a, F]
    · constructor <;> constructor
      all_goals first | intro t ht; exact ⟨0, by simp [F], by simp [F]⟩
                      | norm_num [b, F]
    · intro t _ x _ J w _
      have der := derivative x
      change HasFDerivAt (F t) _ x at der
      unfold J
      rw [der.fderiv]
      simp [F, X, Y, abs_le]
      constructor <;> nlinarith [sq_nonneg (w.1-x.1)]
    · intro t _ x _ J w _
      have der := derivative x
      change HasFDerivAt (F t) _ x at der
      unfold J
      rw [der.fderiv]
      simp [F, X, Y]
      exact sq_nonneg _
  · norm_num [exclude, separated, inside, a, b]

/-- A strict margin in just one component suffices, in either sign. -/
theorem threshold :
    let a : Corners ℚ := ⟨1/4,1/4,1/4,1/4⟩
    let b : Corners ℚ := ⟨-1/2,-1/2,1/2,1/2⟩
    let c : Corners ℚ := ⟨-1/4,-1/4,-1/4,-1/4⟩
    exclude a b a b 0 2 0 = false ∧
    exclude a b a b (255/1024) 0 0 = true ∧
    exclude b c b c (255/1024) 0 0 = true ∧
    exclude a b c b 0 0 0 = false := by
  decide +kernel

end QMKitChecks.FluidExclusion
