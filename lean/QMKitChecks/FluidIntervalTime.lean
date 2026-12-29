import QMKitChecks.FluidIntervalFit
import QMKitChecks.FluidSampleBounds

/-!
# From eight readings to a spatial error at any time between frames

Use a unit time interval. For a physical interval of length Δt the
second derivative bound in time carries a factor of Δt². Each corner
has two measurements. Interpolating these adds at most one eighth of
the time curvature bound to the measurement error. The spatial
hypotheses then apply to the interpolated readings at each time.
-/

namespace QMKitChecks.FluidInterval
open FluidCentre (Corners)
open FluidInclusion (Point)

/-- The endpoints of one record and their distances from a common
tangent at each time, allowing a separate measurement error at each end. -/
structure Reading (g : ℝ → ℝ) (m₀ m₁ ε T : ℝ) : Prop where
  start : |m₀ - g 0| ≤ ε
  finish : |m₁ - g 1| ≤ ε
  time : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ v : ℝ,
    |g 0 - (g t + (0-t)*v)| ≤ T*(0-t)^2/2 ∧ |g 1 - (g t + (1-t)*v)| ≤ T*(1-t)^2/2

/-- Two frames of a real component on the same centred unit square. -/
structure Evidence (g : ℝ → Point → ℝ) (a c : Corners ℝ) (ε T : ℝ) : Prop where
  sw : Reading (fun t => g t (-1/2,-1/2)) a.sw c.sw ε T
  se : Reading (fun t => g t (1/2,-1/2)) a.se c.se ε T
  ne : Reading (fun t => g t (1/2,1/2)) a.ne c.ne ε T
  nw : Reading (fun t => g t (-1/2,1/2)) a.nw c.nw ε T

/-- Spatial Taylor control from the test point to the rest of the cell.
The directional bounds must jointly cover any mixed variation. -/
def Spatial (g : Point → ℝ) (x : Point) (u v Lx Ly : ℝ) : Prop :=
  ∀ w : Point, ‖w‖ ≤ 1/2 → |g w - (g x + (w.1-x.1)*u + (w.2-x.2)*v)| ≤
    (Lx*(w.1-x.1)^2 + Ly*(w.2-x.2)^2)/2

variable {t m₀ m₁ ε T : ℝ}

/-- The temporal hypothesis follows from a bound on the ordinary second
derivative. The endpoint readings need not have independent errors. -/
theorem Reading.of_curvature {g : ℝ → ℝ}
    (start : |m₀ - g 0| ≤ ε) (finish : |m₁ - g 1| ≤ ε)
    (smooth : ∀ s ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ 2 g s)
    (curvature : ∀ s ∈ Set.Icc (0:ℝ) 1, |iteratedDeriv 2 g s| ≤ T) :
    Reading g m₀ m₁ ε T := by
  refine ⟨start, finish, ?_⟩
  intro t ht
  have estimate (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      |g s - (g t + (s-t)*deriv g t)| ≤ T*(s-t)^2/2 := by
    by_cases e : t = s
    · simp [e]
    have inside := Set.uIcc_subset_Icc ht hs
    have hc : ContDiffOn ℝ 2 g (Set.uIcc t s) :=
      fun r hr => (smooth r (inside hr)).contDiffWithinAt
    have hder := ((smooth t ht).differentiableAt (by norm_num)).derivWithin
      (uniqueDiffOn_uIcc e _ Set.left_mem_uIcc)
    obtain ⟨u,hu,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (f := g)
      e (by norm_num; exact hc)
    norm_num [Nat.factorial, smul_eq_mul, hder] at h
    rw [h, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul, abs_of_nonneg (sq_nonneg (s-t))]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (curvature u (inside (Set.uIoo_subset_uIcc_self hu)))
        (sq_nonneg _)) (by norm_num)
  exact ⟨deriv g t, estimate 0 (Set.left_mem_Icc.mpr zero_le_one),
    estimate 1 (Set.right_mem_Icc.mpr zero_le_one)⟩

theorem Reading.interpolation {g : ℝ → ℝ} (r : Reading g m₀ m₁ ε T)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hT : 0 ≤ T) :
    |mix t m₀ m₁ - g t| ≤ ε + T/8 := by
  obtain ⟨v,h₀,h₁⟩ := r.time t ht
  have noise : |mix t m₀ m₁ - mix t (g 0) (g 1)| ≤ ε := by
    convert mix_bound ht r.start r.finish using 2
    unfold mix
    ring
  have err : |mix t (g 0) (g 1) - g t| ≤ T/8 := by
    rw [show mix t (g 0) (g 1) - g t =
      (1-t)*(g 0 - (g t + (0-t)*v)) + t*(g 1 - (g t + (1-t)*v)) by unfold mix; ring]
    refine (abs_add_le _ _).trans ?_
    have left := sub_nonneg.mpr ht.2
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg left]
    linarith only [mul_le_mul_of_nonneg_left h₀ left, mul_le_mul_of_nonneg_left h₁ ht.1,
      mul_nonneg hT (sq_nonneg (t-1/2))]
  exact (abs_sub_le _ _ _).trans (add_le_add noise err)

variable {g : ℝ → Point → ℝ} {a c : Corners ℝ} {x : Point} {u v Lx Ly : ℝ}

/-- A bound on curvature along each segment supplies the spatial
hypothesis. The directional derivative at the start comes from the
same derivative that will be compared with the two fitted slopes. -/
theorem Spatial.of_segments {f : Point → ℝ} {D : Point →L[ℝ] ℝ}
    (hd : HasFDerivAt f D x)
    (smooth : ∀ w : Point, ‖w‖ ≤ 1/2 →
      ContDiffOn ℝ 2 (fun t : ℝ => f (x + t • (w-x))) (Set.Icc 0 1))
    (curvature : ∀ w : Point, ‖w‖ ≤ 1/2 → ∀ s ∈ Set.Ioo (0:ℝ) 1,
      |iteratedDeriv 2 (fun t : ℝ => f (x + t • (w-x))) s| ≤
        Lx*(w.1-x.1)^2 + Ly*(w.2-x.2)^2) :
    Spatial f x (D (1,0)) (D (0,1)) Lx Ly := by
  intro w hw
  have line : HasDerivAt (fun t : ℝ => x + t • (w-x)) (w-x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (w-x)).const_add x
  have deriv : HasDerivAt (fun t : ℝ => f (x + t • (w-x))) (D (w-x)) 0 := by
    have d : HasFDerivAt f D (x + (0:ℝ) • (w-x)) := by simpa using hd
    exact d.comp_hasDerivAt 0 line
  have row : D (w-x) = (w.1-x.1)*D (1,0) + (w.2-x.2)*D (0,1) := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [row] at deriv
  have est := FluidSampleBounds.reading_bound (x := x.1) (y := x.2) (u := w.1) (v := w.2)
    (a := D (1,0)) (b := D (0,1)) (m := f w) (E := 0) (z := f x)
    (by simp) deriv (smooth w hw) (curvature w hw) (by simp)
  simpa using est

private theorem corner_bound {w : Point} (hw : ‖w‖ ≤ 1/2)
    (r : Reading (fun s => g s w) m₀ m₁ ε T) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hT : 0 ≤ T) (h : Spatial (g t) x u v Lx Ly) :
    |mix t m₀ m₁ - (g t x + (w.1-x.1)*u + (w.2-x.2)*v)| ≤
      ε + T/8 + (Lx*(w.1-x.1)^2 + Ly*(w.2-x.2)^2)/2 :=
  (abs_sub_le _ (g t w) _).trans (add_le_add (r.interpolation ht hT) (h w hw))

/-- The same four-corner theorem applies at every intermediate time. -/
theorem Evidence.observed (e : Evidence g a c ε T)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hT : 0 ≤ T) (h : Spatial (g t) x u v Lx Ly) :
    FluidSampleBounds.Observed (blend t a c) x.1 x.2 (g t x) u v (ε+T/8) Lx Ly := by
  constructor
  · exact corner_bound (w := (-1/2,-1/2)) (by norm_num [Prod.norm_def]) e.sw ht hT h
  · exact corner_bound (w := (1/2,-1/2)) (by norm_num [Prod.norm_def]) e.se ht hT h
  · exact corner_bound (w := (1/2,1/2)) (by norm_num [Prod.norm_def]) e.ne ht hT h
  · exact corner_bound (w := (-1/2,1/2)) (by norm_num [Prod.norm_def]) e.nw ht hT h

end QMKitChecks.FluidInterval
