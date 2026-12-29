import QMKitChecks.FluidIntervalBounds
import QMKitChecks.FluidIntervalTime

/-!
# What acceptance guarantees across an interval

Supply the endpoint accuracy and Taylor bounds for each component. For
every time in the interval the checker gives a square in the cell, the
first step bound there and a derivative bound on the entire cell. The
latter is useful for comparing zeros in squares at different times.

The interval has unit length and the cell has unit side. Rescale the
derivative bounds when converting physical measurements. The readings
alone cannot establish the regularity hypotheses.
-/

noncomputable section
namespace QMKitChecks.FluidInterval
open FluidCentre Metric
open FluidInclusion (Point gain correction)

abbrev cell := closedBall (0 : Point) (1/2)
abbrev times := Set.Icc (0:ℝ) 1

/-- The input evidence is about the underlying field. The checker
computes the bounds on the fit from this information. -/
structure Model (F : ℝ → Point → Point) (a b c d : Corners ℝ) (ε T Lx Ly : ℝ) : Prop where
  noise : 0 ≤ ε
  temporal : 0 ≤ T
  re : Evidence (fun t x => (F t x).1) a c ε T
  im : Evidence (fun t x => (F t x).2) b d ε T
  diff : ∀ t ∈ times, ∀ x ∈ cell, DifferentiableAt ℝ (F t) x
  realTaylor : ∀ t ∈ times, ∀ x ∈ cell,
    let J := fderiv ℝ (F t) x
    Spatial (fun w => (F t w).1) x (J (1,0)).1 (J (0,1)).1 Lx Ly
  imagTaylor : ∀ t ∈ times, ∀ x ∈ cell,
    let J := fderiv ℝ (F t) x
    Spatial (fun w => (F t w).2) x (J (1,0)).2 (J (0,1)).2 Lx Ly

variable {a b c d : Corners ℝ} {t ε T Lx Ly r : ℝ} {F : ℝ → Point → Point}

theorem Model.atPoint (m : Model F a b c d ε T Lx Ly) (ht : t ∈ times)
    {x : Point} (hx : x ∈ cell) :
    LocalFit a b c d t (ε + T/8) Lx Ly x (F t x) (fderiv ℝ (F t) x) :=
  ⟨m.re.observed ht m.temporal (m.realTaylor t ht x hx),
   m.im.observed ht m.temporal (m.imagTaylor t ht x hx)⟩

def rate (a b : Corners ℝ) (E Lx Ly : ℝ) :=
  gain (fit a) (fit b) * rateError E Lx Ly

/-- All accepted squares use the same correction and contraction factor. -/
structure Bounds (F : ℝ → Point → Point) (a b c d : Corners ℝ) (q r : ℝ) : Prop where
  nonsingular : det (fit a) (fit b) ≠ 0
  radius : 0 ≤ r
  nonneg : 0 ≤ q
  strict : q < 1
  cover : ∀ t ∈ times, closedBall (centre a b c d t) r ⊆ cell
  initial : ∀ t ∈ times, ‖correction (fit a) (fit b) (F t (centre a b c d t))‖ ≤ (1-q)*r
  defect : ∀ t ∈ times, ∀ x ∈ cell,
    ‖ContinuousLinearMap.id ℝ Point - (correction (fit a) (fit b)).comp (fderiv ℝ (F t) x)‖ ≤ q

theorem Model.bounds (m : Model F a b c d ε T Lx Ly)
    (ok : accept a b c d (ε + T/8) Lx Ly r) :
    Bounds F a b c d (rate a b (ε + T/8) Lx Ly) r := by
  obtain ⟨hd,_,hk,hr,_,hs,_⟩ := FluidInclusion.accept_iff.mp (accept_iff.mp ok).2.2.2.2.2.1
  have cover (t) (ht : t ∈ times) : closedBall (centre a b c d t) r ⊆ cell := by
    intro x hx
    rw [cell, mem_closedBall, dist_zero_right]
    have hu := mem_closedBall.mp hx
    rw [dist_eq_norm] at hu
    linarith [room ok ht, norm_le_norm_sub_add x (centre a b c d t)]
  refine ⟨hd,hr,mul_nonneg (FluidInclusion.gain_nonneg _ _) hk,hs,cover,?_,?_⟩
  · intro t ht
    exact (m.atPoint ht (cover t ht (mem_closedBall_self hr))).initial ok ht
  · intro t ht x hx
    exact FluidInclusion.defect_bound hd
      ((m.atPoint ht hx).derivative ok (by simpa [cell] using hx))

/-- Even an arbitrarily small positive change in the first slope makes
this checker refuse. Here the zero remains at the origin at every time. -/
theorem moving_slope {δ : ℝ} (hδ : 0 < δ) (E Lx Ly r : ℝ) :
    let re := fun t : ℝ => sample (⟨0,1+t*δ,0⟩ : Plane ℝ)
    let im := sample (⟨0,0,1⟩ : Plane ℝ)
    accept (re 0) im (re 1) im E Lx Ly r = false ∧
      ∀ t ∈ times, ∀ p : Point,
        (value (fit (re t)) p.1 p.2, value (fit im) p.1 p.2) = (0 : Point) ↔ p = 0 := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro h
    have east := (accept_iff.mp h).2.2.2.1.1
    simp [fit_sample] at east
    linarith
  · intro t ht p
    have ne : 1 + t*δ ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg ht.1 hδ.le)).ne'
    simp [fit_sample, value, Prod.ext_iff, ne]

end QMKitChecks.FluidInterval
