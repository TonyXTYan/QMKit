import QMKitChecks.FluidInclusion

/-!
# Two frames and a moving square

At either end of a time interval we know four complex readings in the
same cell. This conservative test requires the two fitted slope matrices
to agree. Levels and hence the estimated centres can move. The square
follows the straight line between the two clipped estimates.

The budget E includes both measurement error and temporal interpolation
error at a corner. Lx and Ly control the spatial Taylor remainder, in
cell coordinates. The mixed corner difference measures the part lost by
fitting a plane. Each component is treated separately.

The decision can be replayed on rational inputs. Failure includes a change
of fitted slopes, even if the field still has a continuous path of zeros.
-/

namespace QMKitChecks.FluidInterval
open FluidCentre
open FluidInclusion (realCorners)

section
variable {R : Type*} [Field R] [LinearOrder R]

def mixed (d : Corners R) := d.sw - d.se + d.ne - d.nw

def budget (a b c d : Corners R) (E Lx Ly : R) :=
  E + (Lx+Ly)/8 + max (max |mixed a| |mixed c|) (max |mixed b| |mixed d|) / 4

def rateError (E Lx Ly : R) := 4*E + Lx + Ly

def parallelFit (a c : Corners R) : Prop :=
  (fit a).east = (fit c).east ∧ (fit a).north = (fit c).north

instance (a c : Corners R) : Decidable (parallelFit a c) := by
  unfold parallelFit
  infer_instance

/-- Readings are real and imaginary components at the first time,
then real and imaginary components at the second time. -/
def accept (a b c d : Corners R) (E Lx Ly r : R) : Bool :=
  let η := budget a b c d E Lx Ly
  let κ := rateError E Lx Ly
  decide (0 ≤ E ∧ 0 ≤ Lx ∧ 0 ≤ Ly ∧ parallelFit a c ∧ parallelFit b d) &&
    FluidInclusion.accept a b η κ r && FluidInclusion.accept c d η κ r

theorem accept_iff {a b c d : Corners R} {E Lx Ly r : R} :
    accept a b c d E Lx Ly r ↔
      0 ≤ E ∧ 0 ≤ Lx ∧ 0 ≤ Ly ∧ parallelFit a c ∧ parallelFit b d ∧
      FluidInclusion.accept a b (budget a b c d E Lx Ly) (rateError E Lx Ly) r ∧
      FluidInclusion.accept c d (budget a b c d E Lx Ly) (rateError E Lx Ly) r := by
  simp [accept, and_assoc]

end

private theorem parallel_cast (a c : Corners ℚ) :
    parallelFit (realCorners a) (realCorners c) ↔ parallelFit a c := by
  simp only [parallelFit, fit, realCorners]
  norm_cast

/-- No rounding is needed to check the two frames. -/
theorem accept_rat (a b c d : Corners ℚ) (E Lx Ly r : ℚ) :
    accept (realCorners a) (realCorners b) (realCorners c) (realCorners d) E Lx Ly r =
      accept a b c d E Lx Ly r := by
  have hη : budget (realCorners a) (realCorners b) (realCorners c) (realCorners d) E Lx Ly =
      (↑(budget a b c d E Lx Ly) : ℝ) := by simp [budget, mixed, realCorners]
  have hκ : rateError (E : ℝ) Lx Ly = (↑(rateError E Lx Ly) : ℝ) := by simp [rateError]
  rw [Bool.eq_iff_iff, accept_iff, accept_iff, hη, hκ, FluidInclusion.accept_rat,
    FluidInclusion.accept_rat, parallel_cast, parallel_cast]
  norm_cast

/-- A translating fit. The first step may attain its allowance exactly. -/
theorem threshold :
    let a : Corners ℚ := sample ⟨1/8,1,0⟩
    let c : Corners ℚ := sample ⟨-1/8,1,0⟩
    let b : Corners ℚ := sample ⟨0,0,1⟩
    accept a b c b (1/1024) (1/4) 0 (1/4) = true ∧
    accept a b c b (5/64) (1/4) 0 (1/4) = true ∧
    accept a b c b (81/1024) (1/4) 0 (1/4) = false := by
  decide +kernel

end QMKitChecks.FluidInterval
