import QMKitChecks.FluidIntervalJoin

/-!
# Sharing a fitted slope between two frames

The interval test needs the same fitted slopes in both frames. To allow
for a change, set each slope to its mean over the two frames. This leaves
the levels and mixed corner differences alone. The largest change in a
component is charged to the error budget at both times. No adjustment
forcing the same slopes can have a smaller worst component change.
The underlying field, its spatial derivatives and the temporal hypotheses stay the same.
-/

namespace QMKitChecks.FluidSlope
open FluidCentre
open FluidInclusion (Point realCorners)
open FluidInterval (Model Reading Evidence parallelFit mixed)

section
variable {R : Type*} [Field R]

/-- Adjust the first frame towards the second. Coordinates at the corners
are ±1/2 and each slope changes by half of the difference. -/
def pool (a c : Corners R) : Corners R :=
  let u := (fit c).east - (fit a).east
  let v := (fit c).north - (fit a).north
  ⟨a.sw + (-u-v)/4, a.se + (u-v)/4, a.ne + (u+v)/4, a.nw + (-u+v)/4⟩

theorem unchanged {a c : Corners R} (h : parallelFit a c) : pool a c = a := by
  simp [pool, h.1, h.2]

variable [LinearOrder R]

def change (a c : Corners R) : R :=
  |(fit c).east - (fit a).east| + |(fit c).north - (fit a).north|

def drift (a b c d : Corners R) : R :=
  max (change a c) (change b d) / 4

/-- Check the original error budget before adding the adjustment. -/
def accept (a b c d : Corners R) (E Lx Ly r : R) : Bool :=
  decide (0 ≤ E) && FluidInterval.accept (pool a c) (pool b d) (pool c a) (pool d b)
    (E + drift a b c d) Lx Ly r

theorem accept_iff {a b c d : Corners R} {E Lx Ly r : R} :
    accept a b c d E Lx Ly r ↔ 0 ≤ E ∧
      FluidInterval.accept (pool a c) (pool b d) (pool c a) (pool d b)
        (E + drift a b c d) Lx Ly r := by
  simp [accept]

variable [IsStrictOrderedRing R]

theorem fit_pool (a c : Corners R) :
    fit (pool a c) = ⟨(fit a).level, ((fit a).east + (fit c).east)/2,
      ((fit a).north + (fit c).north)/2⟩ := by
  simp only [fit, pool]
  congr 1 <;> ring

theorem parallel (a c : Corners R) : parallelFit (pool a c) (pool c a) := by
  simp [parallelFit, fit_pool, add_comm]

theorem mixed_pool (a c : Corners R) : mixed (pool a c) = mixed a := by
  simp only [mixed, pool]
  ring

/-- The adjustment preserves every former acceptance, at all radii. -/
theorem of_accept {a b c d : Corners R} {E Lx Ly r : R}
    (ok : FluidInterval.accept a b c d E Lx Ly r) : accept a b c d E Lx Ly r := by
  obtain ⟨he, _, _, ha, hb, _⟩ := FluidInterval.accept_iff.mp ok
  have hc : parallelFit c a := ⟨ha.1.symm, ha.2.symm⟩
  have hd : parallelFit d b := ⟨hb.1.symm, hb.2.symm⟩
  refine accept_iff.mpr ⟨he, ?_⟩
  simpa [unchanged ha, unchanged hb, unchanged hc, unchanged hd,
    drift, change, ha.1, ha.2, hb.1, hb.2] using ok

end

theorem pool_rat (a c : Corners ℚ) :
    pool (realCorners a) (realCorners c) = realCorners (pool a c) := by
  simp [pool, fit, realCorners]

theorem drift_rat (a b c d : Corners ℚ) :
    drift (realCorners a) (realCorners b) (realCorners c) (realCorners d) =
      (↑(drift a b c d) : ℝ) := by
  simp [drift, change, fit, realCorners]

theorem accept_rat (a b c d : Corners ℚ) (E Lx Ly r : ℚ) :
    accept (realCorners a) (realCorners b) (realCorners c) (realCorners d) E Lx Ly r =
      accept a b c d E Lx Ly r := by
  rw [Bool.eq_iff_iff, accept_iff, accept_iff, pool_rat, pool_rat, pool_rat, pool_rat,
    drift_rat, ← Rat.cast_add, FluidInterval.accept_rat]
  norm_cast

variable {a b c d : Corners ℝ} {ε T Lx Ly r δ : ℝ} {F : ℝ → Point → Point}

/-- All four readings of a scalar component change by at most `δ`. -/
def Near (a c : Corners ℝ) (δ : ℝ) : Prop :=
  |a.sw-c.sw| ≤ δ ∧ |a.se-c.se| ≤ δ ∧ |a.ne-c.ne| ≤ δ ∧ |a.nw-c.nw| ≤ δ

theorem pool_near (h : change a c / 4 ≤ δ) : Near (pool a c) a δ := by
  unfold Near pool
  dsimp only
  unfold change at h
  simp only [add_sub_cancel_left, abs_le]
  have hu := le_abs_self ((fit c).east - (fit a).east)
  have hv := le_abs_self ((fit c).north - (fit a).north)
  have hu' := neg_le_abs ((fit c).east - (fit a).east)
  have hv' := neg_le_abs ((fit c).north - (fit a).north)
  repeat' first | apply And.intro | linarith

private theorem change_comm (a c : Corners ℝ) : change c a = change a c := by
  rw [change, change, abs_sub_comm (fit a).east, abs_sub_comm (fit a).north]

private theorem component_iff :
    change a c / 4 ≤ δ ↔ ∃ p q, Near p a δ ∧ Near q c δ ∧ parallelFit p q := by
  constructor
  · intro h
    exact ⟨pool a c, pool c a, pool_near h, pool_near (by rwa [change_comm a c]), parallel a c⟩
  · rintro ⟨p,q,hp,hq,h⟩
    simp only [Near, abs_le] at hp hq
    simp only [parallelFit, fit] at h
    unfold change
    rcases abs_choice ((fit c).east - (fit a).east) with hx | hx <;>
      rcases abs_choice ((fit c).north - (fit a).north) with hy | hy <;>
      rw [hx, hy] <;> simp only [fit] <;> linarith only [hp,hq,h]

/-- The drift is the smallest possible maximum absolute change across
all real and imaginary readings for a common slope matrix. Competitors
may also change the fitted levels and mixed differences. -/
theorem drift_iff :
    drift a b c d ≤ δ ↔
      (∃ p q, Near p a δ ∧ Near q c δ ∧ parallelFit p q) ∧
      (∃ p q, Near p b δ ∧ Near q d δ ∧ parallelFit p q) := by
  rw [← component_iff, ← component_iff, drift, div_le_iff₀ (by norm_num), max_le_iff,
    div_le_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]

private theorem adjust {g : ℝ → ℝ} {x y u v : ℝ}
    (h : Reading g x y ε T) (p : |u-x| ≤ δ) (q : |v-y| ≤ δ) :
    Reading g u v (ε+δ) T := by
  rw [add_comm]
  exact ⟨(abs_sub_le _ x _).trans (add_le_add p h.start),
    (abs_sub_le _ y _).trans (add_le_add q h.finish), h.time⟩

private theorem evidence {g : ℝ → Point → ℝ} (h : Evidence g a c ε T)
    (bound : change a c / 4 ≤ δ) : Evidence g (pool a c) (pool c a) (ε+δ) T := by
  obtain ⟨p,q,r,s⟩ := pool_near bound
  obtain ⟨p',q',r',s'⟩ := pool_near (a := c) (c := a) (δ := δ) (by rwa [change_comm a c])
  exact ⟨adjust h.sw p p', adjust h.se q q', adjust h.ne r r', adjust h.nw s s'⟩

/-- The adjusted data still describe the original field, including at
times between the measurements. -/
theorem model (m : Model F a b c d ε T Lx Ly) :
    Model F (pool a c) (pool b d) (pool c a) (pool d b) (ε+drift a b c d) T Lx Ly := by
  have h : 0 ≤ drift a b c d := by unfold drift change; positivity
  exact ⟨add_nonneg m.noise h, m.temporal,
    evidence m.re (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)),
    evidence m.im (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)),
    m.diff, m.realTaylor, m.imagTaylor⟩

/-- Reuse all interval guarantees with the new centres and common inverse.
The temporal interpolation allowance is paid once. -/
theorem transfer (m : Model F a b c d ε T Lx Ly)
    (ok : accept a b c d (ε+T/8) Lx Ly r) :
    Model F (pool a c) (pool b d) (pool c a) (pool d b) (ε+drift a b c d) T Lx Ly ∧
    FluidInterval.accept (pool a c) (pool b d) (pool c a) (pool d b)
      (ε+drift a b c d+T/8) Lx Ly r := by
  refine ⟨model m, ?_⟩
  rw [add_right_comm ε]
  exact (accept_iff.mp ok).2

/-- The east slope changes from 7/8 to 9/8. Pooling costs 1/16,
leaving exactly 1/16 of the original corner budget at radius 1/4. -/
theorem threshold :
    let a : Corners ℚ := sample ⟨0,7/8,0⟩
    let c : Corners ℚ := sample ⟨0,9/8,0⟩
    let b : Corners ℚ := sample ⟨0,0,1⟩
    FluidInterval.accept a b c b 0 0 0 (1/4) = false ∧
    accept a b c b (1/16) 0 0 (1/4) = true ∧
    accept a b c b (65/1024) 0 0 (1/4) = false ∧
    accept a b c b (-1/32) 0 0 (1/4) = false := by
  decide +kernel

end QMKitChecks.FluidSlope
