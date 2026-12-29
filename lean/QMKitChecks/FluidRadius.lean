import QMKitChecks.FluidSlope

/-!
# Choosing the radius without searching

Use the larger of the two endpoint error estimates after pooling the
slopes. If any common radius passes, this one passes and is the least
such radius. The formula is total even for singular data and a rate of
one. Only the checked result has meaning.
-/

namespace QMKitChecks.FluidRadius
open FluidCentre
open FluidInclusion (trial gain residualAt realCorners)
open FluidInterval (budget rateError endpointRadius)
open FluidSlope (pool drift)

section
variable {R : Type*} [Field R] [LinearOrder R]

def radius (a b c d : Corners R) (E Lx Ly : R) : R :=
  let e := E + drift a b c d
  let p := pool a c
  let q := pool b d
  let u := pool c a
  let v := pool d b
  let η := budget p q u v e Lx Ly
  let κ := rateError e Lx Ly
  max (endpointRadius p q η κ) (endpointRadius u v η κ)

def check (a b c d : Corners R) (E Lx Ly : R) : Bool :=
  FluidSlope.accept a b c d E Lx Ly (radius a b c d E Lx Ly)
end

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a b c d : Corners R} {E Lx Ly r η κ : R}

private theorem lower (h : FluidInclusion.accept a b η κ r) :
    0 ≤ endpointRadius a b η κ ∧ endpointRadius a b η κ ≤ r := by
  obtain ⟨_,hη,_,_,_,hs,hr⟩ := FluidInclusion.accept_iff.mp h
  have pos := sub_pos.mpr hs
  unfold endpointRadius
  refine ⟨div_nonneg ?_ pos.le, (div_le_iff₀ pos).mpr ?_⟩
  · unfold gain residualAt
    positivity
  · rw [mul_comm r]
    exact hr

private theorem shrink (h : FluidInclusion.accept a b η κ r) {s : R}
    (hs : endpointRadius a b η κ ≤ s) (hr : s ≤ r) : FluidInclusion.accept a b η κ s := by
  have nn := (lower h).1.trans hs
  obtain ⟨hd,he,hk,_,hc,hq,_⟩ := FluidInclusion.accept_iff.mp h
  refine FluidInclusion.accept_iff.mpr ⟨hd,he,hk,nn,(add_le_add_right hr _).trans hc,hq,?_⟩
  rw [mul_comm _ s]
  exact (div_le_iff₀ (sub_pos.mpr hq)).mp hs

theorem least (ok : FluidSlope.accept a b c d E Lx Ly r) :
    check a b c d E Lx Ly ∧ radius a b c d E Lx Ly ≤ r := by
  obtain ⟨he,hi⟩ := FluidSlope.accept_iff.mp ok
  obtain ⟨h₀,hx,hy,ha,hb,u,v⟩ := FluidInterval.accept_iff.mp hi
  have le := max_le (lower u).2 (lower v).2
  refine ⟨FluidSlope.accept_iff.mpr ⟨he,FluidInterval.accept_iff.mpr
    ⟨h₀,hx,hy,ha,hb,?_,?_⟩⟩,le⟩
  · exact shrink u (le_max_left _ _) le
  · exact shrink v (le_max_right _ _) le

theorem check_iff : check a b c d E Lx Ly ↔ ∃ s, FluidSlope.accept a b c d E Lx Ly s :=
  ⟨fun h => ⟨_,h⟩, fun ⟨_,h⟩ => (least h).1⟩

end

theorem radius_rat (a b c d : Corners ℚ) (E Lx Ly : ℚ) :
    radius (realCorners a) (realCorners b) (realCorners c) (realCorners d) E Lx Ly =
      (↑(radius a b c d E Lx Ly) : ℝ) := by
  have h (p q u v : Corners ℚ) (e : ℚ) :
      budget (realCorners p) (realCorners q) (realCorners u) (realCorners v) e Lx Ly =
        (↑(budget p q u v e Lx Ly) : ℝ) := by simp [budget, FluidInterval.mixed, realCorners]
  have k (e : ℚ) : rateError (e : ℝ) Lx Ly = (↑(rateError e Lx Ly) : ℝ) := by simp [rateError]
  simp only [radius, FluidSlope.pool_rat, FluidSlope.drift_rat, ← Rat.cast_add,
    h, k, FluidInterval.endpointRadius_rat, Rat.cast_max]

theorem check_rat (a b c d : Corners ℚ) (E Lx Ly : ℚ) :
    check (realCorners a) (realCorners b) (realCorners c) (realCorners d) E Lx Ly =
      check a b c d E Lx Ly := by
  unfold check
  rw [radius_rat, FluidSlope.accept_rat]

end QMKitChecks.FluidRadius
