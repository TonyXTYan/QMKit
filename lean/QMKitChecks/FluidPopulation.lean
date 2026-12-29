import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A change of mean in a partially tracked population

Sum one coordinate and its error radii at each time. Sum the measured
displacements and paired endpoint radii along the confirmed links.
Motion contributes the sum of those displacements divided by the final
population size. The difference from the observed change measures the
effect of the remaining entries, including changes of denominator.

For the mean displacement of all possible survivors, retain both cases
where no more links are added and where the maximum number are added.
A bound on extra displacements is an input. Unmatched entries need not
have entered or left the physical system.
-/

namespace QMKitChecks.FluidPopulation

structure Summary (R : Type*) where
  change : R
  changeError : R
  motion : R
  motionError : R
  selection : R
  selectionError : R
  survivor : R
  survivorError : R
  lower : R
  upper : R
  deriving Repr, DecidableEq

variable {R : Type*} [Field R] [LinearOrder R]

/-- The first two sizes count observations. The third counts confirmed
links. The two means and the survivor mean require positive denominators. -/
def valid (s t l : ℕ) (e f err bound : R) : Bool :=
  decide (0 < l ∧ l ≤ s ∧ l ≤ t ∧ 0 ≤ e ∧ 0 ≤ f ∧
    0 ≤ err ∧ err ≤ e+f ∧ 0 ≤ bound)

/-- x,y are sums of positions and e,f are sums of radii. m and err
count only matched entries. Call valid before interpreting the output. -/
def summary (s t l : ℕ) (x y e f m err bound : R) : Summary R :=
  let k : R := (min (s-l) (t-l) : ℕ)
  let delta := y/t - x/s
  ⟨delta, e/s + f/t, m/t, err/t, delta-m/t,
    (e+f-err + |(s:R)-t| * (e/s))/t, m/l, err/l,
    min ((m-err)/l) ((m-err-k*bound)/(l+k)),
    max ((m+err)/l) ((m+err+k*bound)/(l+k))⟩

theorem valid_rat (s t l : ℕ) (e f err bound : ℚ) :
    valid s t l (e:ℝ) f err bound = valid s t l e f err bound := by
  rw [Bool.eq_iff_iff]
  simp only [valid, decide_eq_true_eq]
  norm_cast

def realSummary (p : Summary ℚ) : Summary ℝ :=
  ⟨p.change,p.changeError,p.motion,p.motionError,p.selection,p.selectionError,
    p.survivor,p.survivorError,p.lower,p.upper⟩

theorem summary_rat (s t l : ℕ) (x y e f m err bound : ℚ) :
    summary s t l (x:ℝ) y e f m err bound =
      realSummary (summary s t l x y e f m err bound) := by
  simp [realSummary, summary, Rat.cast_min, Rat.cast_max]

/-- Express the membership contribution directly through the unmatched
residual and the correction for changing population size. -/
theorem selection_eq (s t l : ℕ) (x y e f m err bound : ℝ)
    (hs : s ≠ 0) (ht : t ≠ 0) :
    (summary s t l x y e f m err bound).selection =
      ((y-x-m) + ((s:ℝ)-t)*(x/s))/t := by
  simp only [summary]
  field_simp
  ring

/-- Interval membership in a closed observation region on the left.
An uncertain boundary must not be used to fix a population count. -/
def member (x r edge : R) : Option Bool :=
  if r < 0 then none
  else if x+r ≤ edge then some true
  else if edge < x-r then some false else none

theorem member_sound [IsStrictOrderedRing R] {x r edge z : R} {b : Bool}
    (h : member x r edge = some b) (noise : |z-x| ≤ r) :
    b = decide (z ≤ edge) := by
  obtain ⟨a,c⟩ := abs_le.mp noise
  unfold member at h
  split at h
  · contradiction
  split at h
  · simp only [Option.some.injEq] at h
    rw [← h, decide_eq_true (by linarith : z ≤ edge)]
  split at h
  · simp only [Option.some.injEq] at h
    rw [← h, decide_eq_false (by linarith : ¬z ≤ edge)]
  contradiction

theorem ambiguous {x r edge : ℝ} (hr : 0 ≤ r) (h : member x r edge = none) :
    ∃ a b, |a-x| ≤ r ∧ |b-x| ≤ r ∧ a ≤ edge ∧ edge < b := by
  simp only [member, not_lt.mpr hr, ↓reduceIte] at h
  split at h
  · contradiction
  split at h
  · contradiction
  exact ⟨x-r, x+r, by rw [abs_le]; constructor <;> linarith,
    by rw [abs_le]; constructor <;> linarith, by linarith, by linarith⟩

end QMKitChecks.FluidPopulation
