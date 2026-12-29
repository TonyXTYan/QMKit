import QMKitChecks.FluidExclusion

/-!
# Reusing four comparisons per sample

One unmasked sample can belong to several tiles and two successive
intervals. Store four bits for the two strict inequalities on each
component. The bitwise intersection of eight records is nonzero
precisely when the exclusion test passes with nonnegative bounds.
Missing samples are handled separately before using these bits.
-/
namespace QMKitChecks.FluidFlags
open FluidCentre (Corners)
open FluidExclusion (exclude separated inside)

private def pack (p q r s : Bool) : ℕ :=
  (if p then 1 else 0) ||| (if q then 2 else 0) |||
    (if r then 4 else 0) ||| (if s then 8 else 0)

private theorem intersection : ∀ p q r s u v w x,
    (pack p q r s &&& pack u v w x) = pack (p && u) (q && v) (r && w) (s && x) := by
  decide

private theorem nonempty : ∀ p q r s,
    pack p q r s ≠ 0 ↔ p ∨ q ∨ r ∨ s := by
  decide

variable {R : Type*} [Field R] [LinearOrder R]

def flags (m x y : R) : ℕ :=
  pack (decide (m < x)) (decide (x < -m)) (decide (m < y)) (decide (y < -m))

def frame (m : R) (a b : Corners R) : ℕ :=
  flags m a.sw b.sw &&& flags m a.se b.se &&&
    flags m a.ne b.ne &&& flags m a.nw b.nw

theorem skip {E Lx Ly : R} (he : 0 ≤ E) (hx : 0 ≤ Lx) (hy : 0 ≤ Ly)
    (a b c d : Corners R) :
    let m := E + (Lx+Ly)/8
    (frame m a b &&& frame m c d) ≠ 0 ↔ exclude a b c d E Lx Ly := by
  dsimp only
  simp only [frame, flags, intersection, nonempty, Bool.and_eq_true, decide_eq_true_eq,
    FluidExclusion.exclude_iff, he, hx, hy, true_and, separated, inside, Set.mem_Ioi,
    Set.mem_Iio, and_assoc, or_assoc]

end QMKitChecks.FluidFlags
