import Std

/-!
# Planar dispersion and feedback on a single mode

These are algebraic checks on the library's evaluation order, in exact arithmetic.
The projection onto an axial profile and the stationary moment equations are inputs.
-/

namespace QMKitChecks.SlabMode
open Lean.Grind
variable {K : Type} [CommRing K]

/-- The overlap is the profile factor (1 or 3/2) times the reciprocal thickness.
Scaling the thickness and the coupling together leaves the energy per atom unchanged. -/
theorem scale (density coupling profile invHeight scaleFactor invScale : K)
    (inverse : scaleFactor * invScale = 1) :
    density * (scaleFactor * coupling * (profile * (invHeight * invScale))) =
      density * (coupling * (profile * invHeight)) := by
  calc
    _ = density * (coupling * (profile * invHeight)) * (scaleFactor * invScale) := by grind
    _ = _ := by rw [inverse]; grind

/-- Squaring the frequency computed with hypot gives the Bogoliubov dispersion,
with denominators cleared. The two speeds are the sound speed and ℏ k / (2 m). -/
theorem dispersion (m mu k hbar speed recoil : K)
    (sound : m * speed ^ 2 = mu) (free : 2 * m * recoil = hbar * k) :
    (2 * m) ^ 2 * (k ^ 2 * (speed ^ 2 + recoil ^ 2)) =
      k ^ 2 * (4 * m * mu + (hbar * k) ^ 2) := by
  rw [← sound, ← free]
  grind

/-- The entries computed by filtered_moments satisfy the stationary covariance
equations with xv = xz = 0. Let s denote half the two-sided noise intensity.
The shared noise drives the velocity and filter with opposite signs. -/
theorem stationary (omega gain bandwidth s : K) :
    let xx := gain * s
    let zz := bandwidth * s
    let vz := -gain * zz
    let vv := omega * (omega * xx) - gain * vz
    vv - omega ^ 2 * xx - gain * bandwidth * xx = 0 ∧
    vz + bandwidth * xx = 0 ∧
    2 * gain * bandwidth * vz + gain ^ 2 * bandwidth ^ 2 * (2 * s) = 0 ∧
    gain * bandwidth * zz - bandwidth * vz - gain * bandwidth ^ 2 * (2 * s) = 0 ∧
    -2 * bandwidth * zz + bandwidth ^ 2 * (2 * s) = 0 := by
  dsimp only
  grind

/-- Twice the energy missed by inferring the total from displacement alone.
This difference also holds at zero noise, where the ratio is undefined. -/
theorem energy_gap (m omega gain bandwidth s : K) :
    let xx := gain * s
    let vz := -gain * (bandwidth * s)
    let spring := omega * (omega * xx)
    let vv := spring - gain * vz
    (m * spring + m * vv) - 2 * (m * spring) = m * gain * bandwidth * xx := by
  dsimp only
  grind

end QMKitChecks.SlabMode
