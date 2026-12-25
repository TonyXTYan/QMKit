/-
The spectra of QMKit's quantum fluid, `spectra` in `fluid.py` and `js/fluid.js`: what they hold and what they leave out. And its count of vortices.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import QMKitChecks.SmallWaves

/-!
# What the rings hold

`spectra` takes the slopes of `ψ` on the grid, splits them at each point into flow and quantum pressure, transforms these, splits the flow in each wave into its
part along the wave vector and the part across, and adds up each part over rings in the plane of the wave vectors. `kinetic` is the kinetic energy that `energy` has.

* `rings_miss` : the kinetic energy less all that the rings hold is the energy of the waves two points long, plus what lies beyond the last ring, plus what
  the slopes have at points where `ψ` is exactly 0. Nothing else is lost.
* `kept_iff` : a wave is in the rings if its `k` is less than half a ring beyond the last one.
* `along_le` : no part is negative.
* `two_in_one`, `one_for_two` : `js/fluid.js` transforms two real fields at once, as `x + iy`. It takes them apart as it should, and where it does not take them
  apart, the ring still has the sum of both.
* `bessel_zero`, `bessel_two`, `bessel_tail` : the loop of `_bessel` below `z = 14` gives `J₀` and `J₂`, defined as means over all directions, to `10^{−40}` before
  rounding. `directions` : with them the integral over the directions of `k` that `spectra_at` leaves out is right.
* `through_eq` : the count by the negative real axis in `js/fluid.js` is the same as the one by phases in Python.
* `turns_whole` : once around four points the phase makes `−1`, `0` or `1` whole turns. `turns_cancel` : over the whole grid, which is closed on itself, they add up
  to 0, so that there are as many vortices one way round as the other. `plane_zero` : a vortex is put where the plane through the four corners is 0.

From `z = 14` on `_bessel` takes Hankel's expansion, which has no proof here.
-/

namespace QMKitChecks.Rings

open Complex Finset SmallWaves
open scoped ComplexConjugate

variable {a b : ℕ}

/-! ### The transform along both axes -/

/-- `fft2` and `ifft2`. -/
noncomputable def fft2 (f : Fin a × Fin b → ℂ) : Fin a × Fin b → ℂ := fwdY (fwdX f)
noncomputable def ifft2 (f : Fin a × Fin b → ℂ) : Fin a × Fin b → ℂ := invX (invY f)

lemma fft2_ifft2 (f : Fin a × Fin b → ℂ) : fft2 (ifft2 f) = f := by rw [fft2, ifft2, fwdX_invX, fwdY_invY]

/-- **Parseval** along both axes. -/
theorem sumSq_fft2 (f : Fin a × Fin b → ℂ) : sumSq (fft2 f) = a * b * sumSq f := by
  rw [fft2, sumSq_fwdY, sumSq_fwdX]; ring

lemma fft2_eq (f : Fin a × Fin b → ℂ) (q : Fin a × Fin b) :
    fft2 f q = ∑ j, ∑ i, f (i, j) * cexp (-(2 * Real.pi * I * (i : ℕ) * (q.1 : ℕ) / a)) * cexp (-(2 * Real.pi * I * (j : ℕ) * (q.2 : ℕ) / b)) := by
  simp only [fft2, fwdY, fwdX, dft, Finset.sum_mul]

/-- The wave that runs the other way. -/
def opposite (q : Fin a × Fin b) : Fin a × Fin b := (other q.1, other q.2)

/-- For a real field the opposite wave is the conjugate one. -/
theorem fft2_opposite (f : Fin a × Fin b → ℝ) (q : Fin a × Fin b) :
    fft2 (fun q => (f q : ℂ)) (opposite q) = conj (fft2 (fun q => (f q : ℂ)) q) := by
  have h : ∀ {n : ℕ} (p j : Fin n), cexp (-(2 * Real.pi * I * (j : ℕ) * ((other p : Fin n) : ℕ) / n))
      = conj (cexp (-(2 * Real.pi * I * (j : ℕ) * (p : ℕ) / n))) := fun p j => by
    rw [exp_neg, root_other, ← exp_neg, neg_neg, ← exp_conj]
    congr 1
    simp only [map_neg, map_div₀, map_mul, conj_I, conj_ofReal, map_natCast, map_ofNat]
    ring
  simp only [fft2_eq, opposite, map_sum, map_mul, conj_ofReal, h]

/-! ### What the code adds up -/

section Spectra

variable (gx gy : Grid)

/-- The points, and the bins of the transform. -/
abbrev Points := Fin gx.n × Fin gy.n

/-- The wave number of a bin, and the one that the slope takes: 0 for the wave two points long. -/
noncomputable def wavenumber (g : Grid) (p : Fin g.n) : ℝ := freq g.n p * g.dk
noncomputable def slopeNumber (g : Grid) (p : Fin g.n) : ℝ := if (p : ℕ) = g.n / 2 then 0 else wavenumber g p

noncomputable def k2 (q : Points gx gy) : ℝ := wavenumber gx q.1 ^ 2 + wavenumber gy q.2 ^ 2

variable {gx gy}

/-- The slopes along the two axes. -/
noncomputable def slopeX (ψ : Points gx gy → ℂ) : Points gx gy → ℂ := ifft2 fun q => I * slopeNumber gx q.1 * fft2 ψ q
noncomputable def slopeY (ψ : Points gx gy → ℂ) : Points gx gy → ℂ := ifft2 fun q => I * slopeNumber gy q.2 * fft2 ψ q

/-- From a slope `d`: the flow `√n·v`, and the slope of `√n`. Both are 0 where `ψ` is. -/
noncomputable def flow (ψ d : Points gx gy → ℂ) (q : Points gx gy) : ℝ := if ψ q = 0 then 0 else (conj (ψ q) * d q).im / ‖ψ q‖
noncomputable def press (ψ d : Points gx gy → ℂ) (q : Points gx gy) : ℝ := if ψ q = 0 then 0 else (conj (ψ q) * d q).re / ‖ψ q‖

/-- `|F_x|² + |F_y|²`, and of that the part along the wave vector. -/
noncomputable def whole (x y : Points gx gy → ℝ) (q : Points gx gy) : ℝ :=
  normSq (fft2 (fun q => (x q : ℂ)) q) + normSq (fft2 (fun q => (y q : ℂ)) q)
noncomputable def along (x y : Points gx gy → ℝ) (q : Points gx gy) : ℝ :=
  normSq (wavenumber gx q.1 * fft2 (fun q => (x q : ℂ)) q + wavenumber gy q.2 * fft2 (fun q => (y q : ℂ)) q) / if 0 < k2 gx gy q then k2 gx gy q else 1

/-- The number of the ring that a wave is in, for rings `dk` wide. -/
noncomputable def ring (dk : ℝ) (q : Points gx gy) : ℕ := ⌊√(k2 gx gy q) / dk + 1 / 2⌋₊

/-- `bincount`: what a ring gets. -/
noncomputable def inRing (dk : ℝ) (part : Points gx gy → ℝ) (r : ℕ) : ℝ := ∑ q with ring dk q = r, part q

/-- The three spectra that hold kinetic energy. `w` is `ħ²/2m` times the area of a cell, over the number of points. -/
noncomputable def vortical (w dk : ℝ) (ψ : Points gx gy → ℂ) (r : ℕ) : ℝ :=
  inRing dk (fun q => whole (flow ψ (slopeX ψ)) (flow ψ (slopeY ψ)) q - along (flow ψ (slopeX ψ)) (flow ψ (slopeY ψ)) q) r * w / dk
noncomputable def soundPart (w dk : ℝ) (ψ : Points gx gy → ℂ) (r : ℕ) : ℝ := inRing dk (along (flow ψ (slopeX ψ)) (flow ψ (slopeY ψ))) r * w / dk
noncomputable def pressure (w dk : ℝ) (ψ : Points gx gy → ℂ) (r : ℕ) : ℝ := inRing dk (whole (press ψ (slopeX ψ)) (press ψ (slopeY ψ))) r * w / dk

/-- The kinetic energy in `energy`: the full `k²` for each wave. -/
noncomputable def kinetic (w : ℝ) (ψ : Points gx gy → ℂ) : ℝ := w * ∑ q, k2 gx gy q * normSq (fft2 ψ q)

/-- What a bin of a wave two points long has along one axis or both. -/
noncomputable def shortest (q : Points gx gy) : ℝ :=
  (if (q.1 : ℕ) = gx.n / 2 then wavenumber gx q.1 ^ 2 else 0) + if (q.2 : ℕ) = gy.n / 2 then wavenumber gy q.2 ^ 2 else 0

lemma slope_shortest (q : Points gx gy) : slopeNumber gx q.1 ^ 2 + slopeNumber gy q.2 ^ 2 = k2 gx gy q - shortest q := by
  unfold slopeNumber shortest k2
  split_ifs <;> ring

/-- A slope has the energy of its waves. -/
lemma sumSq_slope (s : Points gx gy → ℝ) (ψ : Points gx gy → ℂ) :
    gx.n * gy.n * sumSq (ifft2 fun q => I * s q * fft2 ψ q) = ∑ q, s q ^ 2 * normSq (fft2 ψ q) := by
  rw [← sumSq_fft2, fft2_ifft2, sumSq]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, map_mul, normSq_I, normSq_ofReal]; ring

lemma parts_add (ψ d : Points gx gy → ℂ) (q : Points gx gy) :
    flow ψ d q ^ 2 + press ψ d q ^ 2 = normSq (d q) - if ψ q = 0 then normSq (d q) else 0 := by
  unfold flow press
  by_cases h : ψ q = 0
  · simp [h]
  · simp only [h, ite_false, sub_zero]; exact Fluid.flow_and_pressure _ _ h

lemma sum_whole (x y : Points gx gy → ℝ) : ∑ q, whole x y q = gx.n * gy.n * ∑ q, (x q ^ 2 + y q ^ 2) := by
  have h : ∀ x : Points gx gy → ℝ, ∑ q, normSq (fft2 (fun q => (x q : ℂ)) q) = gx.n * gy.n * ∑ q, x q ^ 2 := fun x => by
    have := sumSq_fft2 fun q => (x q : ℂ)
    simp only [sumSq, normSq_ofReal] at this
    rw [this]; simp only [sq]
  simp only [whole, Finset.sum_add_distrib, h]; ring

/-- Nothing is negative in a ring: the part along the wave vector is at most the whole. -/
theorem along_le (x y : Points gx gy → ℝ) (q : Points gx gy) : 0 ≤ along x y q ∧ along x y q ≤ whole x y q := by
  have h0 : 0 < if 0 < k2 gx gy q then k2 gx gy q else 1 := by split_ifs with h; exacts [h, one_pos]
  refine ⟨div_nonneg (normSq_nonneg _) h0.le, ?_⟩
  by_cases h : 0 < k2 gx gy q
  · have h1 := Fluid.along_across (wavenumber gx q.1) (wavenumber gy q.2) (fft2 (fun q => (x q : ℂ)) q) (fft2 (fun q => (y q : ℂ)) q) h
    have h2 : 0 ≤ normSq (wavenumber gx q.1 * fft2 (fun q => (y q : ℂ)) q - wavenumber gy q.2 * fft2 (fun q => (x q : ℂ)) q)
        / (wavenumber gx q.1 ^ 2 + wavenumber gy q.2 ^ 2) := div_nonneg (normSq_nonneg _) (by positivity)
    rw [along, ite_eq_left h, whole]
    unfold k2
    linarith
  · have h1 : wavenumber gx q.1 = 0 ∧ wavenumber gy q.2 = 0 := by
      unfold k2 at h
      constructor <;> nlinarith [sq_nonneg (wavenumber gx q.1), sq_nonneg (wavenumber gy q.2)]
    rw [along, h1.1, h1.2]
    simp only [ofReal_zero, zero_mul, add_zero, map_zero, zero_div]
    exact add_nonneg (normSq_nonneg _) (normSq_nonneg _)

/-- All rings up to the last hold what the waves in them have. -/
lemma sum_inRing (dk : ℝ) (part : Points gx gy → ℝ) (last : ℕ) :
    ∑ r ∈ range (last + 1), inRing dk part r = ∑ q, part q - ∑ q with last < ring dk q, part q := by
  have h1 : ∑ r ∈ range (last + 1), inRing dk part r = ∑ q with ring dk q ≤ last, part q := by
    simp only [inRing, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  have h2 := Finset.sum_filter_add_sum_filter_not univ (fun q => ring dk q ≤ last) part
  simp only [not_le] at h2
  rw [h1]; linarith

/-- A wave is in one of the rings if `|k|` is less than half a ring beyond the middle of the last. -/
theorem kept_iff {dk : ℝ} (hdk : 0 < dk) (last : ℕ) (q : Points gx gy) : ring dk q ≤ last ↔ √(k2 gx gy q) < (last + 1 / 2) * dk := by
  have h1 : √(k2 gx gy q) < (last + 1 / 2) * dk ↔ √(k2 gx gy q) / dk < last + 1 / 2 := (div_lt_iff₀ hdk).symm
  rw [ring, ← Nat.lt_succ_iff, Nat.floor_lt (by positivity), h1]
  push_cast
  constructor <;> intro h <;> linarith

/-- **What the spectra leave out**: the kinetic energy less all three spectra, summed over the rings and times their width, is what the waves two points long
have, the flow and the pressure of the waves beyond the last ring, and the slopes at points where `ψ` is exactly 0. -/
theorem rings_miss {w dk : ℝ} (hdk : 0 < dk) (last : ℕ) (ψ : Points gx gy → ℂ) :
    kinetic w ψ - ∑ r ∈ range (last + 1), (vortical w dk ψ r + soundPart w dk ψ r + pressure w dk ψ r) * dk
      = w * (∑ q, shortest q * normSq (fft2 ψ q)
        + ∑ q with last < ring dk q, (whole (flow ψ (slopeX ψ)) (flow ψ (slopeY ψ)) q + whole (press ψ (slopeX ψ)) (press ψ (slopeY ψ)) q)
        + gx.n * gy.n * ∑ q with ψ q = 0, (normSq (slopeX ψ q) + normSq (slopeY ψ q))) := by
  set F := whole (flow ψ (slopeX ψ)) (flow ψ (slopeY ψ))
  set P := whole (press ψ (slopeX ψ)) (press ψ (slopeY ψ))
  have e1 : ∀ r, (vortical w dk ψ r + soundPart w dk ψ r + pressure w dk ψ r) * dk = w * inRing dk (fun q => F q + P q) r := fun r => by
    simp only [vortical, soundPart, pressure, inRing, Finset.sum_sub_distrib, Finset.sum_add_distrib, F, P]
    field_simp
    ring
  simp only [e1]
  rw [← Finset.mul_sum, sum_inRing]
  have e2 : ∑ q, (F q + P q) = gx.n * gy.n * (sumSq (slopeX ψ) + sumSq (slopeY ψ) - ∑ q with ψ q = 0, (normSq (slopeX ψ q) + normSq (slopeY ψ q))) := by
    have h : ∀ q, (flow ψ (slopeX ψ) q ^ 2 + flow ψ (slopeY ψ) q ^ 2) + (press ψ (slopeX ψ) q ^ 2 + press ψ (slopeY ψ) q ^ 2)
        = normSq (slopeX ψ q) + normSq (slopeY ψ q) - if ψ q = 0 then normSq (slopeX ψ q) + normSq (slopeY ψ q) else 0 := fun q => by
      have h1 := parts_add ψ (slopeX ψ) q
      have h2 := parts_add ψ (slopeY ψ) q
      split_ifs at h1 h2 ⊢ <;> linarith
    rw [Finset.sum_add_distrib, sum_whole, sum_whole, ← mul_add, ← Finset.sum_add_distrib]
    simp only [h, Finset.sum_sub_distrib, sumSq, Finset.sum_filter]
    rw [Finset.sum_add_distrib]
  have e3 : gx.n * gy.n * (sumSq (slopeX ψ) + sumSq (slopeY ψ)) = ∑ q, k2 gx gy q * normSq (fft2 ψ q) - ∑ q, shortest q * normSq (fft2 ψ q) := by
    rw [mul_add, slopeX, slopeY, sumSq_slope (fun q => slopeNumber gx q.1), sumSq_slope (fun q => slopeNumber gy q.2), ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    linear_combination normSq (fft2 ψ q) * slope_shortest q
  rw [e2, kinetic]
  linear_combination (-w) * e3

/-! ### Two fields in one transform -/

/-- **Two at once.** From the transform `z` of `x + iy` the code has twice the transform of `x` as `z + z°*` and twice that of `y` as `−i(z − z°*)`, with `z°` that
of
the opposite wave. -/
theorem two_in_one (x y : Fin a × Fin b → ℝ) (q : Fin a × Fin b) :
    let z := fft2 fun q => x q + y q * I
    2 * fft2 (fun q => (x q : ℂ)) q = ((z q).re + (z (opposite q)).re : ℝ) + ((z q).im - (z (opposite q)).im : ℝ) * I ∧
      2 * fft2 (fun q => (y q : ℂ)) q = ((z q).im + (z (opposite q)).im : ℝ) + ((z (opposite q)).re - (z q).re : ℝ) * I := by
  intro z
  have h : ∀ q, z q = fft2 (fun q => (x q : ℂ)) q + fft2 (fun q => (y q : ℂ)) q * I := fun q => by
    simp only [z, fft2_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h1 := h (opposite q)
  rw [fft2_opposite, fft2_opposite] at h1
  rw [h1, h q]
  set X := fft2 (fun q => (x q : ℂ)) q
  set Y := fft2 (fun q => (y q : ℂ)) q
  constructor <;> apply Complex.ext <;> simp <;> ring

private lemma other_other {n : ℕ} (p : Fin n) : other (other p) = p := by
  have hp := p.isLt
  apply Fin.ext
  simp only [other]
  rcases Nat.eq_zero_or_pos (p : ℕ) with h | h
  · rw [h]; simp
  · rw [Nat.mod_eq_of_lt (show n - (p : ℕ) < n by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- A wave and its opposite lie in the same ring. -/
lemma ring_opposite (dk : ℝ) (q : Points gx gy) : ring dk (opposite q) = ring dk q := by
  have h : ∀ (g : Grid) (p : Fin g.n), wavenumber g (other p) ^ 2 = wavenumber g p ^ 2 := fun g p => by
    rw [wavenumber, wavenumber, mul_pow, mul_pow, freq_other]
  simp only [ring, k2, opposite, h]

/-- **Where only the sum of two fields is asked for**, `|z|²` alone does, summed over a ring: that is how the code has the pressure. -/
theorem one_for_two (dk : ℝ) (x y : Points gx gy → ℝ) (r : ℕ) :
    inRing dk (fun q => normSq (fft2 (fun q => x q + y q * I) q)) r = inRing dk (whole x y) r := by
  set z := fft2 fun q : Points gx gy => (x q : ℂ) + y q * I with hz
  have hs : inRing dk (fun q => normSq (z (opposite q))) r = inRing dk (fun q => normSq (z q)) r := by
    have ho : ∀ q : Points gx gy, opposite (opposite q) = q := fun q => by simp [opposite, other_other]
    have hm : ∀ q ∈ univ.filter (fun q : Points gx gy => ring dk q = r), opposite q ∈ univ.filter fun q : Points gx gy => ring dk q = r := fun q hq => by
      rw [Finset.mem_filter] at hq ⊢; exact ⟨mem_univ _, (ring_opposite dk q).trans hq.2⟩
    exact Finset.sum_bij' (fun q _ => opposite q) (fun q _ => opposite q) hm hm (fun q _ => ho q) (fun q _ => ho q) fun q _ => rfl
  have hp : ∀ q, whole x y q = (normSq (z q) + normSq (z (opposite q))) / 2 := fun q => by
    obtain ⟨h1, h2⟩ := two_in_one x y q
    have e1 := congrArg normSq h1
    have e2 := congrArg normSq h2
    simp only [map_mul, ← hz, normSq_add_mul_I] at e1 e2
    have e4 : normSq (2 : ℂ) = 4 := by simp; norm_num
    rw [e4] at e1 e2
    rw [whole, normSq_apply (z q), normSq_apply (z (opposite q))]
    linarith
  have : inRing dk (whole x y) r = (inRing dk (fun q => normSq (z q)) r + inRing dk (fun q => normSq (z (opposite q))) r) / 2 := by
    simp only [inRing, hp, ← Finset.sum_add_distrib, Finset.sum_div]
  rw [this, hs]; ring

end Spectra

/-! ### The Bessel functions of `spectra_at` -/

section Bessel

open MeasureTheory intervalIntegral

/-- The loop of `_bessel` for the order `n`, 0 or 2: each term from the one before. The code adds up 48 of them for `z < 14`. -/
noncomputable def besselTerm (n : ℕ) (z : ℝ) : ℕ → ℝ
  | 0 => (z / 2) ^ n / n.factorial
  | j + 1 => besselTerm n z j * (-(z * z) / (4 * (j + 1) * (j + 1 + n)))

lemma besselTerm_eq (n : ℕ) (z : ℝ) (j : ℕ) : besselTerm n z j = (-1) ^ j * (z / 2) ^ (2 * j + n) / (j.factorial * (j + n).factorial) := by
  induction j with
  | zero => simp [besselTerm]
  | succ j ih =>
    have h1 : ((j + 1 + n).factorial : ℝ) = (j + 1 + n) * (j + n).factorial := by
      rw [show j + 1 + n = (j + n) + 1 by ring, Nat.factorial_succ]; push_cast; ring
    have h2 : ((j + n).factorial : ℝ) ≠ 0 := by exact_mod_cast (j + n).factorial_ne_zero
    have h3 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h4 : (j + 1 + n : ℝ) ≠ 0 := by positivity
    have h5 : (j + 1 : ℝ) ≠ 0 := by positivity
    rw [besselTerm, ih, h1, Nat.factorial_succ]
    push_cast
    rw [show 2 * (j + 1) + n = (2 * j + n) + 2 by ring, pow_add (z / 2) (2 * j + n) 2, pow_succ (-1 : ℝ) j]
    field_simp
    ring

private lemma wallis (j : ℕ) : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos θ ^ (2 * j) = 2 * Real.pi * ((2 * j).factorial / (4 ^ j * (j.factorial : ℝ) ^ 2)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, integral_cos_pow, ih]
    have h3 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, zero_div, zero_add]
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

private lemma swap_sum (z : ℝ) {w : ℝ → ℝ} (hw : Continuous w) (h1 : ∀ θ, |w θ| ≤ 1) :
    HasSum (fun j : ℕ => (-1) ^ j * z ^ (2 * j) / (2 * j).factorial * ∫ θ in (0 : ℝ)..2 * Real.pi, w θ * Real.cos θ ^ (2 * j))
      (∫ θ in (0 : ℝ)..2 * Real.pi, w θ * Real.cos (z * Real.cos θ)) := by
  have hs : Summable fun j : ℕ => |z| ^ (2 * j) / (2 * j).factorial :=
    (Real.hasSum_cosh |z|).summable
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 2 * Real.pi)
      (F := fun (j : ℕ) θ => w θ * ((-1) ^ j * (z * Real.cos θ) ^ (2 * j) / (2 * j).factorial))
    (f := fun θ => w θ * Real.cos (z * Real.cos θ)) (fun j _ => |z| ^ (2 * j) / (2 * j).factorial)
    (fun j => (by fun_prop : Continuous _).aestronglyMeasurable)
    (fun j => Filter.Eventually.of_forall fun θ _ => ?_) (Filter.Eventually.of_forall fun _ _ => hs) (by simp)
    (Filter.Eventually.of_forall fun θ _ => (Real.hasSum_cos _).mul_left _)
  · convert h using 2 with j
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext θ; rw [mul_pow]; ring
  · rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_mul]
    have h2 : (|z| * |Real.cos θ|) ^ (2 * j) ≤ |z| ^ (2 * j) :=
      pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg z) (Real.abs_cos_le_one θ)) _
    calc |w θ| * ((|z| * |Real.cos θ|) ^ (2 * j) / (2 * j).factorial) ≤ 1 * (|z| ^ (2 * j) / (2 * j).factorial) := by gcongr; exact h1 θ
      _ = _ := one_mul _

/-- The mean over all directions, times `cos nθ` and a sign: `J₀` for `n = 0`, `J₂` for `n = 2`. -/
noncomputable def besselJ (n : ℕ) (z : ℝ) : ℝ :=
  (-1) ^ (n / 2) / (2 * Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos (n * θ) * Real.cos (z * Real.cos θ)

/-- **The loop adds up the series of `J₀`**, which is the mean of `cos(z cos θ)` over all directions. -/
theorem bessel_zero (z : ℝ) : HasSum (besselTerm 0 z) (besselJ 0 z) := by
  have h := (swap_sum z continuous_const (w := fun _ => 1) (by simp)).mul_left (1 / (2 * Real.pi))
  have e : besselJ 0 z = 1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, 1 * Real.cos (z * Real.cos θ) := by simp [besselJ]
  rw [e]
  refine h.congr_fun ?_ |> id
  intro j
  have h3 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h4 : ((2 * j).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * j).factorial_ne_zero
  have h5 := Real.pi_pos.ne'
  simp only [one_mul, wallis, besselTerm_eq, add_zero, div_pow]
  rw [show (2 : ℝ) ^ (2 * j) = 4 ^ j by rw [pow_mul]; norm_num]
  field_simp

/-- **And that of `J₂`.** -/
theorem bessel_two (z : ℝ) : HasSum (besselTerm 2 z) (besselJ 2 z) := by
  have h := (swap_sum z (w := fun θ => Real.cos ((2 : ℕ) * θ)) (by fun_prop) (fun θ => Real.abs_cos_le_one _)).mul_left (-1 / (2 * Real.pi))
  have e : besselJ 2 z = -1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos ((2 : ℕ) * θ) * Real.cos (z * Real.cos θ) := by simp [besselJ]
  rw [← e] at h
  -- the first term is 0, and the others are those of the loop
  have hW : ∀ j : ℕ, ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos ((2 : ℕ) * θ) * Real.cos θ ^ (2 * j)
      = 2 * Real.pi * ((2 * j).factorial / (4 ^ j * (j.factorial : ℝ) ^ 2)) * (j / (j + 1)) := fun j => by
    have e1 : ∀ θ, Real.cos ((2 : ℕ) * θ) * Real.cos θ ^ (2 * j) = 2 * Real.cos θ ^ (2 * (j + 1)) - Real.cos θ ^ (2 * j) := fun θ => by
      push_cast; rw [Real.cos_two_mul]; ring
    simp only [e1]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, wallis, wallis, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have h3 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    push_cast
    field_simp
    ring
  simp only [hW] at h
  have h' := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_div, mul_zero, sub_zero] at h'
  refine h'.congr_fun ?_ |> id
  intro j
  have h3 : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h4 : ((2 * (j + 1)).factorial : ℝ) ≠ 0 := by exact_mod_cast (2 * (j + 1)).factorial_ne_zero
  have h5 := Real.pi_pos.ne'
  rw [besselTerm_eq, div_pow, show (2 : ℝ) ^ (2 * j + 2) = 4 ^ (j + 1) by rw [show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul]; norm_num,
    show (j + 2).factorial = (j + 2) * ((j + 1) * j.factorial) by rw [Nat.factorial_succ, Nat.factorial_succ], Nat.factorial_succ, pow_succ (-1 : ℝ) j,
    show 2 * (j + 1) = 2 * j + 2 by ring] at *
  push_cast
  field_simp
  ring

/-- **What the loop leaves out**, for `|z| ≤ 14`, is below `10^{−40}`: rounding is all that counts there. -/
theorem bessel_tail {n : ℕ} (hn : n = 0 ∨ n = 2) {z : ℝ} (hz : |z| ≤ 14) : |besselJ n z - ∑ j ∈ range 48, besselTerm n z j| ≤ 1 / 10 ^ 40 := by
  have hJ : HasSum (besselTerm n z) (besselJ n z) := by rcases hn with rfl | rfl; exacts [bessel_zero z, bessel_two z]
  have hz2 : z * z ≤ 196 := by have := abs_le.1 hz; nlinarith
  have first : |besselTerm n z 48| ≤ 1 / 10 ^ 40 / 2 := by
    have h1 : |z / 2| ^ (2 * 48 + n) ≤ 7 ^ (2 * 48 + n) := pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_div, abs_two]; linarith) _
    rw [besselTerm_eq, abs_div, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial 48 : ℝ) * ((48 + n).factorial : ℝ))]
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    rcases hn with rfl | rfl <;> norm_num [Nat.factorial]
  have step : ∀ i, |besselTerm n z (48 + i)| ≤ 1 / 10 ^ 40 / 2 * (1 / 2) ^ i := fun i => by
    induction i with
    | zero => simpa using first
    | succ i ih =>
      rw [show 48 + (i + 1) = (48 + i) + 1 by ring, besselTerm, abs_mul, pow_succ (1 / 2 : ℝ) i, ← mul_assoc (1 / 10 ^ 40 / 2 : ℝ)]
      refine mul_le_mul ih ?_ (abs_nonneg _) (by positivity)
      rw [abs_div, abs_neg, abs_of_nonneg (mul_self_nonneg z), abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      push_cast
      have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_nonneg hi hi, mul_nonneg hi hn']
  have h1 := (hasSum_nat_add_iff' 48).2 hJ
  have h2 : HasSum (fun i : ℕ => 1 / 10 ^ 40 / 2 * (1 / 2 : ℝ) ^ i) (1 / 10 ^ 40 / 2 * 2) := hasSum_geometric_two.mul_left _
  have h3 := h1.norm_le_of_bounded h2 fun i => by rw [Real.norm_eq_abs, add_comm]; exact step i
  rw [Real.norm_eq_abs] at h3
  linarith

/-- **The integral over the directions of `k` that `spectra_at` has done by hand.** For two points `(x, y)` apart with the flow `u` at one and `v` at the other, the
mean of
`(k̂·u)(k̂·v)·cos k·r` over all directions is half of `J₀(kr) u·v − J₂(kr)((x² − y²)(u₁v₁ − u₂v₂) + 2xy(u₁v₂ + u₂v₁))/r²`. -/
theorem directions (k x y u₁ u₂ v₁ v₂ : ℝ) (h : 0 < x ^ 2 + y ^ 2) :
    1 / (2 * Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, (Real.cos θ * u₁ + Real.sin θ * u₂) * (Real.cos θ * v₁ + Real.sin θ * v₂)
        * Real.cos (k * (x * Real.cos θ + y * Real.sin θ))
      = (besselJ 0 (k * √(x ^ 2 + y ^ 2)) * (u₁ * v₁ + u₂ * v₂)
        - besselJ 2 (k * √(x ^ 2 + y ^ 2)) * (((x ^ 2 - y ^ 2) * (u₁ * v₁ - u₂ * v₂) + 2 * x * y * (u₁ * v₂ + u₂ * v₁)) / (x ^ 2 + y ^ 2))) / 2 := by
  set r := √(x ^ 2 + y ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 h
  have hr2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt h.le
  obtain ⟨α, hx, hy⟩ : ∃ α, x = r * Real.cos α ∧ y = r * Real.sin α := by
    have e : ‖(⟨x, y⟩ : ℂ)‖ = r := Complex.norm_eq_sqrt_sq_add_sq _
    have h1 := norm_mul_cos_arg (⟨x, y⟩ : ℂ)
    have h2 := norm_mul_sin_arg (⟨x, y⟩ : ℂ)
    rw [e] at h1 h2
    exact ⟨_, h1.symm, h2.symm⟩
  set f : ℝ → ℝ := fun θ => (Real.cos θ * u₁ + Real.sin θ * u₂) * (Real.cos θ * v₁ + Real.sin θ * v₂) * Real.cos (k * (x * Real.cos θ + y * Real.sin θ)) with hf
  have hper : Function.Periodic f (2 * Real.pi) := fun θ => by simp only [hf, Real.cos_add_two_pi, Real.sin_add_two_pi]
  -- turn the axes so that `(x, y)` lies along the first
  have h1 : ∫ θ in (0 : ℝ)..2 * Real.pi, f θ = ∫ θ in (0 : ℝ)..2 * Real.pi, f (θ + α) := by
    have e := hper.intervalIntegral_add_eq α 0
    rw [zero_add] at e
    rw [integral_comp_add_right f α, zero_add, add_comm (2 * Real.pi) α, e]
  set A := u₁ * v₁ - u₂ * v₂
  set B := u₁ * v₂ + u₂ * v₁
  have h2 : ∀ θ, f (θ + α) = (u₁ * v₁ + u₂ * v₂) / 2 * (Real.cos ((0 : ℕ) * θ) * Real.cos (k * r * Real.cos θ))
      + (A * Real.cos (2 * α) + B * Real.sin (2 * α)) / 2 * (Real.cos ((2 : ℕ) * θ) * Real.cos (k * r * Real.cos θ))
      + (B * Real.cos (2 * α) - A * Real.sin (2 * α)) / 2 * (Real.sin (2 * θ) * Real.cos (k * r * Real.cos θ)) := fun θ => by
    have e1 : x * Real.cos (θ + α) + y * Real.sin (θ + α) = r * Real.cos θ := by
      rw [hx, hy, Real.cos_add, Real.sin_add]; linear_combination r * Real.cos θ * Real.cos_sq_add_sin_sq α
    have e2 : (Real.cos (θ + α) * u₁ + Real.sin (θ + α) * u₂) * (Real.cos (θ + α) * v₁ + Real.sin (θ + α) * v₂)
        = (u₁ * v₁ + u₂ * v₂) / 2 + A / 2 * Real.cos (2 * θ + 2 * α) + B / 2 * Real.sin (2 * θ + 2 * α) := by
      rw [show 2 * θ + 2 * α = 2 * (θ + α) by ring, Real.cos_two_mul, Real.sin_two_mul]
      simp only [A, B]; linear_combination u₂ * v₂ * Real.cos_sq_add_sin_sq (θ + α)
    simp only [hf]
    rw [e1, e2, Real.cos_add, Real.sin_add, ← mul_assoc k r]
    push_cast
    rw [zero_mul, Real.cos_zero]
    ring
  have h3 : ∫ θ in (0 : ℝ)..2 * Real.pi, Real.sin (2 * θ) * Real.cos (k * r * Real.cos θ) = 0 := by
    have e := integral_comp_sub_left (a := 0) (b := 2 * Real.pi) (fun θ => Real.sin (2 * θ) * Real.cos (k * r * Real.cos θ)) (2 * Real.pi)
    have e' : ∀ θ, Real.sin (2 * (2 * Real.pi - θ)) * Real.cos (k * r * Real.cos (2 * Real.pi - θ)) = -(Real.sin (2 * θ) * Real.cos (k * r * Real.cos θ))
        := fun θ => by
      rw [Real.cos_two_pi_sub, show 2 * (2 * Real.pi - θ) = -(2 * θ) + (2 : ℕ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_neg]; ring
    simp only [e', intervalIntegral.integral_neg, sub_self, sub_zero] at e
    linarith
  rw [h1]
  simp only [h2]
  rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h3]
  have hα : ((x ^ 2 - y ^ 2) * A + 2 * x * y * B) / (x ^ 2 + y ^ 2) = A * Real.cos (2 * α) + B * Real.sin (2 * α) := by
    rw [div_eq_iff h.ne', ← hr2, Real.cos_two_mul, Real.sin_two_mul]
    have := Real.cos_sq_add_sin_sq α
    rw [show x ^ 2 - y ^ 2 = r ^ 2 * (2 * Real.cos α ^ 2 - 1) by rw [hx, hy]; linear_combination (-r ^ 2) * this, hx, hy]; ring
  rw [hα]
  simp only [besselJ]
  ring

end Bessel

/-! ### Vortices -/

/-- A step of the phase, taken the short way round. -/
noncomputable def short (d : ℝ) : ℝ := if Real.pi < d then d - 2 * Real.pi else if d < -Real.pi then d + 2 * Real.pi else d

lemma short_neg (d : ℝ) : short (-d) = -short d := by
  have := Real.pi_pos
  unfold short
  split_ifs <;> linarith

/-- Once around four phases. -/
noncomputable def around (p₀ p₁ p₂ p₃ : ℝ) : ℝ := short (p₁ - p₀) + short (p₂ - p₁) + short (p₃ - p₂) + short (p₀ - p₃)

/-- **Once around a square of four points the phase makes `−1`, `0` or `1` whole turns**, for any four numbers, zeros included. So the test in the code, more than 1
in
size, finds exactly the squares with a turn. -/
theorem turns_whole (z : Fin 4 → ℂ) :
    ∃ s : ℤ, (s = -1 ∨ s = 0 ∨ s = 1) ∧ around (z 0).arg (z 1).arg (z 2).arg (z 3).arg = 2 * Real.pi * s := by
  have hπ := Real.pi_pos
  have h : ∀ j, -Real.pi < (z j).arg ∧ (z j).arg ≤ Real.pi := fun j => ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  -- each step is itself but for a whole number of turns, and no more than half a turn
  have step : ∀ d : ℝ, -(2 * Real.pi) < d → d < 2 * Real.pi →
      ∃ m : ℤ, short d = d + 2 * Real.pi * m ∧ -Real.pi ≤ short d ∧ short d ≤ Real.pi ∧ (short d = Real.pi → d = Real.pi) ∧ (short d = -Real.pi → d = -Real.pi) := by
    intro d h1 h2
    unfold short
    split_ifs with h3 h4
    · exact ⟨-1, by push_cast; ring, by linarith, by linarith, fun h => by linarith, fun h => by linarith⟩
    · exact ⟨1, by push_cast; ring, by linarith, by linarith, fun h => by linarith, fun h => by linarith⟩
    · exact ⟨0, by push_cast; ring, by linarith, by linarith, id, id⟩
  obtain ⟨m0, e0, l0, u0, t0, b0⟩ := step ((z 1).arg - (z 0).arg) (by linarith [(h 0).2, (h 1).1]) (by linarith [(h 0).1, (h 1).2])
  obtain ⟨m1, e1, l1, u1, t1, b1⟩ := step ((z 2).arg - (z 1).arg) (by linarith [(h 1).2, (h 2).1]) (by linarith [(h 1).1, (h 2).2])
  obtain ⟨m2, e2, l2, u2, t2, b2⟩ := step ((z 3).arg - (z 2).arg) (by linarith [(h 2).2, (h 3).1]) (by linarith [(h 2).1, (h 3).2])
  obtain ⟨m3, e3, l3, u3, t3, b3⟩ := step ((z 0).arg - (z 3).arg) (by linarith [(h 3).2, (h 0).1]) (by linarith [(h 3).1, (h 0).2])
  have hs : around (z 0).arg (z 1).arg (z 2).arg (z 3).arg = 2 * Real.pi * ((m0 + m1 + m2 + m3 : ℤ) : ℝ) := by
    rw [around, e0, e1, e2, e3]; push_cast; ring
  refine ⟨m0 + m1 + m2 + m3, ?_, hs⟩
  have hu : around (z 0).arg (z 1).arg (z 2).arg (z 3).arg < 4 * Real.pi := by
    unfold around
    by_contra hn
    push Not at hn
    have := t0 (by linarith); have := t1 (by linarith); have := t2 (by linarith); have := t3 (by linarith)
    linarith
  have hl : -(4 * Real.pi) < around (z 0).arg (z 1).arg (z 2).arg (z 3).arg := by
    unfold around
    by_contra hn
    push Not at hn
    have := b0 (by linarith); have := b1 (by linarith); have := b2 (by linarith); have := b3 (by linarith)
    linarith
  rw [hs] at hu hl
  have h1 : ((m0 + m1 + m2 + m3 : ℤ) : ℝ) < (2 : ℤ) := by push_cast at hu ⊢; nlinarith
  have h2 : ((-2 : ℤ) : ℝ) < ((m0 + m1 + m2 + m3 : ℤ) : ℝ) := by push_cast at hl ⊢; nlinarith
  have h1' := Int.cast_lt.1 h1
  have h2' := Int.cast_lt.1 h2
  omega

/-- `js/fluid.js` counts instead how often the short way from one value to the next goes through the negative real axis: upwards `−1` and downwards `1`. -/
noncomputable def through (p q : ℂ) : ℤ :=
  if (p.im < 0) ↔ (q.im < 0) then 0
  else if p.im < 0 then (if p.re * q.im - q.re * p.im < 0 then -1 else 0) else if 0 < p.re * q.im - q.re * p.im then 1 else 0

/-- **Both counts are the same**, step by step, with a value of 0 and with two that are opposite too. -/
theorem through_eq (p q : ℂ) : short (q.arg - p.arg) = q.arg - p.arg + 2 * Real.pi * through p q := by
  have hπ := Real.pi_pos
  have side : p.re * q.im - q.re * p.im = ‖p‖ * ‖q‖ * Real.sin (q.arg - p.arg) := by
    rw [Real.sin_sub]
    have h1 := norm_mul_cos_arg p; have h2 := norm_mul_sin_arg p; have h3 := norm_mul_cos_arg q; have h4 := norm_mul_sin_arg q
    rw [← h1, ← h2, ← h3, ← h4]; ring
  have low : ∀ z : ℂ, z.im < 0 → -Real.pi < z.arg ∧ z.arg < 0 ∧ 0 < ‖z‖ := fun z h =>
    ⟨neg_pi_lt_arg z, arg_neg_iff.2 h, norm_pos_iff.2 fun h0 => by simp [h0] at h⟩
  have high : ∀ z : ℂ, ¬ z.im < 0 → 0 ≤ z.arg ∧ z.arg ≤ Real.pi := fun z h => ⟨arg_nonneg_iff.2 (not_lt.1 h), arg_le_pi z⟩
  unfold through
  by_cases hp : p.im < 0 <;> by_cases hq : q.im < 0
  · obtain ⟨a1, a2, -⟩ := low p hp; obtain ⟨b1, b2, -⟩ := low q hq
    simp only [hp, hq, iff_self, ite_true]
    unfold short; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; simp
  · obtain ⟨a1, a2, a3⟩ := low p hp; obtain ⟨b1, b2⟩ := high q hq
    simp only [hp, hq, iff_false, not_true_eq_false, ite_false, ite_true]
    rw [side]
    rcases lt_trichotomy (q.arg - p.arg) Real.pi with h | h | h
    · have hs : 0 ≤ Real.sin (q.arg - p.arg) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h.le
      rw [ite_eq_right (not_lt.2 (by positivity))]
      unfold short; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; simp
    · rw [h, Real.sin_pi, mul_zero, ite_eq_right (lt_irrefl _)]
      unfold short; rw [ite_eq_right (lt_irrefl _), ite_eq_right (by linarith)]; simp
    · have hq0 : 0 < ‖q‖ := norm_pos_iff.2 fun h0 => by rw [h0, arg_zero] at h; linarith
      have hs : Real.sin (q.arg - p.arg) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (show 0 < q.arg - p.arg - Real.pi by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      rw [ite_eq_left (mul_neg_of_pos_of_neg (mul_pos a3 hq0) hs)]
      unfold short; rw [ite_eq_left h]; push_cast; ring
  · obtain ⟨a1, a2⟩ := high p hp; obtain ⟨b1, b2, b3⟩ := low q hq
    simp only [hp, hq, false_iff, not_true_eq_false, ite_false]
    rw [side]
    rcases lt_trichotomy (q.arg - p.arg) (-Real.pi) with h | h | h
    · have hp0 : 0 < ‖p‖ := norm_pos_iff.2 fun h0 => by rw [h0, arg_zero] at h; linarith
      have hs : 0 < Real.sin (q.arg - p.arg) := by
        have := Real.sin_pos_of_pos_of_lt_pi (show 0 < q.arg - p.arg + 2 * Real.pi by linarith) (by linarith)
        rwa [Real.sin_add_two_pi] at this
      rw [ite_eq_left (mul_pos (mul_pos hp0 b3) hs)]
      unfold short; rw [ite_eq_right (by linarith), ite_eq_left h]; push_cast; ring
    · rw [h, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero, ite_eq_right (lt_irrefl _)]
      unfold short; rw [ite_eq_right (by linarith), ite_eq_right (lt_irrefl _)]; simp
    · have hs : Real.sin (q.arg - p.arg) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) h.le
      rw [ite_eq_right (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs))]
      unfold short; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; simp
  · obtain ⟨a1, a2⟩ := high p hp; obtain ⟨b1, b2⟩ := high q hq
    simp only [hp, hq, iff_self, ite_true]
    unfold short; rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; simp

/-- So the four steps of `js/fluid.js` around a square add up to the number of turns. -/
theorem through_turns (z : Fin 4 → ℂ) :
    around (z 0).arg (z 1).arg (z 2).arg (z 3).arg
      = 2 * Real.pi * ((through (z 0) (z 1) + through (z 1) (z 2) + through (z 2) (z 3) + through (z 3) (z 0) : ℤ) : ℝ) := by
  rw [around, through_eq, through_eq, through_eq, through_eq]; push_cast; ring

/-- **All turns together cancel** on a grid that is closed on itself, whatever the phases are. `east` and `north` go to the next point along each axis. -/
theorem turns_cancel {ι κ : Type*} [Fintype ι] [Fintype κ] (east : ι ≃ ι) (north : κ ≃ κ) (p : ι → κ → ℝ) :
    ∑ i, ∑ j, around (p i j) (p (east i) j) (p (east i) (north j)) (p i (north j)) = 0 := by
  have e : ∀ i j, around (p i j) (p (east i) j) (p (east i) (north j)) (p i (north j))
      = (short (p (east i) j - p i j) - short (p (east i) (north j) - p i (north j)))
        + (short (p (east i) (north j) - p (east i) j) - short (p i (north j) - p i j)) := fun i j => by
    rw [around, ← neg_sub (p (east i) (north j)) (p i (north j)), ← neg_sub (p i (north j)) (p i j), short_neg, short_neg]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∀ i, ∑ j, short (p (east i) (north j) - p i (north j)) = ∑ j, short (p (east i) j - p i j) :=
    fun i => Equiv.sum_comp north fun j => short (p (east i) j - p i j)
  have h2 : ∑ i, ∑ j, short (p (east i) (north j) - p (east i) j) = ∑ i, ∑ j, short (p i (north j) - p i j) :=
    Equiv.sum_comp east fun i => ∑ j, short (p i (north j) - p i j)
  simp only [h1, h2, sub_self, add_zero]

/-- The place that the code gives a vortex, from the middle of its square, is where the plane `level + u·east + v·north` through the four corners is 0. -/
theorem plane_zero (level east north : ℂ) (h : east.re * north.im - north.re * east.im ≠ 0) :
    let det := east.re * north.im - north.re * east.im
    let u := (north.re * level.im - level.re * north.im) / det
    let v := (level.re * east.im - east.re * level.im) / det
    level + u * east + v * north = 0 ∧ ∀ u' v' : ℝ, level + u' * east + v' * north = 0 → u' = u ∧ v' = v := by
  intro det u v
  have hd : det ≠ 0 := h
  refine ⟨?_, fun u' v' h' => ?_⟩
  · apply Complex.ext <;> simp [u, v] <;> field_simp <;> simp only [det] <;> ring
  · have h1 := congrArg Complex.re h'
    have h2 := congrArg Complex.im h'
    simp at h1 h2
    constructor
    · rw [eq_div_iff hd]; simp only [det]; linear_combination north.im * h1 - north.re * h2
    · rw [eq_div_iff hd]; simp only [det]; linear_combination east.re * h2 - east.im * h1

end QMKitChecks.Rings
