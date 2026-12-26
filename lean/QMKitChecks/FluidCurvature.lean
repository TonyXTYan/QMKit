import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Density curvature from nine samples

On a rectangular grid, take second differences on the axes and a mixed difference
on the four corners. `estimate` needs both spacings positive and a complete
neighbourhood. A short axis, a mask or a missing neighbour gives `none`.

`quadratic` gives the exact Hessian of a quadratic. `noise` bounds the change
in each entry when each sample changes by at most `η`. `sharp`
exhibits errors attaining the bounds. These estimates concern
perturbations of the data at fixed positions, before allowing for truncation,
centring or rounding.
-/

namespace QMKitChecks.FluidCurvature

/-- The three independent entries of a symmetric Hessian. -/
structure Hessian (R : Type*) where
  xx : R
  xy : R
  yy : R
  deriving Repr, DecidableEq

/-- The first coordinate indexes `x`, the second `y`. The centre is `(1,1)`. -/
abbrev Pixel := Fin 3 × Fin 3

/-- Positions requested by the two axial differences and the four corners. -/
def requests : List Pixel :=
  [(0, 1), (1, 1), (2, 1), (1, 0), (1, 2), (0, 0), (2, 0), (0, 2), (2, 2)]

/-- Tabulating once at every requested index uses nine distinct samples. -/
theorem nine : requests.length = 9 ∧ requests.Nodup ∧ ∀ i : Pixel, i ∈ requests := by
  decide

section
variable {R : Type*} [Field R]

/-- The two axial differences share the central entry. -/
def stencil (hx hy : R) (f : Pixel → R) : Hessian R :=
  ⟨(f (2, 1) - 2 * f (1, 1) + f (0, 1)) / hx ^ 2,
   (f (2, 2) - f (0, 2) - f (2, 0) + f (0, 0)) / (4 * hx * hy),
   (f (1, 2) - 2 * f (1, 1) + f (1, 0)) / hy ^ 2⟩

/-- The caller supplies the three by three patch with missing or masked sites
marked `none`. On a periodic grid require three different sites along each axis. -/
def estimate [LT R] [DecidableLT R] (nx ny : ℕ) (hx hy : R) (f : Pixel → Option R) :
    Option (Hessian R) :=
  if 3 ≤ nx ∧ 3 ≤ ny ∧ 0 < hx ∧ 0 < hy ∧ ∀ i, (f i).isSome then
    some (stencil hx hy fun i => (f i).getD 0)
  else none

theorem estimate_some [LT R] [DecidableLT R] {nx ny : ℕ} {hx hy : R}
    {f : Pixel → Option R} {H : Hessian R} :
    estimate nx ny hx hy f = some H ↔
      (3 ≤ nx ∧ 3 ≤ ny ∧ 0 < hx ∧ 0 < hy ∧ ∀ i, (f i).isSome) ∧
      stencil hx hy (fun i => (f i).getD 0) = H := by
  unfold estimate
  split <;> simp_all

theorem estimate_none [LT R] [DecidableLT R] {nx ny : ℕ} {hx hy : R} {f : Pixel → Option R} :
    estimate nx ny hx hy f = none ↔
      nx < 3 ∨ ny < 3 ∨ ¬ 0 < hx ∨ ¬ 0 < hy ∨ ∃ i, f i = none := by
  simp [estimate, imp_iff_not_or]

/-- An arbitrary constant offset to the density has no effect. -/
theorem offset (hx hy c : R) (f : Pixel → R) :
    stencil hx hy (fun i => f i + c) = stencil hx hy f := by
  unfold stencil
  congr 1 <;> ring

/-- Rescaling the samples rescales every entry in the same proportion. -/
theorem scale (hx hy k : R) (f : Pixel → R) :
    stencil hx hy (fun i => k * f i) =
      ⟨k * (stencil hx hy f).xx, k * (stencil hx hy f).xy, k * (stencil hx hy f).yy⟩ := by
  unfold stencil
  congr 1 <;> ring

/-- Coordinate relative to the central pixel. -/
def shift (h : R) : Fin 3 → R
  | 0 => -h
  | 1 => 0
  | _ => h

/-- Sample with prescribed physical spacings about the origin. -/
def sample (hx hy : R) (p : R → R → R) (i : Pixel) : R :=
  p (shift hx i.1) (shift hy i.2)

/-- On any quadratic written in coordinates relative to the centre, the
entries are the two pure second derivatives and the mixed derivative. -/
theorem quadratic [CharZero R] {hx hy : R} (hx0 : hx ≠ 0) (hy0 : hy ≠ 0)
    (a b c d e f : R) :
    stencil hx hy (sample hx hy fun x y =>
      a * x ^ 2 + b * x * y + c * y ^ 2 + d * x + e * y + f) = ⟨2 * a, b, 2 * c⟩ := by
  unfold stencil sample
  simp only [shift]
  congr 1 <;> field_simp <;> ring

end

/-- A small rational grid with unequal spacings and nonzero mixed curvature. -/
theorem test_grid :
    estimate 3 4 (2 : ℚ) 3 (fun i => some (sample 2 3
      (fun x y => x ^ 2 - x * y + 2 * y ^ 2 + 1) i)) = some ⟨2, -1, 4⟩ := by
  norm_num [estimate, stencil, sample, shift]

variable {hx hy η : ℝ} {u v : Pixel → ℝ}

private theorem diagonal {h a a' c c' b b' : ℝ} (hh : 0 < h)
    (ha : |a - a'| ≤ η) (hb : |b - b'| ≤ η) (hc : |c - c'| ≤ η) :
    |(a - 2 * b + c) / h ^ 2 - (a' - 2 * b' + c') / h ^ 2| ≤ 4 * η / h ^ 2 := by
  rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hh)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg h)
  rw [abs_le] at *
  constructor <;> linarith

/-- Each input may be in error by `η` in either direction. No independence
or smoothness is needed for this estimate. -/
theorem noise (hx0 : 0 < hx) (hy0 : 0 < hy) (h : ∀ i, |u i - v i| ≤ η) :
    |(stencil hx hy u).xx - (stencil hx hy v).xx| ≤ 4 * η / hx ^ 2 ∧
    |(stencil hx hy u).xy - (stencil hx hy v).xy| ≤ η / (hx * hy) ∧
    |(stencil hx hy u).yy - (stencil hx hy v).yy| ≤ 4 * η / hy ^ 2 := by
  refine ⟨diagonal hx0 (h _) (h _) (h _), ?_, diagonal hy0 (h _) (h _) (h _)⟩
  unfold stencil
  dsimp
  rw [← sub_div, abs_div, abs_of_pos (show 0 < 4 * hx * hy by positivity)]
  have h22 := abs_le.mp (h (2, 2))
  have h02 := abs_le.mp (h (0, 2))
  have h20 := abs_le.mp (h (2, 0))
  have h00 := abs_le.mp (h (0, 0))
  rw [show η / (hx * hy) = 4 * η / (4 * hx * hy) by field_simp]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith

/-- There is one arrangement of signs which attains all three bounds at once.
The reference patch is zero, so the entries are exactly the changes. -/
theorem sharp (hη : 0 ≤ η) (hx hy : ℝ) :
    ∃ p : Pixel → ℝ, (∀ i, |p i| ≤ η) ∧
      stencil hx hy p = ⟨4 * η / hx ^ 2, η / (hx * hy), 4 * η / hy ^ 2⟩ := by
  refine ⟨fun i => if i = (1, 1) ∨ i = (2, 0) ∨ i = (0, 2) then -η else η, ?_, ?_⟩
  · intro i
    dsimp
    split <;> simp [abs_of_nonneg hη]
  · norm_num [stencil]
    refine ⟨?_, ?_, ?_⟩ <;> ring

end QMKitChecks.FluidCurvature
