import QMKitChecks.FluidLink
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vortex links across a periodic seam

`step` reduces a signed displacement using a quotient truncated towards
zero. The correction is strict at half a period, so a tie keeps the sign
of the original displacement. Reversing the two pictures negates the step.
Adding whole periods need only preserve its magnitude at a tie.

A valid reach is less than half of each period. Every accepted link then
has a unique displacement, independent of how its endpoints were wrapped.
All calculations here use exact arithmetic.
-/

namespace QMKitChecks.FluidPeriodic
open FluidLink

section
variable {R : Type*} [Field R] [LinearOrder R] [FloorRing R]

/-- Remainder with the sign of the dividend, using a positive period. -/
def remainder (d L : R) : R :=
  d - ((if d < 0 then -⌊-d / L⌋ else ⌊d / L⌋ : ℤ) : R) * L

/-- Move to a closer image only if the absolute remainder exceeds half a period. -/
def step (d L : R) : R :=
  let r := remainder d L
  if |r| > L / 2 then (if r < 0 then r + L else r - L) else r

end

variable {L d : ℝ}

/-- The signed remainder is odd, even at exact multiples of the period. -/
theorem remainder_neg (d L : ℝ) : remainder (-d) L = -remainder d L := by
  unfold remainder
  rcases lt_trichotomy d 0 with h | h | h
  · rw [ite_eq_right (not_lt.mpr (neg_nonneg.mpr h.le)), ite_eq_left h, Int.cast_neg]
    ring
  · simp [h]
  · rw [ite_eq_left (neg_neg_of_pos h), ite_eq_right h.not_gt, neg_neg, Int.cast_neg]
    ring

private theorem remainder_nonneg (hd : 0 ≤ d) (hL : 0 < L) :
    0 ≤ remainder d L ∧ remainder d L < L := by
  rw [remainder, ite_eq_right hd.not_gt]
  have f := (le_div_iff₀ hL).mp (Int.floor_le (d / L))
  have g := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (d / L))
  constructor <;> linarith

theorem remainder_lt (d : ℝ) (hL : 0 < L) : |remainder d L| < L := by
  rcases le_total 0 d with h | h
  · obtain ⟨a, b⟩ := remainder_nonneg h hL
    rwa [abs_of_nonneg a]
  · obtain ⟨a, b⟩ := remainder_nonneg (neg_nonneg.mpr h) hL
    rw [← abs_neg, ← remainder_neg, abs_of_nonneg a]
    exact b

/-- Ties do not receive the extra correction. -/
theorem tie (h : |remainder d L| = L / 2) : step d L = remainder d L := by
  simp [step, h]

/-- The half period after any number of forward wraps is positive. -/
theorem tie_pos (hL : 0 < L) (k : ℕ) : step (k * L + L / 2) L = L / 2 := by
  have floor : ⌊((k : ℝ) * L + L / 2) / L⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast, le_div_iff₀ hL, div_lt_iff₀ hL]
    constructor <;> linarith
  have h : remainder (k * L + L / 2) L = L / 2 := by
    rw [remainder, ite_eq_right (not_lt.mpr (by positivity)), floor, Int.cast_natCast]
    ring
  exact (tie (by rw [h, abs_of_pos (by positivity)])).trans h

/-- The signed step is antisymmetric even on the half-period boundary. -/
theorem step_neg (d : ℝ) (hL : 0 < L) : step (-d) L = -step d L := by
  simp only [step, remainder_neg, abs_neg]
  rcases lt_trichotomy (remainder d L) 0 with h | h | h
  · rw [ite_eq_right (not_lt.mpr (neg_nonneg.mpr h.le)), ite_eq_left h]
    split <;> ring
  · simp [h, not_lt.mpr (show 0 ≤ L / 2 by positivity)]
  · rw [ite_eq_left (neg_neg_of_pos h), ite_eq_right h.not_gt]
    split <;> ring

/-- Exactly opposite wrapping choices at a tie give opposite displacements. -/
theorem tie_neg (hL : 0 < L) (k : ℕ) : step (-(k * L + L / 2)) L = -(L / 2) := by
  rw [step_neg _ hL, tie_pos hL]

theorem step_le (d : ℝ) (hL : 0 < L) : |step d L| ≤ L / 2 := by
  have ab := abs_lt.mp (remainder_lt d hL)
  unfold step
  dsimp only
  split
  · rename_i hr
    split
    · rename_i h
      rw [abs_of_neg h] at hr
      rw [abs_le]
      constructor <;> linarith
    · rename_i h
      rw [abs_of_nonneg (not_lt.mp h)] at hr
      rw [abs_le]
      constructor <;> linarith
  · exact le_of_not_gt (by assumption)

/-- The chosen representative differs by an integer number of periods. -/
theorem image (d L : ℝ) : ∃ k : ℤ, step d L = d + k * L := by
  let q := if d < 0 then -⌊-d / L⌋ else ⌊d / L⌋
  have eq : remainder d L = d - q * L := rfl
  simp only [step, eq]
  split
  · split
    · exact ⟨1 - q, by push_cast; ring⟩
    · exact ⟨-1 - q, by push_cast; ring⟩
  · exact ⟨-q, by push_cast; ring⟩

private theorem separated (hL : 0 < L) (k : ℤ) (h : step d L ≠ d + k * L) :
    L ≤ |step d L| + |d + k * L| := by
  obtain ⟨j, hj⟩ := image d L
  have hn : j - k ≠ 0 := sub_ne_zero.mpr fun eq => h (eq ▸ hj)
  have hb : (1 : ℝ) ≤ |((j - k : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  calc
    L ≤ |((j - k : ℤ) : ℝ)| * L := le_mul_of_one_le_left hL.le hb
    _ = |step d L - (d + k * L)| := by
      rw [hj, show d + j * L - (d + k * L) = ((j - k : ℤ) : ℝ) * L by push_cast; ring,
        abs_mul, abs_of_pos hL]
    _ ≤ _ := abs_sub _ _

/-- The chosen displacement minimises distance among *all* periodic images. -/
theorem shortest (d : ℝ) (hL : 0 < L) (k : ℤ) : |step d L| ≤ |d + k * L| := by
  by_cases he : step d L = d + k * L
  · exact le_of_eq (congrArg abs he)
  · linarith [step_le d hL, separated hL k he]

/-- Whole-period shifts preserve the distance, including at ties. -/
theorem abs_shift (d : ℝ) (hL : 0 < L) (k : ℤ) :
    |step (d + k * L) L| = |step d L| := by
  obtain ⟨i, hi⟩ := image d L
  obtain ⟨j, hj⟩ := image (d + k * L) L
  apply le_antisymm
  · rw [hi, show d + i * L = d + k * L + ((i - k : ℤ) : ℝ) * L by push_cast; ring]
    exact shortest _ hL (i - k)
  · rw [hj, show d + k * L + j * L = d + ((k + j : ℤ) : ℝ) * L by push_cast; ring]
    exact shortest _ hL (k + j)

/-- Inside the open half period the signed displacement is unique. -/
theorem step_shift (hL : 0 < L) (hd : |step d L| < L / 2) (k : ℤ) :
    step (d + k * L) L = step d L := by
  obtain ⟨j, hj⟩ := image (d + k * L) L
  rw [show d + k * L + j * L = d + ((k + j : ℤ) : ℝ) * L by push_cast; ring] at hj
  by_contra ne
  have sep := separated hL (k + j) (by rwa [← hj, Ne, eq_comm])
  rw [← hj] at sep
  linarith [step_le (d + k * L) hL]

variable {lx ly x y reach : ℝ} {s t : Bool}

/-- Test the two signs and the distance along the shortest periodic route. -/
def nearby {R : Type*} [Field R] [LinearOrder R] [FloorRing R]
    (lx ly reach : R) (s t : Bool) (x y : R) : Bool :=
  candidate s t (step x lx) (step y ly) reach

/-- Testing just this one image finds precisely the candidates for which
some periodic copy lies in the closed disc of radius `reach`. -/
theorem nearby_iff (hx : 0 < lx) (hy : 0 < ly) (hr : 0 ≤ reach) :
    nearby lx ly reach s t x y ↔
    s = t ∧ ∃ k l : ℤ, √((x + k * lx) ^ 2 + (y + l * ly) ^ 2) ≤ reach := by
  rw [nearby, candidate_iff hr]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · obtain ⟨k, e⟩ := image x lx
    obtain ⟨l, f⟩ := image y ly
    exact ⟨k, l, by rwa [← e, ← f]⟩
  · rintro ⟨k, l, h⟩
    exact (Real.sqrt_le_sqrt (add_le_add (sq_le_sq.mpr (shortest x hx k))
      (sq_le_sq.mpr (shortest y hy l)))).trans h

theorem nearby_shift (hx : 0 < lx) (hy : 0 < ly) (hr : 0 ≤ reach) (k l : ℤ) :
    nearby lx ly reach s t (x + k * lx) (y + l * ly) = nearby lx ly reach s t x y := by
  have xeq : step (x + k * lx) lx ^ 2 = step x lx ^ 2 := by
    rw [← sq_abs, abs_shift x hx k, sq_abs]
  have yeq : step (y + l * ly) ly ^ 2 = step y ly ^ 2 := by
    rw [← sq_abs, abs_shift y hy l, sq_abs]
  rw [Bool.eq_iff_iff, nearby, nearby, candidate_iff hr, candidate_iff hr, xeq, yeq]

/-- A short enough reach excludes every tie at either half period. -/
theorem displacement_shift (hr : 0 ≤ reach) (hx : 2 * reach < lx) (hy : 2 * reach < ly)
    (cand : nearby lx ly reach s t x y) (k l : ℤ) :
    step (x + k * lx) lx = step x lx ∧ step (y + l * ly) ly = step y ly := by
  have dist := (Real.sqrt_le_iff.mp ((candidate_iff hr).mp cand).2).2
  have inside {a b L : ℝ} (h : a ^ 2 + b ^ 2 ≤ reach ^ 2) (hl : 2 * reach < L) :
      |a| < L / 2 := by
    have bound := sq_le_sq.mp ((le_add_of_nonneg_right (sq_nonneg b)).trans h)
    rw [abs_of_nonneg hr] at bound
    linarith
  exact ⟨step_shift (by linarith) (inside dist hx) k,
    step_shift (by linarith) (inside (by rwa [add_comm]) hy) l⟩

/-- A detection consists of a position and one of two orientations. Distinct
indices may refer to detections at the same position. -/
structure Detection (R : Type*) where
  x : R
  y : R
  sign : Bool
  deriving Repr

variable {m n : ℕ}

section
variable {R : Type*} [Field R] [LinearOrder R] [FloorRing R]

/-- The two components kept with each successful match. -/
def displacement (lx ly : R) (a b : Detection R) : R × R :=
  (step (b.x - a.x) lx, step (b.y - a.y) ly)

/-- The candidate matrix supplied to `FluidLink.links`. -/
def candidates (lx ly reach : R) (a : Fin m → Detection R) (b : Fin n → Detection R)
    (i : Fin m) (j : Fin n) : Bool :=
  nearby lx ly reach (a i).sign (b j).sign ((b j).x - (a i).x) ((b j).y - (a i).y)

end

/-- Translate the picture by `u`, then pick an arbitrary periodic image of
each point. The image offsets may be unrelated between the pictures. -/
def shiftFrame {R : Type*} [Field R] (lx ly : R) (u : R × R) (a : Fin m → Detection R)
    (k : Fin m → ℤ × ℤ) (i : Fin m) : Detection R :=
  ⟨(a i).x + u.1 + (k i).1 * lx, (a i).y + u.2 + (k i).2 * ly, (a i).sign⟩

variable {a : Fin m → Detection ℝ} {b : Fin n → Detection ℝ} {i : Fin m} {j : Fin n}

private theorem shifted_sub (a b u L : ℝ) (k l : ℤ) :
    b + u + l * L - (a + u + k * L) = b - a + ((l - k : ℤ) : ℝ) * L := by
  push_cast
  ring

/-- The whole output list, including its order and the treatment of crowded
rows, survives a change of origin or a choice of different images. -/
theorem links_shift (hx : 0 < lx) (hy : 0 < ly) (hr : 0 ≤ reach)
    (u : ℝ × ℝ) (k : Fin m → ℤ × ℤ) (l : Fin n → ℤ × ℤ) :
    links (candidates lx ly reach (shiftFrame lx ly u a k) (shiftFrame lx ly u b l)) =
      links (candidates lx ly reach a b) := by
  apply congrArg links
  funext i j
  simp only [candidates, shiftFrame, shifted_sub, nearby_shift hx hy hr]

/-- For each returned pair its signed displacement is also unchanged.
The strict half-period reach limits matter here. -/
theorem linked_shift (hr : 0 ≤ reach) (hx : 2 * reach < lx) (hy : 2 * reach < ly)
    (link : (i, j) ∈ links (candidates lx ly reach a b))
    (u : ℝ × ℝ) (k : Fin m → ℤ × ℤ) (l : Fin n → ℤ × ℤ) :
    displacement lx ly (shiftFrame lx ly u a k i) (shiftFrame lx ly u b l j) =
      displacement lx ly (a i) (b j) := by
  have cand := (mem_links_iff.mp link).1
  unfold candidates at cand
  obtain ⟨x, y⟩ := displacement_shift hr hx hy cand ((l j).1 - (k i).1) ((l j).2 - (k i).2)
  simp only [displacement, shiftFrame, shifted_sub, x, y]

/-- Swapping endpoints negates both components, even in a tie. -/
theorem displacement_reverse (hx : 0 < lx) (hy : 0 < ly) (p q : Detection ℝ) :
    displacement lx ly q p = -displacement lx ly p q := by
  unfold displacement
  rw [← neg_sub q.x p.x, ← neg_sub q.y p.y, step_neg _ hx, step_neg _ hy]
  rfl

private theorem transpose (hx : 0 < lx) (hy : 0 < ly) (hr : 0 ≤ reach)
    (a : Fin m → Detection ℝ) (b : Fin n → Detection ℝ) (i : Fin m) (j : Fin n) :
    candidates lx ly reach b a j i = candidates lx ly reach a b i j := by
  unfold candidates nearby
  rw [Bool.eq_iff_iff, candidate_iff hr, candidate_iff hr,
    ← neg_sub (b j).x (a i).x, ← neg_sub (b j).y (a i).y,
    step_neg _ hx, step_neg _ hy, neg_sq, neg_sq, eq_comm]

/-- Swapping the pictures reverses the matching. Its list is now in the
order of the other picture, so this is an equivalence of membership. -/
theorem links_reverse (hx : 0 < lx) (hy : 0 < ly) (hr : 0 ≤ reach) :
    (j, i) ∈ links (candidates lx ly reach b a) ↔ (i, j) ∈ links (candidates lx ly reach a b) := by
  simp only [mem_links_iff, transpose hx hy hr a b]
  exact and_congr_right fun _ => and_comm

end QMKitChecks.FluidPeriodic
