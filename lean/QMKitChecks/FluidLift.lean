import QMKitChecks.FluidIntervalJoin

/-!
# Joining error squares across periodic boundaries

The endpoint is already lifted. Translate the next uniqueness square into
the same coordinates, allowing any integer number of periods on each axis.
Containment includes contact with the boundary. A uniqueness square must
be strictly narrower than either period. This test concerns geometry only,
so identifying two zeros also requires the same periodic field at the join.
-/

namespace QMKitChecks.FluidLift
open Metric

section
variable {R : Type*} [Field R] [LinearOrder R] [FloorRing R]

/-- The candidate shift rounds to the nearest integer. The tie convention
has no effect on accepted joins. -/
def nearest (x u L : R) : ℤ := ⌊(x-u)/L + 1/2⌋

/-- Compute the translation of the second square, or refuse the join. -/
def find (x y r u v h Lx Ly : R) : Option (ℤ × ℤ) :=
  let k := nearest x u Lx
  let l := nearest y v Ly
  if 2*h < Lx ∧ 2*h < Ly ∧ FluidInterval.join (x,y) r (u+k*Lx,v+l*Ly) h then
    some (k,l)
  else none

end

private theorem nearest_rat (x u L : ℚ) :
    nearest (x : ℝ) u L = nearest x u L := by
  unfold nearest
  rw [← Rat.floor_cast (α := ℝ) ((x-u)/L + 1/2)]
  push_cast
  rfl

/-- Exact rational arithmetic computes the real translation decision. -/
theorem find_rat (x y r u v h Lx Ly : ℚ) :
    find (x : ℝ) y r u v h Lx Ly = find x y r u v h Lx Ly := by
  simp only [find, nearest_rat, FluidInterval.join, decide_eq_true_eq]
  norm_cast

variable {x y r u v h Lx Ly : ℝ} {k l : ℤ}

private theorem nearest_eq (pos : 0 < Lx) (good : |x-(u+k*Lx)| < Lx/2) :
    nearest x u Lx = k := by
  rw [nearest, Int.floor_eq_iff]
  rw [abs_lt] at good
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ pos]
    linarith
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ pos]
    linarith

/-- A feasible translation necessarily equals the computed candidate. -/
theorem find_test_iff :
    find x y r u v h Lx Ly = some (k,l) ↔
      0 ≤ r ∧ 0 ≤ h ∧ 2*h < Lx ∧ 2*h < Ly ∧ max |x-(u+k*Lx)| |y-(v+l*Ly)| + r ≤ h := by
  simp only [find, FluidInterval.join, decide_eq_true_eq]
  constructor
  · split
    · rename_i ok
      simp only [Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩
      exact ⟨ok.2.2.1, ok.2.2.2.1, ok.1, ok.2.1, ok.2.2.2.2⟩
    · simp
  · rintro ⟨hr,hh,hx,hy,room⟩
    have hk : nearest x u Lx = k := nearest_eq (by linarith)
      (by linarith [le_max_left |x-(u+k*Lx)| |y-(v+l*Ly)|])
    have hl : nearest y v Ly = l := nearest_eq (by linarith)
      (by linarith [le_max_right |x-(u+k*Lx)| |y-(v+l*Ly)|])
    rw [hk,hl]
    simp [hx,hy,hr,hh,room]

/-- Sound and complete for containment under the strict half-period guards. -/
theorem find_iff :
    find x y r u v h Lx Ly = some (k,l) ↔
      0 ≤ r ∧ 0 ≤ h ∧ 2*h < Lx ∧ 2*h < Ly ∧
      closedBall (x,y) r ⊆ closedBall (u+k*Lx,v+l*Ly) h := by
  rw [find_test_iff]
  constructor
  · rintro ⟨hr,hh,hx,hy,room⟩
    exact ⟨hr,hh,hx,hy,(FluidInterval.join_iff hr hh).mp (decide_eq_true ⟨hr,hh,room⟩)⟩
  · rintro ⟨hr,hh,hx,hy,sub⟩
    have ok := (FluidInterval.join_iff hr hh).mpr sub
    simp only [FluidInterval.join, decide_eq_true_eq] at ok
    exact ⟨hr,hh,hx,hy,ok.2.2⟩

/-- No second translation can contain the same error square. -/
theorem unique {i j : ℤ} (ok : find x y r u v h Lx Ly = some (k,l))
    (sub : closedBall (x,y) r ⊆ closedBall (u+i*Lx,v+j*Ly) h) :
    k = i ∧ l = j := by
  obtain ⟨hr,hh,hx,hy,_⟩ := find_iff.mp ok
  exact Prod.mk.inj (Option.some.inj (ok.symm.trans
    (find_iff.mpr ⟨hr,hh,hx,hy,sub⟩)))

/-- Excess uncertainty or a square spanning a full period blocks acceptance. -/
theorem refuse (bad : h < r ∨ Lx ≤ 2*h ∨ Ly ≤ 2*h) :
    find x y r u v h Lx Ly = none := by
  cases ok : find x y r u v h Lx Ly with
  | none => rfl
  | some p =>
    obtain ⟨k,l⟩ := p
    obtain ⟨_,_,hx,hy,room⟩ := find_test_iff.mp ok
    have nonneg : 0 ≤ max |x-(u+k*Lx)| |y-(v+l*Ly)| :=
      (abs_nonneg _).trans (le_max_left _ _)
    rcases bad with bad | bad | bad <;> linarith

private theorem not_tie {i : ℤ} (good : |x-(u+i*Lx)| < Lx/2)
    (tie : |x-(u+k*Lx)| = Lx/2) : False := by
  have pos : 0 < Lx := by linarith [abs_nonneg (x-(u+i*Lx))]
  have ne : i ≠ k := by rintro rfl; linarith
  have sep : (1 : ℝ) ≤ |(i : ℝ)-k| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr ne)
  have small := abs_sub (x-(u+k*Lx)) (x-(u+i*Lx))
  rw [show x-(u+k*Lx)-(x-(u+i*Lx)) = ((i : ℝ)-k)*Lx by ring,
    abs_mul, abs_of_pos pos] at small
  linarith [mul_le_mul_of_nonneg_right sep pos.le]

/-- A half-period tie on either axis is refused even after many wraps. -/
theorem refuse_tie (tie : (∃ i : ℤ, |x-(u+i*Lx)| = Lx/2) ∨
    (∃ j : ℤ, |y-(v+j*Ly)| = Ly/2)) :
    find x y r u v h Lx Ly = none := by
  cases ok : find x y r u v h Lx Ly with
  | none => rfl
  | some p =>
    obtain ⟨k,l⟩ := p
    obtain ⟨hr,_,hx,hy,room⟩ := find_test_iff.mp ok
    rcases tie with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact (not_tie (i := k) (by linarith [le_max_left |x-(u+k*Lx)| |y-(v+l*Ly)|]) hi).elim
    · exact (not_tie (i := l) (by linarith [le_max_right |x-(u+k*Lx)| |y-(v+l*Ly)|]) hj).elim

/-- A separate necessary check on motion between times. `cap` is the speed
bound times elapsed time. This uses both endpoint errors and by itself
does not identify a trajectory. -/
def travel {R : Type*} [Field R] [LinearOrder R] [FloorRing R]
    (x y r u v s cap Lx Ly : R) : Option (ℤ × ℤ) :=
  if 0 ≤ r ∧ 0 ≤ s ∧ 0 ≤ cap then find x y 0 u v (r+s+cap) Lx Ly else none

theorem travel_rat (x y r u v s cap Lx Ly : ℚ) :
    travel (x : ℝ) y r u v s cap Lx Ly = travel x y r u v s cap Lx Ly := by
  unfold travel
  rw [show (0 : ℝ) = ↑(0 : ℚ) by simp,
    show (r : ℝ)+s+cap = ↑(r+s+cap) by push_cast; rfl, find_rat]
  norm_cast

variable {s cap : ℝ}

/-- A bounded displacement determines the lift whenever the combined
uncertainty and displacement are less than half of each period. -/
theorem travel_complete {a b : ℝ × ℝ}
    (start : dist a (x,y) ≤ r) (finish : dist b (u+k*Lx,v+l*Ly) ≤ s)
    (step : dist a b ≤ cap) (hx : 2*(r+s+cap) < Lx) (hy : 2*(r+s+cap) < Ly) :
    travel x y r u v s cap Lx Ly = some (k,l) := by
  have hr := dist_nonneg.trans start
  have hs := dist_nonneg.trans finish
  have hc := dist_nonneg.trans step
  simp only [travel, hr, hs, hc, and_self, ↓reduceIte]
  refine find_test_iff.mpr ⟨le_rfl, by positivity, hx, hy, ?_⟩
  have d : dist (x,y) (u+k*Lx,v+l*Ly) ≤ r+s+cap := by
    rw [dist_comm] at start
    linarith [dist_triangle (x,y) a b, dist_triangle (x,y) b (u+k*Lx,v+l*Ly)]
  simpa [dist_eq_norm, Prod.norm_def] using d

/-- Rounding the midpoint displacement minimises its absolute value
over all integer translates, including either choice at a tie. -/
theorem nearest_min (x u : ℝ) (pos : 0 < Lx) (k : ℤ) :
    |x-(u+nearest x u Lx*Lx)| ≤ |x-(u+k*Lx)| := by
  by_cases close : |x-(u+k*Lx)| < Lx/2
  · rw [nearest_eq pos close]
  apply le_trans _ (not_lt.mp close)
  have bounds := Int.floor_eq_iff.mp (show ⌊(x-u)/Lx + 1/2⌋ = nearest x u Lx from rfl)
  rw [← sub_le_iff_le_add, le_div_iff₀ pos, ← lt_sub_iff_add_lt, div_lt_iff₀ pos] at bounds
  rw [abs_le]
  constructor <;> linarith

/-- Strict separation of swept intervals on one axis after translating
the second pair of endpoints by `d`. Touching intervals remain ambiguous. -/
def apart {R : Type*} [Field R] [LinearOrder R] (x y r u v s d : R) : Bool :=
  decide (max x y + r < min (u+d) (v+d) - s ∨ max (u+d) (v+d) + s < min x y - r)

/-- Compare just the translate whose midpoint is nearest. -/
def separate {R : Type*} [Field R] [LinearOrder R] [FloorRing R]
    (x y r u v s L : R) : Bool :=
  apart x y r u v s (nearest ((x+y)/2) ((u+v)/2) L * L)

theorem separate_rat (x y r u v s L : ℚ) :
    separate (x : ℝ) y r u v s L = separate x y r u v s L := by
  rw [Bool.eq_iff_iff]
  simp only [separate, apart, decide_eq_true_eq]
  rw [show ((x : ℝ)+y)/2 = ↑((x+y)/2) by push_cast; rfl,
    show ((u : ℝ)+v)/2 = ↑((u+v)/2) by push_cast; rfl, nearest_rat]
  norm_cast

private theorem apart_iff (d : ℝ) :
    apart x y r u v s d ↔
      (max x y - min x y)/2 + r + ((max u v - min u v)/2 + s) <
        |(x+y)/2 - ((u+v)/2 + d)| := by
  rw [apart, decide_eq_true_eq, min_add_add_right, max_add_add_right, lt_abs, or_comm]
  have a := min_add_max x y
  have b := min_add_max u v
  apply or_congr <;> constructor <;> intro h <;> linarith

/-- A single strict gap proves a gap for every translate. The converse
makes the midpoint test exact for separation of these projections. -/
theorem separate_iff (pos : 0 < Lx) :
    separate x y r u v s Lx ↔ ∀ k : ℤ, apart x y r u v s (k*Lx) := by
  constructor
  · intro gap k
    rw [separate, apart_iff] at gap
    exact (apart_iff _).mpr (gap.trans_le (nearest_min _ _ pos k))
  · intro all
    exact all _

end QMKitChecks.FluidLift
