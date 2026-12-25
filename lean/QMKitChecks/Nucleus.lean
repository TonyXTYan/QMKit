/-
Boxes of any shape as `demos/parts/shapes.js` draws and holds them: what is inside an outline, the grid laid over it, and a box that is squeezed.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.EReal.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
/-!
# The shape of a box

* `turns_right` : the crossings that `depth` counts are how often the outline runs around the place: the angles under which its sides are seen from there add up to so many whole turns.
* `depth_far`, `depth_reached` : the size of `depth` is the distance to the nearest point of the outline.
* `within_right` : a place has `within` above 0 exactly where the layers, added and cut one after the other, leave room.
* `thin_kept` : a thinned stroke has steps no shorter than asked for, and no point of the stroke is further than that from what is left.
* `grid_holds` : the grid of `hold` has no more points than allowed, and its first and last lines lie outside of the box, where a wall does no harm.
* `along_right` : the sum over the links between the points is the energy of moving along x that the solver has.
* `squeeze_right`, `squeeze_mean` : the small matrix of `squeeze` is that of the longer or shorter box between the old states, so that no mixture of them has less energy than it says.
* `cleared`, `less_left`, `turned_same`, `turned_near` : every turn of `turned` makes one entry 0 and takes its square off the rest twice, the turns change no eigenvalue, and what is left off
  the diagonal in the end says how far the rows are from being eigenvectors.
* `weyl_eq` : what `weyl` gives, in terms of `k`.

Not here: that the sweeps of `turned` arrive (Forsythe and Henrici proved it for these angles), Weyl's law itself, how good the states of a squeezed box are with the few that are kept, and
`nodes` and `contour`, which only draw.
-/

open Finset

namespace QMKitChecks.Nucleus

/-! ### How often the outline runs around a place -/

section turns
open Complex

/-- What `depth` works out for a side, seen from the place: `ex·py − ey·px`, with the corners at `u` and `v` from there. -/
def cross (u v : ℂ) : ℝ := (v.re - u.re) * -u.im - (v.im - u.im) * -u.re

open Classical in
/-- What the side from `u` to `v` adds to `turns`. -/
noncomputable def adds (u v : ℂ) : ℤ := if ((0 < u.im) ≠ (0 < v.im)) ∧ ((0 < cross u v) = (u.im < v.im)) then (if u.im < v.im then 1 else -1) else 0

/-- The place, which is 0 here, is on the side from `u` to `v`. -/
def OnSide (u v : ℂ) : Prop := ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ u + s * (v - u) = 0

lemma cross_div (u v : ℂ) : (v / u).im = cross u v / normSq u := by rw [div_im, cross]; ring

/-- **One side.** The angle under which it is seen is the change of the direction to its end, with a whole turn more or less where the side crosses the line to the right of the place. -/
theorem side_right {u v : ℂ} (h : ¬OnSide u v) : arg (v / u) = arg (-v) - arg (-u) + 2 * Real.pi * adds u v := by
  have hu : u ≠ 0 := fun e => h ⟨0, le_rfl, zero_le_one, by simp [e]⟩
  have hv : v ≠ 0 := fun e => h ⟨1, zero_le_one, le_rfl, by simp [e]⟩
  have nu : 0 < normSq u := normSq_pos.2 hu
  have pi := Real.pi_pos
  -- the two agree but for whole turns
  obtain ⟨k, hk⟩ : ∃ k : ℤ, arg (v / u) - (arg (-v) - arg (-u)) = 2 * Real.pi * k := by
    rw [← Real.Angle.angle_eq_iff_two_pi_dvd_sub, Real.Angle.coe_sub, ← arg_div_coe_angle (neg_ne_zero.2 hv) (neg_ne_zero.2 hu), neg_div_neg_eq]
  -- where the angle lies
  have above : 0 < cross u v → 0 < arg (v / u) ∧ arg (v / u) < Real.pi := fun c => by
    have i : 0 < (v / u).im := by rw [cross_div]; exact div_pos c nu
    refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 i.le) fun e => ?_, arg_lt_pi_iff.2 (Or.inr i.ne')⟩
    exact i.ne' (arg_eq_zero_iff.1 e.symm).2
  have below : cross u v < 0 → arg (v / u) < 0 := fun c => arg_neg_iff.2 (by rw [cross_div]; exact div_neg_of_neg_of_pos c nu)
  have level : cross u v = 0 → arg (v / u) = 0 := fun c => by
    refine arg_eq_zero_iff.2 ⟨?_, by rw [cross_div, c, zero_div]⟩
    by_contra n
    refine h ⟨1 / (1 - (v / u).re), ?_, ?_, ?_⟩
    · have := not_le.1 n; exact div_nonneg zero_le_one (by linarith)
    · have := not_le.1 n; rw [div_le_one (by linarith)]; linarith
    · have e : v = ((v / u).re : ℂ) * u := by
        have : v / u = ((v / u).re : ℂ) := Complex.ext rfl (by rw [cross_div, c, zero_div, ofReal_im])
        rw [← this, div_mul_cancel₀ _ hu]
      have d : (1 : ℂ) - ((v / u).re : ℂ) ≠ 0 := by
        have := not_le.1 n
        exact_mod_cast (by linarith : (0 : ℝ) < 1 - (v / u).re).ne'
      set r := (v / u).re
      rw [e]; push_cast; field_simp; ring
  have lo := neg_pi_lt_arg (v / u)
  have ranges (z : ℂ) : (0 < z.im → -Real.pi < arg (-z) ∧ arg (-z) < 0) ∧ (¬0 < z.im → 0 ≤ arg (-z) ∧ arg (-z) ≤ Real.pi) :=
    ⟨fun p => ⟨neg_pi_lt_arg _, arg_neg_iff.2 (by simpa using p)⟩, fun p => ⟨arg_nonneg_iff.2 (by simpa using p), arg_le_pi _⟩⟩
  have whole {x : ℤ} (a : 2 * Real.pi * ((x : ℝ) - 1) < 2 * Real.pi * k) (b : 2 * Real.pi * k < 2 * Real.pi * ((x : ℝ) + 1)) : k = x := by
    have a := lt_of_mul_lt_mul_left a (by positivity); have b := lt_of_mul_lt_mul_left b (by positivity)
    have a : x - 1 < k := by exact_mod_cast a
    have b : k < x + 1 := by exact_mod_cast b
    omega
  suffices k = adds u v by rw [← this]; linarith
  have hlt : arg (v / u) < Real.pi := by
    rcases lt_trichotomy (cross u v) 0 with c | c | c
    · linarith [below c]
    · linarith [level c]
    · exact (above c).2
  by_cases p : 0 < u.im <;> by_cases p' : 0 < v.im
  · have a := (ranges u).1 p; have b := (ranges v).1 p'
    rw [adds, ite_eq_right (by simp [p, p'])]
    exact whole (by push_cast; linarith) (by push_cast; linarith)
  · have a := (ranges u).1 p; have b := (ranges v).2 p'
    have d : ¬u.im < v.im := by linarith [not_lt.1 p']
    rcases lt_trichotomy (cross u v) 0 with c | c | c
    · rw [adds, ite_eq_left ⟨by simp [p, p'], by simp [d, c.le]⟩, ite_eq_right d]
      have := below c
      exact whole (by push_cast; linarith) (by push_cast; linarith)
    · exfalso
      have := level c
      have k0 : k = 0 := by
        have h1 : 2 * Real.pi * k < 2 * Real.pi * 0 := by linarith
        have h2 : 2 * Real.pi * (-1) < 2 * Real.pi * k := by linarith
        have h1 := lt_of_mul_lt_mul_left h1 (by positivity); have h2 := lt_of_mul_lt_mul_left h2 (by positivity)
        have h1 : k < 0 := by exact_mod_cast h1
        have h2 : -1 < k := by exact_mod_cast h2
        omega
      rw [k0] at hk; push_cast at hk; linarith
    · rw [adds, ite_eq_right (by simp [d, c])]
      have := above c
      exact whole (by push_cast; linarith) (by push_cast; linarith)
  · have a := (ranges u).2 p; have b := (ranges v).1 p'
    have d : u.im < v.im := by linarith [not_lt.1 p]
    rcases lt_or_ge 0 (cross u v) with c | c
    · rw [adds, ite_eq_left ⟨by simp [p, p'], by simp [d, c]⟩, ite_eq_left d]
      have := above c
      exact whole (by push_cast; linarith) (by push_cast; linarith)
    · rw [adds, ite_eq_right (by simp [d, not_lt.2 c])]
      have : arg (v / u) ≤ 0 := by
        rcases c.lt_or_eq with c | c
        · exact (below c).le
        · exact (level c).le
      exact whole (by push_cast; linarith) (by push_cast; linarith)
  · have a := (ranges u).2 p; have b := (ranges v).2 p'
    rw [adds, ite_eq_right (by simp [p, p'])]
    exact whole (by push_cast; linarith) (by push_cast; linarith)

variable {n : ℕ} [NeZero n] (corner : Fin n → ℂ) (p : ℂ)

/-- `turns`: over all sides, the one from the last corner to the first among them. -/
noncomputable def turns : ℤ := ∑ i, adds (corner (i - 1) - p) (corner i - p)

/-- The place is on the outline. -/
def OnOutline : Prop := ∃ i, OnSide (corner (i - 1) - p) (corner i - p)

variable {corner p}

/-- **`turns` is how often the outline runs around the place**, one way less the other: the angles under which its sides are seen from there add up to `2π·turns`. So a place counts as inside, in
any outline and also in one that crosses itself, exactly where that sum is not 0. A loop within a loop is inside if both run the same way round, and outside if they do not. -/
theorem turns_right (h : ¬OnOutline corner p) : ∑ i, arg ((corner i - p) / (corner (i - 1) - p)) = 2 * Real.pi * turns corner p := by
  rw [sum_congr rfl fun i _ => side_right fun e => h ⟨i, e⟩, sum_add_distrib, sum_sub_distrib, turns, ← mul_sum]
  have : ∑ i, arg (-(corner (i - 1) - p)) = ∑ i, arg (-(corner i - p)) := (Equiv.subRight (1 : Fin n)).sum_comp fun i => arg (-(corner i - p))
  rw [this, sub_self, zero_add]; push_cast; rfl

end turns

/-! ### How far the outline is -/

section far
variable (ax ay bx by_ x y : ℝ)

/-- `along`, held between 0 and 1. A side of no length counts as a point. -/
noncomputable def along : ℝ :=
  let e := (bx - ax) * (bx - ax) + (by_ - ay) * (by_ - ay)
  let a := ((x - ax) * (bx - ax) + (y - ay) * (by_ - ay)) / (if e = 0 then 1 else e)
  if a < 0 then 0 else if 1 < a then 1 else a

/-- The square of the distance to the point of a side that is the share `s` of the way along it. -/
def farAt (s : ℝ) : ℝ := (x - ax - s * (bx - ax)) ^ 2 + (y - ay - s * (by_ - ay)) ^ 2

/-- `far`. -/
noncomputable def far : ℝ := farAt ax ay bx by_ x y (along ax ay bx by_ x y)

lemma along_mem : 0 ≤ along ax ay bx by_ x y ∧ along ax ay bx by_ x y ≤ 1 := by
  simp only [along]; split_ifs <;> constructor <;> linarith

/-- No point of the side is nearer. -/
lemma far_least {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : far ax ay bx by_ x y ≤ farAt ax ay bx by_ x y s := by
  set e := (bx - ax) * (bx - ax) + (by_ - ay) * (by_ - ay) with he
  set d := (x - ax) * (bx - ax) + (y - ay) * (by_ - ay) with hd
  have e0 : 0 ≤ e := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have gap (r : ℝ) : farAt ax ay bx by_ x y s - farAt ax ay bx by_ x y r = (s - r) * (e * (s + r) - 2 * d) := by simp only [farAt, he, hd]; ring
  rw [far, ← sub_nonneg, gap]
  by_cases z : e = 0
  · have z1 : bx - ax = 0 := by nlinarith [mul_self_nonneg (bx - ax), mul_self_nonneg (by_ - ay)]
    have z2 : by_ - ay = 0 := by nlinarith [mul_self_nonneg (bx - ax), mul_self_nonneg (by_ - ay)]
    have : d = 0 := by rw [hd, z1, z2]; ring
    rw [z, this]; simp
  · have ep : 0 < e := lt_of_le_of_ne e0 (Ne.symm z)
    have ha : along ax ay bx by_ x y = if d / e < 0 then 0 else if 1 < d / e then 1 else d / e := by simp only [along, ← he, ← hd, z, ite_false]
    rw [ha]
    split_ifs with a b
    · have : d < 0 := by by_contra h; exact absurd a (not_lt.2 (div_nonneg (not_lt.1 h) e0))
      rw [sub_zero, add_zero]; exact mul_nonneg h0 (by nlinarith [mul_nonneg e0 h0])
    · have : e < d := (one_lt_div ep).1 b
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by nlinarith)
    · have : (s - d / e) * (e * (s + d / e) - 2 * d) = e * (s - d / e) ^ 2 := by field_simp; ring
      rw [this]; positivity

variable {n : ℕ} [NeZero n] (px py : Fin n → ℝ)

/-- `nearest`, over all sides. -/
noncomputable def nearest : ℝ := univ.inf' ⟨0, mem_univ _⟩ fun i => far (px (i - 1)) (py (i - 1)) (px i) (py i) x y

/-- `depth(points, x, y)`. -/
noncomputable def depth : ℝ := if turns (fun i => ⟨px i, py i⟩) ⟨x, y⟩ ≠ 0 then √(nearest x y px py) else -√(nearest x y px py)

lemma depth_abs : |depth x y px py| = √(nearest x y px py) := by
  rw [depth]; split_ifs
  · exact abs_of_nonneg (Real.sqrt_nonneg _)
  · rw [abs_neg]; exact abs_of_nonneg (Real.sqrt_nonneg _)

/-- **No point of the outline is nearer than `depth` says.** -/
theorem depth_far (i : Fin n) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : |depth x y px py| ≤ √(farAt (px (i - 1)) (py (i - 1)) (px i) (py i) x y s) := by
  rw [depth_abs]
  exact Real.sqrt_le_sqrt ((inf'_le _ (mem_univ i)).trans (far_least _ _ _ _ _ _ h0 h1))

/-- **And one is just that far.** -/
theorem depth_reached : ∃ i : Fin n, ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ |depth x y px py| = √(farAt (px (i - 1)) (py (i - 1)) (px i) (py i) x y s) := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (s := univ) (⟨0, mem_univ _⟩ : (univ : Finset (Fin n)).Nonempty) fun i => far (px (i - 1)) (py (i - 1)) (px i) (py i) x y
  exact ⟨i, _, (along_mem _ _ _ _ _ _).1, (along_mem _ _ _ _ _ _).2, by rw [depth_abs, nearest, hi]; rfl⟩

end far

/-! ### Layers -/

section layers

/-- `within`: over the layers, each with whether it cuts, and with its own `depth` at the place. It starts from nothing, `−∞`. -/
noncomputable def within (layers : List (Bool × ℝ)) : EReal := layers.foldl (fun d l => if l.1 then min d ((-l.2 : ℝ) : EReal) else max d (l.2 : EReal)) ⊥

/-- Whether the place is in the box: each outline that is added joins what is there, and each that is cut takes away what is in it or on its edge. -/
def Room (layers : List (Bool × ℝ)) : Prop := layers.foldl (fun r l => if l.1 then r ∧ l.2 < 0 else r ∨ 0 < l.2) False

/-- **`within` is above 0 exactly in the box**, whatever the order in which it was drawn. -/
theorem within_right (layers : List (Bool × ℝ)) : 0 < within layers ↔ Room layers := by
  have key : ∀ (d : EReal) (r : Prop), (0 < d ↔ r) → (0 < layers.foldl (fun d l => if l.1 then min d ((-l.2 : ℝ) : EReal) else max d (l.2 : EReal)) d
      ↔ layers.foldl (fun r l => if l.1 then r ∧ l.2 < 0 else r ∨ 0 < l.2) r) := by
    induction layers with
    | nil => exact fun d r h => h
    | cons l ls ih =>
      intro d r h
      rw [List.foldl_cons, List.foldl_cons]
      apply ih
      split_ifs
      · rw [lt_min_iff, h, EReal.coe_pos, neg_pos]
      · rw [lt_max_iff, h, EReal.coe_pos]
  exact key _ _ (by simp)

/-- `thin(points, apart)`, with the last point that is kept first in the list. -/
noncomputable def thin {P : Type*} [Dist P] (apart : ℝ) (points : List P) : List P :=
  points.foldl (fun out p => match out with
    | [] => [p]
    | last :: rest => if apart ≤ dist p last then p :: last :: rest else last :: rest) []

/-- **A stroke that is thinned** has each point at least `apart` from the one before it, and every point that was left out is less than that from one that was kept. Points that do not follow each
other may be nearer, where a stroke comes back to itself. -/
theorem thin_kept {P : Type*} [PseudoMetricSpace P] {apart : ℝ} (h0 : 0 < apart) (points : List P) :
    (thin apart points).IsChain (fun p last => apart ≤ dist p last) ∧ ∀ p ∈ points, ∃ q ∈ thin apart points, dist p q < apart := by
  induction points using List.reverseRecOn with
  | nil => exact ⟨by simp [thin], by simp⟩
  | append_singleton ps p ih =>
    obtain ⟨a, b⟩ := ih
    have e : thin apart (ps ++ [p]) = match thin apart ps with
        | [] => [p]
        | last :: rest => if apart ≤ dist p last then p :: last :: rest else last :: rest := by rw [thin, List.foldl_append]; rfl
    rw [e]
    cases h : thin apart ps with
    | nil =>
      refine ⟨by simp, fun q hq => ?_⟩
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨_, h1, _⟩ := b q hq; rw [h] at h1; simp at h1
      · rw [List.mem_singleton] at hq; exact ⟨p, by simp, by rw [hq, dist_self]; exact h0⟩
    | cons last rest =>
      rw [h] at a b
      simp only
      split_ifs with c
      · refine ⟨List.isChain_cons_cons.2 ⟨c, a⟩, fun q hq => ?_⟩
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨z, h1, h2⟩ := b q hq; exact ⟨z, by simp only [List.mem_cons] at h1 ⊢; tauto, h2⟩
        · rw [List.mem_singleton] at hq; exact ⟨p, by simp, by rw [hq, dist_self]; exact h0⟩
      · refine ⟨a, fun q hq => ?_⟩
        rcases List.mem_append.1 hq with hq | hq
        · exact b q hq
        · rw [List.mem_singleton] at hq; exact ⟨last, by simp, by rw [hq]; exact not_le.1 c⟩

end layers

/-! ### The grid of `hold` -/

section grid

/-- The points along one axis: `ceil(w/step) + 3`. -/
noncomputable def count (w step : ℝ) : ℕ := ⌈w / step⌉₊ + 3

/-- The place of point `i`, for a box from `x0` to `x1` and a middle that is `shift` steps off. The code has 0.13 along x and 0.21 along y. -/
noncomputable def place (x0 x1 step shift : ℝ) (i : ℕ) : ℝ := (x0 + x1) / 2 + shift * step - count (x1 - x0) step * step / 2 + step * i

/-- **The grid fits**: with a step of at least `longest/297` it has at most 300 points along an axis, and its first and last point lie outside of the box, so that the seam is no wall in it. -/
theorem grid_holds {x0 x1 step shift : ℝ} (hs : 0 < step) (h0 : 0 ≤ shift) (h1 : shift < 1 / 2) :
    ((x1 - x0) / 297 ≤ step → count (x1 - x0) step ≤ 300) ∧ place x0 x1 step shift 0 < x0 ∧ x1 < place x0 x1 step shift (count (x1 - x0) step - 1) := by
  have c : (x1 - x0) / step ≤ ⌈(x1 - x0) / step⌉₊ := Nat.le_ceil _
  have c' : x1 - x0 + 3 * step ≤ count (x1 - x0) step * step := by
    rw [div_le_iff₀ hs] at c
    rw [count]; push_cast; linarith
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have : ⌈(x1 - x0) / step⌉₊ ≤ 297 := by
      rw [Nat.ceil_le, div_le_iff₀ hs]; push_cast; linarith
    rw [count]; omega
  · rw [place]; push_cast; nlinarith
  · have : ((count (x1 - x0) step - 1 : ℕ) : ℝ) = count (x1 - x0) step - 1 := by rw [Nat.cast_sub (by rw [count]; omega)]; simp
    rw [place, this]; nlinarith

/-- `weyl(E, box)`. -/
noncomputable def weyl (E area edge : ℝ) : ℝ := if 0 < E then max ((area * 2 * E - edge * √(2 * E)) / (4 * Real.pi)) 0 else 0

/-- What it says with `k = √(2E)`: `A k²/4π − L k/4π`, and nothing below `k = L/A`. -/
theorem weyl_eq {k area edge : ℝ} (hk : 0 < k) (ha : 0 < area) : weyl (k ^ 2 / 2) area edge = if edge / area ≤ k then area * k ^ 2 / (4 * Real.pi) - edge * k / (4
    * Real.pi) else 0 := by
  have pi := Real.pi_pos
  have e : √(2 * (k ^ 2 / 2)) = k := by rw [mul_div_cancel₀ _ two_ne_zero, Real.sqrt_sq hk.le]
  rw [weyl, ite_eq_left (by positivity), e]
  have e2 : (area * 2 * (k ^ 2 / 2) - edge * k) / (4 * Real.pi) = k * (area * k - edge) / (4 * Real.pi) := by ring
  split_ifs with h
  · rw [div_le_iff₀ ha] at h
    rw [max_eq_left (by rw [e2]; exact div_nonneg (mul_nonneg hk.le (by linarith)) (by positivity))]; ring
  · rw [div_le_iff₀ ha, not_le] at h
    rw [max_eq_right (by rw [e2]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith)) (by positivity))]

end grid

/-! ### A box that is squeezed -/

section squeeze
open Matrix

section line
variable {N : ℕ} (inside : Fin (N + 1) → Prop) [DecidablePred inside] (t : ℝ) (right left : Fin (N + 1) → ℝ)

/-- One line of the grid along x in `along`, for two states: the links between points inside, and `right` and `left` for what a wall on that side of a point costs. The line closes on itself. -/
def links (a b : Fin (N + 1) → ℝ) : ℝ := ∑ i, if inside i then ((if inside (i + 1) then 0 else right i) + (if inside (i - 1) then 0 else left i)) * a i * b i
  + (if inside (i + 1) then t * (a i - a (i + 1)) * (b i - b (i + 1)) else 0) else 0

/-- **That is the solver's own energy of moving along x**, with `t`, or what the wall costs, on the diagonal for each side and `−t` between neighbours, for states that are 0 outside. -/
theorem along_right {a b : Fin (N + 1) → ℝ} (ha : ∀ i, ¬inside i → a i = 0) (hb : ∀ i, ¬inside i → b i = 0) : links inside t right left a b
    = ∑ i, a i * (((if inside (i + 1) then t else right i) + (if inside (i - 1) then t else left i)) * b i - t * b (i + 1) - t * b (i - 1)) := by
  -- a link belongs to the point at either end
  have shift (F : Fin (N + 1) → ℝ) : ∑ i, F (i + 1) = ∑ i, F i := Equiv.sum_comp (Equiv.addRight (1 : Fin (N + 1))) F
  have e1 := shift fun i => if inside i ∧ inside (i - 1) then t * (a i * b i - a i * b (i - 1)) else 0
  simp only [add_sub_cancel_right] at e1
  have l : links inside t right left a b = ∑ i, (if inside i then ((if inside (i + 1) then 0 else right i) + (if inside (i - 1) then 0 else left i)) * a i * b i
      + (if inside (i + 1) then t * (a i * b i - a i * b (i + 1)) else 0) else 0) + ∑ i, if inside (i + 1) ∧ inside i then t * (a (i + 1) * b (i + 1) - a (i + 1)
          * b i) else 0 := by
    rw [links, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : inside i <;> by_cases h2 : inside (i + 1) <;> simp only [h, h2, ite_true, ite_false, and_true, and_false, and_self] <;> ring
  rw [l, e1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : inside i
  · by_cases h2 : inside (i + 1) <;> by_cases h3 : inside (i - 1) <;> simp only [h, h2, h3, ite_true, ite_false, and_false, and_self]
    · ring
    · rw [hb _ h3]; ring
    · rw [hb _ h2]; ring
    · rw [hb _ h2, hb _ h3]; ring
  · simp [h, ha i h]

end line

variable {ι : Type*} [Fintype ι] {n : ℕ} (T W : Matrix ι ι ℝ) (dA : ℝ) (ψ : Fin n → ι → ℝ) (E : Fin n → ℝ) (r : ℝ)

/-- `whole` in `squeeze`, for a box `r` times as long. `T` is the energy of moving along x. -/
noncomputable def whole : Matrix (Fin n) (Fin n) ℝ := fun m k => (1 / (r * r) - 1) * (ψ m ⬝ᵥ T *ᵥ ψ k * dA) + if k = m then E m else 0

variable {T W dA ψ E}

/-- **The small matrix is that of the squeezed box between the old states.** In a box `r` times as long the energy of moving along x is `1/r²` of what it was, and nothing else changes. -/
theorem squeeze_right (hE : ∀ k, (T + W) *ᵥ ψ k = E k • ψ k) (one : ∀ m k, ψ m ⬝ᵥ ψ k * dA = if m = k then 1 else 0) (m k : Fin n) :
    ψ m ⬝ᵥ ((1 / (r * r)) • T + W) *ᵥ ψ k * dA = whole T dA ψ E r m k := by
  have h := congrArg (fun v => ψ m ⬝ᵥ v * dA) (hE k)
  simp only [add_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul] at h
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, whole]
  have o := one m k
  have e : (if k = m then E m else 0) = E k * (if m = k then 1 else 0) := by
    by_cases hk : k = m
    · subst hk; simp
    · rw [ite_eq_right hk, ite_eq_right (Ne.symm hk), mul_zero]
  rw [e, ← o]; linear_combination h

/-- **So what `squeeze` gives is the energy of a true state of the squeezed box**, the mixture `c` of the old ones, and the lowest of its numbers is never below the lowest level `low` of that box.
How far above it is depends on the states that are left out, and is not said. -/
theorem squeeze_mean (hE : ∀ k, (T + W) *ᵥ ψ k = E k • ψ k) (one : ∀ m k, ψ m ⬝ᵥ ψ k * dA = if m = k then 1 else 0) {low : ℝ}
    (hlow : ∀ φ : ι → ℝ, low * (φ ⬝ᵥ φ * dA) ≤ φ ⬝ᵥ ((1 / (r * r)) • T + W) *ᵥ φ * dA) (c : Fin n → ℝ) (hc : c ⬝ᵥ c = 1) : low ≤ c ⬝ᵥ whole T dA ψ E r *ᵥ c := by
  have two (A : Matrix ι ι ℝ) : (∑ m, c m • ψ m) ⬝ᵥ A *ᵥ (∑ k, c k • ψ k) * dA = ∑ m, ∑ k, c m * (ψ m ⬝ᵥ A *ᵥ ψ k * dA) * c k := by
    simp only [mulVec_sum, mulVec_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring
  have h := hlow (∑ m, c m • ψ m)
  have n1 : (∑ m, c m • ψ m) ⬝ᵥ (∑ m, c m • ψ m) * dA = 1 := by
    classical
    have := two 1
    simp only [one_mulVec, one] at this
    rw [this]; refine Eq.trans ?_ hc; simp [dotProduct]
  rw [n1, mul_one, two] at h
  simp only [squeeze_right r hE one] at h
  refine h.trans_eq ?_
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring

end squeeze

/-! ### Jacobi's turns -/

section jacobi
open Matrix
variable {n : ℕ}

/-- `tan`, from the two entries on the diagonal and the one between them. -/
noncomputable def tangent (app aqq v : ℝ) : ℝ := let half := (aqq - app) / (2 * v); (if half < 0 then -1 else 1) / (|half| + √(half * half + 1))

/-- `cos`. -/
noncomputable def cosOf (app aqq v : ℝ) : ℝ := 1 / √(tangent app aqq v * tangent app aqq v + 1)

/-- `sin`. -/
noncomputable def sinOf (app aqq v : ℝ) : ℝ := tangent app aqq v * cosOf app aqq v

lemma tangent_eq (app aqq v : ℝ) : let half := (aqq - app) / (2 * v); tangent app aqq v ^ 2 + 2 * half * tangent app aqq v = 1 := by
  intro half
  set w := √(half * half + 1) with hw
  have w2 : w ^ 2 = half ^ 2 + 1 := by rw [hw, Real.sq_sqrt (by nlinarith [mul_self_nonneg half])]; ring
  have wp : 0 < w := Real.sqrt_pos.2 (by nlinarith [mul_self_nonneg half])
  have p : 0 < |half| + w := by positivity
  have a2 : |half| ^ 2 = half ^ 2 := sq_abs half
  change ((if half < 0 then -1 else 1) / (|half| + w)) ^ 2 + 2 * half * ((if half < 0 then -1 else 1) / (|half| + w)) = 1
  split_ifs with h
  · have : |half| = -half := abs_of_neg h
    rw [this] at p ⊢; field_simp; linear_combination (-1 : ℝ) * w2
  · have : |half| = half := abs_of_nonneg (not_lt.1 h)
    rw [this] at p ⊢; field_simp; linear_combination (-1 : ℝ) * w2

lemma cos_sin (app aqq v : ℝ) : cosOf app aqq v ^ 2 + sinOf app aqq v ^ 2 = 1 := by
  have p : 0 < tangent app aqq v * tangent app aqq v + 1 := by nlinarith [mul_self_nonneg (tangent app aqq v)]
  have s : √(tangent app aqq v * tangent app aqq v + 1) ^ 2 = tangent app aqq v * tangent app aqq v + 1 := Real.sq_sqrt p.le
  rw [sinOf, cosOf, mul_pow, div_pow, s]; field_simp; ring

/-- What the inner loop does to the rows `p` and `q`. The same goes for the columns. -/
def turnRows (p q : Fin n) (c s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => if i = p then c * M p k - s * M q k else if i = q then s * M p k + c * M q k else M i k

/-- One turn: the columns of `A`, then its rows. -/
def turnBoth (p q : Fin n) (c s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := turnRows p q c s (turnRows p q c s Aᵀ)ᵀ

lemma turnRows_mul (p q : Fin n) (c s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : turnRows p q c s M = turnRows p q c s 1 * M := by
  ext i k
  rw [Matrix.mul_apply, turnRows]
  simp only [turnRows]
  split_ifs
  · simp [sub_mul, sum_sub_distrib, Matrix.one_apply]
  · simp [add_mul, sum_add_distrib, Matrix.one_apply]
  · simp [Matrix.one_apply]

lemma turn_one {p q : Fin n} (h : p ≠ q) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : turnRows p q c s 1 * (turnRows p q c s 1)ᵀ = 1 := by
  rw [← turnRows_mul]
  ext i k
  simp only [turnRows, transpose_apply, Matrix.one_apply]
  by_cases ip : i = p <;> by_cases iq : i = q <;> by_cases kp : k = p <;> by_cases kq : k = q
  all_goals first
    | (exfalso; exact h (ip.symm.trans iq))
    | (exfalso; exact h (kp.symm.trans kq))
    | skip
  all_goals simp_all [eq_comm]
  all_goals first | linear_combination hcs | ring_nf

lemma turnBoth_mul (p q : Fin n) (c s : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : turnBoth p q c s A = turnRows p q c s 1 * A * (turnRows p q c s 1)ᵀ := by
  rw [turnBoth, turnRows_mul, turnRows_mul p q c s Aᵀ, transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- **The angle of the code makes the entry 0** that it was chosen for. -/
theorem cleared {p q : Fin n} (h : p ≠ q) {A : Matrix (Fin n) (Fin n) ℝ} (sym : Aᵀ = A) (hv : A p q ≠ 0) :
    turnBoth p q (cosOf (A p p) (A q q) (A p q)) (sinOf (A p p) (A q q) (A p q)) A p q = 0 := by
  have e : A q p = A p q := congrFun (congrFun sym p) q
  have t := tangent_eq (A p p) (A q q) (A p q)
  simp only [turnBoth, turnRows, transpose_apply, ite_true, ite_eq_right h.symm, e, sinOf]
  field_simp at t
  linear_combination (-(cosOf (A p p) (A q q) (A p q)) ^ 2) * t

/-- The squares that are left off the diagonal. -/
def rest (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2 - ∑ i, A i i ^ 2

/-- **Every turn takes the square of that entry off what is left beside the diagonal, twice**, since it stands there twice. So what is left never grows. -/
theorem less_left {p q : Fin n} (h : p ≠ q) {A : Matrix (Fin n) (Fin n) ℝ} (sym : Aᵀ = A) (hv : A p q ≠ 0) :
    rest (turnBoth p q (cosOf (A p p) (A q q) (A p q)) (sinOf (A p p) (A q q) (A p q)) A) = rest A - 2 * A p q ^ 2 := by
  have zero := cleared h sym hv
  have hcs := cos_sin (A p p) (A q q) (A p q)
  set c := cosOf (A p p) (A q q) (A p q)
  set s := sinOf (A p p) (A q q) (A p q)
  have e : A q p = A p q := congrFun (congrFun sym p) q
  have total (M : Matrix (Fin n) (Fin n) ℝ) : ∑ i, ∑ j, M i j ^ 2 = trace (M * Mᵀ) := by
    simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  have all : ∑ i, ∑ j, turnBoth p q c s A i j ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
    have o := turn_one h hcs
    set R := turnRows p q c s (1 : Matrix (Fin n) (Fin n) ℝ)
    have o' : Rᵀ * R = 1 := _root_.mul_eq_one_comm.1 o
    rw [total, total, turnBoth_mul, transpose_mul, transpose_mul, transpose_transpose,
      show R * A * Rᵀ * (R * (Aᵀ * Rᵀ)) = R * (A * (Rᵀ * R) * Aᵀ) * Rᵀ by simp only [Matrix.mul_assoc], o', Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, o', Matrix.one_mul]
  have split (M : Matrix (Fin n) (Fin n) ℝ) : ∑ i, M i i ^ 2 = M p p ^ 2 + (M q q ^ 2 + ∑ i ∈ (univ.erase p).erase q, M i i ^ 2) := by
    rw [← add_sum_erase univ _ (mem_univ p), ← add_sum_erase (univ.erase p) _ (mem_erase.2 ⟨h.symm, mem_univ q⟩)]
  have others : ∑ i ∈ (univ.erase p).erase q, turnBoth p q c s A i i ^ 2 = ∑ i ∈ (univ.erase p).erase q, A i i ^ 2 := by
    refine sum_congr rfl fun i hi => ?_
    have h1 := (mem_erase.1 hi).1; have h2 := (mem_erase.1 (mem_erase.1 hi).2).1
    simp only [turnBoth, turnRows, transpose_apply, h1, h2, ite_false]
  have pp : turnBoth p q c s A p p = c * (c * A p p - s * A p q) - s * (c * A p q - s * A q q) := by simp only [turnBoth, turnRows, transpose_apply, ite_true, e]
  have qq : turnBoth p q c s A q q = s * (s * A p p + c * A p q) + c * (s * A p q + c * A q q) := by simp only [turnBoth, turnRows, transpose_apply, ite_true,
      ite_eq_right h.symm, e]
  have pq : turnBoth p q c s A p q = c * (s * A p p + c * A p q) - s * (s * A p q + c * A q q) := by simp only [turnBoth, turnRows, transpose_apply, ite_true,
      ite_eq_right h.symm, e]
  rw [zero] at pq
  have both : turnBoth p q c s A p p ^ 2 + turnBoth p q c s A q q ^ 2 = A p p ^ 2 + A q q ^ 2 + 2 * A p q ^ 2 := by
    rw [pp, qq]
    linear_combination (A p p ^ 2 + A q q ^ 2 + 2 * A p q ^ 2) * (c ^ 2 + s ^ 2 + 1) * hcs + 2 * (c * (s * A p p + c * A p q) - s * (s * A p q + c * A q q)) * pq
  rw [rest, rest, all, split, split A, others]; linear_combination (-1 : ℝ) * both

/-- The loops of `turned`: any list of turns, applied to `A` and to `U`, which starts as 1. -/
def run (A : Matrix (Fin n) (Fin n) ℝ) (turns : List ((Fin n × Fin n) × (ℝ × ℝ))) : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ :=
  turns.foldl (fun M t => (turnBoth t.1.1 t.1.2 t.2.1 t.2.2 M.1, turnRows t.1.1 t.1.2 t.2.1 t.2.2 M.2)) (A, 1)

/-- **No turn changes the eigenvalues**: after any number of them the rows of `U` are 1 long and at right angles, and `U A Uᵀ` is what stands in the place of `A`. -/
theorem turned_same (A : Matrix (Fin n) (Fin n) ℝ) (turns : List ((Fin n × Fin n) × (ℝ × ℝ))) (h : ∀ t ∈ turns, t.1.1 ≠ t.1.2 ∧ t.2.1 ^ 2 + t.2.2 ^ 2 = 1) :
    (run A turns).2 * (run A turns).2ᵀ = 1 ∧ (run A turns).1 = (run A turns).2 * A * (run A turns).2ᵀ := by
  induction turns using List.reverseRecOn with
  | nil => simp [run]
  | append_singleton ts t ih =>
    obtain ⟨a, b⟩ := ih fun t ht => h t (by simp [ht])
    obtain ⟨h1, h2⟩ := h t (by simp)
    have o := turn_one h1 h2
    have e : run A (ts ++ [t]) = (turnBoth t.1.1 t.1.2 t.2.1 t.2.2 (run A ts).1, turnRows t.1.1 t.1.2 t.2.1 t.2.2 (run A ts).2) := by rw [run, List.foldl_append]; rfl
    rw [e]
    simp only
    rw [turnBoth_mul, turnRows_mul _ _ _ _ (run A ts).2, transpose_mul, b]
    set R := turnRows t.1.1 t.1.2 t.2.1 t.2.2 (1 : Matrix (Fin n) (Fin n) ℝ)
    set U := (run A ts).2
    exact ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, a, Matrix.one_mul, o], by simp only [Matrix.mul_assoc]⟩

/-- **What is left beside the diagonal is all that the rows of `U` lack to be eigenvectors**: for row `i` and the number `D i i` that is returned with it, the squares of `A u − D i i·u` add up to
the squares left in that row. -/
theorem turned_near {A U D : Matrix (Fin n) (Fin n) ℝ} (o : U * Uᵀ = 1) (hD : D = U * A * Uᵀ) (sym : Aᵀ = A) (i : Fin n) :
    ∑ j, ((A *ᵥ U i) j - D i i * U i j) ^ 2 = ∑ k ∈ univ.erase i, D i k ^ 2 := by
  have o' : Uᵀ * U = 1 := _root_.mul_eq_one_comm.1 o
  have e : U * A = D * U := by rw [hD, Matrix.mul_assoc, o', Matrix.mul_one]
  have row (j : Fin n) : (A *ᵥ U i) j - D i i * U i j = ∑ k, (if k = i then 0 else D i k) * U k j := by
    have h1 : (A *ᵥ U i) j = (U * A) i j := by
      rw [mulVec, dotProduct, Matrix.mul_apply]
      exact sum_congr rfl fun k _ => by rw [mul_comm, show A j k = A k j from congrFun (congrFun sym k) j]
    rw [h1, e, Matrix.mul_apply, ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase univ (fun k => (if k = i then 0 else D i k) * U k j) (mem_univ i),
        ite_eq_left rfl, zero_mul, zero_add,
      add_sub_cancel_left]
    exact sum_congr rfl fun k hk => by rw [ite_eq_right (mem_erase.1 hk).1]
  have ortho (k l : Fin n) : ∑ j, U k j * U l j = if k = l then 1 else 0 := by
    have := congrFun (congrFun o k) l
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [row, sq, sum_mul_sum]
  rw [sum_comm]
  have : ∀ k, ∑ j, ∑ l, (if k = i then 0 else D i k) * U k j * ((if l = i then 0 else D i l) * U l j) = if k = i then 0 else D i k * D i k := fun k => by
    rw [sum_comm]
    have : ∀ l, ∑ j, (if k = i then 0 else D i k) * U k j * ((if l = i then 0 else D i l) * U l j) = (if k = i then 0 else D i k) * (if l = i then 0 else D i l)
        * if k = l then 1 else 0 := fun l => by
      rw [← ortho, mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    split_ifs <;> simp
  rw [sum_congr rfl fun k _ => this k, ← add_sum_erase univ _ (mem_univ i), ite_eq_left rfl, zero_add]
  exact sum_congr rfl fun k hk => ite_eq_right (mem_erase.1 hk).1

end jacobi
end QMKitChecks.Nucleus
