/-
Quantum pool, `demos/parts/pool.js`: how waves and beams move, how balls hit each other, and what a cushion does.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The motion of quantum pool

In a branch a ball is a Gaussian wave until it meets something, and after that a thin beam. The numbers `0 … 3` stand for `x`, `y` and the two velocities, as
in the module's 4 × 4 table of spreads.

* `meets_first`, `meets_never`, `meets_inside` : **`meets` gives the first time at which two balls touch**, a ball touches a pocket's mouth, and so on, and no
  time only if that never happens.
* `knock_keeps` : a hit keeps momentum, energy and angular momentum. `knock_along`, `knock_across` : what each ball has along the line of the middles changes
  hands, and the rest stays. `knock_parts` : they go apart as fast as they came. `knock_twice` : a second hit at the same place undoes the first.
* `two_balls` : the energy of two balls is that of one of mass 2 and one of mass ½, which is the one that meets a disc.
* `spreads_eq`, `spreads_add`, `spreads_det` : `spreads` is `c ↦ F c Fᵀ` with the free flight `F`. Flights add up, and the determinant stays.
* `wave_eq`, `wave_along`, `wave_least` : `wave` is a Gaussian with its own axes along and across the way it goes, as sharp as Heisenberg allows, and
  `√(a² + (ħt/2a)²)` wide after `t`.
* `resting_least`, `resting_grows` : of all waves the resting one is the narrowest at the end of a shot, and has grown by `√2` then.
* `cushion_eq`, `cushion_flies` : the signs that a cushion turns round make the mirror image of a wave, and an image flies as an image.
* `roots_eq` : the triangle that `roots` works out is a root of the table of spreads.
* `film_slows`, `film_stops` : the film of a shot is friction, on every ball alike, by its speed over the time that is left. `film_hits` : and it changes
  nothing else, since the film is the frictionless table by another clock.
-/

open Matrix Real

namespace QMKitChecks.Pool

/-! ### When two things meet -/

section meets
variable (x y vx vy r : ℝ)

/-- `meets`. `none` is its `Infinity`. -/
noncomputable def meets : Option ℝ :=
  let b := x * vx + y * vy
  let c := x * x + y * y - r * r
  let d := b * b - (vx * vx + vy * vy) * c
  if 0 ≤ b then none else if c ≤ 0 then some 0 else if d < 0 then none else some (c / (-b + √d))

/-- The square of the distance at the time `t`. -/
def apart (t : ℝ) : ℝ := (x + vx * t) ^ 2 + (y + vy * t) ^ 2

variable {x y vx vy r}

/-- **If `meets` gives no time, they never touch.** -/
theorem meets_never (h : meets x y vx vy r = none) (out : r ^ 2 < apart x y vx vy 0) {t : ℝ} (ht : 0 ≤ t) : r ^ 2 < apart x y vx vy t := by
  have hs : apart x y vx vy t - r ^ 2 = (x * x + y * y - r * r) + 2 * (x * vx + y * vy) * t + (vx * vx + vy * vy) * t ^ 2 := by rw [apart]; ring
  have hc : 0 < x * x + y * y - r * r := by rw [apart] at out; nlinarith
  have hv : 0 ≤ vx * vx + vy * vy := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  simp only [meets] at h
  split_ifs at h with h1 h2 h3
  · nlinarith [mul_nonneg h1 ht, mul_nonneg hv (sq_nonneg t)]
  · have hv' : 0 < vx * vx + vy * vy := by
      rcases hv.lt_or_eq with h | h
      · exact h
      · rw [← h] at h3; nlinarith [mul_self_nonneg (x * vx + y * vy)]
    have : 0 < (vx * vx + vy * vy) * (apart x y vx vy t - r ^ 2) := by
      rw [hs]; nlinarith [sq_nonneg ((vx * vx + vy * vy) * t + (x * vx + y * vy))]
    linarith [(mul_pos_iff_of_pos_left hv').1 this]

/-- **`meets` gives the first time at which they touch.** -/
theorem meets_first {T : ℝ} (h : meets x y vx vy r = some T) (out : r ^ 2 < apart x y vx vy 0) :
    0 < T ∧ apart x y vx vy T = r ^ 2 ∧ ∀ t, 0 ≤ t → t < T → r ^ 2 < apart x y vx vy t := by
  have hs : ∀ t, apart x y vx vy t - r ^ 2 = (x * x + y * y - r * r) + 2 * (x * vx + y * vy) * t + (vx * vx + vy * vy) * t ^ 2 := fun t => by rw [apart]; ring
  have hc : 0 < x * x + y * y - r * r := by rw [apart] at out; nlinarith
  have hv : 0 ≤ vx * vx + vy * vy := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  simp only [meets] at h
  split_ifs at h with h1 h2 h3
  · linarith
  · generalize hb : x * vx + y * vy = b at *
    generalize x * x + y * y - r * r = c at *
    generalize vx * vx + vy * vy = v at *
    have hd : √(b * b - v * c) ^ 2 = b * b - v * c := sq_sqrt (not_lt.1 h3)
    have h0 : 0 ≤ √(b * b - v * c) := sqrt_nonneg _
    generalize √(b * b - v * c) = s at *
    have hu : 0 < -b + s := by linarith
    obtain rfl : c / (-b + s) = T := by simpa using h
    have hT : 0 < c / (-b + s) := by positivity
    have root : c + 2 * b * (c / (-b + s)) + v * (c / (-b + s)) ^ 2 = 0 := by
      field_simp; linear_combination c * hd
    have low : v * (c / (-b + s)) ^ 2 ≤ c := by
      have : -b * (c / (-b + s)) ≤ c := by rw [mul_div_assoc', div_le_iff₀ hu]; nlinarith
      linarith
    generalize c / (-b + s) = T at *
    refine ⟨hT, by linarith [hs T], fun t ht htT => ?_⟩
    have fac : T * (apart x y vx vy t - r ^ 2) = (T - t) * (c - v * T * t) := by rw [hs t]; linear_combination t * root
    have more : 0 < c - v * T * t := by
      rcases hv.lt_or_eq with h | h
      · nlinarith [mul_pos (mul_pos h hT) (sub_pos.2 htT)]
      · rw [← h]; linarith
    have : 0 < T * (apart x y vx vy t - r ^ 2) := by rw [fac]; exact mul_pos (by linarith) more
    linarith [(mul_pos_iff_of_pos_left hT).1 this]

/-- One that is inside already and goes further in does so now. -/
theorem meets_inside (hb : x * vx + y * vy < 0) (h : apart x y vx vy 0 ≤ r ^ 2) : meets x y vx vy r = some 0 := by
  have : x * x + y * y - r * r ≤ 0 := by rw [apart] at h; nlinarith
  simp [meets, not_le.2 hb, this]

end meets

/-! ### Hits -/

/-- A beam: its place and its velocity. -/
structure Beam where
  /-- to the right -/
  x : ℝ
  /-- up -/
  y : ℝ
  /-- the velocity to the right -/
  vx : ℝ
  /-- the velocity up -/
  vy : ℝ

/-- How fast `a` comes towards `b`, times their distance. -/
def closing (a b : Beam) : ℝ := (a.vx - b.vx) * (b.x - a.x) + (a.vy - b.vy) * (b.y - a.y)

/-- `hypot(dx, dy)`. -/
noncomputable def between (a b : Beam) : ℝ := √((b.x - a.x) ^ 2 + (b.y - a.y) ^ 2)

/-- `knock`, for two balls whose middles are not at the same place. -/
noncomputable def knock (a b : Beam) : Beam × Beam :=
  let d := between a b
  let w := closing a b / d
  ({ a with vx := a.vx - w * (b.x - a.x) / d, vy := a.vy - w * (b.y - a.y) / d }, { b with vx := b.vx + w * (b.x - a.x) / d, vy := b.vy + w * (b.y - a.y) / d })

variable {a b : Beam}

theorem between_sq (a b : Beam) : between a b ^ 2 = (b.x - a.x) ^ 2 + (b.y - a.y) ^ 2 := sq_sqrt (by positivity)

/-- **A hit keeps momentum, energy and angular momentum.** -/
theorem knock_keeps (h : between a b ≠ 0) : let k := knock a b
    k.1.vx + k.2.vx = a.vx + b.vx ∧ k.1.vy + k.2.vy = a.vy + b.vy
    ∧ (k.1.vx ^ 2 + k.1.vy ^ 2) / 2 + (k.2.vx ^ 2 + k.2.vy ^ 2) / 2 = (a.vx ^ 2 + a.vy ^ 2) / 2 + (b.vx ^ 2 + b.vy ^ 2) / 2
    ∧ (k.1.x * k.1.vy - k.1.y * k.1.vx) + (k.2.x * k.2.vy - k.2.y * k.2.vx) = (a.x * a.vy - a.y * a.vx) + (b.x * b.vy - b.y * b.vx) := by
  have hd := between_sq a b
  simp only [knock]
  refine ⟨by ring, by ring, ?_, by ring⟩
  have hc : closing a b = (a.vx - b.vx) * (b.x - a.x) + (a.vy - b.vy) * (b.y - a.y) := rfl
  field_simp
  linear_combination (2 * closing a b * between a b ^ 2) * hc - 2 * closing a b ^ 2 * hd

/-- What the two have along the line of their middles changes hands. -/
theorem knock_along (h : between a b ≠ 0) : let k := knock a b
    k.1.vx * (b.x - a.x) + k.1.vy * (b.y - a.y) = b.vx * (b.x - a.x) + b.vy * (b.y - a.y)
    ∧ k.2.vx * (b.x - a.x) + k.2.vy * (b.y - a.y) = a.vx * (b.x - a.x) + a.vy * (b.y - a.y) := by
  have hd := between_sq a b
  have hc : closing a b = (a.vx - b.vx) * (b.x - a.x) + (a.vy - b.vy) * (b.y - a.y) := rfl
  simp only [knock]
  constructor
  · field_simp; linear_combination (-between a b ^ 2) * hc + closing a b * hd
  · field_simp; linear_combination (between a b ^ 2) * hc - closing a b * hd

/-- And what they have across it stays. -/
theorem knock_across : let k := knock a b
    k.1.vx * (b.y - a.y) - k.1.vy * (b.x - a.x) = a.vx * (b.y - a.y) - a.vy * (b.x - a.x)
    ∧ k.2.vx * (b.y - a.y) - k.2.vy * (b.x - a.x) = b.vx * (b.y - a.y) - b.vy * (b.x - a.x) := by
  simp only [knock]; constructor <;> ring

/-- They go apart as fast as they came together. -/
theorem knock_parts (h : between a b ≠ 0) : closing (knock a b).1 (knock a b).2 = -closing a b := by
  have hk := knock_along h
  have : closing (knock a b).1 (knock a b).2 = ((knock a b).1.vx * (b.x - a.x) + (knock a b).1.vy * (b.y - a.y)) - ((knock a b).2.vx * (b.x - a.x) + (knock a b).2.vy * (b.y - a.y)) := by
    simp only [closing, knock]; ring
  rw [this, hk.1, hk.2, closing]; ring

/-- A second hit at the same place undoes the first. -/
theorem knock_twice (h : between a b ≠ 0) : knock (knock a b).1 (knock a b).2 = (a, b) := by
  have hp := knock_parts h
  have hb : between (knock a b).1 (knock a b).2 = between a b := rfl
  rw [knock, hp, hb]
  simp only [knock]
  ext <;> simp <;> ring_nf

/-- **Two balls of mass 1 are one of mass 2 and one of mass ½**: `P²/4` for all of them, and `q²` for how they move against each other. -/
theorem two_balls (p₁ p₂ : ℝ) : p₁ ^ 2 / 2 + p₂ ^ 2 / 2 = (p₁ + p₂) ^ 2 / (2 * 2) + ((p₁ - p₂) / 2) ^ 2 / (2 * (1 / 2)) := by ring

/-! ### The table of spreads -/

/-- The table `c`, whose entry `4 i + j` is here `c i j`. -/
abbrev Table := Matrix (Fin 4) (Fin 4) ℝ

/-- What a free flight of `t` does to a place and a velocity. -/
def fly (t : ℝ) : Table := !![1, 0, t, 0; 0, 1, 0, t; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The first of the two loops of `spreads`. -/
def half (t : ℝ) (c : Table) : Table := fun i j => c i j + ![t * c 2 j, t * c 3 j, 0, 0] i

/-- `spreads`: the second loop reads what the first has left. -/
def spreads (t : ℝ) (c : Table) : Table := fun i j => half t c i j + ![t * half t c i 2, t * half t c i 3, 0, 0] j

/-- **`spreads` is the free flight**, `F c Fᵀ`. -/
theorem spreads_eq (t : ℝ) (c : Table) : spreads t c = fly t * c * (fly t)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spreads, half, fly, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;> ring

theorem fly_add (s t : ℝ) : fly s * fly t = fly (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fly, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Two flights are one: a shot comes out the same however it is cut into frames. -/
theorem spreads_add (s t : ℝ) (c : Table) : spreads s (spreads t c) = spreads (s + t) c := by
  rw [spreads_eq, spreads_eq, spreads_eq, ← fly_add, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

theorem fly_det (t : ℝ) : (fly t).det = 1 := by
  simp [fly, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- A flight takes no more room in place and velocity together. -/
theorem spreads_det (t : ℝ) (c : Table) : (spreads t c).det = c.det := by
  rw [spreads_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, fly_det]; ring

/-- What `put` in `wave` writes: `along` in the direction `(e, f)`, `across` at right angles to it. -/
def put (along across e f : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![along * e * e + across * f * f, (along - across) * e * f; (along - across) * e * f, along * f * f + across * e * e]

/-- The table of `wave`, `a` wide along `(e, f)` and `b` across. -/
noncomputable def wave (a b hb e f : ℝ) : Table :=
  let p := put (a * a) (b * b) e f
  let v := put ((hb / (2 * a)) ^ 2) ((hb / (2 * b)) ^ 2) e f
  !![p 0 0, p 0 1, 0, 0; p 1 0, p 1 1, 0, 0; 0, 0, v 0 0, v 0 1; 0, 0, v 1 0, v 1 1]

/-- The turn that takes the way of the ball for the first axis, for places and velocities alike. -/
def turn (e f : ℝ) : Table := !![e, -f, 0, 0; f, e, 0, 0; 0, 0, e, -f; 0, 0, f, e]

/-- `wave` is a Gaussian whose own axes lie along and across the way of the ball. -/
theorem wave_eq (a b hb e f : ℝ) : wave a b hb e f = turn e f * Matrix.diagonal ![a ^ 2, b ^ 2, (hb / (2 * a)) ^ 2, (hb / (2 * b)) ^ 2] * (turn e f)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [wave, put, turn] <;> ring

/-- On each axis it is as sharp as Heisenberg allows. -/
theorem wave_least {a : ℝ} (ha : a ≠ 0) (hb : ℝ) : a * (hb / (2 * a)) = hb / 2 := by field_simp

/-- **After `t` it is `√(a² + (ħt/2a)²)` wide along its way**, which is `sigma` of the free packet. -/
theorem wave_along (a b hb t : ℝ) {e f : ℝ} (h : e ^ 2 + f ^ 2 = 1) :
    let c := spreads t (wave a b hb e f); e * e * c 0 0 + 2 * (e * f) * c 0 1 + f * f * c 1 1 = a ^ 2 + (hb * t / (2 * a)) ^ 2 := by
  have h2 : f ^ 2 = 1 - e ^ 2 := by linarith
  simp only [spreads, half, wave, put]
  simp
  have : (a * a * e * e + b * b * f * f + t * (t * ((hb / (2 * a)) ^ 2 * e * e + (hb / (2 * b)) ^ 2 * f * f))) * (e * e)
      + 2 * (e * f) * ((a * a - b * b) * e * f + t * (t * (((hb / (2 * a)) ^ 2 - (hb / (2 * b)) ^ 2) * e * f)))
      + f * f * (a * a * f * f + b * b * e * e + t * (t * ((hb / (2 * a)) ^ 2 * f * f + (hb / (2 * b)) ^ 2 * e * e)))
      = (a ^ 2 + (hb * t / (2 * a)) ^ 2) * (e ^ 2 + f ^ 2) ^ 2 := by ring
  rw [h] at this
  linarith

/-- **No wave at rest is narrower at the end of a shot** than one that starts with `σ² = ħT/2`. -/
theorem resting_least {hb T s : ℝ} (hs : s ≠ 0) : hb * T ≤ s ^ 2 + (hb * T / (2 * s)) ^ 2 ∧ (s ^ 2 + (hb * T / (2 * s)) ^ 2 = hb * T ↔ s ^ 2 = hb * T / 2) := by
  have h : s ^ 2 + (hb * T / (2 * s)) ^ 2 = hb * T + (s - hb * T / (2 * s)) ^ 2 := by field_simp; ring
  refine ⟨by rw [h]; linarith [sq_nonneg (s - hb * T / (2 * s))], ?_⟩
  rw [h, add_eq_left, sq_eq_zero_iff, sub_eq_zero, eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- And `resting` gives that one, which is `√2` times as wide at the end. -/
theorem resting_grows {hb T : ℝ} (h : 0 < hb * T) : let s := √(hb * T / 2); √(s ^ 2 + (hb * T / (2 * s)) ^ 2) = √2 * s := by
  intro s
  have hs : s ^ 2 = hb * T / 2 := sq_sqrt (by positivity)
  have h0 : s ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  rw [((resting_least h0).2.2 hs), show hb * T = 2 * (hb * T / 2) by ring, sqrt_mul (by norm_num)]

/-! ### Cushions -/

/-- The table after a cushion at the end of the axis `n`: an entry changes its sign if just one of its two numbers belongs to that axis. -/
def cushion (n : ℕ) (c : Table) : Table := fun i j => if (i.val % 2 = n) = (j.val % 2 = n) then c i j else -c i j

/-- A place and a velocity turned round on the axis `n`. -/
def image (n : ℕ) : Table := Matrix.diagonal fun i => if i.val % 2 = n then -1 else 1

/-- It is that of the mirror image. -/
theorem cushion_eq (n : ℕ) (c : Table) : cushion n c = image n * c * (image n)ᵀ := by
  ext i j
  rw [image, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, cushion]
  by_cases h1 : i.val % 2 = n <;> by_cases h2 : j.val % 2 = n <;> simp [h1, h2]

/-- **An image flies as an image**: to hit the cushion early and fly on, or to fly on and be turned round later, is the same. -/
theorem cushion_flies (n : ℕ) (t : ℝ) (c : Table) : spreads t (cushion n c) = cushion n (spreads t c) := by
  have h : fly t * image n = image n * fly t := by
    ext i j
    rw [image, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [fly] 
  rw [spreads_eq, cushion_eq, cushion_eq, spreads_eq]
  have h' := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at h'
  calc fly t * (image n * c * (image n)ᵀ) * (fly t)ᵀ = (fly t * image n) * c * ((image n)ᵀ * (fly t)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = (image n * fly t) * c * ((fly t)ᵀ * (image n)ᵀ) := by rw [h, h']
    _ = _ := by simp only [Matrix.mul_assoc]

/-! ### Offsets with given spreads -/

/-- What the loops of `roots` leave: row by row, each entry from those before it. The number `s` there is `c i j` less this sum. -/
structure Roots {n : ℕ} (c T : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- nothing right of the diagonal -/
  right : ∀ i j, i < j → T i j = 0
  /-- on it a root -/
  own : ∀ i, T i i = √(max (c i i - ∑ k ∈ Finset.univ.filter (· < i), T i k * T i k) 0)
  /-- left of it a quotient, or 0 for a pivot that is as good as 0 -/
  left : ∀ i j, j < i → T i j = if 1e-9 < T j j then (c i j - ∑ k ∈ Finset.univ.filter (· < j), T i k * T j k) / T j j else 0

/-- **The triangle is a root of the table**, if the table is symmetric and no pivot is as small as `10⁻⁹`, which is far below any spread on the table. -/
theorem roots_eq {n : ℕ} {c T : Matrix (Fin n) (Fin n) ℝ} (h : Roots c T) (hc : ∀ i j, c i j = c j i) (hp : ∀ i, 1e-9 < T i i) : T * Tᵀ = c := by
  have low : ∀ i j, j ≤ i → (T * Tᵀ) i j = c i j := by
    intro i j hij
    have cut : (T * Tᵀ) i j = ∑ k ∈ Finset.univ.filter (· < j), T i k * T j k + T i j * T j j := by
      rw [Matrix.mul_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < j)]
      congr 1
      rw [Finset.sum_eq_single j]
      · rfl
      · intro k hk hkj
        have : j < k := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hk).2) (Ne.symm hkj)
        rw [Matrix.transpose_apply, h.right j k this, mul_zero]
      · intro hj; simp at hj
    have hj : 0 < T j j := lt_trans (by norm_num) (hp j)
    rw [cut]
    rcases hij.lt_or_eq with hl | rfl
    · rw [h.left i j hl, ite_eq_left (hp j), div_mul_cancel₀ _ hj.ne']; ring
    · have hm : 0 < max (c j j - ∑ k ∈ Finset.univ.filter (· < j), T j k * T j k) 0 := by rw [h.own j] at hj; exact sqrt_pos.1 hj
      have hs : T j j * T j j = c j j - ∑ k ∈ Finset.univ.filter (· < j), T j k * T j k := by
        rw [h.own j, mul_self_sqrt hm.le, max_eq_left]
        by_contra hn
        rw [max_eq_right (not_le.1 hn).le] at hm; exact lt_irrefl _ hm
      rw [hs]; ring
  ext i j
  rcases le_total j i with hij | hij
  · exact low i j hij
  · have : (T * Tᵀ) i j = (T * Tᵀ) j i := by simp only [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
    rw [this, low j i hij, hc]

/-! ### The film -/

/-- `film`: how far the frictionless table has got after `s` seconds of a film of the length `L`. -/
noncomputable def film (pace L s : ℝ) : ℝ := pace * (s - s ^ 2 / (2 * L))

/-- **The film is friction**: a ball that nothing hits slows down by its speed, divided by the time that is left. Which ball it is does not matter. -/
theorem film_slows (x v pace : ℝ) {L s : ℝ} (hL : L ≠ 0) (hs : s ≠ L) :
    let speed := fun s => v * (pace * (1 - s / L))
    HasDerivAt (fun s => x + v * film pace L s) (speed s) s ∧ HasDerivAt speed (-(speed s / (L - s))) s := by
  have h1 : L - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  constructor
  · have h := HasDerivAt.sub (hasDerivAt_id s) (HasDerivAt.div_const (hasDerivAt_pow 2 s) (2 * L))
    have := HasDerivAt.const_add x (HasDerivAt.const_mul v (HasDerivAt.const_mul pace h))
    refine this.congr_deriv ?_
    push_cast; field_simp
  · have h := HasDerivAt.const_sub 1 (HasDerivAt.div_const (hasDerivAt_id s) L)
    have := HasDerivAt.const_mul v (HasDerivAt.const_mul pace h)
    refine this.congr_deriv ?_
    field_simp

/-- It has stopped when it is over, with half the way that the first speed would have made. -/
theorem film_stops (pace : ℝ) {L : ℝ} (hL : L ≠ 0) : pace * (1 - L / L) = 0 ∧ film pace L L = pace * L / 2 := by
  constructor
  · rw [div_self hL]; ring
  · rw [film]; field_simp; ring

/-- The film never runs backwards, so all hits come in the same order as without friction. -/
theorem film_hits {pace L : ℝ} (hp : 0 < pace) (hL : 0 < L) : StrictMonoOn (film pace L) (Set.Icc 0 L) := by
  intro s hs t ht hst
  have : film pace L t - film pace L s = pace * (t - s) * (1 - (s + t) / (2 * L)) := by rw [film, film]; field_simp; ring
  have h2 : (s + t) / (2 * L) < 1 := by rw [div_lt_one (by positivity)]; linarith [ht.2, hs.2]
  have : 0 < film pace L t - film pace L s := by rw [this]; exact mul_pos (mul_pos hp (by linarith)) (by linarith)
  linarith

end QMKitChecks.Pool
