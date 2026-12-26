import QMKitChecks.FluidCurvatureError

/-!
# Locating a zero from four corners

After the winding and mask tests, `Gas.vortices` estimates a position
inside a selected cell. Each component of the complex field gets its
own affine fit. These are the unique least-squares fits, even if the
two planes do not vanish together. The model below uses real pairs
so it can also run on rational data.

As in `Rings.plane_zero`, the fitted zero is unique for independent
slopes. `residual` also gives the error at any reference point.
`locate` clips to the cell and returns its centre in the singular case.
`checked` is a separate accuracy test. It needs a bound on the error
of the fitted field at a true zero known to lie inside this cell. Four
samples alone cannot supply either fact. Arithmetic here is exact.
-/

namespace QMKitChecks.FluidCentre

/-- Corners anticlockwise from the lower left, including across a periodic seam. -/
structure Corners (R : Type*) where
  sw : R
  se : R
  ne : R
  nw : R
  deriving Repr, DecidableEq

/-- Coordinates are measured in cell widths from the middle. -/
structure Plane (R : Type*) where
  level : R
  east : R
  north : R
  deriving Repr, DecidableEq

section
variable {R : Type*} [Field R]

def fit (f : Corners R) : Plane R :=
  ⟨(f.sw + f.se + f.ne + f.nw) / 4, (f.se + f.ne - f.sw - f.nw) / 2,
    (f.ne + f.nw - f.sw - f.se) / 2⟩

def value (p : Plane R) (x y : R) : R := p.level + x * p.east + y * p.north

def sample (p : Plane R) : Corners R :=
  ⟨value p (-1/2) (-1/2), value p (1/2) (-1/2), value p (1/2) (1/2), value p (-1/2) (1/2)⟩

def loss (f : Corners R) (p : Plane R) : R :=
  let c := sample p
  (c.sw - f.sw)^2 + (c.se - f.se)^2 + (c.ne - f.ne)^2 + (c.nw - f.nw)^2

def det (p q : Plane R) : R := p.east * q.north - p.north * q.east

/-- The two quotients, used only in the nonsingular branch. -/
def root (p q : Plane R) : R × R :=
  ((p.north * q.level - p.level * q.north) / det p q,
   (p.level * q.east - p.east * q.level) / det p q)

variable [LinearOrder R]

def clip (u : R) : R := min (max u (-1/2)) (1/2)

/-- The raw offsets are zero if the slopes are singular. -/
def raw (p q : Plane R) : R × R := if det p q = 0 then (0, 0) else root p q

/-- Local cell fractions from the lower left as returned by the locator. -/
def locate (re im : Corners R) : R × R :=
  let u := raw (fit re) (fit im)
  (clip u.1 + 1/2, clip u.2 + 1/2)

/-- On a seam, continue beyond the lower left corner in the same image. -/
def physical (re im : Corners R) (x₀ y₀ hx hy : R) : R × R :=
  let u := locate re im
  (x₀ + u.1 * hx, y₀ + u.2 * hy)

end

variable {p q : Plane ℝ} {re im : Corners ℝ} {x y η tol : ℝ}

/-- The excess sum of squares over the fitted one is a weighted sum of
squared coefficient errors. Sum the identities for the two components
to get the squared complex residual. -/
theorem loss_split (f : Corners ℝ) (p : Plane ℝ) :
    loss f p = loss f (fit f) +
      (4 * (p.level - (fit f).level)^2 + (p.east - (fit f).east)^2 +
        (p.north - (fit f).north)^2) := by
  simp only [loss, fit, sample, value]
  ring

theorem least_squares (f : Corners ℝ) (p : Plane ℝ) : loss f (fit f) ≤ loss f p := by
  rw [loss_split f p]
  exact le_add_of_nonneg_right (by positivity)

/-- There is just one minimising plane, even in the singular locator case. -/
theorem minimiser (f : Corners ℝ) (p : Plane ℝ) : loss f p = loss f (fit f) ↔ p = fit f := by
  rw [loss_split f p, add_eq_left]
  rw [add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _),
    add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _)]
  generalize fit f = w
  cases p
  cases w
  norm_num [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, and_assoc]

/-- The alternating component of the corner data is the part no plane
can represent. The fit interpolates all four points only if this vanishes. -/
theorem best_loss (f : Corners ℝ) :
    loss f (fit f) = (f.sw - f.se + f.ne - f.nw)^2 / 4 := by
  simp only [loss, fit, sample, value]
  ring

theorem fit_sample {R : Type*} [Field R] [CharZero R] (a : Plane R) : fit (sample a) = a := by
  cases a
  simp only [fit, sample, value]
  congr 1 <;> ring

/-- Formula for the position error at an arbitrary point, before clipping.
The two fitted values are the real and imaginary residuals there. -/
theorem residual (hd : det p q ≠ 0) (x y : ℝ) :
    x - (root p q).1 = (q.north * value p x y - p.north * value q x y) / det p q ∧
    y - (root p q).2 = (p.east * value q x y - q.east * value p x y) / det p q := by
  simp only [root, value]
  constructor <;> field_simp <;> unfold det <;> ring

theorem root_iff (hd : det p q ≠ 0) :
    value p x y = 0 ∧ value q x y = 0 ↔ (x, y) = root p q := by
  constructor
  · rintro ⟨u, v⟩
    have h := residual hd x y
    simp only [u, v, mul_zero, sub_self, zero_div, sub_eq_zero] at h
    exact Prod.ext h.1 h.2
  · intro h
    rw [show x = (root p q).1 from congrArg Prod.fst h,
      show y = (root p q).2 from congrArg Prod.snd h]
    simp only [value, root]
    constructor <;> field_simp <;> unfold det <;> ring

/-- All returned fractions are inside the closed cell. -/
theorem clip_inside (u : ℝ) : -1/2 ≤ clip u ∧ clip u ≤ 1/2 :=
  ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

theorem locate_inside (re im : Corners ℝ) :
    (locate re im).1 ∈ Set.Icc (0 : ℝ) 1 ∧ (locate re im).2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h (u : ℝ) : clip u + 1/2 ∈ Set.Icc (0 : ℝ) 1 := by
    constructor <;> linarith [clip_inside u]
  exact ⟨h _, h _⟩

theorem clip_eq (hx : |x| ≤ 1/2) : clip x = x := by
  obtain ⟨a, b⟩ := abs_le.mp hx
  rw [clip, max_eq_left (by linarith), min_eq_left b]

/-- Projecting onto a closed cell cannot move the estimate further from
an in-cell reference point along either axis. -/
theorem clip_error (hx : |x| ≤ 1/2) (u : ℝ) : |x - clip u| ≤ |x - u| := by
  obtain ⟨a, b⟩ := abs_le.mp hx
  rcases le_or_gt u (-1/2) with h | h
  · rw [clip, max_eq_right h, min_eq_left (by norm_num),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  · rw [clip, max_eq_left h.le]
    rcases le_or_gt u (1/2) with g | g
    · rw [min_eq_left g]
    · rw [min_eq_right g.le, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

/-- A singular system gets a position at the centre of the cell. -/
theorem fallback (hd : det (fit re) (fit im) = 0) : locate re im = (1/2, 1/2) := by
  norm_num [locate, raw, hd, clip]

/-- The unclipped formula is exact for a nonsingular fit with an in-cell zero. -/
theorem exact_location (hd : det (fit re) (fit im) ≠ 0)
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (zero : value (fit re) x y = 0 ∧ value (fit im) x y = 0) :
    locate re im = (x + 1/2, y + 1/2) := by
  simp only [locate, raw, ite_eq_right hd, ← (root_iff hd).mp zero, clip_eq hx, clip_eq hy]

/-- From an upper bound on each field residual, obtain an upper bound on
each error in the original physical coordinates, using the absolute row
sums of the inverse of the slope matrix. -/
def errorBound {R : Type*} [Field R] [LinearOrder R] (p q : Plane R) (hx hy η : R) : R :=
  max (|hx| * ((|q.north| + |p.north|) * η / |det p q|))
      (|hy| * ((|p.east| + |q.east|) * η / |det p q|))

/-- An optional accuracy guard, distinct from the existing locator. Singular
fits and budgets above the requested physical tolerance give no certificate. -/
def checked {R : Type*} [Field R] [LinearOrder R] (re im : Corners R)
    (hx hy η tol : R) : Bool :=
  let p := fit re
  let q := fit im
  decide (0 ≤ η ∧ det p q ≠ 0) && decide (errorBound p q hx hy η ≤ tol)

variable {hx hy : ℝ}

theorem checked_iff :
    checked re im hx hy η tol ↔ 0 ≤ η ∧ det (fit re) (fit im) ≠ 0 ∧
      errorBound (fit re) (fit im) hx hy η ≤ tol := by
  simp [checked, and_assoc]

theorem refuse_iff :
    checked re im hx hy η tol = false ↔ η < 0 ∨ det (fit re) (fit im) = 0 ∨
      tol < errorBound (fit re) (fit im) hx hy η := by
  rw [← Bool.not_eq_true, checked_iff]
  simp [imp_iff_not_or]

private theorem row_error {a b c d r : ℝ} (hc : |c| ≤ η) (hd : |d| ≤ η) :
    |(a * c - b * d) / r| ≤ (|a| + |b|) * η / |r| := by
  rw [abs_div, add_mul]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hd (abs_nonneg _))

private theorem coord_error {r a u h : ℝ} (hx : |x| ≤ 1/2) (hu : |x - u| ≤ r) :
    |a + (x + 1/2) * h - (a + (clip u + 1/2) * h)| ≤ |h| * r := by
  rw [show a + (x + 1/2) * h - (a + (clip u + 1/2) * h) = h * (x - clip u) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left ((clip_error hx u).trans hu) (abs_nonneg _)

/-- Error vector from the physical result to an in-cell reference point.
The lower left corner is `(x₀,y₀)`. The reference uses centred cell units. -/
noncomputable def offset (re im : Corners ℝ) (x₀ y₀ hx hy x y : ℝ) : ℝ × ℝ :=
  (x₀ + (x + 1/2) * hx, y₀ + (y + 1/2) * hy) - physical re im x₀ y₀ hx hy

/-- It suffices to bound the residual of the fitted planes *at* a known
in-cell zero. The error is measured in the physical maximum norm. -/
theorem location_bound (hd : det (fit re) (fit im) ≠ 0)
    (ix : |x| ≤ 1/2) (iy : |y| ≤ 1/2)
    (rp : |value (fit re) x y| ≤ η) (rq : |value (fit im) x y| ≤ η)
    (x₀ y₀ hx hy : ℝ) :
    ‖offset re im x₀ y₀ hx hy x y‖ ≤ errorBound (fit re) (fit im) hx hy η := by
  obtain ⟨ax, ay⟩ := residual hd x y
  simp only [offset, physical, locate, raw, ite_eq_right hd,
    Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  refine max_le_max (coord_error ix ?_) (coord_error iy ?_)
  · rw [ax]
    exact row_error rp rq
  · rw [ay]
    exact row_error rq rp

/-- A uniform approximation on the whole cell, in either field component. -/
def Approximates (p : Plane ℝ) (f : ℝ → ℝ → ℝ) (η : ℝ) : Prop :=
  ∀ x y, |x| ≤ 1/2 → |y| ≤ 1/2 → |value p x y - f x y| ≤ η

variable {f g : ℝ → ℝ → ℝ}

theorem checked_bound (ok : checked re im hx hy η tol)
    (ix : |x| ≤ 1/2) (iy : |y| ≤ 1/2)
    (rp : Approximates (fit re) f η) (rq : Approximates (fit im) g η)
    (zero : f x y = 0 ∧ g x y = 0) (x₀ y₀ : ℝ) :
    ‖offset re im x₀ y₀ hx hy x y‖ ≤ tol := by
  obtain ⟨_, hd, upper⟩ := checked_iff.mp ok
  have a := rp x y ix iy
  have b := rq x y ix iy
  rw [zero.1, sub_zero] at a
  rw [zero.2, sub_zero] at b
  exact (location_bound hd ix iy a b x₀ y₀ hx hy).trans upper

open FluidCurvatureError

/-- Supply the centring allowance for `FluidCore.patch_enclosure`.
The two field components use centred cell units. Express `density` in
physical coordinates relative to the returned position. Then `z` is the
displacement to the true zero. This says nothing about interpolation
of the density samples onto a new stencil. -/
theorem centre_variation {x₀ y₀ K : ℝ} {density : ℝ → ℝ → ℝ} {z : ℝ × ℝ}
    (ok : checked re im hx hy η tol)
    (ix : |x| ≤ 1/2) (iy : |y| ≤ 1/2)
    (rp : Approximates (fit re) f η) (rq : Approximates (fit im) g η)
    (zero : f x y = 0 ∧ g x y = 0)
    (hz : z = offset re im x₀ y₀ hx hy x y)
    (xx : Variation (fun p => (curvature density p.1 p.2).xx) z K)
    (xy : Variation (fun p => (curvature density p.1 p.2).xy) z K)
    (yy : Variation (fun p => (curvature density p.1 p.2).yy) z K) :
    FluidResponse.Within (curvature density 0 0) (curvature density z.1 z.2) (K * tol) :=
  centre_error (hz.symm ▸ checked_bound ok ix iy rp rq zero x₀ y₀) xx xy yy

/-- Linear interpolation in a centred interval. -/
private def blend {R : Type*} [Field R] (t a b : R) : R :=
  (1/2 - t) * a + (1/2 + t) * b

/-- The interpolant through all four corners, retaining the mixed term
discarded by the affine fit. -/
def bilinear {R : Type*} [Field R] (c : Corners R) (x y : R) : R :=
  blend y (blend x c.sw c.se) (blend x c.nw c.ne)

/-- Difference between bilinear interpolation and the locator's plane. -/
theorem discarded (c : Corners ℝ) (x y : ℝ) :
    bilinear c x y - value (fit c) x y = x * y * (c.sw - c.se + c.ne - c.nw) := by
  unfold bilinear blend value fit
  dsimp
  ring

private theorem blend_error {a b c d : ℝ} (ix : |x| ≤ 1/2)
    (ha : |a - c| ≤ η) (hb : |b - d| ≤ η) :
    |blend x a b - blend x c d| ≤ η := by
  obtain ⟨lo, hi⟩ := abs_le.mp ix
  have u : 0 ≤ 1/2 - x := by linarith
  have v : 0 ≤ 1/2 + x := by linarith
  rw [show blend x a b - blend x c d = (1/2 - x) * (a - c) + (1/2 + x) * (b - d)
    by unfold blend; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg u, abs_of_nonneg v]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha u)
    (mul_le_mul_of_nonneg_left hb v)).trans (le_of_eq (by ring))

/-- Each of the four measured values may differ from its reference by `ε`. -/
def CornerErrors (c d : Corners ℝ) (ε : ℝ) : Prop :=
  |c.sw - d.sw| ≤ ε ∧ |c.se - d.se| ≤ ε ∧ |c.ne - d.ne| ≤ ε ∧ |c.nw - d.nw| ≤ ε

/-- Bilinear interpolation does not amplify the largest input error. -/
theorem bilinear_noise {c d : Corners ℝ} (ix : |x| ≤ 1/2) (iy : |y| ≤ 1/2)
    (noise : CornerErrors c d η) : |bilinear c x y - bilinear d x y| ≤ η :=
  blend_error iy (blend_error ix noise.1 noise.2.1) (blend_error ix noise.2.2.2 noise.2.2.1)

/-- A sufficient budget from corner errors, an external bound on the
interpolation error of the reference data and the measured alternating
component. Take the larger budget of the two field components. -/
theorem approximation {c d : Corners ℝ} {ε ρ : ℝ}
    (noise : CornerErrors c d ε)
    (interp : ∀ x y, |x| ≤ 1/2 → |y| ≤ 1/2 → |bilinear d x y - f x y| ≤ ρ)
    (budget : |c.sw - c.se + c.ne - c.nw| / 4 + ε + ρ ≤ η) :
    Approximates (fit c) f η := by
  intro x y ix iy
  refine (abs_sub_le _ (bilinear d x y) _).trans (le_trans (add_le_add ?_ (interp x y ix iy)) budget)
  refine (abs_sub_le _ (bilinear c x y) _).trans (add_le_add ?_ (bilinear_noise ix iy noise))
  rw [abs_sub_comm, discarded, abs_mul, abs_mul]
  have hxy := mul_le_mul ix iy (abs_nonneg y) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hxy (abs_nonneg _)).trans (le_of_eq (by ring))

/-- In a rectangular cell, a zero on the east edge and an extrapolated
zero to the east both give an east-edge position. A singular fit keeps
the centre and fails the separate accuracy test. -/
theorem examples :
    let v : Corners ℚ := ⟨-1, -1, 1, 1⟩
    let edge : Corners ℚ := ⟨-1, 0, 0, -1⟩
    let outside : Corners ℚ := ⟨-2, -1, -1, -2⟩
    physical edge v 3 7 2 4 = (5, 9) ∧
    physical outside v 3 7 2 4 = (5, 9) ∧
    physical v v 3 7 2 4 = (4, 9) ∧
    checked v v 2 4 0 1 = false ∧
    checked edge v 2 4 (1/100) (1/50) = true ∧
    checked edge v 2 4 (1/100) (1/100) = false := by
  norm_num [physical, locate, clip, raw, det, fit, root, checked, errorBound]

end QMKitChecks.FluidCentre
