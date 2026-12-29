import QMKitChecks.FluidInclusion

/-!
# Error of a plane fitted to sampled values

Work in a unit cell centred at the origin, with one real component at a
time. At each corner, compare the reading with the tangent plane at a
point in the cell. The allowance includes a reading error and a quadratic
remainder along the segment to that corner. The two curvature bounds
must cover mixed terms too.

For the value, bilinear interpolation has nonnegative weights whose sum
is one. The mixed difference of the four readings accounts for the term
missing from the affine fit. For the two slopes, the sum of the absolute
errors bounds one row of the derivative in the maximum norm.
-/

namespace QMKitChecks.FluidSampleBounds
open FluidCentre

/-- Readings in anticlockwise order, with a shared absolute error `E`
and directional allowances `Lx`, `Ly`. The tangent plane has value `z`
and slopes `a`, `b` at the point `(x,y)`. -/
structure Observed (d : Corners ℝ) (x y z a b E Lx Ly : ℝ) : Prop where
  sw : |d.sw - (z + (-1/2-x)*a + (-1/2-y)*b)| ≤ E + (Lx*(-1/2-x)^2 + Ly*(-1/2-y)^2)/2
  se : |d.se - (z + (1/2-x)*a + (-1/2-y)*b)| ≤ E + (Lx*(1/2-x)^2 + Ly*(-1/2-y)^2)/2
  ne : |d.ne - (z + (1/2-x)*a + (1/2-y)*b)| ≤ E + (Lx*(1/2-x)^2 + Ly*(1/2-y)^2)/2
  nw : |d.nw - (z + (-1/2-x)*a + (1/2-y)*b)| ≤ E + (Lx*(-1/2-x)^2 + Ly*(1/2-y)^2)/2

/-- One corner inequality follows from an error bound on the reading
and a second derivative bound along the segment. The segment parameter
runs from zero at the test point to one at the corner. -/
theorem reading_bound {g : ℝ → ℝ} {x y z a b E Lx Ly u v m : ℝ}
    (start : g 0 = z) (tangent : HasDerivAt g ((u-x)*a + (v-y)*b) 0)
    (smooth : ContDiffOn ℝ 2 g (Set.Icc 0 1))
    (curvature : ∀ t ∈ Set.Ioo (0:ℝ) 1, |iteratedDeriv 2 g t| ≤ Lx*(u-x)^2 + Ly*(v-y)^2)
    (reading : |m - g 1| ≤ E) :
    |m - (z + (u-x)*a + (v-y)*b)| ≤ E + (Lx*(u-x)^2 + Ly*(v-y)^2)/2 := by
  have hder : derivWithin g (Set.Icc 0 1) 0 = (u-x)*a + (v-y)*b :=
    tangent.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (Set.left_mem_Icc.mpr zero_le_one))
  obtain ⟨t, ht, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) (f := g)
    (zero_ne_one : (0:ℝ) ≠ 1) (by norm_num; exact smooth)
  norm_num [Nat.factorial, hder, start] at h ht
  have ht' := curvature t ht
  rw [abs_le] at reading ht' ⊢
  constructor <;> linarith

private noncomputable def mix (x p q : ℝ) : ℝ := (1/2-x)*p + (1/2+x)*q

private theorem mix_bound {x p q E L : ℝ} (hx : |x| ≤ 1/2) (hl : 0 ≤ L)
    (hp : |p| ≤ E + L*(-1/2-x)^2/2) (hq : |q| ≤ E + L*(1/2-x)^2/2) :
    |mix x p q| ≤ E + L/8 := by
  have left := sub_nonneg.mpr (abs_le.mp hx).2
  have right : 0 ≤ 1/2 + x := by linarith [(abs_le.mp hx).1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg left, abs_of_nonneg right]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp left)
    (mul_le_mul_of_nonneg_left hq right)).trans ?_
  linarith only [mul_nonneg hl (sq_nonneg x)]

variable {d : Corners ℝ} {x y z a b E Lx Ly : ℝ}

/-- Interpolate along each row, then between rows, in centred coordinates. -/
noncomputable def bilinear (c : Corners ℝ) (u v : ℝ) : ℝ :=
  (1/2-v)*((1/2-u)*c.sw + (1/2+u)*c.se) +
  (1/2+v)*((1/2-u)*c.nw + (1/2+u)*c.ne)

/-- The bilinear estimate retains the mixed corner difference. -/
theorem Observed.bilinear_bound (h : Observed d x y z a b E Lx Ly)
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (lx : 0 ≤ Lx) (ly : 0 ≤ Ly) :
    |z - bilinear d x y| ≤ E + (Lx+Ly)/8 := by
  let e (v u w : ℝ) := v - (z + (u-x)*a + (w-y)*b)
  let south := mix x (e d.sw (-1/2) (-1/2)) (e d.se (1/2) (-1/2))
  let north := mix x (e d.nw (-1/2) (1/2)) (e d.ne (1/2) (1/2))
  have hs : |south| ≤ E + Ly*(-1/2-y)^2/2 + Lx/8 := by
    apply mix_bound hx lx <;> unfold e <;> linarith only [h.sw, h.se]
  have hn : |north| ≤ E + Ly*(1/2-y)^2/2 + Lx/8 := by
    apply mix_bound hx lx <;> unfold e <;> linarith only [h.nw, h.ne]
  have error : |mix y south north| ≤ E + Lx/8 + Ly/8 :=
    mix_bound hy ly (by linarith only [hs]) (by linarith only [hn])
  have eq : z - bilinear d x y = -(mix y south north) := by
    simp only [bilinear, south, north, mix, e]
    ring
  rw [eq, abs_neg]
  linarith only [error]

/-- Estimate the value at any point in the closed cell, including an edge. -/
theorem Observed.value_bound (h : Observed d x y z a b E Lx Ly)
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (lx : 0 ≤ Lx) (ly : 0 ≤ Ly) :
    |z - value (fit d) x y| ≤ E + (Lx+Ly)/8 + |d.sw-d.se+d.ne-d.nw|/4 := by
  have error := h.bilinear_bound hx hy lx ly
  have eq : z - value (fit d) x y = x*y*(d.sw-d.se+d.ne-d.nw) + (z - bilinear d x y) := by
    simp only [value, fit, bilinear]
    ring
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have xy := mul_le_mul hx hy (abs_nonneg y) (by norm_num)
  linarith only [error, mul_le_mul_of_nonneg_right xy (abs_nonneg (d.sw-d.se+d.ne-d.nw))]

private theorem slope_errors (h : Observed d x y z a b E Lx Ly)
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (lx : 0 ≤ Lx) (ly : 0 ≤ Ly) :
    |d.sw - (z + (-1/2-x)*a + (-1/2-y)*b)| + |d.se - (z + (1/2-x)*a + (-1/2-y)*b)| +
    |d.ne - (z + (1/2-x)*a + (1/2-y)*b)| + |d.nw - (z + (-1/2-x)*a + (1/2-y)*b)| ≤
    4*E + Lx + Ly := by
  have ux := mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2) lx
  have uy := mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp hy).1 (abs_le.mp hy).2) ly
  linarith only [h.sw, h.se, h.ne, h.nw, ux, uy]

private theorem slope_sum (p q r s : ℝ) :
    |(p-q-r+s)/2| + |(p+q-r-s)/2| ≤ |p| + |q| + |r| + |s| := by
  rw [abs_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have u : |p-q-r+s| ≤ |p| + |q| + |r| + |s| :=
    (abs_add_le _ _).trans (add_le_add_left ((abs_sub _ _).trans
      (add_le_add_left (abs_sub _ _) _)) _)
  have v : |p+q-r-s| ≤ |p| + |q| + |r| + |s| :=
    (abs_sub _ _).trans (add_le_add_left ((abs_sub _ _).trans
      (add_le_add_left (abs_add_le _ _) _)) _)
  linarith only [u,v]

/-- Both slope errors together give the row bound needed for a contraction. -/
theorem Observed.slope_bound (h : Observed d x y z a b E Lx Ly)
    (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) (lx : 0 ≤ Lx) (ly : 0 ≤ Ly) :
    |a-(fit d).east| + |b-(fit d).north| ≤ 4*E + Lx + Ly := by
  let e (v u w : ℝ) := v - (z + (u-x)*a + (w-y)*b)
  have est := (slope_sum (e d.sw (-1/2) (-1/2)) (e d.se (1/2) (-1/2))
    (e d.ne (1/2) (1/2)) (e d.nw (-1/2) (1/2))).trans (slope_errors h hx hy lx ly)
  convert est using 2 <;> congr 1 <;> simp only [e, fit] <;> ring

end QMKitChecks.FluidSampleBounds
