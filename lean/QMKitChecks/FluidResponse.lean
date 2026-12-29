import QMKitChecks.FluidCurvature
import Mathlib.Analysis.Real.Sqrt

/-!
# When density curvature gives a useful response estimate

The input `h` contains the estimated entries of a two by two Hessian.
An external argument must put the true entries within `e` of these, including
the effects of the mesh and the location of the centre. At a point with a
known orientation `s` of magnitude one, the response to estimate is

  `s b (-xy, xx) / √(xx yy - xy²)`.

`accept` compares squares with no roots or divisions, so the guard runs
on rationals. `accept_iff` gives its meaning over the reals. `enclosure`
bounds both errors whenever the test accepts. Refusal means the test
gives no guarantee. Rounding is outside this model.
-/

namespace QMKitChecks.FluidResponse
open FluidCurvature

section
variable {R : Type*} [Field R]

def det (h : Hessian R) : R := h.xx * h.yy - h.xy ^ 2

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- Bound on the absolute error of the determinant. -/
def budget (h : Hessian R) (e : R) : R :=
  (|h.xx| + |h.yy| + 2 * |h.xy|) * e + 2 * e ^ 2

/-- Conservative lower bound on both determinants. -/
def lower (h : Hessian R) (e : R) : R := det h - budget h e

/-- Clear the positive denominator `2 L √L` before squaring. -/
def fits (q e E L b tol : R) : Bool :=
  decide ((|b| * (2 * e * L + |q| * E)) ^ 2 ≤ (2 * tol * L) ^ 2 * L)

/-- A positive leading entry, a positive determinant margin and enough
accuracy in each component. The tolerance is inclusive. -/
def accept (h : Hessian R) (e b tol : R) : Bool :=
  decide (0 ≤ e ∧ 0 ≤ tol ∧ e < h.xx ∧ 0 < lower h e) &&
    fits (-h.xy) e (budget h e) (lower h e) b tol &&
    fits h.xx e (budget h e) (lower h e) b tol

end

/-- Radius of the error interval of the component with estimated numerator `q`. -/
noncomputable def radius (q e E L b : ℝ) : ℝ :=
  |b| * (e / √L + |q| * E / (2 * L * √L))

/-- The orientation is given separately. A density image alone cannot tell it. -/
noncomputable def response (h : Hessian ℝ) (s b : ℝ) : ℝ × ℝ :=
  (s * b * (-h.xy / √(det h)), s * b * (h.xx / √(det h)))

/-- The guard is evaluated before either division. -/
noncomputable def estimateResponse (h : Hessian ℝ) (s e b tol : ℝ) : Option (ℝ × ℝ) :=
  if accept h e b tol then some (response h s b) else none

variable {h t : Hessian ℝ} {e b tol s : ℝ}

/-- Every estimated entry is within `e` of its true value in `t`. -/
def Within (h t : Hessian ℝ) (e : ℝ) : Prop :=
  |t.xx - h.xx| ≤ e ∧ |t.xy - h.xy| ≤ e ∧ |t.yy - h.yy| ≤ e

theorem budget_nonneg (h : Hessian ℝ) (he : 0 ≤ e) : 0 ≤ budget h e := by
  unfold budget
  positivity

private theorem product_error {x y a c : ℝ} (hx : |x - a| ≤ e) (hy : |y - c| ≤ e) :
    |x * y - a * c| ≤ |a| * e + |c| * e + e ^ 2 := by
  have he := (abs_nonneg _).trans hx
  rw [show x * y - a * c = a * (y-c) + c * (x-a) + (x-a) * (y-c) by ring]
  apply (abs_add_le _ _).trans
  refine add_le_add ((abs_add_le _ _).trans ?_) ?_
  · rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
  · rw [abs_mul, sq]
    exact mul_le_mul hx hy (abs_nonneg _) he

/-- The error allowance includes both products of two entry errors. -/
theorem det_error (w : Within h t e) : |det t - det h| ≤ budget h e := by
  unfold det
  rw [show t.xx * t.yy - t.xy ^ 2 - (h.xx * h.yy - h.xy ^ 2) =
    t.xx * t.yy - h.xx * h.yy - (t.xy * t.xy - h.xy * h.xy) by ring]
  refine (abs_sub _ _).trans ((add_le_add (product_error w.1 w.2.2)
    (product_error w.2.1 w.2.1)).trans ?_)
  unfold budget
  exact le_of_eq (by ring)

/-- If the leading entry and determinant clear their respective margins,
both leading principal minors of the true matrix are positive. -/
theorem positive (w : Within h t e) (ha : e < h.xx) (hl : 0 < lower h e) :
    0 < t.xx ∧ 0 < det t := by
  unfold lower at hl
  constructor
  · linarith [(abs_le.mp w.1).1]
  · linarith [(abs_le.mp (det_error w)).1]

theorem fits_iff {q E L : ℝ} (he : 0 ≤ e) (hE : 0 ≤ E) (hL : 0 < L) (htol : 0 ≤ tol) :
    fits q e E L b tol ↔ radius q e E L b ≤ tol := by
  have hs := Real.sqrt_pos.mpr hL
  have eq : radius q e E L b = |b| * (2 * e * L + |q| * E) / (2 * L * √L) := by
    unfold radius
    field_simp
  rw [fits, decide_eq_true_eq, eq, div_le_iff₀ (by positivity),
    show tol * (2 * L * √L) = 2 * tol * L * √L by ring,
    show (2 * tol * L) ^ 2 * L = (2 * tol * L * √L) ^ 2 by rw [mul_pow _ (√L), Real.sq_sqrt hL.le],
    sq_le_sq₀ (by positivity) (by positivity)]

/-- The executable test accepts exactly when both error radii fit. -/
theorem accept_iff :
    accept h e b tol ↔ 0 ≤ e ∧ 0 ≤ tol ∧ e < h.xx ∧ 0 < lower h e ∧
      radius (-h.xy) e (budget h e) (lower h e) b ≤ tol ∧
      radius h.xx e (budget h e) (lower h e) b ≤ tol := by
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  refine and_congr_right fun he => and_congr_right fun ht => and_congr_right fun _ =>
    and_congr_right fun hl => ?_
  rw [fits_iff he (budget_nonneg h he) hl ht, fits_iff he (budget_nonneg h he) hl ht]


/-- A negative budget or tolerance, a failed positivity guard or either
radius strictly exceeding tolerance is exactly the refusal condition. -/
theorem refusal_iff :
    estimateResponse h s e b tol = none ↔ e < 0 ∨ tol < 0 ∨ h.xx ≤ e ∨ lower h e ≤ 0 ∨
      tol < radius (-h.xy) e (budget h e) (lower h e) b ∨
      tol < radius h.xx e (budget h e) (lower h e) b := by
  simp [estimateResponse, accept_iff, imp_iff_not_or]

/-- No accepted branch divides by zero, independently of the accuracy
assumption on the measured Hessian. -/
theorem safe (ok : accept h e b tol) : 0 < h.xx ∧ 0 < det h := by
  obtain ⟨he, _, ha, hl, _⟩ := accept_iff.mp ok
  unfold lower at hl
  exact ⟨lt_of_le_of_lt he ha, by linarith [budget_nonneg h he]⟩

private theorem inv_error {T D E L : ℝ} (hL : 0 < L)
    (ht : L ≤ T) (hd : L ≤ D) (herr : |T - D| ≤ E) :
    |(√T)⁻¹ - (√D)⁻¹| ≤ E / (2 * L * √L) := by
  have ht0 := hL.trans_le ht
  have hd0 := hL.trans_le hd
  have st := Real.sqrt_pos.mpr ht0
  have sd := Real.sqrt_pos.mpr hd0
  have sl := Real.sqrt_pos.mpr hL
  have hst := Real.sqrt_le_sqrt ht
  have hsd := Real.sqrt_le_sqrt hd
  have denom : 2 * L * √L ≤ √T * √D * (√T + √D) := by
    calc
      2 * L * √L = √L * √L * (√L + √L) := by rw [Real.mul_self_sqrt hL.le]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul hst hsd sl.le st.le) (add_le_add hst hsd)
        (by positivity) (by positivity)
  have eq : (√T)⁻¹ - (√D)⁻¹ = (D - T) / (√T * √D * (√T + √D)) := by
    rw [eq_div_iff (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt ht0.le, Real.sq_sqrt hd0.le]
  rw [eq, abs_div, abs_of_pos (show 0 < √T * √D * (√T + √D) by positivity), abs_sub_comm]
  exact div_le_div₀ ((abs_nonneg _).trans herr) herr (by positivity) denom

/-- Enclosure of either response component before testing a tolerance. -/
theorem component_error {q q' T D E L : ℝ} (hs : |s| = 1) (hL : 0 < L)
    (ht : L ≤ T) (hd : L ≤ D) (herr : |T - D| ≤ E) (hq : |q' - q| ≤ e) :
    |s * b * (q' / √T) - s * b * (q / √D)| ≤ radius q e E L b := by
  rw [← mul_sub, abs_mul, abs_mul, hs, one_mul, radius]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [show q' / √T - q / √D = (q' - q) / √T + q * ((√T)⁻¹ - (√D)⁻¹) by
    simp only [div_eq_mul_inv]; ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div₀ ((abs_nonneg _).trans hq) hq (Real.sqrt_pos.mpr hL) (Real.sqrt_le_sqrt ht)
  · rw [abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (inv_error hL ht hd herr) (abs_nonneg q)

/-- A returned estimate encloses both true components within tolerance.
The true and estimated responses use the same exact `s` and `b`. -/
theorem enclosure {v : ℝ × ℝ} (w : Within h t e) (hs : |s| = 1)
    (ok : estimateResponse h s e b tol = some v) :
    0 < t.xx ∧ 0 < det t ∧
    |(response t s b).1 - v.1| ≤ tol ∧ |(response t s b).2 - v.2| ≤ tol := by
  unfold estimateResponse at ok
  split at ok
  · rename_i guard
    obtain ⟨he, _, ha, hl, bx, by'⟩ := accept_iff.mp guard
    have dp := positive w ha hl
    have hh : lower h e ≤ det h := sub_le_self _ (budget_nonneg h he)
    have ht : lower h e ≤ det t := by
      unfold lower
      linarith [(abs_le.mp (det_error w)).1]
    have hxy : |-t.xy - -h.xy| ≤ e := by
      rw [neg_sub_neg, abs_sub_comm]
      exact w.2.1
    obtain rfl := Option.some.inj ok
    exact ⟨dp.1, dp.2, (component_error hs hl ht hh (det_error w) hxy).trans bx,
      (component_error hs hl ht hh (det_error w) w.1).trans by'⟩
  · contradiction

/-- A nonzero entry error fits on a well-conditioned patch. A nearly
singular patch with a still positive estimated determinant fails. -/
theorem examples :
    accept (R := ℚ) ⟨2, -1, 4⟩ (1/100) 1 (1/10) = true ∧
    accept (R := ℚ) ⟨1, 0, 1/1000⟩ (1/100) 1 (1/10) = false ∧
    accept (R := ℚ) ⟨2, 0, 2⟩ 0 (-1) 0 = true := by
  norm_num [accept, fits, lower, budget, det]

/-- Exact rational and real decisions agree, including at equality. -/
theorem accept_rat (m : Hessian ℚ) (δ v r : ℚ) :
    accept m δ v r = accept (R := ℝ) ⟨m.xx, m.xy, m.yy⟩ δ v r := by
  rw [Bool.eq_iff_iff]
  simp only [accept, fits, lower, budget, det, Bool.and_eq_true]
  norm_cast

private theorem fits_scale {k : ℝ} (hk : 0 < k) (q e E L b tol : ℝ) :
    fits (k * q) (k * e) (k ^ 2 * E) (k ^ 2 * L) b tol = fits q e E L b tol := by
  rw [Bool.eq_iff_iff, fits, fits, decide_eq_true_eq, decide_eq_true_eq,
    abs_mul k q, abs_of_pos hk]
  rw [show (|b| * (2 * (k * e) * (k ^ 2 * L) + k * |q| * (k ^ 2 * E))) ^ 2 =
    k ^ 6 * (|b| * (2 * e * L + |q| * E)) ^ 2 by ring,
    show (2 * tol * (k ^ 2 * L)) ^ 2 * (k ^ 2 * L) =
    k ^ 6 * ((2 * tol * L) ^ 2 * L) by ring, mul_le_mul_iff_right₀ (pow_pos hk 6)]

/-- Changing density units leaves the decision unchanged when the entry
errors are expressed in the same new units. -/
theorem accept_scale {k : ℝ} (hk : 0 < k) (m : Hessian ℝ) (e b tol : ℝ) :
    accept ⟨k * m.xx, k * m.xy, k * m.yy⟩ (k * e) b tol = accept m e b tol := by
  let n : Hessian ℝ := ⟨k * m.xx, k * m.xy, k * m.yy⟩
  have hE : budget n (k * e) = k ^ 2 * budget m e := by
    simp only [budget, n, abs_mul, abs_of_pos hk]
    ring
  have hL : lower n (k * e) = k ^ 2 * lower m e := by
    unfold lower
    rw [hE]
    simp only [det, n]
    ring
  change accept n (k * e) b tol = _
  unfold accept
  rw [hE, hL, show -n.xy = k * (-m.xy) by simp [n], show n.xx = k * m.xx by rfl,
    fits_scale hk, fits_scale hk]
  simp only [mul_lt_mul_iff_right₀ hk, mul_nonneg_iff_of_pos_left hk,
    mul_pos_iff_of_pos_left (pow_pos hk 2)]

end QMKitChecks.FluidResponse
