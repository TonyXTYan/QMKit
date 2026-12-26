import QMKitChecks.FluidCore

/-!
# Auditing a rounded core response

Replay the scalar operations in `lean/bridge/core_response.py`. Each machine
operation may round arbitrarily or fail. Enclose its exact counterpart using
the residual at the returned value and the radii of the operands. In particular
a square root is checked by squaring the returned value.

The residuals, radii and comparisons in the audit use exact arithmetic. A
rational checker can use the exact fractions represented by the inputs and
the machine results. The unguarded floating-point evaluation by itself has
no such guarantee. A backend must faithfully report each operation, including
failures, and must use the indicated order without fusing operations.

The input entries, sign, perturbation, tolerance and error allowance are
the supplied finite values. The allowance must already cover measurement,
centring and any rounding before these entries reach the guard.
-/

namespace QMKitChecks.FluidResponseRound
open FluidCurvature FluidResponse

/-- A finite result is returned as its represented value. Report overflow and
non-finite results as `none`. Underflow, even to zero, is allowed. -/
structure Machine (R : Type*) where
  round : R → Option R
  root : R → Option R

/-- The central value is the result of the machine operation. The radius
bounds its distance to the result with rounding removed throughout. -/
structure Ball (R : Type*) where
  val : R
  rad : R
  valid : Bool
  deriving Repr

namespace Ball

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def point (v : R) : Ball R := ⟨v, 0, true⟩

def failed : Ball R := ⟨0, 0, false⟩

def lo (a : Ball R) := a.val - a.rad

def hi (a : Ball R) := a.val + a.rad

variable (m : Machine R)

private def rounded (v r : R) : Ball R :=
  match m.round v with
  | none => failed
  | some w => ⟨w, r + |v - w|, true⟩

def plus (a b : Ball R) : Ball R :=
  if a.valid && b.valid then rounded m (a.val + b.val) (a.rad + b.rad) else failed

def minus (a b : Ball R) : Ball R :=
  if a.valid && b.valid then rounded m (a.val - b.val) (a.rad + b.rad) else failed

def times (a b : Ball R) : Ball R :=
  if a.valid && b.valid then
    rounded m (a.val * b.val) ((|a.val| + a.rad) * b.rad + a.rad * |b.val|)
  else failed

/-- For a machine quotient `q`, bound the residual of the equation `x = q y`.
The divisor must have a strictly positive lower endpoint. -/
def divide (a b : Ball R) : Ball R :=
  if a.valid ∧ b.valid ∧ 0 < b.lo ∧ 0 < b.val then
    match m.round (a.val / b.val) with
    | none => failed
    | some q => ⟨q, (a.rad + |a.val - q * b.val| + |q| * b.rad) / b.lo, true⟩
  else failed

/-- Require a positive argument interval and a positive returned root.
The denominator in the difference of squares is at least that root. -/
def sqrt (a : Ball R) : Ball R :=
  if a.valid ∧ 0 < a.lo ∧ 0 < a.val then
    match m.root a.val with
    | none => failed
    | some r => if 0 < r then ⟨r, (a.rad + |a.val - r ^ 2|) / r, true⟩ else failed
  else failed

end

/-- No accuracy claim is made for an invalid result. -/
def Covers (a : Ball ℝ) (x : ℝ) : Prop := a.valid → |x - a.val| ≤ a.rad

variable {a b : Ball ℝ} {x y : ℝ}

theorem Covers.bounds (ha : a.Covers x) (ok : a.valid) : a.lo ≤ x ∧ x ≤ a.hi := by
  have h := abs_le.mp (ha ok)
  unfold lo hi
  constructor <;> linarith

theorem point_covers (x : ℝ) : (point x).Covers x := by
  simp [Covers, point]

private theorem failed_covers (x : ℝ) : failed.Covers x := by simp [Covers, failed]

variable (m : Machine ℝ)

private theorem rounded_covers {v r : ℝ} (h : |x - v| ≤ r) : (rounded m v r).Covers x := by
  unfold rounded
  split
  · exact failed_covers _
  · rename_i w _
    exact fun _ => (abs_sub_le x v w).trans (add_le_add_left h _)

theorem Covers.plus (ha : a.Covers x) (hb : b.Covers y) :
    (a.plus m b).Covers (x + y) := by
  unfold Ball.plus
  split
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨va, vb⟩ := ok
    apply rounded_covers
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (ha va) (hb vb))
  · exact failed_covers _

theorem Covers.minus (ha : a.Covers x) (hb : b.Covers y) :
    (a.minus m b).Covers (x - y) := by
  unfold Ball.minus
  split
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨va, vb⟩ := ok
    apply rounded_covers
    rw [sub_sub_sub_comm]
    exact (abs_sub _ _).trans (add_le_add (ha va) (hb vb))
  · exact failed_covers _

theorem Covers.times (ha : a.Covers x) (hb : b.Covers y) :
    (a.times m b).Covers (x * y) := by
  unfold Ball.times
  split
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨va, vb⟩ := ok
    apply rounded_covers
    have hx : |x| ≤ |a.val| + a.rad := by
      have p := abs_sub_le x a.val 0
      rw [sub_zero, sub_zero] at p
      linarith [ha va]
    rw [show x*y - a.val*b.val = x*(y-b.val) + (x-a.val)*b.val by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hx (hb vb) (abs_nonneg _) ((abs_nonneg _).trans hx))
      (mul_le_mul_of_nonneg_right (ha va) (abs_nonneg _))
  · exact failed_covers _

theorem Covers.divide (ha : a.Covers x) (hb : b.Covers y) :
    (a.divide m b).Covers (x / y) := by
  unfold Ball.divide
  split
  · rename_i ok
    obtain ⟨va, vb, hl, _⟩ := ok
    have hy := (hb.bounds vb).1
    have py := hl.trans_le hy
    split
    · exact failed_covers _
    · rename_i q _
      intro _
      change |x / y - q| ≤ (a.rad + |a.val - q * b.val| + |q| * b.rad) / b.lo
      rw [div_sub' py.ne', mul_comm y q, abs_div, abs_of_pos py]
      have h : |x - q*y| ≤ a.rad + |a.val - q*b.val| + |q| * b.rad := by
        refine (abs_sub_le x (q*b.val) (q*y)).trans (add_le_add ?_ ?_)
        · exact (abs_sub_le _ a.val _).trans (add_le_add_left (ha va) _)
        · rw [← mul_sub, abs_mul, abs_sub_comm]
          exact mul_le_mul_of_nonneg_left (hb vb) (abs_nonneg _)
      exact div_le_div₀ ((abs_nonneg _).trans h) h hl hy
  · exact failed_covers _

theorem Covers.sqrt (ha : a.Covers x) : (a.sqrt m).Covers (√x) := by
  unfold Ball.sqrt
  split
  · rename_i ok
    obtain ⟨va, hl, _⟩ := ok
    have px := hl.trans_le (ha.bounds va).1
    split
    · exact failed_covers _
    · rename_i r _
      split
      · rename_i pr
        intro _
        change |√x - r| ≤ (a.rad + |a.val - r^2|) / r
        rw [le_div_iff₀ pr]
        calc
          _ ≤ |√x - r| * (√x + r) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)
          _ = |x - r^2| := by
            rw [← abs_of_pos (show 0 < √x + r by positivity), ← abs_mul,
              mul_comm, ← sq_sub_sq, Real.sq_sqrt px.le]
          _ ≤ _ := (abs_sub_le x a.val (r^2)).trans (add_le_add_left (ha va) _)
      · exact failed_covers _
  · exact failed_covers _

end Ball

open Ball

inductive Verdict where
  | accept
  | reject
  | uncertain
  deriving Repr, DecidableEq

/-- The lower determinant margin, two error bounds and two components. -/
structure Audit (R : Type*) where
  margin : Ball R
  rx : Ball R
  ry : Ball R
  vx : Ball R
  vy : Ball R
  deriving Repr

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
variable (m : Machine R)

private def determinant (h : Hessian R) : Ball R :=
  minus m (times m (point h.xx) (point h.yy)) (times m (point h.xy) (point h.xy))

private def allowance (h : Hessian R) (e : R) : Ball R :=
  let a := plus m (plus m (point |h.xx|) (point |h.yy|)) (times m (point 2) (point |h.xy|))
  plus m (times m a (point e)) (times m (times m (point 2) (point e)) (point e))

private def errorBound (q e b : R) (E L : Ball R) : Ball R :=
  let adjustment := divide m (divide m (times m (point |q|) E) L) (point 2)
  divide m (times m (point |b|) (plus m (point e) adjustment)) (Ball.sqrt m L)

private def component (q s b : R) (D : Ball R) : Ball R :=
  divide m (times m (times m (point s) (point b)) (point q)) (Ball.sqrt m D)

/-- Replay the operations from finite represented inputs. Sign changes,
absolute values and the constant 2 are exact. -/
def evaluate (h : Hessian R) (e s b : R) : Audit R :=
  let D := determinant m h
  let E := allowance m h e
  let L := minus m D E
  ⟨L, errorBound m (-h.xy) e b E L, errorBound m h.xx e b E L,
    component m (-h.xy) s b D, component m h.xx s b D⟩

/-- Charge the larger rounding allowance to both reported components. -/
def Audit.loss (a : Audit R) := max a.vx.rad a.vy.rad

def Audit.ready (a : Audit R) : Bool :=
  a.margin.valid && a.rx.valid && a.ry.valid && a.vx.valid && a.vy.valid

/-- A conclusive rejection concerns the exact guard. If the guard might
accept, but the rounded answer might miss the tolerance, abstain. -/
def judge (a : Audit R) (xx e s tol : R) : Verdict :=
  if |s| ≠ 1 then .uncertain
  else if e < 0 ∨ tol < 0 ∨ xx ≤ e then .reject
  else if ¬a.margin.valid then .uncertain
  else if a.margin.hi ≤ 0 then .reject
  else if a.margin.lo ≤ 0 ∨ ¬a.ready then .uncertain
  else if tol < a.rx.lo ∨ tol < a.ry.lo then .reject
  else if a.rx.hi + a.loss ≤ tol ∧ a.ry.hi + a.loss ≤ tol then .accept
  else .uncertain

def assess (h : Hessian R) (e s b tol : R) : Verdict :=
  judge (evaluate m h e s b) h.xx e s tol

/-- Map a missing or non-finite input tuple to `none` before arithmetic. -/
def auditInput (input : Option (Hessian R × R × R × R × R)) : Verdict :=
  match input with
  | none => .uncertain
  | some (h, e, s, b, tol) => assess m h e s b tol

end

section
variable (m : Machine ℝ) (h : Hessian ℝ) (e s b : ℝ)

private theorem determinant_covers : (determinant m h).Covers (det h) := by
  rw [det, sq]
  exact ((point_covers _).times m (point_covers _)).minus m
    ((point_covers _).times m (point_covers _))

private theorem allowance_covers : (allowance m h e).Covers (budget h e) := by
  rw [budget, sq, ← mul_assoc 2 e e]
  exact ((((point_covers _).plus m (point_covers _)).plus m
      ((point_covers _).times m (point_covers _))).times m (point_covers _)).plus m
    (((point_covers _).times m (point_covers _)).times m (point_covers _))

theorem margin_covers : (evaluate m h e s b).margin.Covers (lower h e) :=
  (determinant_covers m h).minus m (allowance_covers m h e)

private theorem error_covers (q : ℝ) {E L : Ball ℝ} {u v : ℝ}
    (he : E.Covers u) (hl : L.Covers v) :
    (errorBound m q e b E L).Covers (radius q e u v b) := by
  have h1 := (((point_covers |q|).times m he).divide m hl).divide m (point_covers 2)
  have h2 := ((point_covers |b|).times m ((point_covers e).plus m h1)).divide m (hl.sqrt m)
  have eq : radius q e u v b = |b| * (e + |q| * u / v / 2) / √v := by
    simp only [radius, div_eq_mul_inv, mul_inv]
    ring
  rw [eq]
  exact h2

theorem radii_cover :
    (evaluate m h e s b).rx.Covers (radius (-h.xy) e (budget h e) (lower h e) b) ∧
    (evaluate m h e s b).ry.Covers (radius h.xx e (budget h e) (lower h e) b) :=
  ⟨error_covers m e b _ (allowance_covers m h e) (margin_covers m h e s b),
   error_covers m e b _ (allowance_covers m h e) (margin_covers m h e s b)⟩

theorem velocities_cover :
    (evaluate m h e s b).vx.Covers (response h s b).1 ∧
    (evaluate m h e s b).vy.Covers (response h s b).2 := by
  have cover (q : ℝ) : (component m q s b (determinant m h)).Covers (s * b * (q / √(det h))) := by
    rw [← mul_div_assoc]
    exact (((point_covers s).times m (point_covers b)).times m (point_covers q)).divide m
      ((determinant_covers m h).sqrt m)
  exact ⟨cover _, cover _⟩

end

section
variable {m : Machine ℝ} {h t : Hessian ℝ} {e s b tol : ℝ} {a : Audit ℝ} {xx : ℝ}

private theorem ready_valid (ha : a.ready) :
    a.margin.valid ∧ a.rx.valid ∧ a.ry.valid ∧ a.vx.valid ∧ a.vy.valid := by
  simpa only [Audit.ready, Bool.and_eq_true, and_assoc] using ha

private theorem accept_data (ok : judge a xx e s tol = .accept) :
    |s| = 1 ∧ 0 ≤ e ∧ e < xx ∧ 0 < a.margin.lo ∧ a.ready ∧
    a.rx.hi + a.loss ≤ tol ∧ a.ry.hi + a.loss ≤ tol := by
  unfold judge at ok
  split_ifs at ok with hs hi hm hn hl hr hp
  simp only [not_or, not_lt, not_le, not_not] at hi hl
  exact ⟨not_not.mp hs, hi.1, hi.2.2, hl.1, hl.2, hp⟩

/-- An ambiguous denominator or a failed operation never yields an
acceptance. This includes a machine square root that underflows to zero. -/
theorem uncertain (hs : |s| = 1) (he : 0 ≤ e) (ht : 0 ≤ tol) (hx : e < xx)
    (hm : a.margin.valid → 0 < a.margin.hi)
    (bad : a.margin.lo ≤ 0 ∨ ¬a.ready) : judge a xx e s tol = .uncertain := by
  have hi : ¬(e < 0 ∨ tol < 0 ∨ xx ≤ e) := by
    simp only [not_or, not_lt, not_le]
    exact ⟨he, ht, hx⟩
  by_cases vm : a.margin.valid
  · simp [judge, hs, hi, vm, not_le.mpr (hm vm)]
    intro hl ha
    exact False.elim (bad.elim (not_le.mpr hl) (fun n => n ha))
  · simp [judge, hs, hi, vm]

/-- A conclusive acceptance leaves room for the final rounding of both
velocity components. The margin and these radii are computed by the audit. -/
theorem accepted (ok : assess m h e s b tol = .accept) :
    let a := evaluate m h e s b
    |s| = 1 ∧ accept h e b tol ∧ accept h e b (tol - a.loss) ∧
    |(response h s b).1 - a.vx.val| ≤ a.loss ∧
    |(response h s b).2 - a.vy.val| ≤ a.loss := by
  let g := evaluate m h e s b
  obtain ⟨hs, he, hx, hl, hr, tx, ty⟩ := accept_data ok
  obtain ⟨vm, vx, vy, wx, wy⟩ := ready_valid hr
  have pos := hl.trans_le ((margin_covers m h e s b).bounds vm).1
  obtain ⟨cx, cy⟩ := radii_cover m h e s b
  have rx := ((cx.bounds vx).2).trans (le_sub_iff_add_le.mpr tx)
  have ry := ((cy.bounds vy).2).trans (le_sub_iff_add_le.mpr ty)
  have hn : 0 ≤ radius h.xx e (budget h e) (lower h e) b := by
    have := budget_nonneg h he
    unfold radius
    positivity
  have ht := hn.trans ry
  obtain ⟨dx, dy⟩ := velocities_cover m h e s b
  have mx := (dx wx).trans (le_max_left _ g.vy.rad)
  have my := (dy wy).trans (le_max_right g.vx.rad _)
  have less : tol - g.loss ≤ tol := sub_le_self _ ((abs_nonneg _).trans mx)
  refine ⟨hs, accept_iff.mpr ?_, accept_iff.mpr ⟨he, ht, hx, pos, rx, ry⟩, mx, my⟩
  exact ⟨he, ht.trans less, hx, pos, rx.trans less, ry.trans less⟩

/-- Conclusive refusal means that even the original real guard fails.
No inference of this kind is made when the verdict is uncertain. -/
theorem rejected (no : assess m h e s b tol = .reject) : accept h e b tol = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨he, ht, hx, hl, cx, cy⟩ := accept_iff.mp ok
  unfold assess judge at no
  split_ifs at no with hs hi hm hn hd hr hp
  · rcases hi with hi | hi | hi <;> linarith
  · have hi := ((margin_covers m h e s b).bounds hm).2
    exact (not_lt.mpr hn) (hl.trans_le hi)
  · obtain ⟨_, vx, vy, _⟩ := ready_valid (not_not.mp (not_or.mp hd).2)
    obtain ⟨rx, ry⟩ := radii_cover m h e s b
    rcases hr with h1 | h2
    · exact (not_lt.mpr (((rx.bounds vx).1).trans cx)) h1
    · exact (not_lt.mpr (((ry.bounds vy).1).trans cy)) h2

/-- Both true components are within the requested tolerance of the
machine values. The allowance `e` must cover all three input errors. -/
theorem rounded_enclosure (w : Within h t e) (ok : assess m h e s b tol = .accept) :
    let a := evaluate m h e s b
    0 < t.xx ∧ 0 < det t ∧
    |(response t s b).1 - a.vx.val| ≤ tol ∧ |(response t s b).2 - a.vy.val| ≤ tol := by
  obtain ⟨hs, _, hg, dx, dy⟩ := accepted ok
  have returned : estimateResponse h s e b (tol - (evaluate m h e s b).loss) =
      some (response h s b) := by rw [estimateResponse, ite_eq_left hg]
  obtain ⟨hx, hd, bx, by'⟩ := enclosure w hs returned
  exact ⟨hx, hd, (abs_sub_le _ _ _).trans ((add_le_add bx dx).trans_eq (sub_add_cancel _ _)),
    (abs_sub_le _ _ _).trans ((add_le_add by' dy).trans_eq (sub_add_cancel _ _))⟩

end

/-! ### Exact rational replay -/

section
variable (m : Machine ℚ)

/-- Lift a rational machine to the reals. The extension off the rationals
is immaterial since every call in this replay has a rational argument. -/
noncomputable def Machine.real : Machine ℝ where
  round x := (m.round (Function.invFun ((↑) : ℚ → ℝ) x)).map (↑)
  root x := (m.root (Function.invFun ((↑) : ℚ → ℝ) x)).map (↑)

private theorem back (x : ℚ) : Function.invFun ((↑) : ℚ → ℝ) x = x := by
  apply Function.leftInverse_invFun
  exact Rat.cast_injective

private theorem round_real (x : ℚ) :
    m.real.round x = (m.round x).map (↑) := by simp [Machine.real, back]

private theorem root_real (x : ℚ) :
    m.real.root x = (m.root x).map (↑) := by simp [Machine.real, back]

def Ball.real (a : Ball ℚ) : Ball ℝ := ⟨a.val, a.rad, a.valid⟩

def Audit.real (a : Audit ℚ) : Audit ℝ :=
  ⟨a.margin.real, a.rx.real, a.ry.real, a.vx.real, a.vy.real⟩

private theorem rounded_real (v r : ℚ) :
    rounded m.real v r = (rounded m v r).real := by
  rw [rounded, round_real, rounded]
  cases m.round v <;> simp [Ball.real, failed]

private theorem point_real (x : ℚ) : point (x : ℝ) = (point x).real := by
  simp [point, Ball.real]

private theorem plus_real (a b : Ball ℚ) :
    plus m.real a.real b.real = (plus m a b).real := by
  unfold plus
  change (if a.valid && b.valid then rounded m.real ((a.val : ℝ) + b.val)
    ((a.rad : ℝ) + b.rad) else failed) = _
  rw [← Rat.cast_add, ← Rat.cast_add, rounded_real]
  split <;> simp [Ball.real, failed]

private theorem minus_real (a b : Ball ℚ) :
    minus m.real a.real b.real = (minus m a b).real := by
  unfold minus
  change (if a.valid && b.valid then rounded m.real ((a.val : ℝ) - b.val)
    ((a.rad : ℝ) + b.rad) else failed) = _
  rw [← Rat.cast_sub, ← Rat.cast_add, rounded_real]
  split <;> simp [Ball.real, failed]

private theorem times_real (a b : Ball ℚ) :
    times m.real a.real b.real = (times m a b).real := by
  unfold times
  change (if a.valid && b.valid then rounded m.real ((a.val : ℝ) * b.val)
    ((|(a.val : ℝ)| + a.rad) * b.rad + a.rad * |(b.val : ℝ)|) else failed) = _
  rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_add, ← Rat.cast_mul,
      ← Rat.cast_mul, ← Rat.cast_mul, ← Rat.cast_add, rounded_real]
  split <;> simp [Ball.real, failed]

private theorem divide_real (a b : Ball ℚ) :
    divide m.real a.real b.real = (divide m a b).real := by
  unfold divide lo Ball.real
  simp only [← Rat.cast_sub, ← Rat.cast_div, Rat.cast_pos, round_real]
  split
  · cases m.round (a.val / b.val) <;> simp [failed]
  · simp [failed]

private theorem sqrt_real (a : Ball ℚ) :
    Ball.sqrt m.real a.real = (Ball.sqrt m a).real := by
  unfold Ball.sqrt lo Ball.real
  simp only [← Rat.cast_sub, Rat.cast_pos, root_real]
  split
  · cases m.root a.val
    · simp [failed]
    · simp only [Option.map_some, Rat.cast_pos]
      split <;> simp [failed]
  · simp [failed]

end

/-- All centres, radii and validity flags in the rational replay transfer
to the real-valued model in `rounded_enclosure`. -/
theorem evaluate_rat (m : Machine ℚ) (h : Hessian ℚ) (e s b : ℚ) :
    evaluate m.real ⟨h.xx, h.xy, h.yy⟩ e s b = (evaluate m h e s b).real := by
  have two : point (2 : ℝ) = (point (2 : ℚ)).real := by simpa using point_real 2
  simp only [evaluate, determinant, allowance, errorBound, component, Audit.real,
    ← Rat.cast_abs, ← Rat.cast_neg, point_real, two, plus_real, minus_real, times_real,
    divide_real, sqrt_real]

private theorem judge_rat (a : Audit ℚ) (xx e s tol : ℚ) :
    judge a.real xx e s tol = judge a xx e s tol := by
  simp only [judge, Audit.real, Ball.real, Audit.ready, Audit.loss, lo, hi]
  norm_cast

/-- The exact three-way decision can be taken on rational numbers. -/
theorem assess_rat (m : Machine ℚ) (h : Hessian ℚ) (e s b tol : ℚ) :
    assess m.real ⟨h.xx, h.xy, h.yy⟩ e s b tol = assess m h e s b tol := by
  unfold assess
  rw [evaluate_rat]
  exact judge_rat _ _ _ _ _

/-- The traces below exercise an exact acceptance, a strict refusal,
uncertain rounding at the tolerance boundary and a failed operation. -/
theorem examples :
    let exactOne : Machine ℚ := ⟨some, fun _ => some 1⟩
    let inexact : Machine ℚ := ⟨some, fun _ => some (101/100)⟩
    let overflow : Machine ℚ := ⟨fun _ => none, some⟩
    assess exactOne ⟨1, 0, 1⟩ 0 1 2 0 = .accept ∧
    assess exactOne ⟨1, 1, 1⟩ 0 1 2 1 = .reject ∧
    assess inexact ⟨1, 0, 1⟩ 0 1 2 0 = .uncertain ∧
    assess overflow ⟨1, 0, 1⟩ 0 1 2 1 = .uncertain ∧
    auditInput exactOne none = .uncertain := by decide +kernel

/-- When the nine represented samples are available, charge the exact
difference between the stencil and the three entries sent to the guard.
This works for any implementation of the stencil. -/
def required {R : Type*} [Field R] [LinearOrder R] (exactH stored : Hessian R) (base : R) : R :=
  base + max |exactH.xx - stored.xx| (max |exactH.xy - stored.xy| |exactH.yy - stored.yy|)

theorem required_rat (a h : Hessian ℚ) (b : ℚ) :
    required (R := ℝ) ⟨a.xx,a.xy,a.yy⟩ ⟨h.xx,h.xy,h.yy⟩ b = (↑(required a h b) : ℝ) := by
  simp [required]

open FluidCore in
theorem stored_within {clean seen : Pixel → ℝ} {centre mesh stored t : Hessian ℝ}
    {hx hy η err e : ℝ} (px : 0 < hx) (py : 0 < hy)
    (data : ∀ i, |clean i - seen i| ≤ η)
    (grid : Consistent clean hx hy centre mesh) (off : Within centre t err)
    (budget : required (stencil hx hy seen) stored (FluidCore.allowance hx hy η err mesh) ≤ e) :
    Within stored t e := by
  obtain ⟨x,y,z⟩ := within_patch px py data grid off
  refine ⟨(abs_sub_le _ _ _).trans ((add_le_add x (le_max_left _ _)).trans budget),
    (abs_sub_le _ _ _).trans ((add_le_add y ?_).trans budget),
    (abs_sub_le _ _ _).trans ((add_le_add z ?_).trans budget)⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end QMKitChecks.FluidResponseRound
