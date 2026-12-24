/-
The closed forms of QMKit's `feedback.oscillator`: where the filter settles, the force and its price, and the step.
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# An oscillator that is watched and steered

The state is Gaussian: two means and the variances `X`, `P` and the covariance `C`. Every definition here is the line of
`python/qmkit/feedback.py` with the same name. That the means and variances obey the equations below is not proved: it is
derived from the master equation with SymPy, in `tests/symbolic/feedback.py`.

* `Atom.settled`, `Atom.settled_unique` : `variances` stand still under the filter, and nothing else with `X ≥ 0` does.
* `Atom.purity_eq`, `Atom.settled_physical` : `purity` is `ħ/2√det`, and the variances are allowed.
* `Atom.floor_le` : no force at all holds a mean energy below `floor`.
* `Atom.wander_rests`, `Atom.wander_unique`, `Atom.loop_stable` : the loop is stable and `wander` is where it ends.
* `Atom.control_is_best` : at one price on the force squared, no force does better than `control`.
* `Atom.after_physical` : a step of the filter of any length turns an allowed state into an allowed one.
-/

namespace QMKitChecks.Feedback

open Real MeasureTheory

/-- What `feedback.oscillator` is given. -/
structure Atom where
  (strength efficiency heating omega m hbar : ℝ)
  strength_pos : 0 < strength
  efficiency_pos : 0 < efficiency
  efficiency_le : efficiency ≤ 1
  heating_nonneg : 0 ≤ heating
  omega_pos : 0 < omega
  m_pos : 0 < m
  hbar_pos : 0 < hbar

namespace Atom

variable (A : Atom)

/-! ### Where the filter settles -/

/-- How fast `⟨p²⟩` grows. -/
def kick : ℝ := A.hbar ^ 2 * (A.strength + A.heating)

/-- One over the density of the record's noise. -/
def seen : ℝ := 4 * A.efficiency * A.strength

def spring : ℝ := A.m * A.omega ^ 2

noncomputable def xp : ℝ := A.kick / (A.spring + √(A.spring ^ 2 + A.seen * A.kick))

noncomputable def xx : ℝ := √(2 * A.xp / (A.seen * A.m))

noncomputable def pp : ℝ := A.m * A.xx * (A.spring + A.seen * A.xp)

noncomputable def purity : ℝ := √(A.efficiency * A.strength / (A.strength + A.heating))

noncomputable def floor : ℝ := A.spring * A.xx + A.seen * A.xx * A.xp / 2 + A.omega * A.xp

lemma kick_pos : 0 < A.kick :=
  mul_pos (pow_pos A.hbar_pos 2) (add_pos_of_pos_of_nonneg A.strength_pos A.heating_nonneg)

lemma seen_pos : 0 < A.seen :=
  mul_pos (mul_pos (by norm_num) A.efficiency_pos) A.strength_pos

lemma spring_pos : 0 < A.spring := mul_pos A.m_pos (pow_pos A.omega_pos 2)

lemma xp_pos : 0 < A.xp :=
  div_pos A.kick_pos (add_pos_of_pos_of_nonneg A.spring_pos (sqrt_nonneg _))

lemma xx_pos : 0 < A.xx :=
  sqrt_pos.2 (div_pos (mul_pos two_pos A.xp_pos) (mul_pos A.seen_pos A.m_pos))

lemma pp_pos : 0 < A.pp :=
  mul_pos (mul_pos A.m_pos A.xx_pos) (add_pos A.spring_pos (mul_pos A.seen_pos A.xp_pos))

/-- The comment in the code: `4ηk·xp² + 2mω²·xp = ħ²(k + heating)`. -/
lemma xp_eq : A.seen * A.xp ^ 2 + 2 * A.spring * A.xp = A.kick := by
  have hs := A.spring_pos
  have hr : 0 ≤ A.spring ^ 2 + A.seen * A.kick := by
    have := mul_pos A.seen_pos A.kick_pos; positivity
  have hq := sq_sqrt hr
  have hn := sqrt_nonneg (A.spring ^ 2 + A.seen * A.kick)
  unfold xp
  set r := √(A.spring ^ 2 + A.seen * A.kick)
  have hne : A.spring + r ≠ 0 := by positivity
  field_simp
  linear_combination -A.kick * hq

lemma xx_eq : A.seen * A.m * A.xx ^ 2 = 2 * A.xp := by
  have h : 0 < A.seen * A.m := mul_pos A.seen_pos A.m_pos
  have := A.xp_pos
  have := A.seen_pos.ne'
  have := A.m_pos.ne'
  unfold xx
  rw [sq_sqrt (by positivity)]
  field_simp

/-- The variances stand still: the right-hand sides of the Riccati equation vanish. -/
structure Rests (X P C : ℝ) : Prop where
  x : 2 * C / A.m - A.seen * X ^ 2 = 0
  p : -2 * A.spring * C + A.kick - A.seen * C ^ 2 = 0
  xp : P / A.m - A.spring * X - A.seen * X * C = 0

theorem settled : A.Rests A.xx A.pp A.xp := by
  have hm := A.m_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (-1 : ℝ) * A.xx_eq
  · linear_combination (-1 : ℝ) * A.xp_eq
  · unfold pp
    field_simp
    ring

/-- Nothing else with a variance of the place that is not negative stands still. -/
theorem settled_unique {X P C : ℝ} (hX : 0 ≤ X) (h : A.Rests X P C) :
    X = A.xx ∧ P = A.pp ∧ C = A.xp := by
  have hm := A.m_pos
  have hS := A.seen_pos
  have h1 : 2 * C = A.seen * A.m * X ^ 2 := by
    have := h.x; field_simp at this; linarith
  have hC0 : 0 ≤ C := by have : 0 ≤ A.seen * A.m * X ^ 2 := by positivity
                         linarith
  have hC : C = A.xp := by
    have h2 := h.p
    have h3 := A.xp_eq
    have h4 : (C - A.xp) * (A.seen * (C + A.xp) + 2 * A.spring) = 0 := by
      linear_combination (-1 : ℝ) * h2 - h3
    have h5 : 0 < A.seen * (C + A.xp) + 2 * A.spring := by
      have := A.xp_pos; have := A.spring_pos; positivity
    have := (mul_eq_zero.1 h4).resolve_right h5.ne'
    linarith
  have hXX : X = A.xx := by
    have h6 : A.seen * A.m * X ^ 2 = A.seen * A.m * A.xx ^ 2 := by rw [← h1, hC, A.xx_eq]
    have h7 := mul_left_cancel₀ (mul_pos hS hm).ne' h6
    exact (pow_left_inj₀ hX A.xx_pos.le two_ne_zero).1 h7
  refine ⟨hXX, ?_, hC⟩
  have h8 := h.xp
  have h9 := A.settled.xp
  rw [hXX, hC] at h8
  have : P / A.m = A.pp / A.m := by linarith
  exact (div_left_inj₀ hm.ne').1 this

lemma det_eq : A.xx * A.pp - A.xp ^ 2 = A.kick / A.seen := by
  have := A.seen_pos.ne'
  unfold pp
  field_simp
  linear_combination (A.spring + A.seen * A.xp) * A.xx_eq + A.xp_eq

/-- Uncertainty allows the state in which the filter settles. -/
theorem settled_physical : A.hbar ^ 2 / 4 ≤ A.xx * A.pp - A.xp ^ 2 := by
  rw [det_eq, le_div_iff₀ A.seen_pos]
  unfold kick seen
  have h1 : A.efficiency * A.strength ≤ A.strength + A.heating := by
    nlinarith [A.efficiency_le, A.strength_pos, A.heating_nonneg]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg A.hbar)]

/-- `purity` is that of a Gaussian state with these variances. -/
theorem purity_eq : A.purity = A.hbar / (2 * √(A.xx * A.pp - A.xp ^ 2)) := by
  have hK := A.kick_pos
  have hS := A.seen_pos
  have hh := A.hbar_pos
  have h0 : 0 < A.strength + A.heating := add_pos_of_pos_of_nonneg A.strength_pos A.heating_nonneg
  rw [det_eq, purity, sqrt_eq_iff_mul_self_eq (by have := A.efficiency_pos; have := A.strength_pos; positivity)
    (by positivity), div_mul_div_comm]
  have : (2 * √(A.kick / A.seen)) * (2 * √(A.kick / A.seen)) = 4 * (A.kick / A.seen) := by
    rw [mul_mul_mul_comm, mul_self_sqrt (by positivity)]; ring
  rw [this]
  have := A.efficiency_pos.ne'
  have := A.strength_pos.ne'
  unfold kick seen
  field_simp

/-! ### Any force at all

`x` and `p` are the estimated place and momentum and `u` the force, over all the runs of an experiment that has settled. The
force may depend on the record in any way. -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The means of `x²`, `p²` and `xp` stand still, stirred by the record and driven by `u`. -/
structure Steady (μ : Measure Ω) (x p u : Ω → ℝ) : Prop where
  place : 2 * (∫ i, x i * p i ∂μ) / A.m + A.seen * A.xx ^ 2 = 0
  momentum : 2 * (∫ i, p i * u i ∂μ) - 2 * A.spring * (∫ i, x i * p i ∂μ) + A.seen * A.xp ^ 2 = 0
  both : (∫ i, p i ^ 2 ∂μ) / A.m - A.spring * (∫ i, x i ^ 2 ∂μ) + (∫ i, x i * u i ∂μ)
    + A.seen * A.xx * A.xp = 0

/-- The mean energy: that of the estimates and that of what the filter does not know. -/
noncomputable def meanEnergy (μ : Measure Ω) (x p : Ω → ℝ) : ℝ :=
  ((∫ i, p i ^ 2 ∂μ) + A.pp) / (2 * A.m) + A.spring * ((∫ i, x i ^ 2 ∂μ) + A.xx) / 2

/-- No force holds the oscillator below `floor`, whatever it costs and however it is worked out. Only the first of the three
means has to stand still, and the force is not in it. -/
theorem floor_le {μ : Measure Ω} {x p : Ω → ℝ} (hx : MemLp x 2 μ) (hp : MemLp p 2 μ)
    (h : 2 * (∫ i, x i * p i ∂μ) / A.m + A.seen * A.xx ^ 2 = 0) :
    A.floor ≤ A.meanEnergy μ x p := by
  have hm := A.m_pos
  have hxp : Integrable (fun i => x i * p i) μ := hx.integrable_mul hp
  have h0 : 0 ≤ ∫ i, (p i + A.m * A.omega * x i) ^ 2 ∂μ := integral_nonneg fun i => sq_nonneg _
  have h1 : ∫ i, (p i + A.m * A.omega * x i) ^ 2 ∂μ = (∫ i, p i ^ 2 ∂μ)
      + 2 * A.m * A.omega * (∫ i, x i * p i ∂μ) + (A.m * A.omega) ^ 2 * ∫ i, x i ^ 2 ∂μ := by
    have e : ∀ i, (p i + A.m * A.omega * x i) ^ 2 = p i ^ 2 + (2 * A.m * A.omega * (x i * p i) + (A.m * A.omega) ^ 2 * x i ^ 2) :=
      fun i => by ring
    have i1 : Integrable (fun i => 2 * A.m * A.omega * (x i * p i)) μ := hxp.const_mul _
    have i2 : Integrable (fun i => (A.m * A.omega) ^ 2 * x i ^ 2) μ := hx.integrable_sq.const_mul _
    have i3 : Integrable (fun i => 2 * A.m * A.omega * (x i * p i) + (A.m * A.omega) ^ 2 * x i ^ 2) μ := i1.add i2
    simp only [e]
    rw [integral_add hp.integrable_sq i3, integral_add i1 i2, integral_const_mul, integral_const_mul, add_assoc]
  have h2 : (∫ i, x i * p i ∂μ) = -A.xp := by
    have h3 := A.xx_eq
    field_simp at h
    linarith
  rw [h1, h2] at h0
  have h4 : A.meanEnergy μ x p - A.floor = ((∫ i, p i ^ 2 ∂μ) + 2 * A.m * A.omega * -A.xp
      + (A.m * A.omega) ^ 2 * ∫ i, x i ^ 2 ∂μ) / (2 * A.m) := by
    unfold meanEnergy floor pp spring
    field_simp
    ring
  have : 0 ≤ A.meanEnergy μ x p - A.floor := by rw [h4]; positivity
  linarith

/-! ### The force `-gain·p - m·stiffness·x` -/

/-- `wander`: `b²` of the place, of the momentum, and the product of the two are `seen·xx²`, `seen·xp²` and `seen·xx·xp`. -/
noncomputable def wanderPP (g s : ℝ) : ℝ :=
  (A.seen * A.xp ^ 2 + A.m ^ 2 * (A.omega ^ 2 + s) * (A.seen * A.xx ^ 2)) / (2 * g)

noncomputable def wanderXX (g s : ℝ) : ℝ :=
  (A.wanderPP g s / A.m + g * A.m * (A.seen * A.xx ^ 2) / 2 + A.seen * A.xx * A.xp) / (A.m * (A.omega ^ 2 + s))

noncomputable def wanderXP : ℝ := -A.m * (A.seen * A.xx ^ 2) / 2

/-- `control(gain, stiffness).energy`. -/
noncomputable def energy (g s : ℝ) : ℝ :=
  (A.wanderPP g s + A.pp) / (2 * A.m) + A.m * A.omega ^ 2 * (A.wanderXX g s + A.xx) / 2

/-- The stiffness that `control` takes if it is given none. -/
noncomputable def usual (g : ℝ) : ℝ :=
  A.omega * g ^ 2 / (√(4 * A.omega ^ 2 + g ^ 2) + 2 * A.omega)

/-- The means of `x²`, `p²` and `xp` stand still under that force. -/
structure LoopRests (g s X P C : ℝ) : Prop where
  x : 2 * C / A.m + A.seen * A.xx ^ 2 = 0
  p : -2 * A.m * (A.omega ^ 2 + s) * C - 2 * g * P + A.seen * A.xp ^ 2 = 0
  xp : P / A.m - A.m * (A.omega ^ 2 + s) * X - g * C + A.seen * A.xx * A.xp = 0

theorem wander_rests {g s : ℝ} (hg : 0 < g) (hs : 0 < A.omega ^ 2 + s) :
    A.LoopRests g s (A.wanderXX g s) (A.wanderPP g s) A.wanderXP := by
  have hm := A.m_pos.ne'
  have hg' := hg.ne'
  have hs' := hs.ne'
  refine ⟨?_, ?_, ?_⟩
  · unfold wanderXP; field_simp; ring
  · unfold wanderXP wanderPP; field_simp; ring
  · unfold wanderXP wanderXX; field_simp; ring

theorem wander_unique {g s X P C : ℝ} (hg : 0 < g) (hs : 0 < A.omega ^ 2 + s) (h : A.LoopRests g s X P C) :
    X = A.wanderXX g s ∧ P = A.wanderPP g s ∧ C = A.wanderXP := by
  have hm := A.m_pos
  have w := A.wander_rests hg hs
  have hC : C = A.wanderXP := by
    have h1 : 2 * C / A.m = 2 * A.wanderXP / A.m := by linarith [h.x, w.x]
    field_simp at h1
    linarith
  have hP : P = A.wanderPP g s := by
    have h1 := h.p
    have h2 := w.p
    rw [hC] at h1
    have : g * P = g * A.wanderPP g s := by linarith
    exact mul_left_cancel₀ hg.ne' this
  refine ⟨?_, hP, hC⟩
  have h1 := h.xp
  have h2 := w.xp
  rw [hC, hP] at h1
  have : A.m * (A.omega ^ 2 + s) * X = A.m * (A.omega ^ 2 + s) * A.wanderXX g s := by linarith
  exact mul_left_cancel₀ (mul_pos hm hs).ne' this

/-- Both roots of `z² - t z + d` lie on the left if `t < 0 < d`. -/
lemma re_neg_of_root {t d : ℝ} (ht : t < 0) (hd : 0 < d) {z : ℂ} (h : z ^ 2 - t * z + d = 0) : z.re < 0 := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp [pow_two] at hr hi
  by_contra hz
  push Not at hz
  have h1 : z.im * (2 * z.re - t) = 0 := by linarith
  have h2 : 0 < 2 * z.re - t := by linarith
  have h3 := (mul_eq_zero.1 h1).resolve_right h2.ne'
  rw [h3] at hr
  nlinarith [mul_nonneg hz hz, mul_nonneg hz (neg_nonneg.2 ht.le)]

/-- Whatever stiffness above `-ω²` it is given, the loop is stable: `z` is an eigenvalue of `[[0, 1/m], [-m(ω² + s), -g]]`. -/
theorem loop_stable {g s : ℝ} (hg : 0 < g) (hs : 0 < A.omega ^ 2 + s) {z : ℂ}
    (h : (Matrix.map !![0, 1 / A.m; -A.m * (A.omega ^ 2 + s), -g] ((↑) : ℝ → ℂ)).charpoly.IsRoot z) : z.re < 0 := by
  have hm : (A.m : ℂ) ≠ 0 := by exact_mod_cast A.m_pos.ne'
  refine re_neg_of_root (t := -g) (d := A.omega ^ 2 + s) (by linarith) hs ?_
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two] at h
  simp [Matrix.trace_fin_two, Matrix.det_fin_two] at h
  push_cast
  rw [← h]
  field_simp
  ring

/-- What the filter had wrong fades, for errors that are small: the matrix of the settled filter is stable. -/
theorem filter_stable {z : ℂ}
    (h : (Matrix.map !![-A.seen * A.xx, 1 / A.m; -A.spring - A.seen * A.xp, 0] ((↑) : ℝ → ℂ)).charpoly.IsRoot z) :
    z.re < 0 := by
  have hm : (A.m : ℂ) ≠ 0 := by exact_mod_cast A.m_pos.ne'
  have h1 := mul_pos A.seen_pos A.xx_pos
  have h2 := mul_pos A.seen_pos A.xp_pos
  have h3 := A.spring_pos
  have h4 := A.m_pos
  refine re_neg_of_root (t := -(A.seen * A.xx)) (d := (A.spring + A.seen * A.xp) / A.m) (by linarith) (by positivity) ?_
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two] at h
  simp [Matrix.trace_fin_two, Matrix.det_fin_two] at h
  push_cast
  rw [← h]
  field_simp
  ring

/-- With any gain and stiffness the energy is above `floor`. -/
theorem floor_lt_energy {g s : ℝ} (hg : 0 < g) (hs : 0 < A.omega ^ 2 + s) : A.floor < A.energy g s := by
  have hm := A.m_pos
  have hw := A.omega_pos
  have hS := A.seen_pos
  have hX := A.xx_pos
  have hC := A.xp_pos
  have hb : 0 < A.seen * A.xx ^ 2 := by positivity
  have e := A.xx_eq
  have key : A.energy g s - A.floor = (A.seen * A.xp ^ 2 / (2 * g) * (1 + A.omega ^ 2 / (A.omega ^ 2 + s))
      + A.m * A.omega ^ 2 * (A.seen * A.xx * A.xp) / (A.omega ^ 2 + s)
      + A.m ^ 2 * (A.seen * A.xx ^ 2) * ((A.omega ^ 2 + s) - A.omega * g) ^ 2 / (2 * g * (A.omega ^ 2 + s))
      + A.m ^ 2 * (A.seen * A.xx ^ 2) * A.omega ^ 2 / (2 * g)) / (2 * A.m) := by
    have e' : A.xp = A.m * (A.seen * A.xx ^ 2) / 2 := by linarith
    have h1 : A.energy g s - A.floor = (A.wanderPP g s + A.m ^ 2 * A.omega ^ 2 * A.wanderXX g s) / (2 * A.m)
        - A.omega * (A.m * (A.seen * A.xx ^ 2) / 2) := by
      rw [← e']; unfold energy floor pp spring; field_simp; ring
    rw [h1]
    unfold wanderXX wanderPP
    field_simp
    ring
  have : 0 < A.energy g s - A.floor := by rw [key]; positivity
  linarith

lemma usual_eq (g : ℝ) : A.usual g ^ 2 + 4 * A.omega ^ 2 * A.usual g = A.omega ^ 2 * g ^ 2 := by
  have hw := A.omega_pos
  have hr : 0 ≤ 4 * A.omega ^ 2 + g ^ 2 := by positivity
  have hq := sq_sqrt hr
  have hn := sqrt_nonneg (4 * A.omega ^ 2 + g ^ 2)
  unfold usual
  set r := √(4 * A.omega ^ 2 + g ^ 2)
  have hne : r + 2 * A.omega ≠ 0 := by positivity
  field_simp
  have : g ^ 2 = r ^ 2 - 4 * A.omega ^ 2 := by linarith
  rw [this]
  ring

lemma usual_nonneg (g : ℝ) : 0 ≤ A.usual g := by
  have := A.omega_pos
  unfold usual
  positivity

lemma two_usual_lt {g : ℝ} (hg : 0 < g) : 2 * A.usual g < g ^ 2 := by
  have h1 := A.usual_eq g
  have h2 := A.usual_nonneg g
  have hw := pow_pos A.omega_pos 2
  have hg2 := pow_pos hg 2
  by_contra h
  push Not at h
  nlinarith [mul_pos hw hg2, sq_nonneg (A.usual g)]

/-- The price on the force squared at which `gain` and its usual stiffness are the best. -/
noncomputable def price (g : ℝ) : ℝ := 1 / (2 * A.m * (g ^ 2 - 2 * A.usual g))

lemma price_pos {g : ℝ} (hg : 0 < g) : 0 < A.price g := by
  have := A.two_usual_lt hg
  exact one_div_pos.2 (mul_pos (mul_pos two_pos A.m_pos) (by linarith))

/-- The least cost there is: energy and price. -/
noncomputable def least (g : ℝ) : ℝ :=
  A.pp / (2 * A.m) + A.spring * A.xx / 2 + A.price g * (A.m ^ 2 * g * (A.omega ^ 2 + A.usual g) * (A.seen * A.xx ^ 2)
    + 2 * A.m * A.usual g * (A.seen * A.xx * A.xp) + g * (A.seen * A.xp ^ 2))

/-- The cost of any steady motion is `least` and the price of how far its force is from that of `control`. `X`, `P`, `C` are the
means of `x²`, `p²`, `xp`, and `U`, `V`, `W` those of `u²`, `xu`, `pu`. -/
lemma cost_eq {g X P C U V W : ℝ} (hg : 0 < g)
    (h1 : 2 * C / A.m + A.seen * A.xx ^ 2 = 0)
    (h2 : 2 * W - 2 * A.spring * C + A.seen * A.xp ^ 2 = 0)
    (h3 : P / A.m - A.spring * X + V + A.seen * A.xx * A.xp = 0) :
    (P + A.pp) / (2 * A.m) + A.spring * (X + A.xx) / 2 + A.price g * U = A.least g + A.price g *
      (U + g ^ 2 * P + (A.m * A.usual g) ^ 2 * X + 2 * g * W + 2 * (A.m * A.usual g) * V + 2 * g * (A.m * A.usual g) * C) := by
  have hm := A.m_pos.ne'
  have hs := A.usual_eq g
  have hr : A.price g * (2 * A.m * (g ^ 2 - 2 * A.usual g)) = 1 := by
    have := A.two_usual_lt hg
    exact one_div_mul_cancel (mul_pos (mul_pos two_pos A.m_pos) (by linarith)).ne'
  unfold least
  unfold spring at *
  set r := A.price g
  set s := A.usual g
  have hr' : r * (g ^ 2 - 2 * s) = 1 / (2 * A.m) := by field_simp; linarith
  have h1' : A.seen * A.xx ^ 2 = -(2 * C / A.m) := by linarith
  have h2' : A.seen * A.xp ^ 2 = -(2 * W - 2 * (A.m * A.omega ^ 2) * C) := by linarith
  have h3' : A.seen * A.xx * A.xp = -(P / A.m - A.m * A.omega ^ 2 * X + V) := by linarith
  rw [h1', h2', h3']
  have e1 : (P + A.pp) / (2 * A.m) = P * (r * (g ^ 2 - 2 * s)) + A.pp / (2 * A.m) := by rw [hr']; ring
  have e2 : A.m * A.omega ^ 2 * X = X * A.m ^ 2 * r * 2 * (s ^ 2 + 2 * A.omega ^ 2 * s) := by
    have : s ^ 2 + 2 * A.omega ^ 2 * s = A.omega ^ 2 * (g ^ 2 - 2 * s) := by linarith
    rw [this]
    linear_combination (-(A.m * A.omega ^ 2 * X)) * hr
  have e3 : A.m * A.omega ^ 2 * (X + A.xx) / 2 = X * A.m ^ 2 * r * (s ^ 2 + 2 * A.omega ^ 2 * s) + A.m * A.omega ^ 2 * A.xx / 2 := by
    linear_combination e2 / 2
  rw [e1, e3]
  field_simp
  ring

/-- The cost of `control` is `least`. -/
theorem control_cost {g : ℝ} (hg : 0 < g) :
    A.energy g (A.usual g) + A.price g * (g ^ 2 * A.wanderPP g (A.usual g) + 2 * g * (A.m * A.usual g) * A.wanderXP
      + (A.m * A.usual g) ^ 2 * A.wanderXX g (A.usual g)) = A.least g := by
  have hs : 0 < A.omega ^ 2 + A.usual g := by
    have := pow_pos A.omega_pos 2; have := A.usual_nonneg g; linarith
  have w := A.wander_rests hg hs
  set P := A.wanderPP g (A.usual g) with hP
  set X := A.wanderXX g (A.usual g) with hX
  have := A.cost_eq (g := g) (X := X) (P := P) (C := A.wanderXP)
    (U := g ^ 2 * P + 2 * g * (A.m * A.usual g) * A.wanderXP + (A.m * A.usual g) ^ 2 * X)
    (V := -g * A.wanderXP - A.m * A.usual g * X) (W := -g * P - A.m * A.usual g * A.wanderXP) hg w.x
    (by have := w.p; unfold spring; linarith) (by have := w.xp; unfold spring; linarith)
  unfold energy
  unfold spring at this
  rw [← hP, ← hX]
  linear_combination this

/-- At the price `price gain` on the force squared, no force that holds a steady state costs less than `control(gain)`, whatever it
makes of the record. -/
theorem control_is_best {μ : Measure Ω} {x p u : Ω → ℝ} (hx : MemLp x 2 μ) (hp : MemLp p 2 μ) (hu : MemLp u 2 μ)
    (h : A.Steady μ x p u) {g : ℝ} (hg : 0 < g) :
    A.energy g (A.usual g) + A.price g * (g ^ 2 * A.wanderPP g (A.usual g) + 2 * g * (A.m * A.usual g) * A.wanderXP
      + (A.m * A.usual g) ^ 2 * A.wanderXX g (A.usual g)) ≤ A.meanEnergy μ x p + A.price g * ∫ i, u i ^ 2 ∂μ := by
  rw [A.control_cost hg]
  have hxp : Integrable (fun i => x i * p i) μ := hx.integrable_mul hp
  have hxu : Integrable (fun i => x i * u i) μ := hx.integrable_mul hu
  have hpu : Integrable (fun i => p i * u i) μ := hp.integrable_mul hu
  have e := A.cost_eq (U := ∫ i, u i ^ 2 ∂μ) hg h.place h.momentum h.both
  set c := A.m * A.usual g
  have h0 : 0 ≤ ∫ i, (u i + g * p i + c * x i) ^ 2 ∂μ := integral_nonneg fun i => sq_nonneg _
  have h1 : ∫ i, (u i + g * p i + c * x i) ^ 2 ∂μ = (∫ i, u i ^ 2 ∂μ) + g ^ 2 * (∫ i, p i ^ 2 ∂μ)
      + c ^ 2 * (∫ i, x i ^ 2 ∂μ) + 2 * g * (∫ i, p i * u i ∂μ) + 2 * c * (∫ i, x i * u i ∂μ)
      + 2 * g * c * (∫ i, x i * p i ∂μ) := by
    have e : ∀ i, (u i + g * p i + c * x i) ^ 2 = u i ^ 2 + (g ^ 2 * p i ^ 2 + (c ^ 2 * x i ^ 2 + (2 * g * (p i * u i)
        + (2 * c * (x i * u i) + 2 * g * c * (x i * p i))))) := fun i => by ring
    have i1 : Integrable (fun i => 2 * c * (x i * u i)) μ := hxu.const_mul _
    have i2 : Integrable (fun i => 2 * g * c * (x i * p i)) μ := hxp.const_mul _
    have i3 : Integrable (fun i => 2 * g * (p i * u i)) μ := hpu.const_mul _
    have i4 : Integrable (fun i => c ^ 2 * x i ^ 2) μ := hx.integrable_sq.const_mul _
    have i5 : Integrable (fun i => g ^ 2 * p i ^ 2) μ := hp.integrable_sq.const_mul _
    have j1 : Integrable (fun i => 2 * c * (x i * u i) + 2 * g * c * (x i * p i)) μ := i1.add i2
    have j2 : Integrable (fun i => 2 * g * (p i * u i) + (2 * c * (x i * u i) + 2 * g * c * (x i * p i))) μ := i3.add j1
    have j3 : Integrable (fun i => c ^ 2 * x i ^ 2 + (2 * g * (p i * u i) + (2 * c * (x i * u i) + 2 * g * c * (x i * p i)))) μ :=
      i4.add j2
    have j4 : Integrable (fun i => g ^ 2 * p i ^ 2 + (c ^ 2 * x i ^ 2 + (2 * g * (p i * u i) + (2 * c * (x i * u i)
        + 2 * g * c * (x i * p i))))) μ := i5.add j3
    simp only [e]
    rw [integral_add hu.integrable_sq j4, integral_add i5 j3, integral_add i4 j2, integral_add i3 j1, integral_add i1 i2]
    simp only [integral_const_mul]
    ring
  rw [← h1] at e
  unfold meanEnergy
  rw [e]
  have := mul_nonneg (A.price_pos hg).le h0
  linarith

/-! ### The step

`t` is the length of the step. The area is `∫ x dt` over it, and the record is the area over `t`. -/

noncomputable def less (a : ℝ) : ℝ := a - sin a

/-- What one unit of force adds to the place, the momentum and the area: `_push`. -/
noncomputable def pushX (t : ℝ) : ℝ := (1 - cos (A.omega * t)) / (A.m * A.omega * A.omega)
noncomputable def pushP (t : ℝ) : ℝ := sin (A.omega * t) / A.omega
noncomputable def pushY (t : ℝ) : ℝ := less (A.omega * t) / (A.m * A.omega ^ 3)

/-- What the kicks add to the variances of the three: `_stir`. -/
noncomputable def stirXX (t : ℝ) : ℝ := A.kick / A.omega * (less (2 * (A.omega * t)) / 4) / (A.m * A.omega) ^ 2
noncomputable def stirPP (t : ℝ) : ℝ := A.kick / A.omega * (A.omega * t - less (2 * (A.omega * t)) / 4)
noncomputable def stirXP (t : ℝ) : ℝ := A.kick / A.omega * sin (A.omega * t) * sin (A.omega * t) / (2 * A.m * A.omega)
noncomputable def stirXY (t : ℝ) : ℝ :=
  A.kick / A.omega * (1 - cos (A.omega * t)) * (1 - cos (A.omega * t)) / (2 * A.m * A.m * A.omega ^ 3)
noncomputable def stirPY (t : ℝ) : ℝ :=
  A.kick / A.omega * (less (2 * (A.omega * t)) / 4 - less (A.omega * t)) / (A.m * A.omega * A.omega)
noncomputable def stirYY (t : ℝ) : ℝ :=
  A.kick / A.omega * (2 * less (A.omega * t) - less (2 * (A.omega * t)) / 4) / (A.m * A.omega * A.omega) ^ 2

/-- What a kick of `p` does a time `t` later to `a·place + b·momentum + c·area`. -/
noncomputable def lands (a b c t : ℝ) : ℝ :=
  a * (sin (A.omega * t) / (A.m * A.omega)) + b * cos (A.omega * t) + c * ((1 - cos (A.omega * t)) / (A.m * A.omega ^ 2))

lemma continuous_lands (a b c : ℝ) : Continuous (A.lands a b c) := by
  unfold lands; fun_prop

private lemma hasDerivAt_sin' (w t : ℝ) : HasDerivAt (fun t => sin (w * t)) (w * cos (w * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul w).sin

private lemma hasDerivAt_cos' (w t : ℝ) : HasDerivAt (fun t => cos (w * t)) (-(w * sin (w * t))) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul w).cos

private lemma hasDerivAt_less (w t : ℝ) : HasDerivAt (fun t => less (w * t)) (w * (1 - cos (w * t))) t := by
  have := ((hasDerivAt_id t).const_mul w).sub (hasDerivAt_sin' w t)
  convert this using 1
  · funext s; simp [less]
  · ring

private lemma hasDerivAt_less_two (w t : ℝ) :
    HasDerivAt (fun t => less (2 * (w * t))) (4 * w * sin (w * t) ^ 2) t := by
  have := hasDerivAt_less (2 * w) t
  simp only [mul_assoc] at this
  convert this using 1
  rw [cos_two_mul, cos_sq']
  ring

/-- `_push` is the integral of what a kick does. -/
theorem push_eq (a b c t : ℝ) :
    ∫ τ in (0 : ℝ)..t, A.lands a b c τ = a * A.pushX t + b * A.pushP t + c * A.pushY t := by
  have hw := A.omega_pos.ne'
  have hm := A.m_pos.ne'
  have h : ∀ τ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun t => a * A.pushX t + b * A.pushP t + c * A.pushY t)
      (A.lands a b c τ) τ := by
    intro τ _
    have h1 := (((hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_cos' A.omega τ)).div_const (A.m * A.omega * A.omega)).const_mul a
    have h2 := ((hasDerivAt_sin' A.omega τ).div_const A.omega).const_mul b
    have h3 := ((hasDerivAt_less A.omega τ).div_const (A.m * A.omega ^ 3)).const_mul c
    convert (h1.add h2).add h3 using 1
    · funext s; rfl
    unfold lands
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h ((A.continuous_lands a b c).intervalIntegrable _ _)]
  simp [pushX, pushP, pushY, less]

/-- `_stir` holds the integrals of the products. -/
theorem stir_eq (a b c t : ℝ) :
    ∫ τ in (0 : ℝ)..t, A.kick * A.lands a b c τ ^ 2 = a ^ 2 * A.stirXX t + b ^ 2 * A.stirPP t + c ^ 2 * A.stirYY t
      + 2 * a * b * A.stirXP t + 2 * a * c * A.stirXY t + 2 * b * c * A.stirPY t := by
  have hw := A.omega_pos.ne'
  have hm := A.m_pos.ne'
  have h : ∀ τ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun t => a ^ 2 * A.stirXX t + b ^ 2 * A.stirPP t + c ^ 2 * A.stirYY t
      + 2 * a * b * A.stirXP t + 2 * a * c * A.stirXY t + 2 * b * c * A.stirPY t) (A.kick * A.lands a b c τ ^ 2) τ := by
    intro τ _
    have s := hasDerivAt_sin' A.omega τ
    have v := (hasDerivAt_const τ (1 : ℝ)).sub (hasDerivAt_cos' A.omega τ)
    have one := hasDerivAt_less A.omega τ
    have two := (hasDerivAt_less_two A.omega τ).div_const 4
    have l := (hasDerivAt_id τ).const_mul A.omega
    have h1 := ((two.const_mul (A.kick / A.omega)).div_const ((A.m * A.omega) ^ 2)).const_mul (a ^ 2)
    have h2 := ((l.sub two).const_mul (A.kick / A.omega)).const_mul (b ^ 2)
    have h3 := ((((one.const_mul 2).sub two).const_mul (A.kick / A.omega)).div_const ((A.m * A.omega * A.omega) ^ 2)).const_mul (c ^ 2)
    have h4 := (((s.const_mul (A.kick / A.omega)).mul s).div_const (2 * A.m * A.omega)).const_mul (2 * a * b)
    have h5 := (((v.const_mul (A.kick / A.omega)).mul v).div_const (2 * A.m * A.m * A.omega ^ 3)).const_mul (2 * a * c)
    have h6 := (((two.sub one).const_mul (A.kick / A.omega)).div_const (A.m * A.omega * A.omega)).const_mul (2 * b * c)
    convert ((((h1.add h2).add h3).add h4).add h5).add h6 using 1
    · funext s; rfl
    unfold lands
    have e : cos (A.omega * τ) ^ 2 = 1 - sin (A.omega * τ) ^ 2 := cos_sq' _
    simp only [mul_one, Pi.sub_apply]
    field_simp
    ring_nf
    simp only [e]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    ((continuous_const.mul ((A.continuous_lands a b c).pow 2)).intervalIntegrable _ _)]
  simp [stirXX, stirPP, stirXP, stirXY, stirPY, stirYY, less]

/-- What `Stepper._ahead` holds of the spreads, for a state with the variances `X`, `P` and the covariance `C`. -/
structure Ahead where
  (xx pp xp var gx gp : ℝ)

noncomputable def ahead (t X P C : ℝ) : Ahead :=
  let c := cos (A.omega * t)
  let b := sin (A.omega * t) / (A.m * A.omega)
  let d := -A.m * A.omega * sin (A.omega * t)
  let e := sin (A.omega * t) / A.omega
  let f := (1 - cos (A.omega * t)) / (A.m * A.omega * A.omega)
  let ux := X * e + C * f
  let up := C * e + P * f
  { xx := c * c * X + 2 * c * b * C + b * b * P + A.stirXX t
    pp := d * d * X + 2 * d * c * C + c * c * P + A.stirPP t
    xp := c * d * X + (c * c + b * d) * C + b * c * P + A.stirXP t
    var := e * ux + f * up + A.stirYY t + t / A.seen
    gx := c * ux + b * up + A.stirXY t
    gp := d * ux + c * up + A.stirPY t }

/-- The variances once the record is read: `_after`. -/
noncomputable def afterXX (h : Ahead) : ℝ := h.xx - h.gx * h.gx / h.var
noncomputable def afterPP (h : Ahead) : ℝ := h.pp - h.gp * h.gp / h.var
noncomputable def afterXP (h : Ahead) : ℝ := h.xp - h.gx * h.gp / h.var

/-- An allowed state, seen from two sides at once. -/
private lemma form_ge {h X P C : ℝ} (hX : 0 < X) (hD : h ^ 2 / 4 ≤ X * P - C ^ 2) (a b a' b' : ℝ) :
    h * (a * b' - b * a') ≤ (a ^ 2 * X + 2 * a * b * C + b ^ 2 * P) + (a' ^ 2 * X + 2 * a' * b' * C + b' ^ 2 * P) := by
  have key : 0 ≤ X * ((a ^ 2 * X + 2 * a * b * C + b ^ 2 * P) + (a' ^ 2 * X + 2 * a' * b' * C + b' ^ 2 * P)
      - h * (a * b' - b * a')) := by
    have e : X * ((a ^ 2 * X + 2 * a * b * C + b ^ 2 * P) + (a' ^ 2 * X + 2 * a' * b' * C + b' ^ 2 * P) - h * (a * b' - b * a'))
        = (a * X + b * C - h / 2 * b') ^ 2 + (a' * X + b' * C + h / 2 * b) ^ 2 + (b ^ 2 + b' ^ 2) * (X * P - C ^ 2 - h ^ 2 / 4) := by
      ring
    rw [e]
    have : 0 ≤ X * P - C ^ 2 - h ^ 2 / 4 := by linarith
    positivity
  have := nonneg_of_mul_nonneg_right key hX
  linarith

/-- The kicks and the noise of the record pay for each other: looking cannot be gentler than it is sharp. -/
private lemma kick_noise (a b c c' : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    A.hbar * c' * (a * A.pushX t + b * A.pushP t + c * A.pushY t) ≤ a ^ 2 * A.stirXX t + b ^ 2 * A.stirPP t + c ^ 2 * A.stirYY t
      + 2 * a * b * A.stirXP t + 2 * a * c * A.stirXY t + 2 * b * c * A.stirPY t + c' ^ 2 * (t / A.seen) := by
  have hS := A.seen_pos
  have hK : A.hbar ^ 2 * A.seen ≤ 4 * A.kick := by
    unfold kick seen
    have h1 : A.efficiency * A.strength ≤ A.strength + A.heating := by
      nlinarith [A.efficiency_le, A.strength_pos, A.heating_nonneg]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg A.hbar)]
  rw [← A.push_eq, ← A.stir_eq]
  have e : c' ^ 2 * (t / A.seen) = ∫ _ in (0 : ℝ)..t, c' ^ 2 / A.seen := by
    rw [intervalIntegral.integral_const]; simp; ring
  have hc := A.continuous_lands a b c
  have k1 : Continuous fun τ => A.kick * A.lands a b c τ ^ 2 := by fun_prop
  have k2 : Continuous fun τ => A.kick * A.lands a b c τ ^ 2 + c' ^ 2 / A.seen := by fun_prop
  rw [e, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (k1.intervalIntegrable 0 t) (continuous_const.intervalIntegrable 0 t)]
  refine intervalIntegral.integral_mono_on ht ((continuous_const.mul hc).intervalIntegrable 0 t) (k2.intervalIntegrable 0 t)
    fun τ _ => ?_
  set y := A.lands a b c τ
  have h2 : 0 ≤ A.seen * (A.kick * y ^ 2 + c' ^ 2 / A.seen - A.hbar * c' * y) := by
    have : A.seen * (A.kick * y ^ 2 + c' ^ 2 / A.seen - A.hbar * c' * y)
        = (c' - A.hbar * A.seen * y / 2) ^ 2 + A.seen * y ^ 2 * (4 * A.kick - A.hbar ^ 2 * A.seen) / 4 := by
      field_simp; ring
    rw [this]
    have : 0 ≤ 4 * A.kick - A.hbar ^ 2 * A.seen := by linarith
    positivity
  have := nonneg_of_mul_nonneg_right h2 hS
  linarith

/-- The same for the state before the record is read, with the area. -/
private lemma ahead_form {t X P C : ℝ} (ht : 0 ≤ t) (hX : 0 < X) (hD : A.hbar ^ 2 / 4 ≤ X * P - C ^ 2)
    (a b c a' b' c' : ℝ) : let h := A.ahead t X P C
    A.hbar * (a * b' - b * a') ≤ (a ^ 2 * h.xx + b ^ 2 * h.pp + c ^ 2 * h.var + 2 * a * b * h.xp + 2 * a * c * h.gx + 2 * b * c * h.gp)
      + (a' ^ 2 * h.xx + b' ^ 2 * h.pp + c' ^ 2 * h.var + 2 * a' * b' * h.xp + 2 * a' * c' * h.gx + 2 * b' * c' * h.gp) := by
  intro h
  have hw := A.omega_pos.ne'
  have hm := A.m_pos.ne'
  set co := cos (A.omega * t) with hco
  set si := sin (A.omega * t) with hsi
  have hcs : co ^ 2 = 1 - si ^ 2 := cos_sq' _
  -- the vectors before the step
  have h1 := form_ge hX hD
    (co * a - A.m * A.omega * si * b + si / A.omega * c) (si / (A.m * A.omega) * a + co * b + (1 - co) / (A.m * A.omega * A.omega) * c)
    (co * a' - A.m * A.omega * si * b' + si / A.omega * c') (si / (A.m * A.omega) * a' + co * b' + (1 - co) / (A.m * A.omega * A.omega) * c')
  have h2 := A.kick_noise a b c c' ht
  have h3 := A.kick_noise a' b' c' (-c) ht
  have e : (co * a - A.m * A.omega * si * b + si / A.omega * c) * (si / (A.m * A.omega) * a' + co * b' + (1 - co) / (A.m * A.omega * A.omega) * c')
      - (si / (A.m * A.omega) * a + co * b + (1 - co) / (A.m * A.omega * A.omega) * c) * (co * a' - A.m * A.omega * si * b' + si / A.omega * c')
      = (a * b' - b * a') - (c' * (a * A.pushX t + b * A.pushP t + c * A.pushY t) + -c * (a' * A.pushX t + b' * A.pushP t + c' * A.pushY t)) := by
    unfold pushX pushP
    rw [← hco, ← hsi]
    field_simp
    ring_nf
    simp only [hcs]
    ring
  rw [e] at h1
  have e2 : (a ^ 2 * h.xx + b ^ 2 * h.pp + c ^ 2 * h.var + 2 * a * b * h.xp + 2 * a * c * h.gx + 2 * b * c * h.gp)
      + (a' ^ 2 * h.xx + b' ^ 2 * h.pp + c' ^ 2 * h.var + 2 * a' * b' * h.xp + 2 * a' * c' * h.gx + 2 * b' * c' * h.gp)
      = (((co * a - A.m * A.omega * si * b + si / A.omega * c) ^ 2 * X
        + 2 * (co * a - A.m * A.omega * si * b + si / A.omega * c) * (si / (A.m * A.omega) * a + co * b + (1 - co) / (A.m * A.omega * A.omega) * c) * C
        + (si / (A.m * A.omega) * a + co * b + (1 - co) / (A.m * A.omega * A.omega) * c) ^ 2 * P)
        + ((co * a' - A.m * A.omega * si * b' + si / A.omega * c') ^ 2 * X
        + 2 * (co * a' - A.m * A.omega * si * b' + si / A.omega * c') * (si / (A.m * A.omega) * a' + co * b' + (1 - co) / (A.m * A.omega * A.omega) * c') * C
        + (si / (A.m * A.omega) * a' + co * b' + (1 - co) / (A.m * A.omega * A.omega) * c') ^ 2 * P))
      + (a ^ 2 * A.stirXX t + b ^ 2 * A.stirPP t + c ^ 2 * A.stirYY t + 2 * a * b * A.stirXP t + 2 * a * c * A.stirXY t + 2 * b * c * A.stirPY t
        + c ^ 2 * (t / A.seen))
      + (a' ^ 2 * A.stirXX t + b' ^ 2 * A.stirPP t + c' ^ 2 * A.stirYY t + 2 * a' * b' * A.stirXP t + 2 * a' * c' * A.stirXY t + 2 * b' * c' * A.stirPY t
        + c' ^ 2 * (t / A.seen)) := by
    simp only [h, ahead, ← hco, ← hsi]
    ring
  rw [e2]
  linarith

/-- A step of any length, with any record, turns a state that uncertainty allows into one that it allows. The code refuses any
other, so this is why a run of steps never stops. -/
theorem after_physical {t X P C : ℝ} (ht : 0 < t) (hX : 0 < X) (hD : A.hbar ^ 2 / 4 ≤ X * P - C ^ 2) :
    let h := A.ahead t X P C
    0 < h.var ∧ 0 < afterXX h ∧ 0 < afterPP h ∧ A.hbar ^ 2 / 4 ≤ afterXX h * afterPP h - afterXP h ^ 2 := by
  intro h
  have hb := A.hbar_pos
  have f := A.ahead_form ht.le hX hD
  -- the area alone
  have hvar : 0 < h.var := by
    have h1 := A.kick_noise 0 0 1 0 ht.le
    have hP : 0 < P := by nlinarith [sq_nonneg C, pow_pos hb 2]
    have h2 := form_ge (h := 0) hX (by nlinarith [pow_pos hb 2] : (0 : ℝ) ^ 2 / 4 ≤ X * P - C ^ 2)
      (sin (A.omega * t) / A.omega) ((1 - cos (A.omega * t)) / (A.m * A.omega * A.omega)) 0 0
    have h3 := div_pos ht A.seen_pos
    simp only [h, ahead]
    norm_num at h1 h2
    nlinarith
  -- cut at a given area
  have g : ∀ a b a' b', A.hbar * (a * b' - b * a') ≤ (a ^ 2 * afterXX h + 2 * a * b * afterXP h + b ^ 2 * afterPP h)
      + (a' ^ 2 * afterXX h + 2 * a' * b' * afterXP h + b' ^ 2 * afterPP h) := by
    intro a b a' b'
    refine (f a b (-(a * h.gx + b * h.gp) / h.var) a' b' (-(a' * h.gx + b' * h.gp) / h.var)).trans (le_of_eq ?_)
    unfold afterXX afterPP afterXP
    have := hvar.ne'
    field_simp
    ring
  have hXX : 0 < afterXX h := by
    by_contra hn
    push Not at hn
    -- a narrow place asks for a wide momentum: take `b'` small
    have h1 := g 1 0 0 (A.hbar / (2 * (|afterPP h| + 1)))
    have h2 : 0 < |afterPP h| + 1 := by positivity
    have h3 : afterPP h ≤ |afterPP h| := le_abs_self _
    have h4 : A.hbar * (1 * (A.hbar / (2 * (|afterPP h| + 1))) - 0 * 0) = A.hbar ^ 2 / (2 * (|afterPP h| + 1)) := by ring
    have h5 : (A.hbar / (2 * (|afterPP h| + 1))) ^ 2 * afterPP h ≤ A.hbar ^ 2 / (4 * (|afterPP h| + 1)) := by
      rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos (pow_pos hb 2) h2, mul_le_mul_of_nonneg_left h3 (mul_pos (pow_pos hb 2) h2).le]
    have h6 : A.hbar ^ 2 / (4 * (|afterPP h| + 1)) < A.hbar ^ 2 / (2 * (|afterPP h| + 1)) := by
      apply div_lt_div_of_pos_left (pow_pos hb 2) (by positivity); nlinarith
    rw [h4] at h1
    norm_num at h1
    linarith
  have hdet : A.hbar ^ 2 / 4 ≤ afterXX h * afterPP h - afterXP h ^ 2 := by
    have h1 := g (-afterXP h) (afterXX h) (-(A.hbar / 2)) 0
    have h2 : 0 ≤ afterXX h * (afterXX h * afterPP h - afterXP h ^ 2 - A.hbar ^ 2 / 4) := by nlinarith
    have := nonneg_of_mul_nonneg_right h2 hXX
    linarith
  refine ⟨hvar, hXX, ?_, hdet⟩
  nlinarith [sq_nonneg (afterXP h), pow_pos hb 2]

end Atom

end QMKitChecks.Feedback
