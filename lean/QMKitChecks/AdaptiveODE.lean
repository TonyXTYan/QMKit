import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable time steps and uncertain event values

An adaptive solver may choose each step using the history of the calculation.
Only the accepted steps enter the bound. The local error must be certified.
Agreement between two approximations alone gives no such certificate.

* `global_error` propagates local defects on a finite mesh. The step map may vary
  from one interval to the next. A defect at most `rate * h` costs at most
  `rate * T * exp (L * T)` over a time `T` from exact initial data.
* `euler_error` derives the local estimate from the differential equation and
  a bound on the variation of the velocity, for a real normed space.
* `controlled_error` and `steps_before_end` give the accuracy and accepted-step
  count for a controller using local velocity variation bounds.
* `event_error` brackets and locates an increasing crossing with inexact samples.

These are exact arithmetic bounds for the mathematical methods.
-/

namespace QMKitChecks.AdaptiveODE

open Set

section Mesh

variable {E : Type*} [PseudoMetricSpace E]
variable {t : ℕ → ℝ} {u : ℕ → E} {y : ℝ → E} {step : ℕ → E → E}
variable {L rate : ℝ} {n : ℕ}

/-- Discrete Grönwall on the accepted steps. A stability estimate is only needed
for the numerical and exact starting values on each interval. -/
theorem global_error (hL : 0 ≤ L) (hr : 0 ≤ rate)
    (ht : ∀ i < n, t i ≤ t (i + 1))
    (run : ∀ i < n, u (i + 1) = step i (u i))
    (stable : ∀ i < n, dist (step i (u i)) (step i (y (t i))) ≤
      (1 + L * (t (i + 1) - t i)) * dist (u i) (y (t i)))
    (defect : ∀ i < n, dist (step i (y (t i))) (y (t (i + 1))) ≤
      rate * (t (i + 1) - t i)) :
    dist (u n) (y (t n)) ≤ (dist (u 0) (y (t 0)) + rate * (t n - t 0)) *
      Real.exp (L * (t n - t 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have le := ht n (Nat.lt_succ_self n)
    have small := ih (fun i hi => ht i (Nat.lt_succ_of_lt hi))
      (fun i hi => run i (Nat.lt_succ_of_lt hi))
      (fun i hi => stable i (Nat.lt_succ_of_lt hi))
      (fun i hi => defect i (Nat.lt_succ_of_lt hi))
    have elapsed : t 0 ≤ t n := by
      have aux : ∀ i ≤ n, t 0 ≤ t i := by
        intro i
        induction i with
        | zero => exact fun _ => le_rfl
        | succ i h => exact fun hi => (h (by omega)).trans (ht i (by omega))
      exact aux n le_rfl
    have growth : 1 + L * (t (n + 1) - t n) ≤ Real.exp (L * (t (n + 1) - t n)) := by
      rw [add_comm]
      exact Real.add_one_le_exp _
    have amp : 1 ≤ Real.exp (L * (t (n + 1) - t 0)) :=
      Real.one_le_exp (mul_nonneg hL (sub_nonneg.mpr (elapsed.trans le)))
    rw [run n (by omega)]
    calc
      _ ≤ _ := dist_triangle _ (step n (y (t n))) _
      _ ≤ (1 + L * (t (n + 1) - t n)) * dist (u n) (y (t n)) +
          rate * (t (n + 1) - t n) :=
        add_le_add (stable n (by omega)) (defect n (by omega))
      _ ≤ Real.exp (L * (t (n + 1) - t n)) *
          ((dist (u 0) (y (t 0)) + rate * (t n - t 0)) * Real.exp (L * (t n - t 0))) +
          rate * (t (n + 1) - t n) * Real.exp (L * (t (n + 1) - t 0)) :=
        add_le_add (mul_le_mul growth small dist_nonneg (Real.exp_pos _).le)
          (le_mul_of_one_le_right (mul_nonneg hr (sub_nonneg.mpr le)) amp)
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add,
          show L * (t (n + 1) - t n) + L * (t n - t 0) = L * (t (n + 1) - t 0) by ring]
        ring

end Mesh

section Euler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E → E} {y : ℝ → E} {a b K : ℝ}

/-- The forward Euler update on one interval. -/
noncomputable def euler (f : ℝ → E → E) (a b : ℝ) (x : E) : E :=
  x + (b - a) • f a x

/-- If the velocity changes by at most `K * s` in time `s`, the difference
from the tangent line is at most `K * s² / 2`. -/
theorem euler_defect (hab : a ≤ b)
    (ode : ∀ s ∈ Icc a b, HasDerivAt y (f s (y s)) s)
    (velocity : ∀ s ∈ Ico a b, dist (f s (y s)) (f a (y a)) ≤ K * (s - a)) :
    dist (euler f a b (y a)) (y b) ≤ K / 2 * (b - a) ^ 2 := by
  let r (s : ℝ) := y s - euler f a s (y a)
  have dr : ∀ s ∈ Icc a b, HasDerivAt r (f s (y s) - f a (y a)) s := by
    intro s hs
    have de := (((hasDerivAt_id' s).sub_const a).smul_const (f a (y a))).const_add (y a)
    simpa [r, euler] using! (ode s hs).sub de
  have db : ∀ s : ℝ, HasDerivAt (fun x => K / 2 * (x - a) ^ 2) (K * (s - a)) s := by
    intro s
    apply ((((hasDerivAt_id' s).sub_const a).pow 2).const_mul (K / 2)).congr_deriv
    norm_num
    ring
  rw [dist_comm, dist_eq_norm]
  apply image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs => (dr s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dr s (Ico_subset_Icc_self hs)).hasDerivWithinAt) _ db _
    (right_mem_Icc.mpr hab)
  · simp [r, euler]
  · intro s hs
    simpa only [dist_eq_norm] using velocity s hs

/-- Stability of a single forward Euler step. -/
theorem euler_stable {L : ℝ} (hab : a ≤ b)
    (lip : ∀ x z, dist (f a x) (f a z) ≤ L * dist x z) (x z : E) :
    dist (euler f a b x) (euler f a b z) ≤ (1 + L * (b - a)) * dist x z := by
  have h := sub_nonneg.mpr hab
  unfold euler
  refine (dist_add_add_le _ _ _ _).trans ?_
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg h]
  calc
    _ ≤ dist x z + (b - a) * (L * dist x z) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (lip x z) h)
    _ = _ := by ring

/-- First-order convergence on any accepted mesh of maximum width `H`.
The Lipschitz estimate in the state is needed at the left endpoints only.
With exact initial data the bound is `K * H * T * exp (L * T) / 2`. -/
theorem euler_error {t : ℕ → ℝ} {u : ℕ → E} {n : ℕ} {L H : ℝ}
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (mesh : ∀ i < n, t i ≤ t (i + 1) ∧ t (i + 1) - t i ≤ H)
    (run : ∀ i < n, u (i + 1) = euler f (t i) (t (i + 1)) (u i))
    (lip : ∀ i < n, ∀ x z, dist (f (t i) x) (f (t i) z) ≤ L * dist x z)
    (ode : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), HasDerivAt y (f s (y s)) s)
    (velocity : ∀ i < n, ∀ s ∈ Ico (t i) (t (i + 1)),
      dist (f s (y s)) (f (t i) (y (t i))) ≤ K * (s - t i)) :
    dist (u n) (y (t n)) ≤ (dist (u 0) (y (t 0)) + K / 2 * H * (t n - t 0)) *
      Real.exp (L * (t n - t 0)) := by
  apply global_error (step := fun i => euler f (t i) (t (i + 1)))
    hL (by positivity) (fun i hi => (mesh i hi).1) run
  · exact fun i hi => euler_stable (mesh i hi).1 (lip i hi) _ _
  · intro i hi
    have h := sub_nonneg.mpr (mesh i hi).1
    refine (euler_defect (mesh i hi).1 (ode i hi) (velocity i hi)).trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mesh i hi).2 (by positivity)) h

end Euler

/-! ### Choosing the next interval

The caller must bound variation of the velocity over the proposed interval.
A bound valid all the way to the horizon suffices, but local bounds can allow
longer steps. A zero bound permits the entire remaining interval.
-/

/-- Spend at most `rate` per unit time, clipping the last step to the horizon. -/
noncomputable def width (remaining rate K : ℝ) : ℝ :=
  if 0 < K then min remaining (2 * rate / K) else remaining

/-- No overshoot and no stalled steps for a positive budget. -/
theorem width_valid {r rate K : ℝ} (hr : 0 < r) (hb : 0 < rate) :
    0 < width r rate K ∧ width r rate K ≤ r := by
  unfold width
  split
  · exact ⟨lt_min hr (by positivity), min_le_left _ _⟩
  · exact ⟨hr, le_rfl⟩

/-- The chosen width converts the quadratic Euler defect to a linear budget. -/
theorem width_budget {r rate K : ℝ} (hr : 0 < r) (hb : 0 < rate) :
    K / 2 * width r rate K ^ 2 ≤ rate * width r rate K := by
  have h := (width_valid (K := K) hr hb).1
  rw [sq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ h.le
  by_cases hk : 0 < K
  · have w : width r rate K ≤ 2 * rate / K := by
      simp only [width, hk, ↓reduceIte]
      exact min_le_right _ _
    linarith [(le_div_iff₀ hk).mp w]
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) h.le).trans hb.le

/-- **Work bound.** If `n` steps still leave time to run, then
`n ≤ M * (T - t₀) / (2 * rate)`, where `M` bounds the velocity variation
constants used so far. At most one further step can be clipped to `T`.
This counts accepted steps, excluding the cost of obtaining the certificates. -/
theorem steps_before_end {n : ℕ} {t k : ℕ → ℝ} {T rate M : ℝ}
    (hb : 0 < rate) (hM : 0 ≤ M)
    (before : ∀ i ≤ n, t i < T)
    (cap : ∀ i < n, k i ≤ M)
    (mesh : ∀ i < n, t (i + 1) - t i = width (T - t i) rate (k i)) :
    (n : ℝ) ≤ M * (T - t 0) / (2 * rate) := by
  have sum : (n : ℝ) * (2 * rate) ≤ M * (t n - t 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have prev := ih (fun i hi => before i (by omega)) (fun i hi => cap i (by omega))
        (fun i hi => mesh i (by omega))
      have w := mesh n (by omega)
      have short : t (n + 1) - t n < T - t n := by linarith [before (n + 1) le_rfl]
      unfold width at w
      split at w
      next hk =>
        have eq : t (n + 1) - t n = 2 * rate / k n := by
          rw [w] at short
          exact w.trans (min_eq_right (lt_of_not_ge fun h => by
            rw [min_eq_left h] at short
            exact lt_irrefl _ short).le)
        have cost := (eq_div_iff hk.ne').mp eq
        have pos : 0 ≤ t (n + 1) - t n := by rw [eq]; positivity
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left (cap n (by omega)) pos]
      next => exact False.elim (short.ne w)
  exact (le_div_iff₀ (by positivity)).mpr
    (sum.trans (mul_le_mul_of_nonneg_left (by linarith [before n le_rfl]) hM))

/-- A run of the controller from exact initial data meets its global budget,
provided the local velocity bounds hold on the intervals actually taken. -/
theorem controlled_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {y : ℝ → E} {t k : ℕ → ℝ} {u : ℕ → E} {n : ℕ} {L rate T : ℝ}
    (hL : 0 ≤ L) (hb : 0 < rate) (start : u 0 = y (t 0))
    (before : ∀ i < n, t i < T)
    (mesh : ∀ i < n, t (i + 1) - t i = width (T - t i) rate (k i))
    (run : ∀ i < n, u (i + 1) = euler f (t i) (t (i + 1)) (u i))
    (lip : ∀ i < n, ∀ x z, dist (f (t i) x) (f (t i) z) ≤ L * dist x z)
    (ode : ∀ i < n, ∀ s ∈ Icc (t i) (t (i + 1)), HasDerivAt y (f s (y s)) s)
    (velocity : ∀ i < n, ∀ s ∈ Ico (t i) (t (i + 1)),
      dist (f s (y s)) (f (t i) (y (t i))) ≤ k i * (s - t i)) :
    dist (u n) (y (t n)) ≤ rate * (t n - t 0) * Real.exp (L * (t n - t 0)) := by
  have inc : ∀ i < n, t i ≤ t (i + 1) := by
    intro i hi
    rw [← sub_nonneg, mesh i hi]
    exact (width_valid (sub_pos.mpr (before i hi)) hb).1.le
  have defect : ∀ i < n, dist (euler f (t i) (t (i + 1)) (y (t i))) (y (t (i + 1))) ≤
      rate * (t (i + 1) - t i) := by
    intro i hi
    refine (euler_defect (inc i hi) (ode i hi) (velocity i hi)).trans ?_
    rw [mesh i hi]
    exact width_budget (sub_pos.mpr (before i hi)) hb
  simpa only [start, dist_self, zero_add] using
    global_error (step := fun i => euler f (t i) (t (i + 1))) hL hb.le inc run
      (fun i hi => euler_stable (inc i hi) (lip i hi) _ _) defect

section Event

variable {g sample : ℝ → ℝ} {a b ε m : ℝ}

/-- Each round costs one midpoint evaluation. If the sample is too close to
zero to resolve its sign, return that midpoint immediately. -/
noncomputable def locate (sample : ℝ → ℝ) (ε : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => (a + b) / 2
  | n + 1, a, b =>
    let c := (a + b) / 2
    let v := sample c
    if v < -ε then locate sample ε n c b
    else if ε < v then locate sample ε n a c
    else c

/-- The lower slope bound turns an unresolved sign into a time error.
Otherwise one half of the bracket can safely be discarded. -/
theorem locate_error {τ : ℝ} (hm : 0 < m)
    (approx : ∀ x ∈ Icc a b, |sample x - g x| ≤ ε)
    (slope : ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, x ≤ z → m * (z - x) ≤ g z - g x)
    (inside : τ ∈ Icc a b) (root : g τ = 0) (n : ℕ) :
    |locate sample ε n a b - τ| ≤ max ((b - a) / 2 * (1 / 2) ^ n) (2 * ε / m) := by
  induction n generalizing a b with
  | zero =>
    rw [locate, pow_zero, mul_one]
    exact le_max_of_le_left (abs_le.mpr ⟨by linarith [inside.2], by linarith [inside.1]⟩)
  | succ n ih =>
    let c := (a + b) / 2
    have hc : c ∈ Icc a b := by
      unfold c
      constructor <;> linarith [inside.1, inside.2]
    obtain ⟨lo, hi⟩ := abs_le.mp (approx c hc)
    rw [locate]
    split
    next h =>
      change sample c < -ε at h
      have le : c ≤ τ := by
        by_contra! hτ
        have p := mul_pos hm (sub_pos.mpr hτ)
        linarith [slope τ inside c hc hτ.le]
      have sub : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1 le_rfl
      have width : (b - a) / 2 * (1 / 2 : ℝ) ^ (n + 1) = (b - c) / 2 * (1 / 2) ^ n := by
        unfold c
        rw [pow_succ]
        ring
      rw [width]
      exact ih (fun x hx => approx x (sub hx))
        (fun x hx z hz => slope x (sub hx) z (sub hz)) ⟨le, inside.2⟩
    next h =>
      change ¬ sample c < -ε at h
      split
      next h' =>
        change ε < sample c at h'
        have le : τ ≤ c := by
          by_contra! hτ
          have p := mul_pos hm (sub_pos.mpr hτ)
          linarith [slope c hc τ inside hτ.le]
        have sub : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
        have width : (b - a) / 2 * (1 / 2 : ℝ) ^ (n + 1) = (c - a) / 2 * (1 / 2) ^ n := by
          unfold c
          rw [pow_succ]
          ring
        rw [width]
        exact ih (fun x hx => approx x (sub hx))
          (fun x hx z hz => slope x (sub hx) z (sub hz)) ⟨inside.1, le⟩
      next h' =>
        change ¬ ε < sample c at h'
        apply le_max_of_le_right
        apply (le_div_iff₀ hm).mpr
        change |c - τ| * m ≤ _
        rcases le_total τ c with le | le
        · rw [abs_of_nonneg (sub_nonneg.mpr le)]
          linarith [slope τ inside c hc le]
        · rw [abs_of_nonpos (sub_nonpos.mpr le)]
          linarith [slope c hc τ inside le]

/-- **Certified event location.** With endpoint signs separated from the sample
error and a positive lower slope, there is exactly one crossing in the bracket.
After at most `n` midpoint evaluations the error is at most the larger of the
halved radius and `2 * ε / m`. For a decreasing event, negate both functions. -/
theorem event_error (hab : a ≤ b) (hm : 0 < m)
    (cont : ContinuousOn g (Icc a b))
    (approx : ∀ x ∈ Icc a b, |sample x - g x| ≤ ε)
    (slope : ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, x ≤ z → m * (z - x) ≤ g z - g x)
    (left : sample a ≤ -ε) (right : ε ≤ sample b) (n : ℕ) :
    ∃ τ ∈ Icc a b, g τ = 0 ∧ (∀ x ∈ Icc a b, g x = 0 → x = τ) ∧
      |locate sample ε n a b - τ| ≤ max ((b - a) / 2 * (1 / 2) ^ n) (2 * ε / m) := by
  have ha := (abs_le.mp (approx a (left_mem_Icc.mpr hab))).1
  have hb := (abs_le.mp (approx b (right_mem_Icc.mpr hab))).2
  obtain ⟨τ, hτ, root⟩ := intermediate_value_Icc hab cont
    (show (0 : ℝ) ∈ Icc (g a) (g b) from ⟨by linarith, by linarith⟩)
  have mono : StrictMonoOn g (Icc a b) := by
    intro x hx z hz lt
    exact sub_pos.mp ((mul_pos hm (sub_pos.mpr lt)).trans_le (slope x hx z hz lt.le))
  exact ⟨τ, hτ, root, fun x hx h => mono.injOn hx hτ (h.trans root.symm),
    locate_error hm approx slope hτ root n⟩

/-- Convert a uniform state error to an event error using the sensitivity
of the event observable. This needs a bound at the query times, including
midpoints between accepted solver steps. -/
theorem sample_error {E : Type*} [PseudoMetricSpace E] {v y : ℝ → E}
    {obs : ℝ → E → ℝ} {C δ : ℝ} (hC : 0 ≤ C)
    (state : ∀ s ∈ Icc a b, dist (v s) (y s) ≤ δ)
    (lip : ∀ s ∈ Icc a b, ∀ x z, dist (obs s x) (obs s z) ≤ C * dist x z) :
    ∀ s ∈ Icc a b, |obs s (v s) - obs s (y s)| ≤ C * δ := by
  intro s hs
  rw [← Real.dist_eq]
  exact (lip s hs _ _).trans (mul_le_mul_of_nonneg_left (state s hs) hC)

end Event

/-! ### A threshold on a uniformly accelerated trajectory -/

/-- For `y' = 2t`, `y(4) = 16`, locate `y = 20` using only the Euler line.
The exact path is `t²`. The local estimate at *each* query time supplies
the event certificate. One bisection round already achieves the guaranteed
radius of `1/4` for this sample accuracy. -/
theorem accelerated_crossing :
    ∃ τ ∈ Icc (4 : ℝ) 5, τ ^ 2 = 20 ∧
      |locate (fun s => euler (fun t (_ : ℝ) => 2 * t) 4 s 16 - 20) 1 1 4 5 - τ| ≤ 1 / 4 := by
  let f := fun (t _ : ℝ) => 2 * t
  let sample := fun s => euler f 4 s 16 - 20
  let g := fun s : ℝ => s ^ 2 - 20
  have approx : ∀ s ∈ Icc (4 : ℝ) 5, |sample s - g s| ≤ 1 := by
    intro s hs
    have d := euler_defect (f := f) (y := fun x => x ^ 2) (K := 2) hs.1
      (fun x _ => by simpa [f] using hasDerivAt_pow 2 x)
      (fun x hx => by
        rw [Real.dist_eq]
        unfold f
        rw [abs_of_nonneg (by linarith [hx.1])]
        exact le_of_eq (by ring))
    rw [Real.dist_eq, show (4 : ℝ) ^ 2 = 16 by norm_num] at d
    unfold sample g
    rw [sub_sub_sub_cancel_right]
    refine d.trans ?_
    nlinarith [hs.1, hs.2]
  have slope : ∀ x ∈ Icc (4 : ℝ) 5, ∀ z ∈ Icc (4 : ℝ) 5,
      x ≤ z → 8 * (z - x) ≤ g z - g x := by
    intro x hx z hz h
    unfold g
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ z + x - 8 by linarith [hx.1, hz.1])]
  obtain ⟨τ, hτ, root, _, bound⟩ := event_error (by norm_num) (by norm_num)
    (by unfold g; fun_prop) approx slope (by norm_num [sample, euler, f])
    (by norm_num [sample, euler, f]) 1
  refine ⟨τ, hτ, sub_eq_zero.mp root, ?_⟩
  norm_num [max_eq_left] at bound
  exact bound

end QMKitChecks.AdaptiveODE
