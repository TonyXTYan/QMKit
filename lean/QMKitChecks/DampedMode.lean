import QMKitChecks.FluidLoop

/-!
# The damped sound mode of `fluid.damped_mode`

Write q = ωx and p = x′ for the real displacement x. The energy in these units is
(q² + p²)/2. The method takes a step of the continuous, linear oscillator. It has
no sample and hold, delay or noise. The proofs use exact real arithmetic.
-/

namespace QMKitChecks.DampedMode

noncomputable section

structure Mode where
  q : ℝ
  p : ℝ
  loss : ℝ

structure Coeff where
  turn : ℝ
  half : ℝ
  twice : ℝ
  denom : ℝ

def prepare (ω Γ h : ℝ) : Coeff :=
  ⟨ω * h, ω * h / 2, 2 * (Γ * h), 1 + Γ * h + (ω * h / 2) * (ω * h / 2)⟩

def step (c : Coeff) (x : Mode) : Mode :=
  let m := (x.p - c.half * x.q) / c.denom
  ⟨x.q + c.turn * m, 2 * m - x.p, x.loss + c.twice * m * m⟩

def run (c : Coeff) (x : Mode) : ℕ → Mode
  | 0 => x
  | n+1 => step c (run c x n)

/- Count one per scalar operation. A let-bound answer costs nothing to read again.
The counter omits input checks, loop control and storage. -/
private def op (v : ℝ) : StateM ℕ ℝ := fun n => (v, n + 1)

private def setup (ω Γ h : ℝ) : StateM ℕ Coeff := do
  let t ← op (ω * h)
  let b ← op (Γ * h)
  let a ← op (t / 2)
  let e ← op (2 * b)
  let d ← op ((← op (1 + b)) + (← op (a * a)))
  return ⟨t, a, e, d⟩

private def loop (c : Coeff) (x : Mode) : ℕ → StateM ℕ Mode
  | 0 => pure x
  | n+1 => do
    let y ← loop c x n
    let s ← op (y.p - (← op (c.half * y.q)))
    let m ← op (s / c.denom)
    let q ← op (y.q + (← op (c.turn * m)))
    let p ← op ((← op (2 * m)) - y.p)
    let loss ← op (y.loss + (← op ((← op (c.twice * m)) * m)))
    return ⟨q, p, loss⟩

def counted (ω Γ h : ℝ) (x : Mode) (n : ℕ) : StateM ℕ Mode := do
  loop (← setup ω Γ h) x n

private theorem loop_cost (c : Coeff) (x : Mode) (n k : ℕ) :
    (loop c x n).run k = (run c x n, k + 10 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop]
    change (let r := (loop c x n).run k; (step c r.1, r.2 + 10)) = _
    rw [ih, run]
    simp only [Nat.mul_succ, Nat.add_assoc]

/-- The three returned values of the instrumented loop and its exact operation count. -/
theorem work (ω Γ h : ℝ) (x : Mode) (n : ℕ) :
    (counted ω Γ h x n).run 0 = (run (prepare ω Γ h) x n, 7 + 10 * n) :=
  loop_cost _ _ _ _

variable {ω Γ h : ℝ}

/-- The explicit formula in the loop solves both implicit midpoint equations. -/
theorem midpoint (hΓ : 0 ≤ Γ) (hh : 0 ≤ h) (x : Mode) :
    let y := step (prepare ω Γ h) x
    y.q - x.q = h / 2 * (ω * y.p + ω * x.p) ∧
    y.p - x.p = h / 2 * ((-ω * y.q - 2 * Γ * y.p) + (-ω * x.q - 2 * Γ * x.p)) ∧
    y.loss - x.loss = 2 * (Γ * h) * ((y.p + x.p) / 2) ^ 2 := by
  let a := ω * h / 2
  let m := (x.p - a * x.q) / (1 + Γ * h + a * a)
  have he : m * (1 + Γ * h + a * a) = x.p - a * x.q :=
    div_mul_cancel₀ _ (ne_of_gt (by nlinarith [mul_nonneg hΓ hh, sq_nonneg a]))
  dsimp only [step, prepare]
  unfold a at he
  refine ⟨by ring, ?_, by ring⟩
  unfold m a at he
  linear_combination 2 * he

def energy (x : Mode) : ℝ := (x.q ^ 2 + x.p ^ 2) / 2

/-- The energy missing at the endpoint equals the midpoint sum, at any step size. -/
theorem balance (hΓ : 0 ≤ Γ) (hh : 0 ≤ h) (x : Mode) (n : ℕ) :
    let y := run (prepare ω Γ h) x n
    energy y + y.loss = energy x + x.loss ∧ x.loss ≤ y.loss := by
  induction n with
  | zero => exact ⟨rfl, le_rfl⟩
  | succ n ih =>
    let z := run (prepare ω Γ h) x n
    let y := step (prepare ω Γ h) z
    obtain ⟨hq, hp, hl⟩ := midpoint (ω := ω) hΓ hh z
    change energy y + y.loss = energy x + x.loss ∧ x.loss ≤ y.loss
    constructor
    · rw [← ih.1]
      change energy y + y.loss = energy z + z.loss
      unfold energy
      linear_combination (y.q + z.q) / 2 * hq + (y.p + z.p) / 2 * hp + hl
    · exact le_trans ih.2 (sub_nonneg.mp (hl.symm ▸ by positivity))

/-- Length of the vector of quadratures. -/
def size (q p : ℝ) : ℝ := Real.sqrt (q ^ 2 + p ^ 2)

theorem size_sq (q p : ℝ) : size q p ^ 2 = q ^ 2 + p ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem components (q p : ℝ) : |q| ≤ size q p ∧ |p| ≤ size q p :=
  ⟨Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg p]),
   Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg q])⟩

/-- A componentwise bound on the two equation residuals. -/
def Residual (ω Γ h q p Q P r : ℝ) : Prop :=
  |Q - q - h / 2 * (ω * P + ω * p)| ≤ r ∧
  |P - p - h / 2 * ((-ω * Q - 2 * Γ * P) + (-ω * q - 2 * Γ * p))| ≤ r

/-- Disturbing either midpoint equation by at most r adds at most 2r to the norm.
In particular the exact step, also applied to a difference, is non-expansive. -/
theorem stability (hΓ : 0 ≤ Γ) (hh : 0 ≤ h) {q p Q P r : ℝ}
    (hr : Residual ω Γ h q p Q P r) :
    size Q P ≤ size q p + 2 * r := by
  let u := Q - q - h / 2 * (ω * P + ω * p)
  let v := P - p - h / 2 * ((-ω * Q - 2 * Γ * P) + (-ω * q - 2 * Γ * p))
  have hu : |u| ≤ r := hr.1
  have hv : |v| ≤ r := hr.2
  have hr0 := le_trans (abs_nonneg _) hu
  have hmul (a b c : ℝ) (ha : |a| ≤ r) (hb : |b| ≤ c) : a * b ≤ r * c :=
    (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul ha hb (abs_nonneg _) hr0))
  have eqn : size Q P ^ 2 - size q p ^ 2 =
      u * Q + u * q + v * P + v * p - Γ * h * (P + p) ^ 2 := by
    rw [size_sq, size_sq]
    unfold u v
    ring
  have ht : 0 ≤ size Q P := Real.sqrt_nonneg _
  have hs : 0 ≤ size q p := Real.sqrt_nonneg _
  by_cases hpos : 0 < size Q P + size q p
  · apply le_of_mul_le_mul_right _ hpos
    linarith only [eqn, hmul _ _ _ hu (components Q P).1, hmul _ _ _ hu (components q p).1,
      hmul _ _ _ hv (components Q P).2, hmul _ _ _ hv (components q p).2,
      show 0 ≤ Γ * h * (P + p) ^ 2 by positivity]
  · linarith

/-- Trapezoid error for the integral of f′. Two mean-value bounds give a
conservative constant and require only a uniform bound on f′′′. -/
theorem trapezoid {f g j k : ℝ → ℝ} {t M : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hf : ∀ s, HasDerivAt f (g s) s)
    (hg : ∀ s, HasDerivAt g (j s) s)
    (hj : ∀ s, HasDerivAt j (k s) s)
    (hk : ∀ s ∈ Set.Icc t (t+h), |k s| ≤ M) :
    |f (t+h) - f t - h / 2 * (g (t+h) + g t)| ≤ M * h ^ 3 / 2 := by
  let D := fun s => g s - (s - t) * j s
  have hD (s : ℝ) : HasDerivAt D (-((s - t) * k s)) s := by
    convert (hg s).sub (((hasDerivAt_id' s).sub_const t).mul (hj s)) using 1
    ring
  have hbound (s : ℝ) (hs : s ∈ Set.Ico t (t+h)) : ‖-((s - t) * k s)‖ ≤ h * M := by
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact mul_le_mul (by linarith [hs.2]) (hk s (Set.Ico_subset_Icc_self hs)) (abs_nonneg _) hh
  let F := fun s => 2 * (f s - f t) - (s - t) * (g s + g t)
  have hF (s : ℝ) : HasDerivAt F (D s - D t) s := by
    convert ((hf s).sub_const (f t) |>.const_mul 2).sub
      (((hasDerivAt_id' s).sub_const t).mul ((hg s).add_const (g t))) using 1
    unfold D
    ring
  have hmid (s : ℝ) (hs : s ∈ Set.Ico t (t+h)) : ‖D s - D t‖ ≤ h * M * h :=
    (norm_image_sub_le_of_norm_deriv_le_segment' (fun x _ => (hD x).hasDerivWithinAt)
      hbound s (Set.Ico_subset_Icc_self hs)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity))
  have hs := norm_image_sub_le_of_norm_deriv_le_segment' (fun x _ => (hF x).hasDerivWithinAt)
      hmid (t+h) (by exact ⟨by linarith, le_rfl⟩)
  rw [Real.norm_eq_abs, abs_le] at hs
  dsimp [F] at hs
  rw [abs_le]
  constructor <;> linarith

/-- Both quadratures of any exact trajectory. -/
def Solves (ω Γ : ℝ) (q p : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt q (ω * p t) t ∧ HasDerivAt p (-ω * q t - 2 * Γ * p t) t

def dq (ω : ℝ) (p : ℝ → ℝ) (t : ℝ) := ω * p t
def dp (ω Γ : ℝ) (q p : ℝ → ℝ) (t : ℝ) := -ω * q t - 2 * Γ * p t

variable {q p : ℝ → ℝ}

/-- Scale any sound wave of the continuous feedback law into energy coordinates.
No division by frequency or by the damped frequency is needed. -/
theorem from_sound {x v : ℝ → ℝ} (H : FluidLoop.Sound ω Γ x v) :
    Solves ω Γ (fun t => ω * x t) v := by
  intro t
  refine ⟨(H.place t).const_mul ω, (H.rate t).congr_deriv ?_⟩
  ring

/-- The mechanical energy falls at the rate used in the midpoint sum. -/
theorem power (H : Solves ω Γ q p) (t : ℝ) :
    HasDerivAt (fun s => (q s ^ 2 + p s ^ 2) / 2) (-(2 * Γ * p t ^ 2)) t := by
  refine ((((H t).1.fun_pow 2).fun_add ((H t).2.fun_pow 2)).div_const 2).congr_deriv ?_
  simp
  ring

/-- Time differentiation preserves the constant-coefficient equation, even at critical damping. -/
theorem Solves.next (H : Solves ω Γ q p) : Solves ω Γ (dq ω p) (dp ω Γ q p) := by
  intro t
  exact ⟨(H t).2.const_mul ω, ((H t).1.const_mul (-ω)).sub ((H t).2.const_mul (2 * Γ))⟩

theorem Solves.bound (H : Solves ω Γ q p) (hΓ : 0 ≤ Γ) {t : ℝ} (ht : 0 ≤ t) :
    size (q t) (p t) ≤ size (q 0) (p 0) := by
  let e := fun s => q s * q s + p s * p s
  have he (s : ℝ) : HasDerivAt e (-(4 * Γ * p s ^ 2)) s := by
    convert (power H s).mul_const 2 using 1
    · ext t
      dsimp [e]
      ring
    · ring
  have hm : Antitone e := antitone_of_deriv_nonpos (fun s => (he s).differentiableAt)
    fun s => by rw [(he s).deriv]; exact neg_nonpos.mpr (by positivity)
  apply Real.sqrt_le_sqrt
  simpa only [pow_two, e] using hm ht

private theorem generator_bound {u v B : ℝ} (hw : 0 ≤ ω) (hΓ : 0 ≤ Γ)
    (hv : |u| ≤ B ∧ |v| ≤ B) :
    |ω * v| ≤ (ω + 2 * Γ) * B ∧ |-ω * u - 2 * Γ * v| ≤ (ω + 2 * Γ) * B := by
  have hB := (abs_nonneg u).trans hv.1
  constructor
  · rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_mul (by linarith) hv.2 (abs_nonneg _) (by positivity)
  · apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hw, abs_of_nonneg (show 0 ≤ 2 * Γ by positivity),
      add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hv.1 hw) (mul_le_mul_of_nonneg_left hv.2 (by positivity))

/-- Bound on the residuals of samples of the exact solution in one midpoint step. -/
theorem local_error (hw : 0 ≤ ω) (hΓ : 0 ≤ Γ) (hh : 0 ≤ h)
    (H : Solves ω Γ q p) {t : ℝ} (ht : 0 ≤ t) :
    Residual ω Γ h (q t) (p t) (q (t+h)) (p (t+h))
      ((ω + 2 * Γ) ^ 3 * size (q 0) (p 0) * h ^ 3 / 2) := by
  let q₁ := dq ω p
  let p₁ := dp ω Γ q p
  let q₂ := dq ω p₁
  let p₂ := dp ω Γ q₁ p₁
  let M := (ω + 2 * Γ) ^ 3 * size (q 0) (p 0)
  have hM : 0 ≤ M := by unfold M size; positivity
  have bound (s : ℝ) (hs : s ∈ Set.Icc t (t+h)) :
      |dq ω p₂ s| ≤ M ∧ |dp ω Γ q₂ p₂ s| ≤ M := by
    have h0 := H.bound hΓ (ht.trans hs.1)
    have h1 := generator_bound hw hΓ
      (And.intro ((components (q s) (p s)).1.trans h0) ((components (q s) (p s)).2.trans h0))
    have h3 := generator_bound hw hΓ (generator_bound hw hΓ h1)
    unfold M
    rw [show (ω + 2 * Γ) ^ 3 * size (q 0) (p 0) =
        (ω + 2 * Γ) * ((ω + 2 * Γ) * ((ω + 2 * Γ) * size (q 0) (p 0))) by ring]
    exact h3
  exact ⟨trapezoid (f := q) (g := q₁) (j := q₂) (k := dq ω p₂) (t := t) hh hM (fun s => (H s).1) (fun s => (H.next s).1)
            (fun s => (H.next.next s).1) (fun s hs => (bound s hs).1),
         trapezoid (f := p) (g := p₁) (j := p₂) (k := dp ω Γ q₂ p₂) (t := t) hh hM (fun s => (H s).2) (fun s => (H.next s).2)
            (fun s => (H.next.next s).2) (fun s hs => (bound s hs).2)⟩

/-- Subtracting a numerical step leaves the residuals unchanged. -/
theorem Residual.sub_step {q p Q P r : ℝ} (H : Residual ω Γ h q p Q P r)
    (hΓ : 0 ≤ Γ) (hh : 0 ≤ h) (x : Mode) :
    let y := step (prepare ω Γ h) x
    Residual ω Γ h (q - x.q) (p - x.p) (Q - y.q) (P - y.p) r := by
  obtain ⟨hq, hp, _⟩ := midpoint (ω := ω) hΓ hh x
  constructor
  · refine (abs_eq_abs.mpr (Or.inl ?_)).le.trans H.1
    linarith only [hq]
  · refine (abs_eq_abs.mpr (Or.inl ?_)).le.trans H.2
    linarith only [hp]

/-- Compare the exact loop to any trace with bounded equation residuals. Each
step contributes at most twice its residual, with no exponential amplification.
This does not assume a particular source or magnitude of round-off. -/
theorem trace_error (hΓ : 0 ≤ Γ) (hh : 0 ≤ h) (x : Mode) {n : ℕ}
    (u v r : ℕ → ℝ)
    (H : ∀ i < n, Residual ω Γ h (u i) (v i) (u (i+1)) (v (i+1)) (r i)) :
    let y := run (prepare ω Γ h) x n
    size (u n - y.q) (v n - y.p) ≤
      size (u 0 - x.q) (v 0 - x.p) + ∑ i ∈ Finset.range n, 2 * r i := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    have hs := (H n (Nat.lt_succ_self n)).sub_step hΓ hh (run (prepare ω Γ h) x n)
    dsimp only [run]
    rw [Finset.sum_range_succ, ← add_assoc]
    exact (stability hΓ hh hs).trans
      (add_le_add_left (ih (fun i hi => H i (Nat.lt_succ_of_lt hi))) _)

/-- Global error for every solution of the two real equations, with any non-negative
frequency and damping. It grows at most linearly with the duration at fixed step. -/
theorem global_error (hw : 0 ≤ ω) (hΓ : 0 ≤ Γ) (hh : 0 ≤ h) (H : Solves ω Γ q p) (n : ℕ) :
    let y := run (prepare ω Γ h) ⟨q 0, p 0, 0⟩ n
    size (q (n * h) - y.q) (p (n * h) - y.p) ≤
      n * h * h ^ 2 * (ω + 2 * Γ) ^ 3 * size (q 0) (p 0) := by
  let r := (ω + 2 * Γ) ^ 3 * size (q 0) (p 0) * h ^ 3 / 2
  have hsample (i : ℕ) (_ : i < n) : Residual ω Γ h (q (i*h)) (p (i*h))
      (q ((↑(i+1 : ℕ) : ℝ) * h)) (p ((↑(i+1 : ℕ) : ℝ) * h)) r := by
    rw [Nat.cast_succ, add_mul, one_mul]
    exact local_error hw hΓ hh H (by positivity)
  have ht := trace_error hΓ hh ⟨q 0, p 0, 0⟩ (n := n)
    (fun i => q (i*h)) (fun i => p (i*h)) (fun _ => r) hsample
  simp only [Nat.cast_zero, zero_mul, sub_self, show size 0 0 = 0 by simp [size], zero_add,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  exact ht.trans (by right; unfold r; ring)

/-- At duration T, the proven upper bound falls by a factor of four when n doubles. -/
theorem fixed_time (hw : 0 ≤ ω) (hΓ : 0 ≤ Γ) {T : ℝ} (hT : 0 ≤ T)
    (H : Solves ω Γ q p) {n : ℕ} (hn : 0 < n) :
    let y := run (prepare ω Γ (T / n)) ⟨q 0, p 0, 0⟩ n
    size (q T - y.q) (p T - y.p) ≤
      T ^ 3 * (ω + 2 * Γ) ^ 3 * size (q 0) (p 0) / (n : ℝ) ^ 2 := by
  have he : (n : ℝ) * (T / n) = T := mul_div_cancel₀ _ (by positivity)
  have ht := global_error hw hΓ (show 0 ≤ T / n by positivity) H n
  rw [he] at ht
  exact ht.trans (by right; rw [div_pow]; ring)

/-- A bound on the state gives a bound on its energy, with the radius of the
ball containing both states as the Lipschitz constant. -/
theorem energy_error {a b c d R : ℝ} (hx : a ^ 2 + b ^ 2 ≤ R ^ 2)
    (hy : c ^ 2 + d ^ 2 ≤ R ^ 2) (hR : 0 ≤ R) :
    |(a ^ 2 + b ^ 2) / 2 - (c ^ 2 + d ^ 2) / 2| ≤ size (a-c) (b-d) * R := by
  have hs : (a+c)^2 + (b+d)^2 ≤ 4 * R^2 := by
    linarith only [hx, hy, sq_nonneg (a-c), sq_nonneg (b-d)]
  apply le_of_sq_le_sq _ (by unfold size; positivity)
  rw [sq_abs, mul_pow, size_sq]
  have hu := mul_le_mul_of_nonneg_left hs (show 0 ≤ (a-c)^2 + (b-d)^2 by positivity)
  linarith only [hu, sq_nonneg (a*d-b*c)]

/-- The independent sum of the energy lost converges to the loss of the continuous mode. -/
theorem loss_error (hw : 0 ≤ ω) (hΓ : 0 ≤ Γ) {T : ℝ} (hT : 0 ≤ T)
    (H : Solves ω Γ q p) {n : ℕ} (hn : 0 < n) :
    let y := run (prepare ω Γ (T / n)) ⟨q 0, p 0, 0⟩ n
    |y.loss - ((q 0 ^ 2 + p 0 ^ 2) / 2 - (q T ^ 2 + p T ^ 2) / 2)| ≤
      T ^ 3 * (ω + 2 * Γ) ^ 3 * size (q 0) (p 0) ^ 2 / (n : ℝ) ^ 2 := by
  let y := run (prepare ω Γ (T / n)) ⟨q 0, p 0, 0⟩ n
  let R := size (q 0) (p 0)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hx : q T ^ 2 + p T ^ 2 ≤ R ^ 2 := by
    rw [← size_sq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (H.bound hΓ hT) _
  obtain ⟨he, hn'⟩ := balance (ω := ω) hΓ (show 0 ≤ T / n by positivity) ⟨q 0, p 0, 0⟩ n
  change (y.q ^ 2 + y.p ^ 2) / 2 + y.loss = (q 0 ^ 2 + p 0 ^ 2) / 2 + 0 at he
  change 0 ≤ y.loss at hn'
  have hy : y.q ^ 2 + y.p ^ 2 ≤ R ^ 2 := by unfold R; rw [size_sq]; linarith
  have hbound := (energy_error hx hy hR).trans
    (mul_le_mul_of_nonneg_right (fixed_time hw hΓ hT H hn) hR)
  have heq : y.loss - ((q 0 ^ 2 + p 0 ^ 2) / 2 - (q T ^ 2 + p T ^ 2) / 2) =
      (q T ^ 2 + p T ^ 2) / 2 - (y.q ^ 2 + y.p ^ 2) / 2 := by linarith only [he]
  dsimp only
  rw [heq]
  exact hbound.trans (by right; unfold R; ring)

end

end QMKitChecks.DampedMode
