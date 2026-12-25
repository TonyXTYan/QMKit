/-
What the path-integral lab adds up: `kernels`, `KinkSum`, `RandomPaths` and `Slices` in `demos/parts/path-sums.js`.
-/
import QMKitChecks.PathTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The sums of the path-integral lab

Slices of time, for a particle in a trap `½ω²x²` with the mass 1:

* `one_slice` : with `A = c` and `B = dt` the kernel of the code is the arrow of one straight piece, the potential taken half at its start and half at its
  end.
* `slices_join` : two such kernels, of `m` and of `n` slices, multiplied and added up over all places between them, give the one of `m + n` slices, where
  `kernels` gets `A` and `B` from its two recurrences. So the one number that the lab has for all kinks together is the sum over every place of every kink.
  Added up means here out to equal distances from the place of least action, further and further, because these arrows never get shorter.
* `slices_tend` : with more and more slices `A` and `B` tend to `cos ωt` and `sin(ωt)/ω`, which is `swing`, the exact kernel.
* `slices_free` : without a trap one slice is as good as many.

A steady force `F`, and paths drawn at random:

* `leg_action` : the bent piece of path that `bow` draws obeys `ẍ = F`, and its action is that of a straight one, and `Ft(p + q)/2 − F²t³/24`.
* `force_shift` : so with a force every kink's action is that without one and with the detector `F·t²` further down, and one more angle `common` that all
  share.
* `extra_action`, `zigzag_split` : a path costs more than the one of least action by the action of what it wanders off alone, and behind slits by that of its
  one kink and that of its two zigzags.
* `walk_action`, `mean_arrow` : for a zigzag of steps drawn from the normal law that is its own action, and the mean of all arrows `e^{iS/ħ}` is `(1 −
  i·spread)^(−kinks/2)`, which is what `paths.mean_arrow` gives.
* `walk_spread` : in imaginary time the zigzags drawn are as wide as they should be, `ħ·t₁t₂/(t₁ + t₂)` in the square, which is `ħ·HALF/2` at half time
  (`middle`).

Not here: the wall's midpoint rule, the picture `map`, and the magnifier over a path.
-/

namespace QMKitChecks.LabPaths

open Real MeasureTheory Filter Topology Finset
open Complex (I)

/-! ### `kernels` -/

/-- One of the two lists in `kernels`: `v[j] = 2c·v[j − 1] − v[j − 2]`. -/
noncomputable def list (c v₀ v₁ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | 1 => v₁
  | j + 2 => 2 * c * list c v₀ v₁ (j + 1) - list c v₀ v₁ j

/-- `c`. -/
noncomputable def middle (dt trap : ℝ) : ℝ := 1 - (dt * trap) ^ 2 / 2

/-- `A` and `B` after `n` slices. -/
noncomputable def A (dt trap : ℝ) (n : ℕ) : ℝ := list (middle dt trap) 1 (middle dt trap) n
noncomputable def B (dt trap : ℝ) (n : ℕ) : ℝ := list (middle dt trap) 0 dt n

/-- `(1 − c²)/dt²`. -/
noncomputable def pull (dt trap : ℝ) : ℝ := trap ^ 2 * (1 - (dt * trap) ^ 2 / 4)

lemma list_next (dt trap : ℝ) (n : ℕ) : A dt trap (n + 1) = middle dt trap * A dt trap n - pull dt trap * dt * B dt trap n ∧
    B dt trap (n + 1) = dt * A dt trap n + middle dt trap * B dt trap n := by
  induction n with
  | zero => simp [A, B, list]
  | succ n ih =>
    have h1 : A dt trap (n + 1 + 1) = 2 * middle dt trap * A dt trap (n + 1) - A dt trap n := rfl
    have h2 : B dt trap (n + 1 + 1) = 2 * middle dt trap * B dt trap (n + 1) - B dt trap n := rfl
    have hc : middle dt trap ^ 2 + pull dt trap * dt ^ 2 = 1 := by simp only [middle, pull]; ring
    rw [h1, h2, ih.1, ih.2]
    constructor
    · linear_combination A dt trap n * hc
    · linear_combination B dt trap n * hc

/-- **Slices add up**: `m` and then `n`, as for the cosine and the sine of a sum. -/
theorem list_add (dt trap : ℝ) (m n : ℕ) : A dt trap (m + n) = A dt trap m * A dt trap n - pull dt trap * B dt trap m * B dt trap n ∧
    B dt trap (m + n) = A dt trap m * B dt trap n + B dt trap m * A dt trap n := by
  induction n with
  | zero => simp [A, B, list]
  | succ n ih =>
    rw [← add_assoc, (list_next dt trap (m + n)).1, (list_next dt trap (m + n)).2, (list_next dt trap n).1, (list_next dt trap n).2, ih.1, ih.2]
    constructor <;> ring

lemma list_unit (dt trap : ℝ) (n : ℕ) : A dt trap n ^ 2 + pull dt trap * B dt trap n ^ 2 = 1 := by
  induction n with
  | zero => simp [A, B, list]
  | succ n ih =>
    have hc : middle dt trap ^ 2 + pull dt trap * dt ^ 2 = 1 := by simp only [middle, pull]; ring
    rw [(list_next dt trap n).1, (list_next dt trap n).2]
    linear_combination (A dt trap n ^ 2 + pull dt trap * B dt trap n ^ 2) * hc + ih

/-- The kernel that the lab has for a pair `A`, `B`: `√(1/2πiħB)·e^{i(A(x² + y²)/2 − xy)/ħB}`. -/
noncomputable def kernel (ħ a b x y : ℝ) : ℂ := (√(1 / (2 * π * ħ * b)) : ℝ) * Complex.exp ((((a * (x ^ 2 + y ^ 2) / 2 - x * y) / (ħ * b) - π / 4 : ℝ) : ℂ) * I)

/-- **One slice** is the arrow of a straight piece of path from `x` to `y`: its action is `(y − x)²/2dt` less the potential, half at each end, times `dt`. -/
theorem one_slice {ħ dt : ℝ} (hdt : dt ≠ 0) (hħ : ħ ≠ 0) (trap x y : ℝ) :
    kernel ħ (A dt trap 1) (B dt trap 1) x y = (√(1 / (2 * π * ħ * dt)) : ℝ) *
      Complex.exp (((((y - x) ^ 2 / (2 * dt) - dt * (trap ^ 2 * x ^ 2 / 2 + trap ^ 2 * y ^ 2 / 2) / 2) / ħ - π / 4 : ℝ) : ℂ) * I) := by
  rw [kernel, show B dt trap 1 = dt from rfl, show A dt trap 1 = middle dt trap from rfl]
  congr 3; norm_cast
  rw [middle]; field_simp; ring

/-- Where the kink of least action is, with `b₁` and `b₂` for the two parts and `b` for both. -/
noncomputable def least (b₁ b₂ b x z : ℝ) : ℝ := (x * b₂ + z * b₁) / b

/-- The angles of the two kernels are that of the whole, and a square of how far the kink is from there. -/
lemma angles_add {a₁ b₁ a₂ b₂ a b κ ħ : ℝ} (h1 : a₁ ^ 2 + κ * b₁ ^ 2 = 1) (h2 : a₂ ^ 2 + κ * b₂ ^ 2 = 1) (ha : a = a₁ * a₂ - κ * b₁ * b₂)
    (hb : b = a₁ * b₂ + b₁ * a₂) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) (hb0 : b ≠ 0) (hħ : ħ ≠ 0) (x y z : ℝ) :
    (a₁ * (x ^ 2 + y ^ 2) / 2 - x * y) / (ħ * b₁) + (a₂ * (y ^ 2 + z ^ 2) / 2 - y * z) / (ħ * b₂)
      = (a * (x ^ 2 + z ^ 2) / 2 - x * z) / (ħ * b) + b / (2 * ħ * b₁ * b₂) * (y - least b₁ b₂ b x z) ^ 2 := by
  have e1 : a₁ * b - b₂ = a * b₁ := by rw [hb, ha]; linear_combination b₂ * h1
  have e2 : a₂ * b - b₁ = a * b₂ := by rw [hb, ha]; linear_combination b₁ * h2
  rw [least]
  field_simp
  linear_combination (b₂ * x ^ 2) * e1 + (b₁ * z ^ 2) * e2 - b * y ^ 2 * hb

/-- The integral behind `slices_join`: a square angle `c(y − s)²`, added up from both sides of `s`. -/
lemma square_whole {c : ℝ} (hc : 0 < c) (s : ℝ) (k : ℂ) {f : ℝ → ℂ} (hf : ∀ y, f y = k * Complex.exp (((c * (y - s) ^ 2 : ℝ) : ℂ) * I)) :
    Tendsto (fun R : ℝ => ∫ y in (s - R)..(s + R), f y) atTop (𝓝 (k * ((√(π / c) : ℝ) * Complex.exp (π / 4 * I)))) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (Paths.osc (-(c * I))) volume a b := fun a b => (Paths.continuous_osc _).intervalIntegrable a b
  have hs : ∀ u : ℝ, Paths.osc (-(c * I)) (-u) = Paths.osc (-(c * I)) u := fun u => by rw [Paths.osc, Paths.osc]; push_cast; rw [neg_sq]
  have e2 : ∀ R : ℝ, ∫ y in (s - R)..(s + R), f y = k * (2 * ∫ u in (0 : ℝ)..R, Paths.osc (-(c * I)) u) := fun R => by
    have e : f = fun y => k * Paths.osc (-(c * I)) (y - s) := funext fun y => by rw [hf, Paths.osc]; congr 2; push_cast; ring
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right (fun u => Paths.osc (-(c * I)) u), sub_sub_cancel_left,
        add_sub_cancel_left,
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-R) 0) (hi 0 R)]
    have : ∫ u in (-R)..0, Paths.osc (-(c * I)) u = ∫ u in (0 : ℝ)..R, Paths.osc (-(c * I)) u := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := R) fun u => Paths.osc (-(c * I)) u
      rw [neg_zero] at this
      rw [← this]; exact intervalIntegral.integral_congr fun u _ => hs u
    rw [this]; ring
  have h1 : Tendsto (fun R : ℝ => ∫ u in (0 : ℝ)..R, Paths.osc (-(c * I)) u) atTop (𝓝 ((π / (-(c * I))) ^ (1 / 2 : ℂ) / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono fun T hT => Paths.fresnel hc hT) ?_
    exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hc)
  rw [funext e2]
  have := (h1.const_mul 2).const_mul k
  rwa [mul_div_cancel₀ _ two_ne_zero, Paths.root_eq hc] at this

lemma kernels_join {a₁ b₁ a₂ b₂ a b κ ħ : ℝ} (h1 : a₁ ^ 2 + κ * b₁ ^ 2 = 1) (h2 : a₂ ^ 2 + κ * b₂ ^ 2 = 1) (ha : a = a₁ * a₂ - κ * b₁ * b₂)
    (hb : b = a₁ * b₂ + b₁ * a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb0 : 0 < b) (hħ : 0 < ħ) (x z : ℝ) :
    Tendsto (fun R : ℝ => ∫ y in (least b₁ b₂ b x z - R)..(least b₁ b₂ b x z + R), kernel ħ a₁ b₁ x y * kernel ħ a₂ b₂ y z) atTop (𝓝 (kernel ħ a b x z)) := by
  have h := fun y => angles_add h1 h2 ha hb hb₁.ne' hb₂.ne' hb0.ne' hħ.ne' x y z
  have hc : 0 < b / (2 * ħ * b₁ * b₂) := by positivity
  have := square_whole hc (least b₁ b₂ b x z) ((√(1 / (2 * π * ħ * b₁)) * √(1 / (2 * π * ħ * b₂)) : ℝ) *
    Complex.exp ((((a * (x ^ 2 + z ^ 2) / 2 - x * z) / (ħ * b) - π / 2 : ℝ) : ℂ) * I)) (f := fun y => kernel ħ a₁ b₁ x y * kernel ħ a₂ b₂ y z) fun y => by
      rw [kernel, kernel, mul_mul_mul_comm, ← Complex.ofReal_mul]
      generalize ((√(1 / (2 * π * ħ * b₁)) * √(1 / (2 * π * ħ * b₂)) : ℝ) : ℂ) = G
      rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
      congr 4
      linear_combination h y
  refine this.trans (le_of_eq (congrArg 𝓝 ?_))
  rw [kernel, mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
  congr 2
  · rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      show 1 / (2 * π * ħ * b₁) * (1 / (2 * π * ħ * b₂)) * (π / (b / (2 * ħ * b₁ * b₂))) = 1 / (2 * π * ħ * b) by field_simp]
  · push_cast; ring

/-- **Two runs of slices join**: the kernels of `m` and `n` slices, added up over every place `y` between them, are that of `m + n`. This holds as long as the
`B` are positive, which is until the trap brings all paths together again. -/
theorem slices_join {ħ dt trap : ℝ} (hħ : 0 < ħ) {m n : ℕ} (hm : 0 < B dt trap m) (hn : 0 < B dt trap n) (hmn : 0 < B dt trap (m + n)) (x z : ℝ) :
    let s := least (B dt trap m) (B dt trap n) (B dt trap (m + n)) x z
    Tendsto (fun R : ℝ => ∫ y in (s - R)..(s + R), kernel ħ (A dt trap m) (B dt trap m) x y * kernel ħ (A dt trap n) (B dt trap n) y z) atTop
      (𝓝 (kernel ħ (A dt trap (m + n)) (B dt trap (m + n)) x z)) :=
  kernels_join (list_unit dt trap m) (list_unit dt trap n) (list_add dt trap m n).1 (list_add dt trap m n).2 hm hn hmn hħ x z

/-- Without a trap `n` slices are one: `A = 1` and `B` is the whole time. -/
theorem slices_free (dt : ℝ) (n : ℕ) : A dt 0 n = 1 ∧ B dt 0 n = n * dt := by
  induction n with
  | zero => simp [A, B, list]
  | succ n ih =>
    rw [(list_next dt 0 n).1, (list_next dt 0 n).2, ih.1, ih.2]
    simp only [middle, pull]; push_cast; constructor <;> ring

/-- The lists in closed form, with `2 arcsin(ω dt/2)` for the turn in each slice. -/
theorem list_turn {dt trap : ℝ} (hdt : 0 < dt) (hω : 0 < trap) (h : dt * trap < 2) (n : ℕ) :
    A dt trap n = cos (n * (2 * arcsin (dt * trap / 2))) ∧ B dt trap n * sin (2 * arcsin (dt * trap / 2)) = dt * sin (n * (2 * arcsin (dt * trap / 2))) := by
  have hx : 0 < dt * trap := by positivity
  set θ := 2 * arcsin (dt * trap / 2) with hθ
  have h1 : cos θ = middle dt trap := by
    rw [hθ, cos_two_mul, cos_sq', sin_arcsin (by linarith) (by linarith), middle]; ring
  have h2 : sin θ ^ 2 = pull dt trap * dt ^ 2 := by rw [sin_sq, h1, middle, pull]; ring
  induction n with
  | zero => simp [A, B, list]
  | succ n ih =>
    rw [(list_next dt trap n).1, (list_next dt trap n).2]
    push_cast
    rw [add_mul, one_mul, cos_add, sin_add, h1, ← ih.1]
    have hs : sin (n * θ) = B dt trap n * sin θ / dt := by rw [ih.2]; field_simp
    rw [hs]
    constructor
    · field_simp; linear_combination B dt trap n * h2
    · field_simp; ring

/-- So `B` is positive up to half a turn. -/
theorem list_pos {dt trap : ℝ} (hdt : 0 < dt) (hω : 0 < trap) (h : dt * trap < 2) {n : ℕ} (hn : 0 < n)
    (hπ : n * (2 * arcsin (dt * trap / 2)) < π) : 0 < B dt trap n := by
  have hx : 0 < dt * trap := by positivity
  have h0 : 0 < arcsin (dt * trap / 2) := arcsin_pos.2 (by linarith)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < sin (n * (2 * arcsin (dt * trap / 2))) := sin_pos_of_pos_of_lt_pi (by positivity) hπ
  have h2 : 0 < sin (2 * arcsin (dt * trap / 2)) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have := (list_turn hdt hω h n).2
  exact pos_of_mul_pos_left (by rw [this]; positivity) h2.le

lemma many_small {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) (h0 : f 0 = 0) (a : ℝ) : Tendsto (fun n : ℕ => (n : ℝ) * f (a / n)) atTop (𝓝 (a * f')) := by
  have h1 : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := by simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  have h2 := hf.hasFDerivAt.lim a h1
  simp only [zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div] at h2
  simpa [mul_comm] using h2

/-- **The exact kernel**: cut into more and more slices, `A` and `B` tend to `cos ωt` and `sin(ωt)/ω`. -/
theorem slices_tend {t trap : ℝ} (ht : 0 < t) (hω : 0 < trap) :
    Tendsto (fun n : ℕ => A (t / n) trap n) atTop (𝓝 (cos (trap * t))) ∧ Tendsto (fun n : ℕ => B (t / n) trap n) atTop (𝓝 (sin (trap * t) / trap)) := by
  have d1 : HasDerivAt (fun x => 2 * arcsin (x / 2)) 1 0 := by
    have h1 : HasDerivAt arcsin 1 0 := by simpa using hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have h2 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) 0 := (hasDerivAt_id (0 : ℝ)).div_const 2
    refine ((HasDerivAt.comp_of_eq (0 : ℝ) h1 h2 (by norm_num)).const_mul 2).congr_deriv ?_
    norm_num
  have d2 : HasDerivAt (fun x => sin (2 * arcsin (x / 2))) 1 0 := by
    refine d1.sin.congr_deriv ?_; norm_num
  have l1 := many_small d1 (by simp) (trap * t)
  have l2 := many_small d2 (by simp) (trap * t)
  rw [mul_one] at l1 l2
  have hlate : ∀ᶠ n : ℕ in atTop, 0 < n ∧ t / n * trap < 2 := by
    have h1 : Tendsto (fun n : ℕ => t / (n : ℝ) * trap) atTop (𝓝 (0 * trap)) := (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul_const _
    rw [zero_mul] at h1
    exact (eventually_gt_atTop 0).and (h1.eventually (gt_mem_nhds two_pos))
  have e : ∀ n : ℕ, t / n * trap / 2 = trap * t / n / 2 := fun n => by ring
  constructor
  · refine ((continuous_cos.tendsto _).comp l1).congr' ?_
    filter_upwards [hlate] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    rw [Function.comp_apply, (list_turn (by positivity) hω hn.2 n).1, e]
  · have l3 := (((continuous_sin.tendsto _).comp l1).const_mul t).div l2 (by positivity)
    rw [show t * sin (trap * t) / (trap * t) = sin (trap * t) / trap by field_simp] at l3
    refine l3.congr' ?_
    filter_upwards [hlate] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have h1 := (list_turn (dt := t / n) (by positivity) hω hn.2 n).2
    have hp : 0 < t / n * trap := by positivity
    have h2 : 0 < sin (2 * arcsin (t / n * trap / 2)) := by
      have h3 : arcsin (t / n * trap / 2) < π / 2 := arcsin_lt_pi_div_two.2 (by linarith [hn.2])
      exact sin_pos_of_pos_of_lt_pi (mul_pos two_pos (arcsin_pos.2 (by linarith))) (by linarith)
    rw [e] at h1 h2
    simp only [Pi.div_apply, Function.comp_apply]
    rw [div_eq_iff (by positivity)]
    calc _ = n * (t / n * sin (n * (2 * arcsin (trap * t / n / 2)))) := by field_simp
      _ = _ := by rw [← h1]; ring

/-! ### A steady force -/

/-- A piece of path from `p` to `q` in the time `t`: straight, and `bow(force, t)(s)` with `s = τ/t`. -/
noncomputable def leg (F t p q τ : ℝ) : ℝ := p + (q - p) * (τ / t) + F / 2 * (τ / t) * (τ / t - 1) * t * t

/-- `S = ∫ (½ẋ² + Fx) dτ` along it. -/
noncomputable def legAction (F t p q : ℝ) : ℝ := (q - p) ^ 2 / (2 * t) + F * t * (p + q) / 2 - F ^ 2 * t ^ 3 / 24

/-- **The bent piece** ends where it should, is the motion under the force `F`, and its action is `legAction`. -/
theorem leg_action {t : ℝ} (ht : 0 < t) (F p q : ℝ) :
    leg F t p q 0 = p ∧ leg F t p q t = q ∧ (∀ τ, HasDerivAt (leg F t p q) ((q - p) / t + F * (τ - t / 2)) τ) ∧
      (∀ τ, HasDerivAt (fun τ => (q - p) / t + F * (τ - t / 2)) F τ) ∧
      ∫ τ in (0 : ℝ)..t, (((q - p) / t + F * (τ - t / 2)) ^ 2 / 2 + F * leg F t p q τ) = legAction F t p q := by
  have h1 : ∀ τ, leg F t p q τ = p + (q - p) / t * τ + F / 2 * (τ ^ 2 - τ * t) := fun τ => by rw [leg]; field_simp
  refine ⟨by simp [leg], by rw [leg, div_self ht.ne']; ring, fun τ => ?_, fun τ => ?_, ?_⟩
  · rw [funext h1]
    refine ((((hasDerivAt_id τ).const_mul ((q - p) / t)).const_add p).add ((((hasDerivAt_id τ).pow 2).sub ((hasDerivAt_id τ).mul_const t)).const_mul (F / 2))).congr_deriv ?_
    simp; ring
  · exact ((((hasDerivAt_id τ).sub_const (t / 2)).const_mul F).const_add _).congr_deriv (mul_one F)
  · have hd : ∀ τ ∈ Set.uIcc 0 t, HasDerivAt (fun τ => ((q - p) / t - F * t / 2) ^ 2 / 2 * τ + F * p * τ + F * ((q - p) / t - F * t / 2) * τ ^ 2 + F ^ 2 * τ ^ 3 / 3)
        (((q - p) / t + F * (τ - t / 2)) ^ 2 / 2 + F * leg F t p q τ) τ := fun τ _ => by
      refine (((((hasDerivAt_id τ).const_mul _).add ((hasDerivAt_id τ).const_mul _)).add (((hasDerivAt_id τ).pow 2).const_mul _)).add
        ((((hasDerivAt_id τ).pow 3).const_mul _).div_const 3)).congr_deriv ?_
      rw [h1]; simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by simp only [h1]; fun_prop) _ _), legAction]
    field_simp; ring

/-- `common` in `KinkSum`, with `aim` where the detector is and `h` for `HALF`. -/
noncomputable def common (F h ħ aim : ℝ) : ℝ :=
  ((aim ^ 2 - (aim - F * h ^ 2) ^ 2) / (2 * h) + F * h * aim / 2 - F ^ 2 * h ^ 3 / 12) / ħ

/-- **A force only moves the detector**: from the source at 0 over a kink at `y` to `aim`, the action over `ħ` is that without a force to `aim − F·h²`, and
`common`, which does not depend on `y`. So the sum of all arrows is turned as a whole. -/
theorem force_shift {h : ℝ} (hh : h ≠ 0) (F ħ aim y : ℝ) :
    (legAction F h 0 y + legAction F h y aim) / ħ = (legAction 0 h 0 y + legAction 0 h y (aim - F * h ^ 2)) / ħ + common F h ħ aim := by
  rw [common, ← add_div]; congr 1
  simp only [legAction]; field_simp; ring

/-! ### Paths drawn at random -/

/-- `qm.paths.action({ x, dt })` for places `x₀, …, x_N`. -/
noncomputable def action (dt : ℝ) (N : ℕ) (x : ℕ → ℝ) : ℝ := (∑ j ∈ range N, (x (j + 1) - x j) ^ 2) / (2 * dt)

/-- The walk in `#walk`: `w − last·j/steps` from steps `g`. -/
noncomputable def walk (N : ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ range j, g i - (∑ i ∈ range N, g i) * j / N

/-- It starts and ends at 0. -/
theorem walk_ends {N : ℕ} (hN : N ≠ 0) (g : ℕ → ℝ) : walk N g 0 = 0 ∧ walk N g N = 0 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  constructor
  · simp [walk]
  · rw [walk, mul_div_cancel_right₀ _ this, sub_self]

/-- **What a path costs more**: with ends that keep still, the action of the straight path from `p` to `q` and a walk `w` is the least one and that of the
walk alone. -/
theorem extra_action {N : ℕ} (hN : N ≠ 0) (dt p q : ℝ) {w : ℕ → ℝ} (h0 : w 0 = 0) (h1 : w N = 0) :
    action dt N (fun j => p + (q - p) * j / N + w j) = action dt N (fun j => p + (q - p) * j / N) + action dt N w := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have ht : ∑ j ∈ range N, (w (j + 1) - w j) = 0 := by rw [sum_range_sub, h0, h1, sub_zero]
  simp only [action]
  rw [← add_div]; congr 1
  have : ∑ j ∈ range N, (p + (q - p) * ((j + 1 : ℕ) : ℝ) / N + w (j + 1) - (p + (q - p) * j / N + w j)) ^ 2
      = ∑ j ∈ range N, (p + (q - p) * ((j + 1 : ℕ) : ℝ) / N - (p + (q - p) * j / N)) ^ 2 + ∑ j ∈ range N, (w (j + 1) - w j) ^ 2
        + 2 * (q - p) / N * ∑ j ∈ range N, (w (j + 1) - w j) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast; field_simp; ring
  rw [this, ht, mul_zero, add_zero]

/-- The straight path costs `(q − p)²` over twice its time. -/
theorem straight_action {N : ℕ} (hN : N ≠ 0) {dt : ℝ} (hdt : dt ≠ 0) (p q : ℝ) : action dt N (fun j => p + (q - p) * j / N) = (q - p) ^ 2 / (2 * (N * dt)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have : ∀ j ∈ range N, (p + (q - p) * ((j + 1 : ℕ) : ℝ) / N - (p + (q - p) * j / N)) ^ 2 = ((q - p) / N) ^ 2 := fun j _ => by push_cast; congr 1; field_simp; ring
  rw [action, sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- **Behind slits**: a path that is at `y` in the slit after the time `h` and at `aim` after `2h`, with a walk in each half. It costs more than the straight
one by `(y − aim/2)²/h`, which is `extra`, and by the two walks alone, which is `zigzag`. -/
theorem zigzag_split {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) {h : ℝ} (hh : h ≠ 0) (y aim : ℝ) {v w : ℕ → ℝ} (v0 : v 0 = 0) (v1 : v M = 0) (w0 : w 0 = 0)
    (w1 : w N = 0) :
    action (h / M) M (fun j => 0 + (y - 0) * j / M + v j) + action (h / N) N (fun j => y + (aim - y) * j / N + w j)
      = aim ^ 2 / (2 * (2 * h)) + (y - aim / 2) ^ 2 / h + (action (h / M) M v + action (h / N) N w) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  rw [extra_action hM _ _ _ v0 v1, extra_action hN _ _ _ w0 w1, straight_action hM (by positivity), straight_action hN (by positivity)]
  field_simp; ring

/-- The walk with the steps `√(ħ·spread·dt)·g`, for numbers `g` of the size 1: its action over `ħ` needs only the sum of the `g` and that of their squares. -/
theorem walk_action {N : ℕ} (hN : N ≠ 0) {ħ spread dt : ℝ} (hħ : 0 < ħ) (hs : 0 ≤ spread) (hdt : 0 < dt) (g : ℕ → ℝ) :
    action dt N (walk N fun i => √(ħ * spread * dt) * g i) / ħ = spread / 2 * (∑ i ∈ range N, g i ^ 2 - (∑ i ∈ range N, g i) ^ 2 / N) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hr := Real.mul_self_sqrt (by positivity : 0 ≤ ħ * spread * dt)
  set r := √(ħ * spread * dt)
  set S := ∑ i ∈ range N, g i
  have e : ∀ j ∈ range N, (walk N (fun i => r * g i) (j + 1) - walk N (fun i => r * g i) j) ^ 2 = r * r * (g j ^ 2 - 2 * S / N * g j + S ^ 2 / N ^ 2) := fun j _ => by
    simp only [walk, sum_range_succ _ j, ← mul_sum]
    change (r * (∑ i ∈ range j, g i) + r * g j - r * S * ((j + 1 : ℕ) : ℝ) / N - (r * (∑ i ∈ range j, g i) - r * S * j / N)) ^ 2 = _
    push_cast; field_simp; ring
  rw [action, sum_congr rfl e, ← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, hr]
  change ħ * spread * dt * (∑ i ∈ range N, g i ^ 2 - 2 * S / N * S + N * (S ^ 2 / N ^ 2)) / (2 * dt) / ħ = _
  field_simp; ring

/-- The mean of `f(S, Q)` over `n` numbers drawn one after the other from the normal law, `S` their sum and `Q` that of their squares, on top of what is
there. -/
noncomputable def mean (f : ℝ → ℝ → ℂ) : ℕ → ℝ → ℝ → ℂ
  | 0, S, Q => f S Q
  | n + 1, S, Q => ∫ g : ℝ, (1 / √(2 * π) * exp (-g ^ 2 / 2) : ℝ) * mean f n (S + g) (Q + g ^ 2)

/-- One draw: the mean of `e^{(Aq − b(S + g)²)/2}` with `q` the sum of squares after it. -/
lemma one_draw {a b : ℂ} (h : 0 < (a + b).re) (S Q : ℝ) :
    ∫ g : ℝ, ((1 / √(2 * π) * exp (-g ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (((1 - a) * ((Q + g ^ 2 : ℝ) : ℂ) - b * ((S + g : ℝ) : ℂ) ^ 2) / 2)
      = Complex.exp (-(1 / 2) * Complex.log (a + b)) * Complex.exp (((1 - a) * Q - (b - b ^ 2 / (a + b)) * S ^ 2) / 2) := by
  have hp : a + b ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  have e : ∀ g : ℝ, ((1 / √(2 * π) * exp (-g ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (((1 - a) * ((Q + g ^ 2 : ℝ) : ℂ) - b * ((S + g : ℝ) : ℂ) ^ 2) / 2)
      = ((1 / √(2 * π) : ℝ) : ℂ) * Complex.exp (-((a + b) / 2) * (g : ℂ) ^ 2 + -(b * S) * g + ((1 - a) * Q - b * S ^ 2) / 2) := fun g => by
    rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hq : (-((a + b) / 2)).re < 0 := by
    have : (-((a + b) / 2)).re = -((a + b).re / 2) := by rw [Complex.neg_re, ← Complex.ofReal_ofNat, Complex.div_ofReal_re]
    rw [this]; linarith
  simp only [e]
  rw [integral_const_mul, integral_cexp_quadratic hq]
  have h2 : (π / -(-((a + b) / 2)) : ℂ) = ((2 * π : ℝ) : ℂ) * (a + b)⁻¹ := by push_cast; field_simp
  have harg : (a + b).arg ≠ π := fun h0 => by
    have := Complex.arg_eq_pi_iff.1 h0; linarith [this.1]
  have h3 : ((2 * π : ℝ) * (a + b)⁻¹ : ℂ) ^ (1 / 2 : ℂ) = (√(2 * π) : ℝ) * Complex.exp (-(1 / 2) * Complex.log (a + b)) := by
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)) (inv_ne_zero hp)),
      Complex.log_ofReal_mul (by positivity) (inv_ne_zero hp), Complex.log_inv _ harg, add_mul, Complex.exp_add]
    congr 1
    · rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]; push_cast; rfl
    · congr 1; ring
  rw [h2, h3]
  have h4 : ((1 / √(2 * π) : ℝ) : ℂ) * (√(2 * π) : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  rw [← mul_assoc, ← mul_assoc, h4, one_mul]
  congr 2; field_simp; ring

/-- `1 − i·s·(1 − k/N)`, which goes from `1 − is` to 1 while the numbers are drawn. -/
noncomputable def left (s : ℝ) (N k : ℕ) : ℂ := 1 - I * s * (1 - k / N)

/-- **The mean of the arrows.** For a zigzag with `kinks` free kinks, `kinks + 1` steps drawn from the normal law, the mean of `e^{iS/ħ}` over its extra
action `S` is `(1 − i·spread)^(−kinks/2)`: `mean_arrow(kinks, spread)`. -/
theorem mean_arrow (kinks : ℕ) {spread : ℝ} (hs : 0 < spread) :
    mean (fun S Q => Complex.exp (I * ((spread / 2 * (Q - S ^ 2 / (kinks + 1 : ℕ)) : ℝ) : ℂ))) (kinks + 1) 0 0 = (1 - I * spread) ^ (-(kinks : ℂ) / 2) := by
  set N := kinks + 1 with hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set a : ℂ := 1 - I * spread with ha
  have re1 : ∀ k, (left spread N k).re = 1 := fun k => by
    have : left spread N k = 1 - I * ((spread * (1 - k / N) : ℝ) : ℂ) := by rw [left]; push_cast; ring
    rw [this]; simp
  have im1 : ∀ k ≤ N, (left spread N k).im ≤ 0 := fun k hk => by
    have : left spread N k = 1 - I * ((spread * (1 - k / N) : ℝ) : ℂ) := by rw [left]; push_cast; ring
    rw [this]
    have h1 : (k : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast hk
    simp; nlinarith
  have ne : ∀ k, left spread N k ≠ 0 := fun k h0 => by have := re1 k; rw [h0] at this; simp at this
  have a0 : left spread N 0 = a := by simp [left, ha]
  have aN : left spread N N = 1 := by simp [left, hNc]
  have next : ∀ k, left spread N (k + 1) = left spread N k + I * spread / N := fun k => by simp only [left]; push_cast; ring
  have args : ∀ k ≤ N, -(π / 2) < (left spread N k).arg ∧ (left spread N k).arg ≤ 0 := fun k hk => by
    have h1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (by rw [re1]; norm_num : 0 < (left spread N k).re)))
    refine ⟨h1.1, ?_⟩
    rcases (im1 k hk).lt_or_eq with h | h
    · exact (Complex.arg_neg_iff.2 h).le
    · rw [Complex.arg_eq_zero_iff.2 ⟨by rw [re1]; norm_num, h⟩]
  -- the factor of one draw, and how the rest changes
  let b : ℕ → ℂ := fun k => I * spread / N * a / left spread N k
  have sum : ∀ k, a + b k = a * left spread N (k + 1) / left spread N k := fun k => by
    simp only [b, next]; have := ne k; field_simp
  have after : ∀ k, b k - b k ^ 2 / (a + b k) = b (k + 1) := fun k => by
    have h1 := ne k; have h2 := ne (k + 1); have h3 : a ≠ 0 := a0 ▸ ne 0
    rw [sum]; simp only [b]
    have := next k
    field_simp
    rw [this]; field_simp; ring
  have logs : ∀ k < N, Complex.log (a + b k) = Complex.log a + Complex.log (left spread N (k + 1)) - Complex.log (left spread N k) := fun k hk => by
    have h1 := args 0 (Nat.zero_le _); have h2 := args (k + 1) hk; have h3 := args k hk.le
    rw [a0] at h1
    have ha' : a ≠ 0 := a0 ▸ ne 0
    have hπ := pi_pos
    have l1 : Complex.log (a * left spread N (k + 1)) = Complex.log a + Complex.log (left spread N (k + 1)) :=
      (Complex.log_mul_eq_add_log_iff ha' (ne _)).2 ⟨by linarith, by linarith⟩
    have e1 : (a * left spread N (k + 1)).arg = a.arg + (left spread N (k + 1)).arg := by
      have := congrArg Complex.im l1; simpa [Complex.log_im] using this
    have e2 : (left spread N k)⁻¹.arg = -(left spread N k).arg := by
      rw [Complex.arg_inv, ite_eq_right (by linarith)]
    rw [sum, div_eq_mul_inv, (Complex.log_mul_eq_add_log_iff (mul_ne_zero ha' (ne _)) (inv_ne_zero (ne _))).2 (by rw [e1, e2]; exact ⟨by linarith,
        by linarith⟩), l1,
      Complex.log_inv _ (by linarith)]
    ring
  have pos : ∀ k ≤ N, 0 < (a + b k).re := fun k hk => by
    -- `b = (i·spread/N)·a/left`, and its real part is not negative
    have h1 : (a + b k).re = 1 + (b k).re := by rw [Complex.add_re, ← a0, re1]
    have h2 : b k = I * ((spread / N : ℝ) : ℂ) * (a * (starRingEnd ℂ) (left spread N k)) / ((Complex.normSq (left spread N k) : ℝ) : ℂ) := by
      simp only [b]; rw [Complex.normSq_eq_conj_mul_self]
      have h3 := ne k; have h4 : (starRingEnd ℂ) (left spread N k) ≠ 0 := by simpa using h3
      push_cast; field_simp
    have h3 : left spread N k = 1 - I * ((spread * (1 - k / N) : ℝ) : ℂ) := by rw [left]; push_cast; ring
    have h4 : (b k).re = spread / N * (spread * (k / N)) / Complex.normSq (left spread N k) := by
      rw [h2, Complex.div_ofReal_re]; congr 1
      rw [h3, ha]; simp; ring
    rw [h1, h4]
    have := Complex.normSq_nonneg (left spread N k)
    positivity
  have main : ∀ n ≤ N, ∀ S Q : ℝ, mean (fun S Q => Complex.exp (I * ((spread / 2 * (Q - S ^ 2 / N) : ℝ) : ℂ))) n S Q
      = Complex.exp (-(1 / 2) * (n * Complex.log a + Complex.log (left spread N n) - Complex.log a)) * Complex.exp (((1 - a) * Q - b n * S ^ 2) / 2) := by
    intro n
    induction n with
    | zero =>
      intro _ S Q
      have h3 : a ≠ 0 := a0 ▸ ne 0
      rw [mean, a0, show -(1 / 2) * ((0 : ℕ) * Complex.log a + Complex.log a - Complex.log a) = 0 by push_cast; ring, Complex.exp_zero, one_mul]
      congr 1
      simp only [b, a0, ha]; rw [mul_div_assoc, div_self (ha ▸ h3), mul_one]; push_cast; ring
    | succ n ih =>
      intro hn S Q
      rw [mean]
      have hn' : n < N := hn
      have e : ∀ g : ℝ, ((1 / √(2 * π) * exp (-g ^ 2 / 2) : ℝ) : ℂ) * mean (fun S Q => Complex.exp (I * ((spread / 2 * (Q - S ^ 2 / N) : ℝ) : ℂ))) n (S + g) (Q + g ^ 2)
          = Complex.exp (-(1 / 2) * (n * Complex.log a + Complex.log (left spread N n) - Complex.log a))
            * (((1 / √(2 * π) * exp (-g ^ 2 / 2) : ℝ) : ℂ) * Complex.exp (((1 - a) * ((Q + g ^ 2 : ℝ) : ℂ) - b n * ((S + g : ℝ) : ℂ) ^ 2) / 2)) := fun g => by
        rw [ih hn'.le]; ring
      simp only [e]
      rw [integral_const_mul, one_draw (pos n hn'.le), after, ← mul_assoc, ← Complex.exp_add]
      congr 2
      rw [logs n hn']; push_cast; ring
  rw [main N le_rfl, aN, Complex.log_one, Complex.cpow_def_of_ne_zero (a0 ▸ ne 0), ← Complex.exp_add]
  congr 1
  rw [hN]; push_cast; ring

/-- **How wide the zigzags are.** At its place `j` the walk is `Σ k_i g_i` with the `k_i` here, and the squares of these add up to `j(N − j)/N`. Times `ħ·dt`
that is `ħ·t₁t₂/(t₁ + t₂)`, the square of the width that `e^{−S/ħ}` gives a free particle between two ends. -/
theorem walk_spread {N j : ℕ} (hN : N ≠ 0) (hj : j ≤ N) (g : ℕ → ℝ) :
    walk N g j = ∑ i ∈ range N, ((if i < j then 1 else 0) - (j : ℝ) / N) * g i ∧ ∑ i ∈ range N, ((if i < j then (1 : ℝ) else 0) - (j : ℝ) / N) ^ 2 = j * (N - j) / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h1 : ∀ f : ℕ → ℝ, ∑ i ∈ range N, (if i < j then f i else 0) = ∑ i ∈ range j, f i := fun f => by
    rw [← sum_filter]; congr 1; ext i; simp only [mem_filter, mem_range]; omega
  constructor
  · simp only [sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, h1, ← mul_sum, walk]; ring
  · have e : ∀ i ∈ range N, ((if i < j then (1 : ℝ) else 0) - (j : ℝ) / N) ^ 2 = (if i < j then 1 - 2 * ((j : ℝ) / N) else 0) + ((j : ℝ) / N) ^ 2 := fun i _ => by split_ifs <;> ring
    rw [sum_congr rfl e, sum_add_distrib, h1, sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul]
    field_simp; ring

/-- At half time of an even number of steps that is `ħ·HALF/2`: `sigma` of `middle`. -/
theorem middle_spread {N : ℕ} (hN : N ≠ 0) (ħ h : ℝ) : ħ * (2 * h / (2 * N : ℕ)) * (((N : ℕ) : ℝ) * ((2 * N : ℕ) - (N : ℕ)) / (2 * N : ℕ)) = ħ * h / 2 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  push_cast; field_simp; ring

end QMKitChecks.LabPaths
