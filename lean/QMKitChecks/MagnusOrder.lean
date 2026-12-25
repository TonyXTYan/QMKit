/-
The exponents of `levels.evolve`, power by power of the step, and the exponential that comes of them.
-/
import QMKitChecks.Series
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module

/-!
# The powers of a step

`fine` and `rough` are put together from `H` at three places. Here they are sorted by powers of the step `d`, for a generator with six derivatives.

* `Smooth.fine_eq`, `Smooth.rough_eq` : `fine` has the terms of Magnus' series up to `d⁶`, and `rough` up to `d⁴`.
* `exp_same` : what that makes of the exponential, up to `d⁶`.
* `k3` to `k6` : these terms obey the equation of the motion, one power after the other. `MagnusError.lean` makes the bound of it.
-/

namespace QMKitChecks.Magnus

section Words
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- `xy - yx`. -/
def br (x y : 𝔸) : 𝔸 := x * y - y * x

variable (a0 a1 a2 a3 a4 : 𝔸)

/-- The exponent of the first order. The next are of the third and the fifth. -/
noncomputable def om3 : 𝔸 := (1 / 12 : ℝ) • a2 - (1 / 12 : ℝ) • br a0 a1
@[inherit_doc om3] noncomputable def om5 : 𝔸 :=
  (1 / 80 : ℝ) • a4 - (1 / 80 : ℝ) • br a0 a3 + (1 / 720 : ℝ) • br a0 (br a0 ((2 : ℝ) • a2 + br a0 a1)) - (1 / 240 : ℝ) • br a2 a1 + (1 / 240 : ℝ) • br (br a0 a1) a1

/-- The part of `e^Ω` that goes with the third power of the step. -/
noncomputable def q3 : 𝔸 := (1 / 6 : ℝ) • (a0 * a0 * a0) + om3 a0 a1 a2
/-- The part of `e^Ω` that goes with the fourth power of the step. -/
noncomputable def q4 : 𝔸 := (1 / 24 : ℝ) • (a0 * a0 * a0 * a0) + (1 / 2 : ℝ) • (a0 * om3 a0 a1 a2 + om3 a0 a1 a2 * a0)
/-- The part of `e^Ω` that goes with the fifth power of the step. -/
noncomputable def q5 : 𝔸 := (1 / 120 : ℝ) • (a0 * a0 * a0 * a0 * a0)
  + (1 / 6 : ℝ) • (a0 * a0 * om3 a0 a1 a2 + a0 * om3 a0 a1 a2 * a0 + om3 a0 a1 a2 * a0 * a0) + om5 a0 a1 a2 a3 a4
/-- The part of `e^Ω` that goes with the sixth power of the step. -/
noncomputable def q6 : 𝔸 := (1 / 720 : ℝ) • (a0 * a0 * a0 * a0 * a0 * a0)
  + (1 / 24 : ℝ) • (a0 * a0 * a0 * om3 a0 a1 a2 + a0 * a0 * om3 a0 a1 a2 * a0 + a0 * om3 a0 a1 a2 * a0 * a0 + om3 a0 a1 a2 * a0 * a0 * a0)
  + (1 / 2 : ℝ) • (a0 * om5 a0 a1 a2 a3 a4 + om5 a0 a1 a2 a3 a4 * a0 + om3 a0 a1 a2 * om3 a0 a1 a2)

/-- Multiplies out products that do not commute, and compares the words that are left. -/
macro "words" : tactic => `(tactic| (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, mul_assoc]; module))

/-- The equation of the motion holds in the second power of the step. -/
lemma k3 : (3 : ℝ) • q3 a0 a1 a2 = (1 / 2 : ℝ) • (a0 * ((1 / 2 : ℝ) • (a0 * a0)) + (1 / 2 : ℝ) • (a0 * a0) * a0
    + (1 / 2 : ℝ) • (a1 * a0 - a0 * a1) + (1 / 4 : ℝ) • (a2 + a2)) := by
  simp only [q3, om3, br]; words

/-- The equation of the motion holds in the third power of the step. -/
lemma k4 : (4 : ℝ) • q4 a0 a1 a2 = (1 / 2 : ℝ) • (a0 * q3 a0 a1 a2 + q3 a0 a1 a2 * a0 + (1 / 2 : ℝ) • (a1 * ((1 / 2 : ℝ) • (a0 * a0)) - (1 / 2 : ℝ) • (a0 * a0) * a1)
    + (1 / 4 : ℝ) • (a2 * a0 + a0 * a2)) := by
  simp only [q4, q3, om3, br]; words

/-- The equation of the motion holds in the fourth power of the step. -/
lemma k5 : (5 : ℝ) • q5 a0 a1 a2 a3 a4 = (1 / 2 : ℝ) • (a0 * q4 a0 a1 a2 + q4 a0 a1 a2 * a0 + (1 / 2 : ℝ) • (a1 * q3 a0 a1 a2 - q3 a0 a1 a2 * a1)
    + (1 / 4 : ℝ) • (a2 * ((1 / 2 : ℝ) • (a0 * a0)) + (1 / 2 : ℝ) • (a0 * a0) * a2) + (1 / 8 : ℝ) • (a3 * a0 - a0 * a3) + (1 / 16 : ℝ) • (a4 + a4)) := by
  simp only [q5, q4, q3, om3, om5, br]; words

/-- The equation of the motion holds in the fifth power of the step. -/
lemma k6 : (6 : ℝ) • q6 a0 a1 a2 a3 a4 = (1 / 2 : ℝ) • (a0 * q5 a0 a1 a2 a3 a4 + q5 a0 a1 a2 a3 a4 * a0 + (1 / 2 : ℝ) • (a1 * q4 a0 a1 a2 - q4 a0 a1 a2 * a1)
    + (1 / 4 : ℝ) • (a2 * q3 a0 a1 a2 + q3 a0 a1 a2 * a2) + (1 / 8 : ℝ) • (a3 * ((1 / 2 : ℝ) • (a0 * a0)) - (1 / 2 : ℝ) • (a0 * a0) * a3)
    + (1 / 16 : ℝ) • (a4 * a0 + a0 * a4)) := by
  simp only [q6, q5, q4, q3, om3, om5, br]; words

/-- The two exponents, `fine` and `rough`, written for `A = -iH/ħ`: a `_swap` is a commutator then. -/
noncomputable def fineX (a b c : 𝔸) : 𝔸 :=
  a + (1 / 12 : ℝ) • c + (1 / 240 : ℝ) • br ((-20 : ℝ) • a - c + br a b) (b - (1 / 60 : ℝ) • br a ((2 : ℝ) • c + br a b))
@[inherit_doc fineX] noncomputable def roughX (a b c : 𝔸) : 𝔸 := a + (1 / 12 : ℝ) • c - (1 / 12 : ℝ) • br a b

end Words

/-! ### Counting powers of the step -/

section Powers
open Filter Topology Asymptotics NormedSpace
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- `f` and `g` differ by the `n`-th power of the step at most, for short steps. -/
def Same (n : ℕ) (f g : ℝ → 𝔸) : Prop := (fun d => f d - g d) =O[𝓝 0] fun d : ℝ => d ^ n

lemma small_pow {m n : ℕ} (h : n ≤ m) : (fun d : ℝ => d ^ m) =O[𝓝 0] fun d : ℝ => d ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have : (fun d : ℝ => d ^ k) =O[𝓝 0] fun _ : ℝ => (1 : ℝ) := (continuous_pow k).continuousAt.isBigO_one ℝ
  simpa [pow_add] using (isBigO_refl (fun d : ℝ => d ^ n) (𝓝 0)).mul this

lemma mono_small {m n : ℕ} (h : n ≤ m) (X : 𝔸) : (fun d : ℝ => d ^ m • X) =O[𝓝 0] fun d : ℝ => d ^ n := by
  have : (fun d : ℝ => d ^ m • X) =O[𝓝 0] fun d : ℝ => d ^ m • (1 : ℝ) := (isBigO_refl _ _).smul (isBigO_const_const X one_ne_zero _)
  simpa using this.trans (by simpa using small_pow h)

omit [NormedAlgebra ℝ 𝔸] in
lemma Same.refl (n : ℕ) (f : ℝ → 𝔸) : Same n f f := by simp only [Same, sub_self]; exact isBigO_zero _ _

omit [NormedAlgebra ℝ 𝔸] in
lemma Same.of_eq {n : ℕ} {f g r : ℝ → 𝔸} (e : ∀ d, f d = g d + r d) (h : r =O[𝓝 0] fun d : ℝ => d ^ n) : Same n f g := by
  have : (fun d => f d - g d) = r := by funext d; rw [e, add_sub_cancel_left]
  rw [Same, this]; exact h

omit [NormedAlgebra ℝ 𝔸] in
lemma Same.trans {n : ℕ} {f g k : ℝ → 𝔸} (h1 : Same n f g) (h2 : Same n g k) : Same n f k := by
  have := h1.add h2
  simpa [Same] using this

omit [NormedAlgebra ℝ 𝔸] in
lemma Same.symm {n : ℕ} {f g : ℝ → 𝔸} (h : Same n f g) : Same n g f := by
  have := h.neg_left
  simpa [Same] using this

omit [NormedAlgebra ℝ 𝔸] in
lemma Same.less {m n : ℕ} {f g : ℝ → 𝔸} (h : Same m f g) (hn : n ≤ m) : Same n f g := IsBigO.trans h (small_pow hn)

omit [NormedAlgebra ℝ 𝔸] in
lemma Same.add {n : ℕ} {f f' g g' : ℝ → 𝔸} (h1 : Same n f f') (h2 : Same n g g') : Same n (fun d => f d + g d) fun d => f' d + g' d := by
  have := IsBigO.add h1 h2
  refine this.congr_left fun d => ?_
  dsimp only; abel

omit [NormedAlgebra ℝ 𝔸] in
lemma Same.sub {n : ℕ} {f f' g g' : ℝ → 𝔸} (h1 : Same n f f') (h2 : Same n g g') : Same n (fun d => f d - g d) fun d => f' d - g' d := by
  have := IsBigO.sub h1 h2
  refine this.congr_left fun d => ?_
  dsimp only; abel

lemma Same.smul {n : ℕ} {f f' : ℝ → 𝔸} (h : Same n f f') (r : ℝ) : Same n (fun d => r • f d) fun d => r • f' d := by
  have := IsBigO.const_smul_left h r
  refine this.congr_left fun d => ?_
  simp [smul_sub]

/-- With a power of the step before it an error is smaller. -/
lemma Same.scale {n p m : ℕ} {f f' : ℝ → 𝔸} (h : Same n f f') {r : ℝ → ℝ} (hr : r =O[𝓝 0] fun d : ℝ => d ^ p) (e : m = p + n) :
    Same m (fun d => r d • f d) fun d => r d • f' d := by
  subst e
  refine ((hr.smul h).trans (by simp only [smul_eq_mul, ← pow_add]; exact isBigO_refl _ _)).congr_left fun d => ?_
  dsimp only; rw [← smul_sub]

omit [NormedAlgebra ℝ 𝔸] in
/-- An error in one factor counts by the power of the other. -/
lemma Same.mul {n p q k l : ℕ} {f f' g g' : ℝ → 𝔸} (h1 : Same k f f') (h2 : Same l g g') (hf : f =O[𝓝 0] fun d : ℝ => d ^ p)
    (hg : g' =O[𝓝 0] fun d : ℝ => d ^ q) (a : n ≤ p + l) (b : n ≤ k + q) : Same n (fun d => f d * g d) fun d => f' d * g' d := by
  have h3 : (fun d => f d * (g d - g' d)) =O[𝓝 0] fun d : ℝ => d ^ n := (by simpa [pow_add] using hf.mul h2 : _ =O[𝓝 0] fun d : ℝ => d ^ (p + l)).trans (small_pow a)
  have h4 : (fun d => (f d - f' d) * g' d) =O[𝓝 0] fun d : ℝ => d ^ n := (by simpa [pow_add] using IsBigO.mul h1 hg : _ =O[𝓝 0] fun d : ℝ => d ^ (k + q)).trans (small_pow b)
  refine (h3.add h4).congr_left fun d => ?_
  noncomm_ring

omit [NormedAlgebra ℝ 𝔸] in
/-- The same for `xy - yx`. -/
lemma Same.br {n p q k l : ℕ} {f f' g g' : ℝ → 𝔸} (h1 : Same k f f') (h2 : Same l g g') (hf : f =O[𝓝 0] fun d : ℝ => d ^ p) (hf' : f' =O[𝓝 0] fun d : ℝ => d ^ p)
    (hg : g =O[𝓝 0] fun d : ℝ => d ^ q) (hg' : g' =O[𝓝 0] fun d : ℝ => d ^ q) (a : n ≤ p + l) (b : n ≤ k + q) :
    Same n (fun d => Magnus.br (f d) (g d)) fun d => Magnus.br (f' d) (g' d) :=
  (h1.mul h2 hf hg' a b).sub (h2.mul h1 hg hf' (by omega) (by omega))

omit [NormedAlgebra ℝ 𝔸] in
lemma Same.size {n p : ℕ} {f g : ℝ → 𝔸} (h : Same n f g) (hg : g =O[𝓝 0] fun d : ℝ => d ^ p) (hp : p ≤ n) : f =O[𝓝 0] fun d : ℝ => d ^ p := by
  have := (IsBigO.trans h (small_pow hp)).add hg
  simpa using this

/-! ### The exponents of the code -/

/-- `a`, `b` and `c` of `_exponent`, for a generator `A` that is asked at three places of a step `d` whose middle is at 0. -/
noncomputable def sa (A : ℝ → 𝔸) (d : ℝ) : 𝔸 := d • A 0
@[inherit_doc sa] noncomputable def sb (A : ℝ → 𝔸) (d : ℝ) : 𝔸 := (√15 * d / 3) • (A (√0.15 * d) - A (-(√0.15 * d)))
@[inherit_doc sa] noncomputable def sc (A : ℝ → 𝔸) (d : ℝ) : 𝔸 := (10 * d / 3) • (A (√0.15 * d) - (2 : ℝ) • A 0 + A (-(√0.15 * d)))

/-- A generator that is as smooth as six derivatives make it: its Taylor sum about the middle of the step, and a rest of the sixth order. -/
structure Smooth (A : ℝ → 𝔸) (a0 a1 a2 a3 a4 a5 : 𝔸) : Prop where
  cont : Continuous A
  rest : Same 6 A fun s => a0 + s • a1 + s ^ 2 • a2 + s ^ 3 • a3 + s ^ 4 • a4 + s ^ 5 • a5

variable {A : ℝ → 𝔸} {a0 a1 a2 a3 a4 a5 : 𝔸} (hA : Smooth A a0 a1 a2 a3 a4 a5)
include hA

lemma Smooth.at_zero : A 0 = a0 := by
  obtain ⟨C, hC⟩ := hA.rest.bound
  have := hC.self_of_nhds
  simpa [sub_eq_zero] using this

omit hA in
lemma nodes : √0.15 ^ 2 = 3 / 20 ∧ √15 * √0.15 = 3 / 2 := by
  constructor
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rw [← Real.sqrt_mul (by norm_num), show (15 : ℝ) * 0.15 = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma Smooth.at_node (s : ℝ) : Same 6 (fun d => A (s * d))
    fun d => a0 + (s * d) • a1 + (s * d) ^ 2 • a2 + (s * d) ^ 3 • a3 + (s * d) ^ 4 • a4 + (s * d) ^ 5 • a5 := by
  have h0 : Tendsto (fun d : ℝ => s * d) (𝓝 0) (𝓝 0) := by simpa using (continuous_const_mul s).tendsto (0 : ℝ)
  have h1 := IsBigO.comp_tendsto hA.rest h0
  refine h1.trans ?_
  have : ((fun d : ℝ => d ^ 6) ∘ fun d : ℝ => s * d) = fun d => s ^ 6 * d ^ 6 := by funext d; simp [mul_pow]
  rw [this]
  exact (isBigO_refl _ _).const_mul_left _

lemma Smooth.sa_eq : sa A = fun d => d ^ 1 • a0 := by funext d; rw [sa, hA.at_zero, pow_one]

lemma Smooth.sb_eq : Same 6 (sb A) fun d => d ^ 2 • a1 + d ^ 4 • ((3 / 20 : ℝ) • a3) := by
  obtain ⟨n1, n2⟩ := nodes
  have h2 : (fun d : ℝ => √15 * d / 3) =O[𝓝 0] fun d : ℝ => d ^ 0 := by
    simpa using (Continuous.continuousAt (by fun_prop) : ContinuousAt (fun d : ℝ => √15 * d / 3) 0).isBigO_one ℝ
  have h3 := ((hA.at_node √0.15).sub (hA.at_node (-√0.15))).scale h2 (m := 6) rfl
  simp only [neg_mul] at h3
  refine h3.trans (Same.of_eq (r := fun d => d ^ 6 • ((9 / 400 : ℝ) • a5)) (fun d => ?_) (mono_small le_rfl _))
  have n3 : √15 * √0.15 ^ 3 = 9 / 40 := by rw [pow_succ, n1]; linear_combination (3 / 20) * n2
  have n5 : √15 * √0.15 ^ 5 = 27 / 800 := by
    rw [show √(0.15 : ℝ) ^ 5 = (√0.15 ^ 2) ^ 2 * √0.15 by ring, n1]; linear_combination (9 / 400) * n2
  have e : (√15 * d / 3) • ((a0 + (√0.15 * d) • a1 + (√0.15 * d) ^ 2 • a2 + (√0.15 * d) ^ 3 • a3 + (√0.15 * d) ^ 4 • a4 + (√0.15 * d) ^ 5 • a5)
    - (a0 + (-(√0.15 * d)) • a1 + (-(√0.15 * d)) ^ 2 • a2 + (-(√0.15 * d)) ^ 3 • a3 + (-(√0.15 * d)) ^ 4 • a4 + (-(√0.15 * d)) ^ 5 • a5))
      = (d ^ 2 * (2 / 3 * (√15 * √0.15))) • a1 + (d ^ 4 * (2 / 3 * (√15 * √0.15 ^ 3))) • a3 + (d ^ 6 * (2 / 3 * (√15 * √0.15 ^ 5))) • a5 := by module
  rw [e, n2, n3, n5]; module

lemma Smooth.sc_eq : Same 7 (sc A) fun d => d ^ 3 • a2 + d ^ 5 • ((3 / 20 : ℝ) • a4) := by
  obtain ⟨n1, -⟩ := nodes
  have h2 : (fun d : ℝ => 10 * d / 3) =O[𝓝 0] fun d : ℝ => d ^ 1 := by
    simp only [pow_one, mul_div_right_comm]; exact (isBigO_refl _ _).const_mul_left _
  have h3 := (((hA.at_node √0.15).sub (Same.refl 6 fun _ => (2 : ℝ) • A 0)).add (hA.at_node (-√0.15))).scale h2 (m := 7) rfl
  simp only [neg_mul] at h3
  refine h3.trans (Same.of_eq (r := fun _ => 0) (fun d => ?_) (isBigO_zero _ _))
  have e : (10 * d / 3) • ((a0 + (√0.15 * d) • a1 + (√0.15 * d) ^ 2 • a2 + (√0.15 * d) ^ 3 • a3 + (√0.15 * d) ^ 4 • a4 + (√0.15 * d) ^ 5 • a5) - (2 : ℝ) • a0
    + (a0 + (-(√0.15 * d)) • a1 + (-(√0.15 * d)) ^ 2 • a2 + (-(√0.15 * d)) ^ 3 • a3 + (-(√0.15 * d)) ^ 4 • a4 + (-(√0.15 * d)) ^ 5 • a5))
      = (d ^ 3 * (20 / 3 * √0.15 ^ 2)) • a2 + (d ^ 5 * (20 / 3 * (√0.15 ^ 2) ^ 2)) • a4 := by module
  rw [hA.at_zero, e, n1]; module

/-- **What the code puts in the exponent**: the terms of Magnus' series up to the sixth power of the step. Those of even powers are 0. -/
theorem Smooth.fine_eq : Same 7 (fun d => fineX (sa A d) (sb A d) (sc A d)) fun d => d ^ 1 • a0 + d ^ 3 • om3 a0 a1 a2 + d ^ 5 • om5 a0 a1 a2 a3 a4 := by
  have ha : sa A = fun d => d ^ 1 • a0 := hA.sa_eq
  have hb := hA.sb_eq
  have hc := hA.sc_eq
  have oa : sa A =O[𝓝 0] fun d : ℝ => d ^ 1 := by rw [ha]; exact mono_small le_rfl _
  have ob' : (fun d : ℝ => d ^ 2 • a1 + d ^ 4 • ((3 / 20 : ℝ) • a3)) =O[𝓝 0] fun d : ℝ => d ^ 2 := (mono_small le_rfl _).add (mono_small (by norm_num) _)
  have ob := hb.size ob' (by norm_num)
  have oc' : (fun d : ℝ => d ^ 3 • a2 + d ^ 5 • ((3 / 20 : ℝ) • a4)) =O[𝓝 0] fun d : ℝ => d ^ 3 := (mono_small le_rfl _).add (mono_small (by norm_num) _)
  have sa' : ∀ n, Same n (sa A) fun d => d ^ 1 • a0 := fun n => by rw [ha]; exact Same.refl _ _
  -- the inner commutators
  have hu : Same 7 (fun d => br (sa A d) (sb A d)) fun d => d ^ 3 • br a0 a1 + d ^ 5 • ((3 / 20 : ℝ) • br a0 a3) := by
    refine ((sa' 7).br hb oa (mono_small le_rfl _) ob ob' (by norm_num) (by norm_num)).trans (Same.of_eq (r := fun _ => 0) (fun d => ?_) (isBigO_zero _ _))
    simp only [br]; words
  set V := (2 : ℝ) • a2 + br a0 a1 with hV
  have hv : Same 5 (fun d => (2 : ℝ) • sc A d + br (sa A d) (sb A d)) fun d => d ^ 3 • V := by
    refine ((((hc.smul 2).add hu)).less (by norm_num : 5 ≤ 7)).trans (Same.of_eq (r := fun d => d ^ 5 • ((3 / 10 : ℝ) • a4 + (3 / 20 : ℝ) • br a0 a3)) (fun d => ?_) (mono_small le_rfl _))
    rw [hV]; module
  have ov' : (fun d : ℝ => d ^ 3 • V) =O[𝓝 0] fun d : ℝ => d ^ 3 := mono_small le_rfl _
  have hav : Same 6 (fun d => br (sa A d) ((2 : ℝ) • sc A d + br (sa A d) (sb A d))) fun d => d ^ 4 • br a0 V := by
    refine ((sa' 7).br hv oa (mono_small le_rfl _) (hv.size ov' (by norm_num)) ov' (by norm_num) (by norm_num)).trans
      (Same.of_eq (r := fun _ => 0) (fun d => ?_) (isBigO_zero _ _))
    simp only [br]; words
  set Y := (3 / 20 : ℝ) • a3 - (1 / 60 : ℝ) • br a0 V with hY
  have hw : Same 6 (fun d => sb A d - (1 / 60 : ℝ) • br (sa A d) ((2 : ℝ) • sc A d + br (sa A d) (sb A d))) fun d => d ^ 2 • a1 + d ^ 4 • Y := by
    refine (hb.sub (hav.smul (1 / 60))).trans (Same.of_eq (r := fun _ => 0) (fun d => ?_) (isBigO_zero _ _))
    rw [hY]; module
  set Z := br a0 a1 - a2 with hZ
  have hx : Same 5 (fun d => (-20 : ℝ) • sa A d - sc A d + br (sa A d) (sb A d)) fun d => d ^ 1 • ((-20 : ℝ) • a0) + d ^ 3 • Z := by
    refine ((((sa' 7).smul (-20)).sub hc).add hu).less (by norm_num : 5 ≤ 7) |>.trans
      (Same.of_eq (r := fun d => d ^ 5 • ((3 / 20 : ℝ) • br a0 a3 - (3 / 20 : ℝ) • a4)) (fun d => ?_) (mono_small le_rfl _))
    rw [hZ]; module
  have ow' : (fun d : ℝ => d ^ 2 • a1 + d ^ 4 • Y) =O[𝓝 0] fun d : ℝ => d ^ 2 := (mono_small le_rfl _).add (mono_small (by norm_num) _)
  have ox' : (fun d : ℝ => d ^ 1 • ((-20 : ℝ) • a0) + d ^ 3 • Z) =O[𝓝 0] fun d : ℝ => d ^ 1 := (mono_small le_rfl _).add (mono_small (by norm_num) _)
  have hxw : Same 7 (fun d => br ((-20 : ℝ) • sa A d - sc A d + br (sa A d) (sb A d)) (sb A d - (1 / 60 : ℝ) • br (sa A d) ((2 : ℝ) • sc A d + br (sa A d) (sb A d))))
      fun d => d ^ 3 • ((-20 : ℝ) • br a0 a1) + d ^ 5 • ((-20 : ℝ) • br a0 Y + br Z a1) := by
    refine (hx.br hw (hx.size ox' (by norm_num)) ox' (hw.size ow' (by norm_num)) ow' (by norm_num) (by norm_num)).trans
      (Same.of_eq (r := fun d => d ^ 7 • br Z Y) (fun d => ?_) (mono_small le_rfl _))
    simp only [br]; words
  have all := ((sa' 7).add (hc.smul (1 / 12))).add (hxw.smul (1 / 240))
  refine Same.trans all (Same.of_eq (r := fun _ => 0) (fun d => ?_) (isBigO_zero _ _))
  have e5 : (1 / 80 : ℝ) • a4 + (1 / 240 : ℝ) • ((-20 : ℝ) • br a0 Y + br Z a1) = om5 a0 a1 a2 a3 a4 := by
    rw [hY, hZ, hV]; simp only [om5, br]; words
  rw [← e5, om3]; module

/-- And in the rougher one: the same up to the fourth power. -/
theorem Smooth.rough_eq : Same 5 (fun d => roughX (sa A d) (sb A d) (sc A d)) fun d => d ^ 1 • a0 + d ^ 3 • om3 a0 a1 a2 := by
  have ha : sa A = fun d => d ^ 1 • a0 := hA.sa_eq
  have hb := hA.sb_eq
  have hc := hA.sc_eq
  have oa : sa A =O[𝓝 0] fun d : ℝ => d ^ 1 := by rw [ha]; exact mono_small le_rfl _
  have ob' : (fun d : ℝ => d ^ 2 • a1 + d ^ 4 • ((3 / 20 : ℝ) • a3)) =O[𝓝 0] fun d : ℝ => d ^ 2 := (mono_small le_rfl _).add (mono_small (by norm_num) _)
  have sa' : ∀ n, Same n (sa A) fun d => d ^ 1 • a0 := fun n => by rw [ha]; exact Same.refl _ _
  have hu := (sa' 7).br hb oa (mono_small le_rfl _) (hb.size ob' (by norm_num)) ob' (n := 7) (by norm_num) (by norm_num)
  have all := (((sa' 7).add (hc.smul (1 / 12))).sub (hu.smul (1 / 12))).less (by norm_num : 5 ≤ 7)
  refine Same.trans all (Same.of_eq (r := fun d => d ^ 5 • ((1 / 80 : ℝ) • a4 - (1 / 80 : ℝ) • br a0 a3)) (fun d => ?_) (mono_small le_rfl _))
  simp only [om3, br]; words

omit hA in
lemma exp_taylor [CompleteSpace 𝔸] {X : ℝ → 𝔸} (hX : X =O[𝓝 0] fun d : ℝ => d ^ 1) :
    Same 7 (fun d => exp (X d)) fun d => 1 + X d + (1 / 2 : ℝ) • X d ^ 2 + (1 / 6 : ℝ) • X d ^ 3 + (1 / 24 : ℝ) • X d ^ 4 + (1 / 120 : ℝ) • X d ^ 5
      + (1 / 720 : ℝ) • X d ^ 6 := by
  have h0 : Tendsto X (𝓝 0) (𝓝 0) := by
    refine hX.trans_tendsto ?_
    simpa using (continuous_pow 1).tendsto (0 : ℝ)
  have h1 := ((exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := 𝔸)).isBigO_sub_partialSum_pow 7).comp_tendsto h0
  have h2 := h1.trans (((hX.norm_left).pow 7).trans (by simp only [pow_one]; exact isBigO_refl _ _))
  refine h2.congr_left fun d => ?_
  simp only [Function.comp_apply, zero_add, FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero, expSeries_apply_eq]
  simp [Nat.factorial]

omit hA in
/-- The exponential of three such terms, up to the sixth power. -/
theorem exp_same [CompleteSpace 𝔸] {X : ℝ → 𝔸} {o3 o5 : 𝔸} (hX : Same 7 X fun d => d ^ 1 • a0 + d ^ 3 • o3 + d ^ 5 • o5) :
    Same 7 (fun d => exp (X d)) fun d => 1 + d ^ 1 • a0 + d ^ 2 • ((1 / 2 : ℝ) • (a0 * a0)) + d ^ 3 • ((1 / 6 : ℝ) • (a0 * a0 * a0) + o3)
      + d ^ 4 • ((1 / 24 : ℝ) • (a0 * a0 * a0 * a0) + (1 / 2 : ℝ) • (a0 * o3 + o3 * a0))
      + d ^ 5 • ((1 / 120 : ℝ) • (a0 * a0 * a0 * a0 * a0) + (1 / 6 : ℝ) • (a0 * a0 * o3 + a0 * o3 * a0 + o3 * a0 * a0) + o5)
      + d ^ 6 • ((1 / 720 : ℝ) • (a0 * a0 * a0 * a0 * a0 * a0)
        + (1 / 24 : ℝ) • (a0 * a0 * a0 * o3 + a0 * a0 * o3 * a0 + a0 * o3 * a0 * a0 + o3 * a0 * a0 * a0) + (1 / 2 : ℝ) • (a0 * o5 + o5 * a0 + o3 * o3)) := by
  have oX' : (fun d : ℝ => d ^ 1 • a0 + d ^ 3 • o3 + d ^ 5 • o5) =O[𝓝 0] fun d : ℝ => d ^ 1 :=
    ((mono_small le_rfl _).add (mono_small (by norm_num) _)).add (mono_small (by norm_num) _)
  have oX := hX.size oX' (by norm_num)
  set s2 := a0 * o3 + o3 * a0
  set t2 := a0 * o5 + o5 * a0 + o3 * o3
  have h2 : Same 7 (fun d => X d ^ 2) fun d => d ^ 2 • (a0 * a0) + d ^ 4 • s2 + d ^ 6 • t2 := by
    simp only [pow_two (X _)]
    refine (hX.mul hX oX oX' (by norm_num) (by norm_num)).trans (Same.of_eq (r := fun d => d ^ 8 • (o3 * o5 + o5 * o3) + d ^ 10 • (o5 * o5)) (fun d => ?_)
      ((mono_small (by norm_num) _).add (mono_small (by norm_num) _)))
    simp only [s2, t2]; words
  have o2 : (fun d => X d ^ 2) =O[𝓝 0] fun d : ℝ => d ^ 2 :=
    h2.size (((mono_small le_rfl _).add (mono_small (by norm_num) _)).add (mono_small (by norm_num) _)) (by norm_num)
  set s3 := a0 * a0 * o3 + s2 * a0
  have h3 : Same 7 (fun d => X d ^ 3) fun d => d ^ 3 • (a0 * a0 * a0) + d ^ 5 • s3 := by
    simp only [pow_succ (X _) 2]
    refine (h2.mul hX o2 oX' (by norm_num) (by norm_num)).trans (Same.of_eq (r := fun d => d ^ 7 • (a0 * a0 * o5 + s2 * o3 + t2 * a0) + d ^ 9 • (s2 * o5 + t2 * o3)
      + d ^ 11 • (t2 * o5)) (fun d => ?_) (((mono_small (by norm_num) _).add (mono_small (by norm_num) _)).add (mono_small (by norm_num) _)))
    simp only [s3]; words
  have o3' : (fun d => X d ^ 3) =O[𝓝 0] fun d : ℝ => d ^ 3 := h3.size ((mono_small le_rfl _).add (mono_small (by norm_num) _)) (by norm_num)
  set s4 := a0 * a0 * a0 * o3 + s3 * a0
  have h4 : Same 7 (fun d => X d ^ 4) fun d => d ^ 4 • (a0 * a0 * a0 * a0) + d ^ 6 • s4 := by
    simp only [pow_succ (X _) 3]
    refine (h3.mul hX o3' oX' (by norm_num) (by norm_num)).trans (Same.of_eq (r := fun d => d ^ 8 • (a0 * a0 * a0 * o5 + s3 * o3) + d ^ 10 • (s3 * o5)) (fun d => ?_)
      ((mono_small (by norm_num) _).add (mono_small (by norm_num) _)))
    simp only [s4]; words
  have o4 : (fun d => X d ^ 4) =O[𝓝 0] fun d : ℝ => d ^ 4 := h4.size ((mono_small le_rfl _).add (mono_small (by norm_num) _)) (by norm_num)
  have h5 : Same 7 (fun d => X d ^ 5) fun d => d ^ 5 • (a0 * a0 * a0 * a0 * a0) := by
    simp only [pow_succ (X _) 4]
    refine (h4.mul hX o4 oX' (by norm_num) (by norm_num)).trans (Same.of_eq (r := fun d => d ^ 7 • (a0 * a0 * a0 * a0 * o3 + s4 * a0)
      + d ^ 9 • (a0 * a0 * a0 * a0 * o5 + s4 * o3) + d ^ 11 • (s4 * o5)) (fun d => ?_) (((mono_small (by norm_num) _).add (mono_small (by norm_num) _)).add (mono_small (by norm_num) _)))
    words
  have o5' : (fun d => X d ^ 5) =O[𝓝 0] fun d : ℝ => d ^ 5 := h5.size (mono_small le_rfl _) (by norm_num)
  have h6 : Same 7 (fun d => X d ^ 6) fun d => d ^ 6 • (a0 * a0 * a0 * a0 * a0 * a0) := by
    simp only [pow_succ (X _) 5]
    refine (h5.mul hX o5' oX' (by norm_num) (by norm_num)).trans (Same.of_eq (r := fun d => d ^ 8 • (a0 * a0 * a0 * a0 * a0 * o3) + d ^ 10 • (a0 * a0 * a0 * a0 * a0 * o5))
      (fun d => ?_) ((mono_small (by norm_num) _).add (mono_small (by norm_num) _)))
    words
  refine (exp_taylor oX).trans (((((((Same.refl 7 fun _ => (1 : 𝔸)).add hX).add (h2.smul _)).add (h3.smul _)).add (h4.smul _)).add (h5.smul _)).add (h6.smul _) |>.trans
    (Same.of_eq (r := fun _ => 0) (fun d => ?_) (isBigO_zero _ _)))
  simp only [s2, t2, s3, s4]; words

end Powers

end QMKitChecks.Magnus
