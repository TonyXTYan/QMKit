/-
One step of QMKit's `lindblad.monitor`: every factor keeps a density matrix positive, and a pure state pure if nothing is missed.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Instances.Matrix

/-!
# A step of a system that is watched

For jumps `L j`, each seen with the share `η j`, the code takes `e^(D dt/2) e^(𝓑 y dt) e^(D dt/2)` with `𝓑ρ = √η(Lρ + ρL†)` and
`D = 𝓛 - ½Σ𝓑²`, and brings the result to trace 1.

* `split_eq` : `𝓛 - ½Σ𝓑²` is `ρ ↦ Gρ + ρG† + ΣJρJ†` with `G = -iH/ħ - ½ΣL†L - ½ΣηL²` and `J = √(1-η) L`.
* `exp_flow_mem` : the exponential of such a map keeps a matrix positive. It is a limit of short steps that do
  (`tendsto_pow_exp`, which is Chernoff's).
* `exp_flow_nil` : with no jumps left, `ρ` goes to `e^G ρ (e^G)†`.
* `step_state`, `step_pure` : the same for the whole step, for any record and any `dt`, and its trace is never 0.
* `middle_out`, `middle_tells` : a jump without its middle `c` is the same equation, with a constant off its record.

Of the size of the error nothing is proved here: `tests/symbolic/monitor.py` finds its order.
-/

namespace QMKitChecks.Monitor

open NormedSpace Filter Topology

section Chernoff

variable {𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]

/-- Two factors that are close give powers that are close. -/
lemma norm_pow_sub_pow_le {X Y : 𝔸} {M : ℝ} (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) (n : ℕ) :
    ‖X ^ n - Y ^ n‖ ≤ n * M ^ (n - 1) * ‖X - Y‖ := by
  have hM : 0 ≤ M := (norm_nonneg X).trans hX
  induction n with
  | zero => simp
  | succ n ih =>
    have e : X ^ (n + 1) - Y ^ (n + 1) = X ^ n * (X - Y) + (X ^ n - Y ^ n) * Y := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h1 : ‖X ^ n‖ ≤ M ^ n := (norm_pow_le X n).trans (pow_le_pow_left₀ (norm_nonneg _) hX n)
    have h2 : (n : ℝ) * M ^ (n - 1) * M = n * M ^ n := by
      cases n with
      | zero => simp
      | succ k => simp [pow_succ]; ring
    calc ‖X ^ (n + 1) - Y ^ (n + 1)‖ ≤ ‖X ^ n * (X - Y)‖ + ‖(X ^ n - Y ^ n) * Y‖ := by rw [e]; exact norm_add_le _ _
      _ ≤ M ^ n * ‖X - Y‖ + (n * M ^ (n - 1) * ‖X - Y‖) * M := by
          refine add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
            ((norm_mul_le _ _).trans (mul_le_mul ih hY (norm_nonneg _) ?_))
          positivity
      _ = ((n + 1 : ℕ) : ℝ) * M ^ (n + 1 - 1) * ‖X - Y‖ := by
          rw [Nat.add_sub_cancel]; push_cast; linear_combination ‖X - Y‖ * h2

variable [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Many small steps of the right slope make the exponential. -/
theorem tendsto_pow_exp {F : ℝ → 𝔸} {D : 𝔸} (h0 : F 0 = 1) (hF : HasDerivAt F D 0) :
    Tendsto (fun n : ℕ => F (1 / (n + 1)) ^ (n + 1)) atTop (𝓝 (exp D)) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hE : HasDerivAt (fun t : ℝ => exp (t • D)) D 0 := by
    have := hasDerivAt_exp_smul_const (𝕂 := ℝ) D (0 : ℝ)
    simpa using this
  have hs : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- the two curves part more slowly than any line
  have hd : (fun t => F t - exp (t • D)) =o[𝓝 0] fun t : ℝ => t := by
    have := hasDerivAt_iff_isLittleO.1 (hF.sub hE)
    simpa [h0] using this
  have hdn := hd.comp_tendsto hs
  -- and neither is longer than 1 + ct
  set c := ‖D‖ + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  have bound : ∀ {f : ℝ → 𝔸}, f 0 = 1 → HasDerivAt f D 0 → ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t‖ ≤ 1 + c * |t| := by
    intro f hf0 hf
    have h1 := (hasDerivAt_iff_isLittleO.1 hf).def (c := 1) one_pos
    filter_upwards [h1] with t ht
    simp only [hf0, sub_zero, Real.norm_eq_abs, one_mul] at ht
    calc ‖f t‖ = ‖(f t - 1 - t • D) + 1 + t • D‖ := by congr 1; abel
      _ ≤ ‖f t - 1 - t • D‖ + ‖(1 : 𝔸)‖ + ‖t • D‖ := norm_add₃_le
      _ ≤ |t| + 1 + |t| * ‖D‖ := by rw [norm_one, norm_smul, Real.norm_eq_abs]; gcongr
      _ = 1 + c * |t| := by rw [hc]; ring
  have b1 := hs.eventually (bound h0 hF)
  have b2 := hs.eventually (bound (by simp) hE)
  have key : Tendsto (fun n : ℕ => F (1 / (n + 1)) ^ (n + 1) - exp ((1 / ((n : ℝ) + 1)) • D) ^ (n + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hr : Tendsto (fun n : ℕ => Real.exp c * (((n : ℝ) + 1) * ‖F (1 / (n + 1)) - exp ((1 / ((n : ℝ) + 1)) • D)‖)) atTop (𝓝 0) := by
      rw [← mul_zero (Real.exp c)]
      refine Tendsto.const_mul _ ?_
      have := (Asymptotics.isLittleO_iff_tendsto' (by
        filter_upwards with n hn
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [Function.comp] at hn; linarith)).1 hdn.norm_left
      refine this.congr fun n => ?_
      simp [Function.comp, mul_comm]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hr
    filter_upwards [b1, b2] with n h1 h2
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have ha : |1 / ((n : ℝ) + 1)| = 1 / ((n : ℝ) + 1) := abs_of_pos (by positivity)
    rw [ha] at h1 h2
    have hM : (1 + c * (1 / ((n : ℝ) + 1))) ^ n ≤ Real.exp c := by
      have h3 : 1 + c * (1 / ((n : ℝ) + 1)) ≤ Real.exp (c * (1 / ((n : ℝ) + 1))) := by
        linarith [Real.add_one_le_exp (c * (1 / ((n : ℝ) + 1)))]
      calc (1 + c * (1 / ((n : ℝ) + 1))) ^ n ≤ Real.exp (c * (1 / ((n : ℝ) + 1))) ^ n := pow_le_pow_left₀ (by positivity) h3 n
        _ = Real.exp (n * (c * (1 / ((n : ℝ) + 1)))) := (Real.exp_nat_mul _ n).symm
        _ ≤ Real.exp c := by
            apply Real.exp_le_exp.2
            have : (n : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 := by rw [mul_one_div, div_le_one hn]; linarith
            nlinarith
    refine (norm_pow_sub_pow_le h1 h2 (n + 1)).trans ?_
    simp only [Nat.add_sub_cancel]
    push_cast
    have := mul_le_mul_of_nonneg_right hM (mul_nonneg hn.le (norm_nonneg (F (1 / (n + 1)) - exp ((1 / ((n : ℝ) + 1)) • D))))
    linarith
  have hpow : ∀ n : ℕ, exp ((1 / ((n : ℝ) + 1)) • D) ^ (n + 1) = exp D := by
    intro n
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by push_cast; field_simp
    rw [this, one_smul]
  have := key.add_const (exp D)
  rw [zero_add] at this
  refine this.congr fun n => ?_
  rw [hpow, sub_add_cancel]

end Chernoff

section Flow

/-! ### In any algebra with an adjoint

`ρ` is an element of `𝔸`, and what acts on it is a `Super 𝔸`. Below, `𝔸` is the matrices. -/

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- What acts on a density matrix. -/
abbrev Super (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] := 𝔸 →L[ℂ] 𝔸

/-- `ρ ↦ AρB`. -/
noncomputable def sandwich (A B : 𝔸) : Super 𝔸 := ContinuousLinearMap.mulLeftRight ℂ 𝔸 A B

-- Said once for all: the instances that `simp` finds here are the same only on a closer look.
private lemma zero_smul' (T : Super 𝔸) : (0 : ℂ) • T = 0 := zero_smul ℂ T
private lemma smul_zero' (c : ℂ) : c • (0 : Super 𝔸) = 0 := by ext1 ρ; simp

@[simp] lemma sandwich_apply (A B ρ : 𝔸) : sandwich A B ρ = A * ρ * B := rfl

lemma sandwich_mul (A B A' B' : 𝔸) : sandwich A B * sandwich A' B' = sandwich (A * A') (B' * B) := by
  ext1 ρ; simp [mul_assoc]

variable [StarRing 𝔸]

/-- `ρ ↦ Gρ + ρG† + Σ JρJ†`, over a list of jumps as the code has it. -/
noncomputable def flow (G : 𝔸) (J : List 𝔸) : Super 𝔸 :=
  sandwich G 1 + sandwich 1 (star G) + (J.map fun L => sandwich L (star L)).sum

lemma sum_sandwich_apply (J : List 𝔸) (ρ : 𝔸) :
    (J.map fun L => sandwich L (star L)).sum ρ = (J.map fun L => L * ρ * star L).sum := by
  induction J with
  | nil => simp
  | cons L J ih => simp [ih]

lemma flow_apply (G : 𝔸) (J : List 𝔸) (ρ : 𝔸) :
    flow G J ρ = G * ρ + ρ * star G + (J.map fun L => L * ρ * star L).sum := by
  simp [flow, sum_sandwich_apply]

/-- What is needed of the set of positive matrices. -/
structure IsCone (S : Set 𝔸) : Prop where
  closed : IsClosed S
  zero : (0 : 𝔸) ∈ S
  add : ∀ {a b}, a ∈ S → b ∈ S → a + b ∈ S
  smul : ∀ {t : ℝ} {a}, 0 ≤ t → a ∈ S → (t : ℂ) • a ∈ S
  conj : ∀ (B : 𝔸) {a}, a ∈ S → B * a * star B ∈ S

variable [StarModule ℂ 𝔸]

/-- A short step whose positivity can be seen: `(1 + tG)ρ(1 + tG)† + tΣJρJ†`. -/
private noncomputable def small (G : 𝔸) (J : List 𝔸) (t : ℝ) : Super 𝔸 :=
  1 + (t : ℂ) • flow G J + ((t : ℂ) ^ 2) • sandwich G (star G)

private lemma small_apply (G : 𝔸) (J : List 𝔸) (t : ℝ) (ρ : 𝔸) :
    small G J t ρ = (1 + (t : ℂ) • G) * ρ * star (1 + (t : ℂ) • G) + (t : ℂ) • (J.map fun L => L * ρ * star L).sum := by
  have e : star (1 + (t : ℂ) • G) = 1 + (t : ℂ) • star G := by
    rw [star_add, star_one, star_smul]; simp
  rw [e]
  change ρ + (t : ℂ) • (flow G J ρ) + ((t : ℂ) ^ 2) • (G * ρ * star G) = _
  rw [flow_apply]
  simp only [smul_add, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
  abel

private lemma small_mem {S : Set 𝔸} (hS : IsCone S) (G : 𝔸) (J : List 𝔸) {t : ℝ} (ht : 0 ≤ t) {ρ : 𝔸} (h : ρ ∈ S) :
    small G J t ρ ∈ S := by
  rw [small_apply]
  refine hS.add (hS.conj _ h) (hS.smul ht ?_)
  induction J with
  | nil => simpa using hS.zero
  | cons L J ih => simpa using hS.add (hS.conj L h) ih

variable [CompleteSpace 𝔸] [Nontrivial 𝔸]

/-- `e^flow` keeps what is positive positive. A step of the length `t ≥ 0` is of this kind too: see `smul_flow`. -/
theorem exp_flow_mem {S : Set 𝔸} (hS : IsCone S) (G : 𝔸) (J : List 𝔸) {ρ : 𝔸} (h : ρ ∈ S) : exp (flow G J) ρ ∈ S := by
  have hd : HasDerivAt (small G J) (flow G J) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.smul_const (flow G J)).const_add 1
    have h3 := (h1.pow 2).smul_const (sandwich G (star G))
    have h4 := h2.add h3
    convert h4 using 1
    · funext t; rfl
    · simp [zero_smul']
  have h1 := tendsto_pow_exp (F := small G J) (by simp [small, zero_smul']) hd
  have h2 : Tendsto (fun k : ℕ => (small G J (1 / (k + 1)) ^ (k + 1)) ρ) atTop (𝓝 (exp (flow G J) ρ)) :=
    ((ContinuousLinearMap.apply ℂ 𝔸 ρ).continuous.tendsto _).comp h1
  refine hS.closed.mem_of_tendsto h2 (Eventually.of_forall fun k => ?_)
  have ht : (0 : ℝ) ≤ 1 / (k + 1) := by positivity
  have : ∀ j : ℕ, (small G J (1 / (k + 1)) ^ j) ρ ∈ S := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih => rw [pow_succ']; exact small_mem hS G J ht ih
  exact this _

omit [Nontrivial 𝔸] [StarModule ℂ 𝔸] in
/-- And it never makes nothing of something. -/
theorem exp_flow_ne_zero (G : 𝔸) (J : List 𝔸) {ρ : 𝔸} (h0 : ρ ≠ 0) : exp (flow G J) ρ ≠ 0 := by
  let _ : NormedAlgebra ℚ (Super 𝔸) := NormedAlgebra.restrictScalars ℚ ℝ _
  intro e
  have h1 : exp (-flow G J) * exp (flow G J) = 1 := by
    rw [← exp_add_of_commute ((Commute.refl (flow G J)).neg_left), neg_add_cancel, exp_zero]
  apply h0
  have h2 := congrArg (fun T : Super 𝔸 => T ρ) h1
  simpa [e] using h2.symm

omit [StarModule ℂ 𝔸] in
/-- With no jumps it is `ρ ↦ e^G ρ (e^G)†`. -/
theorem exp_flow_nil [ContinuousStar 𝔸] (G : 𝔸) : exp (flow G []) = sandwich (exp G) (star (exp G)) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ _
  have h0 : sandwich (1 : 𝔸) 1 = 1 := by ext1 ρ; simp
  have hE : ∀ X : 𝔸, HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    intro X; simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have hd : HasDerivAt (fun t : ℝ => sandwich (exp (t • G)) (exp (t • star G))) (flow G []) 0 := by
    have hl := ((ContinuousLinearMap.mul ℂ 𝔸).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hE G)
    have hr := ((ContinuousLinearMap.mul ℂ 𝔸).flip.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hE (star G))
    convert hl.mul hr using 1
    · funext t; ext1 ρ; simp [mul_assoc]
    · ext1 ρ; simp [flow_apply]
  have h1 := tendsto_pow_exp (F := fun t : ℝ => sandwich (exp (t • G)) (exp (t • star G))) (by simp [h0]) hd
  have hs : ∀ (X : 𝔸) (k : ℕ), exp (((1 : ℝ) / (k + 1)) • X) ^ (k + 1) = exp X := by
    intro X k
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have : ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 1 := by push_cast; field_simp
    rw [this, one_smul]
  have hp : ∀ (A B : 𝔸) (k : ℕ), sandwich A B ^ k = sandwich (A ^ k) (B ^ k) := by
    intro A B k
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [pow_succ, ih, sandwich_mul, ← pow_succ, ← pow_succ']
  have h2 : Tendsto (fun _ : ℕ => sandwich (exp G) (exp (star G))) atTop (𝓝 (exp (flow G []))) := by
    refine h1.congr fun k => ?_
    rw [hp, hs, hs]
  rw [tendsto_nhds_unique h2 tendsto_const_nhds, star_exp]

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] in
/-- Half a step has jumps too: `t·flow G J = flow (tG) (√t J)`. -/
lemma smul_flow (G : 𝔸) (J : List 𝔸) {t : ℝ} (ht : 0 ≤ t) :
    (t : ℂ) • flow G J = flow ((t : ℂ) • G) (J.map fun L => ((√t : ℝ) : ℂ) • L) := by
  have hq : ((√t : ℝ) : ℂ) * ((√t : ℝ) : ℂ) = t := by exact_mod_cast congrArg ((↑) : ℝ → ℂ) (Real.mul_self_sqrt ht)
  ext1 ρ
  rw [smul_apply, flow_apply, flow_apply, smul_add, smul_add, star_smul]
  congr 1
  · simp
  · induction J with
    | nil => simp
    | cons L J ih =>
      simp only [List.map_cons, List.sum_cons, smul_add, ih]
      congr 1
      simp only [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul, hq]

/-! ### The step -/

/-- One jump that is watched: the share that is seen and what the record of this step says. -/
structure Look (𝔸 : Type*) where
  L : 𝔸
  seen : ℝ
  seen_nonneg : 0 ≤ seen
  seen_le : seen ≤ 1
  record : ℝ

/-- `√η L`, the code's `_kicks`. -/
noncomputable def Look.K (l : Look 𝔸) : 𝔸 := ((√l.seen : ℝ) : ℂ) • l.L

/-- What is missed, the code's `_missed`. -/
noncomputable def Look.missed (l : Look 𝔸) : 𝔸 := ((√(1 - l.seen) : ℝ) : ℂ) • l.L

/-- The code's `_G`: `K₀ - ½ΣL†L - ½ΣηL²`, with `K₀ = -iH/ħ`. -/
noncomputable def gen (K₀ : 𝔸) (looks : List (Look 𝔸)) : 𝔸 :=
  K₀ + (looks.map fun l => -(1 / 2 : ℂ) • (star l.L * l.L) - (1 / 2 : ℂ) • (l.K * l.K)).sum

/-- The master equation: `𝓛ρ = -i[H, ρ]/ħ + Σ(LρL† - ½{L†L, ρ})`. -/
noncomputable def lindblad (K₀ : 𝔸) (looks : List (Look 𝔸)) : Super 𝔸 :=
  flow (K₀ + (looks.map fun l => -(1 / 2 : ℂ) • (star l.L * l.L)).sum) (looks.map Look.L)

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] [StarModule ℂ 𝔸] in
private lemma flow_add (G G' : 𝔸) (J J' : List 𝔸) : flow (G + G') (J ++ J') = flow G J + flow G' J' := by
  ext1 ρ
  simp only [flow_apply, add_apply, star_add, add_mul, mul_add, List.map_append, List.sum_append]
  abel

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] in
private lemma split_one (l : Look 𝔸) : flow (-(1 / 2 : ℂ) • (star l.L * l.L)) [l.L] - (1 / 2 : ℂ) • (flow l.K [] * flow l.K [])
    = flow (-(1 / 2 : ℂ) • (star l.L * l.L) - (1 / 2 : ℂ) • (l.K * l.K)) [l.missed] := by
  have h1 : ((√l.seen : ℝ) : ℂ) * ((√l.seen : ℝ) : ℂ) = l.seen := by
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (Real.mul_self_sqrt l.seen_nonneg)
  have h2 : ((√(1 - l.seen) : ℝ) : ℂ) * ((√(1 - l.seen) : ℝ) : ℂ) = 1 - l.seen := by
    have := congrArg ((↑) : ℝ → ℂ) (Real.mul_self_sqrt (sub_nonneg.2 l.seen_le))
    push_cast at this; exact this
  have hm : ∀ ρ : 𝔸, l.missed * ρ * star l.missed = l.L * ρ * star l.L - l.K * ρ * star l.K := by
    intro ρ
    simp only [Look.missed, Look.K, star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2, sub_smul, one_smul]
  ext1 ρ
  have hk : (flow l.K [] * flow l.K []) ρ = l.K * (l.K * ρ + ρ * star l.K) + (l.K * ρ + ρ * star l.K) * star l.K := by
    simp [flow_apply]
  have hh : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simp only [sub_apply, smul_apply, hk, flow_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hm]
  simp only [star_sub, star_smul, star_mul, star_star, star_neg, hh, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_add, mul_assoc]
  module

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] in
/-- What the splitting rests on: `𝓛 - ½Σ𝓑²`, with `𝓑ρ = Kρ + ρK†`, is a flow whose jumps are what is missed. -/
theorem split_eq (K₀ : 𝔸) (looks : List (Look 𝔸)) :
    lindblad K₀ looks - (1 / 2 : ℂ) • (looks.map fun l => flow l.K [] * flow l.K []).sum = flow (gen K₀ looks) (looks.map Look.missed) := by
  induction looks with
  | nil => simp [lindblad, gen, smul_zero']
  | cons l looks ih =>
    have e1 : lindblad K₀ (l :: looks) = flow (-(1 / 2 : ℂ) • (star l.L * l.L)) [l.L] + lindblad K₀ looks := by
      unfold lindblad
      rw [← flow_add]
      simp only [List.map_cons, List.sum_cons, List.singleton_append]
      congr 1; abel
    have e2 : flow (gen K₀ (l :: looks)) ((l :: looks).map Look.missed)
        = flow (-(1 / 2 : ℂ) • (star l.L * l.L) - (1 / 2 : ℂ) • (l.K * l.K)) [l.missed] + flow (gen K₀ looks) (looks.map Look.missed) := by
      rw [← flow_add]
      simp only [gen, List.map_cons, List.sum_cons, List.singleton_append]
      congr 1; abel
    rw [e1, e2, ← ih, ← split_one, List.map_cons, List.sum_cons, smul_add]
    abel

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] in
/-- The middle `c` of a jump: `L + c` moves the state as `L` does with `iħ(c̄L - cL†)/2` more in `H`, that is `½(c̄L - cL†)` more
in `-iH/ħ`. -/
theorem middle_out (L : 𝔸) (c : ℂ) :
    flow (-(1 / 2 : ℂ) • (star (L + c • (1 : 𝔸)) * (L + c • (1 : 𝔸)))) [L + c • (1 : 𝔸)]
      = flow ((1 / 2 : ℂ) • (star c • L - c • star L) + -(1 / 2 : ℂ) • (star L * L)) [L] := by
  have hh : star (1 / 2 : ℂ) = 1 / 2 := by simp
  ext1 ρ
  simp only [flow_apply, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, star_add, star_smul, star_mul, star_one, star_star, star_sub,
    star_neg, hh, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_add, smul_sub, one_mul, mul_one, mul_assoc]
  module

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] in
/-- And what it tells differs by a number, `2 Re c` with `√η` in `c`. -/
theorem middle_tells (K : 𝔸) (c : ℂ) : flow (K + c • (1 : 𝔸)) [] = flow K [] + (c + star c) • (1 : Super 𝔸) := by
  ext1 ρ
  simp only [flow_apply, List.map_nil, List.sum_nil, add_zero, star_add, star_smul, star_one, add_apply, smul_apply,
    one_apply_eq_self, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, add_smul]
  abel

/-- The exponents of the records, there and back: half of each but the last, the last, and the halves again. -/
noncomputable def thereAndBack (Y : List 𝔸) : List 𝔸 :=
  (Y.dropLast.map fun K => (1 / 2 : ℂ) • K) ++ Y.getLast?.toList ++ (Y.dropLast.map fun K => (1 / 2 : ℂ) • K).reverse

/-- `√η y dt L` for each jump. -/
noncomputable def kicks (looks : List (Look 𝔸)) (dt : ℝ) : List 𝔸 := looks.map fun l => ((l.record * dt : ℝ) : ℂ) • l.K

/-- Half a step of what the records do not tell. -/
noncomputable def half (K₀ : 𝔸) (looks : List (Look 𝔸)) (dt : ℝ) : Super 𝔸 :=
  exp (((dt / 2 : ℝ) : ℂ) • flow (gen K₀ looks) (looks.map Look.missed))

/-- What a step makes of a state before the trace is made 1. The first of the list acts first. -/
noncomputable def raw (K₀ : 𝔸) (looks : List (Look 𝔸)) (dt : ℝ) (ρ : 𝔸) : 𝔸 :=
  half K₀ looks dt ((thereAndBack (kicks looks dt)).foldl (fun ρ Y => exp (flow Y []) ρ) (half K₀ looks dt ρ))

/-- Every factor of a step keeps what is positive positive and makes something of something. -/
theorem raw_mem {S : Set 𝔸} (hS : IsCone S) (K₀ : 𝔸) (looks : List (Look 𝔸)) {dt : ℝ} (hdt : 0 ≤ dt) {ρ : 𝔸} (h : ρ ∈ S)
    (h0 : ρ ≠ 0) : raw K₀ looks dt ρ ∈ S ∧ raw K₀ looks dt ρ ≠ 0 := by
  have hh : ∀ σ : 𝔸, σ ∈ S ∧ σ ≠ 0 → half K₀ looks dt σ ∈ S ∧ half K₀ looks dt σ ≠ 0 := by
    intro σ hσ
    unfold half
    rw [smul_flow _ _ (by positivity)]
    exact ⟨exp_flow_mem hS _ _ hσ.1, exp_flow_ne_zero _ _ hσ.2⟩
  have hk : ∀ (Y : List 𝔸) (σ : 𝔸), σ ∈ S ∧ σ ≠ 0 →
      Y.foldl (fun ρ Y => exp (flow Y []) ρ) σ ∈ S ∧ Y.foldl (fun ρ Y => exp (flow Y []) ρ) σ ≠ 0 := by
    intro Y
    induction Y with
    | nil => intro σ hσ; exact hσ
    | cons y Y ih => intro σ hσ; exact ih _ ⟨exp_flow_mem hS _ _ hσ.1, exp_flow_ne_zero _ _ hσ.2⟩
  exact hh _ (hk _ _ (hh ρ ⟨h, h0⟩))

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] [StarModule ℂ 𝔸] in
/-- Where all is seen no jump is left. -/
lemma flow_missed {looks : List (Look 𝔸)} (hs : ∀ l ∈ looks, l.seen = 1) (G : 𝔸) : flow G (looks.map Look.missed) = flow G [] := by
  ext1 ρ
  rw [flow_apply, flow_apply]
  congr 1
  induction looks with
  | nil => simp
  | cons l looks ih =>
    have h1 : l.missed = 0 := by simp [Look.missed, hs l (by simp)]
    have h2 := ih fun l hl => hs l (List.mem_cons_of_mem _ hl)
    simp only [List.map_cons, List.sum_cons, h1, h2]
    simp

/-- What a step does if all is seen: `ρ ↦ MρM†` with one `M`. -/
theorem raw_seen [ContinuousStar 𝔸] (K₀ : 𝔸) (looks : List (Look 𝔸)) (hs : ∀ l ∈ looks, l.seen = 1) (dt : ℝ) (ρ : 𝔸) :
    let h := exp (((dt / 2 : ℝ) : ℂ) • gen K₀ looks)
    let M := h * (thereAndBack (kicks looks dt)).foldl (fun M Y => exp Y * M) h
    raw K₀ looks dt ρ = M * ρ * star M := by
  intro h M
  have hh : half K₀ looks dt = sandwich h (star h) := by
    have e : ((dt / 2 : ℝ) : ℂ) • flow (gen K₀ looks) (looks.map Look.missed) = flow (((dt / 2 : ℝ) : ℂ) • gen K₀ looks) [] := by
      rw [flow_missed hs]
      ext1 σ
      simp [flow_apply, star_smul]
    rw [half, e, exp_flow_nil]
  have hk : ∀ (Y : List 𝔸) (N : 𝔸), Y.foldl (fun ρ Y => exp (flow Y []) ρ) (N * ρ * star N)
      = Y.foldl (fun M Y => exp Y * M) N * ρ * star (Y.foldl (fun M Y => exp Y * M) N) := by
    intro Y
    induction Y with
    | nil => intro N; rfl
    | cons y Y ih =>
      intro N
      rw [List.foldl_cons, List.foldl_cons, ← ih, exp_flow_nil, sandwich_apply]
      simp only [star_mul, mul_assoc]
  unfold raw
  rw [hh, sandwich_apply, sandwich_apply, hk]
  simp only [M, star_mul, mul_assoc]

end Flow

section Matrices

/-! ### Density matrices -/

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The norm of the largest row. It serves to speak of limits, and no statement below depends on it. -/
noncomputable local instance : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
local instance : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _

lemma isCone_posSemidef : IsCone {A : Matrix n n ℂ | A.PosSemidef} where
  closed := isClosed_setOfPred_posSemidef
  zero := Matrix.PosSemidef.zero
  add ha hb := Matrix.PosSemidef.add ha hb
  smul ht ha := Matrix.PosSemidef.smul ha (by exact_mod_cast ht)
  conj B _ ha := Matrix.PosSemidef.mul_mul_conjTranspose_same ha B

/-- The step of the code. -/
noncomputable def step (K₀ : Matrix n n ℂ) (looks : List (Look (Matrix n n ℂ))) (dt : ℝ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  (raw K₀ looks dt ρ).trace⁻¹ • raw K₀ looks dt ρ

/-- Whatever the records say and however long the step is, a density matrix comes out as one: positive, and with a trace that
can be made 1. -/
theorem step_state [Nonempty n] (K₀ : Matrix n n ℂ) (looks : List (Look (Matrix n n ℂ))) {dt : ℝ} (hdt : 0 ≤ dt) {ρ : Matrix n n ℂ}
    (h : ρ.PosSemidef) (h0 : ρ ≠ 0) :
    0 < (raw K₀ looks dt ρ).trace ∧ (step K₀ looks dt ρ).PosSemidef ∧ (step K₀ looks dt ρ).trace = 1 := by
  obtain ⟨c, c0⟩ := raw_mem isCone_posSemidef K₀ looks hdt h h0
  have c : (raw K₀ looks dt ρ).PosSemidef := c
  have ht : 0 < (raw K₀ looks dt ρ).trace :=
    lt_of_le_of_ne c.trace_nonneg fun e => c0 (c.trace_eq_zero_iff.1 e.symm)
  refine ⟨ht, Matrix.PosSemidef.smul c (inv_nonneg.2 ht.le), ?_⟩
  rw [step, trace_smul, smul_eq_mul, inv_mul_cancel₀ ht.ne']

/-- If all of every record is seen, a pure state `ψψ†` comes out as one, `φφ†` with `φ = Mψ`, where `M` is the same product of
exponentials that the code applies to `ψ`. -/
theorem step_pure [Nonempty n] (K₀ : Matrix n n ℂ) (looks : List (Look (Matrix n n ℂ))) (hs : ∀ l ∈ looks, l.seen = 1) (dt : ℝ)
    (ψ : n → ℂ) : let h := exp (((dt / 2 : ℝ) : ℂ) • gen K₀ looks)
    let φ := (h * (thereAndBack (kicks looks dt)).foldl (fun M Y => exp Y * M) h) *ᵥ ψ
    raw K₀ looks dt (vecMulVec ψ (star ψ)) = vecMulVec φ (star φ) := by
  have : @ContinuousStar (Matrix n n ℂ) PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
    ⟨(continuous_id : Continuous fun A : Matrix n n ℂ => A).matrix_conjTranspose⟩
  intro h φ
  have := raw_seen K₀ looks hs dt (vecMulVec ψ (star ψ))
  simp only [φ]
  rw [this, mul_vecMulVec, vecMulVec_mul, star_mulVec]
  rfl

end Matrices

end QMKitChecks.Monitor
