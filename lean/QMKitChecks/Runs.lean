/-
`lindblad.trajectory`: single runs with clicks, and why their mean is the master equation.
-/
import QMKitChecks.Steady
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Runs with clicks

Between clicks a run goes by `e^{sG}ψ`, which gets shorter. It clicks when the norm² has come down to a random number, and another number says which jump that was.

* `norm_falls`, `norm_antitone` : the norm² falls at the rate `Σ‖Lψ‖²` and never rises.
* `click_found` : the halving closes in on the first time at which it is down to the number that was drawn.
* `mean_click` : so over all numbers the clicks come at the rate `Σ‖Lψ‖²`, and no click has the chance `‖e^{tG}ψ‖²`.
* `which_eq`, `which_share` : the jump is the first whose share passes the number, and each comes with its share.
* `runs_mean` : the mean of `|ψ⟩⟨ψ|` over the runs, click by click, is `e^{t𝓛}|ψ⟩⟨ψ|`: with up to `N` clicks it is off by `M(bt)^(N+1)/(N+1)!` at most.
* `at_share` : one series serves for all the times within a step.

`runs` puts the rates of `mean_click` and the shares of `which_share` together for one click after the other. That the numbers of one run are independent is in that.
-/

namespace QMKitChecks.Runs

open NormedSpace Filter Topology MeasureTheory Set

/-! ### The sum over the clicks, in any algebra -/

section Dyson
open scoped Nat
variable {𝔅 : Type*} [NormedRing 𝔅] [NormedAlgebra ℝ 𝔅] [CompleteSpace 𝔅] (A B : 𝔅)

/-- `e^{tA}` for the runs that never click, and for the others the first click `B` at the time `s` with all that may come after it: up to `N` clicks. -/
noncomputable def dyson : ℕ → ℝ → 𝔅
  | 0, t => exp (t • A)
  | N + 1, t => exp (t • A) + ∫ s in (0 : ℝ)..t, dyson N (t - s) * B * exp (s • A)

lemma exp_cont (X : 𝔅) : Continuous fun t : ℝ => exp (t • X) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (𝕂 := ℝ) X t).continuousAt

lemma dyson_cont (N : ℕ) : Continuous (dyson A B N) := by
  induction N with
  | zero => exact exp_cont A
  | succ N ih =>
    refine (exp_cont A).add ?_
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun t s => dyson A B N (t - s) * B * exp (s • A)) ?_ continuous_id
    exact ((ih.comp (continuous_fst.sub continuous_snd)).mul continuous_const).mul ((exp_cont A).comp continuous_snd)

/-- **The first click**: `e^{t(A+B)}` is what never clicks, and the first click at any time before `t` with the whole motion after it. -/
theorem first_click (t : ℝ) : exp (t • (A + B)) = exp (t • A) + ∫ s in (0 : ℝ)..t, exp ((t - s) • (A + B)) * B * exp (s • A) := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s : ℝ => exp ((t - s) • (A + B)) * exp (s • A)) (-(exp ((t - s) • (A + B)) * B * exp (s • A))) s := by
    intro s _
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (A + B) (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    refine (h1.mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s)).congr_deriv ?_
    simp only [Function.comp_apply, neg_smul, one_smul]
    noncomm_ring
  have hc : Continuous fun s : ℝ => -(exp ((t - s) • (A + B)) * B * exp (s • A)) :=
    ((((exp_cont (A + B)).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (exp_cont A)).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_neg] at h
  simp only [sub_self, zero_smul, exp_zero, one_mul, sub_zero, mul_one] at h
  rw [← sub_eq_iff_eq_add', ← neg_sub, ← h, neg_neg]

/-- **Up to `N` clicks are all but `M (bt)^(N+1)/(N+1)!` of the motion**, if `e^{sA}` lengthens nothing, the whole motion no more than `M`, and `B` is no longer
than `b`. -/
theorem dyson_error {M b : ℝ} (hA : ∀ s : ℝ, 0 ≤ s → ‖exp (s • A)‖ ≤ 1) (hM : ∀ s : ℝ, 0 ≤ s → ‖exp (s • (A + B))‖ ≤ M) (hB : ‖B‖ ≤ b) (N : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : ‖exp (t • (A + B)) - dyson A B N t‖ ≤ M * (b * t) ^ (N + 1) / (N + 1)! := by
  have hb : 0 ≤ b := (norm_nonneg _).trans hB
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have three : ∀ {X Y Z : 𝔅} {x : ℝ}, ‖X‖ ≤ x → ‖Y‖ ≤ b → ‖Z‖ ≤ 1 → ‖X * Y * Z‖ ≤ x * b := by
    intro X Y Z x hX hY hZ
    have hx := (norm_nonneg _).trans hX
    calc _ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ x * b * 1 := by gcongr
      _ = _ := mul_one _
  induction N generalizing t with
  | zero =>
    rw [first_click, dyson, add_sub_cancel_left]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M * b) fun s hs => ?_).trans (le_of_eq ?_)
    · rw [uIoc_of_le ht] at hs
      exact three (hM _ (by linarith [hs.2])) hB (hA _ hs.1.le)
    · rw [sub_zero, abs_of_nonneg ht]; simp; ring
  | succ N ih =>
    have e : exp (t • (A + B)) - dyson A B (N + 1) t = ∫ s in (0 : ℝ)..t, (exp ((t - s) • (A + B)) - dyson A B N (t - s)) * B * exp (s • A) := by
      rw [first_click, dyson, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
      · simp only [sub_mul]
      · exact ((((exp_cont (A + B)).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (exp_cont A)).intervalIntegrable _ _
      · exact ((((dyson_cont A B N).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (exp_cont A)).intervalIntegrable _ _
    rw [e]
    have hc : Continuous fun s : ℝ => M * (b * (t - s)) ^ (N + 1) / (N + 1)! * b := by fun_prop
    refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_ (hc.intervalIntegrable _ _)).trans (le_of_eq ?_)
    · refine Eventually.of_forall fun s hs => three (ih (by linarith [hs.2])) hB (hA _ hs.1.le)
    · have h1 : ∀ s : ℝ, M * (b * (t - s)) ^ (N + 1) / (N + 1)! * b = M * b ^ (N + 2) / (N + 1)! * (t - s) ^ (N + 1) := fun s => by rw [mul_pow]; ring
      simp only [h1]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun s => s ^ (N + 1)) t, sub_self, sub_zero, integral_pow,
        Nat.factorial_succ (N + 1)]
      have : ((N + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp; ring

end Dyson

/-! ### One run -/

section Run
open Matrix Master WithLp
open Series (asMap)
open scoped Matrix.Norms.L2Operator

attribute [local instance] matrixReal matrixRat matrixComplete

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) (hbar : ℝ)

/-- The state between two clicks, not normalised: `e^{sG}ψ`. -/
noncomputable def quiet (G : Matrix ι ι ℂ) (ψ : ι → ℂ) (s : ℝ) : ι → ℂ := exp ((s : ℂ) • G) *ᵥ ψ

/-- How fast each jump clicks in this state, `‖Lψ‖²`, all together. -/
noncomputable def rate (J : List (Matrix ι ι ℂ)) (ψ : ι → ℂ) : ℝ := (J.map fun L => len (L *ᵥ ψ) ^ 2).sum

omit [DecidableEq ι] in
lemma rate_nonneg (ψ : ι → ℂ) : 0 ≤ rate J ψ := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨L, -, rfl⟩ := List.mem_map.1 hx
  positivity

lemma quiet_toLp (G : Matrix ι ι ℂ) (ψ : ι → ℂ) (s : ℝ) : toLp 2 (quiet G ψ s) = Steady.later (asMap G) (toLp 2 ψ) s := by
  rw [Steady.later, Series.exp_asMap]; rfl

lemma asMap_left (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) : inner ℂ (asMap A x) y = inner ℂ x (asMap Aᴴ y) := by
  have : asMap Aᴴ = ContinuousLinearMap.adjoint (asMap A) := map_star (toEuclideanCLM (n := ι) (𝕜 := ℂ)) A
  rw [this, ContinuousLinearMap.adjoint_inner_right]

lemma inner_loss (x : EuclideanSpace ℂ ι) : inner ℂ x (asMap (loss J) x) = ((rate J (ofLp x) : ℝ) : ℂ) := by
  induction J with
  | nil => simp [loss, rate]
  | cons L J ih =>
    have e : asMap (loss (L :: J)) = asMap Lᴴ * asMap L + asMap (loss J) := by
      rw [show loss (L :: J) = Lᴴ * L + loss J by simp [loss]]
      exact (map_add (toEuclideanCLM (n := ι) (𝕜 := ℂ)) _ _).trans (congrArg (· + _) (map_mul (toEuclideanCLM (n := ι) (𝕜 := ℂ)) _ _))
    rw [e, _root_.add_apply, inner_add_right, ih, mul_apply_eq_comp, ← asMap_left, inner_self_eq_norm_sq_to_K]
    simp only [rate, List.map_cons, List.sum_cons]
    rw [len_eq_norm]; push_cast; rfl

include h in
/-- **The norm² of the state falls at the rate at which it clicks**: so it is the chance that no click has come. -/
theorem norm_falls (ψ : ι → ℂ) (s : ℝ) :
    HasDerivAt (fun s => len (quiet (genG H J hbar) ψ s) ^ 2) (-rate J (quiet (genG H J hbar) ψ s)) s := by
  set G := genG H J hbar with hG
  set φ : ℝ → EuclideanSpace ℂ ι := Steady.later (asMap G) (toLp 2 ψ) with hφ
  have hl : ∀ s, len (quiet G ψ s) = ‖φ s‖ := fun s => by rw [len_eq_norm, quiet_toLp]
  have h1 : HasDerivAt φ (asMap G (φ s)) s := Steady.later_deriv _ _ s
  have h2 := h1.inner ℂ h1
  have h3 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h2)
  have e1 : (Complex.reCLM ∘ fun s => inner ℂ (φ s) (φ s)) = fun s => len (quiet G ψ s) ^ 2 := by
    funext s
    rw [hl, Function.comp_apply, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [e1] at h3
  refine h3.congr_deriv ?_
  have e2 : inner ℂ (φ s) (asMap G (φ s)) + inner ℂ (asMap G (φ s)) (φ s) = -inner ℂ (φ s) (asMap (loss J) (φ s)) := by
    rw [asMap_left, ← inner_add_right, ← inner_neg_right, ← _root_.add_apply, ← map_add, ← _root_.neg_apply, ← map_neg]
    congr 3
    rw [add_comm G]; exact eq_neg_of_add_eq_zero_left (balance h J hbar)
  rw [e2, inner_loss]
  have : ofLp (φ s) = quiet G ψ s := by rw [hφ, ← quiet_toLp]
  rw [this]
  simp

include h in
/-- It never rises. -/
theorem norm_antitone (ψ : ι → ℂ) : Antitone fun s => len (quiet (genG H J hbar) ψ s) ^ 2 :=
  antitone_of_hasDerivAt_nonpos (fun s => norm_falls h J hbar ψ s) fun _ => neg_nonpos.2 (rate_nonneg J _)

/-- **What a step of the code goes by**: the terms of `_series` for the whole of a step of up to `3/size`, with powers of the share `s` before them, are
`e^{s·step·G}ψ` at every share, to `1.3·10⁻¹⁵√n` of the length that `ψ` has. So one series serves for all the turns of the search. -/
theorem at_share [Nonempty ι] {hbar : ℝ} (hb : 0 < hbar) {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) {step : ℝ} (h0 : 0 ≤ step)
    (hs : size H J hbar * step ≤ 3) (x : EuclideanSpace ℂ ι) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    let A : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := asMap (genG H J hbar)
    let largest : EuclideanSpace ℂ ι → ℝ := fun x => ‖ofLp x‖
    let k := Series.stop largest (Series.largest largest (Series.total A step x)) 1e-17 A step x
    ‖∑ j ∈ Finset.range (k + 1), (s : ℂ) ^ j • Series.term A step x j - toLp 2 (quiet (genG H J hbar) (ofLp x) (s * step))‖ ≤ 1.3e-15 * √(Fintype.card ι) * ‖x‖ := by
  intro A largest k
  have hC : 0 < √(Fintype.card ι) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  have hz : ‖(step : ℂ)‖ * ‖asMap (genG H J hbar)‖ ≤ 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, l2_opNorm_toEuclideanCLM, mul_comm]
    exact (mul_le_mul_of_nonneg_right (norm_genG_le h J hb).1 h0).trans hs
  have main := Series.series_share (p := fun x : EuclideanSpace ℂ ι => ‖ofLp x‖) (C := √(Fintype.card ι)) (ε := 1e-17) (z := 3)
    (fun x => (Series.len_largest (ofLp x)).1) hC (fun x => (Series.len_largest (ofLp x)).2) (by norm_num) (asMap (genG H J hbar)) hz x s0 s1
  rw [quiet_toLp, Steady.later]
  have e : ((s * step : ℝ) : ℂ) = (s : ℂ) * step := by push_cast; ring
  rw [e]
  refine main.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h3 := Series.exp_three
  have h4 : (Real.exp 3 - 1) / 3 * Real.exp 3 ≤ 130 := by nlinarith [Real.exp_pos 3]
  calc _ = √(Fintype.card ι) * 1e-17 * ((Real.exp 3 - 1) / 3 * Real.exp 3) := by ring
    _ ≤ √(Fintype.card ι) * 1e-17 * 130 := by gcongr
    _ = _ := by ring

/-! ### The mean over the runs -/

/-- The mean of `|ψ⟩⟨ψ|` at the time `t` over all runs with up to `N` clicks, each with its chance. A run without a click has the chance `‖φ(t)‖²` and ends in
`φ(t)/‖φ(t)‖`, which gives `|φ(t)⟩⟨φ(t)|`. The others click first at some time `s`, with the jump `L` at the rate `‖Lφ(s)‖²`, and go on from `Lφ(s)`, made whole. -/
noncomputable def runs (G : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) : ℕ → ℝ → (ι → ℂ) → Matrix ι ι ℂ
  | 0, t, ψ => vecMulVec (quiet G ψ t) (star (quiet G ψ t))
  | N + 1, t, ψ => vecMulVec (quiet G ψ t) (star (quiet G ψ t))
      + ∫ s in (0 : ℝ)..t, (J.map fun L => ((len (L *ᵥ quiet G ψ s) ^ 2 : ℝ) : ℂ) • runs G J N (t - s) (((len (L *ᵥ quiet G ψ s))⁻¹ : ℝ) • (L *ᵥ quiet G ψ s))).sum

omit [DecidableEq ι] in
/-- Its chance times a state made whole is what it was. -/
lemma whole_again (χ : ι → ℂ) : ((len χ ^ 2 : ℝ) : ℂ) • vecMulVec (((len χ)⁻¹ : ℝ) • χ) (star (((len χ)⁻¹ : ℝ) • χ)) = vecMulVec χ (star χ) := by
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
  by_cases h0 : len χ = 0
  · have h1 : ∀ i, χ i = 0 := by
      rw [len_eq_norm, norm_eq_zero] at h0
      exact fun i => congrFun (congrArg ofLp h0) i
    simp [h1]
  · have : (len χ : ℂ) ≠ 0 := by exact_mod_cast h0
    push_cast; field_simp

lemma exp_quiet (G : Matrix ι ι ℂ) (ψ : ι → ℂ) [Nonempty ι] (t : ℝ) :
    exp (t • Monitor.flow G []) (vecMulVec ψ (star ψ)) = vecMulVec (quiet G ψ t) (star (quiet G ψ t)) := by
  have e : t • Monitor.flow G [] = Monitor.flow ((t : ℂ) • G) [] := by
    ext1 ρ
    rw [_root_.smul_apply, Monitor.flow_apply, Monitor.flow_apply, ← Complex.coe_smul]
    simp [star_smul]
  rw [e, Monitor.exp_flow_nil, Monitor.sandwich_apply, mul_vecMulVec, vecMulVec_mul, quiet, star_mulVec]; rfl

/-- The runs are the terms of the sum over the clicks. -/
theorem runs_eq [Nonempty ι] (G : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (N : ℕ) (t : ℝ) (ψ : ι → ℂ) :
    runs G J N t ψ = dyson (Monitor.flow G []) (Monitor.flow 0 J) N t (vecMulVec ψ (star ψ)) := by
  induction N generalizing t ψ with
  | zero => rw [runs, dyson, exp_quiet]
  | succ N ih =>
    have hc : Continuous fun s : ℝ => dyson (Monitor.flow G []) (Monitor.flow 0 J) N (t - s) * Monitor.flow 0 J * exp (s • Monitor.flow G []) :=
      (((dyson_cont _ _ N).comp (continuous_const.sub continuous_id)).mul continuous_const).mul (exp_cont _)
    rw [runs, dyson, _root_.add_apply, exp_quiet]
    congr 1
    rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _)]
    congr 1
    funext s
    rw [mul_apply_eq_comp, mul_apply_eq_comp, exp_quiet, Monitor.flow_apply]
    simp only [zero_mul, star_zero, mul_zero, add_zero, zero_add]
    rw [map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
    rw [ih, ← map_smul, whole_again, Function.comp_apply, mul_vecMulVec, vecMulVec_mul, star_mulVec]; rfl

include h in
/-- **The mean over the runs is the master equation**: with up to `N` clicks it is `e^{t𝓛}|ψ⟩⟨ψ|` but for `M (bt)^(N+1)/(N+1)!`, which goes to 0. So nothing is
missing from the way the code draws its times and jumps. -/
theorem runs_mean [Nonempty ι] (ψ : ι → ℂ) : ∃ M b : ℝ, ∀ (N : ℕ) (t : ℝ), 0 ≤ t →
    ‖exp ((t : ℂ) • gen H J hbar) (vecMulVec ψ (star ψ)) - runs (genG H J hbar) J N t ψ‖ ≤ M * (b * t) ^ (N + 1) / (Nat.factorial (N + 1)) * ‖vecMulVec ψ (star ψ)‖ := by
  obtain ⟨M, hM⟩ := Steady.bounded h J hbar
  set A := Monitor.flow (genG H J hbar) [] with hA
  set B := Monitor.flow (0 : Matrix ι ι ℂ) J with hB
  have e : gen H J hbar = A + B := by
    ext1 ρ
    rw [_root_.add_apply, gen_apply, hA, hB, Monitor.flow_apply, Monitor.flow_apply]
    simp [star_eq_conjTranspose]
  have real : ∀ (t : ℝ) (X : Monitor.Super (Matrix ι ι ℂ)), (t : ℂ) • X = t • X := fun t X => by
    ext1 ρ; rw [_root_.smul_apply, _root_.smul_apply, Complex.coe_smul]
  refine ⟨M, ‖B‖, fun N t ht => ?_⟩
  have short : ∀ s : ℝ, 0 ≤ s → ‖exp (s • A)‖ ≤ 1 := by
    intro s hs
    have e1 : s • A = Monitor.flow ((s : ℂ) • genG H J hbar) [] := by
      rw [← real, hA]; ext1 ρ
      rw [_root_.smul_apply, Monitor.flow_apply, Monitor.flow_apply]
      simp [star_smul]
    have e2 : ‖exp ((s : ℂ) • genG H J hbar)‖ ≤ 1 := by
      rw [← l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      have h1 := norm_antitone h J hbar (ofLp x) hs
      simp only [quiet, Complex.ofReal_zero, zero_smul, exp_zero, one_mulVec] at h1
      have h2 := (sq_le_sq₀ (Series.len_nonneg _) (Series.len_nonneg _)).1 h1
      rw [len_eq_norm, len_eq_norm] at h2
      rw [one_mul]; exact h2
    rw [e1, Monitor.exp_flow_nil]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X => ?_
    rw [Monitor.sandwich_apply, one_mul]
    exact Strang.norm_between e2 (by rw [norm_star]; exact e2) X
  have main := dyson_error A B short (fun s hs => by rw [← real, ← e]; exact hM s hs) le_rfl N ht
  rw [runs_eq, e, real, ← _root_.sub_apply]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right main (norm_nonneg _))

end Run

/-! ### When it clicks -/

/-- One turn of the search for the time of the click. `there s` is the chance that none has come by the share `s` of the step, and `least` the number that was
drawn. -/
noncomputable def halve (there : ℝ → ℝ) (least : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := if least < there ((p.1 + p.2) / 2) then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2)

/-- **The click is found**: the chance is above `least` at the one end and not at the other after every turn, and they are `2⁻ᵏ` apart. The click comes at the
first time `z` with a chance of `least`, and what the code takes, the upper end, is at most `2⁻ᵏ` after it. The code goes on until no number lies between, so
`k` is 52 or more. -/
theorem click_found {there : ℝ → ℝ} {least : ℝ} (hf : Antitone there) (hc : Continuous there) (h0 : least < there 0) (h1 : there 1 ≤ least) :
    ∃ z, there z = least ∧ (∀ s < z, least < there s) ∧ ∀ k, let p := (halve there least)^[k] (0, 1)
      least < there p.1 ∧ there p.2 ≤ least ∧ z ≤ p.2 ∧ p.2 - z ≤ (1 / 2) ^ k := by
  have S : BddBelow {s | 0 ≤ s ∧ there s ≤ least} := ⟨0, fun _ hs => hs.1⟩
  have Sc : IsClosed {s | 0 ≤ s ∧ there s ≤ least} := isClosed_Ici.inter (isClosed_le hc continuous_const)
  have Sn : {s | 0 ≤ s ∧ there s ≤ least}.Nonempty := ⟨1, zero_le_one, h1⟩
  set z := sInf {s | 0 ≤ s ∧ there s ≤ least} with hz
  have hz1 := Sc.csInf_mem Sn S
  have below : ∀ s < z, least < there s := by
    intro s hs
    by_contra hle
    rcases le_or_gt 0 s with h2 | h2
    · exact absurd (csInf_le S ⟨h2, not_lt.1 hle⟩) (not_le.2 hs)
    · exact hle (h0.trans_le (hf h2.le))
  have hz2 : there z = least := by
    refine le_antisymm hz1.2 ?_
    have : z ∈ closure (Iio z) := by rw [closure_Iio]; exact self_mem_Iic
    exact ContinuousWithinAt.closure_le (f := fun _ => least) this continuousWithinAt_const hc.continuousWithinAt fun s hs => (below s hs).le
  refine ⟨z, hz2, below, fun k => ?_⟩
  suffices H : let p := (halve there least)^[k] (0, 1); least < there p.1 ∧ there p.2 ≤ least ∧ p.2 - p.1 = (1 / 2) ^ k ∧ 0 ≤ p.1 by
    obtain ⟨a, b, c, d⟩ := H
    have h3 : ((halve there least)^[k] (0, 1)).1 ≤ z := by
      by_contra hlt
      exact absurd (hf (not_le.1 hlt).le) (not_le.2 (by rw [hz2]; exact a))
    have h4 : z ≤ ((halve there least)^[k] (0, 1)).2 := by
      by_contra hlt
      exact absurd (below _ (not_le.1 hlt)) (not_lt.2 b)
    exact ⟨a, b, h4, by linarith⟩
  induction k with
  | zero => simp [h0, h1]
  | succ k ih =>
    obtain ⟨a, b, c, d⟩ := ih
    rw [Function.iterate_succ_apply']
    set p := (halve there least)^[k] (0, 1)
    have hp : 0 < p.2 - p.1 := by rw [c]; positivity
    simp only [halve]
    split_ifs with hm
    · exact ⟨hm, b, by rw [pow_succ, ← c]; ring, by change 0 ≤ (p.1 + p.2) / 2; linarith⟩
    · exact ⟨a, not_lt.1 hm, by rw [pow_succ, ← c]; ring, d⟩

/-- The time of the click for the number `u`: the first at which the chance that none has come is `u` or less. -/
noncomputable def clickTime (f : ℝ → ℝ) (u : ℝ) : ℝ := sInf {s | f s ≤ u}

/-- **What the drawn numbers make of the times**: over the numbers `u` that give a click before `t`, which are those from `f(t)` up to `f(0) = 1`, the mean of
anything that depends on the time of the click is its integral over the times with the rate `-f'`. That is the rate of `norm_falls`. A number below `f(t)` gives
no click, and those have the length `f(t)`. -/
theorem mean_click {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f f' : ℝ → ℝ} (hd : ∀ s, HasDerivAt f (f' s) s) (hc' : Continuous f') (hf : Antitone f)
    {t : ℝ} (F : ℝ → V) : ∫ u in Ico (f t) (f 0), F (clickTime f u) = ∫ s in Ioo 0 t, (-f' s) • F s := by
  rcases le_total t 0 with ht | ht
  · rw [Ico_eq_empty (not_lt.2 (hf ht)), Ioo_eq_empty (not_lt.2 ht)]; simp
  have hc : Continuous f := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have neg : ∀ s, f' s ≤ 0 := fun s => (hd s).deriv ▸ hf.deriv_nonpos
  set S := {s ∈ Ioo 0 t | f' s < 0} with hS
  have mS : MeasurableSet S := measurableSet_Ioo.inter (measurableSet_lt hc'.measurable measurable_const)
  -- where the chance falls, no two times have the same
  have strict : ∀ s ∈ S, ∀ r < s, f s < f r := by
    intro s hs r hr
    refine lt_of_le_of_ne (hf hr.le) fun e => ?_
    have flat : ∀ x ∈ Icc r s, f x = f s := fun x hx => le_antisymm (e ▸ hf hx.1) (hf hx.2)
    have h1 : HasDerivWithinAt f 0 (Iic s) s := by
      have : HasDerivWithinAt (fun _ => f s) 0 (Iic s) s := hasDerivWithinAt_const _ _ _
      refine this.congr_of_eventuallyEq ?_ rfl
      filter_upwards [Ioc_mem_nhdsLE hr] with x hx using flat x ⟨hx.1.le, hx.2⟩
    have h2 := (uniqueDiffWithinAt_Iic s).eq_deriv _ h1 (hd s).hasDerivWithinAt
    exact absurd hs.2 (by rw [← h2]; exact lt_irrefl _)
  have inj : InjOn f S := by
    intro a ha b hb e
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd e (strict b hb a h1).ne'
    · exact h1
    · exact absurd e (strict a ha b h1).ne
  have back : ∀ s ∈ S, clickTime f (f s) = s := by
    intro s hs
    refine le_antisymm (csInf_le ⟨s, fun r hr => ?_⟩ (show f s ≤ f s from le_rfl)) (le_csInf ⟨s, show f s ≤ f s from le_rfl⟩ fun r hr => ?_) <;>
    · by_contra hlt
      exact absurd (strict s hs r (not_le.1 hlt)) (not_lt.2 hr)
  have right : ∫ s in Ioo 0 t, (-f' s) • F s = ∫ s in S, |f' s| • F (clickTime f (f s)) := by
    have e1 : ∫ s in S, |f' s| • F (clickTime f (f s)) = ∫ s in S, (-f' s) • F s :=
      setIntegral_congr_fun mS fun s hs => by simp only [back s hs, abs_of_neg hs.2]
    rw [e1]
    have sub : S ⊆ Ioo 0 t := fun s hs => hs.1
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo sub fun s hs => ?_
    have : f' s = 0 := le_antisymm (neg s) (not_lt.1 fun h1 => hs.2 ⟨hs.1, h1⟩)
    rw [this, neg_zero, zero_smul]
  rw [right, ← integral_image_eq_integral_abs_deriv_smul mS (fun s _ => (hd s).hasDerivWithinAt) inj fun u => F (clickTime f u)]
  -- all numbers but none that matter are reached there
  refine setIntegral_congr_set ?_
  have null : volume (f '' (Ioo 0 t \ S)) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fun s => ContinuousLinearMap.toSpanSingleton ℝ (f' s)) (fun s _ => (hd s).hasDerivWithinAt.hasFDerivWithinAt) ?_
    intro s hs
    have : f' s = 0 := le_antisymm (neg s) (not_lt.1 fun h1 => hs.2 ⟨hs.1, h1⟩)
    simp [this, ContinuousLinearMap.det]
  refine (ae_subset.2 ?_).antisymm (ae_subset.2 ?_)
  · refine measure_mono_null (t := {f t} ∪ f '' (Ioo 0 t \ S)) ?_ (measure_union_null (by simp) null)
    rintro u ⟨hu, hn⟩
    rcases hu.1.eq_or_lt with h1 | h1
    · exact Or.inl h1.symm
    · obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo' ht hc.continuousOn ⟨h1, hu.2⟩
      exact Or.inr ⟨s, ⟨hs, fun h2 => hn ⟨s, h2, rfl⟩⟩, rfl⟩
  · refine measure_mono_null (t := {f 0}) ?_ (by simp)
    rintro _ ⟨⟨s, hs, rfl⟩, hn⟩
    rw [mem_singleton_iff]
    by_contra hne
    exact hn ⟨hf hs.1.2.le, lt_of_le_of_ne (hf hs.1.1.le) hne⟩

/-! ### Which jump it is -/

/-- The chances of the first `k` jumps together, `cumsum`. -/
noncomputable def cum (w : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, w i

/-- `searchsorted(sums, x, side="right")`: how many of the `m` sums are not above `x`. -/
noncomputable def which (w : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℕ := ((Finset.range m).filter fun i => cum w (i + 1) ≤ x).card

/-- It is the first jump whose share, added to those before it, passes the number. -/
theorem which_eq {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {m j : ℕ} (hj : j < m) {x : ℝ} (hx : 0 ≤ x) : which w m x = j ↔ cum w j ≤ x ∧ x < cum w (j + 1) := by
  have mono : Monotone (cum w) := monotone_nat_of_le_succ fun k => by rw [cum, cum, Finset.sum_range_succ]; linarith [hw k]
  constructor
  · intro e
    constructor
    · by_contra hlt
      rw [not_le] at hlt
      rcases j with _ | j
      · simp [cum] at hlt; linarith
      · have : (Finset.range m).filter (fun i => cum w (i + 1) ≤ x) ⊆ Finset.range j := fun i hi => by
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]
          by_contra hij
          exact absurd (mono (show j + 1 ≤ i + 1 by omega)) (not_le.2 (hi.2.trans_lt hlt))
        have := Finset.card_le_card this
        rw [Finset.card_range] at this
        rw [which] at e; omega
    · by_contra hle
      rw [not_lt] at hle
      have : Finset.range (j + 1) ⊆ (Finset.range m).filter fun i => cum w (i + 1) ≤ x := fun i hi => by
        rw [Finset.mem_range] at hi
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, (mono (show i + 1 ≤ j + 1 by omega)).trans hle⟩
      have := Finset.card_le_card this
      rw [Finset.card_range] at this
      rw [which] at e; omega
  · rintro ⟨h1, h2⟩
    have : (Finset.range m).filter (fun i => cum w (i + 1) ≤ x) = Finset.range j := by
      ext i
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      constructor
      · rintro ⟨-, h3⟩
        by_contra hij
        exact absurd (mono (show j + 1 ≤ i + 1 by omega)) (not_le.2 (h3.trans_lt h2))
      · intro hij
        exact ⟨by omega, (mono (show i + 1 ≤ j by omega)).trans h1⟩
    rw [which, this, Finset.card_range]

/-- **Each jump comes with its share**: over the numbers `v` from 0 up to 1 that `random` may give, jump `j` is taken on a length of `w_j/Σw`. -/
theorem which_share {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) {m j : ℕ} (hj : j < m) (hS : 0 < cum w m) :
    volume {v : ℝ | v ∈ Ico (0 : ℝ) 1 ∧ which w m (v * cum w m) = j} = ENNReal.ofReal (w j / cum w m) := by
  have mono : Monotone (cum w) := monotone_nat_of_le_succ fun k => by rw [cum, cum, Finset.sum_range_succ]; linarith [hw k]
  have h0 : 0 ≤ cum w j := Finset.sum_nonneg fun i _ => hw i
  have e : {v : ℝ | v ∈ Ico (0 : ℝ) 1 ∧ which w m (v * cum w m) = j} = Ico (cum w j / cum w m) (cum w (j + 1) / cum w m) := by
    ext v
    simp only [mem_ofPred_eq, mem_Ico, div_le_iff₀ hS, lt_div_iff₀ hS]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact (which_eq hw hj (by positivity)).1 h2
    · rintro ⟨h1, h2⟩
      have hv : 0 ≤ v := by by_contra hv; nlinarith [not_le.1 hv]
      have hv1 : v < 1 := by
        by_contra h3
        nlinarith [not_lt.1 h3, mono (show j + 1 ≤ m by omega)]
      exact ⟨⟨hv, hv1⟩, (which_eq hw hj (by positivity)).2 ⟨h1, h2⟩⟩
  rw [e, Real.volume_Ico, ← sub_div]
  congr 2
  rw [cum, cum, Finset.sum_range_succ]; ring

end QMKitChecks.Runs
