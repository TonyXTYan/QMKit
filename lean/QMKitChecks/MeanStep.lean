/-
How far one step of QMKit's `lindblad.monitor` is, on average over the record, from the master equation.
-/
import QMKitChecks.Monitor
import QMKitChecks.Strang
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The mean of a watched step

A detector that nobody reads must leave the master equation, `ρ(t) = e^{t𝓛}ρ(0)`. So the states of a step, each with the chance of its record, have to add up to that.

* `gauss_exp` : the mean of `e^{wB}` over a normal number `w` of the variance `v` is `e^{vB²/2}`, for any bounded operator `B`.
* `mean_raw` : so the mean of a step is a Strang step with the two parts `D = 𝓛 - ½𝓑²` and `½𝓑²` of `𝓛`.
* `mean_step_error` : which is `e^{dt𝓛}` to within `dt³ e^{dt(‖D‖ + ‖½𝓑²‖)} (‖[D,[D,½𝓑²]]‖/24 + ‖[½𝓑²,[D,½𝓑²]]‖/12)`.
* `mean_step` : the same said with chances. A record `y` comes with the chance that the step itself gives it, which is the trace of what it makes of the state times
  the normal law of `w = y dt`, and the state after it is `step`.

This is for one jump that is watched, whatever share of it is seen, beside any number that are not. The code draws its record from a normal law whose mean and spread
agree with those chances up to a power of `dt`. How much that adds is found in `tests/symbolic/monitor.py`, and not bounded here.
-/

namespace QMKitChecks.Monitor

open NormedSpace MeasureTheory Filter Topology
open scoped Nat

/-! ### Means over a normal number -/

/-- The normal law of the variance `v`. -/
noncomputable def gauss (v w : ℝ) : ℝ := (√(2 * Real.pi * v))⁻¹ * Real.exp (-(1 / (2 * v)) * w ^ 2)

section moments
variable {v : ℝ} (hv : 0 < v)
include hv

lemma gauss_pos (w : ℝ) : 0 < gauss v w := by rw [gauss]; positivity

/-- `w^n` and more, `e^{b|w|}`, have a mean. -/
lemma gauss_exp_abs (b : ℝ) : Integrable fun w : ℝ => gauss v w * Real.exp (|w| * b) := by
  have h : Integrable fun w : ℝ => (√(2 * Real.pi * v))⁻¹ * Real.exp (v * b ^ 2) * Real.exp (-(1 / (4 * v)) * w ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine h.mono' (by unfold gauss; fun_prop) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (gauss_pos hv w) (Real.exp_pos _)), gauss]
  have h1 := sq_nonneg (|w| / (2 * √v) - √v * b)
  have h2 : (√v) ^ 2 = v := Real.sq_sqrt hv.le
  have h3 : √v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have h4 : (|w| / (2 * √v) - √v * b) ^ 2 = w ^ 2 / (4 * v) - |w| * b + v * b ^ 2 := by
    rw [sub_sq, div_pow, sq_abs, mul_pow, mul_pow, h2]
    field_simp; ring
  rw [h4] at h1
  have h5 : -(1 / (2 * v)) * w ^ 2 = -(1 / (4 * v)) * w ^ 2 - w ^ 2 / (4 * v) := by field_simp; ring
  calc _ = (√(2 * Real.pi * v))⁻¹ * Real.exp (-(1 / (2 * v)) * w ^ 2 + |w| * b) := by rw [mul_assoc, ← Real.exp_add]
    _ ≤ (√(2 * Real.pi * v))⁻¹ * Real.exp (v * b ^ 2 + -(1 / (4 * v)) * w ^ 2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

lemma gauss_pow_integrable (n : ℕ) : Integrable fun w : ℝ => gauss v w * w ^ n := by
  refine ((gauss_exp_abs hv 1).const_mul (n ! : ℝ)).mono' (by unfold gauss; fun_prop) (Eventually.of_forall fun w => ?_)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (gauss_pos hv w), mul_one]
  have h1 := Real.pow_div_factorial_le_exp (|w|) (abs_nonneg w) n
  rw [div_le_iff₀ (by positivity)] at h1
  have := mul_le_mul_of_nonneg_left h1 (gauss_pos hv w).le
  linarith

/-- The mean of `w^n`. -/
noncomputable def moment (v : ℝ) (n : ℕ) : ℝ := ∫ w, gauss v w * w ^ n

lemma moment_zero : moment v 0 = 1 := by
  simp only [moment, pow_zero, mul_one, gauss]
  rw [integral_const_mul, integral_gaussian, show Real.pi / (1 / (2 * v)) = 2 * Real.pi * v by field_simp]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne'

omit hv in
lemma moment_odd (n : ℕ) : moment v (2 * n + 1) = 0 := by
  have h : ∫ w, gauss v (-w) * (-w) ^ (2 * n + 1) = moment v (2 * n + 1) := integral_neg_eq_self (fun w => gauss v w * w ^ (2 * n + 1)) volume
  have e : ∀ w : ℝ, gauss v (-w) * (-w) ^ (2 * n + 1) = -(gauss v w * w ^ (2 * n + 1)) := fun w => by
    rw [gauss, neg_sq, ← gauss, Odd.neg_pow ⟨n, rfl⟩]; ring
  simp only [e] at h
  rw [integral_neg] at h
  change -moment v _ = _ at h
  linarith

/-- By parts. -/
lemma moment_next (n : ℕ) : moment v (n + 2) = (n + 1) * v * moment v n := by
  have hd : ∀ w : ℝ, HasDerivAt (fun w => gauss v w * w ^ (n + 1)) ((n + 1) * (gauss v w * w ^ n) - 1 / v * (gauss v w * w ^ (n + 2))) w := fun w => by
    have h1 := (((hasDerivAt_pow 2 w).const_mul (-(1 / (2 * v)))).exp.const_mul (√(2 * Real.pi * v))⁻¹).mul (hasDerivAt_pow (n + 1) w)
    refine h1.congr_deriv ?_
    simp only [gauss, Nat.add_sub_cancel]
    push_cast; field_simp; ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hd
    (((gauss_pow_integrable hv n).const_mul _).sub ((gauss_pow_integrable hv (n + 2)).const_mul _)) (gauss_pow_integrable hv (n + 1))
  rw [integral_sub ((gauss_pow_integrable hv n).const_mul _) ((gauss_pow_integrable hv (n + 2)).const_mul _), integral_const_mul, integral_const_mul] at h0
  change (n + 1 : ℝ) * moment v n - 1 / v * moment v (n + 2) = 0 at h0
  field_simp at h0
  linarith

lemma moment_even (n : ℕ) : moment v (2 * n) / ((2 * n) ! : ℝ) = (v / 2) ^ n / (n ! : ℝ) := by
  induction n with
  | zero => simp [moment_zero hv]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, moment_next hv, Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.factorial_succ n, pow_succ]
    have h1 : ((2 * n) ! : ℝ) ≠ 0 := by positivity
    have h2 : (n ! : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff h1 h2] at ih
    push_cast
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ((2 * n + 1) * v * (n + 1)) * ih

variable {𝔄 : Type*} [NormedRing 𝔄] [NormOneClass 𝔄] [NormedAlgebra ℝ 𝔄] [CompleteSpace 𝔄]

lemma gauss_exp_sum (B : 𝔄) : HasSum (fun n : ℕ => (moment v n / (n ! : ℝ)) • B ^ n) (∫ w, gauss v w • exp (w • B)) := by
  have term : ∀ (n : ℕ) (w : ℝ), gauss v w • ((n ! : ℝ)⁻¹ • (w • B) ^ n) = (gauss v w * w ^ n) • ((n ! : ℝ)⁻¹ • B ^ n) := fun n w => by
    rw [smul_pow, smul_smul, smul_smul, smul_smul]; congr 1; ring
  have bnd : ∀ (n : ℕ) (w : ℝ), ‖gauss v w • ((n ! : ℝ)⁻¹ • (w • B) ^ n)‖ ≤ gauss v w * ((|w| * ‖B‖) ^ n / (n ! : ℝ)) := fun n w => by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (gauss_pos hv w), Real.norm_eq_abs, abs_of_nonneg (by positivity), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (gauss_pos hv w).le
    refine (norm_pow_le _ n).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have real : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (n ! : ℝ)) (Real.exp x) := fun x => by
    rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp x
  have h := hasSum_integral_of_dominated_convergence (μ := volume) (F := fun (n : ℕ) w => gauss v w • ((n ! : ℝ)⁻¹ • (w • B) ^ n)) (f := fun w => gauss v w • exp (w • B))
    (fun n w => gauss v w * ((|w| * ‖B‖) ^ n / (n ! : ℝ)))
    (fun n => by simp only [term]; exact (Continuous.smul (by unfold gauss; fun_prop) continuous_const).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun w => bnd n w)
    (Eventually.of_forall fun w => ((real _).summable.mul_left _))
    (by simp only [tsum_mul_left, (real _).tsum_eq]; exact gauss_exp_abs hv ‖B‖)
    (Eventually.of_forall fun w => (exp_series_hasSum_exp' (𝕂 := ℝ) (w • B)).const_smul (gauss v w))
  have e : (fun n : ℕ => ∫ w, gauss v w • ((n ! : ℝ)⁻¹ • (w • B) ^ n)) = fun n : ℕ => (moment v n / (n ! : ℝ)) • B ^ n := by
    funext n
    simp only [term]
    rw [integral_smul_const, smul_smul]; rfl
  rwa [e] at h

/-- **The mean of `e^{wB}`** over a normal number `w` of the variance `v` is `e^{vB²/2}`. -/
theorem gauss_exp (B : 𝔄) : ∫ w, gauss v w • exp (w • B) = exp ((v / 2) • (B * B)) := by
  have h1 := gauss_exp_sum hv B
  have h2 := exp_series_hasSum_exp' (𝕂 := ℝ) ((v / 2) • (B * B))
  have h3 : HasSum (fun n : ℕ => (moment v (2 * n) / ((2 * n) ! : ℝ)) • B ^ (2 * n)) (exp ((v / 2) • (B * B))) := by
    have e : (fun n : ℕ => (moment v (2 * n) / ((2 * n) ! : ℝ)) • B ^ (2 * n)) = fun n : ℕ => (n ! : ℝ)⁻¹ • ((v / 2) • (B * B)) ^ n := by
      funext n
      rw [moment_even hv, smul_pow, smul_smul, pow_mul, pow_two, div_eq_inv_mul]
    rwa [e]
  have h4 : HasSum (fun n : ℕ => (moment v (2 * n + 1) / ((2 * n + 1) ! : ℝ)) • B ^ (2 * n + 1)) 0 := by
    have : (fun n : ℕ => (moment v (2 * n + 1) / ((2 * n + 1) ! : ℝ)) • B ^ (2 * n + 1)) = fun _ => 0 := by
      funext n; rw [moment_odd, zero_div, zero_smul]
    rw [this]; exact hasSum_zero
  have h5 := HasSum.even_add_odd (f := fun n : ℕ => (moment v n / (n ! : ℝ)) • B ^ n) h3 h4
  rw [add_zero] at h5
  exact h1.unique h5

lemma gauss_exp_integrable (B : 𝔄) : Integrable fun w : ℝ => gauss v w • exp (w • B) := by
  let _ : NormedAlgebra ℚ 𝔄 := NormedAlgebra.restrictScalars ℚ ℝ 𝔄
  refine (gauss_exp_abs hv ‖B‖).mono' ?_ (Eventually.of_forall fun w => ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.smul (by unfold gauss; fun_prop) ?_)
    exact exp_continuous.comp (continuous_id.smul continuous_const)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (gauss_pos hv w)]
    refine mul_le_mul_of_nonneg_left ((Strang.norm_exp_le _).trans (le_of_eq ?_)) (gauss_pos hv w).le
    rw [norm_smul, Real.norm_eq_abs]

end moments

/-! ### The step -/

section Flow

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [StarRing 𝔸] [StarModule ℂ 𝔸] [CompleteSpace 𝔸] [Nontrivial 𝔸]

/-- The jumps of a step in which the one that is watched gives `w = y dt`. -/
noncomputable def told (rest : List (Look 𝔸)) (l : Look 𝔸) (dt w : ℝ) : List (Look 𝔸) := rest ++ [{ l with record := w / dt }]

variable {rest : List (Look 𝔸)} {l : Look 𝔸} {dt : ℝ}

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] [StarModule ℂ 𝔸] in
/-- Nothing but the kick depends on the record. -/
lemma told_same (K₀ : 𝔸) (w : ℝ) : flow (gen K₀ (told rest l dt w)) ((told rest l dt w).map Look.missed) = flow (gen K₀ (rest ++ [l])) ((rest ++ [l]).map Look.missed) := by
  simp only [told, gen, List.map_append, List.map_cons, List.map_nil]; rfl

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] [StarRing 𝔸] [StarModule ℂ 𝔸] in
lemma unseen_K {u : Look 𝔸} (hu : u.seen = 0) : u.K = 0 := by rw [Look.K, hu]; simp

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] [StarModule ℂ 𝔸] in
lemma flow_zero : flow (0 : 𝔸) [] = 0 := by ext1 ρ; simp [flow_apply]

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] in
lemma flow_real (t : ℝ) (K : 𝔸) : flow ((t : ℂ) • K) [] = t • flow K [] := by
  ext1 ρ
  simp only [flow_apply, List.map_nil, List.sum_nil, add_zero, star_smul, smul_mul_assoc, mul_smul_comm, smul_apply, smul_add,
    Complex.coe_smul, star_trivial]

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] in
/-- What a step does, with the kick by itself. -/
lemma raw_told (h0 : ∀ u ∈ rest, u.seen = 0) (K₀ : 𝔸) (hdt : dt ≠ 0) (w : ℝ) (ρ : 𝔸) :
    let H := exp ((dt / 2) • flow (gen K₀ (rest ++ [l])) ((rest ++ [l]).map Look.missed))
    raw K₀ (told rest l dt w) dt ρ = (H * exp (w • flow l.K []) * H) ρ := by
  intro H
  have hh : half K₀ (told rest l dt w) dt = H := by
    rw [half, told_same]
    congr 1
  have still : ∀ (Y : List 𝔸) (σ : 𝔸), (∀ y ∈ Y, y = 0) → Y.foldl (fun ρ Y => exp (flow Y []) ρ) σ = σ := by
    intro Y
    induction Y with
    | nil => intro σ _; rfl
    | cons y Y ih =>
      intro σ hy
      rw [List.foldl_cons, hy y List.mem_cons_self, flow_zero, exp_zero]
      exact ih _ fun y hy' => hy y (List.mem_cons_of_mem _ hy')
  have hk : kicks (told rest l dt w) dt = rest.map (fun _ => (0 : 𝔸)) ++ [(w : ℂ) • l.K] := by
    simp only [kicks, told, List.map_append, List.map_cons, List.map_nil]
    congr 1
    · refine List.map_congr_left fun u hu => ?_
      rw [unseen_K (h0 u hu), smul_zero]
    · rw [div_mul_cancel₀ _ hdt]; rfl
  have hz : ∀ y ∈ (rest.map fun _ => (0 : 𝔸)).map fun K => (1 / 2 : ℂ) • K, y = 0 := by
    intro y hy
    simp only [List.map_map, List.mem_map, Function.comp_apply, smul_zero] at hy
    obtain ⟨_, _, rfl⟩ := hy; rfl
  rw [raw, hh, hk, thereAndBack, List.dropLast_concat, List.getLast?_concat, Option.toList_some, List.foldl_append, List.foldl_append,
    still _ _ hz, still _ _ fun y hy => hz y (List.mem_reverse.mp hy), List.foldl_cons, List.foldl_nil, flow_real]
  rfl

/-- **The mean of a step** is a Strang step with the two parts of the master equation, `D = 𝓛 - ½𝓑²` and `½𝓑²`. -/
theorem mean_raw (h0 : ∀ u ∈ rest, u.seen = 0) (K₀ : 𝔸) (hdt : 0 < dt) (ρ : 𝔸) :
    ∫ w, gauss dt w • raw K₀ (told rest l dt w) dt ρ
      = Strang.strang (flow (gen K₀ (rest ++ [l])) ((rest ++ [l]).map Look.missed)) ((1 / 2 : ℝ) • (flow l.K [] * flow l.K [])) dt ρ := by
  set H := exp ((dt / 2) • flow (gen K₀ (rest ++ [l])) ((rest ++ [l]).map Look.missed)) with hH
  let T : Super 𝔸 →L[ℂ] 𝔸 := H.comp (ContinuousLinearMap.apply ℂ 𝔸 (H ρ))
  have hT : ∀ X : Super 𝔸, T X = (H * X * H) ρ := fun X => rfl
  have e : ∀ w : ℝ, gauss dt w • raw K₀ (told rest l dt w) dt ρ = T (gauss dt w • exp (w • flow l.K [])) := fun w => by
    rw [raw_told h0 K₀ hdt.ne' w ρ, ← hT]
    exact ((T.restrictScalars ℝ).map_smul (gauss dt w) _).symm
  simp only [e]
  rw [T.integral_comp_comm (gauss_exp_integrable hdt _), gauss_exp hdt, hT, Strang.strang, smul_smul, show dt * (1 / 2) = dt / 2 by ring]

omit [CompleteSpace 𝔸] [Nontrivial 𝔸] in
/-- The two parts add up to the master equation. -/
lemma parts_add (h0 : ∀ u ∈ rest, u.seen = 0) (K₀ : 𝔸) :
    flow (gen K₀ (rest ++ [l])) ((rest ++ [l]).map Look.missed) + (1 / 2 : ℝ) • (flow l.K [] * flow l.K []) = lindblad K₀ (rest ++ [l]) := by
  have hz : (rest.map fun l : Look 𝔸 => flow l.K [] * flow l.K []).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    rw [unseen_K (h0 u hu), flow_zero, mul_zero]
  rw [← split_eq, List.map_append, List.sum_append, hz, zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hs : (1 / 2 : ℝ) • (flow l.K [] * flow l.K []) = (1 / 2 : ℂ) • (flow l.K [] * flow l.K []) := by
    ext1 σ
    rw [smul_apply, smul_apply, ← Complex.coe_smul]; push_cast; rfl
  rw [hs, sub_add_cancel]

/-- **How far the mean of a step is from the master equation**, with a constant. -/
theorem mean_step_error (h0 : ∀ u ∈ rest, u.seen = 0) (K₀ : 𝔸) (hdt : 0 < dt) (ρ : 𝔸) :
    let D := flow (gen K₀ (rest ++ [l])) ((rest ++ [l]).map Look.missed)
    let B := (1 / 2 : ℝ) • (flow l.K [] * flow l.K [])
    ‖(∫ w, gauss dt w • raw K₀ (told rest l dt w) dt ρ) - exp (dt • lindblad K₀ (rest ++ [l])) ρ‖
      ≤ Real.exp (dt * (‖D‖ + ‖B‖)) * (dt ^ 3 * (‖D * (D * B - B * D) - (D * B - B * D) * D‖ / 24 + ‖B * (D * B - B * D) - (D * B - B * D) * B‖ / 12)) * ‖ρ‖ := by
  intro D B
  let _ : NormedAlgebra ℚ (Super 𝔸) := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [mean_raw h0 K₀ hdt ρ, ← parts_add h0 K₀]
  have h := Strang.strang_error_any D B hdt.le
  refine ((Strang.strang D B dt - exp (dt • (D + B))).le_opNorm ρ).trans ?_
  exact mul_le_mul_of_nonneg_right h (norm_nonneg ρ)

end Flow

section Matrices

open Matrix
open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

noncomputable local instance : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
noncomputable local instance : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
local instance : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.completeSpace ℂ _

/-- The chance of the record `w = y dt`, as the step itself gives it. -/
noncomputable def chance (K₀ : Matrix n n ℂ) (rest : List (Look (Matrix n n ℂ))) (l : Look (Matrix n n ℂ)) (dt : ℝ) (ρ : Matrix n n ℂ) (w : ℝ) : ℝ :=
  gauss dt w * (raw K₀ (told rest l dt w) dt ρ).trace.re

/-- **Every state with the chance of its record**: added up, they are the mean of `mean_step_error`, so the master equation to within `dt³`. -/
theorem mean_step (K₀ : Matrix n n ℂ) (rest : List (Look (Matrix n n ℂ))) (l : Look (Matrix n n ℂ)) {dt : ℝ} (hdt : 0 < dt) {ρ : Matrix n n ℂ} (h : ρ.PosSemidef) (h0 : ρ ≠ 0) :
    (∀ w, 0 < chance K₀ rest l dt ρ w) ∧
      ∫ w, chance K₀ rest l dt ρ w • step K₀ (told rest l dt w) dt ρ = ∫ w, gauss dt w • raw K₀ (told rest l dt w) dt ρ := by
  have ht : ∀ w, 0 < (raw K₀ (told rest l dt w) dt ρ).trace := fun w => (step_state K₀ (told rest l dt w) hdt.le h h0).1
  refine ⟨fun w => mul_pos (gauss_pos hdt w) (Complex.pos_iff.mp (ht w)).1, integral_congr_ae (Eventually.of_forall fun w => ?_)⟩
  have e : (((raw K₀ (told rest l dt w) dt ρ).trace.re : ℝ) : ℂ) = (raw K₀ (told rest l dt w) dt ρ).trace :=
    Complex.ext (by simp) (by simpa using (Complex.pos_iff.mp (ht w)).2)
  simp only [chance, step]
  rw [mul_smul, ← Complex.coe_smul (raw K₀ (told rest l dt w) dt ρ).trace.re, e, smul_smul, mul_inv_cancel₀ (ht w).ne', one_smul]

end Matrices

end QMKitChecks.Monitor
