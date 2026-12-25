/-
The master equation in QMKit's `lindblad.py`: what its generator keeps, and how far `evolve` is from `e^{t𝓛}ρ`.
-/
import QMKitChecks.Monitor
import QMKitChecks.Series
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The master equation

* `trace_gen`, `star_gen` : the generator of the code changes no trace, and gives a Hermitian matrix for a Hermitian one.
* `shift_gen` : the middle that is taken out of `H` makes no difference.
* `exp_state` : `e^{t𝓛}` makes density matrices of density matrices.
* `exp_back_le`, `never_apart` : it drives no two states apart. In the trace norm it lengthens no matrix at all, so an error once made does not grow.
* `norm_genG_le`, `norm_back_le` : the code's `size` is a bound for `G`. Twice `size` is not one for the whole generator, as `_along` says: its norm can be twice that.
* `flowCode_error` : `evolve` between two times is `e^{t𝓛}ρ` to `(1 + 6 · 10⁻¹³n²)^N - 1` of the trace norm of `ρ`, in `N` parts on `n` states.

The trace norm is had without a theory of its own: a state is taken for what it says of all that can be measured, `X ↦ Tr(Xρ)`, and `𝓛` acts on `X` instead.
-/

namespace QMKitChecks.Master

open NormedSpace Filter Topology Matrix
open Monitor (Super sandwich flow flow_apply IsCone)
open scoped Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] matrixReal matrixRat matrixComplete

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### A map seen by what is measured -/

section Dual
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- What a state says of all that can be measured: a number for each `X`. Its norm is the most that it says of an `X` of norm 1. -/
def Told (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] ℂ

noncomputable instance : NormedAddCommGroup (Told E) := inferInstanceAs (NormedAddCommGroup (E →L[ℂ] ℂ))
noncomputable instance : NormedSpace ℂ (Told E) := inferInstanceAs (NormedSpace ℂ (E →L[ℂ] ℂ))
instance : CompleteSpace (Told E) := inferInstanceAs (CompleteSpace (E →L[ℂ] ℂ))

/-- `φ` as a map. -/
def Told.map (φ : Told E) : E →L[ℂ] ℂ := φ

lemma Told.ext {φ ψ : Told E} (h : ∀ X, φ.map X = ψ.map X) : φ = ψ := ContinuousLinearMap.ext h

lemma Told.norm_map (φ : Told E) : ‖φ.map‖ = ‖φ‖ := rfl

/-- To ask for one number, as a map that limits go through. -/
noncomputable def ask (X : E) : Told E →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ X

lemma ask_apply (X : E) (φ : Told E) : ask X φ = φ.map X := rfl

/-- `φ ↦ φ ∘ A`. -/
noncomputable def after (A : E →L[ℂ] E) : Told E →L[ℂ] Told E := ContinuousLinearMap.precomp ℂ A

lemma after_map (A : E →L[ℂ] E) (φ : Told E) (X : E) : (after A φ).map X = φ.map (A X) := rfl

lemma norm_after_le (A : E →L[ℂ] E) : ‖after A‖ ≤ ‖A‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ => by
    rw [mul_comm]; exact ContinuousLinearMap.opNorm_comp_le φ.map A

variable [CompleteSpace E]

lemma exp_after (A : E →L[ℂ] E) (c : ℂ) (φ : Told E) (X : E) : (exp (c • after A) φ).map X = φ.map (exp (c • A) X) := by
  have h1 := (Series.hasSum_term (after A) c φ).mapL (ask X)
  refine h1.unique ?_
  have h2 := (Series.hasSum_term A c X).mapL φ.map
  convert h2 using 1
  funext k
  rw [Series.term_eq, Series.term_eq, map_smul, map_smul]
  congr 1
  clear h1 h2
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ]
    exact ih (A X)

lemma norm_exp_after (A : E →L[ℂ] E) (c : ℂ) (h : ‖exp (c • A)‖ ≤ 1) : ‖exp (c • after A)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => by
    rw [one_mul, ← Told.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun X => ?_
    rw [exp_after]
    exact (φ.map.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ X).trans (mul_le_of_le_one_left (norm_nonneg _) h)) (norm_nonneg _))

omit [CompleteSpace E] in
/-- What carries `D` over to `after A` carries the exponential over. -/
lemma exp_carry {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] (T : V →L[ℂ] Told E) (D : V →L[ℂ] V) (A : E →L[ℂ] E)
    (h : ∀ x, T (D x) = after A (T x)) (c : ℂ) (x : V) : T (exp (c • D) x) = exp (c • after A) (T x) := by
  refine ((Series.hasSum_term D c x).mapL T).unique ?_
  convert Series.hasSum_term (after A) c (T x) using 1
  funext k
  exact Series.term_map (T : V →ₗ[ℂ] Told E) h c x k

omit [CompleteSpace E] in
lemma terms_carry {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (T : V →L[ℂ] Told E) (D : V →L[ℂ] V) (A : E →L[ℂ] E)
    (h : ∀ x, T (D x) = after A (T x)) (c : ℂ) (x : V) (k : ℕ) :
    Series.term (after A : Told E →ₗ[ℂ] _) c (T x) k = T (Series.term (D : V →ₗ[ℂ] _) c x k)
      ∧ Series.total (after A : Told E →ₗ[ℂ] _) c (T x) k = T (Series.total (D : V →ₗ[ℂ] _) c x k) :=
  ⟨(Series.term_map (T : V →ₗ[ℂ] Told E) h c x k).symm, (Series.total_map (T : V →ₗ[ℂ] Told E) h c x k).symm⟩

end Dual

/-! ### The generator -/

/-- `ΣL†L`, the code's `loss`. -/
noncomputable def loss (J : List (Matrix ι ι ℂ)) : Matrix ι ι ℂ := (J.map fun L => Lᴴ * L).sum

/-- The code's `G = -iH/ħ - ½ΣL†L`. -/
noncomputable def genG (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) : Matrix ι ι ℂ := -(Complex.I / hbar) • H - (1 / 2 : ℂ) • loss J

/-- `_Generator` without its shift: `ρ ↦ Gρ + ρG† + ΣLρL†`. -/
noncomputable def gen (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) : Super (Matrix ι ι ℂ) := flow (genG H J hbar) J

lemma gen_apply (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) (ρ : Matrix ι ι ℂ) :
    gen H J hbar ρ = genG H J hbar * ρ + ρ * (genG H J hbar)ᴴ + (J.map fun L => L * ρ * Lᴴ).sum := flow_apply _ _ _

omit [DecidableEq ι] in
lemma star_loss (J : List (Matrix ι ι ℂ)) : (loss J)ᴴ = loss J := by
  induction J with
  | nil => simp [loss]
  | cons L J ih => simp only [loss, List.map_cons, List.sum_cons, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose] at ih ⊢; rw [ih]

omit [DecidableEq ι] in
lemma star_genG {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) :
    (genG H J hbar)ᴴ = (Complex.I / hbar) • H - (1 / 2 : ℂ) • loss J := by
  rw [genG, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, h.eq, star_loss]
  congr 2
  · simp [neg_div]
  · simp

omit [DecidableEq ι] in
/-- What leaves with `G` comes back with the jumps. -/
lemma balance {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) : (genG H J hbar)ᴴ + genG H J hbar + loss J = 0 := by
  rw [star_genG h, genG]; module

/-- **The trace does not change.** -/
theorem trace_gen {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) (ρ : Matrix ι ι ℂ) : (gen H J hbar ρ).trace = 0 := by
  have e : ∀ J : List (Matrix ι ι ℂ), ((J.map fun L => L * ρ * Lᴴ).sum).trace = (loss J * ρ).trace := by
    intro J
    induction J with
    | nil => simp [loss]
    | cons L J ih =>
      simp only [loss, List.map_cons, List.sum_cons, trace_add, add_mul] at ih ⊢
      rw [ih, trace_mul_comm, mul_assoc]
  rw [gen_apply, trace_add, trace_add, e, trace_mul_comm ρ, ← trace_add, ← trace_add, ← add_mul, ← add_mul, add_comm (genG H J hbar), balance h, zero_mul, trace_zero]

/-- **What is Hermitian stays so**, for any `H`. -/
theorem star_gen (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) (ρ : Matrix ι ι ℂ) : (gen H J hbar ρ)ᴴ = gen H J hbar ρᴴ := by
  rw [gen_apply, gen_apply, conjTranspose_add, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, add_comm (ρᴴ * _)]
  refine congrArg (HAdd.hAdd _) ?_
  induction J with
  | nil => simp
  | cons L J ih =>
    simp only [List.map_cons, List.sum_cons, conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose] at ih ⊢
    rw [ih, mul_assoc]

/-- **The middle that the code takes out of `H` changes no density matrix**: the generator is the same without it. -/
theorem shift_gen (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar m : ℝ) : gen (H - (m : ℂ) • 1) J hbar = gen H J hbar := by
  ext1 ρ
  rw [gen_apply, gen_apply]
  refine congrArg (· + _) ?_
  have e : genG (H - (m : ℂ) • 1) J hbar = genG H J hbar + (Complex.I * (m / hbar : ℝ)) • 1 := by
    rw [genG, genG]; push_cast; module
  have e2 : star (Complex.I * ((m / hbar : ℝ) : ℂ)) = -(Complex.I * ((m / hbar : ℝ) : ℂ)) := by simp
  rw [e, conjTranspose_add, conjTranspose_smul, e2, conjTranspose_one, add_mul, mul_add, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  module

/-! ### A density matrix stays one -/

/-- What a map never changes, its exponential does not change either. -/
lemma exp_keeps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (D : E →L[ℂ] E) (f : E →L[ℂ] ℂ) (h : ∀ x, f (D x) = 0) (c : ℂ) (x : E) :
    f (exp (c • D) x) = f x := by
  have h1 := (Series.hasSum_term D c x).mapL f
  refine h1.unique ?_
  have h2 : ∀ k, k ≠ 0 → f (Series.term (D : E →ₗ[ℂ] E) c x k) = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [Series.term, map_smul]
    exact (congrArg _ (h _)).trans (smul_zero _)
  simpa [Series.term] using hasSum_single 0 h2

/-- The trace as a map that limits go through. -/
noncomputable def traceL : Matrix ι ι ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℂ ℂ)

omit [DecidableEq ι] in
lemma traceL_apply (ρ : Matrix ι ι ℂ) : traceL ρ = ρ.trace := rfl

lemma isCone : IsCone {A : Matrix ι ι ℂ | A.PosSemidef} where
  closed := isClosed_setOfPred_posSemidef
  zero := Matrix.PosSemidef.zero
  add ha hb := Matrix.PosSemidef.add ha hb
  smul ht ha := Matrix.PosSemidef.smul ha (by exact_mod_cast ht)
  conj B _ ha := Matrix.PosSemidef.mul_mul_conjTranspose_same ha B

/-- **`e^{t𝓛}` makes density matrices of density matrices**: positive ones of positive ones, for any `t ≥ 0`, with the trace they had. -/
theorem exp_state [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) {t : ℝ} (ht : 0 ≤ t) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) : (exp ((t : ℂ) • gen H J hbar) ρ).PosSemidef ∧ (exp ((t : ℂ) • gen H J hbar) ρ).trace = ρ.trace := by
  constructor
  · rw [gen, Monitor.smul_flow _ _ ht]
    exact Monitor.exp_flow_mem isCone _ _ hρ
  · exact exp_keeps (gen H J hbar) traceL (fun x => trace_gen h J hbar x) t ρ

/-! ### The mean of what is measured, and the trace norm -/

/-- How `𝓛` moves what is measured instead of the state: `X ↦ G†X + XG + ΣL†XL`. -/
noncomputable def back (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) : Super (Matrix ι ι ℂ) := flow (genG H J hbar)ᴴ (J.map star)

lemma back_apply (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) (X : Matrix ι ι ℂ) :
    back H J hbar X = (genG H J hbar)ᴴ * X + X * genG H J hbar + (J.map fun L => Lᴴ * X * L).sum := by
  rw [back, flow_apply, List.map_map, star_eq_conjTranspose, conjTranspose_conjTranspose]
  refine congrArg (HAdd.hAdd _) (congrArg List.sum (List.map_congr_left fun L _ => ?_))
  simp [star_eq_conjTranspose]

/-- `Tr(X 𝓛ρ) = Tr(𝓛†X ρ)`. -/
lemma trace_back (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) (X ρ : Matrix ι ι ℂ) :
    (X * gen H J hbar ρ).trace = (back H J hbar X * ρ).trace := by
  rw [gen_apply, back_apply]
  simp only [mul_add, add_mul, trace_add]
  have e : (X * (J.map fun L => L * ρ * Lᴴ).sum).trace = ((J.map fun L => Lᴴ * X * L).sum * ρ).trace := by
    induction J with
    | nil => simp
    | cons L J ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, add_mul, trace_add, ih]
      refine congrArg (· + _) ?_
      rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc]
  rw [e, ← mul_assoc, ← mul_assoc, trace_mul_comm (X * ρ), ← mul_assoc]
  ring

/-- `‖Au‖‖Av‖` summed over some `A`, against `ΣA†A`. -/
private lemma sum_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (A : List (V →L[ℂ] V)) (u v : V) :
    (A.map fun L => ‖L u‖ * ‖L v‖).sum ≤ ‖(A.map fun L => star L * L).sum‖ * (‖u‖ * ‖v‖) := by
  set S := (A.map fun L => star L * L).sum with hS
  have sq : ∀ w, (A.map fun L => ‖L w‖ ^ 2).sum ≤ ‖S‖ * ‖w‖ ^ 2 := by
    intro w
    have e : ((A.map fun L => ‖L w‖ ^ 2).sum : ℝ) = (inner ℂ w (S w)).re := by
      rw [hS]
      clear hS S
      induction A with
      | nil => simp
      | cons L A ih =>
        simp only [List.map_cons, List.sum_cons, ih, _root_.add_apply, inner_add_right, Complex.add_re]
        congr 1
        rw [show (star L * L) w = ContinuousLinearMap.adjoint L (L w) from rfl, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        norm_cast
    rw [e]
    calc _ ≤ ‖inner ℂ w (S w)‖ := Complex.re_le_norm _
      _ ≤ ‖w‖ * ‖S w‖ := norm_inner_le_norm _ _
      _ ≤ ‖w‖ * (‖S‖ * ‖w‖) := by gcongr; exact S.le_opNorm w
      _ = _ := by ring
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have pu : 0 < ‖u‖ := norm_pos_iff.2 hu
  have pv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have each : (A.map fun L => ‖L u‖ * ‖L v‖).sum ≤ (‖v‖ / ‖u‖) / 2 * (A.map fun L => ‖L u‖ ^ 2).sum + (‖u‖ / ‖v‖) / 2 * (A.map fun L => ‖L v‖ ^ 2).sum := by
    clear sq hS S
    induction A with
    | nil => simp
    | cons L A ih =>
      simp only [List.map_cons, List.sum_cons]
      have : ‖L u‖ * ‖L v‖ ≤ ‖v‖ / ‖u‖ / 2 * ‖L u‖ ^ 2 + ‖u‖ / ‖v‖ / 2 * ‖L v‖ ^ 2 := by
        have e : ‖v‖ / ‖u‖ / 2 * ‖L u‖ ^ 2 + ‖u‖ / ‖v‖ / 2 * ‖L v‖ ^ 2 - ‖L u‖ * ‖L v‖ = (‖v‖ * ‖L u‖ - ‖u‖ * ‖L v‖) ^ 2 / (2 * ‖u‖ * ‖v‖) := by field_simp; ring
        have : 0 ≤ (‖v‖ * ‖L u‖ - ‖u‖ * ‖L v‖) ^ 2 / (2 * ‖u‖ * ‖v‖) := by positivity
        linarith
      linarith
  refine each.trans ?_
  calc _ ≤ (‖v‖ / ‖u‖) / 2 * (‖S‖ * ‖u‖ ^ 2) + (‖u‖ / ‖v‖) / 2 * (‖S‖ * ‖v‖ ^ 2) := by gcongr <;> exact sq _
    _ = _ := by field_simp; ring

/-- `‖ΣL†XL‖ ≤ ‖X‖ ‖ΣL†L‖`. -/
private lemma norm_conj_sum_clm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] (A : List (V →L[ℂ] V)) (X : V →L[ℂ] V) :
    ‖(A.map fun L => star L * X * L).sum‖ ≤ ‖X‖ * ‖(A.map fun L => star L * L).sum‖ := by
  have weak : ∀ u v, ‖inner ℂ u ((A.map fun L => star L * X * L).sum v)‖ ≤ ‖X‖ * (A.map fun L => ‖L u‖ * ‖L v‖).sum := by
    intro u v
    induction A with
    | nil => simp
    | cons L A ih =>
      simp only [List.map_cons, List.sum_cons, _root_.add_apply, inner_add_right, mul_add]
      refine (norm_add_le _ _).trans (add_le_add ?_ ih)
      rw [show (star L * X * L) v = ContinuousLinearMap.adjoint L (X (L v)) from rfl, ContinuousLinearMap.adjoint_inner_right]
      calc _ ≤ ‖L u‖ * ‖X (L v)‖ := norm_inner_le_norm _ _
        _ ≤ ‖L u‖ * (‖X‖ * ‖L v‖) := by gcongr; exact X.le_opNorm _
        _ = _ := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set u := (A.map fun L => star L * X * L).sum v with hu
  have h1 : ‖u‖ * ‖u‖ ≤ ‖X‖ * (‖(A.map fun L => star L * L).sum‖ * (‖u‖ * ‖v‖)) := by
    have e : ‖u‖ * ‖u‖ ≤ ‖inner ℂ u u‖ := by rw [← inner_self_eq_norm_mul_norm (𝕜 := ℂ)]; exact Complex.re_le_norm _
    exact e.trans ((weak u v).trans (mul_le_mul_of_nonneg_left (sum_le A u v) (norm_nonneg _)))
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · refine le_of_mul_le_mul_left ?_ h0
    calc _ ≤ _ := h1
      _ = _ := by ring

lemma norm_conj_sum (A : List (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) : ‖(A.map fun L => Lᴴ * X * L).sum‖ ≤ ‖X‖ * ‖loss A‖ := by
  let Φ := toEuclideanCLM (n := ι) (𝕜 := ℂ)
  have hΦ : ∀ M, ‖Φ M‖ = ‖M‖ := l2_opNorm_toEuclideanCLM
  have h := norm_conj_sum_clm (A.map Φ) (Φ X)
  have e1 : ((A.map Φ).map fun L => star L * Φ X * L).sum = Φ (A.map fun L => Lᴴ * X * L).sum := by
    rw [map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
    simp only [Function.comp, map_mul, ← star_eq_conjTranspose, map_star]
  have e2 : ((A.map Φ).map fun L => star L * L).sum = Φ (loss A) := by
    rw [loss, map_list_sum, List.map_map, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
    simp only [Function.comp, map_mul, ← star_eq_conjTranspose, map_star]
  rw [e1, e2, hΦ, hΦ, hΦ] at h
  exact h

/-- **What is measured never grows**: where what leaves comes back, `e^{𝓛†}` lengthens no matrix. It is a limit of short steps `X ↦ (1 + sG)†X(1 + sG) +
sΣL†XL`, each of which lengthens by `s²‖G‖²` at most. -/
theorem exp_back_le [Nonempty ι] (G : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (h : Gᴴ + G + loss J = 0) : ‖exp (flow Gᴴ (J.map star))‖ ≤ 1 := by
  set D := flow Gᴴ (J.map star) with hD
  let F : ℝ → Super (Matrix ι ι ℂ) := fun s => 1 + (s : ℂ) • D + ((s : ℂ) ^ 2) • sandwich Gᴴ G
  have hF : HasDerivAt F D 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.smul_const D).const_add 1
    have h3 := (h1.pow 2).smul_const (sandwich Gᴴ G)
    have h4 := h2.add h3
    convert h4 using 1
    simp
  have hF0 : F 0 = 1 := by
    ext1 X
    change X + ((0 : ℝ) : ℂ) • (D X) + (((0 : ℝ) : ℂ) ^ 2) • (Gᴴ * X * G) = X
    simp
  have size : ∀ s : ℝ, 0 ≤ s → ‖F s‖ ≤ 1 + s ^ 2 * ‖G‖ ^ 2 := by
    intro s hs
    have hq : star ((√s : ℝ) : ℂ) * ((√s : ℝ) : ℂ) = s := by
      rw [Complex.star_def, Complex.conj_ofReal]; exact_mod_cast congrArg ((↑) : ℝ → ℂ) (Real.mul_self_sqrt hs)
    set A := (1 + (s : ℂ) • G) :: J.map fun L => ((√s : ℝ) : ℂ) • L with hA
    have r1 : (1 + (s : ℂ) • G)ᴴ = 1 + (s : ℂ) • Gᴴ := by simp [conjTranspose_smul]
    have r2 : ∀ X : Matrix ι ι ℂ, ((J.map fun L => ((√s : ℝ) : ℂ) • L).map fun L => Lᴴ * X * L).sum = (s : ℂ) • (J.map fun L => Lᴴ * X * L).sum := by
      intro X
      rw [List.map_map, List.smul_sum, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
      simp only [Function.comp, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm, ← hq]
    have eF : ∀ X, F s X = (A.map fun L => Lᴴ * X * L).sum := by
      intro X
      rw [hA, List.map_cons, List.sum_cons, r2, r1]
      change X + (s : ℂ) • (D X) + ((s : ℂ) ^ 2) • (Gᴴ * X * G) = _
      have eD : D X = Gᴴ * X + X * G + (J.map fun L => Lᴴ * X * L).sum := by
        rw [hD, flow_apply, List.map_map, star_eq_conjTranspose, conjTranspose_conjTranspose]
        refine congrArg (HAdd.hAdd _) (congrArg List.sum (List.map_congr_left fun L _ => ?_))
        simp [star_eq_conjTranspose]
      rw [eD]
      simp only [smul_add, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, pow_two]
      abel
    have eA : loss A = 1 + ((s : ℂ) ^ 2) • (Gᴴ * G) := by
      have := r2 1
      simp only [mul_one] at this
      rw [loss, hA, List.map_cons, List.sum_cons, this, r1]
      have e3 : (J.map fun L => Lᴴ * L).sum = -(Gᴴ + G) := by rw [← loss]; exact eq_neg_of_add_eq_zero_right h
      rw [e3]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_two]
      module
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
    rw [eF, mul_comm]
    refine (norm_conj_sum A X).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [eA]
    refine (norm_add_le _ _).trans (add_le_add (norm_one (α := Matrix ι ι ℂ)).le ?_)
    rw [norm_smul]
    have : ‖((s : ℂ) ^ 2)‖ = s ^ 2 := by simp
    rw [this]
    have hG : ‖Gᴴ‖ = ‖G‖ := by rw [← star_eq_conjTranspose, norm_star]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (by rw [hG, pow_two])) (sq_nonneg s)
  have lim := (Monitor.tendsto_pow_exp hF0 hF).norm
  have top : Tendsto (fun n : ℕ => Real.exp (‖G‖ ^ 2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => ‖G‖ ^ 2 * ((1 : ℝ) / (n + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (‖G‖ ^ 2)
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h1
  refine le_of_tendsto_of_tendsto lim top (Eventually.of_forall fun n => ?_)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ‖F (1 / (n + 1)) ^ (n + 1)‖ ≤ ‖F (1 / (n + 1))‖ ^ (n + 1) := norm_pow_le _ _
    _ ≤ Real.exp ((1 / ((n : ℝ) + 1)) ^ 2 * ‖G‖ ^ 2) ^ (n + 1) := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((size _ (by positivity)).trans ?_) _
        linarith [Real.add_one_le_exp ((1 / ((n : ℝ) + 1)) ^ 2 * ‖G‖ ^ 2)]
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp

/-- For a time `t ≥ 0`. -/
lemma exp_back_time [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • back H J hbar)‖ ≤ 1 := by
  have hq : star ((√t : ℝ) : ℂ) * ((√t : ℝ) : ℂ) = t := by
    rw [Complex.star_def, Complex.conj_ofReal]; exact_mod_cast congrArg ((↑) : ℝ → ℂ) (Real.mul_self_sqrt ht)
  have e1 : (t : ℂ) • (genG H J hbar)ᴴ = ((t : ℂ) • genG H J hbar)ᴴ := by rw [conjTranspose_smul]; simp
  have e2 : ((J.map star).map fun L => ((√t : ℝ) : ℂ) • L) = (J.map fun L => ((√t : ℝ) : ℂ) • L).map star := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun L _ => ?_
    simp [Function.comp, star_smul]
  rw [back, Monitor.smul_flow _ _ ht, e1, e2]
  refine exp_back_le _ _ ?_
  have e3 : loss (J.map fun L => ((√t : ℝ) : ℂ) • L) = (t : ℂ) • loss J := by
    rw [loss, loss, List.map_map, List.smul_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun L _ => ?_)
    simp only [Function.comp, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm, ← hq]
  rw [e3, ← e1, ← smul_add, ← smul_add, balance h, smul_zero]

/-- What a state says of everything that can be measured: `X ↦ Tr(Xρ)`. -/
noncomputable def told : Matrix ι ι ℂ →L[ℂ] Told (Matrix ι ι ℂ) := LinearMap.toContinuousLinearMap
  { toFun := fun ρ => (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap ι ℂ ℂ ∘ₗ LinearMap.mulRight ℂ ρ) : Matrix ι ι ℂ →L[ℂ] ℂ)
    map_add' := fun ρ σ => Told.ext fun X => by change (X * (ρ + σ)).trace = (X * ρ).trace + (X * σ).trace; rw [mul_add, trace_add]
    map_smul' := fun c ρ => Told.ext fun X => by change (X * (c • ρ)).trace = c * (X * ρ).trace; rw [mul_smul_comm, trace_smul, smul_eq_mul] }

lemma told_apply (ρ X : Matrix ι ι ℂ) : (told ρ).map X = (X * ρ).trace := rfl

/-- The trace norm: the largest `|Tr(Xρ)|` over all `X` that lengthen nothing. For a difference of two states it is twice the most by which any chance can differ. -/
noncomputable def tnorm (ρ : Matrix ι ι ℂ) : ℝ := ‖told ρ‖

lemma single_norm (i j : ι) : ‖(Matrix.single i j 1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (Matrix.single i j (1 : ℂ))
  have e : (Matrix.single i j (1 : ℂ))ᴴ * Matrix.single i j 1 = diagonal (Pi.single j 1) := by
    rw [conjTranspose_single, single_mul_single_same, diagonal_single]; simp
  rw [e, l2_opNorm_diagonal] at h
  have : ‖(Pi.single j 1 : ι → ℂ)‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  nlinarith [norm_nonneg (Matrix.single i j 1 : Matrix ι ι ℂ)]

/-- No entry is larger than the norm. -/
lemma entry_le (X : Matrix ι ι ℂ) (i j : ι) : ‖X i j‖ ≤ ‖X‖ := by
  have h := l2_opNorm_mulVec X (WithLp.toLp 2 (Pi.single j 1))
  have h1 : ‖(WithLp.toLp 2 (Pi.single j 1) : EuclideanSpace ℂ ι)‖ = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have h2 := PiLp.norm_apply_le (WithLp.toLp 2 (X *ᵥ (Pi.single j 1)) : EuclideanSpace ℂ ι) i
  simpa using h2

/-- `np.abs(ρ).max()`: the largest entry. -/
noncomputable def most (ρ : Matrix ι ι ℂ) : ℝ := ‖fun k : ι × ι => ρ k.1 k.2‖

/-- The same read off what the state says. -/
noncomputable def mostTold (φ : Told (Matrix ι ι ℂ)) : ℝ := ‖fun k : ι × ι => φ.map (Matrix.single k.2 k.1 1)‖

lemma mostTold_told (ρ : Matrix ι ι ℂ) : mostTold (told ρ) = most ρ := by
  rw [mostTold, most]; congr 1; funext k
  rw [told_apply, trace_mul_comm, trace_mul_single]; simp

lemma mostTold_le (φ : Told (Matrix ι ι ℂ)) : mostTold φ ≤ ‖φ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => (φ.map.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (single_norm _ _))

lemma le_mostTold (φ : Told (Matrix ι ι ℂ)) : ‖φ‖ ≤ (Fintype.card ι : ℝ) ^ 2 * mostTold φ := by
  have h0 : 0 ≤ mostTold φ := norm_nonneg _
  rw [← Told.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  have e : φ.map X = ∑ i, ∑ j, X i j * φ.map (Matrix.single i j 1) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  rw [e]
  calc _ ≤ ∑ _i : ι, ∑ _j : ι, ‖X‖ * mostTold φ := norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (entry_le X i j) (norm_le_pi_norm (fun k : ι × ι => φ.map (Matrix.single k.2 k.1 1)) (j, i)) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

lemma told_gen (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) (ρ : Matrix ι ι ℂ) : told (gen H J hbar ρ) = after (back H J hbar) (told ρ) := by
  exact Told.ext fun X => trace_back H J hbar X ρ

lemma exp_told (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) (c : ℂ) (ρ : Matrix ι ι ℂ) :
    told (exp (c • gen H J hbar) ρ) = exp (c • after (back H J hbar)) (told ρ) :=
  exp_carry told (gen H J hbar) (back H J hbar) (fun x => told_gen H J hbar x) c ρ

/-- **The master equation never drives two states apart**: in the trace norm `e^{t𝓛}` lengthens no matrix, Hermitian or not. -/
theorem never_apart [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) {t : ℝ} (ht : 0 ≤ t) (ρ : Matrix ι ι ℂ) :
    tnorm (exp ((t : ℂ) • gen H J hbar) ρ) ≤ tnorm ρ := by
  have h1 : ‖exp ((t : ℂ) • after (back H J hbar))‖ ≤ 1 := norm_exp_after _ _ (exp_back_time h J hbar ht)
  rw [tnorm, exp_told]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

/-! ### `evolve` -/

/-- `size` in `_Generator`: the largest row sum of `|H|/ħ`, and half that of `|ΣL†L|`. -/
noncomputable def size (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar : ℝ) : ℝ := Series.rowsum H / hbar + Series.rowsum (loss J) / 2

omit [DecidableEq ι] in
lemma size_nonneg (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) {hbar : ℝ} (hb : 0 < hbar) : 0 ≤ size H J hbar := by
  have h1 := Series.rowsum_nonneg H
  have h2 := Series.rowsum_nonneg (loss J)
  unfold size; positivity

/-- For the state between two clicks the bound is one: `‖G‖ ≤ size`. -/
theorem norm_genG_le {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) {hbar : ℝ} (hb : 0 < hbar) :
    ‖genG H J hbar‖ ≤ size H J hbar ∧ ‖(genG H J hbar)ᴴ‖ ≤ size H J hbar := by
  have h1 := Series.norm_le_rowsum h
  have h2 := Series.norm_le_rowsum (star_loss J)
  have hc : ‖Complex.I / hbar‖ = 1 / hbar := by simp [abs_of_pos hb]
  have hH : ‖-(Complex.I / hbar) • H‖ ≤ Series.rowsum H / hbar := by
    rw [norm_smul, norm_neg, hc, one_div, div_eq_inv_mul]; gcongr
  have hL : ‖(1 / 2 : ℂ) • loss J‖ ≤ Series.rowsum (loss J) / 2 := by
    rw [norm_smul]; norm_num; linarith
  have hG : ‖genG H J hbar‖ ≤ size H J hbar := (norm_sub_le _ _).trans (add_le_add hH hL)
  exact ⟨hG, by rwa [l2_opNorm_conjTranspose]⟩

/-- **What the code's bound is worth for the whole generator.** `_flow` takes `2·size` for a bound of its norm. The norm can be twice that: the jumps bring back
as much as `G` takes, and only the second is counted. For a system that only loses its phases, `L = √γ σ_z`, the ratio is 2 indeed. So a part has an exponent of
up to 6, not 3. -/
theorem norm_back_le {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) {hbar : ℝ} (hb : 0 < hbar) :
    ‖back H J hbar‖ ≤ 2 * (2 * size H J hbar) := by
  obtain ⟨hG, hG'⟩ := norm_genG_le h J hb
  have h2 := Series.norm_le_rowsum (star_loss J)
  have h0 : 0 ≤ Series.rowsum H / hbar := by have := Series.rowsum_nonneg H; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by have := size_nonneg H J hb; positivity) fun X => ?_
  rw [back_apply]
  calc _ ≤ size H J hbar * ‖X‖ + ‖X‖ * size H J hbar + ‖X‖ * Series.rowsum (loss J) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · exact (norm_mul_le _ _).trans (by gcongr)
        · exact (norm_mul_le _ _).trans (by gcongr)
        · exact (norm_conj_sum J X).trans (by gcongr)
    _ ≤ _ := by unfold size; nlinarith [norm_nonneg X, mul_nonneg h0 (norm_nonneg X)]

/-- One part of `_along` with the generator: `_series`, with its rule. -/
noncomputable def flowPart (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar c : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Series.series most (Series.largest most (Series.total (gen H J hbar : Matrix ι ι ℂ →ₗ[ℂ] _) c ρ)) 1e-17 (gen H J hbar : Matrix ι ι ℂ →ₗ[ℂ] _) c ρ

/-- **`_flow`**: `⌈2·size·t/3⌉` parts. `H` is what is left of the Hamiltonian without its middle. -/
noncomputable def flowCode (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar t : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let N := ⌈2 * size H J hbar * |t| / 3⌉₊
  (flowPart H J hbar (t / N))^[N] ρ

lemma told_part (H : Matrix ι ι ℂ) (J : List (Matrix ι ι ℂ)) (hbar c : ℝ) (ρ : Matrix ι ι ℂ) :
    told (flowPart H J hbar c ρ) = Series.series mostTold (Series.largest mostTold (Series.total (after (back H J hbar) : Told _ →ₗ[ℂ] _) c (told ρ)))
      1e-17 (after (back H J hbar) : Told _ →ₗ[ℂ] _) c (told ρ) := by
  have h1 : ∀ k, Series.term (after (back H J hbar) : Told _ →ₗ[ℂ] _) c (told ρ) k = told (Series.term (gen H J hbar : Matrix ι ι ℂ →ₗ[ℂ] _) c ρ k) :=
    fun k => (terms_carry told (gen H J hbar) (back H J hbar) (told_gen H J hbar) c ρ k).1
  have h2 : ∀ k, Series.total (after (back H J hbar) : Told _ →ₗ[ℂ] _) c (told ρ) k = told (Series.total (gen H J hbar : Matrix ι ι ℂ →ₗ[ℂ] _) c ρ k) :=
    fun k => (terms_carry told (gen H J hbar) (back H J hbar) (told_gen H J hbar) c ρ k).2
  have h3 : ∀ k, Series.largest mostTold (Series.total (after (back H J hbar) : Told _ →ₗ[ℂ] _) c (told ρ)) k
      = Series.largest most (Series.total (gen H J hbar : Matrix ι ι ℂ →ₗ[ℂ] _) c ρ) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Series.largest, Series.largest, ih, h2, mostTold_told]
  simp only [flowPart, Series.series, Series.stop, h1, h2, h3, mostTold_told]

lemma exp_six : Real.exp 6 < 403.44 := by
  have h := Series.exp_three
  rw [show (6 : ℝ) = 3 + 3 by norm_num, Real.exp_add]
  nlinarith [Real.exp_pos 3]

/-- **`lindblad.evolve` between two of its times, and `stepper.step`**: `e^{t𝓛}ρ`, to `(1 + 6·10⁻¹³n²)^N - 1` of the trace norm of `ρ`, for any matrix `ρ` on
`n` states, in `N` parts and in exact arithmetic. That the loops end is part of it. -/
theorem flowCode_error [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) {hbar : ℝ} (hb : 0 < hbar) {t : ℝ} (ht : 0 ≤ t)
    (ρ : Matrix ι ι ℂ) :
    tnorm (flowCode H J hbar t ρ - exp ((t : ℂ) • gen H J hbar) ρ) ≤ ((1 + 6e-13 * (Fintype.card ι : ℝ) ^ 2) ^ ⌈2 * size H J hbar * |t| / 3⌉₊ - 1) * tnorm ρ := by
  set N := ⌈2 * size H J hbar * |t| / 3⌉₊ with hN
  set A := after (back H J hbar) with hA
  have h2 : ‖A‖ ≤ 2 * (2 * size H J hbar) := (norm_after_le _).trans (norm_back_le h J hb)
  have hs := size_nonneg H J hb
  have hN3 : 2 * size H J hbar * |t| ≤ 3 * N := (Series.parts_enough (by norm_num)).1
  rw [abs_of_nonneg ht] at hN3
  have hC : (0 : ℝ) < (Fintype.card ι : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    positivity
  have hpow : exp (((t / N : ℝ) : ℂ) • A) ^ N = exp ((t : ℂ) • A) := by
    let _ : NormedAlgebra ℚ (Told (Matrix ι ι ℂ) →L[ℂ] Told (Matrix ι ι ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · have : (t : ℂ) • A = 0 := by
        rw [← norm_le_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
        rw [h0] at hN3; push_cast at hN3
        nlinarith [mul_le_mul_of_nonneg_left h2 ht]
      rw [this, h0, pow_zero, exp_zero]
    · rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      congr 2
      have : (N : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
      push_cast; field_simp
  have one : ∀ φ : Told (Matrix ι ι ℂ), ‖Series.series mostTold (Series.largest mostTold (Series.total (A : Told _ →ₗ[ℂ] _) ((t / N : ℝ) : ℂ) φ)) 1e-17
      (A : Told _ →ₗ[ℂ] _) ((t / N : ℝ) : ℂ) φ - exp (((t / N : ℝ) : ℂ) • A) φ‖ ≤ 6e-13 * (Fintype.card ι : ℝ) ^ 2 * ‖φ‖ := by
    intro φ
    have hz : ‖((t / N : ℝ) : ℂ)‖ * ‖A‖ ≤ 6 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0]; simp
      · rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast h0)]
        nlinarith [mul_le_mul_of_nonneg_left h2 ht]
    refine (Series.series_largest (p := mostTold) (C := (Fintype.card ι : ℝ) ^ 2) (ε := 1e-17) mostTold_le hC le_mostTold (by norm_num) A hz φ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h6 := exp_six
    have h7 : (Real.exp 6 - 1) / 3 * Real.exp 6 ≤ 6e4 := by nlinarith [Real.exp_pos 6]
    calc _ = (Fintype.card ι : ℝ) ^ 2 * 1e-17 * ((Real.exp 6 - 1) / 3 * Real.exp 6) := by ring
      _ ≤ (Fintype.card ι : ℝ) ^ 2 * 1e-17 * 6e4 := by gcongr
      _ = _ := by ring
  have hU : ‖exp (((t / N : ℝ) : ℂ) • A)‖ ≤ 1 := norm_exp_after _ _ (exp_back_time h J hbar (by positivity))
  have all := Series.parts_error (by positivity) hU one N (told ρ)
  have it : ∀ k, (fun φ : Told (Matrix ι ι ℂ) => Series.series mostTold (Series.largest mostTold (Series.total (A : Told _ →ₗ[ℂ] _) ((t / N : ℝ) : ℂ) φ)) 1e-17
      (A : Told _ →ₗ[ℂ] _) ((t / N : ℝ) : ℂ) φ)^[k] (told ρ) = told ((flowPart H J hbar (t / N))^[k] ρ) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', told_part]
  rw [it, hpow, ← exp_told, ← map_sub] at all
  exact all

end QMKitChecks.Master
