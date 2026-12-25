/-
`lindblad.steady`: the state that is left after a very long time, and how fast the code's iteration finds it.
-/
import QMKitChecks.Master
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The steady state

A turn of the code's iteration solves `(ε - 𝓛)x = ερ`, with an `ε` far below any rate that matters.

* `mean_solves`, `solution_unique` : the one solution is `∫₀^∞ ε e^{-εt} ρ(t) dt`, the mean of `ρ(t)` over a time of about `1/ε`.
* `fixed_iff` : the iteration stands still where the state is steady, and nowhere else.
* `iterate_rate` : it converges, and each turn takes what is left down by `ε/(g - ε)`, if all that is not steady moves at a rate of `g` at least.
* `mean_state`, `steady_found` : for density matrices it stays among them, and ends in one that the master equation leaves as it is.

`SteadyCount.lean` has the real matrix that the code works with, and what `count` counts. That two starts give the same is no proof of one steady state, and that every
`ρ(t)` itself settles is not shown here: the theorems are about its mean over a long time.
-/

namespace QMKitChecks.Steady

open NormedSpace Filter Topology MeasureTheory Set

section Mean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {D : E →L[ℂ] E} {M : ℝ}

/-- `x` after the time `t`. -/
noncomputable def later (D : E →L[ℂ] E) (x : E) (t : ℝ) : E := exp ((t : ℂ) • D) x

/-- The mean of `x` over all later times, with the weight `ε e^{-εt}`: over a time of about `1/ε`. -/
noncomputable def mean (D : E →L[ℂ] E) (ε : ℝ) (x : E) : E := (ε : ℂ) • ∫ t in Ioi (0 : ℝ), ((Real.exp (-(ε * t)) : ℝ) : ℂ) • later D x t

lemma later_deriv (D : E →L[ℂ] E) (x : E) (t : ℝ) : HasDerivAt (later D x) (D (later D x t)) t := by
  have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℂ) D (t : ℂ)
  have h2 := (h1.scomp t (Complex.ofRealCLM.hasDerivAt (x := t)))
  have h3 := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h2
  refine h3.congr_deriv ?_
  rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul]; rfl

variable (hM : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • D)‖ ≤ M)
include hM

omit [CompleteSpace E] in
lemma later_le (x : E) {t : ℝ} (ht : 0 ≤ t) : ‖later D x t‖ ≤ M * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hM t ht) (norm_nonneg _))

lemma integrable_later {ε : ℝ} (hε : 0 < ε) (x : E) : IntegrableOn (fun t => ((Real.exp (-(ε * t)) : ℝ) : ℂ) • later D x t) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-ε * t) * (M * ‖x‖)) (Ioi 0) := (exp_neg_integrableOn_Ioi 0 hε).mul_const _
  refine h.mono' ?_ ?_
  · have : Continuous (later D x) := continuous_iff_continuousAt.2 fun t => (later_deriv D x t).continuousAt
    exact ((Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ => Real.exp (-(ε * t)))).smul this).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul]
    exact mul_le_mul_of_nonneg_left (later_le hM x (le_of_lt ht)) (Real.exp_pos _).le

/-- **What the code solves for is that mean**: `(ε - 𝓛) mean = ε x`. -/
theorem mean_solves {ε : ℝ} (hε : 0 < ε) (x : E) : (ε : ℂ) • mean D ε x - D (mean D ε x) = (ε : ℂ) • x := by
  set g : ℝ → E := fun t => ((Real.exp (-(ε * t)) : ℝ) : ℂ) • later D x t with hg
  have hi := integrable_later hM hε x
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g ((D - (ε : ℂ) • ContinuousLinearMap.id ℂ E) (g t)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-(ε * t))) (Real.exp (-(ε * t)) * -(ε * 1)) t := (((hasDerivAt_id t).const_mul ε).neg).exp
    refine (h1.ofReal_comp.smul (later_deriv D x t)).congr_deriv ?_
    simp only [hg, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_id', id, map_smul]
    push_cast; module
  have h0 : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(ε * t)) * (M * ‖x‖)) atTop (𝓝 (0 * (M * ‖x‖))) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)).mul_const _
    rw [zero_mul] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [hg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (later_le hM x ht) (Real.exp_pos _).le
  have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((D - (ε : ℂ) • ContinuousLinearMap.id ℂ E).integrable_comp hi) h0
  rw [ContinuousLinearMap.integral_comp_comm _ hi] at h1
  have g0 : g 0 = x := by simp [hg, later]
  rw [g0, zero_sub] at h1
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.coe_id', id] at h1
  have e : mean D ε x = (ε : ℂ) • ∫ t in Ioi (0 : ℝ), g t := rfl
  rw [e, map_smul, ← smul_sub, ← neg_sub, h1, neg_neg]

/-- What only grows by a factor `e^{λt}` does not grow: the rates of what stays bounded are 0 or fade. -/
lemma rate_nonpos {lam : ℂ} {x : E} (h1 : D x = lam • x) (hne : x ≠ 0) : lam.re ≤ 0 := by
  by_contra hr
  rw [not_le] at hr
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hne
  have grow : ∀ t : ℝ, later D x t = Complex.exp (t * lam) • x := by
    intro t
    refine (Series.hasSum_term D t x).unique ?_
    have h3 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) * lam)).smul_const x
    rw [← Complex.exp_eq_exp_ℂ] at h3
    convert h3 using 1
    funext k
    have h4 : ((D : E →ₗ[ℂ] E) ^ k) x = lam ^ k • x := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
        change _ • D x = _
        rw [h1, smul_smul, ← pow_succ]
    rw [Series.term_eq, h4, smul_smul, smul_eq_mul]; congr 1; ring
  have h5 := later_le hM x (t := M / lam.re) (div_nonneg ((norm_nonneg _).trans (hM 0 le_rfl)) hr.le)
  rw [grow, norm_smul, Complex.norm_exp] at h5
  have h6 : (((M / lam.re : ℝ) : ℂ) * lam).re = M := by rw [Complex.re_ofReal_mul]; field_simp
  rw [h6] at h5
  have := le_of_mul_le_mul_right h5 hpos
  linarith [Real.add_one_le_exp M]

/-- **And there is no other solution**, so `ε - 𝓛` can be inverted for every `ε > 0`. -/
theorem solution_unique {ε : ℝ} (hε : 0 < ε) {x y : E} (h : (ε : ℂ) • x - D x = (ε : ℂ) • y - D y) : x = y := by
  have h1 : D (x - y) = (ε : ℂ) • (x - y) := by rw [map_sub, smul_sub]; rw [sub_eq_sub_iff_add_eq_add] at h ⊢; rw [add_comm, h, add_comm]
  by_contra hne
  have := rate_nonpos hM h1 (sub_ne_zero.2 hne)
  rw [Complex.ofReal_re] at this; linarith

/-- **What a turn of the iteration cannot change is what is steady**, and only that. -/
theorem fixed_iff {ε : ℝ} (hε : 0 < ε) (x : E) : mean D ε x = x ↔ D x = 0 := by
  have h := mean_solves hM hε x
  constructor
  · intro e; rw [e] at h; simpa using h
  · intro e; exact solution_unique hM hε (by rw [h, e, sub_zero])

/-- What changes at a steady rate would grow without end: so nothing does. -/
lemma no_drift {x : E} (h : D (D x) = 0) : D x = 0 := by
  by_contra hne
  have hpos : 0 < ‖D x‖ := norm_pos_iff.2 hne
  have line : ∀ t : ℝ, later D x t = x + (t : ℂ) • D x := by
    intro t
    refine (Series.hasSum_term D t x).unique ?_
    have h2 : ∀ k ∉ Finset.range 2, Series.term (D : E →ₗ[ℂ] E) t x k = 0 := by
      intro k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ k by simp at hk; omega)
      induction j with
      | zero => simp only [Series.term, map_smul]; change _ • _ • D (D x) = 0; rw [h]; simp
      | succ j ih => rw [Nat.add_right_comm, Series.term, ih (by simp), map_zero, smul_zero]
    have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) h2
    rw [Finset.sum_range_succ, Finset.sum_range_one] at this
    simpa [Series.term] using this
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  set t := ((M + 1) * (‖x‖ + 1) + ‖x‖) / ‖D x‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have h1 := later_le hM x ht0
  rw [line] at h1
  have h2 : t * ‖D x‖ ≤ ‖x + (t : ℂ) • D x‖ + ‖x‖ := by
    calc t * ‖D x‖ = ‖(x + (t : ℂ) • D x) - x‖ := by rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      _ ≤ _ := norm_sub_le _ _
  have h3 : t * ‖D x‖ = (M + 1) * (‖x‖ + 1) + ‖x‖ := by rw [ht]; field_simp
  nlinarith [norm_nonneg x]

section Finite
variable [FiniteDimensional ℂ E]

/-- Every `x` is a steady part and one that is somewhere's change, in one way only. -/
theorem parts (x : E) : ∃ s y, x = s + D y ∧ D s = 0 := by
  have h1 : Disjoint (LinearMap.ker (D : E →ₗ[ℂ] E)) (LinearMap.range (D : E →ₗ[ℂ] E)) := by
    rw [Submodule.disjoint_def]
    rintro _ hx ⟨y, rfl⟩
    exact no_drift hM (LinearMap.mem_ker.1 hx)
  have h2 : LinearMap.ker (D : E →ₗ[ℂ] E) ⊔ LinearMap.range (D : E →ₗ[ℂ] E) = ⊤ :=
    Submodule.eq_top_of_disjoint _ _ (by rw [add_comm, LinearMap.finrank_range_add_finrank_ker]) h1
  obtain ⟨s, hs, _, ⟨y, rfl⟩, h⟩ := Submodule.mem_sup.1 (h2.symm ▸ Submodule.mem_top (x := x))
  exact ⟨s, y, h.symm, LinearMap.mem_ker.1 hs⟩

/-- There is a gap: what is no steady part moves, at a rate of `g` at least. -/
theorem gap : ∃ g > 0, ∀ y, g * ‖D y‖ ≤ ‖D (D y)‖ := by
  let R := LinearMap.range (D : E →ₗ[ℂ] E)
  have hk : LinearMap.ker ((D : E →ₗ[ℂ] E).domRestrict R) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨_, y, rfl⟩ h
    exact Subtype.ext (no_drift hM h)
  obtain ⟨K, K0, hK⟩ := LinearMap.exists_antilipschitzWith _ hk
  refine ⟨(K : ℝ)⁻¹, by positivity, fun y => ?_⟩
  have h := hK.le_mul_dist ⟨D y, y, rfl⟩ 0
  rw [dist_zero_right, map_zero, dist_zero_right] at h
  rw [inv_mul_le_iff₀ (by exact_mod_cast K0)]
  exact h

/-- **The iteration finds the steady part, and fast**: where all that is not steady moves at a rate of `g > ε` at least, each turn brings `x` closer to it by
the factor `ε/(g - ε)`. The code's `ε` is `2·10⁻¹⁰` of the largest rate, so for any but the slowest systems one turn is enough. -/
theorem iterate_rate {ε g : ℝ} (hε : 0 < ε) (hg : ε < g) (hgap : ∀ y, g * ‖D y‖ ≤ ‖D (D y)‖) (x : E) :
    ∃ s, D s = 0 ∧ ∀ k, ‖(mean D ε)^[k] x - s‖ ≤ (ε / (g - ε)) ^ k * ‖x - s‖ := by
  obtain ⟨s, y, hx, hs⟩ := parts hM x
  refine ⟨s, hs, fun k => ?_⟩
  suffices h : ∃ z, (mean D ε)^[k] x = s + D z ∧ ‖D z‖ ≤ (ε / (g - ε)) ^ k * ‖x - s‖ by
    obtain ⟨z, h1, h2⟩ := h
    rwa [h1, add_sub_cancel_left]
  induction k with
  | zero => exact ⟨y, hx, by rw [hx, add_sub_cancel_left]; simp⟩
  | succ k ih =>
    obtain ⟨z, h1, h2⟩ := ih
    -- the step on what is left
    set w := mean D ε (D z) with hw
    have h3 := mean_solves hM hε (D z)
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    have h4 : w = D (z + (ε : ℂ)⁻¹ • w) := by
      rw [map_add, map_smul]
      have : D w = (ε : ℂ) • w - (ε : ℂ) • D z := by rw [← h3]; abel
      rw [this, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hε', one_smul, one_smul]; abel
    have h5 : mean D ε (s + D z) = s + w := by
      refine solution_unique hM hε ?_
      rw [mean_solves hM hε, map_add, hs, zero_add, smul_add, smul_add, ← h3]; abel
    refine ⟨_, by rw [Function.iterate_succ_apply', h1, h5, ← h4], ?_⟩
    rw [← h4]
    have h6 : g * ‖w‖ ≤ ε * ‖D z‖ + ε * ‖w‖ := by
      have h7 := hgap (z + (ε : ℂ)⁻¹ • w)
      rw [← h4] at h7
      have h8 : D w = (ε : ℂ) • w - (ε : ℂ) • D z := by rw [← h3]; abel
      have h9 : ‖(ε : ℂ)‖ = ε := by simp [abs_of_pos hε]
      calc _ ≤ ‖D w‖ := h7
        _ ≤ ‖(ε : ℂ) • w‖ + ‖(ε : ℂ) • D z‖ := by rw [h8]; exact norm_sub_le _ _
        _ = _ := by rw [norm_smul, norm_smul, h9]; ring
    have h10 : 0 < g - ε := by linarith
    have h11 : ‖w‖ ≤ ε / (g - ε) * ‖D z‖ := by rw [div_mul_eq_mul_div, le_div_iff₀ h10]; linarith
    calc _ ≤ _ := h11
      _ ≤ ε / (g - ε) * ((ε / (g - ε)) ^ k * ‖x - s‖) := by gcongr
      _ = _ := by rw [pow_succ]; ring

/-- So, with `2ε < g`, the iteration goes to a steady part, whatever it starts from. -/
theorem iterate_tendsto {ε g : ℝ} (hε : 0 < ε) (hg : 2 * ε < g) (hgap : ∀ y, g * ‖D y‖ ≤ ‖D (D y)‖) (x : E) :
    ∃ s, D s = 0 ∧ Tendsto (fun k => (mean D ε)^[k] x) atTop (𝓝 s) := by
  obtain ⟨s, hs, h⟩ := iterate_rate hM hε (by linarith) hgap x
  refine ⟨s, hs, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) h ?_)⟩
  have h1 : ε / (g - ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hε.le (by linarith)) h1).mul_const ‖x - s‖

end Finite

end Mean

/-! ### For density matrices -/

section Matrices
open Matrix Master
open scoped Matrix.Norms.L2Operator ComplexOrder

attribute [local instance] matrixReal matrixRat matrixComplete

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ} (h : H.IsHermitian) (J : List (Matrix ι ι ℂ)) (hbar : ℝ)
include h

/-- The master equation has a bound for all times. -/
lemma bounded : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • gen H J hbar)‖ ≤ M := by
  refine ⟨(Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι : ℝ) ^ 2, fun t ht => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ρ => ?_⟩
  set σ := exp ((t : ℂ) • gen H J hbar) ρ with hσ
  have h1 : ‖σ‖ ≤ (Fintype.card ι : ℝ) ^ 2 * most σ := by
    conv_lhs => rw [matrix_eq_sum_single σ]
    calc _ ≤ ∑ _i : ι, ∑ _j : ι, most σ := norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => by
          have : Matrix.single i j (σ i j) = σ i j • Matrix.single i j 1 := by rw [smul_single, smul_eq_mul, mul_one]
          rw [this, norm_smul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (single_norm i j)).trans (norm_le_pi_norm (fun k : ι × ι => σ k.1 k.2) (i, j))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : most σ ≤ tnorm σ := by rw [← mostTold_told]; exact mostTold_le _
  calc _ ≤ _ := h1
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * tnorm ρ := by gcongr; exact h2.trans (never_apart h J hbar ht ρ)
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) ^ 2 * ‖ρ‖) := by
        refine mul_le_mul_of_nonneg_left ((le_mostTold (told ρ)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
        rw [mostTold_told]
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => entry_le ρ k.1 k.2
    _ = _ := by ring

/-- **A turn of the iteration makes a density matrix of a density matrix.** So the code's division by the trace changes nothing but rounding and the factor `ε`. -/
theorem mean_state {ε : ℝ} (hε : 0 < ε) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (mean (gen H J hbar) ε ρ).PosSemidef ∧ (mean (gen H J hbar) ε ρ).trace = ρ.trace := by
  obtain ⟨M, hM⟩ := bounded h J hbar
  have hs := mean_solves hM hε ρ
  set m := mean (gen H J hbar) ε ρ with hm
  have he : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  constructor
  · have herm : m.IsHermitian := by
      refine solution_unique hM hε ?_
      rw [hs, ← star_gen]
      have := congrArg conjTranspose hs
      rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, hρ.1.eq] at this
      simpa using this
    refine PosSemidef.of_dotProduct_mulVec_nonneg herm fun v => ?_
    let q : Matrix ι ι ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X => star v ⬝ᵥ X *ᵥ v, map_add' := fun X Y => by rw [add_mulVec, dotProduct_add], map_smul' := fun c X => by rw [smul_mulVec, dotProduct_smul]; rfl }
    have hq : ∀ X, q X = star v ⬝ᵥ X *ᵥ v := fun X => rfl
    have hi := integrable_later hM hε ρ
    rw [← hq, hm, mean, map_smul, ← q.integral_comp_comm hi, smul_eq_mul]
    refine mul_nonneg (by exact_mod_cast hε.le) ?_
    have e : ∀ t ∈ Ioi (0 : ℝ), q (((Real.exp (-(ε * t)) : ℝ) : ℂ) • later (gen H J hbar) ρ t) = ((q (((Real.exp (-(ε * t)) : ℝ) : ℂ) • later (gen H J hbar) ρ t)).re : ℂ)
        ∧ 0 ≤ (q (((Real.exp (-(ε * t)) : ℝ) : ℂ) • later (gen H J hbar) ρ t)).re := by
      intro t ht
      have h1 : 0 ≤ q (((Real.exp (-(ε * t)) : ℝ) : ℂ) • later (gen H J hbar) ρ t) := by
        rw [map_smul, smul_eq_mul]
        exact mul_nonneg (by exact_mod_cast (Real.exp_pos _).le) ((exp_state h J hbar (le_of_lt ht) hρ).1.dotProduct_mulVec_nonneg v)
      obtain ⟨h2, h3⟩ := Complex.le_def.1 h1
      exact ⟨Complex.ext rfl (by simpa using h3.symm), by simpa using h2⟩
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht => (e t ht).1, integral_complex_ofReal]
    exact_mod_cast setIntegral_nonneg measurableSet_Ioi fun t ht => (e t ht).2
  · have := congrArg trace hs
    rw [trace_sub, trace_gen h, sub_zero, trace_smul, trace_smul] at this
    simpa [he] using this

/-- **`steady` ends in a steady state.** Let all that changes do so at a rate of more than `2ε`. Then from any density matrix the iteration goes to a density matrix
that the master equation leaves as it is, and each turn brings it closer by the factor `ε/(g - ε)`. -/
theorem steady_found {ε g : ℝ} (hε : 0 < ε) (hg : 2 * ε < g) (hgap : ∀ σ, g * ‖gen H J hbar σ‖ ≤ ‖gen H J hbar (gen H J hbar σ)‖) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) :
    ∃ σ : Matrix ι ι ℂ, σ.PosSemidef ∧ σ.trace = 1 ∧ gen H J hbar σ = 0 ∧ ∀ k, ‖(mean (gen H J hbar) ε)^[k] ρ - σ‖ ≤ (ε / (g - ε)) ^ k * ‖ρ - σ‖ := by
  obtain ⟨M, hM⟩ := bounded h J hbar
  obtain ⟨σ, h0, hσ⟩ := iterate_rate hM hε (by linarith) hgap ρ
  have lim : Tendsto (fun k => (mean (gen H J hbar) ε)^[k] ρ) atTop (𝓝 σ) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hσ ?_)
    have h1 : ε / (g - ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hε.le (by linarith)) h1).mul_const ‖ρ - σ‖
  have all : ∀ k, ((mean (gen H J hbar) ε)^[k] ρ).PosSemidef ∧ ((mean (gen H J hbar) ε)^[k] ρ).trace = 1 := by
    intro k
    induction k with
    | zero => exact ⟨hρ, h1⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact ⟨(mean_state h J hbar hε ih.1).1, (mean_state h J hbar hε ih.1).2.trans ih.2⟩
  refine ⟨σ, isCone.closed.mem_of_tendsto lim (Eventually.of_forall fun k => (all k).1), ?_, h0, hσ⟩
  have h2 := (traceL.continuous.tendsto σ).comp lim
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun k => (all k).2.symm)

/-- Such a `g > 0` there always is: only `ε` has to be small enough for it. -/
theorem some_gap : ∃ g > 0, ∀ σ, g * ‖gen H J hbar σ‖ ≤ ‖gen H J hbar (gen H J hbar σ)‖ := by
  obtain ⟨M, hM⟩ := bounded h J hbar
  exact gap hM

end Matrices

end QMKitChecks.Steady
