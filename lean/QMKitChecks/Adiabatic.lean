/-
What is common to `js/rice-mele.js` and `js/stirap.js`: how far the solutions of two nearly equal equations of motion can part, and what a slow drive leaves
behind.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Motions that never make a state longer, and slow drives

A state is a list of real numbers, and moves by `ψ' = A(t)ψ` with `⟨Aψ, ψ⟩ ≤ 0`: a rotation, or one that also loses.

* `motion` : such a motion exists from any start and for any time.
* `carried` : whatever is added to such an equation of motion, up to the size `F`, changes the state by `F` times the time at most.
* `middle_frozen` : a step of `h` with the `A` of its middle is right but for `h³ (B D₁ + D₂/4)`, with `B`, `D₁`, `D₂` the greatest sizes of `A`, of its slope
  and of its bend.
* `near_tangent` : a function whose slope changes no faster than `L` is off its tangent by `L(t - c)²/2` at most.
* `follows` : under a drive that takes the time `T`, a state that begins as one that `A` leaves alone stays with it but for `K/T`. `K` comes from `X`, the
  solution of `AX = n'`, and its slope.
-/

namespace QMKitChecks.Adiabatic

open Finset Matrix

variable {ι : Type*} [Fintype ι]

/-- The length of a list of real numbers. -/
noncomputable def size (v : ι → ℝ) : ℝ := √(v ⬝ᵥ v)

lemma dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := sum_nonneg fun _ _ => mul_self_nonneg _

lemma size_nonneg (v : ι → ℝ) : 0 ≤ size v := Real.sqrt_nonneg _

lemma size_sq (v : ι → ℝ) : size v ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (dot_self_nonneg v)

lemma size_norm (v : ι → ℝ) : size v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ := by
  rw [size, EuclideanSpace.norm_eq]
  exact congrArg _ (sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq])

lemma dot_le (u v : ι → ℝ) : u ⬝ᵥ v ≤ size u * size v := by
  have := Real.sum_mul_le_sqrt_mul_sqrt univ u v
  simpa only [size, dotProduct, sq] using this

lemma size_neg (v : ι → ℝ) : size (-v) = size v := by rw [size, neg_dotProduct_neg, size]

lemma abs_dot_le (u v : ι → ℝ) : |u ⬝ᵥ v| ≤ size u * size v := by
  refine abs_le.2 ⟨?_, dot_le u v⟩
  have := dot_le (-u) v
  rw [neg_dotProduct, size_neg] at this
  linarith

lemma size_add (u v : ι → ℝ) : size (u + v) ≤ size u + size v := by
  simp only [size_norm]; exact norm_add_le (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v)

lemma size_sub (u v : ι → ℝ) : size (u - v) ≤ size u + size v := by
  rw [sub_eq_add_neg, ← size_neg v]; exact size_add _ _

lemma size_smul (r : ℝ) (v : ι → ℝ) : size (r • v) = |r| * size v := by
  rw [size, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, Real.sqrt_mul (mul_self_nonneg r), Real.sqrt_mul_self_eq_abs, size]

lemma size_zero : size (0 : ι → ℝ) = 0 := by rw [size, zero_dotProduct, Real.sqrt_zero]

lemma size_eq_zero {v : ι → ℝ} (h : size v ≤ 0) : v = 0 := by
  have h1 : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖ = 0 := by rw [← size_norm]; exact le_antisymm h (size_nonneg v)
  simpa using h1

lemma dot_deriv {u v : ℝ → ι → ℝ} {u' v' : ι → ℝ} {t : ℝ} (hu : ∀ i, HasDerivAt (fun t => u t i) (u' i) t) (hv : ∀ i, HasDerivAt (fun t => v t i) (v' i) t) :
    HasDerivAt (fun t => u t ⬝ᵥ v t) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  refine (HasDerivAt.fun_sum fun i (_ : i ∈ univ) => (hu i).fun_mul (hv i)).congr_deriv ?_
  rw [sum_add_distrib]; rfl

/-- **What is added to the equation of motion adds up, and no faster**: if the slope of `y` pushes it outwards by `F` at most, `y` grows by `F(b - a)` at most.
-/
theorem carried {y z : ℝ → ι → ℝ} {a b F : ℝ} (hF : 0 ≤ F) (hab : a ≤ b) (hy : ∀ t, a ≤ t → t ≤ b → ∀ i, HasDerivAt (fun t => y t i) (z t i) t)
    (hz : ∀ t, a ≤ t → t ≤ b → z t ⬝ᵥ y t ≤ F * size (y t)) : size (y b) ≤ size (y a) + F * (b - a) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hp : ∀ t, 0 < y t ⬝ᵥ y t + ε ^ 2 := fun t => by have := dot_self_nonneg (y t); positivity
  have hd : ∀ t, a ≤ t → t ≤ b → HasDerivAt (fun t => √(y t ⬝ᵥ y t + ε ^ 2) - F * t) ((z t ⬝ᵥ y t) / √(y t ⬝ᵥ y t + ε ^ 2) - F) t := fun t h1 h2 => by
    have := ((dot_deriv (hy t h1 h2) (hy t h1 h2)).add_const (ε ^ 2)).sqrt (hp t).ne'
    refine (this.sub ((hasDerivAt_id' t).const_mul F)).congr_deriv ?_
    rw [dotProduct_comm (y t) (z t), mul_one]
    have := (Real.sqrt_pos.2 (hp t)).ne'
    field_simp; ring
  have anti : AntitoneOn (fun t => √(y t ⬝ᵥ y t + ε ^ 2) - F * t) (Set.Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun t ht => (hd t ht.1 ht.2).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht; exact (hd t ht.1.le ht.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hd t ht.1.le ht.2.le).deriv, sub_nonpos, div_le_iff₀ (Real.sqrt_pos.2 (hp t))]
      refine (hz t ht.1.le ht.2.le).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hF)
      linarith [sq_nonneg ε]
  have h := anti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h1 : size (y b) ≤ √(y b ⬝ᵥ y b + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have h2 : √(y a ⬝ᵥ y a + ε ^ 2) ≤ size (y a) + ε := by
    refine Real.sqrt_le_iff.2 ⟨add_nonneg (size_nonneg _) hε.le, ?_⟩
    rw [add_sq, size_sq]; nlinarith [mul_nonneg (size_nonneg (y a)) hε.le]
  simp only at h
  linarith

lemma map_deriv (L : (ι → ℝ) →ₗ[ℝ] ι → ℝ) {y : ℝ → ι → ℝ} {z : ι → ℝ} {t : ℝ} (h : ∀ i, HasDerivAt (fun t => y t i) (z i) t) (i : ι) :
    HasDerivAt (fun t => L (y t) i) (L z i) t :=
  hasDerivAt_pi.1 (((LinearMap.toContinuousLinearMap L).hasFDerivAt (x := y t)).comp_hasDerivAt t (hasDerivAt_pi.2 h)) i

/-- **The motion exists**, from any start and for any length of time, if `A` is continuous in time, no larger than `B`, and never makes a state longer. -/
theorem motion {A : ℝ → (ι → ℝ) →ₗ[ℝ] ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hA : ∀ τ u, A τ u ⬝ᵥ u ≤ 0) (sA : ∀ τ u, size (A τ u) ≤ B * size u)
    (cA : ∀ u i, Continuous fun τ => A τ u i)
    (ψ₀ : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) : ∃ ψ : ℝ → ι → ℝ, ψ 0 = ψ₀ ∧ ∀ τ, 0 ≤ τ → τ ≤ T → ∀ i, HasDerivAt (fun τ => ψ τ i) (A τ (ψ τ) i) τ := by
  let E := EuclideanSpace ℝ ι
  let R : ℝ := max 1 (size ψ₀)
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  -- the equation with every state longer than `R` cut back to `R`, which has a bound everywhere
  let cut : E → E := fun x => (R / max R ‖x‖) • x
  have hm : ∀ x : E, 0 < max R ‖x‖ := fun x => lt_of_lt_of_le hR (le_max_left _ _)
  have cut_le : ∀ x, ‖cut x‖ ≤ R := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR (hm x)), div_mul_eq_mul_div, div_le_iff₀ (hm x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
  have cut_lip : ∀ x y, ‖cut x - cut y‖ ≤ 2 * ‖x - y‖ := fun x y => by
    have e : cut x - cut y = (R / max R ‖x‖) • (x - y) + (R / max R ‖x‖ - R / max R ‖y‖) • y := by simp only [cut]; module
    have h1 : R / max R ‖x‖ ≤ 1 := (div_le_one (hm x)).2 (le_max_left _ _)
    have h2 : |max R ‖y‖ - max R ‖x‖| ≤ ‖x - y‖ := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_sub_comm]; exact abs_norm_sub_norm_le x y
    have h3 : |R / max R ‖x‖ - R / max R ‖y‖| * ‖y‖ ≤ ‖x - y‖ := by
      have : R / max R ‖x‖ - R / max R ‖y‖ = R / max R ‖x‖ * ((max R ‖y‖ - max R ‖x‖) / max R ‖y‖) := by
        have := (hm x).ne'; have := (hm y).ne'; field_simp
      rw [this, abs_mul, abs_of_pos (div_pos hR (hm x)), abs_div, abs_of_pos (hm y)]
      calc _ ≤ 1 * (‖x - y‖ / max R ‖y‖) * ‖y‖ := by gcongr
        _ = ‖x - y‖ * (‖y‖ / max R ‖y‖) := by ring
        _ ≤ ‖x - y‖ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (hm y)).2 (le_max_right _ _)) (norm_nonneg _)
        _ = _ := mul_one _
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hR (hm x))]
    have := mul_le_mul_of_nonneg_right h1 (norm_nonneg (x - y))
    linarith
  let f : ℝ → E → E := fun τ x => WithLp.toLp 2 (A τ (cut x).ofLp)
  have nA : ∀ τ (x : E), ‖(WithLp.toLp 2 (A τ x.ofLp) : E)‖ ≤ B * ‖x‖ := fun τ x => by
    have := sA τ x.ofLp
    rwa [size_norm, size_norm] at this
  obtain ⟨a, ha⟩ : ∃ a : NNReal, (a : ℝ) = B * R * (T + 1) := ⟨(B * R * (T + 1)).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  obtain ⟨L, hL⟩ : ∃ a : NNReal, (a : ℝ) = B * R := ⟨(B * R).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  obtain ⟨K, hK⟩ : ∃ a : NNReal, (a : ℝ) = B * 2 := ⟨(B * 2).toNNReal, Real.coe_toNNReal _ (by positivity)⟩
  have h00 : (0 : ℝ) ∈ Set.Icc (-1) (T + 1) := ⟨by norm_num, by linarith⟩
  have hf : IsPicardLindelof f (tmin := -1) (tmax := T + 1) ⟨0, h00⟩ (WithLp.toLp 2 ψ₀) a 0 L K := by
    refine ⟨fun τ _ => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_, fun x _ => ?_, fun τ _ x _ => ?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm]
      have e : f τ x - f τ y = WithLp.toLp 2 (A τ (cut x - cut y).ofLp) := by simp only [f]; rw [← WithLp.toLp_sub, ← map_sub]; rfl
      rw [e]
      refine (nA _ _).trans ?_
      calc _ ≤ B * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left (cut_lip x y) hB
        _ = _ := by rw [hK]; ring
    · refine Continuous.continuousOn ?_
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => cA _ i)
    · rw [hL]; exact (nA _ _).trans (mul_le_mul_of_nonneg_left (cut_le x) hB)
    · have : max (T + 1 - 0) (0 - -1) = T + 1 := max_eq_left (by linarith) |>.trans (sub_zero _)
      change (L : ℝ) * max (T + 1 - 0) (0 - -1) ≤ a - 0
      rw [this, ha, hL, sub_zero]
  obtain ⟨α, h0, hα⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have inner : ∀ τ, 0 ≤ τ → τ ≤ T → ∀ i, HasDerivAt (fun τ => (α τ).ofLp i) (A τ (cut (α τ)).ofLp i) τ := fun τ h1 h2 i => by
    have := (hα τ ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt τ this)
  have small : ∀ τ, 0 ≤ τ → τ ≤ T → ‖α τ‖ ≤ R := fun τ h1 h2 => by
    have := carried (y := fun τ => (α τ).ofLp) (z := fun τ => A τ (cut (α τ)).ofLp) (F := 0) le_rfl h1 (fun t a b => inner t a (b.trans h2)) fun t _ _ => by
      have e : (cut (α t)).ofLp = (R / max R ‖α t‖) • (α t).ofLp := rfl
      rw [zero_mul, e, map_smul, smul_dotProduct]
      exact mul_nonpos_of_nonneg_of_nonpos (div_pos hR (hm _)).le (hA _ _)
    rw [zero_mul, add_zero, size_norm, size_norm] at this
    refine this.trans ?_
    have h0' : α 0 = WithLp.toLp 2 ψ₀ := h0
    rw [h0', ← size_norm]; exact le_max_right _ _
  have same : ∀ τ, 0 ≤ τ → τ ≤ T → cut (α τ) = α τ := fun τ h1 h2 => by
    simp only [cut]; rw [max_eq_left (small τ h1 h2), div_self hR.ne', one_smul]
  refine ⟨fun τ => (α τ).ofLp, ?_, fun τ h1 h2 i => ?_⟩
  · have h0' : α 0 = WithLp.toLp 2 ψ₀ := h0
    simp only [h0']
  · have := inner τ h1 h2 i
    rwa [same τ h1 h2] at this

/-- **A slow drive.** The state moves by `ψ' = T A(τ)ψ` in the share `τ = t/T` of the time, and never gets longer by that. `n` is a state that `A` leaves alone
at every `τ`, and `X` solves
`AX = n'`. Then `ψ` stays with `n`, but for what it was off at the start and `(2 max|X| + τ max|X'|)/T`. -/
theorem follows {A : ℝ → (ι → ℝ) →ₗ[ℝ] ι → ℝ} (hA : ∀ τ u, A τ u ⬝ᵥ u ≤ 0) {T M K₀ K₁ : ℝ} (hT : 0 < T) {ψ n X X' : ℝ → ι → ℝ}
    (hψ : ∀ τ, 0 ≤ τ → τ ≤ M → ∀ i, HasDerivAt (fun τ => ψ τ i) (T * A τ (ψ τ) i) τ) (h0 : ∀ τ, 0 ≤ τ → τ ≤ M → A τ (n τ) = 0)
    (hn : ∀ τ, 0 ≤ τ → τ ≤ M → ∀ i, HasDerivAt (fun τ => n τ i) (A τ (X τ) i) τ) (hX : ∀ τ, 0 ≤ τ → τ ≤ M → ∀ i, HasDerivAt (fun τ => X τ i) (X' τ i) τ)
    (b₀ : ∀ τ, 0 ≤ τ → τ ≤ M → size (X τ) ≤ K₀) (b₁ : ∀ τ, 0 ≤ τ → τ ≤ M → size (X' τ) ≤ K₁) {τ : ℝ} (hτ : 0 ≤ τ) (hM : τ ≤ M) :
    size (ψ τ - n τ) ≤ size (ψ 0 - n 0) + (2 * K₀ + K₁ * τ) / T := by
  have hM0 := hτ.trans hM
  have hK : 0 ≤ K₁ := (size_nonneg _).trans (b₁ 0 le_rfl hM0)
  let y : ℝ → ι → ℝ := fun τ => (ψ τ - n τ) - (1 / T) • X τ
  have h := carried (y := y) (z := fun τ => T • A τ (y τ) - (1 / T) • X' τ) (a := 0) (b := τ) (F := K₁ / T) (by positivity) hτ
      (fun t h1 h2 i => ?_) fun t h1 h2 => ?_
  · have e : ∀ t, ψ t - n t = y t + (1 / T) • X t := fun t => by simp only [y]; abel
    have s1 : ∀ t, size ((1 / T) • X t) = size (X t) / T := fun t => by rw [size_smul, abs_of_pos (by positivity)]; ring
    have c1 := size_add (y τ) ((1 / T) • X τ)
    have c2 : size (y 0) ≤ size (ψ 0 - n 0) + size ((1 / T) • X 0) := size_sub _ _
    rw [s1] at c1 c2
    have d1 := div_le_div_of_nonneg_right (b₀ τ hτ hM) hT.le
    have d2 := div_le_div_of_nonneg_right (b₀ 0 le_rfl hM0) hT.le
    rw [e τ]
    have : (2 * K₀ + K₁ * τ) / T = K₀ / T + K₀ / T + K₁ / T * (τ - 0) := by ring
    linarith
  · have h2' := h2.trans hM
    refine (((hψ t h1 h2' i).sub (hn t h1 h2' i)).sub ((hX t h1 h2' i).const_mul (1 / T))).congr_deriv ?_
    simp only [y, map_sub, map_smul, h0 t h1 h2', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    field_simp; ring
  · have h2' := h2.trans hM
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have g1 := mul_nonpos_of_nonneg_of_nonpos hT.le (hA t (y t))
    have g2 := (abs_le.1 (abs_dot_le (X' t) (y t))).1
    have g3 := mul_le_mul_of_nonneg_right (b₁ t h1 h2') (size_nonneg (y t))
    have g4 : 1 / T * (-(X' t ⬝ᵥ y t)) ≤ 1 / T * (K₁ * size (y t)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : K₁ / T * size (y t) = 1 / T * (K₁ * size (y t)) := by ring
    linarith

/-- **A step with the equation of motion of its middle.** `s` moves by `A(t)`, `u` by `A(c)`, for `t` from `c - h/2` to `c + h/2`, and
`A(t) = A(c) + (t - c) D + R(t)`. Up to the time `t` the
two part by `(h²/8)(2 b d₁ + d₂)` times the time that has gone by, and by `d₁ (h²/4 - (t - c)²)/2` more, which is 0 again at the end of the step. -/
theorem middle_frozen {A : ℝ → (ι → ℝ) →ₗ[ℝ] ι → ℝ} {D : (ι → ℝ) →ₗ[ℝ] ι → ℝ} {c h b d₁ d₂ S : ℝ} (hb : 0 ≤ b) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (hS : 0 ≤ S)
    (hA : ∀ u, A c u ⬝ᵥ u ≤ 0) (sA : ∀ t u, size (A t u) ≤ b * size u) (sD : ∀ u, size (D u) ≤ d₁ * size u)
    (sR : ∀ t u, size (A t u - A c u - (t - c) • D u) ≤ (t - c) ^ 2 / 2 * d₂ * size u) {s u : ℝ → ι → ℝ}
    (hs : ∀ t, c - h / 2 ≤ t → t ≤ c + h / 2 → ∀ i, HasDerivAt (fun t => s t i) (A t (s t) i) t) (bs : ∀ t, c - h / 2 ≤ t → t ≤ c + h / 2 → size (s t) ≤ S)
    (hu : ∀ t, c - h / 2 ≤ t → t ≤ c + h / 2 → ∀ i, HasDerivAt (fun t => u t i) (A c (u t) i) t) {t : ℝ} (h1 : c - h / 2 ≤ t) (h2 : t ≤ c + h / 2) :
    size (s t - u t) ≤ size (s (c - h / 2) - u (c - h / 2)) + h ^ 2 / 8 * (2 * b * d₁ + d₂) * S * (t - (c - h / 2)) + (h ^ 2 / 4 - (t - c) ^ 2) / 2 * d₁ * S := by
  let g : ℝ → ℝ := fun t => (t - c) ^ 2 / 2 - h ^ 2 / 8
  have hg : ∀ t, HasDerivAt g (t - c) t := fun t => by
    have := ((((hasDerivAt_id' t).sub_const c).pow 2).div_const 2).sub_const (h ^ 2 / 8)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring
  have g0 : g (c - h / 2) = 0 := by simp only [g]; ring
  have sq_t : ∀ t, c - h / 2 ≤ t → t ≤ c + h / 2 → (t - c) ^ 2 ≤ h ^ 2 / 4 := fun t h1 h2 => by nlinarith
  have ag : ∀ t, c - h / 2 ≤ t → t ≤ c + h / 2 → |g t| = (h ^ 2 / 4 - (t - c) ^ 2) / 2 := fun t h1 h2 => by
    have := sq_t t h1 h2
    rw [abs_of_nonpos (by simp only [g]; linarith)]; simp only [g]; ring
  let y : ℝ → ι → ℝ := fun t => (s t - u t) - g t • D (s t)
  let f : ℝ → ι → ℝ := fun t => g t • A c (D (s t)) + (A t (s t) - A c (s t) - (t - c) • D (s t)) - g t • D (A t (s t))
  have bf : ∀ t, c - h / 2 ≤ t → t ≤ c + h / 2 → size (f t) ≤ h ^ 2 / 8 * (2 * b * d₁ + d₂) * S := fun t h1 h2 => by
    have a1 : |g t| ≤ h ^ 2 / 8 := by rw [ag t h1 h2]; nlinarith [sq_nonneg (t - c)]
    have q := bs t h1 h2
    have q0 := size_nonneg (s t)
    have b1 : size (g t • A c (D (s t))) ≤ h ^ 2 / 8 * (b * (d₁ * S)) := by
      rw [size_smul]
      exact mul_le_mul a1 ((sA _ _).trans (mul_le_mul_of_nonneg_left ((sD _).trans (mul_le_mul_of_nonneg_left q hd₁)) hb)) (size_nonneg _) (by positivity)
    have b2 : size (g t • D (A t (s t))) ≤ h ^ 2 / 8 * (d₁ * (b * S)) := by
      rw [size_smul]
      exact mul_le_mul a1 ((sD _).trans (mul_le_mul_of_nonneg_left ((sA _ _).trans (mul_le_mul_of_nonneg_left q hb)) hd₁)) (size_nonneg _) (by positivity)
    have b3 : size (A t (s t) - A c (s t) - (t - c) • D (s t)) ≤ h ^ 2 / 8 * (d₂ * S) := by
      refine (sR t _).trans ?_
      have := sq_t t h1 h2
      calc (t - c) ^ 2 / 2 * d₂ * size (s t) ≤ h ^ 2 / 4 / 2 * d₂ * S := by gcongr
        _ = _ := by ring
    refine (size_sub _ _).trans ?_
    have := size_add (g t • A c (D (s t))) (A t (s t) - A c (s t) - (t - c) • D (s t))
    nlinarith
  have key := carried (y := y) (z := fun t => A c (y t) + f t) (a := c - h / 2) (b := t) (F := h ^ 2 / 8 * (2 * b * d₁ + d₂) * S) (by positivity) h1
      (fun r r1 r2 i => ?_) fun r r1 r2 => ?_
  · have e : s t - u t = y t + g t • D (s t) := by simp only [y]; abel
    have e0 : y (c - h / 2) = s (c - h / 2) - u (c - h / 2) := by simp only [y, g0, zero_smul, sub_zero]
    rw [e0] at key
    rw [e]
    refine (size_add _ _).trans (add_le_add key ?_)
    rw [size_smul, ag t h1 h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sD _).trans (mul_le_mul_of_nonneg_left (bs t h1 h2) hd₁)) (by have := sq_t t h1 h2; linarith)
  · have r2' := r2.trans h2
    refine (((hs r r1 r2' i).sub (hu r r1 r2' i)).sub ((hg r).mul (map_deriv D (hs r r1 r2') i))).congr_deriv ?_
    simp only [y, f, map_sub, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [add_dotProduct]
    have := (dot_le (f r) (y r)).trans (mul_le_mul_of_nonneg_right (bf r r1 (r2.trans h2)) (size_nonneg _))
    have := hA (y r)
    linarith

/-! ### A function near a point -/

/-- If the slope of `f` changes by `L|t - c|` at most, `f` is off its tangent by `L(t - c)²/2` at most. -/
lemma near_tangent {f f' : ℝ → ℝ} {L c a b : ℝ} (hf : ∀ t, a ≤ t → t ≤ b → HasDerivAt f (f' t) t) (hL : ∀ t, a ≤ t → t ≤ b → |f' t - f' c| ≤ L * |t - c|)
    (hac : a ≤ c) (hcb : c ≤ b)
    {t : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) : |f t - f c - (t - c) * f' c| ≤ L * (t - c) ^ 2 / 2 := by
  have right : ∀ {g g' : ℝ → ℝ} {b : ℝ}, (∀ t, 0 ≤ t → t ≤ b → HasDerivAt g (g' t) t) → (∀ t, 0 ≤ t → t ≤ b → |g' t - g' 0| ≤ L * t) → ∀ t, 0 ≤ t → t ≤ b →
      |g t - g 0 - t * g' 0| ≤ L * t ^ 2 / 2 := fun {g g' b} hg hl t h1 h2 => by
    have hd : ∀ t, 0 ≤ t → t ≤ b → HasDerivAt (fun t => g t - g 0 - t * g' 0) (g' t - g' 0) t := fun t h1 h2 => by
      have := ((hg t h1 h2).sub_const (g 0)).fun_sub ((hasDerivAt_id' t).mul_const (g' 0))
      exact this.congr_deriv (by ring)
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => g t - g 0 - t * g' 0) (f' := fun t => g' t - g' 0) (a := 0) (b := b)
      (B := fun t => L * t ^ 2 / 2) (B' := fun t => L * t) (fun t ht => (hd t ht.1 ht.2).continuousAt.continuousWithinAt)
          (fun t ht => (hd t ht.1 ht.2.le).hasDerivWithinAt)
      (by simp) (fun t => ?_) (fun t ht => hl t ht.1 ht.2.le) ⟨h1, h2⟩
    have := ((hasDerivAt_pow 2 t).const_mul L).div_const 2
    exact this.congr_deriv (by push_cast; ring)
  rcases le_total c t with h | h
  · have := right (g := fun s => f (c + s)) (g' := fun s => f' (c + s)) (b := b - c) (fun s hs1 hs2 => by
        have := (hf (c + s) (by linarith) (by linarith)).comp s ((hasDerivAt_id' s).const_add c)
        rwa [mul_one] at this) (fun s hs1 hs2 => by
        have := hL (c + s) (by linarith) (by linarith)
        rw [add_sub_cancel_left, abs_of_nonneg hs1] at this
        simpa using this) (t - c) (by linarith) (by linarith)
    simpa using this
  · have := right (g := fun s => f (c - s)) (g' := fun s => -f' (c - s)) (b := c - a) (fun s hs1 hs2 => by
        have := (hf (c - s) (by linarith) (by linarith)).comp s ((hasDerivAt_id' s).const_sub c)
        rwa [mul_neg, mul_one] at this) (fun s hs1 hs2 => by
        have := hL (c - s) (by linarith) (by linarith)
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hs1] at this
        rw [sub_zero, ← abs_neg]; simpa [sub_eq_add_neg, add_comm] using this) (c - t) (by linarith) (by linarith)
    rw [sub_zero, sub_sub_cancel] at this
    refine (le_of_eq ?_).trans (this.trans (le_of_eq (by ring)))
    congr 1; ring

end QMKitChecks.Adiabatic
