/-
The band index of the pump in `js/rice-mele.js`, worked out: the integral of the curvature of the lower band over all momenta and one cycle is 2π or 0.
-/
import QMKitChecks.PumpSteps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Why the pump carries a whole number

* `whole_cycle` : the integral of the curvature `d·(∂d/∂θ × ∂d/∂k)/2|d|³` over `k` and one cycle of `θ` is `2π` for `|b| < Δ` and 0 for `|b| > Δ`.

The proof writes the curvature as the turning of a phase. There are two ways to choose that phase, each with one place where it fails: where `v = w` at
`k = π`, below or above. For `|b| < Δ`
neither will do for all of the cycle, one half of it needs the one and the other half the other, and at the two changes, at `θ = 0` and `θ = π`, they differ by
how often `v + w e^{ik}` goes
round 0: not at all for `v > w`, once for `w > v`.
-/

namespace QMKitChecks.RiceMele

open Finset Matrix Adiabatic

/-- `d·(d' × w)/2|d|³`, for `w = ∂d/∂k`: what a slow drive carries besides the current of the lower level itself. -/
noncomputable def curved (d d' w : Fin 3 → ℝ) : ℝ := d ⬝ᵥ cross d' w / (2 * size d ^ 3)

variable (p : Setting)

/-- The curvature of the lower band over `k` and `θ`. -/
noncomputable def berry (k θ : ℝ) : ℝ := curved (field p k θ) (swing p k θ) (speed p k θ)

/-- The slope along `u` of the phase that goes with `ε = 1` or `ε = -1`. -/
noncomputable def gauge (ε : ℝ) (d u : Fin 3 → ℝ) : ℝ := -(ε * (d 0 * u 1 - d 1 * u 0)) / (2 * size d * (size d + ε * d 2))

/-- The slope of `gauge` when `d` and `u` change by `d'` and `u'`. -/
noncomputable def gauge' (ε : ℝ) (d u d' u' : Fin 3 → ℝ) : ℝ :=
  (-(ε * (d' 0 * u 1 + d 0 * u' 1 - (d' 1 * u 0 + d 1 * u' 0))) * (2 * size d * (size d + ε * d 2))
    + ε * (d 0 * u 1 - d 1 * u 0) * (2 * (d ⬝ᵥ d' / size d) * (size d + ε * d 2) + 2 * size d * (d ⬝ᵥ d' / size d + ε * d' 2))) /
        (2 * size d * (size d + ε * d 2)) ^ 2

lemma size_deriv {d : ℝ → Fin 3 → ℝ} {d' : Fin 3 → ℝ} {t : ℝ} (hd : ∀ i, HasDerivAt (fun t => d t i) (d' i) t) (h : size (d t) ≠ 0) :
    HasDerivAt (fun t => size (d t)) (d t ⬝ᵥ d' / size (d t)) t := by
  have h0 : d t ⬝ᵥ d t ≠ 0 := by rw [← size_sq]; exact pow_ne_zero 2 h
  refine ((dot_deriv hd hd).sqrt h0).congr_deriv ?_
  rw [dotProduct_comm d', size]; ring

lemma gauge_deriv {ε : ℝ} {d u : ℝ → Fin 3 → ℝ} {d' u' : Fin 3 → ℝ} {t : ℝ} (hd : ∀ i, HasDerivAt (fun t => d t i) (d' i) t)
    (hu : ∀ i, HasDerivAt (fun t => u t i) (u' i) t)
    (h : size (d t) ≠ 0) (h2 : size (d t) + ε * d t 2 ≠ 0) : HasDerivAt (fun t => gauge ε (d t) (u t)) (gauge' ε (d t) (u t) d' u') t := by
  have hN := size_deriv hd h
  have hP := ((((hd 0).fun_mul (hu 1)).fun_sub ((hd 1).fun_mul (hu 0))).const_mul ε).fun_neg
  have hQ := (hN.const_mul 2).fun_mul (hN.fun_add ((hd 2).const_mul ε))
  refine (hP.fun_div hQ (mul_ne_zero (mul_ne_zero two_ne_zero h) h2)).congr_deriv ?_
  rw [gauge']; ring

/-- **The curvature is the turning of either phase**: the slope along `k` of its slope along `θ`, less the other way round. `e` is the mixed slope, the same in
both. -/
lemma curved_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {d s u e : Fin 3 → ℝ} (hu : u 2 = 0) (h : size d ≠ 0) (h2 : size d + ε * d 2 ≠ 0) :
    gauge' ε d s u e - gauge' ε d u s e = curved d s u := by
  have hN : size d ^ 2 = d 0 * d 0 + d 1 * d 1 + d 2 * d 2 := by rw [size_sq, dot3]
  simp only [gauge', curved, dot3, cross_0, cross_1, cross_2, hu]
  generalize size d = N at *
  generalize d 0 = X at *
  generalize d 1 = Y at *
  generalize d 2 = z at *
  rcases hε with rfl | rfl
  · rw [one_mul] at h2
    field_simp
    linear_combination (-(2 * N + z) * (u 0 * s 1 - s 0 * u 1)) * hN
  · rw [neg_one_mul, ← sub_eq_add_neg] at h2
    rw [show N + -1 * z = N - z by ring]
    field_simp
    linear_combination ((2 * N - z) * (u 0 * s 1 - s 0 * u 1)) * hN

/-! ### Where the two phases are good -/

variable {p}

lemma size_field_pos (hp : p.Good) (hb : |p.b| ≠ p.Δ) (k θ : ℝ) : 0 < size (field p k θ) := by
  have h1 : 0 < gap p := lt_of_le_of_ne (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) fun h => hb ((gap_closes hp).1 h.symm)
  have := gap_least hp k θ
  linarith

/-- The phase with `ε` fails only where `d` points along the third axis, against `ε`. That takes `v = w`, so `cos θ = 0`. -/
lemma gauge_good (hp : p.Good) (hb : |p.b| ≠ p.Δ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℝ) {θ : ℝ} (hθ : Real.cos θ = 0 → 0 < ε * tilt p θ) :
    0 < size (field p k θ) + ε * field p k θ 2 := by
  have h0 := size_field_pos hp hb k θ
  have h1 : size (field p k θ) ^ 2 = field p k θ 0 ^ 2 + field p k θ 1 ^ 2 + (ε * field p k θ 2) ^ 2 := by
    rw [size_sq, dot3]; rcases hε with rfl | rfl <;> ring
  by_contra hc
  have h2 : size (field p k θ) ≤ -(ε * field p k θ 2) := by linarith
  have h3 : field p k θ 0 ^ 2 + field p k θ 1 ^ 2 = 0 := by
    have := pow_le_pow_left₀ h0.le h2 2
    rw [neg_sq] at this
    nlinarith [sq_nonneg (field p k θ 0), sq_nonneg (field p k θ 1)]
  have h4 : field p k θ 0 ^ 2 + field p k θ 1 ^ 2 = (inner p θ - outer p θ) ^ 2 + 2 * inner p θ * outer p θ * (1 + Real.cos k) := by
    rw [field_0, field_1]; linear_combination outer p θ ^ 2 * Real.sin_sq_add_cos_sq k
  have h5 := mul_nonneg (mul_nonneg (mul_nonneg two_pos.le (hops_nonneg hp θ).1) (hops_nonneg hp θ).2) (by linarith [Real.neg_one_le_cos k] : 0 ≤ 1 + Real.cos k)
  have h6 : inner p θ - outer p θ = 0 := by
    have : (inner p θ - outer p θ) ^ 2 = 0 := by nlinarith [sq_nonneg (inner p θ - outer p θ)]
    exact pow_eq_zero_iff two_ne_zero |>.1 this
  have h7 : Real.cos θ = 0 := by
    rw [inner, outer] at h6
    have : p.δ * Real.cos θ = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hp.δ_pos.ne'
  have := hθ h7
  rw [field_2] at hc
  linarith

/-! ### The whole of a strip -/

lemma cont_field (i : Fin 3) : Continuous fun q : ℝ × ℝ => field p q.2 q.1 i := by
  induction i using each <;> simp only [field_0, field_1, field_2, inner, outer, tilt] <;> fun_prop

lemma cont_swing (i : Fin 3) : Continuous fun q : ℝ × ℝ => swing p q.2 q.1 i := by
  induction i using each <;> simp only [swing, Matrix.cons_val] <;> fun_prop

lemma cont_speed (i : Fin 3) : Continuous fun q : ℝ × ℝ => speed p q.2 q.1 i := by
  induction i using each <;> simp only [speed_0, speed_1, speed_2, outer] <;> fun_prop

lemma cont_size : Continuous fun q : ℝ × ℝ => size (field p q.2 q.1) := by
  simp only [size, dot3]
  exact Real.continuous_sqrt.comp ((((cont_field 0).mul (cont_field 0)).add ((cont_field 1).mul (cont_field 1))).add ((cont_field 2).mul (cont_field 2)))

lemma cont_berry (hp : p.Good) (hb : |p.b| ≠ p.Δ) : Continuous fun q : ℝ × ℝ => berry p q.2 q.1 := by
  have h : ∀ q : ℝ × ℝ, 2 * size (field p q.2 q.1) ^ 3 ≠ 0 := fun q => by have := size_field_pos hp hb q.2 q.1; positivity
  have f := cont_field (p := p); have s := cont_swing (p := p); have w := cont_speed (p := p)
  have n : Continuous fun q : ℝ × ℝ => field p q.2 q.1 ⬝ᵥ cross (swing p q.2 q.1) (speed p q.2 q.1) := by
    simp only [dot3]
    exact (((f 0).mul (((s 1).mul (w 2)).sub ((s 2).mul (w 1)))).add ((f 1).mul (((s 2).mul (w 0)).sub ((s 0).mul (w 2))))).add
        ((f 2).mul (((s 0).mul (w 1)).sub ((s 1).mul (w 0))))
  exact n.div (continuous_const.mul (cont_size.pow 3)) h

lemma diff_gauge {ε : ℝ} {q : ℝ × ℝ} {u : ℝ × ℝ → Fin 3 → ℝ} (hu : ∀ i, DifferentiableAt ℝ (fun q => u q i) q) (h : size (field p q.2 q.1) ≠ 0)
    (h2 : size (field p q.2 q.1) + ε * field p q.2 q.1 2 ≠ 0) : DifferentiableAt ℝ (fun q : ℝ × ℝ => gauge ε (field p q.2 q.1) (u q)) q := by
  have f : ∀ i, DifferentiableAt ℝ (fun q : ℝ × ℝ => field p q.2 q.1 i) q := fun i => by
    induction i using each <;> simp only [field_0, field_1, field_2, inner, outer, tilt] <;> fun_prop
  have n : DifferentiableAt ℝ (fun q : ℝ × ℝ => size (field p q.2 q.1)) q := by
    have h0 : field p q.2 q.1 ⬝ᵥ field p q.2 q.1 ≠ 0 := by rw [← size_sq]; exact pow_ne_zero 2 h
    simp only [size, dot3] at h0 ⊢
    exact DifferentiableAt.sqrt ((((f 0).mul (f 0)).add ((f 1).mul (f 1))).add ((f 2).mul (f 2))) h0
  have a1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => -(ε * (field p q.2 q.1 0 * u q 1 - field p q.2 q.1 1 * u q 0))) q :=
      (((f 0).mul (hu 1)).sub ((f 1).mul (hu 0))).const_mul ε |>.neg
  have a2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => 2 * size (field p q.2 q.1) * (size (field p q.2 q.1) + ε * field p q.2 q.1 2)) q :=
      (n.const_mul 2).mul (n.add ((f 2).const_mul ε))
  have a3 := a2.fun_inv (mul_ne_zero (mul_ne_zero two_ne_zero h) h2)
  simp only [gauge, div_eq_mul_inv]
  exact a1.mul a3

/-- **The curvature over a strip** of the cycle on which one phase is good is what that phase turns by along `k` at the one end less at the other. -/
theorem strip (hp : p.Good) (hb : |p.b| ≠ p.Δ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {a b : ℝ} (hab : a ≤ b) (hθ : ∀ θ, a ≤ θ → θ ≤ b → Real.cos θ = 0 → 0 < ε * tilt p θ) :
    ∫ θ in a..b, ∫ k in -Real.pi..Real.pi, berry p k θ
      = (∫ k in -Real.pi..Real.pi, gauge ε (field p k a) (speed p k a)) - ∫ k in -Real.pi..Real.pi, gauge ε (field p k b) (speed p k b) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let F : ℝ × ℝ → ℝ := fun q => -gauge ε (field p q.2 q.1) (speed p q.2 q.1)
  let H : ℝ × ℝ → ℝ := fun q => gauge ε (field p q.2 q.1) (swing p q.2 q.1)
  have good : ∀ q ∈ Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi, size (field p q.2 q.1) ≠ 0 ∧ size (field p q.2 q.1) + ε * field p q.2 q.1 2 ≠ 0 := fun q hq => by
    rw [Set.uIcc_of_le hab] at hq
    exact ⟨(size_field_pos hp hb _ _).ne', (gauge_good hp hb hε q.2 (hθ q.1 hq.1.1 hq.1.2)).ne'⟩
  have dF : ∀ q ∈ Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi, DifferentiableAt ℝ F q := fun q hq =>
    (diff_gauge (u := fun q => speed p q.2 q.1) (fun i => by induction i using each <;> simp only [speed_0, speed_1, speed_2, outer] <;> fun_prop)
        (good q hq).1 (good q hq).2).neg
  have dH : ∀ q ∈ Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi, DifferentiableAt ℝ H q := fun q hq =>
    diff_gauge (u := fun q => swing p q.2 q.1) (fun i => by induction i using each <;> simp only [swing, Matrix.cons_val] <;> fun_prop) (good q hq).1 (good q hq).2
  have mix : ∀ k θ i, HasDerivAt (fun k => swing p k θ i) (whirl p k θ i) k := fun k θ i => by
    have hc := Real.hasDerivAt_cos k
    have hs := Real.hasDerivAt_sin k
    induction i using each
    · exact ((hc.const_sub 1).const_mul (-(p.δ * Real.sin θ))).congr_deriv (by simp [whirl])
    · exact (hs.const_mul (p.δ * Real.sin θ)).congr_deriv (by simp [whirl])
    · exact hasDerivAt_const _ _
  have sum : ∀ q ∈ Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi, fderiv ℝ F q (1, 0) + fderiv ℝ H q (0, 1) = berry p q.2 q.1 := fun q hq => by
    obtain ⟨g1, g2⟩ := good q hq
    have e1 : fderiv ℝ F q (1, 0) = -gauge' ε (field p q.2 q.1) (speed p q.2 q.1) (swing p q.2 q.1) (whirl p q.2 q.1) := by
      have c : HasDerivAt (fun θ : ℝ => (θ, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 := (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
      have c1 : HasDerivAt (fun θ => F (θ, q.2)) (fderiv ℝ F q (1, 0)) q.1 :=
        HasFDerivAt.comp_hasDerivAt (l := F) (f := fun θ => (θ, q.2)) q.1 (dF q hq).hasFDerivAt c
      have c2 : HasDerivAt (fun θ => F (θ, q.2)) _ q.1 :=
        (gauge_deriv (d := fun θ => field p q.2 θ) (u := fun θ => speed p q.2 θ) (fun i => swing_eq q.2 q.1 i) (fun i => (whirl_eq q.2 q.1 i).1) g1 g2).fun_neg
      exact c1.unique c2
    have e2 : fderiv ℝ H q (0, 1) = gauge' ε (field p q.2 q.1) (swing p q.2 q.1) (speed p q.2 q.1) (whirl p q.2 q.1) := by
      have c : HasDerivAt (fun k : ℝ => (q.1, k)) ((0 : ℝ), (1 : ℝ)) q.2 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
      have c1 : HasDerivAt (fun k => H (q.1, k)) (fderiv ℝ H q (0, 1)) q.2 :=
        HasFDerivAt.comp_hasDerivAt (l := H) (f := fun k => (q.1, k)) q.2 (dH q hq).hasFDerivAt c
      exact c1.unique (gauge_deriv (d := fun k => field p k q.1) (u := fun k => swing p k q.1) (fun i => speed_eq p q.2 q.1 i) (fun i => mix q.2 q.1 i) g1 g2)
    rw [e1, e2, neg_add_eq_sub, curved_eq hε rfl g1 g2, berry]
  have inside : ∀ q ∈ Set.Ioo (min a b) (max a b) ×ˢ Set.Ioo (min (-Real.pi) Real.pi) (max (-Real.pi) Real.pi),
      q ∈ Set.uIcc a b ×ˢ Set.uIcc (-Real.pi) Real.pi := fun q hq =>
    ⟨Set.Ioo_subset_Icc_self hq.1, Set.Ioo_subset_Icc_self hq.2⟩
  have key := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt F H (fderiv ℝ F) (fderiv ℝ H) a (-Real.pi) b Real.pi
    (fun q hq => (dF q hq).continuousAt.continuousWithinAt) (fun q hq => (dH q hq).continuousAt.continuousWithinAt)
    (fun q hq => (dF q (inside q hq)).hasFDerivAt) (fun q hq => (dH q (inside q hq)).hasFDerivAt) ?_
  swap
  · refine MeasureTheory.IntegrableOn.congr_fun (f := fun q : ℝ × ℝ => berry p q.2 q.1) ?_ (fun q hq => (sum q hq).symm) (measurableSet_uIcc.prod measurableSet_uIcc)
    exact (cont_berry hp hb).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
  have ends : ∀ θ, H (θ, Real.pi) = H (θ, -Real.pi) := fun θ => by simp only [H, field, swing, Real.cos_neg, Real.sin_neg, Real.sin_pi, neg_zero]
  have left : ∫ θ in a..b, ∫ k in -Real.pi..Real.pi, berry p k θ = ∫ θ in a..b, ∫ k in -Real.pi..Real.pi, fderiv ℝ F (θ, k) (1, 0) + fderiv ℝ H (θ, k) (0, 1) :=
    intervalIntegral.integral_congr fun θ hθ' => intervalIntegral.integral_congr fun k hk => (sum (θ, k) ⟨hθ', hk⟩).symm
  rw [left, key]
  simp only [ends, F, intervalIntegral.integral_neg]
  ring

/-! ### How often `v + w e^{ik}` goes round 0 -/

lemma round_cont {v w : ℝ} (h : ∀ k, (v + w * Real.cos k) ^ 2 + (w * Real.sin k) ^ 2 ≠ 0) :
    Continuous fun k => ((v + w * Real.cos k) * (w * Real.cos k) - w * Real.sin k * (-w * Real.sin k)) / ((v + w * Real.cos k) ^ 2 + (w * Real.sin k) ^ 2) := by
  have h1 : Continuous fun k => (v + w * Real.cos k) * (w * Real.cos k) - w * Real.sin k * (-w * Real.sin k) := by fun_prop
  have h2 : Continuous fun k => (v + w * Real.cos k) ^ 2 + (w * Real.sin k) ^ 2 := by fun_prop
  exact h1.div h2 h

/-- Not at all for `w < v`. -/
lemma round_none {v w : ℝ} (hw : 0 ≤ w) (h : w < v) :
    ∫ k in -Real.pi..Real.pi, ((v + w * Real.cos k) * (w * Real.cos k) - w * Real.sin k * (-w * Real.sin k)) /
        ((v + w * Real.cos k) ^ 2 + (w * Real.sin k) ^ 2) = 0 := by
  have hX : ∀ k, 0 < v + w * Real.cos k := fun k => by nlinarith [Real.neg_one_le_cos k]
  have hd : ∀ k ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt (fun k => Real.arctan (w * Real.sin k / (v + w * Real.cos k)))
      (((v + w * Real.cos k) * (w * Real.cos k) - w * Real.sin k * (-w * Real.sin k)) / ((v + w * Real.cos k) ^ 2 + (w * Real.sin k) ^ 2)) k := fun k _ => by
    have h1 := (((Real.hasDerivAt_sin k).const_mul w).fun_div (((Real.hasDerivAt_cos k).const_mul w).const_add v) (hX k).ne').arctan
    refine h1.congr_deriv ?_
    have := (hX k).ne'
    have h3 : (v + w * Real.cos k) ^ 2 + (w * Real.sin k) ^ 2 ≠ 0 := by have := hX k; positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · exact (round_cont fun k => by have := hX k; positivity).intervalIntegrable _ _

/-- Once for `v < w`. -/
lemma round_once {v w : ℝ} (hv : 0 ≤ v) (h : v < w) :
    ∫ k in -Real.pi..Real.pi, ((v + w * Real.cos k) * (w * Real.cos k) - w * Real.sin k * (-w * Real.sin k)) /
        ((v + w * Real.cos k) ^ 2 + (w * Real.sin k) ^ 2) = 2 * Real.pi := by
  have hX : ∀ k, 0 < w + v * Real.cos k := fun k => by nlinarith [Real.neg_one_le_cos k]
  have e : ∀ k, ((v + w * Real.cos k) * (w * Real.cos k) - w * Real.sin k * (-w * Real.sin k)) / ((v + w * Real.cos k) ^ 2 + (w * Real.sin k) ^ 2)
      = 1 - ((w + v * Real.cos k) * (v * Real.cos k) - v * Real.sin k * (-v * Real.sin k)) / ((w + v * Real.cos k) ^ 2 + (v * Real.sin k) ^ 2) := fun k => by
    have h1 : (v + w * Real.cos k) ^ 2 + (w * Real.sin k) ^ 2 = (w + v * Real.cos k) ^ 2 + (v * Real.sin k) ^ 2 := by
      linear_combination (w ^ 2 - v ^ 2) * Real.sin_sq_add_cos_sq k
    have h2 : (w + v * Real.cos k) ^ 2 + (v * Real.sin k) ^ 2 ≠ 0 := by have := hX k; positivity
    rw [h1, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h2]
    linear_combination w ^ 2 * Real.sin_sq_add_cos_sq k
  simp only [e]
  rw [intervalIntegral.integral_sub intervalIntegrable_const, round_none hv h, intervalIntegral.integral_const, smul_eq_mul]
  · ring
  · exact (round_cont fun k => by have := hX k; positivity).intervalIntegrable _ _

/-! ### A whole cycle -/

/-- The two phases differ by the turning of `v + w e^{ik}`, where that is not 0. -/
lemma gauges_apart (k θ : ℝ) (h1 : size (field p k θ) + field p k θ 2 ≠ 0) (h2 : size (field p k θ) - field p k θ 2 ≠ 0) (h : size (field p k θ) ≠ 0) :
    gauge (-1) (field p k θ) (speed p k θ) - gauge 1 (field p k θ) (speed p k θ)
      = ((inner p θ + outer p θ * Real.cos k) * (outer p θ * Real.cos k) - outer p θ * Real.sin k * (-outer p θ * Real.sin k)) /
          ((inner p θ + outer p θ * Real.cos k) ^ 2 + (outer p θ * Real.sin k) ^ 2) := by
  have hN : size (field p k θ) ^ 2 = field p k θ 0 * field p k θ 0 + field p k θ 1 * field p k θ 1 + field p k θ 2 * field p k θ 2 := by rw [size_sq, dot3]
  rw [← field_0, ← field_1, ← speed_1, ← speed_0]
  simp only [gauge]
  generalize size (field p k θ) = N at *
  generalize field p k θ 0 = X at *
  generalize field p k θ 1 = Y at *
  generalize field p k θ 2 = z at *
  have e : X ^ 2 + Y ^ 2 = (N + z) * (N - z) := by linear_combination -hN
  rw [e, show N + -1 * z = N - z by ring, one_mul]
  field_simp
  ring

lemma gauge_cont (hp : p.Good) (hb : |p.b| ≠ p.Δ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {θ : ℝ} (hθ : Real.cos θ = 0 → 0 < ε * tilt p θ) :
    Continuous fun k => gauge ε (field p k θ) (speed p k θ) :=
  continuous_iff_continuousAt.2 fun k => (gauge_deriv (d := fun k => field p k θ) (u := fun k => speed p k θ)
      (u' := ![-(outer p θ) * Real.cos k, outer p θ * -Real.sin k, 0]) (speed_eq p k θ) (fun i => by
    induction i using each
    · exact (Real.hasDerivAt_sin k).const_mul _
    · exact (Real.hasDerivAt_cos k).const_mul _
    · exact hasDerivAt_const _ _) (size_field_pos hp hb k θ).ne' (gauge_good hp hb hε k hθ).ne').continuousAt

lemma line_cont (hp : p.Good) (hb : |p.b| ≠ p.Δ) : Continuous fun θ => ∫ k in -Real.pi..Real.pi, berry p k θ :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun θ k => berry p k θ) (cont_berry hp hb) _ _

/-- **The index of the pump.** Over all momenta and one cycle forward the curvature of the lower band adds up to `2π` for `|b| < Δ`, where the loop goes round
the point at which the gap closes, and to
0 for `|b| > Δ`, where it does not. So `idealIndex` is right, for all parameters that `validate` lets through. -/
theorem whole_cycle (hp : p.Good) (hb : |p.b| ≠ p.Δ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ k in -Real.pi..Real.pi, berry p k θ = 2 * Real.pi * if |p.b| < p.Δ then 1 else 0 := by
  have hpi := Real.pi_pos
  have hΔ := hp.Δ_pos
  -- where cos θ = 0 on either half
  have up : ∀ θ, 0 ≤ θ → θ ≤ Real.pi → Real.cos θ = 0 → tilt p θ = p.b + p.Δ := fun θ h1 h2 h3 => by
    have h4 := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    have h5 := Real.sin_sq_add_cos_sq θ
    rw [h3] at h5
    have : Real.sin θ = 1 := by nlinarith
    rw [tilt, this]; ring
  have down : ∀ θ, Real.pi ≤ θ → θ ≤ 2 * Real.pi → Real.cos θ = 0 → tilt p θ = p.b - p.Δ := fun θ h1 h2 h3 => by
    have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - Real.pi) (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at h4
    have h5 := Real.sin_sq_add_cos_sq θ
    rw [h3] at h5
    have : Real.sin θ = -1 := by nlinarith
    rw [tilt, this]; ring
  have same : ∀ (ε k : ℝ), gauge ε (field p k (2 * Real.pi)) (speed p k (2 * Real.pi)) = gauge ε (field p k 0) (speed p k 0) := fun ε k => by
    simp only [field, speed, inner, outer, tilt, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  split_ifs with h
  · obtain ⟨b1, b2⟩ := abs_lt.1 h
    have g1 : ∀ θ, 0 ≤ θ → θ ≤ Real.pi → Real.cos θ = 0 → 0 < 1 * tilt p θ := fun θ h1 h2 h3 => by rw [up θ h1 h2 h3]; linarith
    have g2 : ∀ θ, Real.pi ≤ θ → θ ≤ 2 * Real.pi → Real.cos θ = 0 → 0 < -1 * tilt p θ := fun θ h1 h2 h3 => by rw [down θ h1 h2 h3]; linarith
    have s1 := strip hp hb (Or.inl rfl) hpi.le g1
    have s2 := strip hp hb (Or.inr rfl) (by linarith : Real.pi ≤ 2 * Real.pi) g2
    have j1 := (line_cont hp hb).intervalIntegrable (μ := MeasureTheory.volume) 0 Real.pi
    have j2 := (line_cont hp hb).intervalIntegrable (μ := MeasureTheory.volume) Real.pi (2 * Real.pi)
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2, s1, s2]
    simp only [same]
    have cut : ∀ θ, Real.sin θ = 0 → Real.cos θ ≠ 0 → (∫ k in -Real.pi..Real.pi, gauge (-1) (field p k θ) (speed p k θ))
        - (∫ k in -Real.pi..Real.pi, gauge 1 (field p k θ) (speed p k θ))
        = ∫ k in -Real.pi..Real.pi, ((inner p θ + outer p θ * Real.cos k) * (outer p θ * Real.cos k) - outer p θ * Real.sin k * (-outer p θ * Real.sin k)) /
          ((inner p θ + outer p θ * Real.cos k) ^ 2 + (outer p θ * Real.sin k) ^ 2) := fun θ _ hc => by
      have a1 : ∀ {ε : ℝ}, Real.cos θ = 0 → 0 < ε * tilt p θ := fun h => absurd h hc
      rw [← intervalIntegral.integral_sub ((gauge_cont hp hb (Or.inr rfl) a1).intervalIntegrable _ _) ((gauge_cont hp hb (Or.inl rfl) a1).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun k _ => ?_
      have b1 := gauge_good hp hb (Or.inl rfl) k (θ := θ) a1
      have b2 := gauge_good hp hb (Or.inr rfl) k (θ := θ) a1
      rw [one_mul] at b1
      rw [neg_one_mul, ← sub_eq_add_neg] at b2
      exact gauges_apart k θ b1.ne' b2.ne' (size_field_pos hp hb k θ).ne'
    have c0 := cut 0 Real.sin_zero (by rw [Real.cos_zero]; norm_num)
    have cp := cut Real.pi Real.sin_pi (by rw [Real.cos_pi]; norm_num)
    rw [round_none (hops_nonneg hp 0).2 (by rw [inner, outer, Real.cos_zero]; linarith [hp.δ_pos])] at c0
    rw [round_once (hops_nonneg hp Real.pi).1 (by rw [inner, outer, Real.cos_pi]; linarith [hp.δ_pos])] at cp
    linarith
  · have h' : p.Δ < |p.b| := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hb)
    have both : ∀ θ, 0 ≤ θ → θ ≤ 2 * Real.pi → Real.cos θ = 0 → tilt p θ = p.b + p.Δ ∨ tilt p θ = p.b - p.Δ := fun θ h1 h2 h3 => by
      rcases le_total θ Real.pi with h4 | h4
      · exact Or.inl (up θ h1 h4 h3)
      · exact Or.inr (down θ h4 h2 h3)
    rcases lt_abs.1 h' with h2 | h2
    · rw [strip hp hb (Or.inl rfl) (by linarith) fun θ a1 a2 a3 => by rcases both θ a1 a2 a3 with e | e <;> rw [e] <;> linarith]
      simp only [same]; ring
    · rw [strip hp hb (Or.inr rfl) (by linarith) fun θ a1 a2 a3 => by rcases both θ a1 a2 a3 with e | e <;> rw [e] <;> linarith]
      simp only [same]; ring

end QMKitChecks.RiceMele
