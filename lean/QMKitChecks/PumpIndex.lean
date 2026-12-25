/-
What a very slow cycle of the pump in `js/rice-mele.js` carries: a whole number, the one that `idealIndex` gives.
-/
import QMKitChecks.PumpWinding
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The index of the pump

* `slow_charge` : a Bloch vector under a slow drive stays with the lower level but for `C/T`, and carries the integral of the curvature `curved`, but for `C/T`.
* `lifted_slow` : what is in the upper band after the time `T` is `C/T²` at most.
* `slow_band` : for the momenta of the code the current of the lower level itself adds up to 0, for any number of them, so nothing grows with `T`.
* `pump_carries` : for enough momenta, a long enough cycle and short enough steps, what the code calls `q` after `M` cycles is as near as one likes to `M`
  times `idealIndex`.

`pump_carries` gives no numbers for how much is enough. A cycle of finite length need not keep to the index, and the lab does not say that it does.
-/

namespace QMKitChecks.RiceMele

open Finset Matrix Adiabatic
open scoped ContDiff

/-! ### A Bloch vector that is driven slowly -/

section slow
variable {d w : ℝ → Fin 3 → ℝ}

lemma smooth_size (hd : ∀ i, ContDiff ℝ ∞ fun τ => d τ i) (h0 : ∀ τ, size (d τ) ≠ 0) : ContDiff ℝ ∞ fun τ => size (d τ) := by
  have h : ContDiff ℝ ∞ fun τ => d τ ⬝ᵥ d τ := by
    simp only [dot3]
    exact (((hd 0).mul (hd 0)).add ((hd 1).mul (hd 1))).add ((hd 2).mul (hd 2))
  refine h.sqrt fun τ => ?_
  rw [← size_sq]; exact pow_ne_zero 2 (h0 τ)

lemma smooth_dot {u v : ℝ → Fin 3 → ℝ} (hu : ∀ i, ContDiff ℝ ∞ fun τ => u τ i) (hv : ∀ i, ContDiff ℝ ∞ fun τ => v τ i) : ContDiff ℝ ∞ fun τ => u τ ⬝ᵥ v τ := by
  simp only [dot3]; exact (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))

lemma smooth_cross {u v : ℝ → Fin 3 → ℝ} (hu : ∀ i, ContDiff ℝ ∞ fun τ => u τ i) (hv : ∀ i, ContDiff ℝ ∞ fun τ => v τ i) (i : Fin 3) : ContDiff ℝ ∞ fun τ =>
    cross (u τ) (v τ) i := by
  induction i using each
  · exact ((hu 1).mul (hv 2)).sub ((hu 2).mul (hv 1))
  · exact ((hu 2).mul (hv 0)).sub ((hu 0).mul (hv 2))
  · exact ((hu 0).mul (hv 1)).sub ((hu 1).mul (hv 0))

lemma smooth_slope {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) ∧ ∀ τ, HasDerivAt f (deriv f τ) τ :=
  ⟨(contDiff_infty_iff_deriv.1 h).2, fun τ => ((contDiff_infty_iff_deriv.1 h).1 τ).hasDerivAt⟩

lemma bounded {v : ℝ → Fin 3 → ℝ} (hv : ∀ i, ContDiff ℝ ∞ fun τ => v τ i) (M : ℝ) : ∃ K, 0 ≤ K ∧ ∀ τ, 0 ≤ τ → τ ≤ M → size (v τ) ≤ K := by
  have c : Continuous fun τ => size (v τ) := Real.continuous_sqrt.comp (smooth_dot hv hv).continuous
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M)).exists_bound_of_continuousOn c.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun τ h1 h2 => (le_abs_self _).trans ((hK τ ⟨h1, h2⟩).trans (le_max_left _ _))⟩

/-- `a = -(d × u)/2|d|²` solves `2 d × a = u`, but for the part of `u` along `d`. -/
noncomputable def answer (d u : Fin 3 → ℝ) : Fin 3 → ℝ := (-1 / (2 * size d ^ 2)) • cross d u

lemma answer_eq {d : Fin 3 → ℝ} (h : size d ≠ 0) (u : Fin 3 → ℝ) : pull d (answer d u) = u - (d ⬝ᵥ u / size d ^ 2) • d := by
  have hN : size d ^ 2 = d 0 * d 0 + d 1 * d 1 + d 2 * d 2 := by rw [size_sq, dot3]
  funext i
  rw [pull_apply, answer]
  generalize size d = N at *
  induction i using each <;> simp only [cross_0, cross_1, cross_2, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> field_simp
  · linear_combination (-u 0) * hN
  · linear_combination (-u 1) * hN
  · linear_combination (-u 2) * hN

lemma smooth_answer (hd : ∀ i, ContDiff ℝ ∞ fun τ => d τ i) (h0 : ∀ τ, size (d τ) ≠ 0) {u : ℝ → Fin 3 → ℝ} (hu : ∀ i, ContDiff ℝ ∞ fun τ => u τ i) (i : Fin 3) :
    ContDiff ℝ ∞ fun τ => answer (d τ) (u τ) i := by
  have h1 := smooth_size hd h0
  have : ContDiff ℝ ∞ fun τ => -1 / (2 * size (d τ) ^ 2) := contDiff_const.div (contDiff_const.mul (h1.pow 2)) fun τ => by have := h0 τ; positivity
  exact this.mul (smooth_cross hd hu i)

/-- **What a slow drive carries.** Let `s` start in the lower level and obey `s' = T · 2 d(τ) × s`, with a smooth `d` that is never 0. Then `s` stays with the
lower level but for `C/T`, and
`T ∫ s·w dτ` is `T` times the integral of `w` in the lower level itself, and the integral of `curved` besides, but for `C/T`. -/
theorem slow_charge (hd : ∀ i, ContDiff ℝ ∞ fun τ => d τ i) (hw : ∀ i, ContDiff ℝ ∞ fun τ => w τ i) (h0 : ∀ τ, size (d τ) ≠ 0) {d' : ℝ → Fin 3 → ℝ}
    (hd' : ∀ τ i, HasDerivAt (fun τ => d τ i) (d' τ i) τ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C, 0 ≤ C ∧ ∀ T, 0 < T → ∀ s : ℝ → Fin 3 → ℝ, s 0 = lowest (d 0) → (∀ τ, 0 ≤ τ → τ ≤ M → ∀ i, HasDerivAt (fun τ => s τ i) (T * pull (d τ) (s τ) i) τ) →
      (∀ τ, 0 ≤ τ → τ ≤ M → size (s τ - lowest (d τ)) ≤ C / T)
      ∧ |T * (∫ τ in (0 : ℝ)..M, s τ ⬝ᵥ w τ) - T * (∫ τ in (0 : ℝ)..M, lowest (d τ) ⬝ᵥ w τ) - ∫ τ in (0 : ℝ)..M, curved (d τ) (d' τ) (w τ)| ≤ C / T := by
  have smN := smooth_size hd h0
  have sn : ∀ i, ContDiff ℝ ∞ fun τ => lowest (d τ) i := fun i => (contDiff_const.div smN h0).mul (hd i)
  let n' : ℝ → Fin 3 → ℝ := fun τ i => deriv (fun τ => lowest (d τ) i) τ
  have hn' : ∀ τ i, HasDerivAt (fun τ => lowest (d τ) i) (n' τ i) τ := fun τ i => (smooth_slope (sn i)).2 τ
  have sn' : ∀ i, ContDiff ℝ ∞ fun τ => n' τ i := fun i => (smooth_slope (sn i)).1
  -- the slope of the lower level, by hand
  have en : ∀ τ i, n' τ i = deriv (fun τ => size (d τ)) τ / size (d τ) ^ 2 * d τ i - 1 / size (d τ) * d' τ i := fun τ i => by
    have h1 := (((smooth_slope smN).2 τ).fun_inv (h0 τ)).const_mul (-1) |>.fun_mul (hd' τ i)
    refine (hn' τ i).unique ((h1.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
    · have := h0 τ; field_simp; ring
    · simp only [lowest, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  have nn : ∀ τ, d τ ⬝ᵥ n' τ = 0 := fun τ => by
    have h1 : HasDerivAt (fun τ => lowest (d τ) ⬝ᵥ lowest (d τ)) (n' τ ⬝ᵥ lowest (d τ) + lowest (d τ) ⬝ᵥ n' τ) τ := dot_deriv (hn' τ) (hn' τ)
    have h2 : (fun τ => lowest (d τ) ⬝ᵥ lowest (d τ)) = fun _ => 1 := by
      funext τ
      rw [lowest, smul_dotProduct, dotProduct_smul, ← size_sq, smul_eq_mul, smul_eq_mul]; have := h0 τ; field_simp
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const τ (1 : ℝ))
    rw [dotProduct_comm (n' τ), lowest, smul_dotProduct, smul_eq_mul] at h3
    have h4 : -1 / size (d τ) ≠ 0 := div_ne_zero (by norm_num) (h0 τ)
    have : -1 / size (d τ) * (d τ ⬝ᵥ n' τ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h4
  have sX := smooth_answer hd h0 sn'
  have sa := smooth_answer hd h0 hw
  obtain ⟨K₀, k0, hK₀⟩ := bounded sX M
  obtain ⟨K₁, k1, hK₁⟩ := bounded (v := fun τ i => deriv (fun τ => answer (d τ) (n' τ) i) τ) (fun i => (smooth_slope (sX i)).1) M
  obtain ⟨L₀, l0, hL₀⟩ := bounded sa M
  obtain ⟨L₁, l1, hL₁⟩ := bounded (v := fun τ i => deriv (fun τ => answer (d τ) (w τ) i) τ) (fun i => (smooth_slope (sa i)).1) M
  obtain ⟨W, w0, hW⟩ := bounded hw M
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * K₀ + K₁ * M := ⟨_, rfl⟩
  have k2 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K + (M * W * K ^ 2 / 2 + 2 * K * L₀ + M * K * L₁), by positivity, fun T hT s hs0 hs => ?_⟩
  have pn : ∀ τ, pull (d τ) (lowest (d τ)) = 0 := fun τ => by
    funext i; rw [pull_apply, lowest]
    induction i using each <;> simp only [cross_0, cross_1, cross_2, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;> ring
  have near : ∀ τ, 0 ≤ τ → τ ≤ M → size (s τ - lowest (d τ)) ≤ K / T := fun τ h1 h2 => by
    have := follows (A := fun τ => pull (d τ)) (fun τ u => pull_dot _ _) hT (n := fun τ => lowest (d τ)) (X := fun τ => answer (d τ) (n' τ)) hs (fun τ _ _ => pn τ)
      (fun τ _ _ i => (hn' τ i).congr_deriv (by rw [answer_eq (h0 τ), nn, zero_div, zero_smul, sub_zero])) (fun τ _ _ i => (smooth_slope (sX i)).2 τ) hK₀ hK₁ h1 h2
    refine this.trans ?_
    simp only [hs0, sub_self, size_zero, zero_add]
    refine div_le_div_of_nonneg_right ?_ hT.le
    rw [hK]; have := mul_le_mul_of_nonneg_left h2 k1; linarith
  have extra : 0 ≤ M * W * K ^ 2 / 2 + 2 * K * L₀ + M * K * L₁ := by positivity
  refine ⟨fun τ h1 h2 => (near τ h1 h2).trans (div_le_div_of_nonneg_right (by linarith) hT.le), ?_⟩
  -- every state keeps the length 1
  have one : ∀ τ, 0 ≤ τ → τ ≤ M → s τ ⬝ᵥ s τ = 1 := fun τ h1 h2 => by
    have hz : ∀ τ, 0 ≤ τ → τ ≤ M → HasDerivAt (fun τ => s τ ⬝ᵥ s τ) 0 τ := fun τ h1 h2 => by
      refine (dot_deriv (u' := T • pull (d τ) (s τ)) (v' := T • pull (d τ) (s τ)) (hs τ h1 h2) (hs τ h1 h2)).congr_deriv ?_
      rw [dotProduct_comm (s τ), smul_dotProduct, show pull (d τ) (s τ) = (2 : ℝ) • cross (d τ) (s τ) from rfl, smul_dotProduct, cross_self_dot]; simp
    have := constant_of_has_deriv_right_zero (f := fun τ => s τ ⬝ᵥ s τ) (a := 0) (b := M) (fun τ ht => (hz τ ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun τ ht => (hz τ ht.1 ht.2.le).hasDerivWithinAt) τ ⟨h1, h2⟩
    simp only [hs0] at this
    rw [this, lowest, smul_dotProduct, dotProduct_smul, ← size_sq, smul_eq_mul, smul_eq_mul]; have := h0 0; field_simp
  let r : ℝ → Fin 3 → ℝ := fun τ => s τ - lowest (d τ)
  let a' : ℝ → Fin 3 → ℝ := fun τ i => deriv (fun τ => answer (d τ) (w τ) i) τ
  let Φ' : ℝ → ℝ := fun τ => (T • pull (d τ) (s τ) - n' τ) ⬝ᵥ answer (d τ) (w τ) + r τ ⬝ᵥ a' τ
  have hΦ : ∀ τ, 0 ≤ τ → τ ≤ M → HasDerivAt (fun τ => r τ ⬝ᵥ answer (d τ) (w τ)) (Φ' τ) τ := fun τ h1 h2 =>
    dot_deriv (fun i => (hs τ h1 h2 i).sub (hn' τ i)) fun i => (smooth_slope (sa i)).2 τ
  have point : ∀ τ, 0 ≤ τ → τ ≤ M → T * (s τ ⬝ᵥ w τ) - T * (lowest (d τ) ⬝ᵥ w τ) - curved (d τ) (d' τ) (w τ)
      = -(T * (lowest (d τ) ⬝ᵥ w τ) * (r τ ⬝ᵥ r τ) / 2) - Φ' τ + r τ ⬝ᵥ a' τ := fun τ h1 h2 => by
    have h := h0 τ
    have hN : size (d τ) ^ 2 = d τ 0 * d τ 0 + d τ 1 * d τ 1 + d τ 2 * d τ 2 := by rw [size_sq, dot3]
    have hS := one τ h1 h2
    have e1 : r τ ⬝ᵥ r τ = 2 + 2 / size (d τ) * (s τ ⬝ᵥ d τ) := by
      simp only [r, lowest, dot3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hS ⊢
      field_simp
      linear_combination (size (d τ) ^ 2) * hS - hN
    have e2 : curved (d τ) (d' τ) (w τ) = -(n' τ ⬝ᵥ answer (d τ) (w τ)) := by
      simp only [curved, answer, dot3, en, Pi.smul_apply, smul_eq_mul, cross_0, cross_1, cross_2]
      field_simp; ring
    have e3 : pull (d τ) (s τ) ⬝ᵥ answer (d τ) (w τ) = -(s τ ⬝ᵥ w τ) + (d τ ⬝ᵥ w τ) * (s τ ⬝ᵥ d τ) / size (d τ) ^ 2 := by
      have k1 : pull (d τ) (s τ) ⬝ᵥ answer (d τ) (w τ) = -(s τ ⬝ᵥ pull (d τ) (answer (d τ) (w τ))) := by
        simp only [dot3, pull_apply, cross_0, cross_1, cross_2]; ring
      rw [k1, answer_eq h, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    have e4 : lowest (d τ) ⬝ᵥ w τ = -(d τ ⬝ᵥ w τ) / size (d τ) := by rw [lowest, smul_dotProduct, smul_eq_mul]; ring
    have e5 : Φ' τ = T * (pull (d τ) (s τ) ⬝ᵥ answer (d τ) (w τ)) - n' τ ⬝ᵥ answer (d τ) (w τ) + r τ ⬝ᵥ a' τ := by
      simp only [Φ']; rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [e5, e1, e2, e3, e4]
    field_simp; ring
  have cs : ∀ i, ContinuousOn (fun τ => s τ i) (Set.uIcc 0 M) := fun i => by
    rw [Set.uIcc_of_le hM]; exact fun τ ht => (hs τ ht.1 ht.2 i).continuousAt.continuousWithinAt
  have dotc : ∀ {u v : ℝ → Fin 3 → ℝ}, (∀ i, ContinuousOn (fun τ => u τ i) (Set.uIcc 0 M)) → (∀ i, ContinuousOn (fun τ => v τ i) (Set.uIcc 0 M)) →
      ContinuousOn (fun τ => u τ ⬝ᵥ v τ) (Set.uIcc 0 M) := fun {u v} hu hv => by
    simp only [dot3]; exact (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))
  have crossc : ∀ i, ContinuousOn (fun τ => pull (d τ) (s τ) i) (Set.uIcc 0 M) := fun i => by
    have hc := fun i => (hd i).continuous.continuousOn (s := Set.uIcc 0 M)
    simp only [pull_apply]
    induction i using each
    · exact continuousOn_const.mul (((hc 1).mul (cs 2)).sub ((hc 2).mul (cs 1)))
    · exact continuousOn_const.mul (((hc 2).mul (cs 0)).sub ((hc 0).mul (cs 2)))
    · exact continuousOn_const.mul (((hc 0).mul (cs 1)).sub ((hc 1).mul (cs 0)))
  have cr : ∀ i, ContinuousOn (fun τ => r τ i) (Set.uIcc 0 M) := fun i => (cs i).sub (sn i).continuous.continuousOn
  have ca' : ∀ i, ContinuousOn (fun τ => a' τ i) (Set.uIcc 0 M) := fun i => (smooth_slope (sa i)).1.continuous.continuousOn
  have cw : ∀ i, ContinuousOn (fun τ => w τ i) (Set.uIcc 0 M) := fun i => (hw i).continuous.continuousOn
  have cn : ∀ i, ContinuousOn (fun τ => lowest (d τ) i) (Set.uIcc 0 M) := fun i => (sn i).continuous.continuousOn
  have cΦ : ContinuousOn Φ' (Set.uIcc 0 M) := (dotc (fun i => (continuousOn_const.mul (crossc i)).sub (sn' i).continuous.continuousOn) fun i =>
      (sa i).continuous.continuousOn).add (dotc cr ca')
  have cc : ContinuousOn (fun τ => curved (d τ) (d' τ) (w τ)) (Set.uIcc 0 M) := by
    have : ∀ i, ContDiff ℝ ∞ fun τ => d' τ i := fun i => by
      have e : (fun τ => d' τ i) = deriv fun τ => d τ i := by funext τ; exact (hd' τ i).deriv.symm
      rw [e]; exact (smooth_slope (hd i)).1
    exact ((smooth_dot hd fun i => smooth_cross this hw i).div (contDiff_const.mul (smN.pow 3)) fun τ => by have := h0 τ; positivity).continuous.continuousOn
  have ftc : ∫ τ in (0 : ℝ)..M, Φ' τ = r M ⬝ᵥ answer (d M) (w M) - r 0 ⬝ᵥ answer (d 0) (w 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ ht => by rw [Set.uIcc_of_le hM] at ht; exact hΦ τ ht.1 ht.2) cΦ.intervalIntegrable
  have i1 : IntervalIntegrable (fun τ => T * (s τ ⬝ᵥ w τ)) MeasureTheory.volume 0 M := ContinuousOn.intervalIntegrable (continuousOn_const.mul (dotc cs cw))
  have i2 : IntervalIntegrable (fun τ => T * (lowest (d τ) ⬝ᵥ w τ)) MeasureTheory.volume 0 M := ContinuousOn.intervalIntegrable (continuousOn_const.mul (dotc cn cw))
  have whole : T * (∫ τ in (0 : ℝ)..M, s τ ⬝ᵥ w τ) - T * (∫ τ in (0 : ℝ)..M, lowest (d τ) ⬝ᵥ w τ) - ∫ τ in (0 : ℝ)..M, curved (d τ) (d' τ) (w τ)
      = (∫ τ in (0 : ℝ)..M, (-(T * (lowest (d τ) ⬝ᵥ w τ) * (r τ ⬝ᵥ r τ) / 2) + r τ ⬝ᵥ a' τ)) - ∫ τ in (0 : ℝ)..M, Φ' τ := by
    have j3 : ContinuousOn (fun τ => -(T * (lowest (d τ) ⬝ᵥ w τ) * (r τ ⬝ᵥ r τ) / 2) + r τ ⬝ᵥ a' τ) (Set.uIcc 0 M) :=
      ((((continuousOn_const.mul (dotc cn cw)).mul (dotc cr cr)).div_const 2).neg).add (dotc cr ca')
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i1 i2,
        ← intervalIntegral.integral_sub (i1.sub i2) cc.intervalIntegrable,
      ← intervalIntegral.integral_sub j3.intervalIntegrable cΦ.intervalIntegrable]
    refine intervalIntegral.integral_congr fun τ ht => ?_
    rw [Set.uIcc_of_le hM] at ht
    have := point τ ht.1 ht.2
    linarith
  have nsize : ∀ τ, size (lowest (d τ)) ≤ 1 := fun τ => lowest_size _
  have b1 : |∫ τ in (0 : ℝ)..M, (-(T * (lowest (d τ) ⬝ᵥ w τ) * (r τ ⬝ᵥ r τ) / 2) + r τ ⬝ᵥ a' τ)| ≤ (T * W * (K / T) ^ 2 / 2 + K / T * L₁) * |M - 0| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ ht => ?_
    rw [Set.uIoc_of_le hM] at ht
    rw [Real.norm_eq_abs]
    have h1 := near τ ht.1.le ht.2
    have h2 := hW τ ht.1.le ht.2
    have h3 := hL₁ τ ht.1.le ht.2
    refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_dot_le _ _).trans (mul_le_mul h1 h3 (size_nonneg _) (by positivity))))
    rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos hT, abs_of_pos (two_pos : (0 : ℝ) < 2), ← size_sq, abs_of_nonneg (sq_nonneg (size (r τ)))]
    have h4 : |lowest (d τ) ⬝ᵥ w τ| ≤ W := (abs_dot_le _ _).trans ((mul_le_mul (nsize τ) h2 (size_nonneg _) zero_le_one).trans (le_of_eq (one_mul _)))
    have h5 : size (r τ) ^ 2 ≤ (K / T) ^ 2 := pow_le_pow_left₀ (size_nonneg _) h1 2
    gcongr
  have b2 : |r M ⬝ᵥ answer (d M) (w M) - r 0 ⬝ᵥ answer (d 0) (w 0)| ≤ K / T * L₀ + K / T * L₀ := by
    refine (abs_sub _ _).trans (add_le_add ((abs_dot_le _ _).trans ?_) ((abs_dot_le _ _).trans ?_))
    · exact mul_le_mul (near M hM le_rfl) (hL₀ M hM le_rfl) (size_nonneg _) (by positivity)
    · exact mul_le_mul (near 0 le_rfl hM) (hL₀ 0 le_rfl hM) (size_nonneg _) (by positivity)
  rw [whole, ftc]
  refine (abs_sub _ _).trans ((add_le_add b1 b2).trans ?_)
  rw [sub_zero, abs_of_nonneg hM]
  have : (T * W * (K / T) ^ 2 / 2 + K / T * L₁) * M + (K / T * L₀ + K / T * L₀) = (M * W * K ^ 2 / 2 + 2 * K * L₀ + M * K * L₁) / T := by field_simp; ring
  rw [this]
  exact div_le_div_of_nonneg_right (by linarith) hT.le

end slow

/-! ### The band -/

variable {p : Setting}

/-- What is in the upper level is a quarter of the squared distance from the lower one. -/
lemma lifted_eq {s d : Fin 3 → ℝ} (hs : size s = 1) (hd : 1e-12 < size d) : lifted s d = size (s - lowest d) ^ 2 / 4 := by
  have h0 : size d ≠ 0 := (lt_trans (by norm_num) hd).ne'
  have h1 : size s ^ 2 = s 0 * s 0 + s 1 * s 1 + s 2 * s 2 := by rw [size_sq, dot3]
  have h2 : size d ^ 2 = d 0 * d 0 + d 1 * d 1 + d 2 * d 2 := by rw [size_sq, dot3]
  rw [hs] at h1
  rw [lifted, ite_eq_left hd, size_sq, lowest, dot3, dot3]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  generalize size d = N at *
  field_simp
  linear_combination (2 * N ^ 2) * h1 + 2 * h2

/-- The sum over the momenta of the code of anything that is odd in `k`, and 0 at `-π`, is 0. -/
lemma odd_sum {g : ℝ → ℝ} (h1 : ∀ k, g (-k) = -g k) (h2 : g (-Real.pi) = 0) (nk : ℕ) : ∑ j, g (momentum nk j) = 0 := by
  rcases nk with _ | m
  · simp
  have e : ∑ j, g (momentum (m + 1) j) = ∑ j ∈ range (m + 1), g (-Real.pi + 2 * Real.pi * (j : ℕ) / ((m + 1 : ℕ) : ℝ)) :=
    Fin.sum_univ_eq_sum_range (fun j => g (-Real.pi + 2 * Real.pi * (j : ℕ) / ((m + 1 : ℕ) : ℝ))) (m + 1)
  rw [e, sum_range_succ', Nat.cast_zero, mul_zero, zero_div, add_zero, h2, add_zero]
  have r := sum_range_reflect (fun j => g (-Real.pi + 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) m
  have n : ∑ j ∈ range m, g (-Real.pi + 2 * Real.pi * ((m - 1 - j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) = ∑ j ∈ range m,
      -g (-Real.pi + 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
    sum_congr rfl fun j hj => by
      have hj' := mem_range.1 hj
      have c : ((m - 1 - j + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) := by
        rw [eq_sub_iff_add_eq, ← Nat.cast_add]; congr 1; omega
      have h0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [← h1, c]; congr 1; field_simp; ring
  rw [n, sum_neg_distrib] at r
  linarith

/-- **The lower level itself carries nothing**, at every `θ`: `Σ_k s·∂H/∂k` over the momenta of the code is 0 there, for any number of them. -/
theorem slow_band (θ : ℝ) (nk : ℕ) : ∑ j, lowest (field p (momentum nk j) θ) ⬝ᵥ speed p (momentum nk j) θ = 0 := by
  have e : ∀ k, lowest (field p k θ) ⬝ᵥ speed p k θ = inner p θ * outer p θ * Real.sin k / √(bowl p (Real.sin θ) + 2 * inner p θ * outer p θ
      * (1 + Real.cos k)) := fun k => by
    have : size (field p k θ) = √(bowl p (Real.sin θ) + 2 * inner p θ * outer p θ * (1 + Real.cos k)) := by rw [← field_sq, Real.sqrt_sq (size_nonneg _)]
    rw [lowest, smul_dotProduct, dot3, this, smul_eq_mul, field_0, field_1, field_2, speed_0, speed_1, speed_2]; ring
  simp only [e]
  exact odd_sum (g := fun k => inner p θ * outer p θ * Real.sin k / √(bowl p (Real.sin θ) + 2 * inner p θ * outer p θ * (1 + Real.cos k)))
    (fun k => by rw [Real.sin_neg, Real.cos_neg]; ring) (by rw [Real.sin_neg, Real.sin_pi]; simp) nk

/-- The mean over the momenta of the code tends to the mean over the band. -/
lemma mean_tends {F : ℝ → ℝ} (hF : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ nk, n₀ ≤ nk → |(∑ j, F (momentum nk j)) / nk - (∫ k in -Real.pi..Real.pi, F k) / (2 * Real.pi)| ≤ ε := by
  have hpi := Real.pi_pos
  obtain ⟨δ, hδ, H⟩ := Metric.uniformContinuousOn_iff_le.1 ((isCompact_Icc (a := -Real.pi) (b := Real.pi)).uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  have hn0 : (0 : ℝ) < n₀ := lt_trans (by positivity) hn₀
  refine ⟨n₀, by exact_mod_cast hn0, fun nk hnk => ?_⟩
  have hN : (0 : ℝ) < nk := lt_of_lt_of_le hn0 (by exact_mod_cast hnk)
  let x : ℕ → ℝ := fun i => -Real.pi + 2 * Real.pi * i / nk
  have step : ∀ i, x (i + 1) = x i + 2 * Real.pi / nk := fun i => by simp only [x]; push_cast; ring
  have small : 2 * Real.pi / nk ≤ δ := by
    rw [div_le_iff₀ hN]; rw [div_lt_iff₀ hδ] at hn₀
    have : (n₀ : ℝ) ≤ nk := by exact_mod_cast hnk
    nlinarith
  have hw : 0 < 2 * Real.pi / nk := by positivity
  have whole : ∫ k in -Real.pi..Real.pi, F k = ∑ i ∈ range nk, ∫ k in x i..x (i + 1), F k := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun i _ => hF.intervalIntegrable _ _]
    congr 1
    · simp [x]
    · simp only [x]; field_simp; ring
  have one : ∀ i ∈ range nk, |(∫ k in x i..x (i + 1), F k) - 2 * Real.pi / nk * F (x i)| ≤ ε * (2 * Real.pi / nk) := fun i hi => by
    have hi' : ((i : ℕ) : ℝ) + 1 ≤ nk := by exact_mod_cast mem_range.1 hi
    have x0 : -Real.pi ≤ x i := by simp only [x]; have : 0 ≤ 2 * Real.pi * i / nk := by positivity
                                   linarith
    have x1 : x (i + 1) ≤ Real.pi := by
      have : 2 * Real.pi * (i + 1) / nk ≤ 2 * Real.pi := by rw [div_le_iff₀ hN]; nlinarith
      simp only [x]; push_cast; linarith
    have e : (∫ k in x i..x (i + 1), F k) - 2 * Real.pi / nk * F (x i) = ∫ k in x i..x (i + 1), (F k - F (x i)) := by
      rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, step]; ring
    rw [e, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun k hk => ?_).trans (le_of_eq ?_)
    · rw [Set.uIoc_of_le (by rw [step]; linarith), step] at hk
      rw [step] at x1
      exact H k ⟨by linarith [hk.1], by linarith [hk.2]⟩ (x i) ⟨x0, by linarith⟩ (by rw [Real.dist_eq, abs_of_pos (by linarith [hk.1])]; linarith [hk.2])
    · rw [step, add_sub_cancel_left, abs_of_pos hw]
  have e : ∑ j, F (momentum nk j) = ∑ i ∈ range nk, F (x i) := Fin.sum_univ_eq_sum_range (fun i => F (x i)) nk
  have key : |(∫ k in -Real.pi..Real.pi, F k) - 2 * Real.pi / nk * ∑ i ∈ range nk, F (x i)| ≤ ε * (2 * Real.pi) := by
    rw [whole, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum one).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  rw [e, abs_sub_comm]
  have : (∫ k in -Real.pi..Real.pi, F k) / (2 * Real.pi) - (∑ i ∈ range nk, F (x i)) / nk
      = ((∫ k in -Real.pi..Real.pi, F k) - 2 * Real.pi / nk * ∑ i ∈ range nk, F (x i)) / (2 * Real.pi) := by
    field_simp
  rw [this, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_iff₀ (by positivity)]
  exact key

/-- `idealIndex`, where it is not null: `dir` is 1 forward and -1 in reverse. -/
noncomputable def ideal (p : Setting) (dir : ℤ) : ℤ := if |p.b| < p.Δ then dir else 0

lemma line_cont' (hp : p.Good) (hb : |p.b| ≠ p.Δ) (k : ℝ) : Continuous fun θ => berry p k θ :=
  Continuous.comp (g := fun q : ℝ × ℝ => berry p q.2 q.1) (f := fun θ : ℝ => (θ, k)) (cont_berry hp hb) (by fun_prop)

lemma both_cont (hp : p.Good) (hb : |p.b| ≠ p.Δ) : Continuous fun q : ℝ × ℝ => berry p q.1 q.2 :=
  Continuous.comp (g := fun q : ℝ × ℝ => berry p q.2 q.1) (f := fun q : ℝ × ℝ => (q.2, q.1)) (cont_berry hp hb) (by fun_prop)

/-- `m` cycles, forward or back, are `m` times one. -/
lemma berry_turns (hp : p.Good) (hb : |p.b| ≠ p.Δ) (m : ℤ) (k : ℝ) : ∫ θ in (0 : ℝ)..m * (2 * Real.pi), berry p k θ = m * ∫ θ in (0 : ℝ)..2 * Real.pi,
    berry p k θ := by
  have per : Function.Periodic (fun θ => berry p k θ) (2 * Real.pi) := fun θ => by
    simp only [berry, field, swing, speed, inner, outer, tilt, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have := per.intervalIntegral_add_zsmul_eq m 0 fun a b => (line_cont' hp hb k).intervalIntegrable a b
  rwa [zero_add, zero_add, zsmul_eq_mul, zsmul_eq_mul] at this

lemma berry_swap (hp : p.Good) (hb : |p.b| ≠ p.Δ) :
    ∫ k in -Real.pi..Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi, berry p k θ = 2 * Real.pi * if |p.b| < p.Δ then 1 else 0 := by
  rw [← whole_cycle hp hb]
  exact MeasureTheory.intervalIntegral_intervalIntegral_swap
    ((both_cont hp hb).continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc) |>.mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

/-- The mean of the curvature over the momenta of the code, over `m` cycles, tends to `m` times the index. -/
lemma cycles_mean (hp : p.Good) (hb : |p.b| ≠ p.Δ) (m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ nk, n₀ ≤ nk → |(∑ j, ∫ θ in (0 : ℝ)..m * (2 * Real.pi), berry p (momentum nk j) θ) / nk - m * if |p.b| < p.Δ then 1 else 0| ≤ ε := by
  have hF : Continuous fun k => ∫ θ in (0 : ℝ)..2 * Real.pi, berry p k θ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k θ => berry p k θ) (both_cont hp hb) _ _
  obtain ⟨n₀, h0, H⟩ := mean_tends hF (ε := ε / (|(m : ℝ)| + 1)) (by positivity)
  refine ⟨n₀, h0, fun nk hnk => ?_⟩
  have h1 := H nk hnk
  have h2 : 2 * Real.pi ≠ 0 := by positivity
  rw [berry_swap hp hb, mul_div_cancel_left₀ _ h2] at h1
  have e : ∑ j, ∫ θ in (0 : ℝ)..m * (2 * Real.pi), berry p (momentum nk j) θ = m * ∑ j, ∫ θ in (0 : ℝ)..2 * Real.pi, berry p (momentum nk j) θ := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => berry_turns hp hb m _
  rw [e, mul_div_assoc, ← mul_sub, abs_mul]
  refine (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (m : ℝ)]

/-! ### From the motion to the index -/

/-- One momentum: after `M` cycles of the time `T` each, forward or back, the Bloch vector is with the lower level but for `C/T`, and what it carries is what
the lower level itself would, and the
curvature along its way, but for `C/T`. -/
lemma one_momentum (hp : p.Good) (hb : |p.b| ≠ p.Δ) (dir : ℤ) (M : ℕ) (k : ℝ) : ∃ C, 0 ≤ C ∧ ∀ T, 0 < T → ∀ s, Motion p (dir * (2 * Real.pi) / T) k (M * T) s →
    size (s (M * T) - lowest (field p k (dir * (2 * Real.pi) / T * (M * T)))) ≤ C / T
    ∧ |(∫ t in (0 : ℝ)..M * T, s t ⬝ᵥ speed p k (dir * (2 * Real.pi) / T * t)) - T
        * (∫ τ in (0 : ℝ)..M, lowest (field p k (dir * (2 * Real.pi) * τ)) ⬝ᵥ speed p k (dir * (2 * Real.pi) * τ))
      - ∫ θ in (0 : ℝ)..(dir * M : ℤ) * (2 * Real.pi), berry p k θ| ≤ C / T := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = dir * (2 * Real.pi) := ⟨_, rfl⟩
  simp only [← hc]
  have sf : ∀ i, ContDiff ℝ ∞ fun τ : ℝ => field p k (c * τ) i := fun i => by
    induction i using each <;> simp only [field_0, field_1, field_2, inner, outer, tilt] <;> fun_prop
  have sw : ∀ i, ContDiff ℝ ∞ fun τ : ℝ => speed p k (c * τ) i := fun i => by
    induction i using each <;> simp only [speed_0, speed_1, speed_2, outer] <;> fun_prop
  have hd : ∀ (τ : ℝ) i, HasDerivAt (fun τ => field p k (c * τ) i) ((c • swing p k (c * τ)) i) τ := fun τ i => by
    have := HasDerivAt.comp (h₂ := fun θ => field p k θ i) (h := fun τ => c * τ) τ (swing_eq k (c * τ) i) ((hasDerivAt_id' τ).const_mul c)
    exact this.congr_deriv (by rw [Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨C, hC, H⟩ := slow_charge (d := fun τ => field p k (c * τ)) (w := fun τ => speed p k (c * τ)) sf sw (fun τ => (size_field_pos hp hb k _).ne') hd
      (Nat.cast_nonneg M)
  refine ⟨C, hC, fun T hT s hs => ?_⟩
  have mv : ∀ τ : ℝ, 0 ≤ τ → τ ≤ M → ∀ i, HasDerivAt (fun τ => s (T * τ) i) (T * pull (field p k (c * τ)) (s (T * τ)) i) τ := fun τ h1 h2 i => by
    have h3 := hs.moves (T * τ) (by positivity) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 hT.le) i
    rw [show c / T * (T * τ) = c * τ by field_simp] at h3
    have := HasDerivAt.comp (h₂ := fun t => s t i) (h := fun τ => T * τ) τ h3 ((hasDerivAt_id' τ).const_mul T)
    exact this.congr_deriv (by ring)
  obtain ⟨h1, h2⟩ := H T hT (fun τ => s (T * τ)) (by simp only [mul_zero]; exact hs.start) mv
  have e1 : T * (∫ τ in (0 : ℝ)..M, s (T * τ) ⬝ᵥ speed p k (c * τ)) = ∫ t in (0 : ℝ)..M * T, s t ⬝ᵥ speed p k (c / T * t) := by
    have := intervalIntegral.mul_integral_comp_mul_left (f := fun t => s t ⬝ᵥ speed p k (c / T * t)) (a := 0) (b := M) T
    rw [mul_zero, mul_comm T (M : ℝ)] at this
    rw [← this]
    refine congrArg _ (intervalIntegral.integral_congr fun τ _ => ?_)
    simp only [show c / T * (T * τ) = c * τ by field_simp]
  have e2 : ∫ τ in (0 : ℝ)..M, curved (field p k (c * τ)) (c • swing p k (c * τ)) (speed p k (c * τ)) = ∫ θ in (0 : ℝ)..(dir * M : ℤ) * (2 * Real.pi),
      berry p k θ := by
    have := intervalIntegral.mul_integral_comp_mul_left (f := fun θ => berry p k θ) (a := 0) (b := M) c
    rw [mul_zero, show c * (M : ℝ) = (dir * M : ℤ) * (2 * Real.pi) by rw [hc]; push_cast; ring] at this
    rw [← this, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [berry, curved, dot3, cross_0, cross_1, cross_2, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1, e2] at h2
  refine ⟨?_, h2⟩
  have := h1 M (Nat.cast_nonneg M) le_rfl
  rwa [mul_comm T, show c * (M : ℝ) = c / T * (M * T) by field_simp] at this

/-- The motion exists for every momentum. -/
lemma motion_exists (hp : p.Good) (r k : ℝ) {T : ℝ} (hT : 0 ≤ T) : ∃ s, Motion p r k T s := by
  have hD : 0 ≤ D p := Real.sqrt_nonneg _
  obtain ⟨s, h0, h1⟩ := motion (A := fun t => pull (field p k (r * t))) (B := 2 * D p) (by positivity) (fun t u => pull_dot _ u)
    (fun t u => (pull_size _ u).trans (mul_le_mul_of_nonneg_right (by linarith [field_size hp k (r * t)]) (size_nonneg _))) (fun u i => by
      have f : ∀ i, Continuous fun t => field p k (r * t) i := fun i => by
        induction i using each <;> simp only [field_0, field_1, field_2, inner, outer, tilt] <;> fun_prop
      simp only [pull_apply]
      induction i using each
      · exact continuous_const.mul (((f 1).mul continuous_const).sub ((f 2).mul continuous_const))
      · exact continuous_const.mul (((f 2).mul continuous_const).sub ((f 0).mul continuous_const))
      · exact continuous_const.mul (((f 0).mul continuous_const).sub ((f 1).mul continuous_const))) (lowest (field p k 0)) hT
  exact ⟨s, h0, h1⟩

/-- **What a slow cycle leaves in the upper band falls like `1/T²`**, for each momentum: after `M` cycles of the time `T` each it is `C/T²` at most, with a `C`
that does not depend on `T`. -/
theorem lifted_slow (hp : p.Good) (hb : |p.b| ≠ p.Δ) (dir : ℤ) (M : ℕ) (k : ℝ) (h0 : 2e-12 < gap p) : ∃ C, 0 ≤ C ∧ ∀ T, 0 < T → ∀ s,
    Motion p (dir * (2 * Real.pi) / T) k (M * T) s →
    lifted (s (M * T)) (field p k (dir * (2 * Real.pi) / T * (M * T))) ≤ C / T ^ 2 := by
  obtain ⟨C, hC, H⟩ := one_momentum hp hb dir M k
  refine ⟨C ^ 2 / 4, by positivity, fun T hT s hs => ?_⟩
  have big : ∀ θ, 1e-12 < size (field p k θ) := fun θ => by have := gap_least hp k θ; linarith
  have one : size (s (M * T)) = 1 := by
    have hz : ∀ t, 0 ≤ t → t ≤ M * T → HasDerivAt (fun t => s t ⬝ᵥ s t) 0 t := fun t h1 h2 => by
      refine (dot_deriv (hs.moves t h1 h2) (hs.moves t h1 h2)).congr_deriv ?_
      have : pull (field p k (dir * (2 * Real.pi) / T * t)) (s t) ⬝ᵥ s t = 0 := by
        rw [show pull (field p k (dir * (2 * Real.pi) / T * t)) (s t) = (2 : ℝ) • cross _ (s t) from rfl, smul_dotProduct, cross_self_dot, smul_zero]
      have e := dotProduct_comm (s t) (pull (field p k (dir * (2 * Real.pi) / T * t)) (s t))
      exact (congrArg₂ (· + ·) this (e.trans this)).trans (add_zero _)
    have := constant_of_has_deriv_right_zero (f := fun t => s t ⬝ᵥ s t) (a := 0) (b := M * T) (fun t ht => (hz t ht.1 ht.2).continuousAt.continuousWithinAt)
      (fun t ht => (hz t ht.1 ht.2.le).hasDerivWithinAt) (M * T) ⟨by positivity, le_rfl⟩
    rw [size, this, hs.start, ← size, (start_lower (big 0) 0).1]
  rw [lifted_eq one (big _)]
  have := pow_le_pow_left₀ (size_nonneg _) (H T hT s hs).1 2
  calc _ ≤ (C / T) ^ 2 / 4 := by linarith
    _ = _ := by ring

/-- **The pump carries whole numbers.** Away from `|b| = Δ`, for any number `M` of cycles and either direction: with enough momenta, a long enough time `T` for
a cycle and steps that are short enough
for that, `q` of the code after `M` cycles is within `ε` of `M` times `idealIndex`. The steps need not be equal. -/
theorem pump_carries (hp : p.Good) (hb : |p.b| ≠ p.Δ) (dir : ℤ) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ nk, n₀ ≤ nk → ∃ T₀, 0 < T₀ ∧ ∀ T, T₀ ≤ T → ∃ h₀, 0 < h₀ ∧ ∀ (hs : ℕ → ℝ) (N : ℕ), (∀ i, 0 ≤ hs i) → (∀ i, hs i ≤ h₀) → time hs N = M * T →
      |(ran p (dir * (2 * Real.pi) / T) nk hs N).2 - M * ideal p dir| ≤ ε := by
  obtain ⟨n₀, hn, H⟩ := cycles_mean hp hb (dir * M) (ε := ε / 3) (by positivity)
  refine ⟨n₀, hn, fun nk hnk => ?_⟩
  choose C hC HC using fun j : Fin nk => one_momentum hp hb dir M (momentum nk j)
  have hN : (0 : ℝ) < nk := by exact_mod_cast hn.trans_le hnk
  have hS : 0 ≤ ∑ j, C j := sum_nonneg fun j _ => hC j
  refine ⟨3 * (∑ j, C j) / (nk * ε) + 1, by positivity, fun T hT => ?_⟩
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨R, hR⟩ : ∃ R, R = |chargeRate p (dir * (2 * Real.pi) / T) (M * T)| * (M * T) + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  refine ⟨min 1 (ε / (3 * R)), by positivity, fun hs N p1 p2 htime => ?_⟩
  set h := min 1 (ε / (3 * R)) with hh
  have h1 : 0 < h := by positivity
  choose s hs' using fun j : Fin nk => motion_exists hp (dir * (2 * Real.pi) / T) (momentum nk j) (T := M * T) (by positivity)
  have a1 := charge_step hp p1 p2 N (s := s) (by rw [htime]; exact hs')
  rw [htime] at a1
  have a2 : h ^ 2 * (M * T) * chargeRate p (dir * (2 * Real.pi) / T) (M * T) ≤ ε / 3 := by
    have b1 : h ^ 2 ≤ ε / (3 * R) := by
      have : h ^ 2 ≤ h * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) h1.le
      exact (this.trans (le_of_eq (mul_one h))).trans (min_le_right _ _)
    have b2 : (M * T) * chargeRate p (dir * (2 * Real.pi) / T) (M * T) ≤ R := by
      rw [hR]; have := mul_le_mul_of_nonneg_left (le_abs_self (chargeRate p (dir * (2 * Real.pi) / T) (M * T))) (by positivity : 0 ≤ (M : ℝ) * T); linarith
    calc _ = h ^ 2 * ((M * T) * chargeRate p (dir * (2 * Real.pi) / T) (M * T)) := by ring
      _ ≤ h ^ 2 * R := mul_le_mul_of_nonneg_left b2 (sq_nonneg _)
      _ ≤ ε / (3 * R) * R := mul_le_mul_of_nonneg_right b1 hR0.le
      _ = ε / 3 := by field_simp
  -- all momenta together: the lower level itself carries nothing
  have none : ∑ j, ∫ τ in (0 : ℝ)..M, lowest (field p (momentum nk j) (dir * (2 * Real.pi) * τ)) ⬝ᵥ speed p (momentum nk j) (dir * (2 * Real.pi) * τ) = 0 := by
    rw [← intervalIntegral.integral_finsetSum fun j _ => ?_]
    · simp only [slow_band, intervalIntegral.integral_zero]
    · refine Continuous.intervalIntegrable ?_ _ _
      have c1 : ∀ i, Continuous fun τ : ℝ => field p (momentum nk j) (dir * (2 * Real.pi) * τ) i := fun i => by
        induction i using each <;> simp only [field_0, field_1, field_2, inner, outer, tilt] <;> fun_prop
      have c2 : ∀ i, Continuous fun τ : ℝ => speed p (momentum nk j) (dir * (2 * Real.pi) * τ) i := fun i => by
        induction i using each <;> simp only [speed_0, speed_1, speed_2, outer] <;> fun_prop
      have c3 : Continuous fun τ : ℝ => size (field p (momentum nk j) (dir * (2 * Real.pi) * τ)) := by
        have : Continuous fun τ : ℝ => field p (momentum nk j) (dir * (2 * Real.pi) * τ) ⬝ᵥ field p (momentum nk j) (dir * (2 * Real.pi) * τ) := by
          simp only [dot3]; exact (((c1 0).mul (c1 0)).add ((c1 1).mul (c1 1))).add ((c1 2).mul (c1 2))
        exact Real.continuous_sqrt.comp this
      have c4 : ∀ i, Continuous fun τ : ℝ => lowest (field p (momentum nk j) (dir * (2 * Real.pi) * τ)) i := fun i =>
        (continuous_const.div c3 fun τ => (size_field_pos hp hb _ _).ne').mul (c1 i)
      simp only [dot3]; exact (((c4 0).mul (c2 0)).add ((c4 1).mul (c2 1))).add ((c4 2).mul (c2 2))
  have a3 : |(∑ j, ∫ t in (0 : ℝ)..M * T, s j t ⬝ᵥ speed p (momentum nk j) (dir * (2 * Real.pi) / T * t)) / nk
      - (∑ j, ∫ θ in (0 : ℝ)..(dir * M : ℤ) * (2 * Real.pi), berry p (momentum nk j) θ) / nk| ≤ ε / 3 := by
    have b1 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j (_ : j ∈ univ) => (HC j T hT0 (s j) (hs' j)).2)
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, none, mul_zero, sub_zero, ← sum_div] at b1
    rw [← sub_div, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine b1.trans ?_
    rw [div_le_iff₀ hT0]
    have b2 : 3 * (∑ j, C j) / (nk * ε) ≤ T := by linarith
    rw [div_le_iff₀ (by positivity)] at b2
    linarith
  have a4 := H nk hnk
  have e : ((dir * M : ℤ) : ℝ) * (if |p.b| < p.Δ then 1 else 0) = M * ideal p dir := by rw [ideal]; split_ifs <;> push_cast <;> ring
  rw [e] at a4
  have a1' := a1.trans a2
  rw [abs_le] at a1' a3 a4 ⊢
  constructor <;> linarith [a1'.1, a1'.2, a3.1, a3.2, a4.1, a4.2]

end QMKitChecks.RiceMele
