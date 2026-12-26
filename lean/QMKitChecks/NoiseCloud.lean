/-
How many states lie where: `ballCloud` and `thickness` in `demos/parts/ball-image.js`, "A sharp edge or a soft cloud" in `docs/decoherence.md`.
-/
import QMKitChecks.NoiseRuns
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The soft cloud

A qubit is one part of a larger system, whose other part has `K = n + 2` levels, and the whole is in a pure state picked at random.

* `cloud_law` : **the states of the qubit then have the density `(1 - r²)^(K-2)` in the ball**. The real and the imaginary parts of the
  `2K` amplitudes are independent normal numbers of one variance, as in the test, and the mean of
  any function of the Bloch vector over them is its mean over that cloud. `arrow_state` : that is the Bloch vector of the qubit's own density matrix.
* `column` : seen through, the cloud is `(1 - s)^(K - 3/2)` as thick at the share `√s` of the way to the rim as in the middle, which is `thickness`.
* `cloud_size` : the mean of `r²` is `3/(2K + 1)`.
* `seen_through` : **a linear map keeps that form**, on the ellipse with the matrix that `seen` works out.
-/

namespace QMKitChecks.Noise

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-! ### Along the line of sight -/

/-- What lies behind each other where the half chord is `h`. -/
theorem column (n : ℕ) {h : ℝ} (hh : 0 ≤ h) : ∫ d in (-h)..h, (h ^ 2 - d ^ 2) ^ n = h ^ (2 * n + 1) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ n := by
  rcases hh.eq_or_lt with rfl | hh
  · simp
  have h1 := intervalIntegral.integral_comp_mul_left (a := -1) (b := 1) (fun d => (h ^ 2 - d ^ 2) ^ n) hh.ne'
  have e : ∀ u : ℝ, (h ^ 2 - (h * u) ^ 2) ^ n = h ^ (2 * n) * (1 - u ^ 2) ^ n := fun u => by
    rw [show h ^ 2 - (h * u) ^ 2 = h ^ 2 * (1 - u ^ 2) by ring, mul_pow, ← pow_mul]
  simp only [e, intervalIntegral.integral_const_mul, mul_neg, mul_one, smul_eq_mul] at h1
  have h2 : ∫ d in (-h)..h, (h ^ 2 - d ^ 2) ^ n = h * (h ^ (2 * n) * ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ n) := by rw [h1, mul_inv_cancel_left₀ hh.ne']
  rw [h2]; ring

/-- As `thickness` has it, with `K = n + 2` and the chord at the share `√s` of the way out. -/
theorem column_thickness (n : ℕ) {s : ℝ} (hs : s ≤ 1) :
    ∫ d in (-√(1 - s))..√(1 - s), (1 - s - d ^ 2) ^ n = (1 - s) ^ (((n + 2 : ℕ) : ℝ) - 3 / 2) * ∫ d in (-1 : ℝ)..1, (1 - d ^ 2) ^ n := by
  have h0 : 0 ≤ 1 - s := sub_nonneg.2 hs
  have h := column n (Real.sqrt_nonneg (1 - s))
  rw [Real.sq_sqrt h0] at h
  rw [h, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  congr 2; push_cast; ring

/-- **The mean of `r²`** is `3/(2K + 1)`, `K = n + 2`: a shell at `u` has the area `u²`. -/
theorem cloud_size (n : ℕ) : (∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ n * u ^ 2) = 3 / (2 * ((n + 2 : ℕ) : ℝ) + 1) * ∫ u in (0 : ℝ)..1, u ^ 2 * (1 - u ^ 2) ^ n := by
  have hd : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u ^ 3 * (1 - u ^ 2) ^ (n + 1))
      (3 * (u ^ 2 * (1 - u ^ 2) ^ n) - (2 * n + 5) * (u ^ 2 * (1 - u ^ 2) ^ n * u ^ 2)) u := fun u _ => by
    refine ((hasDerivAt_pow 3 u).mul (((hasDerivAt_pow 2 u).const_sub 1).pow (n + 1))).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Pi.pow_apply]; push_cast; ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  norm_num at h
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  push_cast
  linarith

/-! ### Tools: places by their distance, and a change of scale -/

/-- `q^n` where `q` is positive, and nothing elsewhere. -/
noncomputable def weigh (n : ℕ) (q : ℝ) : ℝ≥0∞ := if 0 < q then ENNReal.ofReal (q ^ n) else 0

@[fun_prop] lemma weigh_measurable (n : ℕ) : Measurable (weigh n) := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma weigh_mul (n : ℕ) {c : ℝ} (hc : 0 < c) (q : ℝ) : weigh n (c * q) = ENNReal.ofReal (c ^ n) * weigh n q := by
  unfold weigh
  by_cases hq : 0 < q
  · rw [ite_eq_left hq, ite_eq_left (mul_pos hc hq), mul_pow, ENNReal.ofReal_mul (by positivity)]
  · rw [ite_eq_right hq, ite_eq_right (by rwa [mul_pos_iff_of_pos_left hc]), mul_zero]

/-- A place in `2(k + 1)` directions, by the square of its distance. -/
lemma by_square {ι : Type*} [Fintype ι] (k : ℕ) (hι : Fintype.card ι = 2 * (k + 1)) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ x : EuclideanSpace ℝ ι, g (‖x‖ ^ 2) = C * ∫⁻ s, weigh k s * g s := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  let μ : Measure (EuclideanSpace ℝ ι) := volume
  refine ⟨μ.toSphere univ / 2, ?_, ?_, fun g hg => ?_⟩
  · exact (ENNReal.div_pos (by simpa only [Ne, Measure.measure_univ_eq_zero] using μ.toSphere_ne_zero) (by simp)).ne'
  · exact ENNReal.div_ne_top (measure_ne_top _ _) (by simp)
  have h1 : ∫⁻ x : EuclideanSpace ℝ ι, g (‖x‖ ^ 2) = μ.toSphere univ * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (2 * k + 1)) * g (y ^ 2) := by
    have hd : Module.finrank ℝ (EuclideanSpace ℝ ι) - 1 = 2 * k + 1 := by rw [finrank_euclideanSpace, hι]; omega
    calc _ = ∫⁻ x : ({(0)}ᶜ : Set (EuclideanSpace ℝ ι)), g (‖x.1‖ ^ 2) ∂(μ.comap (↑)) := by
          rw [lintegral_subtype_comap (measurableSet_singleton _).compl fun x => g (‖x‖ ^ 2), restrict_compl_singleton]
      _ = ∫⁻ x, g (x.2.1 ^ 2) ∂μ.toSphere.prod (.volumeIoiPow (2 * k + 1)) := by
          rw [← hd]
          simpa using μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb (Homeomorph.measurableEmbedding _) fun x => g (x.2.1 ^ 2)
      _ = _ := by
          have hm : Measurable fun y : Ioi (0 : ℝ) => g (y.1 ^ 2) := by fun_prop
          rw [lintegral_prod _ (by fun_prop)]
          simp only [lintegral_const]
          rw [mul_comm, Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm]
          congr 1
          exact lintegral_subtype_comap measurableSet_Ioi fun y => ENNReal.ofReal (y ^ (2 * k + 1)) * g (y ^ 2)
  have h2 : ∫⁻ s, weigh k s * g s = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ k) * g s := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s => ?_
    by_cases hs : 0 < s <;> simp [weigh, hs]
  have h3 : (fun y : ℝ => y ^ 2) '' Ioi 0 = Ioi 0 := by
    ext s; constructor
    · rintro ⟨y, hy, rfl⟩; exact pow_pos (show 0 < y from hy) 2
    · exact fun hs => ⟨√s, Real.sqrt_pos.2 hs, Real.sq_sqrt (le_of_lt hs)⟩
  have h4 := lintegral_image_eq_lintegral_abs_deriv_mul (measurableSet_Ioi (a := (0 : ℝ))) (fun y _ => (hasDerivAt_pow 2 y).hasDerivWithinAt)
    (fun x hx y hy hxy => (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1 hxy) fun s => ENNReal.ofReal (s ^ k) * g s
  rw [h3] at h4
  rw [h1, h2, h4]
  have h5 : ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal |((2 : ℕ) : ℝ) * y ^ (2 - 1)| * (ENNReal.ofReal ((y ^ 2) ^ k) * g (y ^ 2))
      = 2 * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (2 * k + 1)) * g (y ^ 2) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy : 0 < y := hy
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    rw [abs_of_pos (by positivity)]; push_cast; ring
  rw [h5, ← mul_assoc, ENNReal.div_mul_cancel (by simp) (by simp)]

/-- A change of scale on a line. -/
lemma scaled {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) : ∫⁻ x, f (c * x) = ENNReal.ofReal c⁻¹ * ∫⁻ x, f x := by
  have h := Measure.map_addHaar_smul (volume : Measure ℝ) hc.ne'
  have h1 := (Homeomorph.smulOfNeZero c hc.ne' : ℝ ≃ₜ ℝ).measurableEmbedding.lintegral_map (μ := volume) f
  have h2 : Measure.map (Homeomorph.smulOfNeZero c hc.ne' : ℝ ≃ₜ ℝ) volume = Measure.map (c • ·) volume := rfl
  rw [h2, h, lintegral_smul_measure, Module.finrank_self, pow_one, abs_of_pos (inv_pos.2 hc), smul_eq_mul] at h1
  exact h1.symm

/-- And in a plane. -/
lemma scaled₂ {c : ℝ} (hc : 0 < c) (f : ℝ × ℝ → ℝ≥0∞) : ∫⁻ p : ℝ × ℝ, f (c * p.1, c * p.2) = ENNReal.ofReal (c ^ 2)⁻¹ * ∫⁻ p, f p := by
  have h := Measure.map_addHaar_smul (volume : Measure (ℝ × ℝ)) hc.ne'
  have h1 := (Homeomorph.smulOfNeZero c hc.ne' : ℝ × ℝ ≃ₜ ℝ × ℝ).measurableEmbedding.lintegral_map (μ := volume) f
  have h2 : Measure.map (Homeomorph.smulOfNeZero c hc.ne' : ℝ × ℝ ≃ₜ ℝ × ℝ) volume = Measure.map (c • ·) volume := rfl
  rw [h2, h, lintegral_smul_measure, Module.finrank_prod, Module.finrank_self, one_add_one_eq_two, abs_of_pos (by positivity), smul_eq_mul] at h1
  exact h1.symm

/-- The first two directions of a space by any two that are at right angles, and the rest by its distance. -/
lemma by_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (m : ℕ)
    (hV : Module.finrank ℝ V = 2 + m) {e f : V} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) {G : (ℝ × ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ x : V, G ((⟪e, x⟫, ⟪f, x⟫), ‖x‖ ^ 2) = ∫⁻ p : ℝ × ℝ, ∫⁻ z : EuclideanSpace ℝ (Fin m), G (p, p.1 ^ 2 + p.2 ^ 2 + ‖z‖ ^ 2) := by
  let v : Fin 2 ⊕ Fin m → V := Sum.elim ![e, f] fun _ => 0
  have hv : Orthonormal ℝ ((range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin m)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    have hfe : ⟪f, e⟫ = 0 := by rw [real_inner_comm]; exact hef
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [v, he, hf, hef, hfe]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp [hV])
  have b0 : b (Sum.inl 0) = e := hb _ ⟨0, rfl⟩
  have b1 : b (Sum.inl 1) = f := hb _ ⟨1, rfl⟩
  let H : EuclideanSpace ℝ (Fin 2 ⊕ Fin m) → ℝ≥0∞ := fun y => G ((y (Sum.inl 0), y (Sum.inl 1)), ‖y‖ ^ 2)
  have hH : Measurable H := by fun_prop
  have s1 : ∫⁻ x : V, G ((⟪e, x⟫, ⟪f, x⟫), ‖x‖ ^ 2) = ∫⁻ y, H y := by
    rw [← b.measurePreserving_repr.lintegral_comp hH]
    refine lintegral_congr fun x => ?_
    simp only [H, b.repr_apply_apply, b0, b1, b.repr.norm_map]
  let L : (Fin 2 ⊕ Fin m → ℝ) → ℝ≥0∞ := fun y => H (WithLp.toLp 2 y)
  have s2 : ∫⁻ y, H y = ∫⁻ y, L y := ((PiLp.volume_preserving_toLp (Fin 2 ⊕ Fin m)).lintegral_comp hH).symm
  let M : (Fin 2 → ℝ) × (Fin m → ℝ) → ℝ≥0∞ := fun q => G ((q.1 0, q.1 1), q.1 0 ^ 2 + q.1 1 ^ 2 + ∑ i, q.2 i ^ 2)
  have hM : Measurable M := by fun_prop
  have s3 : ∫⁻ y, L y = ∫⁻ q, M q := by
    rw [← (volume_measurePreserving_sumPiEquivProdPi fun _ : Fin 2 ⊕ Fin m => ℝ).lintegral_comp hM]
    refine lintegral_congr fun y => ?_
    simp only [L, H, M, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rfl
  have s4 : ∀ p : Fin 2 → ℝ, ∫⁻ z : Fin m → ℝ, M (p, z) = ∫⁻ z : EuclideanSpace ℝ (Fin m), G ((p 0, p 1), p 0 ^ 2 + p 1 ^ 2 + ‖z‖ ^ 2) := fun p => by
    rw [← (PiLp.volume_preserving_ofLp (Fin m)).lintegral_comp (by fun_prop : Measurable fun z => M (p, z))]
    refine lintegral_congr fun z => ?_
    simp only [M, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [s1, s2, s3, Measure.volume_eq_prod, lintegral_prod _ hM.aemeasurable]
  simp only [s4]
  have hN : Measurable fun p : ℝ × ℝ => ∫⁻ z : EuclideanSpace ℝ (Fin m), G (p, p.1 ^ 2 + p.2 ^ 2 + ‖z‖ ^ 2) :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin m) => G (q.1, q.1.1 ^ 2 + q.1.2 ^ 2 + ‖q.2‖ ^ 2)) (by fun_prop)
  rw [← (volume_preserving_finTwoArrow ℝ).lintegral_comp hN]
  rfl

/-! ### The amplitudes -/

/-- `K` amplitudes, each with its real part and its imaginary part. -/
abbrev Amps (K : ℕ) := EuclideanSpace ℝ (Fin K × Fin 2)

/-- `Σ Re(ā b)`. -/
noncomputable def reOf {K : ℕ} (a b : Amps K) : ℝ := ∑ j, (a (j, 0) * b (j, 0) + a (j, 1) * b (j, 1))

/-- `Σ Im(ā b)`. -/
noncomputable def imOf {K : ℕ} (a b : Amps K) : ℝ := ∑ j, (a (j, 0) * b (j, 1) - a (j, 1) * b (j, 0))

/-- `i` times the amplitudes. -/
noncomputable def turned {K : ℕ} (a : Amps K) : Amps K := WithLp.toLp 2 fun p => if p.2 = 0 then -a (p.1, 1) else a (p.1, 0)

lemma reOf_eq {K : ℕ} (a b : Amps K) : reOf a b = ⟪a, b⟫ := by
  simp only [reOf, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma imOf_eq {K : ℕ} (a b : Amps K) : imOf a b = ⟪turned a, b⟫ := by
  simp only [imOf, turned, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

lemma turned_orth {K : ℕ} (a : Amps K) : ⟪a, turned a⟫ = 0 := by
  rw [real_inner_comm, ← imOf_eq, imOf]
  exact Finset.sum_eq_zero fun j _ => by ring

lemma turned_norm {K : ℕ} (a : Amps K) : ‖turned a‖ = ‖a‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [turned, Fintype.sum_prod_type, Fin.sum_univ_two]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

/-- The amplitudes `b` of 1 as those of 0, `a`, see them: `Σ āb` in two of the directions, and `2(n + 1)` more across. -/
lemma across (n : ℕ) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ (a : Amps (n + 2)), a ≠ 0 → ∀ G : (ℝ × ℝ) × ℝ → ℝ≥0∞, Measurable G →
    ∫⁻ b : Amps (n + 2), G ((reOf a b, imOf a b), ‖b‖ ^ 2)
      = C * (ENNReal.ofReal (‖a‖ ^ 2)⁻¹ * ∫⁻ p : ℝ × ℝ, ∫⁻ s, weigh n s * G (p, (p.1 ^ 2 + p.2 ^ 2) / ‖a‖ ^ 2 + s)) := by
  obtain ⟨C, h0, h1, hC⟩ := by_square (ι := Fin (2 * (n + 1))) n (by simp)
  refine ⟨C, h0, h1, fun a ha G hG => ?_⟩
  have hρ : 0 < ‖a‖ := norm_pos_iff.2 ha
  have n1 : ‖‖a‖⁻¹ • a‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hρ.ne']
  have n2 : ‖‖a‖⁻¹ • turned a‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, turned_norm, inv_mul_cancel₀ hρ.ne']
  have h12 : ⟪‖a‖⁻¹ • a, ‖a‖⁻¹ • turned a⟫ = 0 := by rw [inner_smul_left, inner_smul_right, turned_orth]; simp
  have hF : Measurable fun q : (ℝ × ℝ) × ℝ => G ((‖a‖ * q.1.1, ‖a‖ * q.1.2), q.2) := by fun_prop
  have s1 := by_two (2 * (n + 1)) (by simp [finrank_euclideanSpace]; ring) n1 n2 h12 hF
  have e1 : ∀ b : Amps (n + 2), G ((‖a‖ * ⟪‖a‖⁻¹ • a, b⟫, ‖a‖ * ⟪‖a‖⁻¹ • turned a, b⟫), ‖b‖ ^ 2) = G ((reOf a b, imOf a b), ‖b‖ ^ 2) := fun b => by
    rw [inner_smul_left, inner_smul_left, conj_trivial, mul_inv_cancel_left₀ hρ.ne', mul_inv_cancel_left₀ hρ.ne', reOf_eq, imOf_eq]
  simp only [e1] at s1
  have s2 : ∀ p : ℝ × ℝ, ∫⁻ z : EuclideanSpace ℝ (Fin (2 * (n + 1))), G ((‖a‖ * p.1, ‖a‖ * p.2), p.1 ^ 2 + p.2 ^ 2 + ‖z‖ ^ 2)
      = C * ∫⁻ s, weigh n s * G ((‖a‖ * p.1, ‖a‖ * p.2), ((‖a‖ * p.1) ^ 2 + (‖a‖ * p.2) ^ 2) / ‖a‖ ^ 2 + s) := fun p => by
    have e : ((‖a‖ * p.1) ^ 2 + (‖a‖ * p.2) ^ 2) / ‖a‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by field_simp
    rw [e]
    exact hC (fun s => G ((‖a‖ * p.1, ‖a‖ * p.2), p.1 ^ 2 + p.2 ^ 2 + s)) (by fun_prop)
  rw [s1]
  simp only [s2]
  rw [lintegral_const_mul' _ _ h1]
  exact congrArg (C * ·) (scaled₂ hρ fun p => ∫⁻ s, weigh n s * G (p, (p.1 ^ 2 + p.2 ^ 2) / ‖a‖ ^ 2 + s))

/-- The Bloch vector of the qubit with the amplitudes `a` beside 0 and `b` beside 1, from the density matrix of the first part. -/
noncomputable def arrowOf {K : ℕ} (a b : Amps K) : (ℝ × ℝ) × ℝ :=
  ((2 * reOf a b / (‖a‖ ^ 2 + ‖b‖ ^ 2), 2 * imOf a b / (‖a‖ ^ 2 + ‖b‖ ^ 2)), (‖a‖ ^ 2 - ‖b‖ ^ 2) / (‖a‖ ^ 2 + ‖b‖ ^ 2))

/-- The complex number beside the level `j`. -/
noncomputable def amp {K : ℕ} (a : Amps K) (j : Fin K) : ℂ := a (j, 0) + a (j, 1) * Complex.I

/-- **It is the Bloch vector of the qubit's own state**: that of `Σ_j ψ_j ψ_j†`, `ψ_j` the two amplitudes beside the level `j`, over its trace. -/
theorem arrow_state {K : ℕ} (a b : Amps K) (h : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2) : state (arrowOf a b).1.1 (arrowOf a b).1.2 (arrowOf a b).2
    = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ)⁻¹ • ∑ j, Matrix.vecMulVec ![amp a j, amp b j] (star ![amp a j, amp b j]) := by
  have hn : ∀ a : Amps K, ∑ j, amp a j * (starRingEnd ℂ) (amp a j) = ((‖a‖ ^ 2 : ℝ) : ℂ) := fun a => by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.mul_conj, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, amp, Complex.normSq_add_mul_I]
  have hc : ∑ j, amp b j * (starRingEnd ℂ) (amp a j) = reOf a b + imOf a b * Complex.I := by
    rw [reOf, imOf, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [amp, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    linear_combination (-(a (j, 1) : ℂ) * b (j, 1)) * Complex.I_sq
  have hc' : ∑ j, amp a j * (starRingEnd ℂ) (amp b j) = reOf a b - imOf a b * Complex.I := by
    have := congrArg (starRingEnd ℂ) hc
    simp only [map_sum, map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I] at this
    rw [show (reOf a b : ℂ) - imOf a b * Complex.I = reOf a b + imOf a b * -Complex.I by ring, ← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hT : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h.ne'
  push_cast at hT
  ext i j
  rw [Matrix.smul_apply, Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply, state, arrowOf, hn, hc, hc'] <;> field_simp <;> ring

/-- What the trace `T` of `|a|² + |b|²` adds, up to a factor: `T^(2n+3) e^{-T/2}` for `T > 0`. -/
noncomputable def ofTrace (n : ℕ) (T : ℝ) : ℝ≥0∞ := (Ioi 0).indicator (fun T => ENNReal.ofReal ((T / 2) ^ 3 * ((T / 2) ^ 2) ^ n * Real.exp (-T / 2))) T

lemma ofTrace_measurable (n : ℕ) : Measurable (ofTrace n) := Measurable.indicator (by fun_prop) measurableSet_Ioi

lemma ofTrace_ne_zero (n : ℕ) : ∫⁻ T, ofTrace n T ≠ 0 := by
  rw [Ne, lintegral_eq_zero_iff (ofTrace_measurable n)]
  intro h
  have h1 : volume (Ioi (0 : ℝ)) = 0 := measure_mono_null (fun T (hT : 0 < T) => by
    change ¬ofTrace n T = 0
    rw [ofTrace, indicator_of_mem (mem_Ioi.2 hT), ENNReal.ofReal_eq_zero, not_le]
    positivity) h
  simp at h1

lemma ofTrace_ne_top (n : ℕ) : ∫⁻ T, ofTrace n T ≠ ∞ := by
  have h1 : IntegrableOn (fun T : ℝ => (T / 2) ^ 3 * ((T / 2) ^ 2) ^ n * Real.exp (-T / 2)) (Ioi 0) := by
    have h0 : (-1 : ℝ) < (2 * n + 3 : ℕ) := by linarith [Nat.cast_nonneg (α := ℝ) (2 * n + 3)]
    have h3 : IntegrableOn (fun T : ℝ => (1 / 2 : ℝ) ^ (2 * n + 3) * (T ^ ((2 * n + 3 : ℕ) : ℝ) * Real.exp (-(1 / 2) * T ^ (1 : ℝ)))) (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul_rpow h0 one_pos (by norm_num)).const_mul _
    refine IntegrableOn.congr_fun h3 (fun T _ => ?_) measurableSet_Ioi
    simp only [Real.rpow_natCast, Real.rpow_one]
    rw [show -(1 / 2) * T = -T / 2 by ring, ← pow_mul, ← pow_add, div_eq_mul_one_div T 2, mul_pow, add_comm 3]; ring
  have h2 : ∫⁻ T, ofTrace n T = ∫⁻ T in Ioi (0 : ℝ), ENNReal.ofReal ((T / 2) ^ 3 * ((T / 2) ^ 2) ^ n * Real.exp (-T / 2)) := lintegral_indicator measurableSet_Ioi _
  rw [h2]
  exact h1.setLIntegral_lt_top.ne

section law
variable (n : ℕ) (F : (ℝ × ℝ) × ℝ → ℝ≥0∞)

/-- The integrand by `A = |a|²`, `w = Σ āb` and `D = |b|²`. -/
noncomputable def byParts (A : ℝ) (q : (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
  F ((2 * q.1.1 / (A + q.2), 2 * q.1.2 / (A + q.2)), (A - q.2) / (A + q.2)) * ENNReal.ofReal (Real.exp (-(A + q.2) / 2))

/-- The same by the trace `T`, `w` and `A`. -/
noncomputable def byTrace (q : ℝ × (ℝ × ℝ) × ℝ) : ℝ≥0∞ :=
  {q : ℝ × (ℝ × ℝ) × ℝ | 0 < q.1}.indicator (fun q => weigh n (q.2.2 * (q.1 - q.2.2) - (q.2.1.1 ^ 2 + q.2.1.2 ^ 2))
    * (F ((2 * q.2.1.1 / q.1, 2 * q.2.1.2 / q.1), (2 * q.2.2 - q.1) / q.1) * ENNReal.ofReal (Real.exp (-q.1 / 2)))) q

variable {F}

lemma byParts_measurable (hF : Measurable F) : Measurable (Function.uncurry (byParts F)) := by unfold byParts Function.uncurry; fun_prop

lemma byTrace_measurable (hF : Measurable F) : Measurable (byTrace n F) :=
  Measurable.indicator (by fun_prop) (measurableSet_lt measurable_const measurable_fst)

lemma byTrace_pos {T : ℝ} (hT : 0 < T) (p : ℝ × ℝ) (A : ℝ) : byTrace n F (T, p, A)
    = weigh n (A * (T - A) - (p.1 ^ 2 + p.2 ^ 2)) * (F ((2 * p.1 / T, 2 * p.2 / T), (2 * A - T) / T) * ENNReal.ofReal (Real.exp (-T / 2))) :=
  indicator_of_mem (show (T, p, A) ∈ {q : ℝ × (ℝ × ℝ) × ℝ | 0 < q.1} from hT) _

lemma byTrace_neg {T : ℝ} (hT : ¬0 < T) (p : ℝ × ℝ) (A : ℝ) : byTrace n F (T, p, A) = 0 :=
  indicator_of_notMem (show (T, p, A) ∉ {q : ℝ × (ℝ × ℝ) × ℝ | 0 < q.1} from hT) _

/-- For one `A` and `w`, by the trace. -/
lemma for_one {A : ℝ} (hA : 0 < A) (p : ℝ × ℝ) :
    ENNReal.ofReal (A ^ n) * ∫⁻ s, weigh n s * byParts F A (p, (p.1 ^ 2 + p.2 ^ 2) / A + s) = ∫⁻ T, byTrace n F (T, p, A) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_sub_right_eq_self _ (A + (p.1 ^ 2 + p.2 ^ 2) / A)]
  refine lintegral_congr fun T => ?_
  have e2 : A * (T - (A + (p.1 ^ 2 + p.2 ^ 2) / A)) = A * (T - A) - (p.1 ^ 2 + p.2 ^ 2) := by field_simp; ring
  have e3 : (p.1 ^ 2 + p.2 ^ 2) / A + (T - (A + (p.1 ^ 2 + p.2 ^ 2) / A)) = T - A := by ring
  rw [← mul_assoc, ← weigh_mul n hA, e2, e3]
  by_cases hT : 0 < T
  · rw [byTrace_pos n hT, byParts]
    simp only
    rw [show A + (T - A) = T by ring, show A - (T - A) = 2 * A - T by ring]
  · have : ¬0 < A * (T - A) - (p.1 ^ 2 + p.2 ^ 2) := by
      have := mul_nonneg hA.le (sub_nonneg.2 ((not_lt.1 hT).trans hA.le)); nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    rw [byTrace_neg n hT, weigh, ite_eq_right this, zero_mul]

lemma for_none {A : ℝ} (hA : ¬0 < A) (p : ℝ × ℝ) (T : ℝ) : byTrace n F (T, p, A) = 0 := by
  by_cases hT : 0 < T
  · have : ¬0 < A * (T - A) - (p.1 ^ 2 + p.2 ^ 2) := by
      have := mul_nonneg (neg_nonneg.2 (not_lt.1 hA)) (sub_nonneg.2 ((not_lt.1 hA).trans hT.le)); nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    rw [byTrace_pos n hT, weigh, ite_eq_right this, zero_mul]
  · exact byTrace_neg n hT p A

/-- For one `T`, by the Bloch vector. -/
lemma for_trace (T : ℝ) : ∫⁻ p : ℝ × ℝ, ∫⁻ A, byTrace n F (T, p, A) = ofTrace n T * ∫⁻ p : ℝ × ℝ, ∫⁻ z, weigh n (1 - (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) * F (p, z) := by
  by_cases hT : 0 < T
  · have h2 : 0 < T / 2 := by positivity
    have t4 : ∀ (p : ℝ × ℝ) (z : ℝ), byTrace n F (T, (T / 2 * p.1, T / 2 * p.2), T / 2 * (1 + z))
        = ENNReal.ofReal (((T / 2) ^ 2) ^ n * Real.exp (-T / 2)) * (weigh n (1 - (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) * F (p, z)) := fun p z => by
      rw [byTrace_pos n hT]
      simp only
      rw [show T / 2 * (1 + z) * (T - T / 2 * (1 + z)) - ((T / 2 * p.1) ^ 2 + (T / 2 * p.2) ^ 2) = (T / 2) ^ 2 * (1 - (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) by ring,
        weigh_mul n (by positivity), show 2 * (T / 2 * p.1) / T = p.1 by field_simp, show 2 * (T / 2 * p.2) / T = p.2 by field_simp,
        show (2 * (T / 2 * (1 + z)) - T) / T = z by field_simp; ring, ENNReal.ofReal_mul (by positivity)]
      ring
    have back : ∀ x : ℝ≥0∞, x = ENNReal.ofReal (T / 2) * (ENNReal.ofReal (T / 2)⁻¹ * x) := fun x => by
      rw [← mul_assoc, ← ENNReal.ofReal_mul h2.le, mul_inv_cancel₀ h2.ne', ENNReal.ofReal_one, one_mul]
    have back₂ : ∀ x : ℝ≥0∞, x = ENNReal.ofReal ((T / 2) ^ 2) * (ENNReal.ofReal ((T / 2) ^ 2)⁻¹ * x) := fun x => by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    have t5 : ∀ p : ℝ × ℝ, ∫⁻ A, byTrace n F (T, (T / 2 * p.1, T / 2 * p.2), A)
        = ENNReal.ofReal (T / 2 * (((T / 2) ^ 2) ^ n * Real.exp (-T / 2))) * ∫⁻ z, weigh n (1 - (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) * F (p, z) := fun p => by
      rw [back (∫⁻ A, _), ← scaled h2 fun A => byTrace n F (T, (T / 2 * p.1, T / 2 * p.2), A),
        ← lintegral_add_left_eq_self (fun z => byTrace n F (T, (T / 2 * p.1, T / 2 * p.2), T / 2 * z)) 1]
      simp only [t4]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul h2.le]
    rw [back₂ (∫⁻ p : ℝ × ℝ, ∫⁻ A, byTrace n F (T, p, A)), ← scaled₂ h2 fun p => ∫⁻ A, byTrace n F (T, p, A)]
    simp only [t5]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ofTrace, indicator_of_mem (mem_Ioi.2 hT)]
    congr 2; ring
  · have e : ofTrace n T = 0 := indicator_of_notMem (show T ∉ Ioi 0 from hT) _
    simp [byTrace_neg n hT, e]

/-- The order of the three does not matter. -/
lemma in_order (hF : Measurable F) : ∫⁻ A, ∫⁻ p : ℝ × ℝ, ∫⁻ T, byTrace n F (T, p, A) = ∫⁻ T, ∫⁻ p : ℝ × ℝ, ∫⁻ A, byTrace n F (T, p, A) := by
  have hJ := byTrace_measurable n hF
  have m4 : Measurable fun q : ℝ × (ℝ × ℝ) => ∫⁻ T, byTrace n F (T, q.2, q.1) :=
    Measurable.lintegral_prod_right' (f := fun q : (ℝ × (ℝ × ℝ)) × ℝ => byTrace n F (q.2, q.1.2, q.1.1)) (hJ.comp (by fun_prop))
  have m5 : Measurable fun q : (ℝ × ℝ) × ℝ => ∫⁻ A, byTrace n F (q.2, q.1, A) :=
    Measurable.lintegral_prod_right' (f := fun q : ((ℝ × ℝ) × ℝ) × ℝ => byTrace n F (q.1.2, q.1.1, q.2)) (hJ.comp (by fun_prop))
  rw [lintegral_lintegral_swap (f := fun A (p : ℝ × ℝ) => ∫⁻ T, byTrace n F (T, p, A)) m4.aemeasurable]
  have s5 : ∀ p : ℝ × ℝ, ∫⁻ A, ∫⁻ T, byTrace n F (T, p, A) = ∫⁻ T, ∫⁻ A, byTrace n F (T, p, A) := fun p =>
    lintegral_lintegral_swap (f := fun A T => byTrace n F (T, p, A)) (hJ.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.2, p, q.1))).aemeasurable
  simp only [s5]
  exact lintegral_lintegral_swap (f := fun (p : ℝ × ℝ) T => ∫⁻ A, byTrace n F (T, p, A)) m5.aemeasurable

end law

/-- **The soft cloud.** Let a qubit and `K = n + 2` more levels be in a pure state whose `2K` complex amplitudes have independent normal numbers of one variance for their
real and imaginary parts (`Amps` has them all). Then every direction is alike, and the Bloch vector doesn't ask for the length. Then for any function `F` of the Bloch vector, its mean is that over the ball with the density `(1 - r²)^(K - 2)`,
up to one factor for all `F`, which `F = 1` fixes. -/
theorem cloud_law (n : ℕ) : ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ F : (ℝ × ℝ) × ℝ → ℝ≥0∞, Measurable F →
    ∫⁻ a : Amps (n + 2), ∫⁻ b : Amps (n + 2), F (arrowOf a b) * ENNReal.ofReal (Real.exp (-(‖a‖ ^ 2 + ‖b‖ ^ 2) / 2))
      = C * ∫⁻ p : ℝ × ℝ, ∫⁻ z, weigh n (1 - (p.1 ^ 2 + p.2 ^ 2 + z ^ 2)) * F (p, z) := by
  obtain ⟨C₁, a0, a1, h₁⟩ := across n
  obtain ⟨C₂, b0, b1, h₂⟩ := by_square (ι := Fin (n + 2) × Fin 2) (n + 1) (by simp; ring)
  have k0 := ofTrace_ne_zero n
  have k1 := ofTrace_ne_top n
  refine ⟨C₂ * C₁ * ∫⁻ T, ofTrace n T, mul_ne_zero (mul_ne_zero b0 a0) k0, ENNReal.mul_ne_top (ENNReal.mul_ne_top b1 a1) k1, fun F hF => ?_⟩
  have hG := byParts_measurable hF
  let N : ℝ → ℝ≥0∞ := fun A => C₁ * (ENNReal.ofReal A⁻¹ * ∫⁻ p : ℝ × ℝ, ∫⁻ s, weigh n s * byParts F A (p, (p.1 ^ 2 + p.2 ^ 2) / A + s))
  have hN : Measurable N := by
    have h1 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => byParts F q.1.1 (q.1.2, (q.1.2.1 ^ 2 + q.1.2.2 ^ 2) / q.1.1 + q.2) :=
      hG.comp (by fun_prop : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.1, (q.1.2, (q.1.2.1 ^ 2 + q.1.2.2 ^ 2) / q.1.1 + q.2)))
    have h2 : Measurable fun q : (ℝ × ℝ × ℝ) × ℝ => weigh n q.2 * byParts F q.1.1 (q.1.2, (q.1.2.1 ^ 2 + q.1.2.2 ^ 2) / q.1.1 + q.2) :=
      ((weigh_measurable n).comp measurable_snd).mul h1
    exact ((ENNReal.measurable_ofReal.comp measurable_inv).mul h2.lintegral_prod_right'.lintegral_prod_right').const_mul _
  have s2 : ∫⁻ a : Amps (n + 2), ∫⁻ b : Amps (n + 2), F (arrowOf a b) * ENNReal.ofReal (Real.exp (-(‖a‖ ^ 2 + ‖b‖ ^ 2) / 2)) = C₂ * ∫⁻ A, weigh (n + 1) A * N A := by
    rw [← h₂ N hN]
    refine lintegral_congr_ae ?_
    have : ∀ᵐ a : Amps (n + 2), a ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with a ha
    exact h₁ a ha (byParts F (‖a‖ ^ 2)) (hG.comp (measurable_const.prodMk measurable_id))
  have s3 : ∀ A : ℝ, weigh (n + 1) A * N A = C₁ * ∫⁻ p : ℝ × ℝ, ∫⁻ T, byTrace n F (T, p, A) := fun A => by
    by_cases hA : 0 < A
    · simp only [← for_one n hA]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [N, weigh, ite_eq_left hA]
      rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal _) (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), pow_succ, mul_inv_cancel_right₀ hA.ne']
    · simp [weigh, hA, for_none n hA]
  rw [s2]
  simp only [s3]
  rw [lintegral_const_mul' _ _ a1, in_order n hF]
  simp only [for_trace]
  rw [lintegral_mul_const _ (ofTrace_measurable n)]
  ring

/-! ### The picture of what a linear map has made of it -/

/-- `thickness` of the lab at `q = 1 - s`: `q^(K - 3/2)`, `K = n + 2`, and nothing outside. -/
noncomputable def thick (n : ℕ) (q : ℝ) : ℝ≥0∞ := if 0 < q then ENNReal.ofReal (√q ^ (2 * n + 1)) else 0

@[fun_prop] lemma thick_measurable (n : ℕ) : Measurable (thick n) := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

lemma thick_eq (n : ℕ) {q : ℝ} (hq : 0 < q) : thick n q = ENNReal.ofReal (q ^ (((n + 2 : ℕ) : ℝ) - 3 / 2)) := by
  rw [thick, ite_eq_left hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  congr 2; push_cast; ring

/-- `column` once more, for any `q`. -/
lemma column_weigh (n : ℕ) (q : ℝ) : ∫⁻ z, weigh n (q - z ^ 2) = thick n q * ∫⁻ u, weigh n (1 - u ^ 2) := by
  by_cases hq : 0 < q
  · have hc := Real.sqrt_pos.2 hq
    have h1 := scaled hc fun z => weigh n (q - z ^ 2)
    have e : ∀ u, weigh n (q - (√q * u) ^ 2) = ENNReal.ofReal (q ^ n) * weigh n (1 - u ^ 2) := fun u => by
      rw [← weigh_mul n hq, mul_pow, Real.sq_sqrt hq.le]; congr 1; ring
    simp only [e] at h1
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    have h2 : ∫⁻ z, weigh n (q - z ^ 2) = ENNReal.ofReal √q * (ENNReal.ofReal (√q)⁻¹ * ∫⁻ z, weigh n (q - z ^ 2)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
    rw [h2, ← h1, ← mul_assoc, ← ENNReal.ofReal_mul hc.le, thick, ite_eq_left hq]
    congr 2
    rw [pow_succ, pow_mul, Real.sq_sqrt hq.le]; ring
  · have e : ∀ z : ℝ, weigh n (q - z ^ 2) = 0 := fun z => by rw [weigh, ite_eq_right (by nlinarith [sq_nonneg z])]
    simp [e, thick, hq]

/-- A slanted change of scale in the plane. -/
lemma slanted {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p : ℝ × ℝ, H (a * p.1, b * p.2 + c * p.1) = ENNReal.ofReal (a * b)⁻¹ * ∫⁻ p, H p := by
  have m : Measurable fun p : ℝ × ℝ => H (a * p.1, b * p.2 + c * p.1) := hH.comp (by fun_prop)
  have h1 : ∀ x : ℝ, ∫⁻ y, H (a * x, b * y + c * x) = ENNReal.ofReal b⁻¹ * ∫⁻ y, H (a * x, y) := fun x => by
    rw [scaled hb fun y => H (a * x, y + c * x), lintegral_add_right_eq_self (fun y => H (a * x, y)) (c * x)]
  rw [Measure.volume_eq_prod, lintegral_prod _ m.aemeasurable, lintegral_prod _ hH.aemeasurable]
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, scaled ha fun x => ∫⁻ y, H (x, y), ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.2 hb).le, mul_inv, mul_comm a⁻¹]

/-- Seen along the third of three directions at right angles, with the other two on a slant. -/
lemma seen_slanted (n : ℕ) {e f : Space} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e, f⟫ = 0) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r : Space, weigh n (1 - ‖r‖ ^ 2) * F (a * ⟪e, r⟫, b * ⟪f, r⟫ + c * ⟪e, r⟫)
      = ENNReal.ofReal (a * b)⁻¹ * ((∫⁻ u, weigh n (1 - u ^ 2)) * ∫⁻ p : ℝ × ℝ, thick n (1 - ((p.1 / a) ^ 2 + ((p.2 - c * (p.1 / a)) / b) ^ 2)) * F p) := by
  have hG : Measurable fun q : (ℝ × ℝ) × ℝ => weigh n (1 - q.2) * F (a * q.1.1, b * q.1.2 + c * q.1.1) :=
    ((weigh_measurable n).comp (by fun_prop)).mul (hF.comp (by fun_prop))
  have s1 := by_two 1 (by simp) he hf hef hG
  have s2 : ∀ p : ℝ × ℝ, ∫⁻ z : EuclideanSpace ℝ (Fin 1), weigh n (1 - (p.1 ^ 2 + p.2 ^ 2 + ‖z‖ ^ 2)) = thick n (1 - (p.1 ^ 2 + p.2 ^ 2)) * ∫⁻ u, weigh n (1 - u ^ 2) := fun p => by
    rw [← column_weigh, ← ((volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))).lintegral_comp
      (by fun_prop : Measurable fun z : ℝ => weigh n (1 - (p.1 ^ 2 + p.2 ^ 2) - z ^ 2))]
    refine lintegral_congr fun z => ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, ← sub_sub]
    rfl
  have m1 : ∀ p : ℝ × ℝ, Measurable fun z : EuclideanSpace ℝ (Fin 1) => weigh n (1 - (p.1 ^ 2 + p.2 ^ 2 + ‖z‖ ^ 2)) := fun p => (weigh_measurable n).comp (by fun_prop)
  let H : ℝ × ℝ → ℝ≥0∞ := fun p => (∫⁻ u, weigh n (1 - u ^ 2)) * (thick n (1 - ((p.1 / a) ^ 2 + ((p.2 - c * (p.1 / a)) / b) ^ 2)) * F p)
  have m2 : Measurable fun p : ℝ × ℝ => thick n (1 - ((p.1 / a) ^ 2 + ((p.2 - c * (p.1 / a)) / b) ^ 2)) * F p := ((thick_measurable n).comp (by fun_prop)).mul hF
  have hH : Measurable H := m2.const_mul _
  rw [s1]
  have e1 : ∀ p : ℝ × ℝ, ∫⁻ z : EuclideanSpace ℝ (Fin 1), weigh n (1 - (p.1 ^ 2 + p.2 ^ 2 + ‖z‖ ^ 2)) * F (a * p.1, b * p.2 + c * p.1) = H (a * p.1, b * p.2 + c * p.1) := fun p => by
    rw [lintegral_mul_const _ (m1 p), s2]
    simp only [H]
    rw [mul_div_cancel_left₀ _ ha.ne', add_sub_cancel_right, mul_div_cancel_left₀ _ hb.ne']
    ring
  simp only [e1]
  rw [slanted ha hb c hH, lintegral_const_mul _ m2]

/-- **A linear map keeps the form of the cloud.** Let `g` and `h` be the two rows of the map as it is seen, to the right and up, with `p = g·g`, `q = g·h` and `r = h·h`.
Then at `(x, y)` on the picture the cloud is as thick as at the share `√s` of the way out, `s = (r x² - 2q xy + p y²)/(pr - q²)`, which is what `middle` works out. -/
theorem seen_through (n : ℕ) {g h : Space} (hd : 0 < ‖g‖ ^ 2 * ‖h‖ ^ 2 - ⟪g, h⟫ ^ 2) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r : Space, weigh n (1 - ‖r‖ ^ 2) * F (⟪g, r⟫, ⟪h, r⟫)
      = ENNReal.ofReal (√(‖g‖ ^ 2 * ‖h‖ ^ 2 - ⟪g, h⟫ ^ 2))⁻¹ * ((∫⁻ u, weigh n (1 - u ^ 2))
        * ∫⁻ p : ℝ × ℝ, thick n (1 - (‖h‖ ^ 2 * p.1 ^ 2 - 2 * ⟪g, h⟫ * p.1 * p.2 + ‖g‖ ^ 2 * p.2 ^ 2) / (‖g‖ ^ 2 * ‖h‖ ^ 2 - ⟪g, h⟫ ^ 2)) * F p) := by
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪g, h⟫ := ⟨_, rfl⟩
  rw [← hc] at hd ⊢
  obtain ⟨D, hD⟩ : ∃ D, D = ‖g‖ ^ 2 * ‖h‖ ^ 2 - c ^ 2 := ⟨_, rfl⟩
  rw [← hD] at hd ⊢
  have hg : 0 < ‖g‖ := by
    rcases (norm_nonneg g).eq_or_lt with h0 | h0
    · rw [← h0] at hD; nlinarith [sq_nonneg c]
    · exact h0
  -- Two directions at right angles in the plane of the two.
  obtain ⟨k, hk0⟩ : ∃ k, k = h - (c / ‖g‖ ^ 2) • g := ⟨_, rfl⟩
  have hgk : ⟪g, k⟫ = 0 := by
    rw [hk0, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ← hc]; field_simp; ring
  have hk2 : ‖k‖ ^ 2 = D / ‖g‖ ^ 2 := by
    have h1 : ⟪k, k⟫ = ⟪h, k⟫ := by
      nth_rewrite 1 [hk0]
      rw [inner_sub_left, inner_smul_left, hgk]; simp
    rw [← real_inner_self_eq_norm_sq, h1, hk0, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm g h, ← hc, hD]
    field_simp
  have hk : 0 < ‖k‖ := by
    rcases (norm_nonneg k).eq_or_lt with h0 | h0
    · have : 0 < D / ‖g‖ ^ 2 := by positivity
      rw [← hk2, ← h0] at this; norm_num at this
    · exact h0
  have n1 : ‖‖g‖⁻¹ • g‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hg.ne']
  have n2 : ‖‖k‖⁻¹ • k‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk.ne']
  have n3 : ⟪‖g‖⁻¹ • g, ‖k‖⁻¹ • k⟫ = 0 := by rw [inner_smul_left, inner_smul_right, hgk]; simp
  have s1 := seen_slanted n n1 n2 n3 hg hk (c / ‖g‖) hF
  have e1 : ∀ r : Space, ‖g‖ * ⟪‖g‖⁻¹ • g, r⟫ = ⟪g, r⟫ := fun r => by rw [inner_smul_left, conj_trivial, mul_inv_cancel_left₀ hg.ne']
  have e2 : ∀ r : Space, ‖k‖ * ⟪‖k‖⁻¹ • k, r⟫ + c / ‖g‖ * ⟪‖g‖⁻¹ • g, r⟫ = ⟪h, r⟫ := fun r => by
    rw [inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, mul_inv_cancel_left₀ hk.ne', hk0, inner_sub_left, inner_smul_left, conj_trivial]
    field_simp; ring
  have e3 : ∀ x y : ℝ, (x / ‖g‖) ^ 2 + ((y - c / ‖g‖ * (x / ‖g‖)) / ‖k‖) ^ 2 = (‖h‖ ^ 2 * x ^ 2 - 2 * c * x * y + ‖g‖ ^ 2 * y ^ 2) / D := fun x y => by
    have hh : ‖h‖ ^ 2 = (D + c ^ 2) / ‖g‖ ^ 2 := by rw [hD]; field_simp; ring
    rw [div_pow _ ‖k‖, hk2, hh]
    field_simp; ring
  have e4 : ‖g‖ * ‖k‖ = √D := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖g‖ * ‖k‖), mul_pow, hk2]; congr 1; field_simp
  simp only [e1, e2, e3, e4] at s1
  exact s1

end QMKitChecks.Noise
