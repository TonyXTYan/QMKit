/-
How two particles share an energy, and their phase space: what `momentum`, `angular` and `width` of `demos/parts/feynman.js` start from.
-/
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import QMKitChecks.BallSpace

/-!
# Two particles and their phase space

A rate is `|ℳ|²` summed over all momenta that the particles in the end can have, `(2π)⁴ δ⁴(P − Σp) Π d³p/((2π)³ 2E)`. That is the only thing taken for granted here. A delta
function is not a
function, so `g(E₁ + E₂)` stands in its place with any `g`, and what is left multiplying `g(E)` is the phase space at the energy `E`. All integrals are of what is not negative, so
none needs to
be shown to be finite.

* `axial` : `∫ d³p` of what depends on `|p|` and on the angle to some direction is `2π ∫ p² dp ∫ dcos θ`.
* `momentum_of_energies`, `energies_add`, `energy_share` : `momentum` is the one momentum with which two particles have the energy `E` together, and how they share it.
* `hasDerivAt_energies` : `d(E₁ + E₂)/dp = p (E₁ + E₂)/(E₁E₂)`, which is what the delta function of the energy leaves behind.
* `total_momentum` : the one of the momentum leaves `d³p₁` with `p₂ = P − p₁`.
* `two_body` : **the phase space of two is `p/(16π² E) dΩ`**. `density_unique` : no other answer would do.
-/

namespace QMKitChecks.Kinematics

open MeasureTheory Real Set
open QMKitChecks.Collapse (Space along along_volume axis norm_axis turn)
open scoped ENNReal RealInnerProductSpace

/-! ### Space by distance and angle -/

/-- `∫ d³p` of something that depends on the distance and the height along the first axis only is `2π ∫ r² dr ∫ dcos θ`. -/
theorem axial_axis {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ p : Space, H (‖p‖, p 0) = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (r ^ 2) * H (r, r * c) := by
  have hG : Measurable fun q : ℝ × ℝ => H (√q.2, q.1) := by fun_prop
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 < p.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h1 := along_volume.lintegral_comp hG
  simp only [along, Real.sqrt_sq (norm_nonneg _)] at h1
  rw [h1, lintegral_smul_measure, ← lintegral_indicator hs, Measure.volume_eq_prod, lintegral_prod_symm' _ (hG.indicator hs)]
  have inner : ∀ v : ℝ, ∫⁻ h, {p : ℝ × ℝ | p.1 ^ 2 < p.2}.indicator (fun q => H (√q.2, q.1)) (h, v)
      = (Ioi (0 : ℝ)).indicator (fun v => ∫⁻ h in Ioo (-√v) √v, H (√v, h)) v := by
    intro v
    rcases le_or_gt v 0 with hv | hv
    · rw [indicator_of_notMem (by simpa using hv)]
      rw [lintegral_eq_zero_iff (by exact (hG.indicator hs).comp (by fun_prop))]
      refine Filter.Eventually.of_forall fun h => ?_
      simp only [indicator, mem_ofPred_eq, Pi.zero_apply]
      rw [ite_eq_right]; nlinarith [sq_nonneg h]
    · rw [indicator_of_mem (by simpa using hv), ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext h
      simp only [indicator, mem_ofPred_eq, mem_Ioo, ← abs_lt]
      congr 1
      rw [← sq_abs h, Real.lt_sqrt (abs_nonneg h)]
  simp_rw [inner]
  rw [lintegral_indicator measurableSet_Ioi]
  have im : (fun r : ℝ => r ^ 2) '' Ioi 0 = Ioi 0 := by
    ext v; constructor
    · rintro ⟨r, hr, rfl⟩; exact pow_pos (mem_Ioi.1 hr) 2
    · intro hv; exact ⟨√v, Real.sqrt_pos.2 hv, Real.sq_sqrt (le_of_lt hv)⟩
  have ch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f := fun r : ℝ => r ^ 2) (f' := fun r => 2 * r) (s := Ioi 0)
    (fun x _ => by simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt)
    (fun x hx y hy h => (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1 h) (fun v => ∫⁻ h in Ioo (-√v) √v, H (√v, h))
  rw [im] at ch
  rw [ch, smul_eq_mul, mul_comm 2 π, ENNReal.ofReal_mul pi_pos.le, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have im2 : (fun c : ℝ => r * c) '' Ioo (-1) 1 = Ioo (-r) r := by
    rw [image_mul_left_Ioo hr]; simp
  have ch2 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (f := fun c : ℝ => r * c) (f' := fun _ => r) (s := Ioo (-1) 1)
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul r).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ hr.ne' h) (fun h => H (r, h))
  rw [im2] at ch2
  simp only [Real.sqrt_sq hr.le]
  rw [ch2, abs_of_pos hr, abs_of_pos (by positivity), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext c
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

/-- The same about any direction `a`, however long. -/
theorem axial {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) (a : Space) :
    ∫⁻ p : Space, H (‖p‖, ⟪a, p⟫) = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (r ^ 2) * H (r, ‖a‖ * r * c) := by
  obtain ⟨φ, hφ⟩ := turn a
  have hm : Measurable fun p : Space => H (‖p‖, ⟪a, p⟫) := by fun_prop
  rw [← φ.measurePreserving.lintegral_comp hm]
  have e : ∀ p : Space, H (‖φ p‖, ⟪a, φ p⟫) = (fun q : ℝ × ℝ => H (q.1, ‖a‖ * q.2)) (‖p‖, p 0) := by
    intro p
    have : ⟪a, φ p⟫ = ‖a‖ * p 0 := by
      nth_rewrite 1 [← hφ]
      rw [φ.inner_map_map, inner_smul_left, axis, EuclideanSpace.inner_single_left]; simp
    rw [φ.norm_map, this]
  rw [lintegral_congr e, axial_axis (H := fun q : ℝ × ℝ => H (q.1, ‖a‖ * q.2)) (by fun_prop)]
  simp only [mul_assoc]

/-! ### Two particles -/

/-- `Math.hypot(p, m)`: the energy of a particle of the mass `m` with the momentum `p`. -/
noncomputable def energy (m p : ℝ) : ℝ := √(p ^ 2 + m ^ 2)

/-- `momentum(E, a, b)` in the code. -/
noncomputable def momentum (E a b : ℝ) : ℝ := if E ≤ a + b then 0 else √((E ^ 2 - (a + b) ^ 2) * (E ^ 2 - (a - b) ^ 2)) / (2 * E)

theorem energy_sq (m p : ℝ) : energy m p ^ 2 = p ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
theorem energy_nonneg (m p : ℝ) : 0 ≤ energy m p := Real.sqrt_nonneg _
theorem energy_pos (m : ℝ) {p : ℝ} (hp : 0 < p) : 0 < energy m p := Real.sqrt_pos.2 (by positivity)
theorem energy_gt {m p : ℝ} (hm : 0 ≤ m) (hp : 0 < p) : m < energy m p := (Real.lt_sqrt hm).2 (by nlinarith)
@[fun_prop] theorem measurable_energy (m : ℝ) : Measurable (energy m) := by unfold energy; fun_prop

theorem momentum_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (E : ℝ) : 0 ≤ momentum E a b := by
  unfold momentum
  split_ifs with h
  · exact le_rfl
  · exact div_nonneg (sqrt_nonneg _) (by linarith)

private lemma inside_pos {E a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b < E) : 0 < (E ^ 2 - (a + b) ^ 2) * (E ^ 2 - (a - b) ^ 2) := by
  apply mul_pos <;> nlinarith [mul_nonneg ha hb]

theorem momentum_pos {E a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b < E) : 0 < momentum E a b := by
  rw [momentum, ite_eq_right (not_le.2 h)]
  exact div_pos (sqrt_pos.2 (inside_pos ha hb h)) (by linarith)

theorem momentum_sq {E a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b < E) :
    momentum E a b ^ 2 = (E ^ 2 - (a + b) ^ 2) * (E ^ 2 - (a - b) ^ 2) / (4 * E ^ 2) := by
  rw [momentum, ite_eq_right (not_le.2 h), div_pow, sq_sqrt (inside_pos ha hb h).le]
  ring

/-- How the energy `E` is shared. (`StandardModel.energy_one` says the same.) -/
theorem energy_share {E a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b < E) : energy a (momentum E a b) = (E ^ 2 + a ^ 2 - b ^ 2) / (2 * E) := by
  have hE : 0 < E := by linarith
  have sq : momentum E a b ^ 2 + a ^ 2 = ((E ^ 2 + a ^ 2 - b ^ 2) / (2 * E)) ^ 2 := by
    rw [momentum_sq ha hb h]; field_simp; ring
  rw [energy, sq, sqrt_sq]
  apply div_nonneg _ (by linarith)
  nlinarith [mul_nonneg ha hb]

theorem momentum_swap (E a b : ℝ) : momentum E a b = momentum E b a := by
  unfold momentum
  rw [add_comm a b, show (a - b) ^ 2 = (b - a) ^ 2 by ring]

theorem energies_add {E a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b < E) : energy a (momentum E a b) + energy b (momentum E a b) = E := by
  rw [energy_share ha hb h, momentum_swap, energy_share hb ha (by linarith)]
  have hE : 0 < E := by linarith
  field_simp
  ring

/-- `momentum` undoes the sum of the energies: there is no other momentum with this energy. -/
theorem momentum_of_energies {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) : momentum (energy a r + energy b r) a b = r := by
  have h : a + b < energy a r + energy b r := add_lt_add (energy_gt ha hr) (energy_gt hb hr)
  have hE : 0 < energy a r + energy b r := by linarith
  have key : ((energy a r + energy b r) ^ 2 - (a + b) ^ 2) * ((energy a r + energy b r) ^ 2 - (a - b) ^ 2) = (r * (2 * (energy a r + energy b r))) ^ 2 := by
    have hA := energy_sq a r
    have hB := energy_sq b r
    generalize energy a r = A at *
    generalize energy b r = B at *
    have ea : a ^ 2 = A ^ 2 - r ^ 2 := by linarith
    have eb : b ^ 2 = B ^ 2 - r ^ 2 := by linarith
    have : ((A + B) ^ 2 - (a + b) ^ 2) * ((A + B) ^ 2 - (a - b) ^ 2) = ((A + B) ^ 2 - a ^ 2 - b ^ 2) ^ 2 - 4 * a ^ 2 * b ^ 2 := by ring
    rw [this, ea, eb]; ring
  rw [momentum, ite_eq_right (not_le.2 h), key, sqrt_sq (by positivity)]
  field_simp

theorem hasDerivAt_energy (m : ℝ) {p : ℝ} (hp : 0 < p) : HasDerivAt (energy m) (p / energy m p) p := by
  have h : HasDerivAt (fun p : ℝ => p ^ 2 + m ^ 2) (2 * p) p := by simpa using (hasDerivAt_pow 2 p).add_const (m ^ 2)
  change HasDerivAt (fun p => √(p ^ 2 + m ^ 2)) (p / √(p ^ 2 + m ^ 2)) p
  convert h.sqrt (by positivity) using 1
  field_simp

/-- **From momentum to energy**: `d(E₁ + E₂)/dp = p (E₁ + E₂)/(E₁E₂)`, which is what the delta function of the energy leaves behind. -/
theorem hasDerivAt_energies (a b : ℝ) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun p => energy a p + energy b p) (p * (energy a p + energy b p) / (energy a p * energy b p)) p := by
  convert (hasDerivAt_energy a hp).add (hasDerivAt_energy b hp) using 1
  have := energy_pos a hp
  have := energy_pos b hp
  field_simp
  ring

private lemma energies_image {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (fun p => energy a p + energy b p) '' Ioi 0 = Ioi (a + b) := by
  ext E; constructor
  · rintro ⟨r, hr, rfl⟩; exact add_lt_add (energy_gt ha hr) (energy_gt hb hr)
  · intro h; exact ⟨momentum E a b, momentum_pos ha hb h, energies_add ha hb h⟩

/-- Any two momenta are a total and one of them. So the delta function of the momentum in `(2π)⁴ δ⁴(P − p₁ − p₂) d³p₁ d³p₂` leaves `d³p₁` with `p₂ = P − p₁`, and `p₂ = −p₁`
about the common middle. -/
theorem total_momentum {H : Space × Space → ℝ≥0∞} (hH : Measurable H) : ∫⁻ p₁, ∫⁻ p₂, H (p₁, p₂) = ∫⁻ P : Space, ∫⁻ p₁, H (p₁, P - p₁) := by
  rw [lintegral_lintegral_swap (f := fun P p₁ => H (p₁, P - p₁)) (by fun_prop)]
  congr 1; ext p₁
  exact (lintegral_sub_right_eq_self (fun p => H (p₁, p)) p₁).symm

/-- `∫ (2π)⁴ δ³(p₁ + p₂) d³p₁/((2π)³ 2E₁) d³p₂/((2π)³ 2E₂) F g(E₁ + E₂)`, two particles with opposite momenta. `F` is `|ℳ|²` by `|p|` and the cosine of the angle to the direction
`n`, and `g` stands where the delta function of the energy does, `δ(E − E₁ − E₂)`: what multiplies `g(E)` once this is an integral over `E` is the phase space at `E`. -/
noncomputable def twoBody (a b : ℝ) (n : Space) (F : ℝ × ℝ → ℝ≥0∞) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p : Space, ENNReal.ofReal ((2 * π) ^ 4 / (((2 * π) ^ 3 * (2 * energy a ‖p‖)) * ((2 * π) ^ 3 * (2 * energy b ‖p‖))))
    * F (‖p‖, ⟪n, p⟫ / ‖p‖) * g (energy a ‖p‖ + energy b ‖p‖)

/-- There is only one answer to that question, up to single energies: two densities that give the same with every `g` are the same almost everywhere. -/
theorem density_unique {D D' : ℝ → ℝ≥0∞} (hD : Measurable D) (hD' : Measurable D') (h : ∀ g : ℝ → ℝ≥0∞, Measurable g → ∫⁻ E, g E * D E = ∫⁻ E, g E * D' E) : D =ᵐ[volume] D' := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hD hD' fun s hs _ => ?_
  have := h (s.indicator 1) (measurable_one.indicator hs)
  rw [← lintegral_indicator hs, ← lintegral_indicator hs]
  refine Eq.trans ?_ (this.trans ?_) <;>
  · congr 1; ext E
    by_cases hE : E ∈ s <;> simp [hE]

/-- What the phase space of two comes to: `p/(16π²E) ∫ F dΩ`. -/
noncomputable def lipsTwo (E a b : ℝ) (F : ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (momentum E a b / (16 * π ^ 2 * E)) * (ENNReal.ofReal (2 * π) * ∫⁻ c in Ioo (-1 : ℝ) 1, F (momentum E a b, c))

/-- **The phase space of two particles** is `p/(16π²E) dΩ`. -/
theorem two_body {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : Space} (hn : ‖n‖ = 1) {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    twoBody a b n F g = ∫⁻ E in Ioi (a + b), g E * lipsTwo E a b F := by
  let H : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal ((2 * π) ^ 4 / (((2 * π) ^ 3 * (2 * energy a q.1)) * ((2 * π) ^ 3 * (2 * energy b q.1))))
    * F (q.1, q.2 / q.1) * g (energy a q.1 + energy b q.1)
  have hH : Measurable H := by fun_prop
  have h1 := axial hH n
  have ch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (s := Ioi 0) (f := fun p => energy a p + energy b p)
    (fun x hx => (hasDerivAt_energies a b hx).hasDerivWithinAt)
    (fun x hx y hy h => by simpa [momentum_of_energies ha hb hx, momentum_of_energies ha hb hy] using congrArg (fun E => momentum E a b) h)
    (fun E => g E * lipsTwo E a b F)
  rw [energies_image ha hb] at ch
  rw [twoBody, h1, ch, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have hA := energy_pos a hr
  have hB := energy_pos b hr
  simp only [lipsTwo, momentum_of_energies ha hb hr, H, hn, one_mul]
  have e : ∀ c : ℝ, r * c / r = c := fun c => by field_simp
  simp only [e]
  have hf : Measurable fun c => F (r, c) := by fun_prop
  rw [abs_of_pos (by positivity)]
  calc _ = ∫⁻ c in Ioo (-1 : ℝ) 1, (ENNReal.ofReal (2 * π) * ENNReal.ofReal (r ^ 2)
          * ENNReal.ofReal ((2 * π) ^ 4 / (((2 * π) ^ 3 * (2 * energy a r)) * ((2 * π) ^ 3 * (2 * energy b r)))) * g (energy a r + energy b r)) * F (r, c) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1; ext c; ring
    _ = _ := by
        rw [lintegral_const_mul _ hf, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        have : (2 * π) * r ^ 2 * ((2 * π) ^ 4 / (((2 * π) ^ 3 * (2 * energy a r)) * ((2 * π) ^ 3 * (2 * energy b r))))
            = r * (energy a r + energy b r) / (energy a r * energy b r) * (r / (16 * π ^ 2 * (energy a r + energy b r))) * (2 * π) := by
          field_simp; ring
        rw [this, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring

end QMKitChecks.Kinematics
