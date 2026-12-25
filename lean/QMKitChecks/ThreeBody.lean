/-
The phase space of three particles, as `width` in `demos/parts/feynman.js` has it.
-/
import QMKitChecks.Kinematics

/-!
# Three particles and their phase space

As in `Kinematics.lean`, from `(2π)⁴ δ⁴(P − Σp) Π d³p/((2π)³ 2E)` and nothing else, for an `|ℳ|²` that depends on the three energies.

* `from_momentum`, `from_angle` : `p dp = E dE`, and `E₂ dE₂ = |p₁||p₃| dcos θ` for the angle between the other two.
* `dalitz_flat` : **in the energies of two of them phase space is flat**, `dE₁ dE₃/(32π³)`, over the energies for which some angle fits.
* `moved_sq` : the energies that the code gets with `boost` belong to momenta on shell.
* `three_body` : **the same is `q p₃/(64π³ √s₁₂ W) ds₁₂ dcos θ`**, over `s₁₂` from `(m₁ + m₂)²` to `(W − m₃)²` and all angles in the pair 1 2, which is what `width` adds up. The
  limits are not put in:
  they come out as the edge of the Dalitz plot.
-/

namespace QMKitChecks.ThreeBody

open MeasureTheory Real Set
open QMKitChecks.Collapse (Space axis)
open QMKitChecks.Kinematics
open scoped ENNReal RealInnerProductSpace

/-! ### Three particles -/

/-- `∫ (2π)⁴ δ³(p₁ + p₂ + p₃) Π d³pᵢ/((2π)³ 2Eᵢ) F g(E₁ + E₂ + E₃)`, with `p₂ = −p₁ − p₃`. `F` is `|ℳ|²`: once the spins are summed over and nothing has a direction to begin with,
it depends on products of momenta only, and these are fixed by the three energies. -/
noncomputable def threeBody (m₁ m₂ m₃ : ℝ) (F : ℝ × ℝ × ℝ → ℝ≥0∞) (g : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ p₃ : Space, ∫⁻ p₁ : Space,
    ENNReal.ofReal ((2 * π) ^ 4 / (((2 * π) ^ 3 * (2 * energy m₁ ‖p₁‖)) * ((2 * π) ^ 3 * (2 * energy m₂ ‖p₁ + p₃‖)) * ((2 * π) ^ 3 * (2 * energy m₃ ‖p₃‖))))
      * F (energy m₁ ‖p₁‖, energy m₂ ‖p₁ + p₃‖, energy m₃ ‖p₃‖) * g (energy m₁ ‖p₁‖ + energy m₂ ‖p₁ + p₃‖ + energy m₃ ‖p₃‖)

/-- What the energies `e₁` and `e₃` of two of the three can be if there is `W` in all: some angle between their momenta gives the third the rest. -/
def dalitz (m₁ m₂ m₃ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {q | m₁ < q.2.1 ∧ m₃ < q.2.2 ∧ q.2.1 + q.2.2 < q.1 ∧
    |(q.1 - q.2.1 - q.2.2) ^ 2 - m₂ ^ 2 - (q.2.1 ^ 2 - m₁ ^ 2) - (q.2.2 ^ 2 - m₃ ^ 2)| < 2 * √(q.2.1 ^ 2 - m₁ ^ 2) * √(q.2.2 ^ 2 - m₃ ^ 2)}

theorem measurableSet_dalitz (m₁ m₂ m₃ : ℝ) : MeasurableSet (dalitz m₁ m₂ m₃) := by
  unfold dalitz
  simp only [ofPred_and]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)) <;> exact measurableSet_lt (by fun_prop) (by fun_prop)

private lemma energy_image {m : ℝ} (hm : 0 ≤ m) : energy m '' Ioi 0 = Ioi m := by
  ext e; constructor
  · rintro ⟨r, hr, rfl⟩; exact energy_gt hm hr
  · intro h
    have h : m < e := h
    have h0 : 0 < e ^ 2 - m ^ 2 := by nlinarith
    exact ⟨√(e ^ 2 - m ^ 2), sqrt_pos.2 h0, by rw [energy, sq_sqrt h0.le, sub_add_cancel, sqrt_sq (by linarith)]⟩

/-- `p dp = E dE` for one particle. -/
theorem from_momentum {m : ℝ} (hm : 0 ≤ m) (f : ℝ → ℝ≥0∞) : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / energy m r) * f (energy m r) = ∫⁻ e in Ioi m, f e := by
  have ch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (s := Ioi 0) (f := energy m)
    (fun x hx => (hasDerivAt_energy m hx).hasDerivWithinAt)
    (fun x hx y hy h => by
      have := congrArg (· ^ 2) h
      simp only [energy_sq, add_left_inj] at this
      exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hy) two_ne_zero).1 this) f
  rw [energy_image hm] at ch
  rw [ch]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  have := energy_pos m hr
  rw [abs_of_pos (by positivity)]

/-- `dcos θ` between two momenta `r` and `s` becomes the energy of the third: `dE₂ = r s dcos θ/E₂`. -/
theorem from_angle (m : ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (f : ℝ → ℝ≥0∞) :
    ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (r * s / energy m √(r ^ 2 + s ^ 2 + 2 * (s * r * c))) * f (energy m √(r ^ 2 + s ^ 2 + 2 * (s * r * c)))
      = ∫⁻ e in {e | 0 < e ∧ |e ^ 2 - m ^ 2 - r ^ 2 - s ^ 2| < 2 * r * s}, f e := by
  have hrs : 0 < r * s := mul_pos hr hs
  have pos : ∀ c ∈ Ioo (-1 : ℝ) 1, 0 < r ^ 2 + s ^ 2 + 2 * (s * r * c) := by
    intro c hc
    nlinarith [sq_nonneg (r - s), hc.1]
  have e2 : ∀ c ∈ Ioo (-1 : ℝ) 1, energy m √(r ^ 2 + s ^ 2 + 2 * (s * r * c)) = √(r ^ 2 + s ^ 2 + 2 * (s * r * c) + m ^ 2) := by
    intro c hc; rw [energy, sq_sqrt (pos c hc).le]
  have im : (fun c => √(r ^ 2 + s ^ 2 + 2 * (s * r * c) + m ^ 2)) '' Ioo (-1) 1 = {e | 0 < e ∧ |e ^ 2 - m ^ 2 - r ^ 2 - s ^ 2| < 2 * r * s} := by
    ext e; constructor
    · rintro ⟨c, hc, rfl⟩
      have h := pos c hc
      refine ⟨sqrt_pos.2 (by positivity), ?_⟩
      simp only []
      rw [sq_sqrt (by positivity), abs_lt]
      constructor <;> nlinarith [hc.1, hc.2]
    · rintro ⟨h0, h⟩
      rw [abs_lt] at h
      refine ⟨(e ^ 2 - m ^ 2 - r ^ 2 - s ^ 2) / (2 * r * s), ⟨by rw [lt_div_iff₀ (by positivity)]; linarith, by rw [div_lt_one (by positivity)]; linarith⟩, ?_⟩
      have : r ^ 2 + s ^ 2 + 2 * (s * r * ((e ^ 2 - m ^ 2 - r ^ 2 - s ^ 2) / (2 * r * s))) + m ^ 2 = e ^ 2 := by field_simp; ring
      simp only []
      rw [this, sqrt_sq h0.le]
  have ch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (s := Ioo (-1) 1) (f := fun c => √(r ^ 2 + s ^ 2 + 2 * (s * r * c) + m ^ 2))
    (f' := fun c => r * s / √(r ^ 2 + s ^ 2 + 2 * (s * r * c) + m ^ 2))
    (fun c hc => by
      have h := pos c hc
      have d : HasDerivAt (fun c => r ^ 2 + s ^ 2 + 2 * (s * r * c) + m ^ 2) (2 * (s * r)) c := by
        simpa using ((((hasDerivAt_id c).const_mul (s * r)).const_mul 2).const_add (r ^ 2 + s ^ 2)).add_const (m ^ 2)
      convert (d.sqrt (by positivity)).hasDerivWithinAt using 1
      field_simp)
    (fun x hx y hy h => by
      have hx' := pos x hx
      have hy' := pos y hy
      have := (sqrt_inj (by positivity) (by positivity)).1 h
      have : s * r * x = s * r * y := by linarith
      exact mul_left_cancel₀ (mul_pos hs hr).ne' this) f
  rw [im] at ch
  rw [ch]
  refine setLIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
  have h := pos c hc
  rw [e2 c hc, abs_of_pos (by positivity)]

/-- What is integrated in `threeBody`, by `s = |p₃|`, `r = |p₁|` and `x = p₁·p₃`. -/
private noncomputable def kern (m₁ m₂ m₃ : ℝ) (F : ℝ × ℝ × ℝ → ℝ≥0∞) (g : ℝ → ℝ≥0∞) (s : ℝ) (q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * π) ^ 4 / (((2 * π) ^ 3 * (2 * energy m₁ q.1)) * ((2 * π) ^ 3 * (2 * energy m₂ √(q.1 ^ 2 + s ^ 2 + 2 * q.2))) * ((2 * π) ^ 3 * (2 * energy m₃ s))))
      * F (energy m₁ q.1, energy m₂ √(q.1 ^ 2 + s ^ 2 + 2 * q.2), energy m₃ s) * g (energy m₁ q.1 + energy m₂ √(q.1 ^ 2 + s ^ 2 + 2 * q.2) + energy m₃ s)

/-- What is left of it over the Dalitz plot. -/
private noncomputable def plot (m₁ m₂ m₃ : ℝ) (F : ℝ × ℝ × ℝ → ℝ≥0∞) (g : ℝ → ℝ≥0∞) : ℝ × ℝ × ℝ → ℝ≥0∞ :=
  (dalitz m₁ m₂ m₃).indicator fun q => F (q.2.1, q.1 - q.2.1 - q.2.2, q.2.2) * g q.1

private lemma measurable_kern (m₁ m₂ m₃ : ℝ) {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun q : ℝ × ℝ × ℝ => kern m₁ m₂ m₃ F g q.1 q.2 := by
  unfold kern
  fun_prop

private lemma measurable_plot (m₁ m₂ m₃ : ℝ) {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {g : ℝ → ℝ≥0∞} (hg : Measurable g) : Measurable (plot m₁ m₂ m₃ F g) :=
  Measurable.indicator (by fun_prop) (measurableSet_dalitz m₁ m₂ m₃)

private lemma sqrt_energy (m : ℝ) {r : ℝ} (hr : 0 < r) : √(energy m r ^ 2 - m ^ 2) = r := by rw [energy_sq, add_sub_cancel_right, sqrt_sq hr.le]

private lemma one_angle {m₁ m₂ m₃ : ℝ} (F : ℝ × ℝ × ℝ → ℝ≥0∞) (g : ℝ → ℝ≥0∞) (h₁ : 0 ≤ m₁) (h₃ : 0 ≤ m₃)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (r ^ 2) * kern m₁ m₂ m₃ F g s (r, s * r * c)
      = ENNReal.ofReal (r / energy m₁ r) * (ENNReal.ofReal (1 / (256 * π ^ 5 * energy m₃ s * s)) * ∫⁻ W, plot m₁ m₂ m₃ F g (W, energy m₁ r, energy m₃ s)) := by
  have hA := energy_pos m₁ hr
  have hC := energy_pos m₃ hs
  have hreg : MeasurableSet {e : ℝ | 0 < e ∧ |e ^ 2 - m₂ ^ 2 - r ^ 2 - s ^ 2| < 2 * r * s} := by
    simp only [ofPred_and]
    exact MeasurableSet.inter (measurableSet_lt (by fun_prop) (by fun_prop)) (measurableSet_lt (by fun_prop) (by fun_prop))
  have h := from_angle m₂ hr hs (fun e => ENNReal.ofReal (r / (256 * π ^ 5 * energy m₁ r * energy m₃ s * s))
    * (F (energy m₁ r, e, energy m₃ s) * g (energy m₁ r + e + energy m₃ s)))
  have e1 : ENNReal.ofReal (r / energy m₁ r) * (ENNReal.ofReal (1 / (256 * π ^ 5 * energy m₃ s * s)) * ∫⁻ W, plot m₁ m₂ m₃ F g (W, energy m₁ r, energy m₃ s))
      = ENNReal.ofReal (r / (256 * π ^ 5 * energy m₁ r * energy m₃ s * s)) * ∫⁻ W, plot m₁ m₂ m₃ F g (W, energy m₁ r, energy m₃ s) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp
  rw [e1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_indicator hreg] at h
  refine Eq.trans ?_ ((h.trans (lintegral_sub_right_eq_self _ (energy m₁ r + energy m₃ s)).symm).trans ?_)
  · refine setLIntegral_congr_fun measurableSet_Ioo fun c hc => ?_
    have hx : 0 < r ^ 2 + s ^ 2 + 2 * (s * r * c) := by nlinarith [sq_nonneg (r - s), hc.1, mul_pos hr hs]
    have hB := energy_pos m₂ (sqrt_pos.2 hx)
    simp only [kern]
    generalize energy m₂ √(r ^ 2 + s ^ 2 + 2 * (s * r * c)) = B at *
    have k : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal ((2 * π) ^ 4 / (((2 * π) ^ 3 * (2 * energy m₁ r)) * ((2 * π) ^ 3 * (2 * B)) * ((2 * π) ^ 3 * (2 * energy m₃ s))))
        = ENNReal.ofReal (r * s / B) * ENNReal.ofReal (r / (256 * π ^ 5 * energy m₁ r * energy m₃ s * s)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp; ring
    rw [mul_assoc, ← mul_assoc, k]
    ring
  · congr 1; ext W
    simp only [plot, indicator, dalitz, mem_ofPred_eq, sqrt_energy m₁ hr, sqrt_energy m₃ hs, energy_gt h₁ hr, energy_gt h₃ hs, true_and]
    have c1 : W - (energy m₁ r + energy m₃ s) = W - energy m₁ r - energy m₃ s := by ring
    have c2 : energy m₁ r + (W - energy m₁ r - energy m₃ s) + energy m₃ s = W := by ring
    have c3 : energy m₁ r ^ 2 - m₁ ^ 2 = r ^ 2 := by rw [energy_sq]; ring
    have c4 : energy m₃ s ^ 2 - m₃ ^ 2 = s ^ 2 := by rw [energy_sq]; ring
    have c5 : 0 < W - energy m₁ r - energy m₃ s ↔ energy m₁ r + energy m₃ s < W := by constructor <;> intro h <;> linarith
    rw [c1, c2, c3, c4]
    simp only [c5]
    split_ifs <;> simp

attribute [local irreducible] kern plot

private lemma measurable_twice {K : ℝ × ℝ × ℝ → ℝ≥0∞} (hK : Measurable K) :
    Measurable fun s : ℝ => ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (r ^ 2) * K (s, r, s * r * c) := by
  refine Measurable.const_mul ?_ _
  refine Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (q.2 ^ 2) * K (q.1, q.2, q.1 * q.2 * c)) ?_
  refine Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (q.1.2 ^ 2) * K (q.1.1, q.1.2, q.1.1 * q.1.2 * q.2)) ?_
  fun_prop

/-- **Three particles in the coordinates of their energies**: phase space is flat there, `dE₁ dE₃/(32π³)` over the Dalitz plot. -/
theorem dalitz_flat {m₁ m₂ m₃ : ℝ} (h₁ : 0 ≤ m₁) (h₃ : 0 ≤ m₃) {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    threeBody m₁ m₂ m₃ F g = ∫⁻ W, g W * (ENNReal.ofReal (1 / (32 * π ^ 3)) * ∫⁻ e₃, ∫⁻ e₁ in {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃}, F (e₁, W - e₁ - e₃, e₃)) := by
  have hK := measurable_kern m₁ m₂ m₃ hF hg
  have hP := measurable_plot m₁ m₂ m₃ hF hg
  let G : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ W, plot m₁ m₂ m₃ F g (W, q)
  have hG : Measurable G := hP.lintegral_prod_left'
  let J : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (r ^ 2) * kern m₁ m₂ m₃ F g s (r, s * r * c)
  have hJ : Measurable J := measurable_twice (K := fun q => kern m₁ m₂ m₃ F g q.1 q.2) hK
  have a1 : ∀ p₃ : Space, ∫⁻ p₁ : Space,
    ENNReal.ofReal ((2 * π) ^ 4 / (((2 * π) ^ 3 * (2 * energy m₁ ‖p₁‖)) * ((2 * π) ^ 3 * (2 * energy m₂ ‖p₁ + p₃‖)) * ((2 * π) ^ 3 * (2 * energy m₃ ‖p₃‖))))
      * F (energy m₁ ‖p₁‖, energy m₂ ‖p₁ + p₃‖, energy m₃ ‖p₃‖) * g (energy m₁ ‖p₁‖ + energy m₂ ‖p₁ + p₃‖ + energy m₃ ‖p₃‖) = J ‖p₃‖ := by
    intro p₃
    have hKs : Measurable (kern m₁ m₂ m₃ F g ‖p₃‖) := hK.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (‖p₃‖, q))
    refine Eq.trans ?_ (axial hKs p₃)
    congr 1; ext p₁
    have : ‖p₁ + p₃‖ = √(‖p₁‖ ^ 2 + ‖p₃‖ ^ 2 + 2 * ⟪p₃, p₁⟫) := by
      rw [← sqrt_sq (norm_nonneg (p₁ + p₃)), norm_add_sq_real, real_inner_comm]; congr 1; ring
    unfold kern
    simp only [this]
  have a2 := axial (H := fun q => J q.1) (by fun_prop) axis
  rw [threeBody, lintegral_congr a1, a2]
  -- the angle, then `|p₁|`, then `|p₃|`
  have a3 : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ _ in Ioo (-1 : ℝ) 1, ENNReal.ofReal (s ^ 2) * J s
      = ENNReal.ofReal (1 / (64 * π ^ 4)) * (ENNReal.ofReal (s / energy m₃ s) * ∫⁻ e₁ in Ioi m₁, G (e₁, energy m₃ s)) := by
    intro s hs
    have hs : 0 < s := hs
    have hC := energy_pos m₃ hs
    have : J s = ENNReal.ofReal (2 * π) * (ENNReal.ofReal (1 / (256 * π ^ 5 * energy m₃ s * s)) * ∫⁻ e₁ in Ioi m₁, G (e₁, energy m₃ s)) := by
      simp only [J]
      rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr => one_angle F g h₁ h₃ hr hs, from_momentum h₁ (fun e₁ => ENNReal.ofReal (1 / (256 * π ^ 5 * energy m₃ s * s)) * G (e₁, energy m₃ s)),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [setLIntegral_const, this, Real.volume_Ioo, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    congr 2; field_simp; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi a3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, from_momentum h₃ (fun e₃ => ∫⁻ e₁ in Ioi m₁, G (e₁, e₃)),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), show 2 * π * (1 / (64 * π ^ 4)) = 1 / (32 * π ^ 3) by field_simp; norm_num]
  -- nothing is outside the plot
  have off : ∀ W e₁ e₃, ¬ (m₁ < e₁ ∧ m₃ < e₃) → plot m₁ m₂ m₃ F g (W, e₁, e₃) = 0 := by
    intro W e₁ e₃ h
    unfold plot
    exact indicator_of_notMem (fun hd : (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃ => h ⟨hd.1, hd.2.1⟩) _
  have b1 : ∀ e₃, ∫⁻ e₁ in Ioi m₁, G (e₁, e₃) = ∫⁻ e₁, G (e₁, e₃) := by
    intro e₃
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext e₁
    by_cases h : e₁ ∈ Ioi m₁
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      simp only [G, off _ e₁ e₃ fun hh => h hh.1, lintegral_zero]
  have b2 : ∫⁻ e₃ in Ioi m₃, ∫⁻ e₁ in Ioi m₁, G (e₁, e₃) = ∫⁻ e₃, ∫⁻ e₁, G (e₁, e₃) := by
    simp_rw [b1]
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1; ext e₃
    by_cases h : e₃ ∈ Ioi m₃
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      simp only [G, off _ _ e₃ fun hh => h hh.2, lintegral_zero]
  have hP1 : Measurable fun q : (ℝ × ℝ) × ℝ => plot m₁ m₂ m₃ F g (q.1.1, q.2, q.1.2) := by fun_prop
  have hP2 : Measurable fun q : ℝ × ℝ => ∫⁻ e₁, plot m₁ m₂ m₃ F g (q.1, e₁, q.2) := hP1.lintegral_prod_right'
  have swap : ∫⁻ e₃, ∫⁻ e₁, G (e₁, e₃) = ∫⁻ W, ∫⁻ e₃, ∫⁻ e₁, plot m₁ m₂ m₃ F g (W, e₁, e₃) := by
    rw [lintegral_lintegral_swap (f := fun W e₃ => ∫⁻ e₁, plot m₁ m₂ m₃ F g (W, e₁, e₃)) hP2.aemeasurable]
    congr 1; ext e₃
    exact lintegral_lintegral_swap (f := fun e₁ W => plot m₁ m₂ m₃ F g (W, e₁, e₃)) (by fun_prop)
  rw [b2, swap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext W
  have hD : Measurable ((dalitz m₁ m₂ m₃).indicator fun q => F (q.2.1, q.1 - q.2.1 - q.2.2, q.2.2)) :=
    Measurable.indicator (by fun_prop) (measurableSet_dalitz m₁ m₂ m₃)
  have hD1 : Measurable fun q : ℝ × ℝ => (dalitz m₁ m₂ m₃).indicator (fun q => F (q.2.1, q.1 - q.2.1 - q.2.2, q.2.2)) (W, q.2, q.1) :=
    hD.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (W, q.2, q.1))
  have one : ∀ e₃, ∫⁻ e₁, plot m₁ m₂ m₃ F g (W, e₁, e₃) = g W * ∫⁻ e₁ in {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃}, F (e₁, W - e₁ - e₃, e₃) := by
    intro e₃
    have hm : MeasurableSet {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃} := (by fun_prop : Measurable fun e₁ : ℝ => (W, e₁, e₃)) (measurableSet_dalitz m₁ m₂ m₃)
    rw [← lintegral_indicator hm, ← lintegral_const_mul _ (Measurable.indicator (by fun_prop) hm)]
    congr 1; ext e₁
    unfold plot
    simp only [indicator, mem_ofPred_eq]
    split_ifs
    · rw [mul_comm]
    · rw [mul_zero]
  simp_rw [one]
  rw [lintegral_const_mul]
  · ring
  · have : ∀ e₃, ∫⁻ e₁ in {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃}, F (e₁, W - e₁ - e₃, e₃)
        = ∫⁻ e₁, (dalitz m₁ m₂ m₃).indicator (fun q => F (q.2.1, q.1 - q.2.1 - q.2.2, q.2.2)) (W, e₁, e₃) := by
      intro e₃
      have hm : MeasurableSet {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃} := (by fun_prop : Measurable fun e₁ : ℝ => (W, e₁, e₃)) (measurableSet_dalitz m₁ m₂ m₃)
      rw [← lintegral_indicator hm]; rfl
    simp_rw [this]
    exact hD1.lintegral_prod_right'

/-- The energy of particle 1 as `width` has it: the pair 1 2 has the mass `r` and moves with `p₃`, and particle 1 flies in it with `q` at an angle of cosine `c`. Particle 2 has
the same
with its own mass and `−c`. This is `boost[0] * E + boost[1] * z`. -/
noncomputable def moved (r p₃ m q c : ℝ) : ℝ := energy r p₃ / r * energy m q + p₃ / r * (q * c)

/-- What the phase space of three comes to, in the code's variables: `s = s₁₂` and the cosine `c` in the pair. -/
noncomputable def lipsThree (W m₁ m₂ m₃ : ℝ) (F : ℝ × ℝ × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Ioo ((m₁ + m₂) ^ 2) ((W - m₃) ^ 2), ∫⁻ c in Ioo (-1 : ℝ) 1,
    ENNReal.ofReal (momentum √s m₁ m₂ * momentum W √s m₃ / (64 * π ^ 3 * √s * W))
      * F (moved √s (momentum W √s m₃) m₁ (momentum √s m₁ m₂) c, moved √s (momentum W √s m₃) m₂ (momentum √s m₁ m₂) (-c), energy m₃ (momentum W √s m₃))

private lemma cauchy (m n p q : ℝ) : p * q + m * n ≤ energy m p * energy n q := by
  rw [energy, energy, ← Real.sqrt_mul (by positivity)]
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (p * n - q * m)]

/-- What `moved` gives is again on shell, with the momentum along the flight `(A q c + P B)/r`. -/
theorem moved_sq {r : ℝ} (hr : 0 < r) (P m q c : ℝ) :
    moved r P m q c ^ 2 = ((energy r P * (q * c) + P * energy m q) / r) ^ 2 + q ^ 2 * (1 - c ^ 2) + m ^ 2 := by
  have hA := energy_sq r P
  have hB := energy_sq m q
  unfold moved
  field_simp
  linear_combination (energy m q ^ 2 - q ^ 2 * c ^ 2) * hA + r ^ 2 * hB

private lemma moved_gt {r P m q c : ℝ} (hr : 0 < r) (hP : 0 < P) (hq : 0 < q) (hc : -1 < c) : m < moved r P m q c := by
  have h := cauchy r m P q
  have : moved r P m q c = (energy r P * energy m q + P * q * c) / r := by unfold moved; ring
  rw [this, lt_div_iff₀ hr]
  nlinarith [mul_pos hP hq]

/-- An angle in the pair, or an energy of particle 1 in the Dalitz plot: the same thing. -/
private lemma slice {W m₁ m₂ m₃ r : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (h₃ : 0 ≤ m₃) (hr : m₁ + m₂ < r) (hW : r + m₃ < W) (c : ℝ) :
    (W, moved r (momentum W r m₃) m₁ (momentum r m₁ m₂) c, energy m₃ (momentum W r m₃)) ∈ dalitz m₁ m₂ m₃ ↔ c ∈ Ioo (-1 : ℝ) 1 := by
  have r0 : 0 < r := by linarith
  have hP := momentum_pos r0.le h₃ hW
  have hq := momentum_pos h₁ h₂ hr
  have e12 := energies_add h₁ h₂ hr
  have eW := energies_add r0.le h₃ hW
  generalize momentum W r m₃ = P at *
  generalize momentum r m₁ m₂ = q at *
  have two : W - moved r P m₁ q c - energy m₃ P = moved r P m₂ q (-c) := by
    unfold moved
    rw [← eW]; field_simp
    linear_combination (-energy r P) * e12
  have s1 := moved_sq r0 P m₁ q c
  have s2 := moved_sq r0 P m₂ q (-c)
  have X : moved r P m₂ q (-c) ^ 2 - m₂ ^ 2 - (moved r P m₁ q c ^ 2 - m₁ ^ 2) - (energy m₃ P ^ 2 - m₃ ^ 2) = -2 * P * ((energy r P * (q * c) + P * energy m₁ q) / r) := by
    rw [s1, s2, energy_sq]
    have : energy m₂ q = r - energy m₁ q := by linarith
    rw [this]; field_simp; ring
  simp only [dalitz, mem_ofPred_eq, two, X, sqrt_energy m₃ hP, mem_Ioo]
  constructor
  · rintro ⟨h, -, -, h4⟩
    have hsq : 0 ≤ moved r P m₁ q c ^ 2 - m₁ ^ 2 := by nlinarith
    have := sq_lt_sq' (by linarith [abs_nonneg (-2 * P * ((energy r P * (q * c) + P * energy m₁ q) / r)),
      show 0 ≤ 2 * √(moved r P m₁ q c ^ 2 - m₁ ^ 2) * P by positivity]) h4
    rw [sq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt hsq, s1] at this
    have h5 : 0 < 4 * P ^ 2 * (q ^ 2 * (1 - c ^ 2)) := by linarith
    have h6 : 0 < 1 - c ^ 2 := by
      by_contra hn
      have : q ^ 2 * (1 - c ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * P ^ 2) (neg_nonneg.2 this)]
    exact abs_lt.1 (by rw [← sq_lt_one_iff_abs_lt_one]; linarith)
  · rintro ⟨c1, c2⟩
    have g1 := moved_gt (m := m₁) r0 hP hq c1
    have g2 := moved_gt (m := m₂) (c := -c) r0 hP hq (by linarith)
    have hsq : 0 < moved r P m₁ q c ^ 2 - m₁ ^ 2 := by nlinarith
    refine ⟨g1, energy_gt h₃ hP, by linarith, ?_⟩
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [sq_abs, mul_pow, mul_pow, mul_pow, mul_pow, sq_sqrt hsq.le, s1]
    have : 0 < P ^ 2 * (q ^ 2 * (1 - c ^ 2)) := by
      have : 0 < 1 - c ^ 2 := by nlinarith
      positivity
    linarith

/-- The Dalitz plot has nothing outside of what the code's two integrals run over. -/
private lemma bounds {W m₁ m₂ m₃ e₁ e₃ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (h₃ : 0 ≤ m₃) (h : (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃) :
    m₁ + m₂ + m₃ < W ∧ (m₁ + m₂) ^ 2 < W ^ 2 + m₃ ^ 2 - 2 * W * e₃ := by
  obtain ⟨a, b, d, e⟩ := h
  simp only at a b d e
  have a' : 0 < e₁ ^ 2 - m₁ ^ 2 := by nlinarith
  have b' : 0 < e₃ ^ 2 - m₃ ^ 2 := by nlinarith
  have hr := sqrt_pos.2 a'
  have hs := sqrt_pos.2 b'
  have er := sq_sqrt a'.le
  have es := sq_sqrt b'.le
  generalize √(e₁ ^ 2 - m₁ ^ 2) = r at *
  generalize √(e₃ ^ 2 - m₃ ^ 2) = s at *
  obtain ⟨e₂, he⟩ : ∃ e₂, e₂ = W - e₁ - e₃ := ⟨_, rfl⟩
  have hW : W = e₁ + e₂ + e₃ := by linarith
  subst hW
  have e2 : e₁ + e₂ + e₃ - e₁ - e₃ = e₂ := by ring
  rw [e2, abs_lt] at e
  have k0 : (r - s) ^ 2 < e₂ ^ 2 - m₂ ^ 2 := by nlinarith
  have k1 : 0 < e₂ ^ 2 - m₂ ^ 2 := by nlinarith [sq_nonneg (r - s)]
  have hk := sqrt_pos.2 k1
  have ek := sq_sqrt k1.le
  generalize √(e₂ ^ 2 - m₂ ^ 2) = k at *
  have p2 : 0 < e₂ := by linarith
  have g2 : m₂ < e₂ := by nlinarith
  have tri : s < r + k := by
    have := abs_lt_of_sq_lt_sq (by rw [ek]; exact k0 : (r - s) ^ 2 < k ^ 2) hk.le
    linarith [(abs_lt.1 this).1]
  have ca : r * k + m₁ * m₂ ≤ e₁ * e₂ := by
    have := cauchy m₁ m₂ r k
    have i1 : energy m₁ r = e₁ := by rw [energy, er, sub_add_cancel, sqrt_sq (by linarith)]
    have i2 : energy m₂ k = e₂ := by rw [energy, ek, sub_add_cancel, sqrt_sq (by linarith)]
    rwa [i1, i2] at this
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- Over the Dalitz plot at the energy `W`: the integral over `e₁` and `e₃` is the one that the code does over `s₁₂` and `cos θ`. -/
private lemma plot_code {W m₁ m₂ m₃ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (h₃ : 0 ≤ m₃) (hW : m₁ + m₂ + m₃ < W) (F : ℝ × ℝ × ℝ → ℝ≥0∞) :
    ENNReal.ofReal (1 / (32 * π ^ 3)) * ∫⁻ e₃, ∫⁻ e₁ in {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃}, F (e₁, W - e₁ - e₃, e₃) = lipsThree W m₁ m₂ m₃ F := by
  have W0 : 0 < W := by linarith
  let f : ℝ → ℝ := fun s => (W ^ 2 + m₃ ^ 2 - s) / (2 * W)
  have out : ∀ e₃, e₃ ∉ f '' Ioo ((m₁ + m₂) ^ 2) ((W - m₃) ^ 2) → ∫⁻ e₁ in {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃}, F (e₁, W - e₁ - e₃, e₃) = 0 := by
    intro e₃ h
    have : {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃} = ∅ := by
      ext e₁
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hd
      refine h ⟨W ^ 2 + m₃ ^ 2 - 2 * W * e₃, ⟨(bounds h₁ h₂ h₃ hd).2, ?_⟩, by simp only [f]; field_simp; ring⟩
      have : m₃ < e₃ := hd.2.1
      nlinarith
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have hm : MeasurableSet (f '' Ioo ((m₁ + m₂) ^ 2) ((W - m₃) ^ 2)) :=
    (isOpen_Ioo.measurableSet).image_of_continuousOn_injOn (by fun_prop) (fun x _ y _ h => by simp only [f] at h; field_simp at h; linarith)
  have cut : ∫⁻ e₃, ∫⁻ e₁ in {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃}, F (e₁, W - e₁ - e₃, e₃)
      = ∫⁻ e₃ in f '' Ioo ((m₁ + m₂) ^ 2) ((W - m₃) ^ 2), ∫⁻ e₁ in {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃}, F (e₁, W - e₁ - e₃, e₃) := by
    rw [← lintegral_indicator hm]
    congr 1; ext e₃
    by_cases h : e₃ ∈ f '' Ioo ((m₁ + m₂) ^ 2) ((W - m₃) ^ 2)
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, out e₃ h]
  have ch := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (s := Ioo ((m₁ + m₂) ^ 2) ((W - m₃) ^ 2)) (f := f) (f' := fun _ => -1 / (2 * W))
    (fun x _ => (((hasDerivAt_id x).const_sub (W ^ 2 + m₃ ^ 2)).div_const (2 * W)).hasDerivWithinAt)
    (fun x _ y _ h => by simp only [f] at h; field_simp at h; linarith)
    (fun e₃ => ∫⁻ e₁ in {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃}, F (e₁, W - e₁ - e₃, e₃))
  rw [cut, ch, lipsThree, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hs0 : 0 < s := lt_of_le_of_lt (sq_nonneg _) hs.1
  have hr : m₁ + m₂ < √s := lt_sqrt_of_sq_lt hs.1
  have hrW : √s + m₃ < W := by
    have : √s < W - m₃ := (sqrt_lt' (by linarith)).2 hs.2
    linarith
  have r0 := sqrt_pos.2 hs0
  have rs := sq_sqrt hs0.le
  have hf : f s = energy m₃ (momentum W √s m₃) := by
    rw [momentum_swap, energy_share h₃ r0.le (by linarith), rs]
  have hP := momentum_pos r0.le h₃ hrW
  have hq := momentum_pos h₁ h₂ hr
  have e12 := energies_add h₁ h₂ hr
  have eW := energies_add r0.le h₃ hrW
  have im : (fun c => moved √s (momentum W √s m₃) m₁ (momentum √s m₁ m₂) c) '' Ioo (-1) 1 = {e₁ | (W, e₁, f s) ∈ dalitz m₁ m₂ m₃} := by
    ext e₁
    rw [hf]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (slice h₁ h₂ h₃ hr hrW c).2 hc
    · intro h
      have e : moved √s (momentum W √s m₃) m₁ (momentum √s m₁ m₂)
          ((√s * e₁ - energy √s (momentum W √s m₃) * energy m₁ (momentum √s m₁ m₂)) / (momentum W √s m₃ * momentum √s m₁ m₂)) = e₁ := by
        unfold moved; field_simp; ring
      refine ⟨_, (slice h₁ h₂ h₃ hr hrW _).1 ?_, e⟩
      rw [e]; exact h
  have ch2 := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (s := Ioo (-1) 1)
    (f := fun c => moved √s (momentum W √s m₃) m₁ (momentum √s m₁ m₂) c) (f' := fun _ => momentum W √s m₃ / √s * momentum √s m₁ m₂)
    (fun x _ => by
      simpa [moved] using ((((hasDerivAt_id x).const_mul (momentum √s m₁ m₂)).const_mul (momentum W √s m₃ / √s)).const_add
        (energy √s (momentum W √s m₃) / √s * energy m₁ (momentum √s m₁ m₂))).hasDerivWithinAt)
    (fun x _ y _ h => by
      simp only [moved, add_right_inj] at h
      exact mul_left_cancel₀ hq.ne' (mul_left_cancel₀ (div_pos hP r0).ne' h))
    (fun e₁ => F (e₁, W - e₁ - f s, f s))
  rw [im] at ch2
  rw [ch2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext c
  have two : W - moved √s (momentum W √s m₃) m₁ (momentum √s m₁ m₂) c - energy m₃ (momentum W √s m₃) = moved √s (momentum W √s m₃) m₂ (momentum √s m₁ m₂) (-c) := by
    unfold moved
    nth_rewrite 1 [← eW]
    field_simp
    linear_combination (-energy √s (momentum W √s m₃)) * e12
  have n1 : |-1 / (2 * W)| = 1 / (2 * W) := by rw [neg_div, abs_neg, abs_of_pos (by positivity)]
  have n2 : |momentum W √s m₃ / √s * momentum √s m₁ m₂| = momentum W √s m₃ / √s * momentum √s m₁ m₂ := abs_of_pos (by positivity)
  rw [hf, two, n1, n2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp; ring

/-- **The phase space of three particles** is what `width` adds up: `q p₃/(64π³ √s₁₂ W) ds₁₂ dcos θ`, from `(m₁ + m₂)²` to `(W − m₃)²` and from −1 to 1. -/
theorem three_body {m₁ m₂ m₃ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (h₃ : 0 ≤ m₃) {F : ℝ × ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    threeBody m₁ m₂ m₃ F g = ∫⁻ W in Ioi (m₁ + m₂ + m₃), g W * lipsThree W m₁ m₂ m₃ F := by
  rw [dalitz_flat h₁ h₃ hF hg, ← lintegral_indicator measurableSet_Ioi]
  congr 1; ext W
  by_cases h : W ∈ Ioi (m₁ + m₂ + m₃)
  · rw [indicator_of_mem h, plot_code h₁ h₂ h₃ h]
  · rw [indicator_of_notMem h]
    have : ∀ e₃, {e₁ | (W, e₁, e₃) ∈ dalitz m₁ m₂ m₃} = ∅ := by
      intro e₃; ext e₁
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun hd => h (bounds h₁ h₂ h₃ hd).1
    simp [this]

end QMKitChecks.ThreeBody
