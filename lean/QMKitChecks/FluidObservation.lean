import QMKitChecks.FluidResponse
import Mathlib.Tactic.LinearCombination

/-!
# Determining an orientation from a controlled velocity change

Given the signed perturbation `b`, the observed transverse velocity change
`y` and its absolute error bound `e`, report the sign of `b y` only if
the entire interval rules out zero. A true result denotes positive
orientation, a false result negative orientation. The test is executable
on rationals. The physical meaning needs a calibrated intervention.

The four readings in `observe` lie at equal distances above and below a
centre in each of two exposures. The first exposure has zero perturbation.
`affine_difference` computes the signal and the effect of a centre shift for
an affine complex field. Constant intensity offsets cancel within each
exposure. `observation_sound` needs bounds on registration and each reading.
A camera model must justify these inputs independently.
-/

namespace QMKitChecks.FluidObservation

/-- Above and below the reference centre, then above and below the
perturbed centre, in physical coordinates. -/
structure Readings (R : Type*) where
  upper : R
  lower : R
  upperB : R
  lowerB : R
  deriving Repr

section
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Refuse an uncalibrated perturbation, a negative budget or an interval
containing zero, including equality at either endpoint. -/
def infer (b y e : R) : Option Bool :=
  if b ≠ 0 ∧ 0 ≤ e ∧ e < |y| then some (decide (0 < b * y)) else none

/-- Subtract the vertical difference in the perturbed exposure from the reference. -/
def signal (p : Readings R) : R := (p.upper - p.lower) - (p.upperB - p.lowerB)

/-- The gain converts velocity into the signal. The extra budget `β` is
in signal units, while `η` bounds each reading separately. -/
def observe (p : Readings R) (b gain η β : R) : Option Bool :=
  if 0 < gain ∧ 0 ≤ η ∧ 0 ≤ β then
    infer b (signal p / gain) ((4 * η + β) / gain)
  else none

variable {b y e v : R} {s : Bool}

omit [IsStrictOrderedRing R] in
theorem infer_some :
    infer b y e = some s ↔ (b ≠ 0 ∧ 0 ≤ e ∧ e < |y|) ∧ decide (0 < b * y) = s := by
  unfold infer
  split <;> simp_all

omit [IsStrictOrderedRing R] in
theorem infer_none :
    infer b y e = none ↔ b = 0 ∨ e < 0 ∨ |y| ≤ e := by
  simp [infer, imp_iff_not_or]

/-- Touching zero is already sufficient to withhold the answer. -/
theorem covers_zero (b : R) (hl : y - e ≤ 0) (hu : 0 ≤ y + e) : infer b y e = none :=
  infer_none.mpr (Or.inr (Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩)))

/-- Every accepted answer agrees with the exact signed response under
the error hypothesis, even for a negative perturbation. -/
theorem sound (he : |y - v| ≤ e) (ha : infer b y e = some s) :
    s = decide (0 < b * v) := by
  obtain ⟨⟨hb, _, hm⟩, rfl⟩ := infer_some.mp ha
  have h : |b * y - b * v| < |b * y| := by
    rw [← mul_sub, abs_mul, abs_mul]
    exact mul_lt_mul_of_pos_left (he.trans_lt hm) (abs_pos.mpr hb)
  have hi : 0 < b * y ↔ 0 < b * v := by
    rcases lt_or_ge (b * y) 0 with hn | hp
    · rw [abs_of_neg hn, abs_lt] at h
      constructor <;> intro <;> linarith
    · rw [abs_of_nonneg hp, abs_lt] at h
      constructor <;> intro <;> linarith
  simp [hi]

/-- A signal strictly larger than twice the error bound in magnitude
ensures a decision for every admissible reading. -/
theorem sufficient (hb : b ≠ 0) (he : |y - v| ≤ e) (hm : 2 * e < |v|) :
    infer b y e = some (decide (0 < b * v)) := by
  have ht : |v| ≤ |y| + |y - v| := by simpa using abs_sub y (y - v)
  have ha : infer b y e = some (decide (0 < b * y)) :=
    infer_some.mpr ⟨⟨hb, (abs_nonneg _).trans he, by linarith⟩, rfl⟩
  exact ha.trans (congrArg some (sound he ha))

variable {p q : Readings R} {gain η β : R}

/-- Refusal in the original signal units. Invalid budgets or a missing
calibration also give no answer. -/
theorem observe_none :
    observe p b gain η β = none ↔
      gain ≤ 0 ∨ η < 0 ∨ β < 0 ∨ b = 0 ∨ |signal p| ≤ 4 * η + β := by
  unfold observe
  split
  · rename_i h
    rw [infer_none, abs_div, abs_of_pos h.1, div_le_div_iff_of_pos_right h.1]
    have hn : 0 ≤ (4 * η + β) / gain :=
      div_nonneg (add_nonneg (mul_nonneg (by norm_num) h.2.1) h.2.2) h.1.le
    simp [h.1.not_ge, h.2.1.not_gt, h.2.2.not_gt, hn.not_gt]
  · rename_i h
    push Not at h
    simp only [true_iff]
    by_cases hg : 0 < gain
    · by_cases hη : 0 ≤ η
      · exact Or.inr (Or.inr (Or.inl (h hg hη)))
      · exact Or.inr (Or.inl (lt_of_not_ge hη))
    · exact Or.inl (le_of_not_gt hg)

/-- The absolute error is bounded separately at all four sites. -/
def Within (p q : Readings R) (η : R) : Prop :=
  |p.upper - q.upper| ≤ η ∧ |p.lower - q.lower| ≤ η ∧
  |p.upperB - q.upperB| ≤ η ∧ |p.lowerB - q.lowerB| ≤ η

/-- Worst-case propagation for the four-reading difference. No probabilistic
independence between errors is required. -/
theorem signal_error (h : Within p q η) : |signal p - signal q| ≤ 4 * η := by
  obtain ⟨a, c, d, f⟩ := h
  unfold signal
  rw [abs_le]
  constructor <;> linarith [abs_le.mp a, abs_le.mp c, abs_le.mp d, abs_le.mp f]

/-- The reading errors and any bias in the reference signal add before
conversion to velocity. -/
theorem velocity_error (hg : 0 < gain) (hp : Within p q η)
    (hq : |signal q - gain * v| ≤ β) :
    |signal p / gain - v| ≤ (4 * η + β) / gain := by
  rw [show signal p / gain - v = (signal p - gain * v) / gain by field_simp,
    abs_div, abs_of_pos hg]
  exact div_le_div_of_nonneg_right
    ((abs_sub_le _ (signal q) _).trans (add_le_add (signal_error hp) hq)) hg.le

/-- An accepted sign is justified if the four pixel bounds and the
bound on the reference signal hold. -/
theorem observation_sound (hp : Within p q η) (hq : |signal q - gain * v| ≤ β)
    (ha : observe p b gain η β = some s) : s = decide (0 < b * v) := by
  unfold observe at ha
  split at ha
  · rename_i hg
    exact sound (velocity_error hg.1 hp hq) ha
  · contradiction

/-- Uniform acceptance in signal units. Unlike a test on the measured
signal, this margin on the true response tolerates every permitted error. -/
theorem observation_sufficient (hb : b ≠ 0) (hg : 0 < gain)
    (hp : Within p q η) (hq : |signal q - gain * v| ≤ β)
    (hm : 2 * (4 * η + β) < |gain * v|) :
    observe p b gain η β = some (decide (0 < b * v)) := by
  have hη := (abs_nonneg _).trans hp.1
  have hβ := (abs_nonneg _).trans hq
  rw [observe, ite_eq_left ⟨hg, hη, hβ⟩]
  apply sufficient hb (velocity_error hg hp hq)
  rw [abs_mul, abs_of_pos hg, mul_comm gain] at hm
  rw [← mul_div_assoc, div_lt_iff₀ hg]
  exact hm

/-- Density for the affine core `A x + C y + i (s B y - a A τ)`, allowing
a spatially constant offset from the camera. -/
def intensity (A B C s a τ x y c : R) : R := (A*x + C*y)^2 + (s*B*y - a*A*τ)^2 + c

/-- A reference exposure and a controlled one, with one centre per exposure. -/
def affine (A B C s b τ r x₀ y₀ x₁ y₁ c₀ c₁ : R) : Readings R :=
  ⟨intensity A B C s 0 τ x₀ (y₀+r) c₀, intensity A B C s 0 τ x₀ (y₀-r) c₀,
   intensity A B C s b τ x₁ (y₁+r) c₁, intensity A B C s b τ x₁ (y₁-r) c₁⟩

/-- A centre shared by the two exposures eliminates the registration term.
The remaining signal is `4 r B² τ` times the transverse change `s b A / B`. -/
theorem affine_difference (A B C s b τ r x₀ y₀ x₁ y₁ c₀ c₁ : R)
    (hs : s ^ 2 = 1) (hB : B ≠ 0) :
    signal (affine A B C s b τ r x₀ y₀ x₁ y₁ c₀ c₁) =
      (4 * r * B^2 * τ) * (s * b * A / B) +
      4 * r * (A*C*(x₀-x₁) + (B^2+C^2)*(y₀-y₁)) := by
  unfold signal affine intensity
  rw [show (4 * r * B^2 * τ) * (s * b * A / B) = 4 * r * B * τ * (s * b * A) by
    rw [← mul_div_assoc, div_eq_iff hB]
    ring]
  linear_combination 4 * r * B ^ 2 * (y₀ - y₁) * hs

/-- Registration error in signal units, given bounds on the changes of
centre between exposures. -/
theorem registration (A B C s b τ r x₀ y₀ x₁ y₁ c₀ c₁ dx dy : R)
    (hs : s ^ 2 = 1) (hB : B ≠ 0) (hr : 0 < r)
    (hx : |x₀ - x₁| ≤ dx) (hy : |y₀ - y₁| ≤ dy) :
    |signal (affine A B C s b τ r x₀ y₀ x₁ y₁ c₀ c₁) -
      (4 * r * B^2 * τ) * (s * b * A / B)| ≤
      4 * r * (|A*C| * dx + (B^2+C^2) * dy) := by
  rw [affine_difference _ _ _ _ _ _ _ _ _ _ _ _ _ hs hB, add_sub_cancel_left,
    abs_mul, abs_of_pos (by positivity : 0 < 4 * r)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (A*C), abs_mul (B^2+C^2), abs_of_nonneg (by positivity : 0 ≤ B^2 + C^2)]
  exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hy (by positivity))

/-- End-to-end sign guarantee for the affine model with uncertain centres.
An intensity discrepancy may include both sensor and model errors. -/
theorem affine_identified {A B C s τ r x₀ y₀ x₁ y₁ c₀ c₁ dx dy : R} {label : Bool}
    (hA : 0 < A) (hB : 0 < B) (hs : s ^ 2 = 1) (hr : 0 < r)
    (hx : |x₀ - x₁| ≤ dx) (hy : |y₀ - y₁| ≤ dy)
    (hp : Within p (affine A B C s b τ r x₀ y₀ x₁ y₁ c₀ c₁) η)
    (ha : observe p b (4 * r * B^2 * τ) η
      (4 * r * (|A*C| * dx + (B^2+C^2) * dy)) = some label) :
    label = decide (0 < s) := by
  have hb : b ≠ 0 := by
    unfold observe at ha
    split at ha
    · exact (infer_some.mp ha).1.1
    · contradiction
  have hq := registration A B C s b τ r x₀ y₀ x₁ y₁ c₀ c₁ dx dy hs hB.ne' hr hx hy
  have hm : 0 < b^2 * A / B := by positivity
  rw [observation_sound hp hq ha,
    show b * (s * b * A / B) = s * (b^2 * A / B) by ring]
  simp [mul_pos_iff_of_pos_right hm]

end

/-- On a positive definite density Hessian, the response model gives
a positive calibrated transverse product exactly at positive orientation. -/
theorem response_sign {H : FluidCurvature.Hessian ℝ} {b s : ℝ}
    (hx : 0 < H.xx) (hd : 0 < FluidResponse.det H) (hb : b ≠ 0) :
    0 < b * (FluidResponse.response H s b).2 ↔ 0 < s := by
  have hp : 0 < b^2 * (H.xx / Real.sqrt (FluidResponse.det H)) :=
    mul_pos (sq_pos_of_ne_zero hb) (div_pos hx (Real.sqrt_pos_of_pos hd))
  rw [show b * (FluidResponse.response H s b).2 =
      s * (b^2 * (H.xx / Real.sqrt (FluidResponse.det H))) by unfold FluidResponse.response; ring]
  exact mul_pos_iff_of_pos_right hp

/-- The accepted label agrees with the supplied orientation of the true
response model whenever the measurement interval covers that response. -/
theorem identified {H : FluidCurvature.Hessian ℝ} {b s y e : ℝ} {label : Bool}
    (hx : 0 < H.xx) (hd : 0 < FluidResponse.det H)
    (he : |y - (FluidResponse.response H s b).2| ≤ e)
    (ha : infer b y e = some label) : label = decide (0 < s) := by
  have hb := (infer_some.mp ha).1.1
  rw [sound he ha]
  simp [response_sign hx hd hb]

end QMKitChecks.FluidObservation
