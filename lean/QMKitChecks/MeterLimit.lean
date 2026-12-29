/-
Many weak pulses and the continuous limit: that what `demos/parts/meter-run.js` works out pulse by pulse goes over into what it works out from the stochastic master
equation, as docs/measurement.md states it.
-/
import QMKitChecks.Meter
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.L2Space

/-!
# From pulses to the master equation

* `limit_run` : the closed form of the limit puts together from step to step, whatever the record is.
* `push_run` : **a push read with Gaussian light is the limit at any strength**, for every record.
* `turned_state`, `turned_turns` : the wave of coherent light that has been turned by `θ`, with all of its phase.
* `turned_run` : for coherent light and a phase shift, `K` exact pulses are the limit times `exp (error)`, for **every** record.
  `error_re`, `error_im` : the error in the size falls as `1/P` and in the phase as `1/√P`, with `P = K α²` the photons in the run. `turned_tends` : so it goes to 1.
* `turned_chance`, `record_overlap`, `record_near` : the chances of whole records differ by no more than `bend` in all, so no test on a record can tell the two apart.
* `weight_is`, `state_is`, `mean_moves`, `master_jump`, `master_second`, `master_drift`, `master` : with Itô's rule put in by hand, the closed form once normalised solves
  `dρ = κ D[J]ρ dt + √(ηκ) (e^{iβ} Jρ + e^{-iβ} ρJ - 2 cos β ⟨J⟩ρ) dW`, with `dY = 2√(ηκ) cos β ⟨J⟩ dt + dW`.
* `tells_le` : a weak pulse never tells more than it disturbs.
* `lost_fades` : light that is lost fades a coherence as the limit says, up to `(κT)² d⁴/(24 P)` in the exponent.
-/

namespace QMKitChecks.MeterLimit

open Real MeasureTheory Filter Topology Finset Meter

/-! ### The closed form from step to step -/

theorem limit_add (L : ℂ) (s t Y Z : ℝ) : limit L s Y * limit L t Z = limit L (s + t) (Y + Z) := by
  unfold limit
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **`K` steps of the limit are one**, which knows of the record only what it adds up to. -/
theorem limit_run (L : ℂ) {K : ℕ} (z : Fin K → ℝ) : ∏ k, limit L 1 (z k) = limit L K (∑ k, z k) := by
  unfold limit
  rw [← Complex.exp_sum]
  congr 1
  rw [sum_sub_distrib, ← mul_sum]
  simp
  ring

/-! ### A push -/

theorem push_exact {v : ℝ} (hv : 0 < v) (a y : ℝ) : (wave v a y : ℂ) = wave v 0 y * limit ((a / (2 * √v) : ℝ) : ℂ) 1 (y / √v) := by
  have hs : √v ≠ 0 := (sqrt_pos.2 hv).ne'
  have h2 : √v ^ 2 = v := sq_sqrt hv.le
  have e : limit ((a / (2 * √v) : ℝ) : ℂ) 1 (y / √v) = ((exp (a * y / (2 * v) - a ^ 2 / (4 * v)) : ℝ) : ℂ) := by
    unfold limit
    rw [Complex.normSq_ofReal]
    push_cast
    congr 1
    have hc : ((√v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
    have h3 : (v : ℂ) = ((√v : ℝ) : ℂ) ^ 2 := by exact_mod_cast h2.symm
    rw [h3]
    field_simp
    ring
  rw [e, ← Complex.ofReal_mul]
  congr 1
  unfold wave
  rw [mul_assoc _ (exp _) (exp _), ← exp_add]
  congr 2
  field_simp
  ring

/-- **Light with a Gaussian wave that is pushed by `φ m` gives the limit without any error**, however strong the pulses are: the part that `m` is in depends on the record
only by the sum of its readings, each in units of its own noise. -/
theorem push_run {v : ℝ} (hv : 0 < v) (φ m : ℝ) {K : ℕ} (y : Fin K → ℝ) :
    ∏ k, (wave v (φ * m) (y k) : ℂ) = (∏ k, (wave v 0 (y k) : ℂ)) * limit ((φ * m / (2 * √v) : ℝ) : ℂ) K (∑ k, y k / √v) := by
  rw [← limit_run, ← prod_mul_distrib]
  exact prod_congr rfl fun k _ => push_exact hv _ _

/-! ### Coherent light that is turned -/

/-- The wave of `e^{iθn}|α⟩` along `y`, for a real `α = a`. -/
noncomputable def turned (a θ y : ℝ) : ℂ :=
  (π ^ (-(1 / 4) : ℝ) : ℝ) * Complex.exp (((-(y - √2 * a * sin θ) ^ 2 / 2 : ℝ) : ℂ) + ((a ^ 2 * sin θ * cos θ - √2 * a * cos θ * y : ℝ) : ℂ) * Complex.I)

/-- How it goes with `y`. -/
theorem turned_slope (a θ y : ℝ) :
    HasDerivAt (fun y : ℝ => turned a θ y) ((-(y : ℂ) + √2 * a * (sin θ - cos θ * Complex.I)) * turned a θ y) y := by
  have h1 : HasDerivAt (fun y : ℝ => -(y - √2 * a * sin θ) ^ 2 / 2) (-(y - √2 * a * sin θ)) y := by
    have := ((((hasDerivAt_id y).sub_const (√2 * a * sin θ)).pow 2).neg).div_const 2
    refine this.congr_deriv ?_
    simp; ring
  have h2 : HasDerivAt (fun y : ℝ => a ^ 2 * sin θ * cos θ - √2 * a * cos θ * y) (-(√2 * a * cos θ)) y := by
    simpa using ((hasDerivAt_id y).const_mul (√2 * a * cos θ)).const_sub (a ^ 2 * sin θ * cos θ)
  refine (((h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).cexp).const_mul ((π ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)).congr_deriv ?_
  unfold turned
  simp only [Pi.add_apply]
  push_cast
  ring

/-- **It is the coherent state of `α e^{iθ}`**: `b = (x + iy)/√2` with `x = i d/dy` gives that number. -/
theorem turned_state (a θ y : ℝ) :
    (Complex.I * ((-(y : ℂ) + √2 * a * (sin θ - cos θ * Complex.I)) * turned a θ y) + Complex.I * y * turned a θ y) / √2
      = a * Complex.exp (θ * Complex.I) * turned a θ y := by
  have hs : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  rw [Complex.exp_mul_I, div_eq_iff hs]
  push_cast
  linear_combination (-(√2 * a * Complex.cos θ * turned a θ y : ℂ)) * Complex.I_sq

/-- **With all of its phase**: it turns as `e^{iθn}` has it, `∂u/∂θ = i n u` with `n = (y² - d²/dy² - 1)/2`. The second derivative is written out by `turned_slope`. -/
theorem turned_turns (a θ y : ℝ) :
    HasDerivAt (fun θ : ℝ => turned a θ y)
      (Complex.I * ((y : ℂ) ^ 2 - ((-(y : ℂ) + √2 * a * (sin θ - cos θ * Complex.I)) ^ 2 - 1) - 1) / 2 * turned a θ y) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => -(y - √2 * a * sin θ) ^ 2 / 2) ((y - √2 * a * sin θ) * (√2 * a * cos θ)) θ := by
    have := (((((hasDerivAt_sin θ).const_mul (√2 * a)).const_sub y).pow 2).neg).div_const 2
    refine this.congr_deriv ?_
    simp; ring
  have h2 : HasDerivAt (fun θ : ℝ => a ^ 2 * sin θ * cos θ - √2 * a * cos θ * y)
      (a ^ 2 * (cos θ * cos θ - sin θ * sin θ) + √2 * a * sin θ * y) θ := by
    have := (((hasDerivAt_sin θ).const_mul (a ^ 2)).mul (hasDerivAt_cos θ)).sub (((hasDerivAt_cos θ).const_mul (√2 * a)).mul_const y)
    refine this.congr_deriv ?_
    ring
  refine (((h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)).cexp).const_mul ((π ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)).congr_deriv ?_
  have h3 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hI : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  unfold turned
  simp only [Pi.add_apply]
  generalize Complex.exp _ = E
  push_cast
  linear_combination (norm := skip) (0 : ℂ) * h3
  ring_nf
  simp only [h3, hI, Complex.I_sq]
  ring

/-- What `K` exact pulses have over the limit, in the exponent, once their readings add up to `Y`. -/
noncomputable def error (K a θ Y : ℝ) : ℂ :=
  ((√2 * a * Y * (sin θ - θ) - K * a ^ 2 * (sin θ ^ 2 - θ ^ 2) : ℝ) : ℂ)
    + ((K * a ^ 2 * (sin θ * cos θ - θ) + √2 * a * Y * (1 - cos θ) : ℝ) : ℂ) * Complex.I

/-- **`K` pulses of coherent light that atoms at `m` have turned by `θ = φ m`**, for any record `y`: the light without atoms, the mean light shift `α²θ` of each pulse,
the closed form of the limit for the readings `√2 y` in units of their noise, and `exp (error)`. Nothing is left out. -/
theorem turned_run (a θ : ℝ) {K : ℕ} (y : Fin K → ℝ) :
    ∏ k, turned a θ (y k) = (∏ k, turned a 0 (y k)) * Complex.exp ((K * (a ^ 2 * θ) : ℝ) * Complex.I) * limit ((a * θ : ℝ) : ℂ) K (∑ k, √2 * y k)
      * Complex.exp (error K a θ (∑ k, y k)) := by
  have h3 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have one : ∀ y : ℝ, turned a θ y = turned a 0 y * Complex.exp (((√2 * a * sin θ * y - a ^ 2 * sin θ ^ 2 : ℝ) : ℂ)
      + ((a ^ 2 * sin θ * cos θ + √2 * a * (1 - cos θ) * y : ℝ) : ℂ) * Complex.I) := by
    intro y
    unfold turned
    rw [mul_assoc _ (Complex.exp _) (Complex.exp _), ← Complex.exp_add]
    congr 2
    simp only [sin_zero, cos_zero]
    push_cast
    ring_nf
    simp only [h3]
    ring
  have s1 : ∑ k, (√2 * a * sin θ * y k - a ^ 2 * sin θ ^ 2) = √2 * a * sin θ * ∑ k, y k - K * (a ^ 2 * sin θ ^ 2) := by
    rw [sum_sub_distrib, ← mul_sum]; simp
  have s2 : ∑ k, (a ^ 2 * sin θ * cos θ + √2 * a * (1 - cos θ) * y k) = K * (a ^ 2 * sin θ * cos θ) + √2 * a * (1 - cos θ) * ∑ k, y k := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  simp_rw [one]
  rw [prod_mul_distrib, ← Complex.exp_sum, limit, mul_assoc (∏ k, turned a 0 (y k)), mul_assoc (∏ k, turned a 0 (y k)), ← Complex.exp_add, ← Complex.exp_add,
    sum_add_distrib, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, s1, s2, ← mul_sum, Complex.normSq_ofReal]
  generalize ∑ k, y k = Y
  unfold error
  congr 2
  push_cast
  linear_combination (norm := ring_nf) (0 : ℂ) * h3

theorem abs_sin_sub (x : ℝ) : |sin x - x| ≤ |x| ^ 3 / 6 := by
  rcases le_total 0 x with h | h
  · have := sin_ge_sub_cube h
    rw [abs_of_nonneg h, abs_le]
    constructor <;> linarith [sin_le h, pow_nonneg h 3]
  · have h' : 0 ≤ -x := by linarith
    have := sin_ge_sub_cube h'
    have l := sin_le h'
    rw [sin_neg] at this l
    rw [abs_of_nonpos h, abs_le]
    constructor <;> linarith [pow_nonneg h' 3]

theorem abs_sin_sq_sub (θ : ℝ) : |sin θ ^ 2 - θ ^ 2| ≤ |θ| ^ 4 / 3 := by
  have h1 := abs_sin_sub θ
  have s : |sin θ + θ| ≤ 2 * |θ| := by
    calc _ ≤ |sin θ| + |θ| := abs_add_le _ _
      _ ≤ _ := by linarith [abs_sin_le_abs (x := θ)]
  calc _ = |sin θ - θ| * |sin θ + θ| := by rw [← abs_mul]; congr 1; ring
    _ ≤ (|θ| ^ 3 / 6) * (2 * |θ|) := mul_le_mul h1 s (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The error in the size**, for a record of the usual spread, `|Σy| ≤ R √K`: with `P = K a²` photons in the run and `q = √P |θ|`, which is `√(κT) |m|`. -/
theorem error_re {K a θ Y R : ℝ} (hK : 0 < K) (ha : 0 < a) (hY : |Y| ≤ R * √K) :
    |(error K a θ Y).re| ≤ (√2 * R * (√(K * a ^ 2) * |θ|) ^ 3 / 6 + (√(K * a ^ 2) * |θ|) ^ 4 / 3) / (K * a ^ 2) := by
  have hr : √(K * a ^ 2) = √K * a := by rw [sqrt_mul hK.le, sqrt_sq ha.le]
  have hk : √K ^ 2 = K := sq_sqrt hK.le
  have hk0 : 0 < √K := sqrt_pos.2 hK
  have re : (error K a θ Y).re = √2 * a * Y * (sin θ - θ) - K * a ^ 2 * (sin θ ^ 2 - θ ^ 2) := by
    rw [error, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  have h1 := abs_sin_sub θ
  have h2 := abs_sin_sq_sub θ
  have pos : 0 ≤ √2 * a * (R * √K) := mul_nonneg (by positivity) ((abs_nonneg _).trans hY)
  rw [re, hr]
  calc _ ≤ |√2 * a * Y * (sin θ - θ)| + |K * a ^ 2 * (sin θ ^ 2 - θ ^ 2)| := abs_sub _ _
    _ = √2 * a * |Y| * |sin θ - θ| + K * a ^ 2 * |sin θ ^ 2 - θ ^ 2| := by
      rw [abs_mul (√2 * a * Y), abs_mul (√2 * a), abs_mul (K * a ^ 2), abs_of_pos (by positivity : 0 < K * a ^ 2), abs_of_nonneg (by positivity : 0 ≤ √2 * a)]
    _ ≤ √2 * a * (R * √K) * (|θ| ^ 3 / 6) + K * a ^ 2 * (|θ| ^ 4 / 3) := by gcongr
    _ = _ := by
      clear hr hY pos re
      generalize √K = k at *
      subst hk
      field_simp

/-- **The error in the phase** goes as one over the root of the photons: a shear of the atoms and no turn. -/
theorem error_im {K a θ Y R : ℝ} (hK : 0 < K) (ha : 0 < a) (hY : |Y| ≤ R * √K) :
    |(error K a θ Y).im| ≤ (2 * (√(K * a ^ 2) * |θ|) ^ 3 / 3 + √2 * R * (√(K * a ^ 2) * |θ|) ^ 2 / 2) / √(K * a ^ 2) := by
  have hr : √(K * a ^ 2) = √K * a := by rw [sqrt_mul hK.le, sqrt_sq ha.le]
  have hk : √K ^ 2 = K := sq_sqrt hK.le
  have hk0 : 0 < √K := sqrt_pos.2 hK
  have im : (error K a θ Y).im = K * a ^ 2 * (sin θ * cos θ - θ) + √2 * a * Y * (1 - cos θ) := by
    rw [error, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
  have h1 : |sin θ * cos θ - θ| ≤ 2 * |θ| ^ 3 / 3 := by
    have := abs_sin_sub (2 * θ)
    rw [sin_two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    have e : |2 * sin θ * cos θ - 2 * θ| = 2 * |sin θ * cos θ - θ| := by
      rw [show 2 * sin θ * cos θ - 2 * θ = 2 * (sin θ * cos θ - θ) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [e] at this
    nlinarith [this]
  have h2 : |1 - cos θ| ≤ |θ| ^ 2 / 2 := by
    rw [abs_of_nonneg (by linarith [cos_le_one θ]), sq_abs]
    linarith [one_sub_sq_div_two_le_cos (x := θ)]
  have pos : 0 ≤ √2 * a * (R * √K) := mul_nonneg (by positivity) ((abs_nonneg _).trans hY)
  rw [im, hr]
  calc _ ≤ |K * a ^ 2 * (sin θ * cos θ - θ)| + |√2 * a * Y * (1 - cos θ)| := abs_add_le _ _
    _ = K * a ^ 2 * |sin θ * cos θ - θ| + √2 * a * |Y| * |1 - cos θ| := by
      rw [abs_mul (√2 * a * Y), abs_mul (√2 * a), abs_mul (K * a ^ 2), abs_of_pos (by positivity : 0 < K * a ^ 2), abs_of_nonneg (by positivity : 0 ≤ √2 * a)]
    _ ≤ K * a ^ 2 * (2 * |θ| ^ 3 / 3) + √2 * a * (R * √K) * (|θ| ^ 2 / 2) := by gcongr
    _ = _ := by
      clear hr hY pos im
      generalize √K = k at *
      subst hk
      field_simp

/-- **Exact pulses go over into the limit.** Share out a strength `q² = κT m²` over ever more photons `P = K a²`, by more pulses, more light or both: what the pulses have over the
limit goes to 1 in size and phase, evenly for all records with `|Σy| ≤ R √K`. -/
theorem turned_tends {q R ε : ℝ} (hε : 0 < ε) : ∃ P₀ : ℝ, ∀ K a θ Y : ℝ, 0 < K → 0 < a → P₀ ≤ K * a ^ 2 →
    √(K * a ^ 2) * |θ| = q → |Y| ≤ R * √K → ‖Complex.exp (error K a θ Y) - 1‖ < ε := by
  obtain ⟨δ, hδ, near⟩ := Metric.continuousAt_iff.1 (Complex.continuous_exp.continuousAt (x := 0)) ε hε
  have t1 : Tendsto (fun P : ℝ => (√2 * R * q ^ 3 / 6 + q ^ 4 / 3) / P + (2 * q ^ 3 / 3 + √2 * R * q ^ 2 / 2) / √P) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add (tendsto_const_nhds.div_atTop tendsto_sqrt_atTop)
  obtain ⟨P₀, h⟩ := eventually_atTop.1 (t1.eventually (gt_mem_nhds hδ))
  refine ⟨P₀, fun K a θ Y hK ha hP hθ hY => ?_⟩
  have h1 := error_re (θ := θ) hK ha hY
  have h2 := error_im (θ := θ) hK ha hY
  rw [hθ] at h1 h2
  have := near (x := error K a θ Y) (by
    rw [dist_zero_right]
    calc _ ≤ |(error K a θ Y).re| + |(error K a θ Y).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ _ := add_le_add h1 h2
      _ < δ := h _ hP)
  simpa [dist_eq_norm] using this

/-! ### The equation of the limit -/

section master
variable {ι : Type*} [Fintype ι] (p v : ι → ℝ) (a : ℝ)

/-- The weight of each value `v i` once the current has added up to `Y` in the time `t`: `a = √(ηκ) cos β`, and `p` are the chances at the start. -/
noncomputable def weight (t Y : ℝ) (i : ι) : ℝ := p i * exp (2 * a * v i * Y - 2 * a ^ 2 * v i ^ 2 * t)
/-- What they add up to, and to the first and second power of the value. -/
noncomputable def total (k : ℕ) (t Y : ℝ) : ℝ := ∑ i, v i ^ k * weight p v a t Y i
/-- `⟨J⟩` and `⟨J²⟩`. -/
noncomputable def mean (k : ℕ) (t Y : ℝ) : ℝ := total p v a k t Y / total p v a 0 t Y

theorem total_pos (hp : ∀ i, 0 ≤ p i) {i : ι} (hi : 0 < p i) (t Y : ℝ) : 0 < total p v a 0 t Y := by
  unfold total weight
  exact sum_pos' (fun j _ => by have := hp j; positivity) ⟨i, mem_univ i, by positivity⟩

theorem total_moves (k : ℕ) (t Y : ℝ) : HasDerivAt (fun y => total p v a k t y) (2 * a * total p v a (k + 1) t Y) Y := by
  unfold total weight
  rw [mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h : HasDerivAt (fun y => 2 * a * v i * y - 2 * a ^ 2 * v i ^ 2 * t) (2 * a * v i) Y := by
    simpa using ((hasDerivAt_id Y).const_mul (2 * a * v i)).sub_const (2 * a ^ 2 * v i ^ 2 * t)
  refine ((h.exp.const_mul (p i)).const_mul (v i ^ k)).congr_deriv ?_
  ring

theorem total_ages (k : ℕ) (t Y : ℝ) : HasDerivAt (fun s => total p v a k s Y) (-(2 * a ^ 2) * total p v a (k + 2) t Y) t := by
  unfold total weight
  rw [mul_sum]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h : HasDerivAt (fun s => 2 * a * v i * Y - 2 * a ^ 2 * v i ^ 2 * s) (-(2 * a ^ 2 * v i ^ 2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * a ^ 2 * v i ^ 2)).const_sub (2 * a * v i * Y)
  refine ((h.exp.const_mul (p i)).const_mul (v i ^ k)).congr_deriv ?_
  ring

/-- `∂⟨J⟩/∂Y = 2a (⟨J²⟩ - ⟨J⟩²)`: the current moves the mean by as much as the value is still uncertain. -/
theorem mean_moves {t Y : ℝ} (h0 : total p v a 0 t Y ≠ 0) :
    HasDerivAt (fun y => mean p v a 1 t y) (2 * a * (mean p v a 2 t Y - mean p v a 1 t Y ^ 2)) Y := by
  refine ((total_moves p v a 1 t Y).div (total_moves p v a 0 t Y) h0).congr_deriv ?_
  unfold mean
  field_simp

/-- **The state of the limit as the lab draws it**: the coherence `r` between the values `m` and `n` at the time `t`, normalised. The light tells `a` of the value and turns the atoms by
`b`, with `a² + b² = ηκ`, and `lost = (1 - η)κ` is what nobody reads. -/
noncomputable def state (b lost m n t Y : ℝ) (r : ℂ) : ℂ :=
  r * Complex.exp (((a + b * Complex.I) * m + (a - b * Complex.I) * n) * Y
      - ((a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) + (a + b * Complex.I) ^ 2 * m ^ 2 + (a - b * Complex.I) ^ 2 * n ^ 2 + lost * (m - n) ^ 2) * t / 2)
    / (total p v a 0 t Y : ℝ)

/-- What the current does to it: the factor of `dW` is `√(ηκ) (e^{iβ} m + e^{-iβ} n - 2 cos β ⟨J⟩)`. -/
noncomputable def jump (b m n t Y : ℝ) : ℂ := (a + b * Complex.I) * m + (a - b * Complex.I) * n - 2 * a * (mean p v a 1 t Y : ℝ)

omit [Fintype ι] in
/-- The weights are the chances at the start times the size of the closed form squared. -/
theorem weight_is (b t Y : ℝ) (i : ι) : weight p v a t Y i = p i * ‖limit ((a + b * Complex.I) * v i) t Y‖ ^ 2 := by
  have sq : (((a : ℂ) + b * Complex.I) * v i) ^ 2 = (((a ^ 2 - b ^ 2) * v i ^ 2 : ℝ) : ℂ) + ((2 * a * b * v i ^ 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (b ^ 2 * v i ^ 2 : ℂ) * Complex.I_sq
  have ns : Complex.normSq (((a : ℂ) + b * Complex.I) * v i) = (a ^ 2 + b ^ 2) * v i ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_add_mul_I, Complex.normSq_ofReal]; ring
  have re : (((a : ℂ) + b * Complex.I) * v i * Y - (Complex.normSq (((a : ℂ) + b * Complex.I) * v i) + (((a : ℂ) + b * Complex.I) * v i) ^ 2) * t / 2).re
      = a * v i * Y - a ^ 2 * v i ^ 2 * t := by
    rw [ns, sq, show ((a : ℂ) + b * Complex.I) * v i * Y - ((((a ^ 2 + b ^ 2) * v i ^ 2 : ℝ) : ℂ) + ((((a ^ 2 - b ^ 2) * v i ^ 2 : ℝ) : ℂ)
      + ((2 * a * b * v i ^ 2 : ℝ) : ℂ) * Complex.I)) * t / 2
      = ((a * v i * Y - a ^ 2 * v i ^ 2 * t : ℝ) : ℂ) + ((b * v i * Y - a * b * v i ^ 2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  rw [weight, limit, Complex.norm_exp, re, ← exp_nat_mul]
  congr 2
  push_cast
  ring

/-- **And the state is the closed form on both sides of what the atoms started as**, with what nobody reads on top. -/
theorem state_is (b lost m n t Y : ℝ) (r : ℂ) :
    state p v a b lost m n t Y r = r * limit ((a + b * Complex.I) * m) t Y * star (limit ((a + b * Complex.I) * n) t Y) * Complex.exp (-(lost * (m - n) ^ 2 * t / 2))
      / (total p v a 0 t Y : ℝ) := by
  unfold state limit
  rw [Complex.star_def, ← Complex.exp_conj, mul_assoc r, mul_assoc r, ← Complex.exp_add, ← Complex.exp_add]
  congr 3
  simp only [Complex.normSq_add_mul_I, Complex.normSq_ofReal, map_sub, map_mul, map_add, map_div₀, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

variable {p v a}

theorem master_jump {t Y : ℝ} (h0 : total p v a 0 t Y ≠ 0) (b lost m n : ℝ) (r : ℂ) :
    HasDerivAt (fun y : ℝ => state p v a b lost m n t y r) (jump p v a b m n t Y * state p v a b lost m n t Y r) Y := by
  have hc : ((total p v a 0 t Y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
  have h : HasDerivAt (fun y : ℝ => ((a + b * Complex.I) * m + (a - b * Complex.I) * n) * (y : ℂ)
      - ((a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) + (a + b * Complex.I) ^ 2 * m ^ 2 + (a - b * Complex.I) ^ 2 * n ^ 2 + lost * (m - n) ^ 2) * t / 2)
      ((a + b * Complex.I) * m + (a - b * Complex.I) * n) Y := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := Y)).const_mul ((a + b * Complex.I) * m + (a - b * Complex.I) * n)).sub_const
      (((a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) + (a + b * Complex.I) ^ 2 * m ^ 2 + (a - b * Complex.I) ^ 2 * n ^ 2 + lost * (m - n) ^ 2 : ℂ) * t / 2)
  refine ((h.cexp.const_mul r).div (total_moves p v a 0 t Y).ofReal_comp hc).congr_deriv ?_
  unfold state jump mean
  push_cast
  field_simp

theorem master_second {t Y : ℝ} (h0 : total p v a 0 t Y ≠ 0) (b lost m n : ℝ) (r : ℂ) :
    HasDerivAt (fun y : ℝ => jump p v a b m n t y * state p v a b lost m n t y r)
      ((jump p v a b m n t Y ^ 2 - 4 * a ^ 2 * (mean p v a 2 t Y - mean p v a 1 t Y ^ 2 : ℝ)) * state p v a b lost m n t Y r) Y := by
  have hj : HasDerivAt (fun y : ℝ => jump p v a b m n t y) (-(2 * a * (2 * a * (mean p v a 2 t Y - mean p v a 1 t Y ^ 2) : ℝ))) Y := by
    simpa [jump] using ((mean_moves p v a h0).ofReal_comp.const_mul (2 * a : ℂ)).const_sub ((a + b * Complex.I) * m + (a - b * Complex.I) * n)
  refine (hj.mul (master_jump h0 b lost m n r)).congr_deriv ?_
  push_cast
  ring

theorem master_drift {t Y : ℝ} (h0 : total p v a 0 t Y ≠ 0) (b lost m n : ℝ) (r : ℂ) :
    HasDerivAt (fun s : ℝ => state p v a b lost m n s Y r)
      ((2 * a ^ 2 * (mean p v a 2 t Y : ℝ) - ((a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) + (a + b * Complex.I) ^ 2 * m ^ 2 + (a - b * Complex.I) ^ 2 * n ^ 2
        + lost * (m - n) ^ 2) / 2) * state p v a b lost m n t Y r) t := by
  have hc : ((total p v a 0 t Y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
  set g : ℂ := (a ^ 2 + b ^ 2) * (m ^ 2 + n ^ 2) + (a + b * Complex.I) ^ 2 * m ^ 2 + (a - b * Complex.I) ^ 2 * n ^ 2 + lost * (m - n) ^ 2 with hg
  have h : HasDerivAt (fun s : ℝ => ((a + b * Complex.I) * m + (a - b * Complex.I) * n) * (Y : ℂ) - g * (s : ℂ) / 2) (-(g / 2)) t := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul g).div_const 2).const_sub (((a + b * Complex.I) * m + (a - b * Complex.I) * n) * (Y : ℂ))
  refine ((h.cexp.const_mul r).div (total_ages p v a 0 t Y).ofReal_comp hc).congr_deriv ?_
  unfold state mean
  rw [← hg]
  push_cast
  field_simp
  ring

/-- **The stochastic master equation.** With `dY = 2a⟨J⟩ dt + dW` and Itô's rule `(dY)² = dt` a function of `t` and `Y` changes by `(∂ₜ + ½∂²_Y + 2a⟨J⟩∂_Y) dt + ∂_Y dW`.
For the state of the limit the first bracket is `-κ(m - n)²/2`, which is `κ(JρJ - ½{J², ρ})` between `m` and `n`: nothing in it depends on what was read. -/
theorem master {t Y : ℝ} (h0 : total p v a 0 t Y ≠ 0) (b lost m n : ℝ) (r : ℂ) :
    deriv (fun s : ℝ => state p v a b lost m n s Y r) t + deriv (deriv fun y : ℝ => state p v a b lost m n t y r) Y / 2
        + 2 * a * (mean p v a 1 t Y : ℝ) * deriv (fun y : ℝ => state p v a b lost m n t y r) Y
      = (a ^ 2 + b ^ 2 + lost) * (m * n - (m ^ 2 + n ^ 2) / 2) * state p v a b lost m n t Y r := by
  have near : ∀ᶠ y in 𝓝 Y, total p v a 0 t y ≠ 0 := (total_moves p v a 0 t Y).continuousAt.eventually_ne h0
  have e : deriv (fun y : ℝ => state p v a b lost m n t y r) =ᶠ[𝓝 Y] fun y => jump p v a b m n t y * state p v a b lost m n t y r :=
    near.mono fun y hy => (master_jump hy b lost m n r).deriv
  rw [e.deriv_eq, (master_second h0 b lost m n r).deriv, (master_jump h0 b lost m n r).deriv, (master_drift h0 b lost m n r).deriv]
  unfold jump
  push_cast
  linear_combination (norm := ring_nf) (0 : ℂ) * Complex.I_sq
  simp only [Complex.I_sq]
  ring

end master

/-! ### What a weak pulse can tell -/

/-- **A pulse never tells more than it disturbs.** `f` is the light's wave on the places `q`, `g` how it changes with `m`, both for a sum with weights that are taken into them. If the size of
the wave does not change, the square of `gain = Re Σ f*(q - q̄)g` is no more than the variance of the reading times `Σ|g|² - (Im Σ f*g)²`, the variance of what turns the light. So
`share` in `scales` is at most 1. -/
theorem tells_le {ι : Type*} [Fintype ι] (f g : ι → ℂ) (q : ι → ℝ) (c : ℝ) (one : ∑ i, ‖f i‖ ^ 2 = 1) (still : (∑ i, star (f i) * g i).re = 0) :
    (∑ i, star (f i) * (q i - c : ℝ) * g i).re ^ 2 ≤ (∑ i, (q i - c) ^ 2 * ‖f i‖ ^ 2) * (∑ i, ‖g i‖ ^ 2 - (∑ i, star (f i) * g i).im ^ 2) := by
  set d := (∑ i, star (f i) * g i).im with hd
  have hs : ∑ i, star (f i) * g i = d * Complex.I := Complex.ext (by simpa using still) (by simp [hd])
  have e1 : (∑ i, star (f i) * (q i - c : ℝ) * g i).re = (∑ i, star ((q i - c : ℝ) * f i) * (g i - d * Complex.I * f i)).re := by
    rw [← sub_eq_zero, ← Complex.sub_re, ← sum_sub_distrib, Complex.re_sum]
    refine sum_eq_zero fun i _ => ?_
    have : star (f i) * (q i - c : ℝ) * g i - star ((q i - c : ℝ) * f i) * (g i - d * Complex.I * f i)
        = (((q i - c) * d * Complex.normSq (f i) : ℝ) : ℂ) * Complex.I := by
      have := Complex.mul_conj (f i)
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast at this ⊢
      rw [← this]
      ring
    rw [this]
    simp
  have e2 : ∑ i, ‖g i - d * Complex.I * f i‖ ^ 2 = ∑ i, ‖g i‖ ^ 2 - d ^ 2 := by
    have h : ∀ i, ‖g i - d * Complex.I * f i‖ ^ 2 = ‖g i‖ ^ 2 - 2 * d * (star (f i) * g i).im + d ^ 2 * ‖f i‖ ^ 2 := by
      intro i
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    simp_rw [h]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, one, ← Complex.im_sum, ← hd]
    ring
  rw [e1, ← e2]
  calc _ ≤ ‖∑ i, star ((q i - c : ℝ) * f i) * (g i - d * Complex.I * f i)‖ ^ 2 := by
        rw [← sq_abs]; gcongr; exact Complex.abs_re_le_norm _
    _ ≤ (∑ i, ‖((q i - c : ℝ) : ℂ) * f i‖ * ‖g i - d * Complex.I * f i‖) ^ 2 := by
        gcongr
        refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star]
    _ ≤ (∑ i, ‖((q i - c : ℝ) : ℂ) * f i‖ ^ 2) * ∑ i, ‖g i - d * Complex.I * f i‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs]

/-! ### Light that is lost -/

/-- **Light that is lost fades a coherence as the limit has it.** A share `1 - η` of `α²` photons is lost in each of `K` pulses and leaves `exp ((1 - η)α²(cos θ - 1))` of a coherence, by
`turn_overlap`. Over the run that is `exp (-(1 - η) s/2)` with `s = Kα²θ² = κT d²`, up to a factor whose logarithm is no more than `(1 - η) s²/(24 K α²)`. -/
theorem lost_fades {K a θ η : ℝ} (hK : 0 < K) (ha : 0 < a) (hη : η ≤ 1) :
    |K * ((1 - η) * a ^ 2 * (cos θ - 1)) - -((1 - η) * (K * a ^ 2 * θ ^ 2) / 2)| ≤ (1 - η) * (K * a ^ 2 * θ ^ 2) ^ 2 / (24 * (K * a ^ 2)) := by
  have low := one_sub_sq_div_two_le_cos (x := θ)
  have high : cos θ ≤ 1 - θ ^ 2 / 2 + θ ^ 4 / 24 := by
    have h := abs_le.1 (abs_sin_sq_sub (θ / 2))
    have e : |θ / 2| ^ 4 = θ ^ 4 / 16 := by rw [show |θ / 2| ^ 4 = (|θ / 2| ^ 2) ^ 2 by ring, sq_abs]; ring
    have c : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
      have := cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, cos_sq'] at this
      linarith
    rw [e] at h
    rw [c]
    linarith [h.1]
  have hη' : 0 ≤ 1 - η := by linarith
  have e : K * ((1 - η) * a ^ 2 * (cos θ - 1)) - -((1 - η) * (K * a ^ 2 * θ ^ 2) / 2) = (1 - η) * (K * a ^ 2) * (cos θ - 1 + θ ^ 2 / 2) := by ring
  have r : (1 - η) * (K * a ^ 2 * θ ^ 2) ^ 2 / (24 * (K * a ^ 2)) = (1 - η) * (K * a ^ 2) * (θ ^ 4 / 24) := by field_simp
  rw [e, r, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-! ### The chances of a whole record -/

theorem wave_sq_int {v : ℝ} (hv : 0 < v) (a : ℝ) : Integrable fun y => wave v a y ^ 2 := by
  have : (fun y => wave v a y ^ 2) = fun y => ((2 * π * v) ^ (-(1 / 4) : ℝ)) ^ 2 * exp (-(1 / (2 * v)) * (y - a) ^ 2) := by
    funext y
    rw [wave, mul_pow, ← exp_nat_mul]
    congr 2
    push_cast
    field_simp
    ring
  rw [this]
  exact ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * v))).comp_sub_right a).const_mul _

/-- **How alike the records of two readings are**: `K` readings around `a` or around `b`, each with the variance `v`. -/
theorem record_overlap {v : ℝ} (hv : 0 < v) (a b : ℝ) (K : ℕ) :
    ∫ y : Fin K → ℝ, (∏ k, wave v a (y k)) * ∏ k, wave v b (y k) = exp (-(K * (a - b) ^ 2) / (8 * v)) := by
  simp_rw [← prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_pow (fun y => wave v a y * wave v b y), push_overlap hv, Fintype.card_fin, ← exp_nat_mul]
  congr 1
  ring

theorem record_whole {v : ℝ} (hv : 0 < v) (a : ℝ) (K : ℕ) : ∫ y : Fin K → ℝ, (∏ k, wave v a (y k)) ^ 2 = 1 := by
  simp_rw [sq]
  rw [record_overlap hv]
  simp

theorem record_cont (v a : ℝ) (K : ℕ) : Continuous fun y : Fin K → ℝ => ∏ k, wave v a (y k) := by
  unfold wave
  fun_prop

theorem record_mem {v : ℝ} (hv : 0 < v) (a : ℝ) (K : ℕ) : MemLp (fun y : Fin K → ℝ => ∏ k, wave v a (y k)) 2 := by
  rw [memLp_two_iff_integrable_sq (record_cont v a K).aestronglyMeasurable]
  simp_rw [← prod_pow]
  exact Integrable.fintype_prod (f := fun _ : Fin K => fun y => wave v a y ^ 2) fun _ => wave_sq_int hv a

/-- Two waves that overlap by `B` have squares that differ by no more than `2√(1 - B²)` in all. -/
theorem squares_near {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} (mf : MemLp f 2 μ) (mg : MemLp g 2 μ) (ff : ∫ y, f y ^ 2 ∂μ = 1)
    (gg : ∫ y, g y ^ 2 ∂μ = 1) : ∫ y, |f y ^ 2 - g y ^ 2| ∂μ ≤ √(2 - 2 * ∫ y, f y * g y ∂μ) * √(2 + 2 * ∫ y, f y * g y ∂μ) := by
  have i1 : Integrable (fun y => f y ^ 2) μ := mf.integrable_sq
  have i2 : Integrable (fun y => g y ^ 2) μ := mg.integrable_sq
  have i3 : Integrable (fun y => f y * g y) μ := mf.integrable_mul mg
  have dm : ∫ y, (f y - g y) ^ 2 ∂μ = 2 - 2 * ∫ y, f y * g y ∂μ := by
    have : ∀ y, (f y - g y) ^ 2 = f y ^ 2 + g y ^ 2 - 2 * (f y * g y) := fun y => by ring
    simp_rw [this]
    rw [integral_sub (f := fun y => f y ^ 2 + g y ^ 2) (i1.add i2) (i3.const_mul 2), integral_add i1 i2, integral_const_mul, ff, gg]; ring
  have dp : ∫ y, (f y + g y) ^ 2 ∂μ = 2 + 2 * ∫ y, f y * g y ∂μ := by
    have : ∀ y, (f y + g y) ^ 2 = f y ^ 2 + g y ^ 2 + 2 * (f y * g y) := fun y => by ring
    simp_rw [this]
    rw [integral_add (f := fun y => f y ^ 2 + g y ^ 2) (i1.add i2) (i3.const_mul 2), integral_add i1 i2, integral_const_mul, ff, gg]; ring
  have cs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2) (f := fun y => |f y - g y|) (g := fun y => |f y + g y|)
    (by constructor <;> norm_num) (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ => abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; exact (mf.sub mg).abs) (by rw [ENNReal.ofReal_ofNat]; exact (mf.add mg).abs)
  simp only [rpow_two, sq_abs] at cs
  rw [dm, dp, ← sqrt_eq_rpow, ← sqrt_eq_rpow] at cs
  refine le_trans (le_of_eq ?_) cs
  congr 1; funext y; rw [← abs_mul]; congr 1; ring

/-- **No test on whole records tells the two apart**: their chances differ by no more than `|a - b| √(K/v)` in all, which is `|bend|` for coherent light (`record_bend`). -/
theorem record_near {v : ℝ} (hv : 0 < v) (a b : ℝ) (K : ℕ) :
    ∫ y : Fin K → ℝ, |(∏ k, wave v a (y k)) ^ 2 - (∏ k, wave v b (y k)) ^ 2| ≤ |a - b| * √(K / v) := by
  have cs := squares_near (record_mem hv a K) (record_mem hv b K) (record_whole hv a K) (record_whole hv b K)
  rw [record_overlap hv] at cs
  have hB1 : exp (-(K * (a - b) ^ 2) / (8 * v)) ≤ 1 :=
    exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity)) (by positivity))
  have hB2 : exp (-(K * (a - b) ^ 2) / (8 * v)) ^ 2 = exp (-(K * (a - b) ^ 2 / (4 * v))) := by
    rw [← exp_nat_mul]; congr 1; push_cast; field_simp; ring
  have h := add_one_le_exp (-(K * (a - b) ^ 2 / (4 * v)))
  rw [← hB2] at h
  refine cs.trans ?_
  rw [← sqrt_mul (by linarith), show |a - b| * √(K / v) = √(4 * (K * (a - b) ^ 2 / (4 * v))) by
    rw [← sqrt_sq_eq_abs, ← sqrt_mul (sq_nonneg _)]; congr 1; field_simp]
  exact sqrt_le_sqrt (by linarith)

/-- For coherent light the readings are around `√2 α sin (φ m)`, and in the limit around `√2 α φ m`, both with the variance 1/2. -/
theorem record_bend (a φ m : ℝ) (K : ℕ) : |√2 * a * (φ * m) - √2 * a * sin (φ * m)| * √(K / (1 / 2)) = |bend K a φ m| := by
  rw [bend, abs_mul, abs_of_nonneg (sqrt_nonneg (2 * (K : ℝ)))]
  congr 2
  ring

end QMKitChecks.MeterLimit
