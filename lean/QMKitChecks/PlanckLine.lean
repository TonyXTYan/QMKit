/-
How strong gravity is at an energy, with extra dimensions and without, where a graviton with a mass stops being a theory, and MOND: the rest of `demos/parts/universe-dark.js`.
-/
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.IntervalCases

/-!
# The line of gravity

`M` is Planck's reduced mass `1/√(8πG)`, so gravity's strength between two particles of the energy `E` is `α = GE² = E²/8πM²`.

* `yukawa_wave` : `e^{−mr}/r` in space is `4π/(k² + m²)` in waves, which turns what `Gravitons.heavy_newton` says into a law for the distance.
* `size_right` : `sizeOf` is the radius for which `M² = Rⁿ M_Dⁿ⁺²`. `ball_volume` : the code's `ball` is the volume of a ball of radius 1 in every number of dimensions.
* `copies` : **the heavier copies of the graviton** have masses `|k|/R` with whole numbers `k`, and up to the energy `E` there are `ball n · (ER)ⁿ` of them, the more exactly the more there are.
* `strength_rises`, `strength_split`, `own_scale` : `α` rises with the energy, is the sum of `E²/8πM²` and a part that goes as `Eⁿ⁺²` and doesn't know Planck's mass, and is 1 at exactly one
  energy. With 2 to 6 extra dimensions that is between `M_D` and twice `M_D`.
* `einstein_line` : without extra dimensions that is at Planck's mass, `1/√G`. `scalar_line` : with Brans and Dicke's field and the measured `G`, `1/α` is larger by `1 + 1/(2ω + 3)`.
* `cutoff` : among waves up to the energy `(m²M)^⅓` no term that a graviton's mass can bring is larger than the free waves themselves, if at least one part of it isn't the scalar one.
  `cutoff_reached` : those with one `h` or two `A` are just as large there. `cutoff_alone` : terms of the scalar part alone would be much larger, so a theory has to do without them to get that far.
* `mond_slope`, `mond_newton`, `mond_deep` : how MOND's Lagrangian changes with the slope of `Φ`, from which `∇·(μ∇Φ) = 4πGρ` follows with `μ = F'`. Around a round mass Gauss's theorem makes that
  `μ g = g_N`, which is taken as given here and doesn't hold for masses of any shape. It is Newton's law for `F(y) = y`, and `g² = a₀ g_N` for `F(y) = ⅔ y^{3/2}`.

That each copy counts as much as the first is `Gravitons.fast_same`. That the scalar part alone can be left out in a consistent way is known (de Rham, Gabadadze and Tolley, 2010), and not proved here.
-/

namespace QMKitChecks.PlanckLine

open Real Filter Topology MeasureTheory Pointwise

/-! ### From waves to distances -/

/-- **`e^{−mr}/r` as waves**: summed over all space, with `sin(kr)/kr` for the mean of a wave over the directions. For `m → 0` it is `1/r` and `4π/k²`. -/
theorem yukawa_wave {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : ∫ r in Set.Ioi (0 : ℝ), 4 * π * r ^ 2 * (exp (-m * r) / r) * (sin (k * r) / (k * r)) = 4 * π / (k ^ 2 + m ^ 2) := by
  have h0 : k ^ 2 + m ^ 2 ≠ 0 := by positivity
  set f : ℝ → ℝ := fun r => -(4 * π / k) * (exp (-m * r) * (m * sin (k * r) + k * cos (k * r))) / (k ^ 2 + m ^ 2) with hf
  have d (r : ℝ) : HasDerivAt f (4 * π / k * (exp (-m * r) * sin (k * r))) r := by
    have e1 : HasDerivAt (fun r => exp (-m * r)) (exp (-m * r) * (-m)) r := by simpa using ((hasDerivAt_id r).const_mul (-m)).exp
    have e2 : HasDerivAt (fun r => sin (k * r)) (cos (k * r) * k) r := by simpa using ((hasDerivAt_id r).const_mul k).sin
    have e3 : HasDerivAt (fun r => cos (k * r)) (-sin (k * r) * k) r := by simpa using ((hasDerivAt_id r).const_mul k).cos
    refine (((e1.mul ((e2.const_mul m).add (e3.const_mul k))).const_mul (-(4 * π / k))).div_const (k ^ 2 + m ^ 2)).congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp
    ring
  have int : IntegrableOn (fun r => 4 * π / k * (exp (-m * r) * sin (k * r))) (Set.Ioi 0) := by
    refine Integrable.const_mul ?_ _
    refine Integrable.mono' (exp_neg_integrableOn_Ioi 0 hm) (by fun_prop) (ae_of_all _ fun r => ?_)
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_le_one _)
  have lim : Tendsto f atTop (𝓝 0) := by
    have e : Tendsto (fun r => exp (-m * r)) atTop (𝓝 0) := by
      have := tendsto_exp_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.2 hm))
      simpa [Function.comp_def] using this
    have b : Tendsto (fun r => exp (-m * r) * (m * sin (k * r) + k * cos (k * r))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun r => exp (-m * r) * (m + k)) (fun r => ?_) (by simpa using e.mul_const (m + k))
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos (exp_pos _)]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (exp_pos _).le
      rw [abs_mul, abs_mul, abs_of_pos hm, abs_of_pos hk]
      nlinarith [abs_sin_le_one (k * r), abs_cos_le_one (k * r)]
    simpa [hf] using (b.const_mul (-(4 * π / k))).div_const (k ^ 2 + m ^ 2)
  have all := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun r _ => d r) int lim
  have same : ∫ r in Set.Ioi (0 : ℝ), 4 * π * r ^ 2 * (exp (-m * r) / r) * (sin (k * r) / (k * r)) = ∫ r in Set.Ioi (0 : ℝ), 4 * π / k * (exp (-m * r) * sin (k * r)) :=
    setIntegral_congr_fun measurableSet_Ioi fun r hr => by
      have : r ≠ 0 := (Set.mem_Ioi.1 hr).ne'
      field_simp
  rw [same, all]
  simp [hf]
  field_simp

/-! ### Small extra dimensions -/

/-- `sizeOf`. -/
noncomputable def size (n : ℕ) (M D : ℝ) : ℝ := (M ^ 2 / D ^ (n + 2)) ^ (1 / (n : ℝ))

lemma size_pos (n : ℕ) {M D : ℝ} (hM : 0 < M) (hD : 0 < D) : 0 < size n M D := rpow_pos_of_pos (by positivity) _

theorem size_right {n : ℕ} (hn : n ≠ 0) {M D : ℝ} (hM : 0 < M) (hD : 0 < D) : size n M D ^ n * D ^ (n + 2) = M ^ 2 := by
  rw [size, ← rpow_natCast, ← rpow_mul (by positivity), one_div_mul_cancel (by exact_mod_cast hn), rpow_one]
  field_simp

/-- `ball`. -/
noncomputable def ball : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | n + 2 => ball n * 2 * π / (n + 2 : ℕ)

lemma ball_pos : ∀ n, 0 < ball n
  | 0 => one_pos
  | 1 => two_pos
  | n + 2 => by have := ball_pos n; rw [ball]; positivity

lemma ball_gamma : ∀ n : ℕ, ball n = √π ^ n / Gamma (n / 2 + 1)
  | 0 => by simp [ball]
  | 1 => by
    have h : Gamma ((1 : ℕ) / 2 + 1) = 1 / 2 * √π := by rw [Nat.cast_one, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    rw [h, ball]; field_simp
  | n + 2 => by
    have h : ((n + 2 : ℕ) : ℝ) / 2 + 1 = (n / 2 + 1) + 1 := by push_cast; ring
    have g : 0 < Gamma ((n : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
    rw [ball, ball_gamma n, h, Gamma_add_one (s := (n : ℝ) / 2 + 1) (by positivity), pow_add, sq_sqrt pi_pos.le]
    generalize Gamma ((n : ℝ) / 2 + 1) = c at g
    push_cast
    field_simp

/-- What is less than 1 from the middle, in `n` dimensions. -/
def inside (n : ℕ) : Set (Fin n → ℝ) := {v | ∑ i, v i ^ 2 < 1}

lemma inside_eq (n : ℕ) : inside n = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext v
  simp [inside, EuclideanSpace.norm_eq, sqrt_lt' one_pos]

/-- **`ball` is the volume** of a ball of radius 1. -/
theorem ball_volume (n : ℕ) : volume.real (inside n) = ball n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : inside 0 = Set.univ := by ext; simp [inside]
    rw [this, Measure.real, volume_pi, Measure.pi_of_empty]; simp [ball]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [inside_eq, Measure.real, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage measurableSet_ball.nullMeasurableSet, EuclideanSpace.volume_ball, ball_gamma]
  simp [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ √π ^ n / Gamma (n / 2 + 1) from by rw [← ball_gamma]; exact (ball_pos n).le)]

/-- The graviton's copies with `|k| < x`: one for each `n` whole numbers. Their mass is `|k|/R`, and `x = ER`. -/
def below (n : ℕ) (x : ℝ) : Set (Fin n → ℤ) := {k | ∑ i, (k i : ℝ) ^ 2 < x ^ 2}

/-- **How many copies there are** below an energy: for each `(ER)ⁿ` as many as the volume of a ball says, in the long run. -/
theorem copies (n : ℕ) : Tendsto (fun x : ℝ => (Nat.card (below n x) : ℝ) / x ^ n) atTop (𝓝 (ball n)) := by
  have conv : Convex ℝ (inside n) := by
    rw [inside_eq]
    exact (convex_ball _ _).linear_preimage (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
  have meas : MeasurableSet (inside n) := by
    exact measurableSet_lt (f := fun v : Fin n → ℝ => ∑ i, v i ^ 2) (g := fun _ => 1) (by fun_prop) measurable_const
  have bdd : Bornology.IsBounded (inside n) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset fun v hv => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg one_pos.le]
    intro i
    have : v i ^ 2 ≤ ∑ j, v j ^ 2 := Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le_one_iff_mul_self_le_one.2 (by have h := hv.out; nlinarith)
  have main := tendsto_card_div_pow_atTop_volume' (inside n) bdd meas (conv.addHaar_frontier volume) (by
    rintro x y hx hy _ ⟨v, hv, rfl⟩
    have hy' : 0 < y := hx.trans_le hy
    refine ⟨(x / y) • v, ?_, by simp only [smul_smul]; congr 1; field_simp⟩
    have q : (x / y) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hy').2 hy)
    have : ∑ i, ((x / y) • v) i ^ 2 = (x / y) ^ 2 * ∑ i, v i ^ 2 := by simp [mul_pow, Finset.mul_sum]
    show (∑ i, ((x / y) • v) i ^ 2 : ℝ) < 1
    rw [this]
    have h := hv.out
    have : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith)
  rw [ball_volume, Fintype.card_fin] at main
  refine main.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  congr 2
  refine (Nat.card_congr (Equiv.ofBijective (fun k : below n x => (⟨fun i => x⁻¹ * (k.1 i : ℝ), ?_, ?_⟩ : ↑(inside n ∩ x⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) : Set (Fin n → ℝ))))) ⟨?_, ?_⟩)).symm
  · have h := k.2.out
    show ∑ i, (x⁻¹ * (k.1 i : ℝ)) ^ 2 < 1
    simp only [mul_pow, ← Finset.mul_sum]
    rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one]
    exact h
  · refine Set.smul_mem_smul_set (a := x⁻¹) (b := fun i => (k.1 i : ℝ)) ?_
    rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
    intro i; exact ⟨k.1 i, by simp⟩
  · rintro ⟨k, hk⟩ ⟨l, hl⟩ e
    ext i
    have := congrFun (congrArg Subtype.val e) i
    have := mul_left_cancel₀ (inv_ne_zero hx.ne') this
    exact_mod_cast this
  · rintro ⟨v, hv, w, hw, rfl⟩
    rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem] at hw
    choose k hk using hw
    have hk' (i) : (k i : ℝ) = w i := by simpa using hk i
    refine ⟨⟨k, ?_⟩, ?_⟩
    · have h : ∑ i, (x⁻¹ • w) i ^ 2 < 1 := hv
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] at h
      rw [inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one] at h
      show ∑ i, (k i : ℝ) ^ 2 < x ^ 2
      simpa [hk'] using h
    · ext i; simp [hk']

/-! ### Where it gets strong -/

/-- `α` of gravity at the energy `E` in 4 + n dimensions: 1 over the code's `weakness("extra", …)`, and with 0 for the copies that of Einstein's. -/
noncomputable def strength (n : ℕ) (M D E : ℝ) : ℝ := E ^ 2 / (8 * π * M ^ 2) * (1 + ball n * (E * size n M D) ^ n)

theorem strength_rises (n : ℕ) {M D : ℝ} (hM : 0 < M) (hD : 0 < D) : StrictMonoOn (strength n M D) (Set.Ici 0) := by
  intro x hx y hy h
  have hs := size_pos n hM hD
  have hb := ball_pos n
  have hx : 0 ≤ x := hx
  have p : (x * size n M D) ^ n ≤ (y * size n M D) ^ n := by gcongr
  unfold strength
  have : x ^ 2 < y ^ 2 := by gcongr
  calc _ ≤ x ^ 2 / (8 * π * M ^ 2) * (1 + ball n * (y * size n M D) ^ n) := by gcongr
    _ < _ := by have : 0 < 1 + ball n * (y * size n M D) ^ n := by have := hx.trans_lt h; positivity
                gcongr

/-- **Planck's mass drops out** of the part that extra dimensions bring. -/
theorem strength_split {n : ℕ} (hn : n ≠ 0) {M D : ℝ} (hM : 0 < M) (hD : 0 < D) (E : ℝ) : strength n M D E = E ^ 2 / (8 * π * M ^ 2) + ball n / (8 * π) * (E / D) ^ (n + 2) := by
  have h := size_right hn hM hD
  have e : size n M D ^ n = M ^ 2 / D ^ (n + 2) := by rw [eq_div_iff (by positivity)]; exact h
  rw [strength, mul_pow, e, div_pow]
  field_simp
  ring

/-- Einstein's line is at 1 at Planck's mass `√(8π) M = 1/√G`, and four times as low at twice the energy. -/
theorem einstein_line {M E : ℝ} (hM : 0 < M) : (√(8 * π) * M) ^ 2 / (8 * π * M ^ 2) = 1 ∧ (2 * E) ^ 2 / (8 * π * M ^ 2) = 4 * (E ^ 2 / (8 * π * M ^ 2)) := by
  constructor
  · rw [mul_pow, sq_sqrt (by positivity), div_self (by positivity)]
  · ring

lemma ball_small {n : ℕ} (h2 : 2 ≤ n) (h6 : n ≤ 6) : ball n < 6 ∧ 8 * π < ball n * 2 ^ (n + 2) := by
  have p3 := pi_gt_three
  have p4 := pi_lt_d2
  have s1 : 9 < π ^ 2 := by nlinarith
  have s2 : π ^ 2 < 9.93 := by nlinarith
  have c1 : 27 < π ^ 3 := by nlinarith
  have c2 : π ^ 3 < 31.3 := by nlinarith
  interval_cases n <;> norm_num [ball] <;> constructor <;> nlinarith

/-- **Gravity gets strong at its own scale**: with 2 to 6 extra dimensions `α` is 1 at exactly one energy, and that is between `M_D` and twice `M_D`. -/
theorem own_scale {n : ℕ} (h2 : 2 ≤ n) (h6 : n ≤ 6) {M D : ℝ} (hD : 0 < D) (hDM : D ≤ M) : ∃! E, 0 ≤ E ∧ strength n M D E = 1 ∧ D < E ∧ E < 2 * D := by
  have hM := hD.trans_le hDM
  have hn : n ≠ 0 := by omega
  obtain ⟨b1, b2⟩ := ball_small h2 h6
  have p3 := pi_gt_three
  have up := strength_rises n hM hD
  have low : strength n M D D < 1 := by
    rw [strength_split hn hM hD, div_self hD.ne', one_pow, mul_one]
    have : D ^ 2 / (8 * π * M ^ 2) ≤ 1 / (8 * π) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : D ^ 2 ≤ M ^ 2 := by gcongr
      nlinarith [pi_pos]
    have : ball n / (8 * π) < 6 / (8 * π) := by gcongr
    have : 1 / (8 * π) + 6 / (8 * π) < 1 := by rw [← add_div, div_lt_one (by positivity)]; linarith
    linarith
  have high : 1 < strength n M D (2 * D) := by
    rw [strength_split hn hM hD, mul_div_assoc, div_self hD.ne', mul_one]
    have : 1 < ball n / (8 * π) * 2 ^ (n + 2) := by rw [div_mul_eq_mul_div, one_lt_div (by positivity)]; exact b2
    have : 0 < (2 * D) ^ 2 / (8 * π * M ^ 2) := by positivity
    linarith
  have cont : ContinuousOn (strength n M D) (Set.Icc D (2 * D)) := by unfold strength; fun_prop
  obtain ⟨E, ⟨e1, e2⟩, e⟩ := intermediate_value_Ioo (by linarith) cont ⟨low, high⟩
  exact ⟨E, ⟨by linarith, e, e1, e2⟩, fun F ⟨f0, f, _, _⟩ => up.injOn f0 (show (0 : ℝ) ≤ E by linarith) (f.trans e.symm)⟩

/-- **With Brans and Dicke's field**, `G` as measured between bodies at rest is `1 + 1/(2ω + 3)` times that of the gravitons (`Gravitons.scalar_rest`), and only the gravitons pull at what is
fast (`Gravitons.scalar_fast`). So `1/α` is by this factor above Einstein's line for the same measured `G`. -/
theorem scalar_line {G₀ ω E : ℝ} (hG : 0 < G₀) (hω : 0 < ω) (hE : 0 < E) : 1 / (G₀ * E ^ 2) = 1 / (G₀ * (1 + 1 / (2 * ω + 3)) * E ^ 2) * (1 + 1 / (2 * ω + 3)) := by
  field_simp

/-! ### Where a graviton with a mass stops -/

/-- How large a term with `a` times the wave `h`, `b` times its part `A` and `c` times its scalar part is at the energy `E`: `M²m² (h/M)^a (∂A/Mm)^b (∂∂φ/Mm²)^c` with each wave of the size `E`
and each `∂` another `E`. The free waves are `E⁴`. -/
noncomputable def term (M m E : ℝ) (a b c : ℕ) : ℝ := M ^ 2 * m ^ 2 * (E / M) ^ a * (E ^ 2 / (M * m)) ^ b * (E ^ 3 / (M * m ^ 2)) ^ c

lemma term_eq {M m E : ℝ} (hM : 0 < M) (hm : 0 < m) (hE : 0 < E) (a b c : ℕ) :
    term M m E a b c * (m / E) ^ 2 * (E ^ 3 / (M * m ^ 2)) ^ 2 = E ^ 4 * (m / E) ^ (2 * a + b) * (E ^ 3 / (M * m ^ 2)) ^ (a + b + c) := by
  have e1 : E / M = (m / E) ^ 2 * (E ^ 3 / (M * m ^ 2)) := by field_simp
  have e2 : E ^ 2 / (M * m) = m / E * (E ^ 3 / (M * m ^ 2)) := by field_simp
  have e3 : M ^ 2 * m ^ 2 * (m / E) ^ 2 * (E ^ 3 / (M * m ^ 2)) ^ 2 = E ^ 4 := by field_simp
  rw [term, e1, e2, ← e3]
  ring

/-- **Up to `(m²M)^⅓`** a term with three waves or more is no larger than the free waves, unless it is made of the scalar part, or of that and a single `A`. -/
theorem cutoff {M m E : ℝ} (hM : 0 < M) (hm : 0 < m) (hE : m ≤ E) (top : E ^ 3 ≤ m ^ 2 * M) {a b c : ℕ} (all : 2 ≤ a + b + c) (h : 2 ≤ 2 * a + b) : term M m E a b c ≤ E ^ 4 := by
  have hE0 := hm.trans_le hE
  have z : m / E ≤ 1 := (div_le_one hE0).2 hE
  have y : E ^ 3 / (M * m ^ 2) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have z0 : 0 < m / E := by positivity
  have y0 : 0 < E ^ 3 / (M * m ^ 2) := by positivity
  have e := term_eq hM hm hE0 a b c
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le all
  have : term M m E a b c = E ^ 4 * ((m / E) ^ i * (E ^ 3 / (M * m ^ 2)) ^ j) := by
    rw [hi, hj, pow_add, pow_add] at e
    have n : (m / E) ^ 2 * (E ^ 3 / (M * m ^ 2)) ^ 2 ≠ 0 := by positivity
    apply mul_right_cancel₀ n
    linear_combination e
  rw [this]
  exact mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ z0.le z)).trans (pow_le_one₀ y0.le y))

/-- At that energy itself the terms with one `h`, or with two `A`, beside any number of scalars are exactly as large as the free waves. -/
theorem cutoff_reached {M m E : ℝ} (hM : 0 < M) (hm : 0 < m) (hE : 0 < E) (top : E ^ 3 = m ^ 2 * M) {a b c : ℕ} (h : 2 * a + b = 2) : term M m E a b c = E ^ 4 := by
  have e := term_eq hM hm hE a b c
  rw [h, show E ^ 3 / (M * m ^ 2) = 1 by rw [top]; field_simp, one_pow, one_pow, mul_one, mul_one] at e
  exact mul_right_cancel₀ (by positivity) e

/-- Terms of the scalar part alone would be larger there by `(E/m)²`. -/
theorem cutoff_alone {M m E : ℝ} (hM : 0 < M) (hm : 0 < m) (hE : 0 < E) (top : E ^ 3 = m ^ 2 * M) (c : ℕ) : term M m E 0 0 c = E ^ 4 * (E / m) ^ 2 := by
  have e := term_eq hM hm hE 0 0 c
  rw [show E ^ 3 / (M * m ^ 2) = 1 by rw [top]; field_simp, one_pow, one_pow, mul_one, mul_one, pow_zero, mul_one] at e
  rw [← e]; field_simp

/-! ### MOND -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **How MOND's Lagrangian `−(a₀²/8πG) F(|∇Φ|²/a₀²)` changes** with the slope `v = ∇Φ`: by `−(1/4πG) F' v`. Beside `−ρΦ` the action stands still if `∇·(F' ∇Φ) = 4πGρ`. -/
theorem mond_slope {F : ℝ → ℝ} {F' a G : ℝ} (ha : a ≠ 0) (v w : V) (hF : HasDerivAt F F' (‖v‖ ^ 2 / a ^ 2)) :
    HasDerivAt (fun ε : ℝ => -(a ^ 2 / (8 * π * G)) * F (‖v + ε • w‖ ^ 2 / a ^ 2)) (-(1 / (4 * π * G)) * (F' * inner ℝ v w)) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => v + ε • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have h2 := (h1.norm_sq).div_const (a ^ 2)
  have h3 : HasDerivAt F F' (‖v + (0 : ℝ) • w‖ ^ 2 / a ^ 2) := by simpa using hF
  refine ((h3.comp (0 : ℝ) h2).const_mul (-(a ^ 2 / (8 * π * G)))).congr_deriv ?_
  simp only [zero_smul, add_zero]
  rcases eq_or_ne G 0 with rfl | hG
  · simp
  · field_simp; ring

/-- With `F(y) = y` the factor is 1, which is Newton's law. -/
theorem mond_newton (y : ℝ) : HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id y

/-- **Where gravity is weak**: with `F(y) = ⅔ y^{3/2}` the factor is `μ = g/a₀`. So around a round mass, where `μ g = g_N`, a pull that would be `g_N` is
`g = √(a₀ g_N)`. -/
theorem mond_deep {a g gN : ℝ} (ha : 0 < a) (hg : 0 < g) (hN : 0 ≤ gN) :
    HasDerivAt (fun y : ℝ => 2 / 3 * y ^ (3 / 2 : ℝ)) (g / a) (g ^ 2 / a ^ 2) ∧ (g / a * g = gN ↔ g = √(a * gN)) := by
  constructor
  · refine ((hasDerivAt_rpow_const (p := 3 / 2) (Or.inl (by positivity : g ^ 2 / a ^ 2 ≠ 0))).const_mul (2 / 3)).congr_deriv ?_
    rw [← div_pow, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow, sqrt_sq (by positivity)]
    ring
  · rw [div_mul_eq_mul_div, div_eq_iff ha.ne']
    constructor <;> intro h
    · rw [show a * gN = g ^ 2 by linarith, sqrt_sq hg.le]
    · have := sq_sqrt (show 0 ≤ a * gN by positivity)
      rw [← h] at this; linarith

end QMKitChecks.PlanckLine
