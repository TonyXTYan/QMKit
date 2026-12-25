/-
The decays of the Higgs by formula: `toFermions`, `toBosons`, `runs`, `toPhotons` and `toGluons` of `demos/parts/rates.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import QMKitChecks.Reactions

/-!
# The Higgs into fermions and into W and Z

* `fermion_spins`, `fermions` : from the rule `−i m/v`, `Σ|ℳ|² = 2N(m/v)²(M² − 4m²)`, and with that the formula for the width of two gives **`toFermions`**, `N m²Mβ³/(8πv²)`.
* `boson_spins`, `boson_dot` : `Σ|ε₁*·ε₂*|² = 2 + (k₁·k₂)²/(k₁²k₂²)`, with `k₁·k₂ = (M² − s₁ − s₂)/2`.
* `on_shell` : from the rule `2i(m²/v)g^μν`, **the rate into two real bosons is `δ GM³/(16√2 π) √(1−4x)(1 − 4x + 12x²)`**, `δ = 2` for the W and 1 for the Z, which are alike.
* `off_shell` : for bosons of other masses than usual the same gives what `toBosons` integrates.
* `breit_wigner` : even steps in the code's angle are steps weighted with the Breit–Wigner curve.
* `narrow` : **as the bosons' own width goes to 0, `toBosons` tends to the rate on shell**.

The factors that the strong force adds to `toFermions` are numbers from the literature and not proved.
-/

namespace QMKitChecks.HiggsDecays

open MeasureTheory Real Set Filter Topology Matrix
open QMKitChecks.Kinematics QMKitChecks.Reactions

/-- `VEV`: the value of the Higgs field, `1/√(√2 G)`. -/
noncomputable def vev (G : ℝ) : ℝ := 1 / √(√2 * G)

theorem vev_sq {G : ℝ} (hG : 0 < G) : 1 / vev G ^ 2 = √2 * G := by
  rw [vev, div_pow, one_pow, one_div_one_div, sq_sqrt (by positivity)]

theorem vev_pos {G : ℝ} (hG : 0 < G) : 0 < vev G := by unfold vev; positivity

private lemma two_same {M m : ℝ} (hm : 0 ≤ m) (h : 2 * m < M) : momentum M m m = M / 2 * √(1 - 4 * m * m / (M * M)) := by
  have hM : 0 < M := by linarith
  have h1 : 0 ≤ M / 2 * √(1 - 4 * m * m / (M * M)) := by positivity
  rw [← sqrt_sq (momentum_nonneg hm hm M), ← sqrt_sq h1]
  congr 1
  rw [momentum_sq hm hm (by linarith), mul_pow, sq_sqrt]
  · field_simp; ring
  · rw [sub_nonneg, div_le_one (by positivity)]; nlinarith

/-! ### Two fermions -/

open QMKitChecks.Minkowski in
/-- A trace of two: `tr(v̸ w̸) = 4 v·w`. -/
theorem trace_slash_mul (v w : Vec) : (slash v * slash w).trace = 4 * dot v w := by
  have h := congrArg Matrix.trace (slash_mul v w)
  rw [trace_add, trace_mul_comm (slash w), trace_smul, trace_one] at h
  simp only [Fintype.card_sum, Fintype.card_fin, smul_eq_mul] at h
  push_cast at h
  linear_combination h / 2

open QMKitChecks.Minkowski in
/-- **The spins of the pair, summed**: with the rule `−i m/v`, `N` colours, and `p̸ ± m` for the sums over spinors, `Σ|ℳ|² = N (m/v)² tr((p̸₁ + m)(p̸₂ − m)) = 2N (m/v)² (M² −
4m²)`. -/
theorem fermion_spins (N m v M : ℂ) {p q : Vec} (hp : dot p p = m ^ 2) (hq : dot q q = m ^ 2) (hM : dot (p + q) (p + q) = M ^ 2) :
    N * (m / v) ^ 2 * ((slash p + m • 1) * (slash q - m • 1)).trace = 2 * N * (m / v) ^ 2 * (M ^ 2 - 4 * m ^ 2) := by
  have t0 : ∀ u : Vec, (slash u).trace = 0 := fun u => by simp [slash, Matrix.trace, Fintype.sum_sum_type]
  have e : ((slash p + m • 1) * (slash q - m • 1)).trace = 4 * dot p q - 4 * m ^ 2 := by
    rw [add_mul, mul_sub, mul_sub, trace_add, trace_sub, trace_sub, trace_slash_mul]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul, trace_smul, t0, trace_one, Fintype.card_sum, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  rw [dot_add_left, dot_add_right, dot_add_right, hp, hq, dot_comm q p] at hM
  rw [e, ← hM]; ring

/-- `toFermions` for a mass `m` in the end, without the factor `more` of the strong force. -/
noncomputable def toFermions (N G M m : ℝ) : ℝ := N * G * M * m * m / (4 * √2 * π) * (1 - 4 * m * m / (M * M)) ^ (1.5 : ℝ)

/-- **Into two fermions**: `N m² M β³/(8π v²)`, and that is what the code has with `G` for `v`. -/
theorem fermions {N G M m : ℝ} (hG : 0 < G) (hm : 0 ≤ m) (h : 2 * m < M) :
    widthTwo M m m (2 * N * (m / vev G) ^ 2 * (M ^ 2 - 4 * m ^ 2)) 1 = toFermions N G M m ∧
      toFermions N G M m = N * m ^ 2 * M * √(1 - 4 * m * m / (M * M)) ^ 3 / (8 * π * vev G ^ 2) := by
  have hM : 0 < M := by linarith
  have b0 : 0 ≤ 1 - 4 * m * m / (M * M) := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have cube : (1 - 4 * m * m / (M * M)) ^ (1.5 : ℝ) = √(1 - 4 * m * m / (M * M)) ^ 3 := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul b0]; norm_num
  have hv := vev_sq hG
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have s0 : √2 ≠ 0 := by positivity
  have v0 := vev_pos hG
  have g : G = 1 / (√2 * vev G ^ 2) := by
    rw [div_eq_iff (by positivity)] at hv
    rw [eq_div_iff (by positivity)]; linarith
  have second : toFermions N G M m = N * m ^ 2 * M * √(1 - 4 * m * m / (M * M)) ^ 3 / (8 * π * vev G ^ 2) := by
    rw [toFermions, cube]
    nth_rewrite 1 [g]
    have : √2 * √2 * 4 = 8 := by rw [hs]; norm_num
    field_simp
    rw [show √2 ^ 2 = 2 by rw [sq, hs]]; ring
  refine ⟨?_, second⟩
  rw [second, widthTwo, two_same hm h]
  have sq := sq_sqrt b0
  have e : M ^ 2 - 4 * m ^ 2 = M ^ 2 * √(1 - 4 * m * m / (M * M)) ^ 2 := by rw [sq]; field_simp
  rw [e]; field_simp

/-! ### Two bosons -/

/-- The sum over the three polarisations of a boson with the momentum `k`, `k² = s`: `Σ ε^μ ε*^ν = −g^μν + k^μ k^ν/s`. -/
noncomputable def spins (k : Four) (s : ℝ) (μ ν : Fin 4) : ℝ := -(if μ = ν then ![1, -1, -1, -1] μ else 0) + k μ * k ν / s

/-- **The spins of two bosons, summed**: `Σ|ε₁*·ε₂*|² = 2 + (k₁·k₂)²/(k₁² k₂²)`, two ways across and one along. -/
theorem boson_spins {k l : Four} {s t : ℝ} (hk : rdot k k = s) (hl : rdot l l = t) (s0 : s ≠ 0) (t0 : t ≠ 0) :
    ∑ μ, ∑ ν, ![1, -1, -1, -1] μ * ![1, -1, -1, -1] ν * spins k s μ ν * spins l t μ ν = 2 + rdot k l ^ 2 / (s * t) := by
  have e : ∑ μ, ∑ ν, ![1, -1, -1, -1] μ * ![1, -1, -1, -1] ν * spins k s μ ν * spins l t μ ν = 4 - rdot k k / s - rdot l l / t + rdot k l ^ 2 / (s * t) := by
    simp only [spins, Fin.sum_univ_four, rdot, cons_val, Fin.isValue]
    simp only [ite_true, Fin.reduceEq, ite_false]
    field_simp; ring
  rw [e, hk, hl, div_self s0, div_self t0]; ring

/-- With `k₁ + k₂` at rest and of the energy `M`, `k₁·k₂ = (M² − s₁ − s₂)/2`. -/
theorem boson_dot {k l : Four} {s t M : ℝ} (hk : rdot k k = s) (hl : rdot l l = t) (h : rdot (k + l) (k + l) = M ^ 2) : rdot k l = (M ^ 2 - s - t) / 2 := by
  simp only [rdot, Pi.add_apply] at *
  linarith

/-- What `toBosons` integrates, by the squared masses of the two. -/
noncomputable def room (M s₁ s₂ : ℝ) : ℝ :=
  let l := (1 - s₁ / (M * M) - s₂ / (M * M)) ^ 2 - 4 * s₁ * s₂ / M ^ 4
  if 0 < l then √l * (l + 12 * s₁ * s₂ / M ^ 4) else 0

/-- `|ℳ|²` for `H → V V` with the rule `2i (m²/v) g^μν`, where the bosons have the squared masses `s₁`, `s₂`. -/
noncomputable def bosons (G m M s₁ s₂ : ℝ) : ℝ := (2 * m ^ 2 / vev G) ^ 2 * (2 + ((M ^ 2 - s₁ - s₂) / 2) ^ 2 / (s₁ * s₂))

/-- **Two bosons that are not on shell.** The rate into two of the masses `√s₁`, `√s₂`, times `s₁ s₂/m⁴`, is the code's `room` times `2 G M³/(16√2 π)`. The factor `s/m²` for each
is how
the width of a boson into light fermions grows with its mass, `√s Γ(√s) = (s/m²) mΓ`. -/
theorem off_shell {G m M a b : ℝ} (hG : 0 < G) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) (h : a + b < M) :
    widthTwo M a b (bosons G m M (a ^ 2) (b ^ 2)) 1 * (a ^ 2 / m ^ 2 * (b ^ 2 / m ^ 2)) = 2 * G * M ^ 3 / (16 * √2 * π) * room M (a ^ 2) (b ^ 2) := by
  have hM : 0 < M := by linarith
  have hv := vev_sq hG
  have v0 := vev_pos hG
  have hs : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have s0 : 0 < √2 := by positivity
  obtain ⟨l, hl⟩ : ∃ l, l = (1 - a ^ 2 / (M * M) - b ^ 2 / (M * M)) ^ 2 - 4 * a ^ 2 * b ^ 2 / M ^ 4 := ⟨_, rfl⟩
  have fact : l = (M ^ 2 - (a + b) ^ 2) * (M ^ 2 - (a - b) ^ 2) / M ^ 4 := by rw [hl]; field_simp; ring
  have l0 : 0 < l := by
    rw [fact]
    have h1 : 0 < M ^ 2 - (a + b) ^ 2 := by nlinarith
    have h2 : 0 < M ^ 2 - (a - b) ^ 2 := by nlinarith [mul_pos ha hb]
    positivity
  have mom : momentum M a b = M / 2 * √l := by
    rw [← sqrt_sq (momentum_nonneg ha.le hb.le M), ← sqrt_sq (by positivity : 0 ≤ M / 2 * √l)]
    congr 1
    rw [momentum_sq ha.le hb.le h, mul_pow, sq_sqrt l0.le, fact]; field_simp; ring
  have g : (1 / vev G) ^ 2 = √2 * G := by rw [div_pow, one_pow, hv]
  have e : bosons G m M (a ^ 2) (b ^ 2) * (a ^ 2 / m ^ 2 * (b ^ 2 / m ^ 2)) = √2 * G * M ^ 4 * (l + 12 * a ^ 2 * b ^ 2 / M ^ 4) := by
    rw [← g, bosons, hl]; field_simp; ring
  rw [widthTwo, room, ← hl, ite_eq_left l0, mom]
  calc _ = bosons G m M (a ^ 2) (b ^ 2) * (a ^ 2 / m ^ 2 * (b ^ 2 / m ^ 2)) * (M / 2 * √l) / (8 * π * M * M * 1) := by ring
    _ = _ := by
      rw [e]; field_simp; rw [hs]; ring

/-- **On shell**: with `x = m²/M²` the rate is `δ G M³/(16√2 π) √(1 − 4x) (1 − 4x + 12x²)`, with `δ = 2` for the W, whose two are different, and `δ = 1` for the Z, whose two are
alike. -/
theorem on_shell {G m M : ℝ} (hG : 0 < G) (hm : 0 < m) (h : 2 * m < M) (same : ℝ) (h0 : same ≠ 0) :
    widthTwo M m m (bosons G m M (m ^ 2) (m ^ 2)) same
      = 2 / same * (G * M ^ 3 / (16 * √2 * π)) * (√(1 - 4 * (m ^ 2 / M ^ 2)) * (1 - 4 * (m ^ 2 / M ^ 2) + 12 * (m ^ 2 / M ^ 2) ^ 2)) := by
  have hM : 0 < M := by linarith
  have o := off_shell hG hm hm hm (by linarith : m + m < M)
  have l : (1 - m ^ 2 / (M * M) - m ^ 2 / (M * M)) ^ 2 - 4 * m ^ 2 * m ^ 2 / M ^ 4 = 1 - 4 * (m ^ 2 / M ^ 2) := by field_simp; ring
  have l0 : 0 < 1 - 4 * (m ^ 2 / M ^ 2) := by
    have : m ^ 2 / M ^ 2 < 1 / 4 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  rw [div_self (by positivity), mul_one, mul_one, room, l, ite_eq_left l0] at o
  have : widthTwo M m m (bosons G m M (m ^ 2) (m ^ 2)) same = widthTwo M m m (bosons G m M (m ^ 2) (m ^ 2)) 1 / same := by
    rw [widthTwo, widthTwo]; field_simp
  rw [this, o]; field_simp

/-! ### Bosons that need not have their usual mass -/

/-- `angle(s)`: the angle of the Breit–Wigner curve. -/
noncomputable def angle (m g s : ℝ) : ℝ := arctan ((s - m * m) / (m * g))

/-- `over(top, f)`: the sum over the angle from `s = 0` to `s = top`, with `s = m² + mΓ tan θ`. The code does it in pieces, which add up to this. -/
noncomputable def over (m g top : ℝ) (f : ℝ → ℝ) : ℝ := ∫ θ in angle m g 0..angle m g top, f (m * m + m * g * tan θ)

/-- **Even steps in the angle are the Breit–Wigner curve**: `dθ = mΓ ds/((s − m²)² + m²Γ²)`, whatever is summed. -/
theorem breit_wigner {m g top : ℝ} (hg : 0 < m * g) (h0 : 0 ≤ top) (f : ℝ → ℝ) : over m g top f = ∫ s in (0 : ℝ)..top, m * g / ((s - m * m) ^ 2 + (m * g) ^ 2) * f s := by
  have d : ∀ s, HasDerivAt (angle m g) (m * g / ((s - m * m) ^ 2 + (m * g) ^ 2)) s := by
    intro s
    refine (((hasDerivAt_id s).sub_const (m * m)).div_const (m * g)).arctan.congr_deriv ?_
    simp only [id]
    have : 0 < (s - m * m) ^ 2 + (m * g) ^ 2 := by positivity
    have : 1 + ((s - m * m) / (m * g)) ^ 2 = ((s - m * m) ^ 2 + (m * g) ^ 2) / (m * g) ^ 2 := by rw [div_pow, one_add_div (by positivity), add_comm]
    rw [this, one_div_div, mul_one_div]; field_simp
  have mono : StrictMono (angle m g) := strictMono_of_hasDerivAt_pos d fun s => by positivity
  have cont : Continuous (angle m g) := continuous_iff_continuousAt.2 fun s => (d s).continuousAt
  have im : angle m g '' Icc 0 top = Icc (angle m g 0) (angle m g top) := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨mono.monotone hx.1, mono.monotone hx.2⟩
    · exact intermediate_value_Icc h0 cont.continuousOn
  have ch := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc (s := Icc 0 top) (fun s _ => (d s).hasDerivWithinAt) mono.injective.injOn (fun θ => f (m * m + m * g * tan θ))
  rw [im] at ch
  rw [over, intervalIntegral.integral_of_le (mono.monotone h0), intervalIntegral.integral_of_le h0, ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ch]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  have : m * m + m * g * tan (angle m g s) = s := by rw [angle, tan_arctan, mul_div_cancel₀ _ hg.ne']; ring
  simp only [smul_eq_mul]
  rw [this, abs_of_pos (by positivity)]

/-- What `toBosons` adds up, `both` in the code. (Lean's root of what is below 0 is 0, as `sqrt(max(s, 0))`.) -/
noncomputable def both (m g M : ℝ) : ℝ := over m g (M * M) fun s₁ => over m g ((M - √s₁) ^ 2) fun s₂ => room M s₁ s₂

/-- `toBosons`, with `δ` 2 for the W and 1 for the Z. -/
noncomputable def toBosons (δ G m g M : ℝ) : ℝ := δ * G * M ^ 3 * both m g M / (16 * √2 * π ^ 3)

private lemma room_bound {M s₁ s₂ : ℝ} (hM : 0 < M) (a0 : 0 ≤ s₁) (a1 : s₁ ≤ M * M) (b0 : 0 ≤ s₂) (b1 : s₂ ≤ M * M) : |room M s₁ s₂| ≤ 13 := by
  rw [room]
  have ha : 0 ≤ s₁ / (M * M) ∧ s₁ / (M * M) ≤ 1 := ⟨by positivity, by rwa [div_le_one (by positivity)]⟩
  have hb : 0 ≤ s₂ / (M * M) ∧ s₂ / (M * M) ≤ 1 := ⟨by positivity, by rwa [div_le_one (by positivity)]⟩
  have e1 : 4 * s₁ * s₂ / M ^ 4 = 4 * (s₁ / (M * M)) * (s₂ / (M * M)) := by field_simp
  have e2 : 12 * s₁ * s₂ / M ^ 4 = 12 * ((s₁ / (M * M)) * (s₂ / (M * M))) := by field_simp
  rw [e1, e2]
  generalize s₁ / (M * M) = a at *
  generalize s₂ / (M * M) = b at *
  have ab0 := mul_nonneg ha.1 hb.1
  have ab1 : a * b ≤ 1 := by nlinarith [mul_nonneg ha.1 (sub_nonneg.2 hb.2)]
  split_ifs with h
  · have l1 : (1 - a - b) ^ 2 - 4 * a * b ≤ 1 := by nlinarith [mul_nonneg ha.1 (sub_nonneg.2 ha.2), mul_nonneg hb.1 (sub_nonneg.2 hb.2)]
    have r1 : √((1 - a - b) ^ 2 - 4 * a * b) ≤ 1 := sqrt_le_one.2 l1
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sqrt_nonneg ((1 - a - b) ^ 2 - 4 * a * b)]
  · norm_num

/-- What is summed over both angles, 0 where there is no room. -/
private noncomputable def seen (m M g : ℝ) (θ : ℝ × ℝ) : ℝ :=
  if (0 < m * m + m * g * tan θ.1 ∧ m * m + m * g * tan θ.1 ≤ M * M) ∧ 0 < m * m + m * g * tan θ.2 ∧ m * m + m * g * tan θ.2 ≤ (M - √(m * m + m * g * tan θ.1)) ^ 2
  then room M (m * m + m * g * tan θ.1) (m * m + m * g * tan θ.2) else 0

private lemma over_cut {m g top : ℝ} (hg : 0 < m * g) (h0 : 0 ≤ top) (f : ℝ → ℝ) :
    over m g top f = ∫ θ in Ioo (-(π / 2)) (π / 2), if 0 < m * m + m * g * tan θ ∧ m * m + m * g * tan θ ≤ top then f (m * m + m * g * tan θ) else 0 := by
  have le : angle m g 0 ≤ angle m g top := arctan_strictMono.monotone (div_le_div_of_nonneg_right (by linarith) hg.le)
  rw [over, intervalIntegral.integral_of_le le, ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
  congr 1; ext θ
  by_cases hθ : θ ∈ Ioo (-(π / 2)) (π / 2)
  · have iff : θ ∈ Ioc (angle m g 0) (angle m g top) ↔ 0 < m * m + m * g * tan θ ∧ m * m + m * g * tan θ ≤ top := by
      have t := arctan_tan hθ.1 hθ.2
      rw [mem_Ioc, ← t, angle, angle, arctan_strictMono.lt_iff_lt, arctan_strictMono.le_iff_le, t, div_lt_iff₀ hg, le_div_iff₀ hg]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [indicator_of_mem hθ]
    by_cases h : θ ∈ Ioc (angle m g 0) (angle m g top)
    · rw [indicator_of_mem h, ite_eq_left (iff.1 h)]
    · rw [indicator_of_notMem h, ite_eq_right (fun hh => h (iff.2 hh))]
  · rw [indicator_of_notMem hθ, indicator_of_notMem]
    intro h
    exact hθ ⟨(neg_pi_div_two_lt_arctan _).trans h.1, h.2.trans_lt (arctan_lt_pi_div_two _)⟩

private lemma measurable_room (M : ℝ) : Measurable fun q : ℝ × ℝ => room M q.1 q.2 := by
  have l : Measurable fun q : ℝ × ℝ => (1 - q.1 / (M * M) - q.2 / (M * M)) ^ 2 - 4 * q.1 * q.2 / M ^ 4 := by fun_prop
  have k : Measurable fun q : ℝ × ℝ => 12 * q.1 * q.2 / M ^ 4 := by fun_prop
  exact Measurable.ite (measurableSet_lt measurable_const l) (l.sqrt.mul (l.add k)) measurable_const

private lemma measurable_seen (m M g : ℝ) : Measurable (seen m M g) := by
  have t : Measurable tan := by
    rw [show tan = fun x => sin x / cos x from funext tan_eq_sin_div_cos]; fun_prop
  have s : Measurable fun θ : ℝ × ℝ => (m * m + m * g * tan θ.1, m * m + m * g * tan θ.2) := by fun_prop
  have w : Measurable fun q : ℝ × ℝ => (M - √q.1) ^ 2 := by fun_prop
  have S : MeasurableSet {q : ℝ × ℝ | (0 < q.1 ∧ q.1 ≤ M * M) ∧ 0 < q.2 ∧ q.2 ≤ (M - √q.1) ^ 2} := by
    simp only [ofPred_and]
    exact ((measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_fst measurable_const)).inter
      ((measurableSet_lt measurable_const measurable_snd).inter (measurableSet_le measurable_snd w))
  exact (Measurable.ite S (measurable_room M) measurable_const).comp s

private lemma seen_bound {m M : ℝ} (hM : 0 < M) (g : ℝ) (θ : ℝ × ℝ) : ‖seen m M g θ‖ ≤ 13 := by
  rw [seen, norm_eq_abs]
  split_ifs with h
  · obtain ⟨⟨a, b⟩, c, d⟩ := h
    refine room_bound hM a.le b c.le (d.trans ?_)
    have h1 : √(m * m + m * g * tan θ.1) ≤ M := sqrt_le_iff.2 ⟨hM.le, by rw [sq]; exact b⟩
    nlinarith [sqrt_nonneg (m * m + m * g * tan θ.1)]
  · norm_num

private lemma seen_limit {m M : ℝ} (hm : 0 < m) (h : 2 * m < M) (θ : ℝ × ℝ) :
    Tendsto (fun g => seen m M g θ) (𝓝[>] 0) (𝓝 (√(1 - 4 * (m ^ 2 / M ^ 2)) * (1 - 4 * (m ^ 2 / M ^ 2) + 12 * (m ^ 2 / M ^ 2) ^ 2))) := by
  have hM : 0 < M := by linarith
  have c1 : Continuous fun g : ℝ => m * m + m * g * tan θ.1 := by fun_prop
  have c2 : Continuous fun g : ℝ => m * m + m * g * tan θ.2 := by fun_prop
  have c3 : Continuous fun g : ℝ => (M - √(m * m + m * g * tan θ.1)) ^ 2 := by fun_prop
  have cl : Continuous fun g : ℝ => (1 - (m * m + m * g * tan θ.1) / (M * M) - (m * m + m * g * tan θ.2) / (M * M)) ^ 2
      - 4 * (m * m + m * g * tan θ.1) * (m * m + m * g * tan θ.2) / M ^ 4 := by fun_prop
  have cr : Continuous fun g : ℝ => √((1 - (m * m + m * g * tan θ.1) / (M * M) - (m * m + m * g * tan θ.2) / (M * M)) ^ 2
      - 4 * (m * m + m * g * tan θ.1) * (m * m + m * g * tan θ.2) / M ^ 4) * ((1 - (m * m + m * g * tan θ.1) / (M * M) - (m * m + m * g * tan θ.2) / (M * M)) ^ 2
      - 4 * (m * m + m * g * tan θ.1) * (m * m + m * g * tan θ.2) / M ^ 4 + 12 * (m * m + m * g * tan θ.1) * (m * m + m * g * tan θ.2) / M ^ 4) := by fun_prop
  have small : m ^ 2 / M ^ 2 < 1 / 4 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
  have l0 : (1 - m * m / (M * M) - m * m / (M * M)) ^ 2 - 4 * (m * m) * (m * m) / M ^ 4 = 1 - 4 * (m ^ 2 / M ^ 2) := by field_simp; ring
  have e1 : ∀ᶠ g in 𝓝 (0 : ℝ), 0 < m * m + m * g * tan θ.1 := continuousAt_const.eventually_lt c1.continuousAt (by simpa using hm.ne')
  have e2 : ∀ᶠ g in 𝓝 (0 : ℝ), m * m + m * g * tan θ.1 < M * M := c1.continuousAt.eventually_lt continuousAt_const (by simp only [mul_zero, zero_mul, add_zero]; nlinarith)
  have e3 : ∀ᶠ g in 𝓝 (0 : ℝ), 0 < m * m + m * g * tan θ.2 := continuousAt_const.eventually_lt c2.continuousAt (by simpa using hm.ne')
  have e4 : ∀ᶠ g in 𝓝 (0 : ℝ), m * m + m * g * tan θ.2 < (M - √(m * m + m * g * tan θ.1)) ^ 2 := by
    refine c2.continuousAt.eventually_lt c3.continuousAt ?_
    simp only [mul_zero, zero_mul, add_zero]
    rw [sqrt_mul_self hm.le]; nlinarith
  have e5 : ∀ᶠ g in 𝓝 (0 : ℝ), 0 < (1 - (m * m + m * g * tan θ.1) / (M * M) - (m * m + m * g * tan θ.2) / (M * M)) ^ 2
      - 4 * (m * m + m * g * tan θ.1) * (m * m + m * g * tan θ.2) / M ^ 4 := by
    refine continuousAt_const.eventually_lt cl.continuousAt ?_
    simp only [mul_zero, zero_mul, add_zero]
    rw [l0]; linarith
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  have lim := cr.tendsto 0
  simp only [mul_zero, zero_mul, add_zero] at lim
  rw [l0] at lim
  have e : 1 - 4 * (m ^ 2 / M ^ 2) + 12 * (m * m) * (m * m) / M ^ 4 = 1 - 4 * (m ^ 2 / M ^ 2) + 12 * (m ^ 2 / M ^ 2) ^ 2 := by field_simp
  rw [e] at lim
  refine lim.congr' ?_
  filter_upwards [e1, e2, e3, e4, e5] with g h1 h2 h3 h4 h5
  rw [seen, ite_eq_left ⟨⟨h1, h2.le⟩, h3, h4.le⟩, room, ite_eq_left h5]

/-- **A narrow boson**: as its width goes to 0, the sum over both angles tends to `π²` times the value on shell, so `toBosons` to the rate into two real bosons. -/
theorem narrow {m M : ℝ} (hm : 0 < m) (h : 2 * m < M) (δ G : ℝ) :
    Tendsto (fun g => toBosons δ G m g M) (𝓝[>] 0) (𝓝 (δ * (G * M ^ 3 / (16 * √2 * π)) * (√(1 - 4 * (m ^ 2 / M ^ 2)) * (1 - 4 * (m ^ 2 / M ^ 2) + 12 * (m ^ 2 / M ^ 2) ^ 2)))) := by
  have hM : 0 < M := by linarith
  let I : Set ℝ := Ioo (-(π / 2)) (π / 2)
  have vI : volume.real I = π := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [pi_pos])]; ring
  have fin : IsFiniteMeasure (volume.restrict I) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let L := √(1 - 4 * (m ^ 2 / M ^ 2)) * (1 - 4 * (m ^ 2 / M ^ 2) + 12 * (m ^ 2 / M ^ 2) ^ 2)
  have inner : ∀ θ₁, Tendsto (fun g => ∫ θ₂ in I, seen m M g (θ₁, θ₂)) (𝓝[>] 0) (𝓝 (π * L)) := by
    intro θ₁
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict I) (l := 𝓝[>] (0 : ℝ)) (F := fun g θ₂ => seen m M g (θ₁, θ₂)) (f := fun _ => L) (fun _ => 13)
      (Eventually.of_forall fun g => ((measurable_seen m M g).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun g => Eventually.of_forall fun θ₂ => seen_bound hM g _) (integrable_const _) (Eventually.of_forall fun θ₂ => seen_limit hm h _)
    rwa [setIntegral_const, vI, smul_eq_mul] at this
  have outer : Tendsto (fun g => ∫ θ₁ in I, ∫ θ₂ in I, seen m M g (θ₁, θ₂)) (𝓝[>] 0) (𝓝 (π * (π * L))) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict I) (l := 𝓝[>] (0 : ℝ)) (F := fun g θ₁ => ∫ θ₂ in I, seen m M g (θ₁, θ₂)) (f := fun _ => π * L)
      (fun _ => 13 * π) (Eventually.of_forall fun g => ((measurable_seen m M g).stronglyMeasurable.integral_prod_right').aestronglyMeasurable)
      (Eventually.of_forall fun g => Eventually.of_forall fun θ₁ => by
        have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := I) (f := fun θ₂ => seen m M g (θ₁, θ₂)) (C := 13) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
          (fun θ₂ _ => seen_bound hM g _)
        rwa [vI] at this) (integrable_const _) (Eventually.of_forall fun θ₁ => inner θ₁)
    rwa [setIntegral_const, vI, smul_eq_mul] at this
  have same : ∀ g ∈ Ioi (0 : ℝ), both m g M = ∫ θ₁ in I, ∫ θ₂ in I, seen m M g (θ₁, θ₂) := by
    intro g hg
    have hg : 0 < m * g := mul_pos hm hg
    rw [both, over_cut hg (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ₁ _ => ?_
    simp only [seen]
    split_ifs with c
    · rw [over_cut hg (sq_nonneg _)]
      simp only [c, true_and, and_self]
      rfl
    · simp only [c, false_and, ite_false, integral_zero]
  have lim := (outer.congr' (by filter_upwards [self_mem_nhdsWithin] with g hg using (same g hg).symm)).const_mul (δ * G * M ^ 3 / (16 * √2 * π ^ 3))
  have e : δ * G * M ^ 3 / (16 * √2 * π ^ 3) * (π * (π * L)) = δ * (G * M ^ 3 / (16 * √2 * π)) * L := by field_simp
  rw [e] at lim
  refine lim.congr fun g => ?_
  rw [toBosons]; ring

end QMKitChecks.HiggsDecays
