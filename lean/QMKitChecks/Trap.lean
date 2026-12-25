/-
A trapped Bose gas that condenses, as in QMKit's `condensate`: its critical temperature, its condensed part, its growth in flight and its pictures.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import QMKitChecks.FiniteWell
import QMKitChecks.Polylog

/-!
# `Trap` of `condensate.py`

The trap has the frequencies `ωa` along its axis and `ωr` across it.

* `critical` : at `kTc` the thermal cloud can hold all the atoms and no more, `(kTc/ħω)³ ζ(3) = N`.
* `chemical_holds` : with the chemical potential of the code, the Thomas–Fermi density adds up to the condensed atoms.
* `fraction_root`, `fraction_halves` : the equation for the condensed part has one root between 0 and `1 − t³`, and the halving comes to it.
* `fugacity_root`, `fugacity_halves` : the same for the fugacity above the critical temperature.
* `free_growth` : without interaction the two scales `√(1 + ω²t²)` solve the equation of their growth, `b″ = ω²/b³`.
* `step_kutta` : with it, the four stages of the loop are one step of the classical method of Runge and Kutta.
* `step_line` : where the pull is linear in the scale, a step has the first five terms of the exact solution, so its error is of fifth order in `h`.
* `growth_energy` : along the exact solution of Castin and Dum's equations an energy stays the same.
* `thermal_adds`, `core_adds`, `core_free_adds` : the three pictures of `column` add up to the atoms they stand for, over the whole plane.
* `core_depth` : the power 3/2 in the picture is what a line of sight through the parabola gives.

What is left out: how far the loop's scales are from the exact ones with interaction, and that the thermal picture is the sum of Bose's distribution along the line
of sight. That the condensed part follows `f + k f^{2/5} = 1 − t³` is a model, here as in the code.
-/

namespace QMKitChecks.Trap

open Real Finset Filter Topology MeasureTheory Polylog

/-! ### Numbers of the trap -/

/-- `omega`, the mean frequency. -/
noncomputable def omega (ωa ωr : ℝ) : ℝ := (ωa * ωr * ωr) ^ (1 / 3 : ℝ)

/-- `length`. -/
noncomputable def length (ωa ωr m hbar : ℝ) : ℝ := √(hbar / (m * omega ωa ωr))

/-- `kTc`. -/
noncomputable def kTc (N ωa ωr hbar : ℝ) : ℝ := hbar * omega ωa ωr * (N / li 3 1) ^ (1 / 3 : ℝ)

/-- `chemical`. -/
noncomputable def chemical (N ωa ωr a m hbar share : ℝ) : ℝ := 0.5 * hbar * omega ωa ωr * (15 * share * N * a / length ωa ωr m hbar) ^ (0.4 : ℝ)

lemma third {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  rw [← rpow_natCast, ← rpow_mul hx]; norm_num

lemma omega_pos {ωa ωr : ℝ} (ha : 0 < ωa) (hr : 0 < ωr) : 0 < omega ωa ωr := rpow_pos_of_pos (by positivity) _

lemma li_pos {s : ℕ} (hs : 2 ≤ s) {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) : 0 < li s z := by
  have h := li_mono hs le_rfl h0 h1
  rwa [show li s 0 = 0 by simp [li]] at h

/-- **At the critical temperature the thermal cloud is full with all the atoms in it.** -/
theorem critical {N ωa ωr hbar : ℝ} (hN : 0 < N) (ha : 0 < ωa) (hr : 0 < ωr) (hh : 0 < hbar) : (kTc N ωa ωr hbar) ^ 3 / (hbar ^ 3 * (ωa * ωr ^ 2)) * li 3 1 = N := by
  have h3 := li_pos (s := 3) (by norm_num) one_pos le_rfl
  rw [kTc, mul_pow, mul_pow, third (by positivity), omega, third (by positivity)]
  field_simp

/-- **The Thomas–Fermi density holds the condensed atoms.** Its top is `μ/g` with `g = 4πħ²a/m`, its radii are `√(2μ/m)/ω`, and `8π/15` is the volume of `1 − r²` in
the unit ball. -/
theorem chemical_holds {N ωa ωr a m hbar share : ℝ} (hN : 0 < N) (ha : 0 < ωa) (hr : 0 < ωr) (hh : 0 < hbar) (hm : 0 < m) (hs : 0 < share) (h0 : 0 < a) :
    (∫ r in (0 : ℝ)..1, 4 * π * r ^ 2 * (1 - r ^ 2)) * (chemical N ωa ωr a m hbar share / (4 * π * hbar ^ 2 * a / m))
      * (√(2 * chemical N ωa ωr a m hbar share / m) / ωa * (√(2 * chemical N ωa ωr a m hbar share / m) / ωr) ^ 2) = share * N := by
  have hball : ∫ r in (0 : ℝ)..1, 4 * π * r ^ 2 * (1 - r ^ 2) = 8 * π / 15 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => 4 * π * (r ^ 3 / 3 - r ^ 5 / 5)) (fun r _ => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · norm_num; ring
    · refine ((((hasDerivAt_pow 3 r).div_const 3).fun_sub ((hasDerivAt_pow 5 r).div_const 5)).const_mul (4 * π)).congr_deriv ?_
      norm_num; ring
  have hw := omega_pos ha hr
  have hL : 0 < length ωa ωr m hbar := sqrt_pos.2 (by positivity)
  have hL2 : length ωa ωr m hbar ^ 2 = hbar / (m * omega ωa ωr) := sq_sqrt (by positivity)
  set L := length ωa ωr m hbar with hLd
  set X := 15 * share * N * a / L with hX
  have hX0 : 0 < X := by positivity
  set w := omega ωa ωr with hwd
  have hw3 : w ^ 3 = ωa * ωr * ωr := third (by positivity)
  -- the square root of the chemical potential
  set c := X ^ (1 / 5 : ℝ) with hc
  have hc0 : 0 < c := rpow_pos_of_pos hX0 _
  have hc5 : c ^ 5 = X := by rw [hc, ← rpow_natCast, ← rpow_mul hX0.le]; norm_num
  have hmu : chemical N ωa ωr a m hbar share = hbar * w * c ^ 2 / 2 := by
    rw [chemical, ← hLd, ← hX, ← hwd, hc, ← rpow_natCast, ← rpow_mul hX0.le]; norm_num; ring
  have hroot : √(2 * chemical N ωa ωr a m hbar share / m) = L * w * c := by
    rw [sqrt_eq_iff_mul_self_eq (by rw [hmu]; positivity) (by positivity), hmu, show L * w * c * (L * w * c) = L ^ 2 * w ^ 2 * c ^ 2 by ring, hL2]
    field_simp
  rw [hball, hroot, hmu]
  have e : hbar = L ^ 2 * (m * w) := by
    rw [hL2, div_mul_cancel₀ _ (by positivity)]
  have hfin : c ^ 5 * L = 15 * share * N * a := by rw [hc5, hX]; field_simp
  calc 8 * π / 15 * (hbar * w * c ^ 2 / 2 / (4 * π * hbar ^ 2 * a / m)) * (L * w * c / ωa * (L * w * c / ωr) ^ 2)
      = w ^ 3 / (ωa * ωr * ωr) * (c ^ 5 * L) * (L ^ 2 * (m * w)) / (15 * a * hbar) := by field_simp; ring
    _ = share * N := by rw [← e, hw3, hfin]; field_simp

/-! ### The condensed part -/

/-- The function that `fraction` halves, with `k = ζ(2)/ζ(3) η t²`. -/
noncomputable def lacking (k t f : ℝ) : ℝ := f + k * f ^ (0.4 : ℝ) - (1 - t ^ 3)

lemma lacking_mono {k : ℝ} (hk : 0 < k) (t : ℝ) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) : lacking k t x < lacking k t y := by
  have := rpow_lt_rpow hx h (by norm_num : (0 : ℝ) < 0.4)
  unfold lacking; nlinarith

/-- **Below the critical temperature there is one condensed part that fits**, between 0 and the part without interaction. -/
theorem fraction_root {k t : ℝ} (hk : 0 < k) (h0 : 0 < t) (h1 : t < 1) : ∃ f, 0 < f ∧ f < 1 - t ^ 3 ∧ lacking k t f = 0 ∧ ∀ y,
    0 ≤ y → lacking k t y = 0 → y = f := by
  have ht : 0 < 1 - t ^ 3 := by have := pow_lt_one₀ h0.le h1 (n := 3) (by norm_num); linarith
  have hc : ContinuousOn (lacking k t) (Set.Icc 0 (1 - t ^ 3)) := by
    unfold lacking
    exact ((continuous_id.add (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by norm_num)))).sub continuous_const).continuousOn
  have hlo : lacking k t 0 < 0 := by unfold lacking; rw [zero_rpow (by norm_num)]; linarith
  have hhi : 0 < lacking k t (1 - t ^ 3) := by have := rpow_pos_of_pos ht 0.4; unfold lacking; nlinarith [mul_pos hk this]
  obtain ⟨f, hf, hz⟩ := intermediate_value_Ioo ht.le hc ⟨hlo, hhi⟩
  refine ⟨f, hf.1, hf.2, hz, fun y hy h => ?_⟩
  rcases lt_trichotomy y f with h2 | h2 | h2
  · have := lacking_mono hk t hy h2; linarith
  · exact h2
  · have := lacking_mono hk t hf.1.le h2; linarith

/-- **The halving in `fraction` comes to it**, by a factor of two each time. -/
theorem fraction_halves {k t f : ℝ} (hk : 0 < k) (h1 : 0 < f) (h2 : f < 1 - t ^ 3) (hf : lacking k t f = 0) (n : ℕ) :
    |FiniteWell.bisect (lacking k t) 0 (1 - t ^ 3) n - f| ≤ (1 - t ^ 3 - 0) / 2 ^ (n + 1) := by
  refine FiniteWell.halving h1 h2 (fun y h3 h4 => ?_) (fun y h3 _ => ?_) n
  · rw [← hf]; exact lacking_mono hk t h3.le h4
  · rcases h3.eq_or_lt with h | h
    · rw [← h, hf]
    · rw [← hf]; exact (lacking_mono hk t h1.le h).le

/-! ### The fugacity -/

/-- The function that `fugacity` halves. -/
noncomputable def spare (t z : ℝ) : ℝ := li 3 z - li 3 1 / t ^ 3

/-- **Above the critical temperature there is one fugacity that fits**, below 1. -/
theorem fugacity_root {t : ℝ} (h1 : 1 < t) : ∃ z, 0 < z ∧ z < 1 ∧ spare t z = 0 ∧ ∀ y, 0 ≤ y → y ≤ 1 → spare t y = 0 → y = z := by
  have h3 := li_pos (s := 3) (by norm_num) one_pos le_rfl
  have ht : 1 < t ^ 3 := one_lt_pow₀ h1 (by norm_num)
  have hc : ContinuousOn (spare t) (Set.Icc 0 1) := (li_cont (by norm_num)).sub continuousOn_const
  have hlo : spare t 0 < 0 := by
    unfold spare; rw [show li 3 0 = 0 by simp [li]]
    have : 0 < li 3 1 / t ^ 3 := by positivity
    linarith
  have hhi : 0 < spare t 1 := by have := div_lt_self h3 ht; unfold spare; linarith
  obtain ⟨z, hz, h0⟩ := intermediate_value_Ioo zero_le_one hc ⟨hlo, hhi⟩
  refine ⟨z, hz.1, hz.2, h0, fun y hy hy1 h => ?_⟩
  have h : li 3 y = li 3 z := by unfold spare at h h0; linarith
  rcases lt_trichotomy y z with h2 | h2 | h2
  · have := li_mono (s := 3) (by norm_num) hy h2 hz.2.le; linarith
  · exact h2
  · have := li_mono (s := 3) (by norm_num) hz.1.le h2 hy1; linarith

/-- **The halving in `fugacity` comes to it.** The code has its own `_li` in place of `Li₃`, which `li_three_near` and `loop_error` hold to `2·10⁻¹⁵`. -/
theorem fugacity_halves {t z : ℝ} (h1 : 0 < z) (h2 : z < 1) (hz : spare t z = 0) (n : ℕ) : |FiniteWell.bisect (spare t) 0 1 n - z| ≤ (1 - 0) / 2 ^ (n + 1) := by
  refine FiniteWell.halving h1 h2 (fun y h3 h4 => ?_) (fun y h3 h4 => ?_) n
  · have := li_mono (s := 3) (by norm_num) h3.le h4 h2.le
    unfold spare at hz ⊢; linarith
  · rcases h3.eq_or_lt with h | h
    · rw [← h, hz]
    · have := li_mono (s := 3) (by norm_num) h1.le h h4.le
      unfold spare at hz ⊢; linarith

/-! ### Growth in flight -/

/-- **Without interaction each scale grows on its own as `√(1 + ω²t²)`.** This is `b″ = ω²/b³`, with `b = 1` and `b′ = 0` at the start. -/
theorem free_growth (ω t : ℝ) : HasDerivAt (fun t => √(1 + (ω * t) ^ 2)) (ω ^ 2 * t / √(1 + (ω * t) ^ 2)) t
    ∧ HasDerivAt (fun t => ω ^ 2 * t / √(1 + (ω * t) ^ 2)) (ω ^ 2 / √(1 + (ω * t) ^ 2) ^ 3) t ∧ √(1 + (ω * 0) ^ 2) = 1 ∧ ω ^ 2 * 0 / √(1 + (ω * 0) ^ 2) = 0 := by
  have hp : 0 < 1 + (ω * t) ^ 2 := by positivity
  have hs : 0 < √(1 + (ω * t) ^ 2) := sqrt_pos.2 hp
  have hs2 : √(1 + (ω * t) ^ 2) ^ 2 = 1 + (ω * t) ^ 2 := sq_sqrt hp.le
  have h1 : HasDerivAt (fun t => √(1 + (ω * t) ^ 2)) (ω ^ 2 * t / √(1 + (ω * t) ^ 2)) t := by
    refine (((((hasDerivAt_id t).const_mul ω).fun_pow 2).const_add 1).sqrt hp.ne').congr_deriv ?_
    simp only [id]; norm_num; field_simp
  refine ⟨h1, ?_, by simp, by simp⟩
  refine (((hasDerivAt_id t).const_mul (ω ^ 2)).fun_div h1 hs.ne').congr_deriv ?_
  simp only [id]
  generalize √(1 + (ω * t) ^ 2) = s at *
  field_simp
  rw [hs2]; ring

/-- `pull`: the two second derivatives, for the scales `p` along the axis and `q` across it. -/
noncomputable def pull (ωa ωr : ℝ) (b : ℝ × ℝ) : ℝ × ℝ := (ωa * ωa / (b.1 * (b.1 * b.2 * b.2)), ωr * ωr / (b.2 * (b.1 * b.2 * b.2)))

/-- One turn of the loop, for any pull: the scales `b` and how fast they grow. -/
noncomputable def step {V : Type*} [AddCommGroup V] [Module ℝ V] (F : V → V) (h : ℝ) (s : V × V) : V × V :=
  let a1 := F s.1
  let a2 := F (s.1 + (h / 2) • s.2)
  let a3 := F (s.1 + (h / 2) • s.2 + (h * h / 4) • a1)
  let a4 := F (s.1 + h • s.2 + (h * h / 2) • a2)
  (s.1 + h • s.2 + (h * h / 6) • (a1 + a2 + a3), s.2 + (h / 6) • (a1 + (2 : ℝ) • a2 + (2 : ℝ) • a3 + a4))

/-- The classical method for `y′ = G(y)`. -/
noncomputable def kutta {W : Type*} [AddCommGroup W] [Module ℝ W] (G : W → W) (h : ℝ) (y : W) : W :=
  let k1 := G y
  let k2 := G (y + (h / 2) • k1)
  let k3 := G (y + (h / 2) • k2)
  let k4 := G (y + h • k3)
  y + (h / 6) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4)

/-- **The loop is the classical method of Runge and Kutta**, for the scales and their speeds together, with the stages of the speeds put in. -/
theorem step_kutta {V : Type*} [AddCommGroup V] [Module ℝ V] (F : V → V) (h : ℝ) (s : V × V) : step F h s = kutta (fun y => (y.2, F y.1)) h s := by
  obtain ⟨b, u⟩ := s
  have e3 : b + (h / 2) • (u + (h / 2) • F b) = b + (h / 2) • u + (h * h / 4) • F b := by module
  have e4 : b + h • (u + (h / 2) • F (b + (h / 2) • u)) = b + h • u + (h * h / 2) • F (b + (h / 2) • u) := by module
  simp only [step, kutta, Prod.smul_mk, Prod.mk_add_mk, e3, e4]
  refine Prod.ext ?_ ?_
  · simp only; module
  · simp only

/-- **For a linear pull a step has the first five terms of the exact solution.** With `b″ = c b` those are the terms of `cosh` and `sinh`, for `c` of either sign. -/
theorem step_line (c h b u : ℝ) : step (fun b => c * b) h (b, u)
    = (b * (1 + c * h ^ 2 / 2 + (c * h ^ 2) ^ 2 / 24) + u * h * (1 + c * h ^ 2 / 6),
        u * (1 + c * h ^ 2 / 2 + (c * h ^ 2) ^ 2 / 24) + b * c * h * (1 + c * h ^ 2 / 6)) := by
  simp only [step, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · simp only; ring
  · simp only; ring

/-- **The energy of the growing cloud.** What the interaction gives up, `1/(p q²)`, goes into the speeds. -/
theorem growth_energy {ωa ωr : ℝ} (ha : 0 < ωa) (hr : 0 < ωr) {p q u v : ℝ → ℝ} (hp : ∀ t, 0 < p t) (hq : ∀ t, 0 < q t)
    (h1 : ∀ t, HasDerivAt p (u t) t) (h2 : ∀ t, HasDerivAt q (v t) t) (h3 : ∀ t, HasDerivAt u (pull ωa ωr (p t, q t)).1 t) (h4 : ∀ t, HasDerivAt v (pull ωa ωr (p t,
        q t)).2 t)
    (t : ℝ) : u t ^ 2 / (2 * ωa ^ 2) + v t ^ 2 / ωr ^ 2 + 1 / (p t * q t ^ 2) = u 0 ^ 2 / (2 * ωa ^ 2) + v 0 ^ 2 / ωr ^ 2 + 1 / (p 0 * q 0 ^ 2) := by
  have hd : ∀ t, HasDerivAt (fun t => u t ^ 2 / (2 * ωa ^ 2) + v t ^ 2 / ωr ^ 2 + 1 / (p t * q t ^ 2)) 0 t := fun t => by
    have a := hp t; have b := hq t
    have d := ((((h3 t).fun_pow 2).div_const (2 * ωa ^ 2)).fun_add (((h4 t).fun_pow 2).div_const (ωr ^ 2))).fun_add
      ((hasDerivAt_const t (1 : ℝ)).fun_div ((h1 t).fun_mul ((h2 t).fun_pow 2)) (by positivity))
    refine d.congr_deriv ?_
    simp only [pull]; norm_num; field_simp; ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

/-! ### Pictures -/

/-- A round Gaussian over the plane. -/
lemma gauss_plane {k sa sr : ℝ} (hk : 0 < k) (ha : 0 < sa) (hr : 0 < sr) :
    Integrable (fun p : ℝ × ℝ => exp (-(k * (((p.1 / sa) ^ 2 + (p.2 / sr) ^ 2) / 2)))) ∧ ∫ p : ℝ × ℝ,
        exp (-(k * (((p.1 / sa) ^ 2 + (p.2 / sr) ^ 2) / 2))) = 2 * π * sa * sr / k := by
  have e : (fun p : ℝ × ℝ => exp (-(k * (((p.1 / sa) ^ 2 + (p.2 / sr) ^ 2) / 2)))) = fun p => exp (-(k / (2 * sa ^ 2)) * p.1 ^ 2) * exp (-(k / (2 * sr ^ 2)) * p.2 ^ 2) := by
    funext p; rw [← exp_add]; congr 1; field_simp; ring
  rw [e, Measure.volume_eq_prod]
  refine ⟨(integrable_exp_neg_mul_sq (by positivity)).mul_prod (integrable_exp_neg_mul_sq (by positivity)), ?_⟩
  rw [integral_prod_mul (fun x => exp (-(k / (2 * sa ^ 2)) * x ^ 2)) (fun y => exp (-(k / (2 * sr ^ 2)) * y ^ 2)), integral_gaussian, integral_gaussian,
      ← sqrt_mul (by positivity)]
  rw [show π / (k / (2 * sa ^ 2)) * (π / (k / (2 * sr ^ 2))) = (2 * π * sa * sr / k) ^ 2 by field_simp]
  exact sqrt_sq (by positivity)

/-- `thermal`, the picture of the atoms that are not condensed. -/
noncomputable def thermal (N share z sa sr : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - share) * N / (2 * π * sa * sr * li 3 z) * li 2 (z * exp (-((p.1 / sa) ^ 2 + (p.2 / sr) ^ 2) / 2))

/-- **The thermal picture adds up to the atoms that are not condensed.** -/
theorem thermal_adds {N share z sa sr : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) (ha : 0 < sa) (hr : 0 < sr) : ∫ p, thermal N share z sa sr p = (1 - share) * N := by
  have hz : |z| ≤ 1 := by rwa [abs_of_pos h0]
  have hS := summable_li (s := 3) (by norm_num) hz
  let F : ℕ → ℝ × ℝ → ℝ := fun k p => z ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * exp (-(((k : ℝ) + 1) * (((p.1 / sa) ^ 2 + (p.2 / sr) ^ 2) / 2)))
  have hF : ∀ k, Integrable (F k) ∧ ∫ p, F k p = 2 * π * sa * sr * (z ^ (k + 1) / ((k : ℝ) + 1) ^ 3) := fun k => by
    obtain ⟨g1, g2⟩ := gauss_plane (k := (k : ℝ) + 1) (by positivity) ha hr
    refine ⟨g1.const_mul _, ?_⟩
    simp only [F]
    rw [integral_const_mul, g2]; field_simp
  have hn : ∀ k, ∫ p, ‖F k p‖ = 2 * π * sa * sr * (z ^ (k + 1) / ((k : ℝ) + 1) ^ 3) := fun k => by
    rw [← (hF k).2]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    exact Real.norm_of_nonneg (by simp only [F]; positivity)
  have hsum := hasSum_integral_of_summable_integral_norm (fun k => (hF k).1) (by simp_rw [hn]; exact hS.mul_left _)
  have hli : ∀ p : ℝ × ℝ, li 2 (z * exp (-((p.1 / sa) ^ 2 + (p.2 / sr) ^ 2) / 2)) = ∑' k, F k p := fun p => by
    refine tsum_congr fun k => ?_
    simp only [F]
    rw [mul_pow, ← exp_nat_mul, mul_div_right_comm]
    congr 2; push_cast; ring
  have h3 := li_pos (s := 3) (by norm_num) h0 h1
  simp only [thermal]
  rw [integral_const_mul]
  simp_rw [hli]
  rw [← hsum.tsum_eq]
  simp_rw [(hF _).2]
  rw [tsum_mul_left, ← li]
  field_simp

/-- `core` without interaction: the ground state of the trap. -/
theorem core_free_adds {N share ra rr : ℝ} (ha : 0 < ra) (hr : 0 < rr) : ∫ p : ℝ × ℝ,
    share * N / (2 * π * ra * rr) * exp (-((p.1 / ra) ^ 2 + (p.2 / rr) ^ 2) / 2) = share * N := by
  have := (gauss_plane one_pos ha hr).2
  rw [integral_const_mul]
  simp only [one_mul, ← neg_div] at this
  rw [this]; field_simp

/-- **A line of sight through the parabola gives the power 3/2**, with `s = 1 − r²` for the place in the picture. -/
theorem core_depth {s : ℝ} (hs : 0 ≤ s) : ∫ z in -√s..√s, (s - z ^ 2) = 4 / 3 * s ^ (1.5 : ℝ) := by
  have e : s ^ (1.5 : ℝ) = √s ^ 3 := by rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hs]; norm_num
  have h2 := sq_sqrt hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z => s * z - z ^ 3 / 3) (fun z _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _), e]
  · generalize √s = c at *; rw [← h2]; ring
  · refine (((hasDerivAt_id z).const_mul s).fun_sub ((hasDerivAt_pow 3 z).div_const 3)).congr_deriv ?_
    norm_num

/-- `core` with interaction. -/
noncomputable def core (N share ra rr : ℝ) (p : ℝ × ℝ) : ℝ := 5 * share * N / (2 * π * ra * rr) * max (1 - ((p.1 / ra) ^ 2 + (p.2 / rr) ^ 2)) 0 ^ (1.5 : ℝ)

private lemma dome_cont : Continuous fun s : ℝ => max (1 - s) 0 ^ (1.5 : ℝ) := by
  have : Continuous fun s : ℝ => max (1 - s) 0 := by fun_prop
  exact this.rpow_const fun _ => Or.inr (by norm_num)

/-- The dome over the unit disc. -/
private lemma dome_plane : Integrable (fun p : ℝ × ℝ => max (1 - (p.1 ^ 2 + p.2 ^ 2)) 0 ^ (1.5 : ℝ)) ∧ ∫ p : ℝ × ℝ,
    max (1 - (p.1 ^ 2 + p.2 ^ 2)) 0 ^ (1.5 : ℝ) = 2 * π / 5 := by
  have hcont : Continuous (fun p : ℝ × ℝ => max (1 - (p.1 ^ 2 + p.2 ^ 2)) 0 ^ (1.5 : ℝ))
      := dome_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
  constructor
  · refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)) fun p hp => ?_)
    have : 1 ≤ p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hc
      rw [not_le] at hc
      exact hp ⟨⟨by nlinarith [sq_nonneg p.2], by nlinarith [sq_nonneg p.2]⟩, ⟨by nlinarith [sq_nonneg p.1], by nlinarith [sq_nonneg p.1]⟩⟩
    rw [max_eq_right (by linarith), zero_rpow (by norm_num)]
  · rw [← integral_comp_polarCoord_symm, polarCoord_target]
    have e : ∀ p : ℝ × ℝ, p.1 • max (1 - ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) 0 ^ (1.5 : ℝ) = (p.1 * max (1 - p.1 ^ 2) 0 ^ (1.5 : ℝ)) * 1 := fun p => by
      rw [polarCoord_symm_apply]; simp only
      rw [show (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 * (sin p.2 ^ 2 + cos p.2 ^ 2) by ring, sin_sq_add_cos_sq, mul_one, mul_one, smul_eq_mul]
    simp_rw [e]
    rw [Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ => r * max (1 - r ^ 2) 0 ^ (1.5 : ℝ)) (fun _ => (1 : ℝ))]
    have h1 : ∫ r in Set.Ioi (0 : ℝ), r * max (1 - r ^ 2) 0 ^ (1.5 : ℝ) = 1 / 5 := by
      have hsub : ∫ r in Set.Ioi (0 : ℝ), r * max (1 - r ^ 2) 0 ^ (1.5 : ℝ) = ∫ r in Set.Ioc (0 : ℝ) 1, r * max (1 - r ^ 2) 0 ^ (1.5 : ℝ) := by
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := fun r : ℝ => r * max (1 - r ^ 2) 0 ^ (1.5 : ℝ)) (s := Set.Ioc (0 : ℝ) 1)
            (t := Set.Ioi 0) measurableSet_Ioi
          (fun r hr => hr.1) fun r hr => ?_
        have h0 : 0 < r := hr.1
        have : 1 < r := by by_contra hc; exact hr.2 ⟨h0, not_lt.1 hc⟩
        rw [max_eq_right (by nlinarith), zero_rpow (by norm_num), mul_zero]
      rw [hsub, ← intervalIntegral.integral_of_le zero_le_one]
      have hc : Continuous fun r : ℝ => r * max (1 - r ^ 2) 0 ^ (1.5 : ℝ) := continuous_id.mul (dome_cont.comp (by fun_prop : Continuous fun r : ℝ => r ^ 2))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun r => -(1 / 5) * (1 - r ^ 2) ^ (2.5 : ℝ)) zero_le_one ?_ (fun r hr => ?_)
          (hc.intervalIntegrable _ _)]
      · norm_num
      · have : Continuous fun r : ℝ => (1 - r ^ 2) ^ (2.5 : ℝ) := (by fun_prop : Continuous fun r : ℝ => 1 - r ^ 2).rpow_const fun _ => Or.inr (by norm_num)
        exact (continuous_const.mul this).continuousOn
      · have hp : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
        rw [max_eq_left hp.le]
        refine ((((hasDerivAt_pow 2 r).const_sub 1).rpow_const (p := 2.5) (Or.inl hp.ne')).const_mul (-(1 / 5))).congr_deriv ?_
        rw [show (2.5 : ℝ) - 1 = 1.5 by norm_num]; norm_num; ring
    rw [h1]
    have h2 : ∫ _ in Set.Ioo (-π) π, (1 : ℝ) = 2 * π := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [pi_pos])]; simp; ring
    rw [h2]; ring

/-- **The picture of the condensate adds up to the condensed atoms.** The sum goes first over the direction across and then over the one along the axis. -/
theorem core_adds {N share ra rr : ℝ} (ha : 0 < ra) (hr : 0 < rr) : ∫ x, ∫ y, core N share ra rr (x, y) = share * N := by
  obtain ⟨hi, hp⟩ := dome_plane
  have h1 : ∀ x : ℝ, ∫ y, core N share ra rr (x, y) = 5 * share * N / (2 * π * ra) * ∫ y, max (1 - ((x / ra) ^ 2 + y ^ 2)) 0 ^ (1.5 : ℝ) := fun x => by
    simp only [core]
    rw [integral_const_mul, Measure.integral_comp_div (fun y => max (1 - ((x / ra) ^ 2 + y ^ 2)) 0 ^ (1.5 : ℝ)) rr, abs_of_pos hr, smul_eq_mul]
    field_simp
  simp_rw [h1]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => ∫ y, max (1 - (x ^ 2 + y ^ 2)) 0 ^ (1.5 : ℝ)) ra, abs_of_pos ha, smul_eq_mul]
  rw [Measure.volume_eq_prod] at hi hp
  rw [integral_prod _ hi] at hp
  simp only at hp
  rw [hp]; field_simp

end QMKitChecks.Trap
