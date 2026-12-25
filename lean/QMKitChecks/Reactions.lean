/-
Cross sections and widths from amplitudes: `collide`, `angular`, `crossSection`, `peaked` and `width` of `demos/parts/feynman.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import QMKitChecks.Minkowski
import QMKitChecks.ThreeBody

/-!
# From `|ℳ|²` to cross sections and widths

* `collide_shell`, `collide_adds`, `mandelstam` : the four momenta of `collide` are on shell, what goes in comes out, `s = E²` and `s + t + u = Σm²`.
* `flux` : `√((p₁·p₂)² − a²b²) = p E`, and that is `E₁E₂|v₁ − v₂|`.
* `cross_section` : **`|ℳ|²/(4pE)` over the phase space of two is `angular` over all directions**, `dσ/dΩ = |ℳ|² q/(64π² E² p)`.
* `pole_t`, `pole_u`, `peaked_eq` : `m² − t = 2pq (pole − cos θ)`, what `pole` and `peaked` go by.
* `steps`, `steps_flat` : the steps in artanh(cos θ/c₀) leave the integral as it is, and turn a rise like `1/(c₀² − cos²θ)` into a constant.
* `alike_eq`, `half_sphere` : `alike` is `n!` for `n` of a kind, and why two alike are counted half.
* `width_two`, `width_three`, `usual` : **`1/(2M)` times the phase space of two and of three gives both formulas of `width`**, and the second is `|ℳ|² ds₁₂ ds₂₃/(256π³M³)`.
* `muon` : with Fermi's `|ℳ|²` they give the muon `G²M⁵/(192π³)`.

What `|ℳ|²` is, is not a matter of this file. The sums over 16 points that stand for the integrals are in `Quadrature.lean`.
-/

namespace QMKitChecks.Reactions

open MeasureTheory Real Set
open QMKitChecks.Kinematics QMKitChecks.ThreeBody
open scoped ENNReal

/-! ### Two in, two out -/

/-- A real four-vector. -/
abbrev Four := Fin 4 → ℝ

/-- The product of two of them, `Minkowski.dot` for real ones. -/
def rdot (v w : Four) : ℝ := v 0 * w 0 - v 1 * w 1 - v 2 * w 2 - v 3 * w 3

theorem rdot_cast (v w : Four) : ((rdot v w : ℝ) : ℂ) = Minkowski.dot (fun μ => v μ) (fun μ => w μ) := by
  simp [rdot, Minkowski.dot]

/-- `collide(reaction, E, θ)`: the four momenta, two in along z and two out at the angle `θ`, for the masses `a b → c d`. -/
noncomputable def collide (a b c d E θ : ℝ) : Fin 4 → Four :=
  let p := momentum E a b
  let q := momentum E c d
  ![![energy a p, 0, 0, p], ![energy b p, 0, 0, -p], ![energy c q, q * sin θ, 0, q * cos θ], ![energy d q, -q * sin θ, 0, -q * cos θ]]

/-- Every one of them is on its mass shell. -/
theorem collide_shell (a b c d E θ : ℝ) (i : Fin 4) : rdot (collide a b c d E θ i) (collide a b c d E θ i) = ![a, b, c, d] i ^ 2 := by
  have h := sin_sq_add_cos_sq θ
  have e := energy_sq
  match i with
  | 0 => simp only [collide, rdot, Matrix.cons_val]; linear_combination e a (momentum E a b)
  | 1 => simp only [collide, rdot, Matrix.cons_val]; linear_combination e b (momentum E a b)
  | 2 => simp only [collide, rdot, Matrix.cons_val]; linear_combination e c (momentum E c d) - momentum E c d ^ 2 * h
  | 3 => simp only [collide, rdot, Matrix.cons_val]; linear_combination e d (momentum E c d) - momentum E c d ^ 2 * h

variable {a b c d E : ℝ}

/-- What goes in comes out, energy and momentum, and what goes in is at rest and has the energy `E`. -/
theorem collide_adds (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a + b < E) (hcd : c + d < E) (θ : ℝ) :
    collide a b c d E θ 0 + collide a b c d E θ 1 = ![E, 0, 0, 0] ∧ collide a b c d E θ 2 + collide a b c d E θ 3 = ![E, 0, 0, 0] := by
  have h1 := energies_add ha hb hab
  have h2 := energies_add hc hd hcd
  constructor <;> funext μ <;> fin_cases μ <;> simp [collide, h1, h2]

/-- `s = E²`, and `s + t + u` is the sum of the four squared masses. -/
theorem mandelstam (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a + b < E) (hcd : c + d < E) (θ : ℝ) :
    let p := collide a b c d E θ
    rdot (p 0 + p 1) (p 0 + p 1) = E ^ 2 ∧
      rdot (p 0 + p 1) (p 0 + p 1) + rdot (p 0 - p 2) (p 0 - p 2) + rdot (p 0 - p 3) (p 0 - p 3) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  intro p
  obtain ⟨h1, h2⟩ := collide_adds ha hb hc hd hab hcd θ
  have s1 : rdot (p 0 + p 1) (p 0 + p 1) = E ^ 2 := by
    simp only [p]
    rw [h1]; simp [rdot]; ring
  refine ⟨s1, ?_⟩
  have m0 := collide_shell a b c d E θ 0
  have m1 := collide_shell a b c d E θ 1
  have m2 := collide_shell a b c d E θ 2
  have m3 := collide_shell a b c d E θ 3
  change rdot (p 0) (p 0) = a ^ 2 at m0
  change rdot (p 1) (p 1) = b ^ 2 at m1
  change rdot (p 2) (p 2) = c ^ 2 at m2
  change rdot (p 3) (p 3) = d ^ 2 at m3
  have e : ∀ μ, p 3 μ = p 0 μ + p 1 μ - p 2 μ := by
    intro μ
    have := congrFun (h1.trans h2.symm) μ
    simp only [Pi.add_apply] at this
    linarith
  rw [← m0, ← m1, ← m2, ← m3]
  simp only [rdot, Pi.add_apply, Pi.sub_apply, e]
  ring

/-- The nearest place on the axis of `cos θ` where `m² − t`, or `m² − u`, is 0: `pole` in the code for one diagram, with `out` and `other` the masses of the two that go out. -/
noncomputable def pole (a b m out other E : ℝ) : ℝ :=
  (m ^ 2 - (a ^ 2 + out ^ 2 - energy a (momentum E a b) * (E ^ 2 + out ^ 2 - other ^ 2) / E)) / (2 * momentum E a b * momentum E out other)

/-- **A line in the middle of a `t` diagram**: `m² − t = 2pq (pole − cos θ)`, exactly. -/
theorem pole_t (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a + b < E) (hcd : c + d < E) (m θ : ℝ) :
    m ^ 2 - rdot (collide a b c d E θ 0 - collide a b c d E θ 2) (collide a b c d E θ 0 - collide a b c d E θ 2)
      = 2 * momentum E a b * momentum E c d * (pole a b m c d E - cos θ) := by
  have hp := momentum_pos ha hb hab
  have hq := momentum_pos hc hd hcd
  have hE : 0 < E := by linarith
  have h1 := energy_sq a (momentum E a b)
  have h2 := energy_share hc hd hcd
  have h3 := energy_sq c (momentum E c d)
  have h := sin_sq_add_cos_sq θ
  have : E * energy c (momentum E c d) * 2 = E ^ 2 + c ^ 2 - d ^ 2 := by rw [h2]; field_simp
  rw [pole, ← this]
  simp only [collide, rdot, Matrix.cons_val, Pi.sub_apply]
  field_simp
  linear_combination -h1 - h3 + momentum E c d ^ 2 * h

/-- The same in a `u` diagram, `m² − u = 2pq (pole + cos θ)`: the pole is on the other side. -/
theorem pole_u (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a + b < E) (hcd : c + d < E) (m θ : ℝ) :
    m ^ 2 - rdot (collide a b c d E θ 0 - collide a b c d E θ 3) (collide a b c d E θ 0 - collide a b c d E θ 3)
      = 2 * momentum E a b * momentum E c d * (pole a b m d c E + cos θ) := by
  have h := pole_t ha hb hd hc hab (by linarith : d + c < E) m (π - θ)
  rw [cos_pi_sub] at h
  rw [momentum_swap E c d, ← sub_neg_eq_add, ← h]
  simp only [collide, rdot, Matrix.cons_val, Pi.sub_apply, sin_pi_sub, cos_pi_sub, momentum_swap E d c]
  ring

/-- `peaked` looks at `(pole − 1)·2pq`: that is `m² − t` straight ahead, the least that it gets. -/
theorem peaked_eq (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a + b < E) (hcd : c + d < E) (m : ℝ) :
    (pole a b m c d E - 1) * 2 * momentum E a b * momentum E c d
      = m ^ 2 - rdot (collide a b c d E 0 0 - collide a b c d E 0 2) (collide a b c d E 0 0 - collide a b c d E 0 2) := by
  rw [pole_t ha hb hc hd hab hcd, cos_zero]; ring

/-! ### The cross section -/

/-- The flux of the two that come in: `√((p₁·p₂)² − a²b²) = p E`, which is `E₁E₂|v₁ − v₂|`. -/
theorem flux (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b < E) (c d θ : ℝ) :
    √(rdot (collide a b c d E θ 0) (collide a b c d E θ 1) ^ 2 - a ^ 2 * b ^ 2) = momentum E a b * E ∧
      energy a (momentum E a b) * energy b (momentum E a b) * |momentum E a b / energy a (momentum E a b) - -momentum E a b / energy b (momentum E a b)|
        = momentum E a b * E := by
  have hp := momentum_pos ha hb hab
  have hs := energies_add ha hb hab
  have h1 := energy_sq a (momentum E a b)
  have h2 := energy_sq b (momentum E a b)
  have p1 := energy_pos a hp
  have p2 := energy_pos b hp
  have hE : 0 < E := by linarith
  simp only [collide, rdot, Matrix.cons_val]
  generalize momentum E a b = p at *
  generalize energy a p = A at *
  generalize energy b p = B at *
  subst hs
  constructor
  · rw [show (A * B - 0 * 0 - 0 * 0 - p * -p) ^ 2 - a ^ 2 * b ^ 2 = (p * (A + B)) ^ 2 by
      rw [show a ^ 2 = A ^ 2 - p ^ 2 by linarith, show b ^ 2 = B ^ 2 - p ^ 2 by linarith]; ring, sqrt_sq (by positivity)]
  · rw [abs_of_pos (by rw [neg_div, sub_neg_eq_add]; positivity)]
    field_simp
    ring

/-- `angular` in GeV⁻², for one value `M2` of `|ℳ|²`: `|ℳ|² q/(64π² E² p)`. -/
noncomputable def angular (a b c d E M2 : ℝ) : ℝ := M2 * (momentum E c d / (64 * π * π * E * E * momentum E a b))

/-- **The cross section**: `|ℳ|²` over the flux `4√((p₁·p₂)² − a²b²)`, times the phase space of two, is `angular` summed over all directions. -/
theorem cross_section (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a + b < E) (hcd : c + d < E) (M2 : ℝ → ℝ) (θ : ℝ) :
    ENNReal.ofReal (1 / (4 * √(rdot (collide a b c d E θ 0) (collide a b c d E θ 1) ^ 2 - a ^ 2 * b ^ 2))) * lipsTwo E c d (fun x => ENNReal.ofReal (M2 x.2))
      = ENNReal.ofReal (2 * π) * ∫⁻ x in Ioo (-1 : ℝ) 1, ENNReal.ofReal (angular a b c d E (M2 x)) := by
  have hp := momentum_pos ha hb hab
  have hq := momentum_pos hc hd hcd
  have hE : 0 < E := by linarith
  have k : ∀ x, ENNReal.ofReal (angular a b c d E (M2 x)) = ENNReal.ofReal (momentum E c d / (64 * π * π * E * E * momentum E a b)) * ENNReal.ofReal (M2 x) := by
    intro x
    rw [angular, mul_comm, ENNReal.ofReal_mul (by positivity)]
  rw [(flux ha hb hab c d θ).1, lipsTwo]
  simp_rw [k]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← mul_assoc (ENNReal.ofReal (2 * π)), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp; ring

/-- `Math.atanh`. -/
noncomputable def atanh (x : ℝ) : ℝ := log ((1 + x) / (1 - x)) / 2

theorem tanh_atanh {x : ℝ} (h1 : -1 < x) (h2 : x < 1) : tanh (atanh x) = x := by
  have a : 0 < 1 + x := by linarith
  have b : 0 < 1 - x := by linarith
  have e : exp (atanh x) ^ 2 = (1 + x) / (1 - x) := by
    rw [← exp_nat_mul, atanh, show ((2 : ℕ) : ℝ) * (log ((1 + x) / (1 - x)) / 2) = log ((1 + x) / (1 - x)) by push_cast; ring, exp_log (by positivity)]
  have p := exp_pos (atanh x)
  rw [tanh_eq, exp_neg]
  generalize exp (atanh x) = y at *
  have : (y - y⁻¹) / (y + y⁻¹) = (y ^ 2 - 1) / (y ^ 2 + 1) := by field_simp
  rw [this, e]; field_simp; ring

theorem atanh_pos {x : ℝ} (h1 : 0 < x) (h2 : x < 1) : 0 < atanh x :=
  div_pos (log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)) two_pos

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have e : tanh = fun x => sinh x / cosh x := by funext x; exact tanh_eq_sinh_div_cosh x
  rw [e]
  convert h using 1
  have := cosh_pos x
  field_simp

/-- The place `c₀ tanh(w x)` that the code gives a point `x` of the rule, and `weight` without the `2π wᵢ`. -/
noncomputable def place (c₀ cut x : ℝ) : ℝ := c₀ * tanh (atanh (cut / c₀) * x)
noncomputable def weight (c₀ cut x : ℝ) : ℝ := c₀ * atanh (cut / c₀) * (1 - (place c₀ cut x / c₀) ^ 2)

/-- **Steps in artanh(cos θ/c₀)** change nothing about the integral, whatever the function: only how well a rule with few points does. -/
theorem steps {c₀ cut : ℝ} (h0 : 0 < cut) (h1 : cut < c₀) (f : ℝ → ℝ) : ∫ x in (-1 : ℝ)..1, weight c₀ cut x * f (place c₀ cut x) = ∫ y in -cut..cut, f y := by
  have hc : 0 < c₀ := by linarith
  have hr : cut / c₀ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, by rwa [div_lt_one hc]⟩
  have hw := atanh_pos hr.1 hr.2
  have ht : tanh (atanh (cut / c₀)) = cut / c₀ := tanh_atanh (by linarith [hr.1]) hr.2
  have d : ∀ x, HasDerivAt (place c₀ cut) (weight c₀ cut x) x := by
    intro x
    have h := ((hasDerivAt_tanh (atanh (cut / c₀) * x)).comp x ((hasDerivAt_id x).const_mul (atanh (cut / c₀)))).const_mul c₀
    refine h.congr_deriv ?_
    simp only [weight, place]
    field_simp
  have wpos : ∀ x, 0 < weight c₀ cut x := by
    intro x
    have : place c₀ cut x / c₀ = tanh (atanh (cut / c₀) * x) := by rw [place]; field_simp
    rw [weight, this]
    exact mul_pos (mul_pos hc hw) (by linarith [tanh_sq_lt_one (atanh (cut / c₀) * x)])
  have mono : StrictMono (place c₀ cut) := strictMono_of_hasDerivAt_pos d wpos
  have cont : Continuous (place c₀ cut) := continuous_iff_continuousAt.2 fun x => (d x).continuousAt
  have e1 : place c₀ cut 1 = cut := by rw [place, mul_one, ht]; field_simp
  have e2 : place c₀ cut (-1) = -cut := by rw [place, mul_neg_one, tanh_neg, ht]; field_simp
  have im : place c₀ cut '' Icc (-1) 1 = Icc (-cut) cut := by
    rw [show Icc (-cut) cut = Icc (place c₀ cut (-1)) (place c₀ cut 1) by rw [e1, e2]]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨mono.monotone hx.1, mono.monotone hx.2⟩
    · exact intermediate_value_Icc (by norm_num) cont.continuousOn
  have ch := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc (s := Icc (-1) 1) (f := place c₀ cut) (f' := weight c₀ cut)
    (fun x _ => (d x).hasDerivWithinAt)
    mono.injective.injOn f
  rw [im] at ch
  rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ch]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [smul_eq_mul]
  rw [abs_of_pos (wpos x)]

/-- What they are for: what rises as `1/(c₀² − cos²θ)` towards the pole becomes a constant, which a rule with any number of points gets right. -/
theorem steps_flat {c₀ cut : ℝ} (h1 : 0 < c₀) (x : ℝ) : weight c₀ cut x * (1 / (c₀ ^ 2 - place c₀ cut x ^ 2)) = atanh (cut / c₀) / c₀ := by
  have h := tanh_sq_lt_one (atanh (cut / c₀) * x)
  have : c₀ ^ 2 - place c₀ cut x ^ 2 = c₀ ^ 2 * (1 - tanh (atanh (cut / c₀) * x) ^ 2) := by rw [place]; ring
  have h' : 1 - tanh (atanh (cut / c₀) * x) ^ 2 ≠ 0 := by linarith
  rw [this, weight, place]
  field_simp

/-! ### Two alike -/

/-- `alike` in the code: it goes through what comes out and multiplies by how many of the same it has met so far, this one with them. (Here the last comes first.) -/
def alike {α : Type*} [DecidableEq α] : List α → ℕ
  | [] => 1
  | c :: l => alike l * (l.count c + 1)

/-- That is `n!` for each kind that comes out `n` times: as many ways as there are to swap them. -/
theorem alike_eq {α : Type*} [DecidableEq α] (l : List α) : alike l = ∏ c ∈ l.toFinset, (l.count c).factorial := by
  induction l with
  | nil => simp [alike]
  | cons c l ih =>
    rw [alike, ih, List.toFinset_cons]
    have other : ∀ x ∈ l.toFinset.erase c, ((c :: l).count x).factorial = (l.count x).factorial := by
      intro x hx
      rw [List.count_cons_of_ne (Finset.ne_of_mem_erase hx).symm]
    rw [← Finset.mul_prod_erase (insert c l.toFinset) _ (Finset.mem_insert_self _ _), Finset.erase_insert_eq_erase, Finset.prod_congr rfl other, List.count_cons_self,
      Nat.factorial_succ]
    by_cases h : c ∈ l.toFinset
    · rw [← Finset.mul_prod_erase l.toFinset _ h]; ring
    · rw [Finset.erase_eq_of_notMem h, List.count_eq_zero_of_not_mem (by simpa using h)]; simp

/-- Two alike at `θ` and `π − θ` are the same event, so the rate must not count both: half of the sum over all directions is the sum over one half of them. -/
theorem half_sphere {f : ℝ → ℝ} (even : ∀ x, f (-x) = f x) (hf : IntervalIntegrable f volume 0 1) : (∫ x in (-1 : ℝ)..1, f x) / 2 = ∫ x in (0 : ℝ)..1, f x := by
  have h : ∫ x in (-1 : ℝ)..0, f x = ∫ x in (0 : ℝ)..1, f x := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
    simp only [even, neg_zero] at this
    exact this.symm
  have hf' : IntervalIntegrable f volume (-1) 0 := by
    have := hf.comp_mul_left (c := -1)
    simp only [neg_mul, one_mul, even] at this
    simpa using this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hf' hf, h]
  ring

/-! ### Widths -/

/-- `width` for a decay into two, with `M2 = |ℳ|²` and `same` from `alike`. -/
noncomputable def widthTwo (M m₁ m₂ M2 same : ℝ) : ℝ := M2 * momentum M m₁ m₂ / (8 * π * M * M * same)

/-- **A decay into two**: `1/(2M)` times `|ℳ|²` over the phase space of two. Without a preferred spin `|ℳ|²` is the same in all directions. -/
theorem width_two {M m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (h : m₁ + m₂ < M) (M2 : ℝ) :
    ENNReal.ofReal (1 / (2 * M)) * lipsTwo M m₁ m₂ (fun _ => ENNReal.ofReal M2) = ENNReal.ofReal (widthTwo M m₁ m₂ M2 1) := by
  have hp := momentum_pos h₁ h₂ h
  have hM : 0 < M := by linarith
  rw [lipsTwo, setLIntegral_const, Real.volume_Ioo, widthTwo, mul_comm (ENNReal.ofReal M2), ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num; positivity)]
  congr 1; field_simp; ring

/-- What `width` multiplies `|ℳ|²` with at a point of its two integrals, before the halved lengths and weights of the rule: `q p₃/(2√s₁₂ · 8 (2π)³ M²)`. -/
noncomputable def share (M m₁ m₂ m₃ s : ℝ) : ℝ := momentum √s m₁ m₂ * momentum M √s m₃ / (2 * √s * 8 * (2 * π) ^ 3 * M * M)

/-- **A decay into three**: `1/(2M)` times `|ℳ|²` over the phase space of three is the code's double integral. -/
theorem width_three {M m₁ m₂ m₃ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (h₃ : 0 ≤ m₃) (h : m₁ + m₂ + m₃ < M) (F : ℝ × ℝ × ℝ → ℝ≥0∞) :
    ENNReal.ofReal (1 / (2 * M)) * lipsThree M m₁ m₂ m₃ F = ∫⁻ s in Ioo ((m₁ + m₂) ^ 2) ((M - m₃) ^ 2), ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (share M m₁ m₂ m₃ s)
      * F (moved √s (momentum M √s m₃) m₁ (momentum √s m₁ m₂) c, moved √s (momentum M √s m₃) m₂ (momentum √s m₁ m₂) (-c), energy m₃ (momentum M √s m₃)) := by
  have hM : 0 < M := by linarith
  rw [lipsThree, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have r0 : 0 < √s := sqrt_pos.2 (lt_of_le_of_lt (sq_nonneg _) hs.1)
  have hp := momentum_nonneg r0.le h₃ M
  have hq := momentum_nonneg h₁ h₂ √s
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; ext c
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), share]
  congr 2; field_simp; ring

/-- The usual formula, `|ℳ|² ds₁₂ ds₂₃/(256 π³ M³)`, is the same: at a fixed `s₁₂` the squared mass `s₂₃ = M² + m₁² − 2M E₁` runs evenly with `cos θ`. -/
theorem usual {M m₁ m₂ m₃ s : ℝ} (hM : 0 < M) (hs : 0 < s) (c : ℝ) :
    HasDerivAt (fun c => M ^ 2 + m₁ ^ 2 - 2 * M * moved √s (momentum M √s m₃) m₁ (momentum √s m₁ m₂) c) (-(share M m₁ m₂ m₃ s * (256 * π ^ 3 * M ^ 3))) c := by
  have r0 := sqrt_pos.2 hs
  have := ((((hasDerivAt_id c).const_mul (momentum √s m₁ m₂)).const_mul (momentum M √s m₃ / √s)).const_add
        (energy √s (momentum M √s m₃) / √s * energy m₁ (momentum √s m₁ m₂))).const_mul (2 * M) |>.const_sub (M ^ 2 + m₁ ^ 2)
  refine this.congr_deriv ?_
  rw [share]; field_simp; ring

/-- `|ℳ|²` of `μ⁻ → ν_μ e⁻ ν̄_e` for a `W` much heavier than the muon, averaged over the muon's spin: `64 G² (p_μ·p₃)(p₁·p₂)`, with 3 for `ν̄_e` and 1, 2 for the other two. All are
without mass, so `p_μ·p₃ = M E₃` and `p₁·p₂ = s₁₂/2 = (M² − 2M E₃)/2`. -/
noncomputable def fermi (G M : ℝ) (e : ℝ × ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (64 * G ^ 2 * (M * e.2.2) * ((M ^ 2 - 2 * M * e.2.2) / 2))

/-- **The muon's rate**, `G²M⁵/(192π³)`: what `width` tends to for a heavy `W` and no masses in the end. -/
theorem muon {M : ℝ} (hM : 0 < M) (G : ℝ) : ENNReal.ofReal (1 / (2 * M)) * lipsThree M 0 0 0 (fermi G M) = ENNReal.ofReal (G ^ 2 * M ^ 5 / (192 * π ^ 3)) := by
  rw [width_three le_rfl le_rfl le_rfl (by simpa using hM)]
  have e : ∀ s ∈ Ioo ((0 + 0 : ℝ) ^ 2) ((M - 0) ^ 2), ∫⁻ c in Ioo (-1 : ℝ) 1, ENNReal.ofReal (share M 0 0 0 s)
      * fermi G M (moved √s (momentum M √s 0) 0 (momentum √s 0 0) c, moved √s (momentum M √s 0) 0 (momentum √s 0 0) (-c), energy 0 (momentum M √s 0))
      = ENNReal.ofReal (G ^ 2 / (16 * π ^ 3 * M ^ 3) * (s * (M ^ 2 - s) ^ 2)) := by
    intro s hs
    have s0 : 0 < s := by simpa using hs.1
    have s1 : s < M ^ 2 := by simpa using hs.2
    have r0 := sqrt_pos.2 s0
    have rs := sq_sqrt s0.le
    have rM : √s + 0 < M := by rw [add_zero]; exact (sqrt_lt' hM).2 s1
    have q : momentum √s 0 0 = √s / 2 := by
      have h := energies_add (E := √s) le_rfl le_rfl (by simpa using r0)
      have := momentum_nonneg le_rfl le_rfl √s
      simp only [energy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sqrt_sq this] at h
      linarith
    have e3 := energy_share (E := M) (a := 0) (b := √s) le_rfl r0.le (by linarith)
    rw [momentum_swap, rs] at e3
    have p : momentum M √s 0 = (M ^ 2 - s) / (2 * M) := by
      have := momentum_nonneg r0.le le_rfl M
      have h0 : energy 0 (momentum M √s 0) = momentum M √s 0 := by rw [energy, zero_pow two_ne_zero, add_zero, sqrt_sq this]
      rw [← h0, e3]; ring
    simp only [fermi, share]
    rw [setLIntegral_const, Real.volume_Ioo, e3, q, p, ← ENNReal.ofReal_mul (by have : 0 < M ^ 2 - s := by linarith
                                                                                positivity), ← ENNReal.ofReal_mul]
    · congr 1; field_simp; ring
    · have : 0 < M ^ 2 - s := by linarith
      have : 0 ≤ (M ^ 2 - 2 * M * ((M ^ 2 + 0 ^ 2 - s) / (2 * M))) := by field_simp; linarith
      have : 0 < M ^ 2 + 0 ^ 2 - s := by linarith
      positivity
  rw [setLIntegral_congr_fun measurableSet_Ioo e]
  have c : Continuous fun s : ℝ => G ^ 2 / (16 * π ^ 3 * M ^ 3) * (s * (M ^ 2 - s) ^ 2) := by fun_prop
  rw [show Ioo ((0 + 0 : ℝ) ^ 2) ((M - 0) ^ 2) = Ioo 0 (M ^ 2) by simp, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by positivity)]
    have d : ∀ s : ℝ, HasDerivAt (fun s => G ^ 2 / (16 * π ^ 3 * M ^ 3) * (M ^ 4 * s ^ 2 / 2 - 2 * M ^ 2 * s ^ 3 / 3 + s ^ 4 / 4)) (G ^ 2 / (16 * π ^ 3 * M ^ 3) * (s * (M ^ 2 - s) ^ 2)) s := by
      intro s
      have := ((((hasDerivAt_pow 2 s).const_mul (M ^ 4)).div_const 2).sub (((hasDerivAt_pow 3 s).const_mul (2 * M ^ 2)).div_const 3)).add ((hasDerivAt_pow 4 s).div_const 4)
      refine (this.const_mul (G ^ 2 / (16 * π ^ 3 * M ^ 3))).congr_deriv ?_
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (c.intervalIntegrable _ _)]
    congr 1; field_simp; ring
  · exact (c.integrableOn_Icc (a := 0) (b := M ^ 2)).mono_set Ioo_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun s hs => ?_)
    have := hs.1
    simp only [Pi.zero_apply]
    positivity

end QMKitChecks.Reactions
