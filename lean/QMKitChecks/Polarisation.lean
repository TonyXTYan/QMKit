/-
The waves of photons, gluons, W and Z in `demos/parts/feynman.js`: the vector part of `wave`, and the bosons' part of `travel`.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Option
import QMKitChecks.Rules
import QMKitChecks.Spinors

/-!
# Polarisations, their sums, and a boson's propagator

Written from the code: `pol`, `travel` and `travelHiggs`. `p⃗` may have any direction, and may be 0 for a W or Z.

* `transverse`, `pol_unit`, `pol_out` : `p·ε = 0`, `ε*·ε = −1`, nothing between two helicities, and a boson that goes out has the conjugate.
* `helicity` : the spin along the flight, `i p̂ × ε`, is `+ε` for `h = +1` and `−ε` for `h = −1`.
* `massive_sum`, `massive_square` : over the three helicities of a W or Z, `Σ ε^μ ε^ν* = −g^{μν} + p^μ p^ν/m²`.
* `light_sum` : over the two of light, `Σ ε^μ ε^ν* = −g^{μν} + (p^μ n^ν + n^μ p^ν)/(p·n)` with `n = (1, −p̂)`.
* `light_square` : so between amplitudes that vanish for `ε = p` the sum is `−g^{μν}`.
* `two_proca`, `two_feynman`, `two_klein` : the operators of the free fields, taken from their Lagrangians: `(m² − p²) + p p·`, `−p²` with Feynman's gauge term, and `p² − m²`.
* `proca_inverse`, `light_inverse`, `higgs_inverse` : what `travel` does to a line inside is `i` times the inverse of these, off the mass shell and without a width.
* `travel_conserved`, `travel_to_conserved` : between conserved currents the `p p/m²` of a W or Z drops out.
-/

namespace QMKitChecks.Polarisation

open Minkowski Spinors
open Complex hiding eta
open scoped ComplexConjugate

/-! ### Directions -/

/-- `ct` and `st` in the code: cosine and sine of the angle between `p⃗` and z. At rest it is the z axis. -/
noncomputable def ct (p : Real4) : ℝ := if size p = 0 then 1 else p 3 / size p
noncomputable def st (p : Real4) : ℝ := if size p = 0 then 0 else across p / size p

theorem ct_st (p : Real4) : ct p ^ 2 + st p ^ 2 = 1 := by
  unfold ct st
  split_ifs with h
  · norm_num
  · rw [div_pow, div_pow, ← add_div, across_sq, div_eq_one_iff_eq (pow_ne_zero 2 h), size_sq]; ring

theorem frame (p : Real4) : p 1 = size p * (st p * ex p) ∧ p 2 = size p * (st p * ey p) ∧ p 3 = size p * ct p := by
  obtain ⟨x, y⟩ := across_ex p
  unfold ct st
  split_ifs with h
  · have z := size_sq p
    rw [h] at z ⊢
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  · refine ⟨?_, ?_, ?_⟩
    · rw [← mul_assoc, mul_div_cancel₀ _ h, x]
    · rw [← mul_assoc, mul_div_cancel₀ _ h, y]
    · rw [mul_div_cancel₀ _ h]

/-- The direction in the wave for `h = 0`: `size ? p[i] / size : i === 3 ? 1 : 0`. -/
noncomputable def way (p : Real4) (i : Fin 4) : ℝ := if size p = 0 then (if i = 3 then 1 else 0) else p i / size p

theorem way_eq (p : Real4) : way p 1 = st p * ex p ∧ way p 2 = st p * ey p ∧ way p 3 = ct p := by
  obtain ⟨x, y, z⟩ := frame p
  by_cases h : size p = 0
  · simp [way, st, ct, h]
  · simp only [way, h, ite_false]
    refine ⟨?_, ?_, ?_⟩ <;> rw [div_eq_iff h, mul_comm]
    exacts [x, y, z]

/-- `r = 1/√2` in the code. -/
noncomputable def r : ℝ := 1 / √2
theorem r_sq : r ^ 2 = 1 / 2 := by rw [r, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The vector part of `wave` in the code. `none` is `h = 0`, `some true` is `h = +1` and `some false` is `h = −1`; `out` is for a particle that goes out. -/
noncomputable def pol (p : Real4) (m : ℝ) (out : Bool) : Option Bool → Vec
  | none => ![(size p / m : ℝ), (way p 1 * p 0 / m : ℝ), (way p 2 * p 0 / m : ℝ), (way p 3 * p 0 / m : ℝ)]
  | some h => ![0, (-sgn h * r * (ct p * ex p) : ℝ) + I * ((if out then 1 else -1) * r * -ey p : ℝ),
      (-sgn h * r * (ct p * ey p) : ℝ) + I * ((if out then 1 else -1) * r * ex p : ℝ), (-sgn h * r * -st p : ℝ) + I * ((if out then 1 else -1) * r * 0 : ℝ)]

/-- The waves that go out are the conjugates of those that come in. -/
theorem pol_out (p : Real4) (m : ℝ) (h : Option Bool) : pol p m true h = star (pol p m false h) := by
  ext μ
  rcases h with _ | h <;> fin_cases μ <;> simp [pol, conj_ofReal]

/-- `p·ε = 0`, coming in or going out. The mass shell is not needed for this. -/
theorem transverse (p : Real4) (m : ℝ) (out : Bool) (h : Option Bool) : dot (vec p) (pol p m out h) = 0 := by
  obtain ⟨x, y, z⟩ := frame p
  obtain ⟨x', y', z'⟩ := way_eq p
  have a : (ex p : ℂ) ^ 2 + (ey p : ℂ) ^ 2 = 1 := by exact_mod_cast ex_ey p
  have b : (ct p : ℂ) ^ 2 + (st p : ℂ) ^ 2 = 1 := by exact_mod_cast ct_st p
  rcases h with _ | h <;> simp only [dot, vec, x, y, z, x', y', z', pol, Matrix.cons_val] <;> push_cast
  · linear_combination -(p 0 * size p / m : ℂ) * b - (p 0 * size p / m * st p ^ 2 : ℂ) * a
  · linear_combination (size p * sgn h * r * st p * ct p : ℂ) * a

theorem on_shell {p : Real4} {m : ℝ} (o : OnShell p m) : (p 0 : ℂ) ^ 2 = (size p : ℂ) ^ 2 + (m : ℂ) ^ 2 := by
  have := o.shell; rw [← size_sq] at this; exact_mod_cast this

/-- `ε*·ε = −1`, and nothing between two helicities. Those with `h = 0` need a mass. -/
theorem pol_unit {p : Real4} {m : ℝ} (o : OnShell p m) (h k : Option Bool) (hk : m ≠ 0 ∨ (h ≠ none ∧ k ≠ none)) :
    dot (star (pol p m false h)) (pol p m false k) = if h = k then -1 else 0 := by
  have a : (ex p : ℂ) ^ 2 + (ey p : ℂ) ^ 2 = 1 := by exact_mod_cast ex_ey p
  have b : (ct p : ℂ) ^ 2 + (st p : ℂ) ^ 2 = 1 := by exact_mod_cast ct_st p
  have c : (r : ℂ) ^ 2 = 1 / 2 := by rw [← ofReal_pow, r_sq]; norm_num
  have d := on_shell o
  obtain ⟨x, y, z⟩ := way_eq p
  rw [← pol_out]
  rcases h with _ | h <;> rcases k with _ | k
  · have n : (m : ℂ) ≠ 0 := by rcases hk with hk | hk; exact_mod_cast hk; exact absurd rfl hk.1
    simp only [dot, pol, Matrix.cons_val, ite_true, x, y, z]
    push_cast
    field_simp
    linear_combination -d - (p 0 : ℂ) ^ 2 * b - (p 0 * st p : ℂ) ^ 2 * a
  · simp only [dot, pol, Matrix.cons_val, reduceCtorEq, ite_false, x, y, z]
    push_cast
    linear_combination (p 0 / m * sgn k * r * st p * ct p : ℂ) * a
  · simp only [dot, pol, Matrix.cons_val, reduceCtorEq, ite_false, x, y, z]
    push_cast
    linear_combination (p 0 / m * sgn h * r * st p * ct p : ℂ) * a
  · have e : dot (pol p m true (some h)) (pol p m false (some k)) = -(r : ℂ) ^ 2 * (sgn h * sgn k + 1) := by
      simp only [dot, pol, Matrix.cons_val, ite_true, Bool.false_eq_true, ite_false]
      push_cast
      linear_combination -(r : ℂ) ^ 2 * (sgn h * sgn k * ct p ^ 2 + 1) * a - (r : ℂ) ^ 2 * (sgn h * sgn k) * b + (r : ℂ) ^ 2 * (ex p ^ 2 + ey p ^ 2) * I_mul_I
    rw [e, c]
    cases h <;> cases k <;> simp [sgn] <;> norm_num

/-- The spin along the flight, `n⃗·J⃗ ε = i n⃗ × ε`, is `h`. So `h = +1` is right-handed light. -/
theorem helicity (p : Real4) (m : ℝ) (h : Bool) :
    let ε := pol p m false (some h)
    I * (way p 2 * ε 3 - way p 3 * ε 2) = sgn h * ε 1 ∧ I * (way p 3 * ε 1 - way p 1 * ε 3) = sgn h * ε 2 ∧ I * (way p 1 * ε 2 - way p 2 * ε 1) = sgn h * ε 3 := by
  have a : (ex p : ℂ) ^ 2 + (ey p : ℂ) ^ 2 = 1 := by exact_mod_cast ex_ey p
  have b : (ct p : ℂ) ^ 2 + (st p : ℂ) ^ 2 = 1 := by exact_mod_cast ct_st p
  have e : (sgn h : ℂ) ^ 2 = 1 := by cases h <;> simp [sgn]
  obtain ⟨x, y, z⟩ := way_eq p
  simp only [pol, Matrix.cons_val, x, y, z, Bool.false_eq_true, ite_false]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (r * ct p * ex p : ℂ) * I_mul_I + (r * ct p * ex p : ℂ) * e + I * (ey p * sgn h * r : ℂ) * b
  · linear_combination (r * ct p * ey p : ℂ) * I_mul_I + (r * ct p * ey p : ℂ) * e - I * (ex p * sgn h * r : ℂ) * b
  · linear_combination -(r * st p * (ex p ^ 2 + ey p ^ 2) : ℂ) * I_mul_I + (r * st p : ℂ) * a - (r * st p : ℂ) * e

/-- The metric with both indices up. -/
def g (μ ν : Fin 4) : ℂ := if μ = ν then eta μ else 0

/-- Of what the sums over helicities are made: the unit vector of time and that of the flight. -/
def time : Fin 4 → ℂ := ![1, 0, 0, 0]
noncomputable def flight (p : Real4) : Fin 4 → ℂ := ![0, way p 1, way p 2, way p 3]

theorem vec_eq (p : Real4) (μ : Fin 4) : vec p μ = p 0 * time μ + size p * flight p μ := by
  obtain ⟨x, y, z⟩ := way_eq p
  obtain ⟨x', y', z'⟩ := frame p
  fin_cases μ <;> simp [vec, time, flight, x, y, z, x', y', z']

/-- The two helicities across the flight fill the plane across the flight. -/
theorem across_sum (p : Real4) (m : ℝ) (μ ν : Fin 4) :
    ∑ h, pol p m false (some h) μ * conj (pol p m false (some h) ν) = -g μ ν + time μ * time ν - flight p μ * flight p ν := by
  have a : (ex p : ℂ) ^ 2 + (ey p : ℂ) ^ 2 = 1 := by exact_mod_cast ex_ey p
  have b : (ct p : ℂ) ^ 2 + (st p : ℂ) ^ 2 = 1 := by exact_mod_cast ct_st p
  have c : (r : ℂ) ^ 2 = 1 / 2 := by rw [← ofReal_pow, r_sq]; norm_num
  obtain ⟨x, y, z⟩ := way_eq p
  let θ : Fin 4 → ℂ := ![0, ct p * ex p, ct p * ey p, -st p]
  let φ : Fin 4 → ℂ := ![0, -ey p, ex p, 0]
  have q : ∀ h ν, conj (pol p m false h ν) = pol p m true h ν := by intro h ν; rw [pol_out]; rfl
  have e : ∀ out h μ, pol p m out (some h) μ = r * (-sgn h * θ μ + I * (if out then 1 else -1) * φ μ) := by
    intro out h μ
    fin_cases μ <;> cases out <;> simp [pol, θ, φ] <;> ring
  have t : θ μ * θ ν + φ μ * φ ν = -g μ ν + time μ * time ν - flight p μ * flight p ν := by
    fin_cases μ <;> fin_cases ν <;> simp [g, eta, time, flight, x, y, z, θ, φ]
    · linear_combination (ex p : ℂ) ^ 2 * b + a
    · linear_combination (ex p * ey p : ℂ) * b
    · ring
    · linear_combination (ex p * ey p : ℂ) * b
    · linear_combination (ey p : ℂ) ^ 2 * b + a
    · ring
    · ring
    · ring
    · linear_combination b
  rw [Fintype.sum_bool, q, q]
  simp only [e, sgn, ite_true, Bool.false_eq_true, ite_false, ofReal_one, ofReal_neg]
  linear_combination t + 2 * (θ μ * θ ν + φ μ * φ ν) * c - 2 * (r : ℂ) ^ 2 * φ μ * φ ν * I_mul_I

/-- The sum over the three helicities of a W or Z: `Σ ε^μ ε^ν* = −g^{μν} + p^μ p^ν/m²`. -/
theorem massive_sum {p : Real4} {m : ℝ} (o : OnShell p m) (hm : m ≠ 0) (μ ν : Fin 4) :
    ∑ h, pol p m false h μ * conj (pol p m false h ν) = -g μ ν + vec p μ * vec p ν / (m : ℂ) ^ 2 := by
  have d := on_shell o
  have n : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have l : ∀ μ, pol p m false none μ = (size p * time μ + p 0 * flight p μ) / m := by
    intro μ; fin_cases μ <;> simp [pol, time, flight] <;> ring
  have q : conj (pol p m false none ν) = pol p m false none ν := by
    rw [l]; fin_cases ν <;> simp [time, flight, conj_ofReal]
  rw [Fintype.sum_option, across_sum, q, l, l, vec_eq, vec_eq]
  field_simp
  linear_combination (flight p μ * flight p ν - time μ * time ν) * d

/-- The light-like vector that goes with a photon's momentum in the sum over its helicities: `n = (1, −p̂)`. -/
noncomputable def back (p : Real4) : Vec := fun μ => time μ - flight p μ

theorem back_eq (p : Real4) (μ : Fin 4) : back p μ = ![1, -(way p 1 : ℂ), -way p 2, -way p 3] μ := by
  fin_cases μ <;> simp [back, time, flight]

/-- The sum over the two helicities of light: `Σ ε^μ ε^ν* = −g^{μν} + (p^μ n^ν + n^μ p^ν)/(p·n)`, with `p·n = 2|p⃗|`. -/
theorem light_sum {p : Real4} (o : OnShell p 0) (μ ν : Fin 4) :
    ∑ h, pol p 0 false (some h) μ * conj (pol p 0 false (some h) ν) = -g μ ν + (vec p μ * back p ν + back p μ * vec p ν) / dot (vec p) (back p)
      ∧ dot (vec p) (back p) = 2 * size p := by
  have e : p 0 = size p := by
    have := o.shell; have := size_sq p; have := size_nonneg p; have := o.pos
    nlinarith
  have n : (size p : ℂ) ≠ 0 := by have := o.pos; rw [e] at this; exact_mod_cast this.ne'
  have a : (ex p : ℂ) ^ 2 + (ey p : ℂ) ^ 2 = 1 := by exact_mod_cast ex_ey p
  have b : (ct p : ℂ) ^ 2 + (st p : ℂ) ^ 2 = 1 := by exact_mod_cast ct_st p
  obtain ⟨x, y, z⟩ := way_eq p
  have f : dot (vec p) (back p) = 2 * size p := by
    simp only [dot, vec_eq, back, e, time, flight, x, y, z, Matrix.cons_val]
    push_cast
    linear_combination (size p : ℂ) * b + (size p * st p ^ 2 : ℂ) * a
  refine ⟨?_, f⟩
  rw [across_sum, f, vec_eq, vec_eq, e, back, back]
  field_simp
  ring

/-- Two amplitudes that are linear in a polarisation, multiplied and summed. -/
theorem square_of_sum {ι : Type*} [Fintype ι] (e : ι → Vec) (A B : Vec) :
    ∑ h, dot A (e h) * conj (dot B (e h)) = ∑ μ, ∑ ν, eta μ * A μ * (eta ν * star B ν) * ∑ h, e h μ * conj (e h ν) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Fin.sum_univ_four, dot, eta, Matrix.cons_val, map_sub, map_mul, Pi.star_apply, ← starRingEnd_apply]
  ring

theorem sum_outer (A B X Y : Vec) : ∑ μ, ∑ ν, eta μ * A μ * (eta ν * B ν) * (X μ * Y ν) = dot A X * dot B Y := by
  simp only [Fin.sum_univ_four, dot, eta, Matrix.cons_val]
  ring

theorem sum_metric (A B : Vec) : ∑ μ, ∑ ν, eta μ * A μ * (eta ν * B ν) * g μ ν = dot A B := by
  simp [Fin.sum_univ_four, dot, g, eta]
  ring

theorem conj_dot (B : Vec) (p : Real4) : conj (dot B (vec p)) = dot (star B) (vec p) := by simp [dot, vec, conj_ofReal]

/-- The same for a W or Z, with all three. -/
theorem massive_square {p : Real4} {m : ℝ} (o : OnShell p m) (hm : m ≠ 0) (A B : Vec) :
    ∑ h, dot A (pol p m false h) * conj (dot B (pol p m false h)) = -dot A (star B) + dot A (vec p) * conj (dot B (vec p)) / (m : ℂ) ^ 2 := by
  rw [square_of_sum, conj_dot, ← sum_metric, ← sum_outer]
  simp_rw [massive_sum o hm]
  simp only [← Finset.sum_neg_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  ring

/-- What light's helicities make of two amplitudes `A·ε` and `B·ε` that vanish for `ε = p`, as the sum of all diagrams does: the metric alone. -/
theorem light_square {p : Real4} (o : OnShell p 0) (A B : Vec) (hA : dot A (vec p) = 0) (hB : dot B (vec p) = 0) :
    ∑ h, dot A (pol p 0 false (some h)) * conj (dot B (pol p 0 false (some h))) = -dot A (star B) := by
  have k : dot (star B) (vec p) = 0 := by rw [← conj_dot, hB, map_zero]
  trans -dot A (star B) + (dot A (vec p) * dot (star B) (back p) + dot A (back p) * dot (star B) (vec p)) / dot (vec p) (back p)
  · rw [square_of_sum, ← sum_metric, ← sum_outer, ← sum_outer]
    simp_rw [(light_sum o _ _).1]
    simp only [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    ring
  · rw [hA, k]; simp

/-! ### A boson inside a diagram -/

/-- What a term of the second degree has to say about two waves: the operator of the free field, between them. -/
def two {E : Type*} [Add E] (L : E → ℂ) (x y : E) : ℂ := L (x + y) - L x - L y

/-- `F^{μν} = ∂^μ A^ν − ∂^ν A^μ`. -/
def strength (f : Rules.Field) (μ ν : Fin 4) : ℂ := f.2 μ ν - f.2 ν μ

/-- The free part of the Lagrangian of a boson with the mass `m`, Proca's: `−¼ F_{μν} F^{μν} + ½ m² A·A`. -/
noncomputable def proca (m : ℝ) (f : Rules.Field) : ℂ := -(1 / 4) * ∑ μ, ∑ ν, eta μ * eta ν * strength f μ ν ^ 2 + (m : ℂ) ^ 2 / 2 * dot f.1 f.1

/-- That of light with Feynman's gauge term: `−¼ F_{μν} F^{μν} − ½ (∂·A)²`. -/
noncomputable def feynman (f : Rules.Field) : ℂ := proca 0 f - 1 / 2 * (∑ μ, eta μ * f.2 μ μ) ^ 2

/-- That of a scalar: `½ ∂φ·∂φ − ½ m² φ²`. -/
noncomputable def klein (m : ℝ) (f : Rules.Scalar) : ℂ := 1 / 2 * dot f.2 f.2 - (m : ℂ) ^ 2 / 2 * f.1 ^ 2

/-- What Proca's equation `∂_μ F^{μν} + m² A^ν = 0` does to a wave `a e^{−ip·x}`. -/
def procaOp (p : Vec) (m : ℝ) (a : Vec) : Vec := ((m : ℂ) ^ 2 - dot p p) • a + dot p a • p

/-- It is what the Lagrangian says of a wave that comes with `p` and one that takes it away. -/
theorem two_proca (p a b : Vec) (m : ℝ) : two (proca m) (Rules.wave (-p) b) (Rules.wave p a) = dot b (procaOp p m a) := by
  simp only [two, proca, strength, Rules.wave, procaOp, Prod.fst_add, Prod.snd_add, Fin.sum_univ_four, dot, eta, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul]
  ring_nf
  simp only [I_sq]
  ring

/-- With the gauge term, what is left for light is `−p²`. -/
theorem two_feynman (p a b : Vec) : two feynman (Rules.wave (-p) b) (Rules.wave p a) = dot b (-dot p p • a) := by
  simp only [two, feynman, proca, strength, Rules.wave, Prod.fst_add, Prod.snd_add, Fin.sum_univ_four, dot, eta, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, ofReal_zero]
  ring_nf
  simp only [I_sq]
  ring

theorem two_klein (p : Vec) (a b : ℂ) (m : ℝ) : two (klein m) (Rules.ripple (-p) b) (Rules.ripple p a) = b * ((dot p p - (m : ℂ) ^ 2) * a) := by
  simp only [two, klein, Rules.ripple, Prod.fst_add, Prod.snd_add, dot, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring_nf
  simp only [I_sq]
  ring

/-- `travel` in the code for a photon, gluon, W or Z, with `share` for `d`. The factor `run` of a charge that runs is not in here. -/
noncomputable def travel (d : ℂ) (p : Vec) (m : ℝ) (J : Vec) : Vec := (-I * d) • (if m = 0 then J else J + (-(dot J p) / (m * m)) • p)

/-- `travel` in the code for a Higgs. -/
noncomputable def travelHiggs (d : ℂ) (J : ℂ) : ℂ := I * d * J

/-- For a W or Z it is `−i (g − p p/m²)/(p² − m²)`, and that is `i` times the inverse of Proca's operator, from both sides. -/
theorem proca_inverse {p : Real4} {m : ℝ} (hm : m ≠ 0) (h : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m ≠ 0) (J : Vec) :
    let d := share (p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m) 0
    procaOp (vec p) m (travel d (vec p) m J) = I • J ∧ travel d (vec p) m (procaOp (vec p) m J) = I • J := by
  intro d
  have e : ((p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m : ℝ) : ℂ) = dot (vec p) (vec p) - (m : ℂ) ^ 2 := by simp only [dot, vec]; push_cast; ring
  have n : dot (vec p) (vec p) - (m : ℂ) ^ 2 ≠ 0 := by rw [← e]; exact_mod_cast h
  have n' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hd : d = 1 / (dot (vec p) (vec p) - (m : ℂ) ^ 2) := by rw [show d = _ from share_eq _ _ (.inl h), e]; simp
  constructor
  · ext μ
    simp only [procaOp, travel, hm, ite_false, hd, dot_add_right, dot_smul_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_comm J (vec p)]
    generalize dot (vec p) (vec p) = s at n
    field_simp
    ring
  · ext μ
    simp only [procaOp, travel, hm, ite_false, hd, dot_add_left, dot_smul_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dot_comm J (vec p)]
    generalize dot (vec p) (vec p) = s at n
    field_simp
    ring

/-- For a photon or gluon it is `−i g/p²`, and that is `i` times the inverse of `−p²`. -/
theorem light_inverse {p : Real4} (h : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 ≠ 0) (J : Vec) :
    -dot (vec p) (vec p) • travel (share (p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2) 0) (vec p) 0 J = I • J := by
  have e : ((p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 : ℝ) : ℂ) = dot (vec p) (vec p) := by simp only [dot, vec]; push_cast; ring
  have n : dot (vec p) (vec p) ≠ 0 := by rw [← e]; exact_mod_cast h
  rw [travel, share_eq _ _ (.inl h), e, ite_eq_left rfl, smul_smul]
  congr 1
  simp only [ofReal_zero, mul_zero, add_zero]
  field_simp

/-- For a Higgs it is `i/(p² − m²)`, and that is `i` times the inverse of `p² − m²`. -/
theorem higgs_inverse {p : Real4} {m : ℝ} (h : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m ≠ 0) (J : ℂ) :
    (dot (vec p) (vec p) - (m : ℂ) ^ 2) * travelHiggs (share (p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m) 0) J = I * J := by
  have e : ((p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m : ℝ) : ℂ) = dot (vec p) (vec p) - (m : ℂ) ^ 2 := by simp only [dot, vec]; push_cast; ring
  have n : dot (vec p) (vec p) - (m : ℂ) ^ 2 ≠ 0 := by rw [← e]; exact_mod_cast h
  rw [travelHiggs, share_eq _ _ (.inl h), e]
  simp only [ofReal_zero, mul_zero, add_zero]
  field_simp

/-- From a current that is conserved, `J·p = 0`, a W or Z travels without its `p p/m²`, like a heavy photon. -/
theorem travel_conserved (d : ℂ) (p J : Vec) (m : ℝ) (h : dot J p = 0) : travel d p m J = (-I * d) • J := by
  rw [travel, h]; split_ifs <;> simp

/-- And towards one it does so wherever it comes from. -/
theorem travel_to_conserved (d : ℂ) (p J K : Vec) (m : ℝ) (h : dot K p = 0) : dot (travel d p m J) K = -I * d * dot J K := by
  rw [travel, dot_smul_left]
  split_ifs
  · rfl
  · rw [dot_add_left, dot_smul_left, dot_comm p K, h, mul_zero, add_zero]

end QMKitChecks.Polarisation
