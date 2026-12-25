/-
The two loops in `Hydrogen.radial` give the radial waves of hydrogen: they solve the radial equation with the energies of `energy`, are normalised, and are
orthogonal for different `n`.
-/
import QMKitChecks.Oscillator
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Topology.Algebra.Polynomial

/-!
# The radial waves of hydrogen

`Hydrogen.radial` in `python/qmkit/hydrogen.py` builds a wave in two loops. The first multiplies `ρ^l` together with the factors of the norm (`lead`), the second
climbs from one Laguerre
polynomial to the next, `n - l - 1` times (`climb`). `radial` is what comes out, with `ρ = 2r/na`. The code also moves the size of its numbers into an exponent on
the way, which changes
nothing in exact arithmetic and is left out here.

* `solves` : for every `n > l` and `r > 0` it solves the radial Schrödinger equation with the energy `-kZ/2an²`.
* `continuous` : it is continuous, at `r = 0` too, so it is not the other solution, which grows as `r^(-l-1)` there.
* `overlap` : `∫ R² r² dr = 1`, and waves of the same `l` and different `n` are orthogonal.

That there are no other levels is not proved. `r_matrix` adds up an integral on finitely many points, and what that leaves out has no bound here.
-/

open Real MeasureTheory Set Filter QMKitChecks.Oscillator

namespace QMKitChecks.Hydrogen

/-! ### What the code computes -/

/-- `now` after the first loop in `Hydrogen.radial`, turn `l` with `j = l`. -/
noncomputable def lead (n : ℕ) (ρ : ℝ) : ℕ → ℝ
  | 0 => 1
  | l + 1 => lead n ρ l * ρ / √(n * n - (l + 1) * (l + 1))

/-- `prev` and `now` after `q` turns of the second loop in `Hydrogen.radial`, which starts from `start`. -/
noncomputable def climb (l : ℕ) (ρ start : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, start)
  | q + 1 => ((climb l ρ start q).2, ((2 * q + 2 * l + 2 - ρ) * (climb l ρ start q).2 - (q + 2 * l + 1) * (climb l ρ start q).1) / (q + 1))

/-- `Hydrogen.a`, the Bohr radius of the atom. -/
noncomputable def bohr (Z m k hbar : ℝ) : ℝ := hbar * hbar / (m * k * Z)

/-- `Hydrogen.energy`. -/
noncomputable def energy (Z k a : ℝ) (n : ℕ) : ℝ := -k * Z / (2 * a * n * n)

/-- `Hydrogen.radial`. -/
noncomputable def radial (a : ℝ) (n l : ℕ) (r : ℝ) : ℝ :=
  √((2 / (n * a)) ^ 3 / 2) / n * ((climb l (2 * r / (n * a)) (lead n (2 * r / (n * a)) l) (n - l - 1)).2 * exp (-(2 * r / (n * a)) / 2))

/-! ### The Laguerre polynomials -/

/-- The polynomial that the second loop gives from 1. -/
noncomputable def lag (l q : ℕ) (ρ : ℝ) : ℝ := (climb l ρ 1 q).2

/-- The one below it, 0 at the start. -/
noncomputable def low (l q : ℕ) (ρ : ℝ) : ℝ := (climb l ρ 1 q).1

/-- The slope of `lag`: minus the sum of all the polynomials below. -/
noncomputable def fall (l : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | q + 1, ρ => fall l q ρ - lag l q ρ

lemma climb_start (l : ℕ) (ρ s : ℝ) (q : ℕ) : climb l ρ s q = (s * low l q ρ, s * lag l q ρ) := by
  induction q with
  | zero => simp [climb, low, lag]
  | succ q ih =>
    rw [climb, ih]
    simp only [low, lag, climb, Prod.mk.injEq, true_and]
    ring

lemma lag_succ (l q : ℕ) (ρ : ℝ) : (q + 1) * lag l (q + 1) ρ = (2 * q + 2 * l + 2 - ρ) * lag l q ρ - (q + 2 * l + 1) * low l q ρ := by
  rw [lag, climb, low, lag]
  field_simp

lemma low_succ (l q : ℕ) (ρ : ℝ) : low l (q + 1) ρ = lag l q ρ := rfl

lemma fall_eq (l q : ℕ) (ρ : ℝ) : ρ * fall l q ρ = q * lag l q ρ - (q + 2 * l + 1) * low l q ρ := by
  induction q with
  | zero => simp [fall, low, climb]
  | succ q ih =>
    have := lag_succ l q ρ
    rw [fall, low_succ]
    push_cast
    linear_combination ih - this

lemma lag_slope (l q : ℕ) (ρ : ℝ) : HasDerivAt (lag l q) (fall l q ρ) ρ ∧ HasDerivAt (fun ρ => (q + 2 * l + 1) * low l q ρ)
    ((q + 2 * l + 1) * (fall l q ρ + low l q ρ)) ρ := by
  induction q with
  | zero =>
    have e1 : lag l 0 = fun _ => 1 := rfl
    have e2 : low l 0 = fun _ => 0 := rfl
    simp only [e1, e2, fall, mul_zero, add_zero, hasDerivAt_const, and_self]
  | succ q ih =>
    constructor
    · have e : lag l (q + 1) = fun ρ => ((2 * q + 2 * l + 2 - ρ) * lag l q ρ - (q + 2 * l + 1) * low l q ρ) / (q + 1) := rfl
      rw [e]
      refine ((((hasDerivAt_id' ρ).const_sub (2 * q + 2 * l + 2 : ℝ)).fun_mul ih.1).fun_sub ih.2 |>.div_const _).congr_deriv ?_
      have hq := fall_eq l q ρ
      have hn : (q : ℝ) + 1 ≠ 0 := by positivity
      rw [fall]
      field_simp
      linear_combination -hq
    · refine (ih.1.const_mul _).congr_deriv ?_
      rw [fall, low_succ]
      ring

lemma fall_slope (l q : ℕ) {ρ : ℝ} (h : ρ ≠ 0) : HasDerivAt (fall l q) (-((2 * l + 2 - ρ) * fall l q ρ + q * lag l q ρ) / ρ) ρ := by
  have e : fall l q =ᶠ[nhds ρ] fun ρ => (q * lag l q ρ - (q + 2 * l + 1) * low l q ρ) / ρ := by
    filter_upwards [eventually_ne_nhds h] with x hx
    rw [eq_div_iff hx, mul_comm, fall_eq]
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  refine ((((lag_slope l q ρ).1.const_mul (q : ℝ)).fun_sub (lag_slope l q ρ).2).fun_div (hasDerivAt_id' ρ) h).congr_deriv ?_
  have := fall_eq l q ρ
  field_simp
  linear_combination (1 - ρ) * this

lemma polys (l q : ℕ) : Poly (low l q) ∧ Poly (lag l q) ∧ Poly (fall l q) := by
  induction q with
  | zero => exact ⟨.const 0, .const 1, .const 0⟩
  | succ q ih =>
    refine ⟨ih.2.1, ?_, ih.2.2.sub ih.2.1⟩
    have e : lag l (q + 1) = fun ρ => ((2 * q + 2 * l + 2 : ℝ) - ρ) * lag l q ρ * ((q : ℝ) + 1)⁻¹ - ((q + 2 * l + 1 : ℝ) * low l q ρ) * ((q : ℝ) + 1)⁻¹ := by
      funext ρ
      have := lag_succ l q ρ
      field_simp
      linear_combination this
    rw [e]
    exact ((((Poly.const _).sub .id).mul ih.2.1).mul (.const _)).sub (((Poly.const _).mul ih.1).mul (.const _))

/-! ### The wave and its slope -/

/-- The wave as a function of `ρ`, without its constant. -/
noncomputable def wave (l q : ℕ) (ρ : ℝ) : ℝ := ρ ^ l * lag l q ρ * exp (-ρ / 2)

/-- `ρ` times its slope. -/
noncomputable def lift (l q : ℕ) (ρ : ℝ) : ℝ := ρ ^ l * (l * lag l q ρ + ρ * fall l q ρ - ρ * (1 / 2 * lag l q ρ)) * exp (-ρ / 2)

lemma half_exp (ρ : ℝ) : HasDerivAt (fun ρ => exp (-ρ / 2)) (-(1 / 2) * exp (-ρ / 2)) ρ :=
  ((hasDerivAt_id' ρ).fun_neg.div_const 2).exp.congr_deriv (by ring)

lemma pow_slope (l : ℕ) {ρ : ℝ} (h : ρ ≠ 0) : HasDerivAt (fun ρ : ℝ => ρ ^ l) (l * ρ ^ l / ρ) ρ := by
  refine (hasDerivAt_pow l ρ).congr_deriv ?_
  cases l with
  | zero => simp
  | succ l => rw [Nat.add_sub_cancel, pow_succ]; field_simp

lemma wave_slope (l q : ℕ) {ρ : ℝ} (h : ρ ≠ 0) : HasDerivAt (wave l q) (lift l q ρ / ρ) ρ := by
  refine (((pow_slope l h).fun_mul (lag_slope l q ρ).1).fun_mul (half_exp ρ)).congr_deriv ?_
  rw [lift]
  field_simp
  ring

lemma lift_slope (l q : ℕ) {ρ : ℝ} (h : ρ ≠ 0) :
    HasDerivAt (lift l q) ((-lift l q ρ + (l * (l + 1) + ρ ^ 2 / 4 - (q + l + 1) * ρ) * wave l q ρ) / ρ) ρ := by
  have hl := (lag_slope l q ρ).1
  have hf := fall_slope l q h
  refine (((pow_slope l h).fun_mul (((hl.const_mul (l : ℝ)).fun_add ((hasDerivAt_id' ρ).fun_mul hf)).fun_sub
    ((hasDerivAt_id' ρ).fun_mul (hl.const_mul (1 / 2 : ℝ))))).fun_mul (half_exp ρ)).congr_deriv ?_
  rw [lift, wave]
  field_simp
  ring

/-! ### The constants -/

lemma lead_eq (n l : ℕ) (ρ : ℝ) : lead n ρ l = ρ ^ l * lead n 1 l := by
  induction l with
  | zero => simp [lead]
  | succ l ih => rw [lead, lead, ih]; ring

/-- The first loop puts in the factorials: its factors, squared, are `n (n - l - 1)!/(n + l)!`. -/
lemma lead_sq {n l : ℕ} (h : l < n) : lead n 1 l ^ 2 * (n + l).factorial = n * (n - l - 1).factorial := by
  induction l with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp only [lead, add_zero, Nat.sub_zero, Nat.add_sub_cancel, one_pow, one_mul, Nat.factorial_succ]
    push_cast; ring
  | succ l ih =>
    have ih := ih (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, n = l + 2 + k := ⟨n - (l + 2), by omega⟩
    have e : ((l + 2 + k : ℕ) : ℝ) * (l + 2 + k : ℕ) - (l + 1) * (l + 1) = (k + 1) * (2 * l + 3 + k) := by push_cast; ring
    rw [lead, e, div_pow, sq_sqrt (by positivity)]
    rw [show l + 2 + k - l - 1 = k + 1 by omega, Nat.factorial_succ] at ih
    rw [show l + 2 + k - (l + 1) - 1 = k by omega, show l + 2 + k + (l + 1) = l + 2 + k + l + 1 by omega, Nat.factorial_succ]
    push_cast at ih ⊢
    field_simp
    linear_combination (2 * (l : ℝ) + 3 + k) * ih

/-- The constant in front of `wave`. -/
noncomputable def size (a : ℝ) (n l : ℕ) : ℝ := √((2 / (n * a)) ^ 3 / 2) / n * lead n 1 l

lemma radial_eq (a : ℝ) (n l : ℕ) (r : ℝ) : radial a n l r = size a n l * wave l (n - l - 1) (2 / (n * a) * r) := by
  rw [radial, climb_start, lead_eq, size, wave, show 2 * r / (n * a) = 2 / (n * a) * r by ring]
  ring

/-! ### The equation -/

lemma radial_slope {a : ℝ} (ha : 0 < a) {n l : ℕ} (h : l < n) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radial a n l) (size a n l * lift l (n - l - 1) (2 / (n * a) * r) / r) r ∧
    HasDerivAt (fun r => size a n l * lift l (n - l - 1) (2 / (n * a) * r) / r)
      (-2 * (size a n l * lift l (n - l - 1) (2 / (n * a) * r) / r) / r + (l * (l + 1) / r ^ 2 + 1 / (n * a) ^ 2 - 2 / (a * r)) * radial a n l r) r := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hq : ((n - l - 1 : ℕ) : ℝ) = n - l - 1 := by rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  set β := 2 / (n * a) with hβ
  have hb : 0 < β := by positivity
  have hd : HasDerivAt (fun r => β * r) β r := by simpa using (hasDerivAt_id' r).const_mul β
  have h0 : β * r ≠ 0 := by positivity
  have h1 : HasDerivAt (fun r => wave l (n - l - 1) (β * r)) (lift l (n - l - 1) (β * r) / (β * r) * β) r :=
    HasDerivAt.comp (h := fun r => β * r) r (wave_slope l (n - l - 1) h0) hd
  have h2 := HasDerivAt.comp (h := fun r => β * r) r (lift_slope l (n - l - 1) h0) hd
  constructor
  · rw [show radial a n l = fun r => size a n l * wave l (n - l - 1) (β * r) from funext (radial_eq a n l)]
    refine (h1.const_mul _).congr_deriv ?_
    field_simp
  · refine ((HasDerivAt.const_mul (size a n l) h2).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv ?_
    simp only [Function.comp_apply]
    rw [radial_eq, ← hβ, hq, show 1 / (n * a) ^ 2 = β ^ 2 / 4 by rw [hβ]; field_simp; norm_num, show 2 / (a * r) = n * β / r by rw [hβ]; field_simp]
    field_simp
    ring

/-- **The two loops give the radial waves of hydrogen.** For every `n > l`, `R = radial a n l` has a slope and a curvature at every `r > 0`, and
`-(ħ²/2m)(R'' + 2R'/r - l(l + 1)R/r²) - (kZ/r) R = Eₙ R`, with the Bohr radius and the energy that the code works out. -/
theorem solves {Z m k hbar : ℝ} (hZ : 0 < Z) (hm : 0 < m) (hk : 0 < k) (hh : 0 < hbar) {n l : ℕ} (h : l < n) :
    ∃ slope curve : ℝ → ℝ, ∀ r, 0 < r →
      HasDerivAt (radial (bohr Z m k hbar) n l) (slope r) r ∧ HasDerivAt slope (curve r) r ∧
      -(hbar ^ 2 / (2 * m)) * (curve r + 2 * slope r / r - l * (l + 1) * radial (bohr Z m k hbar) n l r / r ^ 2) - k * Z / r * radial (bohr Z m k hbar) n l r
        = energy Z k (bohr Z m k hbar) n * radial (bohr Z m k hbar) n l r := by
  have ha : 0 < bohr Z m k hbar := by unfold bohr; positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨_, _, fun r hr => ⟨(radial_slope ha h hr).1, (radial_slope ha h hr).2, ?_⟩⟩
  have e : hbar ^ 2 = bohr Z m k hbar * (m * k * Z) := by unfold bohr; field_simp
  rw [energy, e]
  generalize bohr Z m k hbar = a at *
  field_simp
  ring

/-! ### The integrals -/

lemma poly_pow (l : ℕ) : Poly fun x => x ^ l := ⟨.X ^ l, by simp⟩

lemma poly_cont {f : ℝ → ℝ} (hf : Poly f) : Continuous f := by
  obtain ⟨P, hP⟩ := hf
  rw [show f = fun x => P.eval x from funext hP]
  exact P.continuous

lemma poly_scale {f : ℝ → ℝ} (hf : Poly f) (b : ℝ) : Poly fun x => f (b * x) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P.comp (.C b * .X), fun x => by simp [hP]⟩

/-- A polynomial that fades exponentially can be integrated over all radii. -/
lemma poly_int {f : ℝ → ℝ} (hf : Poly f) {b : ℝ} (hb : 0 < b) : IntegrableOn (fun x => f x * exp (-b * x)) (Ioi 0) := by
  obtain ⟨P, hP⟩ := hf
  simp_rw [hP, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine integrable_finsetSum _ fun i _ => ?_
  have := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := (i : ℝ)) (by linarith [i.cast_nonneg (α := ℝ)]) one_pos hb).const_mul (P.coeff i)
  simpa [rpow_natCast, mul_assoc] using this

/-- What starts at 0 and fades away has a slope that adds up to 0. -/
lemma no_net {f f' : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x) (hc : Continuous f) (h0 : f 0 = 0) (hi : IntegrableOn f (Ioi 0))
    (hi' : IntegrableOn f' (Ioi 0)) :
    ∫ x in Ioi 0, f' x = 0 := by
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (f' x) x := fun x hx => hd x hx
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hd hi' (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hd hi' hi), h0, sub_zero]

/-- The weight under which the polynomials of one `l` are orthogonal. -/
noncomputable def weight (l : ℕ) (ρ : ℝ) : ℝ := ρ ^ (2 * l + 1) * exp (-1 * ρ)

lemma weight_int (l : ℕ) {f : ℝ → ℝ} (hf : Poly f) : IntegrableOn (fun ρ => f ρ * weight l ρ) (Ioi 0) := by
  convert poly_int (hf.mul (poly_pow (2 * l + 1))) one_pos using 2 with ρ
  rw [weight]; ring

lemma lag_apart (l : ℕ) {p q : ℕ} (h : p ≠ q) : ∫ ρ in Ioi 0, lag l p ρ * lag l q ρ * weight l ρ = 0 := by
  obtain ⟨-, lp, fp⟩ := polys l p
  obtain ⟨-, lq, fq⟩ := polys l q
  have hw : Poly fun ρ => ρ ^ (2 * l + 2) * (fall l p ρ * lag l q ρ - lag l p ρ * fall l q ρ) := (poly_pow _).mul ((fp.mul lq).sub (lp.mul fq))
  have hd (ρ : ℝ) (hρ : 0 < ρ) : HasDerivAt (fun ρ => ρ ^ (2 * l + 2) * (fall l p ρ * lag l q ρ - lag l p ρ * fall l q ρ) * exp (-1 * ρ))
      (((q : ℝ) - p) * (lag l p ρ * lag l q ρ * weight l ρ)) ρ := by
    have he : HasDerivAt (fun ρ : ℝ => exp (-1 * ρ)) (-exp (-1 * ρ)) ρ := ((hasDerivAt_id' ρ).const_mul (-1 : ℝ)).exp.congr_deriv (by ring)
    refine (((pow_slope (2 * l + 2) hρ.ne').fun_mul (((fall_slope l p hρ.ne').fun_mul (lag_slope l q ρ).1).fun_sub
      ((lag_slope l p ρ).1.fun_mul (fall_slope l q hρ.ne')))).fun_mul he).congr_deriv ?_
    rw [weight, show ρ ^ (2 * l + 2) = ρ ^ (2 * l + 1) * ρ from pow_succ _ _]
    push_cast
    field_simp
    ring
  have := no_net hd (by have := poly_cont hw; fun_prop) (by simp) (poly_int hw one_pos) ((weight_int l (lp.mul lq)).const_mul _)
  rw [integral_const_mul] at this
  have hn : (q : ℝ) - p ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h.symm)
  simpa [hn] using this

lemma low_apart (l p q : ℕ) (h : p + 1 ≠ q) : ∫ ρ in Ioi 0, lag l p ρ * low l q ρ * weight l ρ = 0 := by
  cases q with
  | zero => simp [low, climb]
  | succ q => simpa only [low_succ] using lag_apart l (by omega)

/-- `ρ` between two polynomials, from the recurrence. -/
lemma ladder (l p q : ℕ) : ∫ ρ in Ioi 0, ρ * (lag l p ρ * lag l q ρ) * weight l ρ = (2 * q + 2 * l + 2) * (∫ ρ in Ioi 0, lag l p ρ * lag l q ρ * weight l ρ)
    - (q + 2 * l + 1) * (∫ ρ in Ioi 0, lag l p ρ * low l q ρ * weight l ρ) - (q + 1) * ∫ ρ in Ioi 0, lag l p ρ * lag l (q + 1) ρ * weight l ρ := by
  have i1 := (weight_int l ((polys l p).2.1.mul (polys l q).2.1)).const_mul (2 * q + 2 * l + 2 : ℝ)
  have i2 := (weight_int l ((polys l p).2.1.mul (polys l q).1)).const_mul (q + 2 * l + 1 : ℝ)
  have i3 := (weight_int l ((polys l p).2.1.mul (polys l (q + 1)).2.1)).const_mul (q + 1 : ℝ)
  have i12 : IntegrableOn (fun ρ => (2 * q + 2 * l + 2) * (lag l p ρ * lag l q ρ * weight l ρ) - (q + 2 * l + 1) * (lag l p ρ * low l q ρ * weight l ρ)) (Ioi 0)
      := i1.sub i2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 i2, ← integral_sub i12 i3]
  congr 1 with ρ
  linear_combination (lag l p ρ * weight l ρ) * lag_succ l q ρ

lemma lag_size (l q : ℕ) : (q.factorial : ℝ) * ∫ ρ in Ioi 0, lag l q ρ * lag l q ρ * weight l ρ = (q + 2 * l + 1).factorial := by
  induction q with
  | zero =>
    have := integral_rpow_mul_exp_neg_mul_Ioi (a := ((2 * l + 1 : ℕ) : ℝ) + 1) (r := 1) (by positivity) one_pos
    rw [add_sub_cancel_right, Gamma_nat_eq_factorial, div_one, one_rpow, one_mul] at this
    simp only [rpow_natCast] at this
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, ← this]
    congr 1 with ρ
    simp [lag, climb, weight]
  | succ q ih =>
    have h1 := ladder l (q + 1) q
    have h2 := ladder l q (q + 1)
    have hs (f : ℝ → ℝ) : ∫ ρ in Ioi 0, f ρ * (lag l (q + 1) ρ * lag l q ρ) * weight l ρ = ∫ ρ in Ioi 0, f ρ * (lag l q ρ * lag l (q + 1) ρ) * weight l ρ := by
      simp_rw [mul_comm (lag l (q + 1) _)]
    rw [hs fun ρ => ρ, lag_apart l (by omega : q + 1 ≠ q), low_apart l (q + 1) q (by omega)] at h1
    rw [lag_apart l (by omega : q ≠ q + 1), lag_apart l (by omega : q ≠ q + 1 + 1)] at h2
    simp only [low_succ] at h2
    rw [h1] at h2
    push_cast at h2
    rw [Nat.factorial_succ, show q + 1 + 2 * l + 1 = (q + 2 * l + 1) + 1 by omega, Nat.factorial_succ]
    push_cast
    linear_combination (-(q.factorial : ℝ)) * h2 + ((q : ℝ) + 2 * l + 2) * ih

/-- The norm of `wave` in `ρ`: one more factor `ρ` than the weight. -/
lemma wave_size (l q : ℕ) : (q.factorial : ℝ) * ∫ ρ in Ioi 0, wave l q ρ * wave l q ρ * ρ ^ 2 = 2 * (q + l + 1) * (q + 2 * l + 1).factorial := by
  have h := ladder l q q
  rw [lag_apart l (by omega : q ≠ q + 1), low_apart l q q (by omega)] at h
  have e : ∀ ρ, wave l q ρ * wave l q ρ * ρ ^ 2 = ρ * (lag l q ρ * lag l q ρ) * weight l ρ := fun ρ => by
    have : exp (-1 * ρ) = exp (-ρ / 2) * exp (-ρ / 2) := by rw [← exp_add]; ring_nf
    rw [wave, weight, this, show ρ ^ (2 * l + 1) = ρ ^ l * ρ ^ l * ρ by rw [pow_succ, two_mul, pow_add]]
    ring
  simp_rw [e]
  rw [h, ← lag_size]
  ring

/-- The wave, and `r` times its slope, are a polynomial times `exp (-r/na)`. -/
lemma radial_form (a : ℝ) (n l : ℕ) : ∃ f g : ℝ → ℝ, Poly f ∧ Poly g ∧ (∀ r, radial a n l r = f r * exp (-(1 / (n * a)) * r)) ∧
    ∀ r, size a n l * lift l (n - l - 1) (2 / (n * a) * r) = g r * exp (-(1 / (n * a)) * r) := by
  obtain ⟨-, hl, hf⟩ := polys l (n - l - 1)
  have he (r : ℝ) : exp (-(2 / (n * a) * r) / 2) = exp (-(1 / (n * a)) * r) := by congr 1; ring
  refine ⟨_, _, (Poly.const (size a n l)).mul (poly_scale ((poly_pow l).mul hl) (2 / (n * a))),
    (Poly.const (size a n l)).mul (poly_scale ((poly_pow l).mul ((((Poly.const l).mul hl).sub ((Poly.id.mul ((Poly.const (1 / 2)).mul hl)).sub (Poly.id.mul hf)))))
      (2 / (n * a))), fun r => ?_, fun r => ?_⟩
  · rw [radial_eq, wave, he]; ring
  · rw [lift, he]; ring

/-- **The wave is continuous everywhere, at `r = 0` too.** -/
theorem continuous (a : ℝ) (n l : ℕ) : Continuous (radial a n l) := by
  obtain ⟨f, -, hf, -, h, -⟩ := radial_form a n l
  rw [funext h]
  have := poly_cont hf
  fun_prop

/-- The integrals below have a value: they are not 0 for want of one. -/
theorem overlap_integrable {a : ℝ} (ha : 0 < a) {n₁ n₂ : ℕ} (l : ℕ) (h₁ : l < n₁) (h₂ : l < n₂) :
    IntegrableOn (fun r => radial a n₁ l r * radial a n₂ l r * r ^ 2) (Ioi 0) := by
  have p1 : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
  have p2 : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
  obtain ⟨f, -, hf, -, e, -⟩ := radial_form a n₁ l
  obtain ⟨g, -, hg, -, e', -⟩ := radial_form a n₂ l
  convert poly_int ((hf.mul hg).mul (poly_pow 2)) (b := 1 / (n₁ * a) + 1 / (n₂ * a)) (by positivity) using 2 with r
  rw [e, e', neg_add, add_mul, exp_add]
  ring

/-- **`∫ R² r² dr = 1`, and waves with the same `l` and different `n` are orthogonal.** -/
theorem overlap {a : ℝ} (ha : 0 < a) {n₁ n₂ l : ℕ} (h₁ : l < n₁) (h₂ : l < n₂) :
    ∫ r in Ioi 0, radial a n₁ l r * radial a n₂ l r * r ^ 2 = if n₁ = n₂ then 1 else 0 := by
  have p1 : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
  have p2 : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
  split_ifs with h
  · subst h
    set β := 2 / (n₁ * a) with hβ
    have hb : 0 < β := by positivity
    have e : ∀ r, radial a n₁ l r * radial a n₁ l r * r ^ 2
        = size a n₁ l ^ 2 / β ^ 2 * (fun ρ => wave l (n₁ - l - 1) ρ * wave l (n₁ - l - 1) ρ * ρ ^ 2) (β * r) := fun r => by
      simp only [radial_eq, ← hβ]
      field_simp
    rw [integral_congr_ae (Eventually.of_forall e), integral_const_mul,
      integral_comp_mul_left_Ioi (fun ρ => wave l (n₁ - l - 1) ρ * wave l (n₁ - l - 1) ρ * ρ ^ 2) _ hb, mul_zero, smul_eq_mul]
    have hs := wave_size l (n₁ - l - 1)
    have hc := lead_sq h₁
    have hq : ((n₁ - l - 1 : ℕ) : ℝ) = n₁ - l - 1 := by rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
    rw [show n₁ - l - 1 + 2 * l + 1 = n₁ + l by omega, hq] at hs
    have f1 : ((n₁ - l - 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have f2 : ((n₁ + l).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hsize : size a n₁ l ^ 2 = β ^ 3 / 2 / n₁ ^ 2 * lead n₁ 1 l ^ 2 := by
      rw [size, ← hβ, mul_pow, div_pow, sq_sqrt (by positivity)]
    rw [hsize]
    set I := ∫ ρ in Ioi 0, wave l (n₁ - l - 1) ρ * wave l (n₁ - l - 1) ρ * ρ ^ 2
    have hI : I = 2 * n₁ * (n₁ + l).factorial / (n₁ - l - 1).factorial := by
      rw [eq_div_iff f1, mul_comm, hs]; ring
    rw [hI, show lead n₁ 1 l ^ 2 = n₁ * (n₁ - l - 1).factorial / (n₁ + l).factorial by rw [eq_div_iff f2, hc]]
    field_simp
  · obtain ⟨f, g, hf, hg, e, eg⟩ := radial_form a n₁ l
    obtain ⟨f', g', hf', hg', e', eg'⟩ := radial_form a n₂ l
    have hb : 0 < 1 / (n₁ * a) + 1 / (n₂ * a) := by positivity
    have hw : Poly fun r => r * (g r * f' r - f r * g' r) := Poly.id.mul ((hg.mul hf').sub (hf.mul hg'))
    have hd (r : ℝ) (hr : 0 < r) : HasDerivAt (fun r => r * (g r * f' r - f r * g' r) * exp (-(1 / (n₁ * a) + 1 / (n₂ * a)) * r))
        ((1 / (n₁ * a) ^ 2 - 1 / (n₂ * a) ^ 2) * (radial a n₁ l r * radial a n₂ l r * r ^ 2)) r := by
      obtain ⟨s1, c1⟩ := radial_slope ha h₁ hr
      obtain ⟨s2, c2⟩ := radial_slope ha h₂ hr
      have := (hasDerivAt_pow 2 r).fun_mul ((c1.fun_mul s2).fun_sub (s1.fun_mul c2))
      refine (this.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [eventually_ne_nhds hr.ne'] with x hx
        rw [eg, eg', e, e', neg_add, add_mul, exp_add]
        field_simp
      · field_simp
        ring
    have := no_net hd (by have := poly_cont hw; fun_prop) (by simp) (poly_int hw hb) ((overlap_integrable ha l h₁ h₂).const_mul _)
    rw [integral_const_mul] at this
    refine (mul_eq_zero.1 this).resolve_left ?_
    intro heq
    apply h
    rw [sub_eq_zero] at heq
    have : (n₁ * a) ^ 2 = (n₂ * a) ^ 2 := by rwa [div_eq_div_iff (by positivity) (by positivity), one_mul, one_mul, eq_comm] at heq
    have := (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 this
    exact_mod_cast mul_right_cancel₀ ha.ne' this

end QMKitChecks.Hydrogen
