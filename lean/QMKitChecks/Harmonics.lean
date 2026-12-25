/-
The recurrence in `Hydrogen.polar` gives the angular waves: they solve Legendre's associated equation and are normalised, and the angular factors of
`position_matrix` follow from them.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The angular waves of hydrogen

`Hydrogen.polar` in `python/qmkit/hydrogen.py` goes up in `m` first (`first`) and then in `l` (`loop`), from two neighbours to the next. `polar` is what comes out,
as a function of
`u = cos θ`. The code also moves the size of its numbers into an exponent on the way, which changes nothing in exact arithmetic and is left out here.

* `solves` : for all `|m| ≤ l` it solves Legendre's associated equation between the poles.
* `continuous` : it is continuous up to the poles.
* `overlap` : `2π ∫ P² du = 1`, and waves of the same `m` and different `l` are orthogonal.
* `along`, `across`, `across'` : `cos θ` and `sin θ` times a wave, as sums of the waves next to it, with the factors and the signs that are written into
`position_matrix`.
* `position` : so the closed forms in `position_matrix` are the integrals of `x/r`, `y/r` and `z/r` over the sphere between any two states.

What `r_matrix` gives for the integral over `r` is a factor `R` here. It is a sum over finitely many points in the code, and what that leaves out has no bound here.
-/

open Real Set

namespace QMKitChecks.Harmonics

/-! ### What the code computes -/

/-- `s` in `Hydrogen.polar`, the sine of the angle. -/
noncomputable def sine (c : ℝ) : ℝ := √(max (1 - c * c) 0)

/-- `now` after `q` turns of the first loop in `Hydrogen.polar`. -/
noncomputable def first (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -first c k * sine c * √((2 * (k + 1) + 1) / (2 * (k + 1)))

/-- `back` in turn `j + 1` of the second loop. -/
noncomputable def back (q j : ℕ) : ℝ := √(((j : ℝ) ^ 2 - q * q) / (4 * j ^ 2 - 1))

/-- `prev` and `now` after `i` turns of the second loop. Turn `i + 1` has `j = q + i + 1`. -/
noncomputable def loop (q : ℕ) (c : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, first c q)
  | i + 1 => ((loop q c i).2, √((4 * ((q + i + 1 : ℕ) : ℝ) * (q + i + 1 : ℕ) - 1) / ((q + i + 1 : ℕ) * (q + i + 1 : ℕ) - q * q))
      * (c * (loop q c i).2 - back q (q + i) * (loop q c i).1))

/-- `Hydrogen.polar`, with the sign for `m < 0` at the end. -/
noncomputable def polar (l : ℕ) (m : ℤ) (c : ℝ) : ℝ :=
  if m < 0 ∧ m.natAbs % 2 = 1 then -((loop m.natAbs c (l - m.natAbs)).2 / √(4 * π)) else (loop m.natAbs c (l - m.natAbs)).2 / √(4 * π)

/-! ### The recurrence -/

lemma back_sq (q i : ℕ) : (4 * ((q : ℝ) + i) ^ 2 - 1) * back q (q + i) ^ 2 = ((q : ℝ) + i) ^ 2 - q * q := by
  rw [back]
  push_cast
  rcases Nat.eq_zero_or_pos (q + i) with h | h
  · obtain ⟨rfl, rfl⟩ : q = 0 ∧ i = 0 := by omega
    simp
  · have h1 : (1 : ℝ) ≤ q + i := by exact_mod_cast h
    have h2 : 0 < 4 * ((q : ℝ) + i) ^ 2 - 1 := by nlinarith
    have h3 : 0 ≤ ((q : ℝ) + i) ^ 2 - q * q := by
      have : 0 ≤ (q : ℝ) * i := by positivity
      nlinarith
    rw [sq_sqrt (by positivity)]
    field_simp

lemma back_zero (q : ℕ) : back q q = 0 := by rw [back, show (q : ℝ) ^ 2 - q * q = 0 by ring, zero_div, sqrt_zero]

lemma turn_pos (q i : ℕ) : 0 < 4 * ((q + i + 1 : ℕ) : ℝ) ^ 2 - 1 ∧ 0 < ((q + i + 1 : ℕ) : ℝ) ^ 2 - q * q := by
  push_cast
  have hq := q.cast_nonneg (α := ℝ)
  have hi := i.cast_nonneg (α := ℝ)
  constructor <;> nlinarith [mul_nonneg hq hi]

lemma back_pos (q i : ℕ) : 0 < back q (q + i + 1) := by
  obtain ⟨h1, h2⟩ := turn_pos q i
  exact sqrt_pos.2 (div_pos h2 h1)

/-- One turn of the second loop, read backwards. -/
lemma climb (q i : ℕ) (c : ℝ) : c * (loop q c i).2 = back q (q + i + 1) * (loop q c (i + 1)).2 + back q (q + i) * (loop q c i).1 := by
  obtain ⟨h1, h2⟩ := turn_pos q i
  have : back q (q + i + 1) * √((4 * ((q + i + 1 : ℕ) : ℝ) * (q + i + 1 : ℕ) - 1) / ((q + i + 1 : ℕ) * (q + i + 1 : ℕ) - q * q)) = 1 := by
    have h1' := h1.ne'
    have h2' := h2.ne'
    rw [back, ← sqrt_mul (div_pos h2 h1).le, mul_assoc 4, ← sq ((q + i + 1 : ℕ) : ℝ), div_mul_div_cancel₀ h1', div_self h2', sqrt_one]
  rw [loop]
  linear_combination (-(c * (loop q c i).2 - back q (q + i) * (loop q c i).1)) * this

/-- `(1 - u²)` times the slope of `now`, as the recurrence gives it. -/
noncomputable def flux (q i : ℕ) (c : ℝ) : ℝ := -(q + i) * c * (loop q c i).2 + (2 * (q + i) + 1) * (back q (q + i) * (loop q c i).1)

/-- `(1 - u²)` times the slope of `back · prev`. -/
noncomputable def under (q i : ℕ) (c : ℝ) : ℝ := (q + i) * c * (back q (q + i) * (loop q c i).1) - (2 * (q + i) - 1) * back q (q + i) ^ 2 * (loop q c i).2

lemma flux_succ (q i : ℕ) (c : ℝ) : back q (q + i + 1) * flux q (i + 1) c = (1 - c ^ 2) * (loop q c i).2 + c * flux q i c - under q i c := by
  have h := climb q i c
  have b1 := back_sq q i
  have b2 := back_sq q (i + 1)
  have hn : (2 * ((q : ℝ) + i) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [flux, flux, under, show (loop q c (i + 1)).1 = (loop q c i).2 from rfl]
  rw [← add_assoc] at b2 ⊢
  push_cast at b2 ⊢
  linear_combination (2 * ((q : ℝ) + i) + 1) * (q + i + 1) * c * h + (loop q c i).2 * b2 - (loop q c i).2 * b1

lemma under_succ (q i : ℕ) (c : ℝ) : under q (i + 1) c = back q (q + i + 1) * flux q i c := by
  have h := climb q i c
  rw [flux, under, show (loop q c (i + 1)).1 = (loop q c i).2 from rfl]
  rw [← add_assoc]
  push_cast
  linear_combination (2 * ((q : ℝ) + i) + 1) * back q (q + i + 1) * h

lemma inner {c : ℝ} (h : c ∈ Ioo (-1) 1) : 0 < 1 - c ^ 2 := by nlinarith [h.1, h.2]

lemma sine_sq {c : ℝ} (h : c ∈ Icc (-1) 1) : sine c ^ 2 = 1 - c ^ 2 := by
  have : 0 ≤ 1 - c * c := by nlinarith [h.1, h.2]
  rw [sine, max_eq_left this, sq_sqrt this]; ring

lemma sine_slope {c : ℝ} (h : c ∈ Ioo (-1) 1) : HasDerivAt sine (-c * sine c / (1 - c ^ 2)) c := by
  have h0 := inner h
  have e : sine =ᶠ[nhds c] fun c => √(1 - c * c) := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx
    rw [sine, max_eq_left (by nlinarith [hx.1, hx.2])]
  have hs : √(1 - c * c) ^ 2 = 1 - c ^ 2 := by rw [sq_sqrt (by nlinarith)]; ring
  have hp : 0 < √(1 - c * c) := sqrt_pos.2 (by nlinarith)
  refine ((((hasDerivAt_id' c).fun_mul (hasDerivAt_id' c)).const_sub 1).sqrt (by nlinarith) |>.congr_of_eventuallyEq e).congr_deriv ?_
  rw [e.self_of_nhds, ← hs]
  field_simp; ring

lemma first_slope {c : ℝ} (h : c ∈ Ioo (-1) 1) (q : ℕ) : HasDerivAt (fun c => first c q) (-q * c * first c q / (1 - c ^ 2)) c := by
  induction q with
  | zero => simpa [first] using hasDerivAt_const c (1 : ℝ)
  | succ q ih =>
    refine ((ih.fun_neg.fun_mul (sine_slope h)).mul_const (√((2 * (q + 1) + 1) / (2 * (q + 1))))).congr_deriv ?_
    rw [first]; push_cast; ring

lemma loop_slope {c : ℝ} (h : c ∈ Ioo (-1) 1) (q i : ℕ) : HasDerivAt (fun c => (loop q c i).2) (flux q i c / (1 - c ^ 2)) c
    ∧ HasDerivAt (fun c => back q (q + i) * (loop q c i).1) (under q i c / (1 - c ^ 2)) c := by
  have h0 := (inner h).ne'
  induction i with
  | zero =>
    constructor
    · refine (first_slope h q).congr_deriv ?_
      simp only [flux, loop, add_zero, Nat.cast_zero, mul_zero]
    · simp only [under, loop, add_zero, back_zero, zero_mul, mul_zero, hasDerivAt_const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, zero_div]
  | succ i ih =>
    have hb := (back_pos q i).ne'
    constructor
    · have e : (fun c => (loop q c (i + 1)).2) = fun c => (back q (q + i + 1))⁻¹ * (c * (loop q c i).2 - back q (q + i) * (loop q c i).1) := by
        funext x
        rw [climb]; field_simp; ring
      rw [e]
      refine ((((hasDerivAt_id' c).fun_mul ih.1).fun_sub ih.2).const_mul _).congr_deriv ?_
      have := flux_succ q i c
      field_simp
      linear_combination -this
    · refine (ih.1.const_mul (back q (q + (i + 1)))).congr_deriv ?_
      rw [under_succ, add_assoc]; ring

/-- What Legendre's equation is about: the slope of `flux`. -/
lemma flux_slope {c : ℝ} (h : c ∈ Ioo (-1) 1) (q i : ℕ) :
    HasDerivAt (flux q i) (-(((q : ℝ) + i) * (q + i + 1) - q ^ 2 / (1 - c ^ 2)) * (loop q c i).2) c := by
  obtain ⟨h1, h2⟩ := loop_slope h q i
  have h0 := (inner h).ne'
  refine ((((hasDerivAt_id' c).const_mul (-((q : ℝ) + i))).fun_mul h1).fun_add (h2.const_mul (2 * ((q : ℝ) + i) + 1))).congr_deriv ?_
  have hb := back_sq q i
  rw [flux, under]
  field_simp
  linear_combination (-(loop q c i).2) * hb

/-! ### The integrals -/

lemma sine_cont : Continuous sine := by unfold sine; fun_prop

lemma first_cont (q : ℕ) : Continuous fun c => first c q := by
  induction q with
  | zero => exact continuous_const
  | succ q ih => exact (ih.neg.mul sine_cont).mul continuous_const

lemma loop_cont (q i : ℕ) : (Continuous fun c => (loop q c i).1) ∧ Continuous fun c => (loop q c i).2 := by
  induction i with
  | zero => exact ⟨continuous_const, first_cont q⟩
  | succ i ih => exact ⟨ih.2, continuous_const.mul ((continuous_id.mul ih.2).sub (continuous_const.mul ih.1))⟩

lemma flux_cont (q i : ℕ) : Continuous (flux q i) := by
  have := (loop_cont q i).1
  have := (loop_cont q i).2
  unfold flux
  fun_prop

/-- Nothing flows out at the poles. -/
lemma flux_ends (q i : ℕ) {c : ℝ} (h : c ^ 2 = 1) : flux q i c = 0 ∧ under q i c = 0 := by
  induction i with
  | zero =>
    have : (q : ℝ) * first c q = 0 := by
      cases q with
      | zero => simp
      | succ q => rw [first, sine, show 1 - c * c = 0 by rw [← sq, h, sub_self]]; simp
    simp only [flux, under, loop, add_zero, back_zero, Nat.cast_zero, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        and_true]
    linear_combination -c * this
  | succ i ih =>
    have := flux_succ q i c
    rw [ih.1, ih.2, h] at this
    refine ⟨?_, by rw [under_succ, ih.1, mul_zero]⟩
    simpa [(back_pos q i).ne'] using this

lemma flux_one (q i : ℕ) : flux q i 1 = 0 := (flux_ends q i (by norm_num)).1

lemma flux_neg_one (q i : ℕ) : flux q i (-1) = 0 := (flux_ends q i (by norm_num)).1

lemma cont_int {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f MeasureTheory.volume (-1) 1 := hf.intervalIntegrable _ _

/-- Different `l` with the same `m`: orthogonal. -/
lemma apart (q : ℕ) {i j : ℕ} (hij : i ≠ j) : ∫ c in (-1)..1, (loop q c i).2 * (loop q c j).2 = 0 := by
  have ci := (loop_cont q i).2
  have cj := (loop_cont q j).2
  have hd (c : ℝ) (h : c ∈ Ioo (-1) 1) : HasDerivAt (fun c => flux q i c * (loop q c j).2 - (loop q c i).2 * flux q j c)
      (((q + j : ℝ) * (q + j + 1) - (q + i) * (q + i + 1)) * ((loop q c i).2 * (loop q c j).2)) c := by
    have h0 := (inner h).ne'
    refine (((flux_slope h q i).fun_mul (loop_slope h q j).1).fun_sub ((loop_slope h q i).1.fun_mul (flux_slope h q j))).congr_deriv ?_
    field_simp; ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (((flux_cont q i).mul cj).sub (ci.mul (flux_cont q j))).continuousOn hd ((cont_int (ci.mul cj)).const_mul _)
  rw [intervalIntegral.integral_const_mul] at this
  simp only [Pi.sub_apply, Pi.mul_apply, flux_one, flux_neg_one, zero_mul, mul_zero, sub_zero] at this
  refine (mul_eq_zero.1 this).resolve_left fun hz => hij ?_
  have : ((j : ℝ) - i) * (2 * q + i + j + 1) = 0 := by linear_combination hz
  have := (mul_eq_zero.1 this).resolve_right (by positivity)
  exact_mod_cast (sub_eq_zero.1 this).symm

lemma below (q i j : ℕ) (h : j + 1 ≠ i) : ∫ c in (-1)..1, (loop q c j).2 * (loop q c i).1 = 0 := by
  cases i with
  | zero => simp [loop]
  | succ i => exact apart q (by omega)

/-- `u` between two members, from the recurrence. -/
lemma ladder (q i j : ℕ) : ∫ c in (-1)..1, c * ((loop q c i).2 * (loop q c j).2)
    = back q (q + j + 1) * (∫ c in (-1)..1, (loop q c i).2 * (loop q c (j + 1)).2) + back q (q + j) * ∫ c in (-1)..1, (loop q c i).2 * (loop q c j).1 := by
  have := (loop_cont q i).2
  have := (loop_cont q (j + 1)).2
  have := (loop_cont q j).1
  have i1 : IntervalIntegrable (fun c => back q (q + j + 1) * ((loop q c i).2 * (loop q c (j + 1)).2)) MeasureTheory.volume (-1) 1 := cont_int (by fun_prop)
  have i2 : IntervalIntegrable (fun c => back q (q + j) * ((loop q c i).2 * (loop q c j).1)) MeasureTheory.volume (-1) 1 := cont_int (by fun_prop)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 i2]
  congr 1 with c
  linear_combination (loop q c i).2 * climb q j c

lemma first_size (q : ℕ) : ∫ c in (-1)..1, first c q * first c q = 2 := by
  induction q with
  | zero => simp [first]; norm_num
  | succ q ih =>
    have hc := first_cont q
    have hd (c : ℝ) (h : c ∈ Ioo (-1) 1) : HasDerivAt (fun c => c * (1 - c ^ 2) * (first c q * first c q))
        ((2 * q + 3) * ((1 - c ^ 2) * (first c q * first c q)) - (2 * q + 2) * (first c q * first c q)) c := by
      have h0 := (inner h).ne'
      refine (((hasDerivAt_id' c).fun_mul ((hasDerivAt_pow 2 c).const_sub 1)).fun_mul ((first_slope h q).fun_mul (first_slope h q))).congr_deriv ?_
      push_cast
      field_simp; ring
    have i1 : IntervalIntegrable (fun c => (2 * (q : ℝ) + 3) * ((1 - c ^ 2) * (first c q * first c q))) MeasureTheory.volume (-1) 1 := cont_int (by fun_prop)
    have i2 : IntervalIntegrable (fun c => (2 * (q : ℝ) + 2) * (first c q * first c q)) MeasureTheory.volume (-1) 1 := cont_int (by fun_prop)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1) (by fun_prop) hd (i1.sub i2)
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih] at this
    have e : EqOn (fun c => first c (q + 1) * first c (q + 1)) (fun c => (2 * q + 3) / (2 * (q + 1)) * ((1 - c ^ 2) * (first c q * first c q))) (uIcc (-1) 1) := by
      intro c hc
      rw [uIcc_of_le (by norm_num)] at hc
      have hs : √((2 * ((q : ℝ) + 1) + 1) / (2 * (q + 1))) ^ 2 = (2 * q + 3) / (2 * (q + 1)) := by rw [sq_sqrt (by positivity)]; ring
      simp only [first]
      rw [← sine_sq hc, ← hs]; ring
    rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul]
    norm_num at this
    generalize ∫ c in (-1)..1, (1 - c ^ 2) * (first c q * first c q) = J at *
    field_simp
    linear_combination this

lemma size (q i : ℕ) : ∫ c in (-1)..1, (loop q c i).2 * (loop q c i).2 = 2 := by
  induction i with
  | zero => exact first_size q
  | succ i ih =>
    have h1 := ladder q (i + 1) i
    have h2 := ladder q i (i + 1)
    have hs : ∫ c in (-1)..1, c * ((loop q c (i + 1)).2 * (loop q c i).2) = ∫ c in (-1)..1, c * ((loop q c i).2 * (loop q c (i + 1)).2) := by
      simp_rw [mul_comm (loop q _ (i + 1)).2]
    rw [below q i (i + 1) (by omega), mul_zero, add_zero, hs] at h1
    rw [apart q (by omega : i ≠ i + 1 + 1), mul_zero, zero_add] at h2
    change _ = _ * (∫ c in (-1)..1, (loop q c i).2 * (loop q c i).2) at h2
    rw [ih, ← add_assoc] at h2
    exact mul_left_cancel₀ (back_pos q i).ne' (h1.symm.trans h2)

/-! ### The waves of `polar` -/

/-- The sign that the code puts in for `m < 0`, `(-1)^m` there and 1 elsewhere. -/
def sgn (m : ℤ) : ℝ := if m < 0 ∧ m.natAbs % 2 = 1 then -1 else 1

lemma sgn_sq (m : ℤ) : sgn m * sgn m = 1 := by unfold sgn; split_ifs <;> norm_num

lemma polar_eq (l : ℕ) (m : ℤ) (c : ℝ) : polar l m c = sgn m / √(4 * π) * (loop m.natAbs c (l - m.natAbs)).2 := by
  rw [polar, sgn]; split_ifs <;> ring

/-- **The loops give the angular waves.** For all `|m| ≤ l`, `P = polar l m` has a slope at every `u` between -1 and 1, and
`((1 - u²) P')' + (l(l + 1) - m²/(1 - u²)) P = 0`, Legendre's associated equation. -/
theorem solves {l : ℕ} {m : ℤ} (h : m.natAbs ≤ l) : ∃ slope : ℝ → ℝ, ∀ u ∈ Ioo (-1 : ℝ) 1, HasDerivAt (polar l m) (slope u) u
    ∧ HasDerivAt (fun u => (1 - u ^ 2) * slope u) (-((l : ℝ) * (l + 1) - (m : ℝ) ^ 2 / (1 - u ^ 2)) * polar l m u) u := by
  have hm : ((m.natAbs : ℕ) : ℝ) ^ 2 = (m : ℝ) ^ 2 := by rw [← Int.cast_natCast (R := ℝ) m.natAbs, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  obtain ⟨i, rfl⟩ : ∃ i, l = m.natAbs + i := ⟨l - m.natAbs, by omega⟩
  have e : polar (m.natAbs + i) m = fun c => sgn m / √(4 * π) * (loop m.natAbs c i).2 := by
    funext c; rw [polar_eq, Nat.add_sub_cancel_left]
  rw [e]
  refine ⟨fun u => sgn m / √(4 * π) * (flux m.natAbs i u / (1 - u ^ 2)), fun u hu => ⟨(loop_slope hu _ i).1.const_mul _, ?_⟩⟩
  have hev : (fun u => (1 - u ^ 2) * (sgn m / √(4 * π) * (flux m.natAbs i u / (1 - u ^ 2)))) =ᶠ[nhds u] fun u => sgn m / √(4 * π) * flux m.natAbs i u := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with x hx
    have := (inner hx).ne'
    field_simp
  refine (((flux_slope hu m.natAbs i).const_mul _).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [← hm]; push_cast; ring

/-- It is continuous up to the poles, so it is not the other solution, which has no limit there. -/
theorem continuous (l : ℕ) (m : ℤ) : Continuous (polar l m) := by
  rw [show polar l m = fun c => sgn m / √(4 * π) * (loop m.natAbs c (l - m.natAbs)).2 from funext (polar_eq l m)]
  exact continuous_const.mul (loop_cont _ _).2

/-- **`2π ∫ P² du = 1`, and waves with the same `m` and different `l` are orthogonal.** The `2π` is what the angle round the axis adds. -/
theorem overlap {l l' : ℕ} {m : ℤ} (h : m.natAbs ≤ l) (h' : m.natAbs ≤ l') : 2 * π * ∫ u in (-1)..1, polar l m u * polar l' m u = if l = l' then 1 else 0 := by
  have e (u : ℝ) : polar l m u * polar l' m u = 1 / (4 * π) * ((loop m.natAbs u (l - m.natAbs)).2 * (loop m.natAbs u (l' - m.natAbs)).2) := by
    have h4 : (√(4 * π))⁻¹ * (√(4 * π))⁻¹ = 1 / (4 * π) := by rw [← mul_inv, mul_self_sqrt (by positivity), one_div]
    rw [polar_eq, polar_eq]
    linear_combination ((loop m.natAbs u (l - m.natAbs)).2 * (loop m.natAbs u (l' - m.natAbs)).2) * ((√(4 * π))⁻¹ * (√(4 * π))⁻¹ * sgn_sq m + h4)
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul]
  split_ifs with hl
  · rw [hl, size]; field_simp; norm_num
  · rw [apart _ (by omega), mul_zero, mul_zero]

/-! ### The position between two states

`position_matrix` takes its angular factors from closed forms. Here they come from the recurrence, first for the waves without their constants. -/

/-- `back²` in turn `i + 2` of the second loop, with `a = 2q`. -/
noncomputable def sh (a i : ℝ) : ℝ := (i + 1) * (a + i + 1) / ((a + 2 * i + 1) * (a + 2 * i + 3))

/-- The square of the factor that joins `m = q` and `l = q + i` to `m + 1` and `l + 1`. -/
noncomputable def mu (a i : ℝ) : ℝ := (a + i + 2) * (a + i + 1) / ((a + 2 * i + 1) * (a + 2 * i + 3))

/-- The square of the factor that joins `m = q` and `l = q + i + 2` to `m + 1` and `l - 1`. -/
noncomputable def la (a i : ℝ) : ℝ := (i + 2) * (i + 1) / ((a + 2 * i + 3) * (a + 2 * i + 5))

/-- The recurrence with 1 in front of the highest power of `c`: `prev` and `now`. -/
noncomputable def plain (q : ℕ) (c : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | i + 1 => ((plain q c i).2, c * (plain q c i).2 - back q (q + i) ^ 2 * (plain q c i).1)

/-- What the roots in the second loop multiply up to. -/
noncomputable def gather (q : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => gather q i / back q (q + i + 1)

lemma back_sh (q i : ℕ) : back q (q + i + 1) = √(sh (2 * q) i) := by
  have p : 0 < 2 * (q : ℝ) + 2 * i + 1 := by positivity
  rw [back, sh]; push_cast
  congr 1
  rw [show 4 * ((q : ℝ) + i + 1) ^ 2 - 1 = (2 * q + 2 * i + 1) * (2 * q + 2 * i + 3) by ring]
  congr 1; ring

lemma sh_pos {a i : ℝ} (ha : 0 ≤ a) (hi : 0 ≤ i) : 0 < sh a i := by unfold sh; positivity
lemma mu_pos {a i : ℝ} (ha : 0 ≤ a) (hi : 0 ≤ i) : 0 < mu a i := by unfold mu; positivity
lemma la_pos {a i : ℝ} (ha : 0 ≤ a) (hi : 0 ≤ i) : 0 < la a i := by unfold la; positivity

lemma loop_plain (q i : ℕ) (c : ℝ) : (loop q c i).2 = gather q i * first c q * (plain q c i).2
    ∧ back q (q + i) * (loop q c i).1 = gather q i * first c q * (back q (q + i) ^ 2 * (plain q c i).1) := by
  induction i with
  | zero => simp [loop, plain, gather, back_zero]
  | succ i ih =>
    have hb := (back_pos q i).ne'
    have h := climb q i c
    rw [ih.2, ih.1] at h
    constructor
    · apply mul_left_cancel₀ hb
      rw [gather, plain]
      field_simp
      linear_combination -h
    · rw [← add_assoc, gather, show (loop q c (i + 1)).1 = (loop q c i).2 from rfl, ih.1, show (plain q c (i + 1)).1 = (plain q c i).2 from rfl]
      field_simp

lemma plain_two (q i : ℕ) (c : ℝ) : (plain q c (i + 2)).2 = c * (plain q c (i + 1)).2 - sh (2 * q) i * (plain q c i).2 := by
  rw [plain, ← add_assoc, back_sh, sq_sqrt (sh_pos (a := 2 * q) (i := i) (by positivity) (by positivity)).le]; rfl

lemma plain_one (q : ℕ) (c : ℝ) : (plain q c 1).2 = c := by simp [plain]

/-- Five identities between the fractions, which carry the two inductions below. -/
lemma fractions {a i : ℝ} (ha : 0 ≤ a) (hi : 0 ≤ i) : sh a 0 = sh (a + 2) 0 + la a 0 ∧ la a i + sh a (i + 1) = sh (a + 2) (i + 1) + la a (i + 1)
    ∧ la a (i + 1) * sh (a + 2) i = sh a (i + 2) * la a i ∧ mu a (i + 1) * sh a i = sh (a + 2) i * mu a i ∧ mu a i * la a i = sh a i * sh a (i + 1) := by
  have p1 : 0 < a + 2 * i + 1 := by positivity
  have p3 : 0 < a + 2 * i + 3 := by positivity
  have p5 : 0 < a + 2 * i + 5 := by positivity
  have p7 : 0 < a + 2 * i + 7 := by positivity
  have p9 : 0 < a + 2 * i + 9 := by positivity
  have q1 : a + 2 * (i + 1) + 1 = a + 2 * i + 3 := by ring
  have q3 : a + 2 * (i + 1) + 3 = a + 2 * i + 5 := by ring
  have q5 : a + 2 * (i + 1) + 5 = a + 2 * i + 7 := by ring
  have r1 : a + 2 * (i + 2) + 1 = a + 2 * i + 5 := by ring
  have r3 : a + 2 * (i + 2) + 3 = a + 2 * i + 7 := by ring
  have s1 : a + 2 + 2 * i + 1 = a + 2 * i + 3 := by ring
  have s3 : a + 2 + 2 * i + 3 = a + 2 * i + 5 := by ring
  have t1 : a + 2 + 2 * (i + 1) + 1 = a + 2 * i + 5 := by ring
  have t3 : a + 2 + 2 * (i + 1) + 3 = a + 2 * i + 7 := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have u1 : a + 2 + 1 = a + 3 := by ring
    have u3 : a + 2 + 3 = a + 5 := by ring
    simp only [sh, la, mul_zero, add_zero, zero_add, u1, u3]
    field_simp; ring
  all_goals
    simp only [sh, la, mu, q1, q3, q5, r1, r3, s1, s3, t1, t3]
    generalize a + 2 * i + 1 = x1 at *
    field_simp
    ring

/-- One more unit of `m`: a member of one family out of two of the next. -/
lemma raise_plain (q : ℕ) (c : ℝ) (i : ℕ) : (plain q c (i + 2)).2 = (plain (q + 1) c (i + 2)).2 - la (2 * q) i * (plain (q + 1) c i).2 := by
  have hq : (0 : ℝ) ≤ 2 * q := by positivity
  have e : 2 * ((q + 1 : ℕ) : ℝ) = 2 * q + 2 := by push_cast; ring
  induction i using Nat.twoStepInduction with
  | zero =>
    have h := (fractions hq (le_refl 0)).1
    rw [plain_two, plain_two, plain_one, plain_one, e]
    simp only [plain, Nat.cast_zero]
    linear_combination -h
  | one =>
    obtain ⟨h1, h2, -⟩ := fractions hq (le_refl 0)
    simp only [plain_two, plain_one, e]
    simp only [plain, Nat.cast_zero, Nat.cast_one, zero_add] at *
    linear_combination -c * h1 - c * h2
  | more i h0 h1 =>
    obtain ⟨-, h2, h3, -⟩ := fractions hq i.cast_nonneg
    obtain ⟨-, h2', -⟩ := fractions hq (i + 1).cast_nonneg
    have p0 := plain_two q (i + 2) c
    have p1 := plain_two (q + 1) (i + 2) c
    have p2 := plain_two (q + 1) i c
    rw [e] at p1 p2
    rw [p0, p1, h1, h0]
    push_cast at *
    rw [add_assoc (i : ℝ) 1 1, one_add_one_eq_two] at h2'
    linear_combination (la (2 * q) (i + 1)) * p2 - (plain (q + 1) c (i + 2)).2 * h2' - (plain (q + 1) c i).2 * h3

/-- One unit of `m` less. -/
lemma lower_plain (q : ℕ) (c : ℝ) (i : ℕ) : (1 - c ^ 2) * (plain (q + 1) c i).2 = -(plain q c (i + 2)).2 + mu (2 * q) i * (plain q c i).2 := by
  have hq : (0 : ℝ) ≤ 2 * q := by positivity
  have e : 2 * ((q + 1 : ℕ) : ℝ) = 2 * q + 2 := by push_cast; ring
  have b0 : sh (2 * (q : ℝ)) 0 + mu (2 * q) 0 = 1 := by unfold sh mu; field_simp; ring
  have b1 : sh (2 * (q : ℝ)) 0 + sh (2 * (q : ℝ)) 1 + mu (2 * q) 1 = 1 := by
    have : 2 * (q : ℝ) + 2 * 1 + 1 = 2 * q + 3 := by ring
    have : 2 * (q : ℝ) + 2 * 1 + 3 = 2 * q + 5 := by ring
    unfold sh mu; simp only [*]; field_simp; ring
  have b2 (i : ℕ) : mu (2 * (q : ℝ)) (i + 1) + sh (2 * q + 2) i = sh (2 * q) (i + 2) + mu (2 * q) (i + 2) := by
    have h1 : 2 * (q : ℝ) + 2 * (i + 1) + 1 = 2 * q + 2 * i + 3 := by ring
    have h2 : 2 * (q : ℝ) + 2 * (i + 1) + 3 = 2 * q + 2 * i + 5 := by ring
    have h3 : 2 * (q : ℝ) + 2 * (i + 2) + 1 = 2 * q + 2 * i + 5 := by ring
    have h4 : 2 * (q : ℝ) + 2 * (i + 2) + 3 = 2 * q + 2 * i + 7 := by ring
    have h5 : 2 * (q : ℝ) + 2 + 2 * i + 1 = 2 * q + 2 * i + 3 := by ring
    have h6 : 2 * (q : ℝ) + 2 + 2 * i + 3 = 2 * q + 2 * i + 5 := by ring
    unfold sh mu; simp only [h1, h2, h3, h4, h5, h6]; field_simp; ring
  induction i using Nat.twoStepInduction with
  | zero =>
    rw [plain_two, plain_one]
    simp only [plain, Nat.cast_zero]
    linear_combination -b0
  | one =>
    simp only [plain_two, plain_one]
    simp only [plain, Nat.cast_zero, Nat.cast_one] at *
    linear_combination -c * b1
  | more i h0 h1 =>
    obtain ⟨-, -, -, h4, -⟩ := fractions hq i.cast_nonneg
    have p0 := plain_two q (i + 2) c
    have p1 := plain_two (q + 1) i c
    have p2 := plain_two q i c
    rw [e] at p1
    rw [p0, p1]
    push_cast at *
    linear_combination c * h1 - sh (2 * q + 2) i * h0 - mu (2 * (q : ℝ)) (i + 1) * p2 + (plain q c (i + 2)).2 * b2 i + (plain q c i).2 * h4

/-- The factor of the first loop's last turn. -/
noncomputable def last (q : ℕ) : ℝ := √((2 * (q + 1) + 1) / (2 * (q + 1)))

lemma gather_raise (q i : ℕ) : gather q i = √(mu (2 * q) i) * last q * gather (q + 1) i := by
  have hq : (0 : ℝ) ≤ 2 * q := by positivity
  induction i with
  | zero =>
    simp only [gather, last, Nat.cast_zero, mul_one]
    rw [← sqrt_mul (mu_pos hq le_rfl).le, ← sqrt_one]
    congr 1; unfold mu; rw [sqrt_one]; field_simp; ring
  | succ i ih =>
    have hi := i.cast_nonneg (α := ℝ)
    obtain ⟨-, -, -, h4, -⟩ := fractions hq hi
    have e : 2 * ((q + 1 : ℕ) : ℝ) = 2 * q + 2 := by push_cast; ring
    have h : √(mu (2 * q) (i + 1)) * √(sh (2 * q) i) = √(sh (2 * q + 2) i) * √(mu (2 * q) i) := by
      rw [← sqrt_mul (mu_pos hq (by positivity)).le, ← sqrt_mul (sh_pos (by positivity) hi).le, h4]
    have b1 := (back_pos q i).ne'
    have b2 := (back_pos (q + 1) i).ne'
    rw [gather, gather, ih]
    simp only [back_sh, e] at b1 b2 ⊢
    push_cast
    generalize √(sh (2 * (q : ℝ) + 2) i) = B at *
    field_simp
    linear_combination -(last q * gather (q + 1) i) * h

lemma gather_lower (q i : ℕ) : last q * gather (q + 1) i = √(la (2 * q) i) * gather q (i + 2) := by
  have hq : (0 : ℝ) ≤ 2 * q := by positivity
  have hi := i.cast_nonneg (α := ℝ)
  obtain ⟨-, -, -, -, h5⟩ := fractions hq hi
  have h : √(mu (2 * q) i) * √(la (2 * q) i) = √(sh (2 * q) i) * √(sh (2 * q) (i + 1)) := by
    rw [← sqrt_mul (mu_pos hq hi).le, ← sqrt_mul (sh_pos hq hi).le, h5]
  have b1 := (back_pos q i).ne'
  have b2 := (back_pos q (i + 1)).ne'
  rw [gather, gather, gather_raise q i]
  rw [show q + (i + 1) + 1 = q + i + 1 + 1 by ring] at b2 ⊢
  have e : back q (q + i + 1 + 1) = √(sh (2 * q) (i + 1)) := by have := back_sh q (i + 1); push_cast at this; exact this
  rw [e] at b2
  rw [back_sh] at b1
  rw [back_sh, e]
  field_simp
  linear_combination -(last q * gather (q + 1) i) * h

/-- `sin θ` times a wave, as two waves with one more unit of `m`. -/
lemma raise (q i : ℕ) {c : ℝ} : sine c * (loop q c (i + 2)).2 = -√(mu (2 * q) (i + 2 : ℕ)) * (loop (q + 1) c (i + 2)).2 + √(la (2 * q) i) * (loop (q + 1) c i).2 := by
  have g1 := gather_raise q (i + 2)
  have g2 := gather_lower q i
  have hl : √(la (2 * q) i) ^ 2 = la (2 * q) i := sq_sqrt (la_pos (by positivity) i.cast_nonneg).le
  rw [(loop_plain q (i + 2) c).1, (loop_plain (q + 1) (i + 2) c).1, (loop_plain (q + 1) i c).1, raise_plain, first,
      show √((2 * ((q : ℝ) + 1) + 1) / (2 * (q + 1))) = last q from rfl]
  linear_combination (sine c * first c q * (plain (q + 1) c (i + 2)).2) * g1 + (sine c * first c q * √(la (2 * q) i) * (plain (q + 1) c i).2) * g2
    + (sine c * gather q (i + 2) * first c q * (plain (q + 1) c i).2) * hl

/-- The same for the two lowest members, which have only one partner. -/
lemma raise_low (q : ℕ) {i : ℕ} (hi : i < 2) {c : ℝ} : sine c * (loop q c i).2 = -√(mu (2 * q) i) * (loop (q + 1) c i).2 := by
  have g1 := gather_raise q i
  have : (plain q c i).2 = (plain (q + 1) c i).2 := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · rfl
    · rw [plain_one, plain_one]
  rw [(loop_plain q i c).1, (loop_plain (q + 1) i c).1, this, first, show √((2 * ((q : ℝ) + 1) + 1) / (2 * (q + 1))) = last q from rfl]
  linear_combination (sine c * first c q * (plain (q + 1) c i).2) * g1

/-- `sin θ` times a wave, as two waves with one unit of `m` less. -/
lemma lower (q i : ℕ) {c : ℝ} (hc : c ∈ Icc (-1) 1) : sine c * (loop (q + 1) c i).2 = √(la (2 * q) i) * (loop q c (i + 2)).2 - √(mu (2 * q) i) * (loop q c i).2 := by
  have g1 := gather_raise q i
  have g2 := gather_lower q i
  have hm : √(mu (2 * q) i) ^ 2 = mu (2 * q) i := sq_sqrt (mu_pos (by positivity) i.cast_nonneg).le
  have hs := sine_sq hc
  have hp := lower_plain q c i
  rw [(loop_plain (q + 1) i c).1, (loop_plain q (i + 2) c).1, (loop_plain q i c).1, first, show √((2 * ((q : ℝ) + 1) + 1) / (2 * (q + 1))) = last q from rfl]
  linear_combination (-(gather (q + 1) i * first c q * last q * (plain (q + 1) c i).2)) * hs - (gather (q + 1) i * first c q * last q) * hp
    + (first c q * (plain q c (i + 2)).2) * g2 + √(mu (2 * q) i) * (first c q * (plain q c i).2) * g1 + (gather (q + 1) i * first c q * last q * (plain q c i).2) * hm

/-! ### The rules for `polar`, with the factors of `position_matrix` -/

/-- `cos θ` times a wave, with the factors that `position_matrix` has for `m₁ = m`. -/
theorem along {l : ℕ} {m : ℤ} (h : m.natAbs ≤ l) (u : ℝ) : u * polar l m u = √((((l : ℝ) + 1) ^ 2 - m * m) / ((2 * l + 1) * (2 * l + 3))) * polar (l + 1) m u
    + √(((l : ℝ) * l - m * m) / ((2 * l - 1) * (2 * l + 1))) * polar (l - 1) m u := by
  have hm : ((m.natAbs : ℕ) : ℝ) * (m.natAbs : ℕ) = (m : ℝ) * m := by rw [Nat.cast_natAbs, Int.cast_abs, abs_mul_abs_self]
  rw [polar_eq, polar_eq, polar_eq, ← hm]
  generalize m.natAbs = q at *
  obtain ⟨i, rfl⟩ : ∃ i, l = q + i := ⟨l - q, by omega⟩
  have c1 : √((((q + i : ℕ) + 1 : ℝ) ^ 2 - q * q) / ((2 * (q + i : ℕ) + 1) * (2 * (q + i : ℕ) + 3))) = back q (q + i + 1) := by
    rw [back]; push_cast; congr 2; ring
  have c2 : √((((q + i : ℕ) : ℝ) * (q + i : ℕ) - q * q) / ((2 * (q + i : ℕ) - 1) * (2 * (q + i : ℕ) + 1))) = back q (q + i) := by
    rw [back]; push_cast; congr 1; congr 1 <;> ring
  rw [c1, c2, Nat.add_sub_cancel_left, show q + i + 1 - q = i + 1 by omega]
  have hp : back q (q + i) * (loop q u (q + i - 1 - q)).2 = back q (q + i) * (loop q u i).1 := by
    cases i with
    | zero => simp [back_zero]
    | succ i => rw [show q + (i + 1) - 1 - q = i by omega]; rfl
  linear_combination (sgn m / √(4 * π)) * climb q i u - (sgn m / √(4 * π)) * hp

lemma sgn_nat (q : ℕ) : sgn q = 1 := by simp [sgn]

lemma sgn_neg (q : ℕ) : sgn (-(q : ℤ)) = (-1) ^ q := by
  rw [sgn, Int.natAbs_neg, Int.natAbs_natCast]
  rcases Nat.even_or_odd q with h | h
  · rw [h.neg_one_pow, ite_eq_right (by rw [Nat.even_iff] at h; omega)]
  · rw [h.neg_one_pow, ite_eq_left ⟨by have := h.pos; omega, Nat.odd_iff.1 h⟩]

/-- `sin θ` times a wave, for one more unit of `m`, with the factors and signs that `position_matrix` has for `m₁ = m + 1`. -/
theorem across {l : ℕ} {m : ℤ} (h : m.natAbs ≤ l) {u : ℝ} (hu : u ∈ Icc (-1) 1) :
    sine u * polar l m u = -√(((l : ℝ) + m + 1) * (l + m + 2) / ((2 * l + 1) * (2 * l + 3))) * polar (l + 1) (m + 1) u
      + √(((l : ℝ) - m) * (l - m - 1) / ((2 * l - 1) * (2 * l + 1))) * polar (l - 1) (m + 1) u := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [Int.natAbs_natCast] at h
    obtain ⟨i, rfl⟩ : ∃ i, l = q + i := ⟨l - q, by omega⟩
    rw [polar_eq, polar_eq, polar_eq, show ((q : ℤ) + 1) = ((q + 1 : ℕ) : ℤ) by push_cast; ring, sgn_nat, sgn_nat, Int.natAbs_natCast, Int.natAbs_natCast,
      Nat.add_sub_cancel_left, show q + i + 1 - (q + 1) = i by omega]
    have c1 : √((((q + i : ℕ) : ℝ) + ((q : ℤ) : ℝ) + 1) * ((q + i : ℕ) + ((q : ℤ) : ℝ) + 2) / ((2 * (q + i : ℕ) + 1) * (2 * (q + i : ℕ) + 3))) = √(mu (2 * q) i)
        := by
      rw [mu]; push_cast; congr 1; congr 1 <;> ring
    rw [c1]
    rcases lt_or_ge i 2 with hi | hi
    · have c2 : (((q + i : ℕ) : ℝ) - ((q : ℤ) : ℝ)) * ((q + i : ℕ) - ((q : ℤ) : ℝ) - 1) = 0 := by
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals push_cast; ring
      rw [c2, zero_div, sqrt_zero, zero_mul, add_zero]
      linear_combination (1 / √(4 * π)) * raise_low q hi (c := u)
    · obtain ⟨i, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
      have c2 : √((((q + (i + 2) : ℕ) : ℝ) - ((q : ℤ) : ℝ)) * ((q + (i + 2) : ℕ) - ((q : ℤ) : ℝ) - 1) / ((2 * (q + (i + 2) : ℕ) - 1) * (2 * (q + (i + 2) : ℕ) + 1)))
          = √(la (2 * q) i) := by rw [la]; push_cast; congr 1; congr 1 <;> ring
      rw [c2, show q + (i + 2) - 1 - (q + 1) = i by omega]
      linear_combination (1 / √(4 * π)) * raise q i (c := u)
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = -((q + 1 : ℕ) : ℤ) := ⟨m.natAbs - 1, by omega⟩
    rw [Int.natAbs_neg, Int.natAbs_natCast] at h
    obtain ⟨i, rfl⟩ : ∃ i, l = q + 1 + i := ⟨l - (q + 1), by omega⟩
    rw [polar_eq, polar_eq, polar_eq, show (-((q + 1 : ℕ) : ℤ) + 1) = -(q : ℤ) by push_cast; ring, sgn_neg, sgn_neg, Int.natAbs_neg, Int.natAbs_natCast,
      Int.natAbs_neg, Int.natAbs_natCast, Nat.add_sub_cancel_left, show q + 1 + i + 1 - q = i + 2 by omega, show q + 1 + i - 1 - q = i by omega]
    have c1 : √((((q + 1 + i : ℕ) : ℝ) + ((-((q + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 1) * ((q + 1 + i : ℕ) + ((-((q + 1 : ℕ) : ℤ) : ℤ) : ℝ) + 2)
        / ((2 * (q + 1 + i : ℕ) + 1) * (2 * (q + 1 + i : ℕ) + 3))) = √(la (2 * q) i) := by rw [la]; push_cast; congr 1; congr 1 <;> ring
    have c2 : √((((q + 1 + i : ℕ) : ℝ) - ((-((q + 1 : ℕ) : ℤ) : ℤ) : ℝ)) * ((q + 1 + i : ℕ) - ((-((q + 1 : ℕ) : ℤ) : ℤ) : ℝ) - 1)
        / ((2 * (q + 1 + i : ℕ) - 1) * (2 * (q + 1 + i : ℕ) + 1))) = √(mu (2 * q) i) := by rw [mu]; push_cast; congr 1; congr 1 <;> ring
    rw [c1, c2, pow_succ]
    linear_combination (-(-1) ^ q / √(4 * π)) * lower q i hu

lemma polar_neg (l : ℕ) (m : ℤ) (u : ℝ) : polar l (-m) u = (-1) ^ m.natAbs * polar l m u := by
  rw [polar_eq, polar_eq, Int.natAbs_neg]
  have : sgn (-m) = (-1) ^ m.natAbs * sgn m := by
    have hq : ((-1 : ℝ) ^ m.natAbs) * (-1) ^ m.natAbs = 1 := by rw [← mul_pow]; norm_num
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [sgn_neg, sgn_nat, Int.natAbs_natCast, mul_one]
    · obtain ⟨q, rfl⟩ : ∃ q : ℕ, m = -(q : ℤ) := ⟨m.natAbs, by omega⟩
      rw [neg_neg, sgn_nat, sgn_neg]
      rw [Int.natAbs_neg, Int.natAbs_natCast] at *
      exact hq.symm
  rw [this]; ring

/-- The same for one unit of `m` less, as `position_matrix` has it for `m₁ = m - 1`. -/
theorem across' {l : ℕ} {m : ℤ} (h : m.natAbs ≤ l) {u : ℝ} (hu : u ∈ Icc (-1) 1) :
    sine u * polar l m u = √(((l : ℝ) - m + 1) * (l - m + 2) / ((2 * l + 1) * (2 * l + 3))) * polar (l + 1) (m - 1) u
      - √(((l : ℝ) + m) * (l + m - 1) / ((2 * l - 1) * (2 * l + 1))) * polar (l - 1) (m - 1) u := by
  have h1 := across (l := l) (m := -m) (by rw [Int.natAbs_neg]; exact h) hu
  rw [show -m + 1 = -(m - 1) by ring, polar_neg, polar_neg, polar_neg] at h1
  have e : ((-1 : ℝ) ^ (m - 1).natAbs) = -(-1) ^ m.natAbs := by
    rcases Int.even_or_odd m with hm | hm
    · have h2 : Odd (m - 1).natAbs := by rw [Int.natAbs_odd]; exact hm.sub_odd odd_one
      rw [h2.neg_one_pow, (Int.natAbs_even.2 hm).neg_one_pow]
    · have h2 : Even (m - 1).natAbs := by rw [Int.natAbs_even]; exact hm.sub_odd odd_one
      rw [h2.neg_one_pow, (Int.natAbs_odd.2 hm).neg_one_pow]; norm_num
  have hq : ((-1 : ℝ) ^ m.natAbs) * (-1) ^ m.natAbs = 1 := by rw [← mul_pow]; norm_num
  rw [e] at h1
  push_cast at h1
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at h1
  have h3 := congrArg (((-1 : ℝ) ^ m.natAbs) * ·) h1
  linear_combination h3 + (-(sine u * polar l m u) + √(((l : ℝ) - m + 1) * (l - m + 2) / ((2 * l + 1) * (2 * l + 3))) * polar (l + 1) (m - 1) u
      - √(((l : ℝ) + m) * (l + m - 1) / ((2 * l - 1) * (2 * l + 1))) * polar (l - 1) (m - 1) u) * hq

/-- `Hydrogen.position_matrix` between `(l₁, m₁)` and `(l, m)`, with `R` for what `r_matrix` gives. -/
noncomputable def positionMatrix (R : ℝ) (l₁ : ℕ) (m₁ : ℤ) (l : ℕ) (m : ℤ) : ℂ × ℂ × ℂ :=
  if |(l₁ : ℤ) - l| ≠ 1 ∨ 1 < |m₁ - m| then (0, 0, 0) else
  let den : ℝ := if l₁ = l + 1 then (2 * l + 1) * (2 * l + 3) else (2 * l - 1) * (2 * l + 1)
  if m₁ = m then (0, 0, ((R * √((if l₁ = l + 1 then ((l : ℝ) + 1) ^ 2 - m * m else (l : ℝ) * l - m * m) / den) : ℝ) : ℂ))
  else if m₁ = m + 1 then
    let w : ℝ := if l₁ = l + 1 then -√(((l : ℝ) + m + 1) * (l + m + 2) / den) else √(((l : ℝ) - m) * (l - m - 1) / den)
    (((R * w / 2 : ℝ) : ℂ), ((-R * w / 2 : ℝ) : ℂ) * Complex.I, 0)
  else
    let w : ℝ := if l₁ = l + 1 then √(((l : ℝ) - m + 1) * (l - m + 2) / den) else -√(((l : ℝ) + m) * (l + m - 1) / den)
    (((R * w / 2 : ℝ) : ℂ), ((R * w / 2 : ℝ) : ℂ) * Complex.I, 0)

/-- The wave over the sphere, `polar` times `e^{imφ}`, as in `Hydrogen.psi`. -/
noncomputable def ball (l : ℕ) (m : ℤ) (u φ : ℝ) : ℂ := polar l m u * Complex.exp (Complex.I * m * φ)

/-- The mean of a direction `f` between two waves over the sphere: the integral over `u = cos θ` and round the axis. -/
noncomputable def between (f : ℝ → ℝ → ℝ) (l₁ : ℕ) (m₁ : ℤ) (l : ℕ) (m : ℤ) : ℂ :=
  ∫ φ in -π..π, ∫ u in (-1)..1, (starRingEnd ℂ) (ball l₁ m₁ u φ) * f u φ * ball l m u φ

lemma round (k : ℤ) : ∫ φ in -π..π, Complex.exp (Complex.I * k * φ) = (if k = 0 then 2 * π else 0 : ℂ) := by
  split_ifs with h
  · subst h; simp; ring
  · have hk : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hk, sub_eq_zero.2, zero_div]
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩

/-- A direction that does not turn with the angle, times `e^{ikφ}`. -/
lemma split (g : ℝ → ℝ) (k : ℤ) : ∫ φ in -π..π, ((∫ u in (-1)..1, g u : ℝ) : ℂ) * Complex.exp (Complex.I * k * φ) = if k = 0 then ((2 * π * ∫ u in (-1)..1,
    g u : ℝ) : ℂ) else (0 : ℂ) := by
  rw [intervalIntegral.integral_const_mul, round]
  split_ifs
  · push_cast; ring
  · rw [mul_zero]

lemma pull (g : ℝ → ℝ) (z : ℂ) : ∫ u in (-1)..1, (g u : ℂ) * z = ((∫ u in (-1)..1, g u : ℝ) : ℂ) * z := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]

lemma pair (l₁ : ℕ) (m₁ : ℤ) (l : ℕ) (m : ℤ) (u φ : ℝ) (z : ℂ) :
    (starRingEnd ℂ) (ball l₁ m₁ u φ) * z * ball l m u φ = (polar l₁ m₁ u * polar l m u : ℝ) * (z * Complex.exp (Complex.I * (m - m₁ : ℤ) * φ)) := by
  have : (starRingEnd ℂ) (Complex.exp (Complex.I * m₁ * φ)) * Complex.exp (Complex.I * m * φ) = Complex.exp (Complex.I * (m - m₁ : ℤ) * φ) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
    push_cast; ring
  rw [ball, ball, map_mul, Complex.conj_ofReal, ← this]
  push_cast; ring

/-- The integral over `u` of three waves, from a rule with two partners. -/
lemma partner {l₁ l : ℕ} {m₁ : ℤ} (h₁ : m₁.natAbs ≤ l₁) {g : ℝ → ℝ} {a b : ℝ} (hg : ∀ u ∈ Icc (-1 : ℝ) 1, g u = a * polar (l + 1) m₁ u + b * polar (l - 1) m₁ u)
    (hl : m₁.natAbs ≤ l + 1) (hb : l - 1 < m₁.natAbs ∨ l = 0 → b = 0) :
    2 * π * ∫ u in (-1)..1, polar l₁ m₁ u * g u = if l₁ = l + 1 then a else if l₁ + 1 = l then b else 0 := by
  have c0 := continuous l₁ m₁
  have c1 := continuous (l + 1) m₁
  have c2 := continuous (l - 1) m₁
  have e : EqOn (fun u => polar l₁ m₁ u * g u) (fun u => a * (polar l₁ m₁ u * polar (l + 1) m₁ u) + b * (polar l₁ m₁ u * polar (l - 1) m₁ u)) (uIcc (-1) 1) := by
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    simp only [hg u hu]; ring
  have i1 : IntervalIntegrable (fun u => a * (polar l₁ m₁ u * polar (l + 1) m₁ u)) MeasureTheory.volume (-1) 1 := cont_int (by fun_prop)
  have i2 : IntervalIntegrable (fun u => b * (polar l₁ m₁ u * polar (l - 1) m₁ u)) MeasureTheory.volume (-1) 1 := cont_int (by fun_prop)
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have o1 := overlap h₁ hl
  by_cases hc : l - 1 < m₁.natAbs ∨ l = 0
  · rw [hb hc, zero_mul, add_zero]
    have : l₁ + 1 ≠ l := by omega
    rw [ite_eq_right this]
    split_ifs at o1 ⊢ <;> linear_combination a * o1
  · have o2 := overlap h₁ (by omega : m₁.natAbs ≤ l - 1)
    split_ifs at o1 o2 ⊢ <;> first | omega | linear_combination a * o1 + b * o2

/-- What a direction in the plane across the axis comes to: `cos φ` and `sin φ` change `m` by one unit, up or down. -/
lemma between_turn (t : ℝ → ℝ) (α β : ℂ) (ht : ∀ φ : ℝ, (t φ : ℂ) = α * Complex.exp (Complex.I * φ) + β * Complex.exp (-Complex.I * φ)) (l₁ : ℕ) (m₁ : ℤ) (l : ℕ)
    (m : ℤ) :
    between (fun u φ => sine u * t φ) l₁ m₁ l m = α * (if m - m₁ + 1 = 0 then ((2 * π * ∫ u in (-1)..1, polar l₁ m₁ u * (sine u * polar l m u) : ℝ) : ℂ) else 0)
      + β * (if m - m₁ - 1 = 0 then ((2 * π * ∫ u in (-1)..1, polar l₁ m₁ u * (sine u * polar l m u) : ℝ) : ℂ) else 0) := by
  rw [← split, ← split, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
    (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), between]
  congr 1 with φ
  have e1 : Complex.exp (Complex.I * (m - m₁ + 1 : ℤ) * φ) = Complex.exp (Complex.I * φ) * Complex.exp (Complex.I * (m - m₁ : ℤ) * φ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : Complex.exp (Complex.I * (m - m₁ - 1 : ℤ) * φ) = Complex.exp (-Complex.I * φ) * Complex.exp (Complex.I * (m - m₁ : ℤ) * φ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e3 (u : ℝ) : (starRingEnd ℂ) (ball l₁ m₁ u φ) * ((sine u * t φ : ℝ) : ℂ) * ball l m u φ
      = ((polar l₁ m₁ u * (sine u * polar l m u) : ℝ) : ℂ) * (t φ * Complex.exp (Complex.I * (m - m₁ : ℤ) * φ)) := by
    rw [pair]; push_cast; ring
  simp_rw [e3]
  rw [pull, ht, e1, e2]
  ring

lemma between_axis (l₁ : ℕ) (m₁ : ℤ) (l : ℕ) (m : ℤ) :
    between (fun u _ => u) l₁ m₁ l m = if m - m₁ = 0 then ((2 * π * ∫ u in (-1)..1, polar l₁ m₁ u * (u * polar l m u) : ℝ) : ℂ) else 0 := by
  rw [← split, between]
  congr 1 with φ
  have e3 (u : ℝ) : (starRingEnd ℂ) (ball l₁ m₁ u φ) * ((u : ℝ) : ℂ) * ball l m u φ
      = ((polar l₁ m₁ u * (u * polar l m u) : ℝ) : ℂ) * Complex.exp (Complex.I * (m - m₁ : ℤ) * φ) := by
    rw [pair]; push_cast; ring
  simp_rw [e3]
  rw [pull]

/-- **`position_matrix` is the matrix element of the position**, signs and all. Over the sphere the directions `x/r = sin θ cos φ`, `y/r = sin θ sin φ` and `z/r =
cos θ` have the means
that the closed forms of the code give, for every pair of states, and `R` is what the integral over `r` puts in front. -/
theorem position (R : ℝ) {l₁ l : ℕ} {m₁ m : ℤ} (h₁ : m₁.natAbs ≤ l₁) (h : m.natAbs ≤ l) :
    (R * between (fun u φ => sine u * cos φ) l₁ m₁ l m, R * between (fun u φ => sine u * sin φ) l₁ m₁ l m, R * between (fun u _ => u) l₁ m₁ l m)
      = positionMatrix R l₁ m₁ l m := by
  have hI := Complex.I_sq
  rw [between_turn cos (1 / 2) (1 / 2) (fun φ => by rw [Complex.ofReal_cos, Complex.cos]; ring_nf), between_axis,
    between_turn sin (-Complex.I / 2) (Complex.I / 2) (fun φ => by rw [Complex.ofReal_sin, Complex.sin]; ring_nf)]
  have hh : (((l : ℤ) : ℝ)) = l := by push_cast; ring
  have lu : l₁ = l + 1 → |(l₁ : ℤ) - l| = 1 := fun h => by rw [h]; push_cast; ring_nf; rfl
  have ld : l₁ + 1 = l → |(l₁ : ℤ) - l| = 1 := fun h => by rw [← h]; push_cast; ring_nf; rfl
  have ln : l₁ ≠ l + 1 → l₁ + 1 ≠ l → |(l₁ : ℤ) - l| ≠ 1 := fun h h' => by rw [Ne, abs_eq one_pos.le]; omega
  have ok : |(l₁ : ℤ) - l| = 1 → |m₁ - m| ≤ 1 → ¬(|(l₁ : ℤ) - l| ≠ 1 ∨ 1 < |m₁ - m|) := fun a b => by
    rintro (h | h)
    · exact h a
    · exact absurd h (not_lt.2 b)
  have ln' : ¬l + 1 + 1 = l := by omega
  by_cases c0 : m₁ = m
  · subst c0
    rw [partner h₁ (fun u _ => along h u) (by omega) (fun hc => by
      have : (l : ℤ) * l - m₁ * m₁ = 0 := by
        have : m₁ = l ∨ m₁ = -(l : ℤ) := by omega
        rcases this with h | h <;> rw [h] <;> ring
      rw [← hh, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, this]; simp)]
    simp only [sub_self, zero_add, one_ne_zero, ite_false, zero_sub, neg_eq_zero, mul_zero, add_zero, ite_true]
    by_cases c1 : l₁ = l + 1
    · rw [positionMatrix, ite_eq_right (ok (lu c1) (by simp))]; simp [c1]
    · by_cases c2 : l₁ + 1 = l
      · rw [positionMatrix, ite_eq_right (ok (ld c2) (by simp))]; simp [c1, c2]
      · rw [positionMatrix, ite_eq_left (Or.inl (ln c1 c2))]; simp [c1, c2]
  · by_cases c3 : m₁ = m + 1
    · subst c3
      rw [partner h₁ (fun u hu => across h hu) (by omega) (fun hc => by
        have : ((l : ℤ) - m) * (l - m - 1) = 0 := by
          have : (l : ℤ) - m = 0 ∨ (l : ℤ) - m - 1 = 0 := by omega
          exact mul_eq_zero.2 this
        have : ((l : ℝ) - m) * (l - m - 1) = 0 := by exact_mod_cast this
        rw [this]; simp)]
      have d0 : m - (m + 1) ≠ 0 := by omega
      have d1 : m - (m + 1) + 1 = 0 := by omega
      have d2 : m - (m + 1) - 1 ≠ 0 := by omega
      simp only [d0, d1, d2, ite_true, ite_false, mul_zero, add_zero]
      by_cases c1 : l₁ = l + 1
      · rw [positionMatrix, ite_eq_right (ok (lu c1) (by rw [abs_le]; omega))]; simp only [c0, c1, ln', ite_true, ite_false, Prod.mk.injEq, and_true]
        constructor <;> push_cast <;> ring
      · by_cases c2 : l₁ + 1 = l
        · rw [positionMatrix, ite_eq_right (ok (ld c2) (by rw [abs_le]; omega))]; simp only [c0, c1, c2, ite_true, ite_false, Prod.mk.injEq, and_true]
          constructor <;> push_cast <;> ring
        · rw [positionMatrix, ite_eq_left (Or.inl (ln c1 c2))]; simp [c1, c2]
    · by_cases c4 : m₁ = m - 1
      · subst c4
        have hr (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 1) := (across' h hu).trans (by rw [sub_eq_add_neg, ← neg_mul])
        rw [partner h₁ hr (by omega) (fun hc => by
          have : ((l : ℤ) + m) * (l + m - 1) = 0 := by
            have : (l : ℤ) + m = 0 ∨ (l : ℤ) + m - 1 = 0 := by omega
            exact mul_eq_zero.2 this
          have : ((l : ℝ) + m) * (l + m - 1) = 0 := by exact_mod_cast this
          rw [this]; simp)]
        have d0 : m - (m - 1) ≠ 0 := by omega
        have d1 : m - (m - 1) + 1 ≠ 0 := by omega
        have d2 : m - (m - 1) - 1 = 0 := by omega
        simp only [d0, d1, d2, ite_true, ite_false, mul_zero, zero_add]
        by_cases c1 : l₁ = l + 1
        · rw [positionMatrix, ite_eq_right (ok (lu c1) (by rw [abs_le]; omega))]; simp only [c0, c1, c3, ln', ite_true, ite_false, Prod.mk.injEq, and_true]
          constructor <;> push_cast <;> ring
        · by_cases c2 : l₁ + 1 = l
          · rw [positionMatrix, ite_eq_right (ok (ld c2) (by rw [abs_le]; omega))]; simp only [c0, c1, c2, c3, ite_true, ite_false, Prod.mk.injEq, and_true]
            constructor <;> push_cast <;> ring
          · rw [positionMatrix, ite_eq_left (Or.inl (ln c1 c2))]; simp [c1, c2]
      · have d0 : m - m₁ ≠ 0 := by omega
        have d1 : m - m₁ + 1 ≠ 0 := by omega
        have d2 : m - m₁ - 1 ≠ 0 := by omega
        rw [positionMatrix, ite_eq_left (Or.inr (by rw [lt_abs]; omega))]
        simp [d0, d1, d2]

end QMKitChecks.Harmonics
