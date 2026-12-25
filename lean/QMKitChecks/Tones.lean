/-
Two Bragg resonances from one pulse: `fringes`, `imprint`, the integration rule of `graded` and the highest point of a resonance in `demos/superposed-bragg.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# What two resonances do to a pair of atoms

A pulse is known to the lab by four amplitudes for each atom: from the lower and the upper state to either. The Bell test is on pairs in `|l, l⟩ + |u, u⟩`, one atom at
each resonance.

* `fringes_right` : what `fringes` sums up gives, for every phase of the light, **the correlation of the pair's four outcomes and how many pairs are found**, from
  the two-atom wave itself. `fringe_le` : so the correlation is never past 1, and the swing neither.
* `imprint_right`, `imprint_near` : from two amplitudes `z e^{iφ}` down and `z e^{−iφ}` up `imprint` finds the φ of the light, but for half turns, and takes the one that
  lies within a quarter turn of what is expected.
* `piece_adds`, `piece_exact`, `even_exact` : a piece of `graded` adds the integral over it, exactly for every curve of the third degree by Simpson's rule, and for every
  straight line where the velocities are evenly weighed. So all weights add up to the way from the first velocity to the last.
* `top_right` : the place and the height that the lab gives a resonance are those of the parabola through its three highest points.
-/

namespace QMKitChecks.Tones

open Finset ComplexConjugate

/-! ### The Bell test -/

/-- What a pulse does at one velocity, as `matrix` gives it: `ul` is the amplitude from the lower state to the upper. -/
structure Four where
  ll : ℂ
  ul : ℂ
  uu : ℂ
  lu : ℂ

/-- The same with the phase `θ` more on the light: it goes to the two amplitudes that change the state (`Mirrored.phase_moves`). -/
noncomputable def Four.later (m : Four) (θ : ℝ) : Four :=
  ⟨m.ll, m.ul * Complex.exp (-(θ * Complex.I)), m.uu, m.lu * Complex.exp (θ * Complex.I)⟩

/-- The amplitude of the pair `(|l, l⟩ + |u, u⟩)/√2` to come out in the states `s` and `t`, `true` being the upper. -/
noncomputable def pair (m k : Four) (s t : Bool) : ℂ :=
  ((if s then m.ul else m.ll) * (if t then k.ul else k.ll) + (if s then m.uu else m.lu) * (if t then k.uu else k.lu)) / (√2 : ℝ)

/-- `share`. -/
noncomputable def share (z : ℂ) : ℝ := z.re * z.re + z.im * z.im

/-- `[x, y]` in `fringes`, for the sign −1, and `[u, v]`, for +1. -/
noncomputable def cross (sign : ℝ) (m : Four) : ℂ := m.ll * conj m.lu + sign * (m.ul * conj m.uu)

/-- `even` in `fringes`, for either sign. -/
noncomputable def even (sign : ℝ) (m k : Four) : ℝ :=
  ((share m.ll + sign * share m.ul) * (share k.ll + sign * share k.ul) + (share m.lu + sign * share m.uu) * (share k.lu + sign * share k.uu)) / 2

/-- What `fringes` adds up over the pairs, at the phase `φ`: with `z = x + iy` its `even + x cos φ − y sin φ`. -/
noncomputable def curve {ι : Type*} (list : Finset ι) (w : ι → ℝ) (m k : ι → Four) (sign φ : ℝ) : ℝ :=
  ∑ i ∈ list, w i * even sign (m i) (k i) + (∑ i ∈ list, w i * (cross sign (m i) * cross sign (k i)).re) * Real.cos φ -
    (∑ i ∈ list, w i * (cross sign (m i) * cross sign (k i)).im) * Real.sin φ

theorem share_norm (z : ℂ) : share z = ‖z‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, share]

/-- One pair at one phase, with the signs of the outcomes or without. -/
theorem pair_right (m k : Four) (θ : ℝ) {sign : ℝ} (hs : sign ^ 2 = 1) :
    ∑ s : Bool, ∑ t : Bool, (if s then sign else 1) * (if t then sign else 1) * ‖pair (m.later (-θ)) (k.later (-θ)) s t‖ ^ 2 =
      even sign m k + (cross sign m * cross sign k * Complex.exp ((2 * θ : ℝ) * Complex.I)).re := by
  have h2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hx (x y : ℂ) : ((‖(x + y) / ((√2 : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) = (x * conj x + y * conj y + x * conj y + y * conj x) / 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_div₀, Complex.conj_ofReal, div_mul_div_comm, h2, map_add]; ring
  have hre (z : ℂ) : ((z.re : ℝ) : ℂ) = (z + conj z) / 2 := by rw [Complex.add_conj]; push_cast; ring
  have hsh (z : ℂ) : ((share z : ℝ) : ℂ) = z * conj z := by rw [share_norm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have he : Complex.exp (θ * Complex.I) * Complex.exp (-(θ * Complex.I)) = 1 := by rw [← Complex.exp_add]; simp
  have hc : conj (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by rw [← Complex.exp_conj]; simp
  have hc' : conj (Complex.exp (-(θ * Complex.I))) = Complex.exp (θ * Complex.I) := by rw [← Complex.exp_conj]; simp
  have h2θ : Complex.exp ((2 * θ : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hs' : (sign : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have e1 : Complex.exp (-(((-θ : ℝ) : ℂ) * Complex.I)) = Complex.exp (θ * Complex.I) := by congr 1; push_cast; ring
  have e2 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = Complex.exp (-(θ * Complex.I)) := by congr 1; push_cast; ring
  rw [h2θ]
  apply Complex.ofReal_injective
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, pair, Four.later, e1, e2, one_mul, mul_one, Complex.ofReal_add, Complex.ofReal_mul]
  simp only [hx, hre, even, cross, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, hsh, map_mul, map_add, hc, hc', Complex.conj_conj,
    Complex.conj_ofReal, Complex.ofReal_ofNat]
  generalize Complex.exp (θ * Complex.I) = p at *
  generalize Complex.exp (-(θ * Complex.I)) = q at *
  linear_combination ((sign : ℂ) * (m.ul * conj m.ul * (k.ll * conj k.ll) + m.ll * conj m.ll * (k.ul * conj k.ul) + m.lu * conj m.lu * (k.uu * conj k.uu) +
    m.uu * conj m.uu * (k.lu * conj k.lu)) / 2 + (sign : ℂ) ^ 2 * (m.ul * conj m.ul * (k.ul * conj k.ul)) * (p * q + 1) / 2 + (m.lu * conj m.lu * (k.lu * conj k.lu)) * (p * q + 1) / 2) * he

/-- **For every phase of the light `fringes` has the correlation and the share of pairs that are found.** The phase that it goes round is twice that of the light: both
atoms get it. With the sign −1 the four outcomes count with the signs of their ports, and with +1 without. -/
theorem fringes_right {ι : Type*} (list : Finset ι) (w : ι → ℝ) (m k : ι → Four) (θ : ℝ) {sign : ℝ} (hs : sign ^ 2 = 1) :
    curve list w m k sign (2 * θ) = ∑ i ∈ list, w i *
      ∑ s : Bool, ∑ t : Bool, (if s then sign else 1) * (if t then sign else 1) * ‖pair ((m i).later (-θ)) ((k i).later (-θ)) s t‖ ^ 2 := by
  simp only [pair_right _ _ θ hs, curve, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re _ (_ + _)]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  ring

/-- **The correlation is a share of the pairs that are found**, so `E` lies between −1 and 1 at each phase, and half its swing is at most 1. -/
theorem fringe_le {ι : Type*} (list : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ list, 0 ≤ w i) (m k : ι → Four) (θ : ℝ) :
    |curve list w m k (-1) (2 * θ)| ≤ curve list w m k 1 (2 * θ) := by
  rw [fringes_right list w m k θ (by norm_num), fringes_right list w m k θ (by norm_num)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (hw i hi)]
  refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖pair ((m i).later (-θ)) ((k i).later (-θ)) true true‖, sq_nonneg ‖pair ((m i).later (-θ)) ((k i).later (-θ)) true false‖,
    sq_nonneg ‖pair ((m i).later (-θ)) ((k i).later (-θ)) false true‖, sq_nonneg ‖pair ((m i).later (-θ)) ((k i).later (-θ)) false false‖]

/-! ### The phase that a pulse gives -/

/-- `Math.round`: to the nearest, and a half upwards. -/
noncomputable def nearest (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

/-- `imprint`. -/
noncomputable def imprint (ul lu : ℂ) (near : ℝ) : ℝ :=
  Complex.arg (lu * conj ul) / 2 + Real.pi * nearest ((near - Complex.arg (lu * conj ul) / 2) / Real.pi)

/-- **It is the phase of the light, but for half turns.** Light with the phase φ gives `z e^{−iφ}` on the way up and `z e^{iφ}` on the way down. -/
theorem imprint_right {z : ℂ} (hz : z ≠ 0) (φ near : ℝ) :
    ∃ n : ℤ, imprint (z * Complex.exp (-(φ * Complex.I))) (z * Complex.exp (φ * Complex.I)) near = φ + n * Real.pi := by
  have hc : conj (Complex.exp (-(φ * Complex.I))) = Complex.exp (φ * Complex.I) := by rw [← Complex.exp_conj]; simp
  have e : z * Complex.exp (φ * Complex.I) * conj (z * Complex.exp (-(φ * Complex.I))) = (Complex.normSq z : ℝ) * Complex.exp ((2 * φ : ℝ) * Complex.I) := by
    rw [map_mul, hc, ← Complex.mul_conj, show ((2 * φ : ℝ) : ℂ) * Complex.I = φ * Complex.I + φ * Complex.I by push_cast; ring, Complex.exp_add]; ring
  have h := Complex.arg_mul_cos_add_sin_mul_I_eq_toIocMod (Complex.normSq_pos.2 hz) (2 * φ)
  rw [← Complex.exp_mul_I, ← e] at h
  rw [imprint, h]
  refine ⟨nearest ((near - toIocMod Real.two_pi_pos (-Real.pi) (2 * φ) / 2) / Real.pi) - toIocDiv Real.two_pi_pos (-Real.pi) (2 * φ), ?_⟩
  have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (2 * φ)
  rw [zsmul_eq_mul] at this
  push_cast
  linear_combination this / 2

/-- **And the one that is closest to what is expected**: no more than a quarter turn from it. -/
theorem imprint_near (ul lu : ℂ) (near : ℝ) : |imprint ul lu near - near| ≤ Real.pi / 2 := by
  have hp := Real.pi_pos
  set a := Complex.arg (lu * conj ul) / 2
  have h1 := Int.floor_le ((near - a) / Real.pi + 1 / 2)
  have h2 := Int.lt_floor_add_one ((near - a) / Real.pi + 1 / 2)
  have e : (near - a) / Real.pi * Real.pi = near - a := div_mul_cancel₀ _ hp.ne'
  have h3 := mul_le_mul_of_nonneg_left h1 hp.le
  have h4 := mul_lt_mul_of_pos_left h2 hp
  rw [show imprint ul lu near = a + Real.pi * ⌊(near - a) / Real.pi + 1 / 2⌋ from rfl, abs_le]
  constructor <;> linarith

/-! ### Weights for an integral -/

/-- What a list of velocities with weights makes of a curve. -/
def total (rule : List (ℝ × ℝ)) (f : ℝ → ℝ) : ℝ := (rule.map fun p => p.2 * f p.1).sum

/-- A new piece from the last velocity of the list on: that one gets a weight more, and `parts` new ones follow, `h` apart. -/
def extend (rule : List (ℝ × ℝ)) (last weight : ℝ) (next : ℕ → ℝ × ℝ) (parts : ℕ) : List (ℝ × ℝ) :=
  rule ++ (last, weight) :: (List.range parts).map next

/-- `piece`: the weights of Simpson's rule, `h/3` at the ends, and inside `4h/3` and `2h/3` in turn. -/
noncomputable def simpson (start h : ℝ) (parts : ℕ) (i : ℕ) : ℝ × ℝ :=
  (start + (i + 1 : ℕ) * h, h / 3 * if i + 1 = parts then 1 else if (i + 1) % 2 = 1 then 4 else 2)

/-- `even`: the trapezoid rule. -/
noncomputable def trapezoid (start h : ℝ) (parts : ℕ) (i : ℕ) : ℝ × ℝ := (start + (i + 1 : ℕ) * h, if i + 1 = parts then h / 2 else h)

theorem total_extend (rule : List (ℝ × ℝ)) (last weight : ℝ) (next : ℕ → ℝ × ℝ) (parts : ℕ) (f : ℝ → ℝ) :
    total (extend rule last weight next parts) f = total rule f + (weight * f last + ∑ i ∈ range parts, (next i).2 * f (next i).1) := by
  have e : ((List.range parts).map ((fun p : ℝ × ℝ => p.2 * f p.1) ∘ next)).sum = ∑ i ∈ range parts, (next i).2 * f (next i).1 := by
    induction parts with
    | zero => simp
    | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [total, extend, List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_map, e, total]

/-- The weights of Simpson's rule are those of its pairs of parts, one pair after the other. -/
theorem simpson_pairs (start h : ℝ) (j : ℕ) (f : ℝ → ℝ) :
    h / 3 * f start + ∑ i ∈ range (2 * (j + 1)), (simpson start h (2 * (j + 1)) i).2 * f (simpson start h (2 * (j + 1)) i).1 =
      ∑ l ∈ range (j + 1), h / 3 * (f (start + (2 * l : ℕ) * h) + 4 * f (start + (2 * l + 1 : ℕ) * h) + f (start + (2 * l + 2 : ℕ) * h)) := by
  have inside : ∀ j : ℕ, h / 3 * f start + ∑ i ∈ range (2 * j + 1), h / 3 * (if (i + 1) % 2 = 1 then 4 else 2) * f (start + (i + 1 : ℕ) * h) =
      ∑ l ∈ range j, h / 3 * (f (start + (2 * l : ℕ) * h) + 4 * f (start + (2 * l + 1 : ℕ) * h) + f (start + (2 * l + 2 : ℕ) * h)) +
        h / 3 * (f (start + (2 * j : ℕ) * h) + 4 * f (start + (2 * j + 1 : ℕ) * h)) := by
    intro j
    induction j with
    | zero => simp; ring
    | succ j ih =>
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ← add_assoc, ← add_assoc, ih, sum_range_succ _ j,
        ite_eq_right (by omega : ¬(2 * j + 1 + 1) % 2 = 1), ite_eq_left (by omega : (2 * j + 1 + 1 + 1) % 2 = 1),
        show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 1 + 1 = 2 * j + 2 by ring]
      ring
  rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ, ← add_assoc, sum_range_succ _ j]
  have e : ∑ i ∈ range (2 * j + 1), (simpson start h (2 * j + 1 + 1) i).2 * f (simpson start h (2 * j + 1 + 1) i).1 =
      ∑ i ∈ range (2 * j + 1), h / 3 * (if (i + 1) % 2 = 1 then 4 else 2) * f (start + (i + 1 : ℕ) * h) :=
    sum_congr rfl fun i hi => by have := mem_range.1 hi; simp only [simpson]; rw [ite_eq_right (by omega)]
  rw [e, inside]
  simp only [simpson, ite_true]
  ring

/-- **A piece adds the integral of every curve of the third degree over it, exactly**: `F` is an antiderivative of `a + bx + cx² + dx³`. The number of parts is even, as it is
wherever `graded` calls for a piece. -/
theorem piece_exact (rule : List (ℝ × ℝ)) (start stop : ℝ) (j : ℕ) (a b c d : ℝ) :
    let h := (stop - start) / (2 * (j + 1) : ℕ)
    let F := fun x : ℝ => a * x + b * x ^ 2 / 2 + c * x ^ 3 / 3 + d * x ^ 4 / 4
    total (extend rule start (h / 3) (simpson start h (2 * (j + 1))) (2 * (j + 1))) (fun x => a + b * x + c * x ^ 2 + d * x ^ 3) =
      total rule (fun x => a + b * x + c * x ^ 2 + d * x ^ 3) + (F stop - F start) := by
  intro h F
  have hstop : start + (2 * (j + 1) : ℕ) * h = stop := by
    have : ((2 * (j + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [h]; field_simp; ring
  rw [total_extend, simpson_pairs start h j fun x => a + b * x + c * x ^ 2 + d * x ^ 3]
  congr 1
  have tele : ∀ m : ℕ, ∑ l ∈ range m, (F (start + (2 * (l + 1) : ℕ) * h) - F (start + (2 * l : ℕ) * h)) = F (start + (2 * m : ℕ) * h) - F start := by
    intro m
    rw [sum_range_sub (fun l : ℕ => F (start + (2 * l : ℕ) * h))]; simp
  rw [← hstop, ← tele]
  refine sum_congr rfl fun l _ => ?_
  simp only [F]; push_cast; ring

/-- **And an even stretch adds that of every straight line.** -/
theorem even_exact (rule : List (ℝ × ℝ)) (start stop : ℝ) (j : ℕ) (a b : ℝ) :
    let h := (stop - start) / (j + 1 : ℕ)
    total (extend rule start (h / 2) (trapezoid start h (j + 1)) (j + 1)) (fun x => a + b * x) =
      total rule (fun x => a + b * x) + ((a * stop + b * stop ^ 2 / 2) - (a * start + b * start ^ 2 / 2)) := by
  intro h
  have hstop : start + (j + 1 : ℕ) * h = stop := by
    have : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [h]; field_simp; ring
  rw [total_extend, sum_range_succ]
  have e : ∑ i ∈ range j, (trapezoid start h (j + 1) i).2 * (a + b * (trapezoid start h (j + 1) i).1) = ∑ i ∈ range j, h * (a + b * (start + (i + 1 : ℕ) * h)) :=
    sum_congr rfl fun i hi => by have := mem_range.1 hi; simp only [trapezoid]; rw [ite_eq_right (by omega)]
  have g : ∀ m : ℕ, ∑ i ∈ range m, h * (a + b * (start + (i + 1 : ℕ) * h)) = h * m * (a + b * start) + b * h ^ 2 * (m * (m + 1) / 2) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [e, g]
  simp only [trapezoid, ite_true]
  rw [← hstop]
  push_cast; ring

/-- **All weights together are the way from the first velocity to the last**, for either kind of piece: each adds its own length. -/
theorem piece_adds (rule : List (ℝ × ℝ)) (start stop : ℝ) (j : ℕ) :
    total (extend rule start ((stop - start) / (2 * (j + 1) : ℕ) / 3) (simpson start ((stop - start) / (2 * (j + 1) : ℕ)) (2 * (j + 1))) (2 * (j + 1))) (fun _ => 1) =
      total rule (fun _ => 1) + (stop - start) ∧
    total (extend rule start ((stop - start) / (j + 1 : ℕ) / 2) (trapezoid start ((stop - start) / (j + 1 : ℕ)) (j + 1)) (j + 1)) (fun _ => 1) =
      total rule (fun _ => 1) + (stop - start) := by
  constructor
  · simpa using piece_exact rule start stop j 1 0 0 0
  · simpa using even_exact rule start stop j 1 0

/-! ### The top of a resonance -/

/-- **The place and the height of a resonance are those of the parabola through three points of its curve**, if the middle one stands out: the curve
`value − a(x − place)²` goes through all three, and `a > 0`. -/
theorem top_right (x0 x1 x2 y0 y1 y2 : ℝ) (h0 : x0 < x1) (h1 : x1 < x2) :
    let d0 := (y1 - y0) / (x1 - x0)
    let d1 := (y2 - y1) / (x2 - x1)
    d1 < d0 →
    let place := (x0 + x1) / 2 + d0 * (x2 - x0) / 2 / (d0 - d1)
    let value := y1 + (d0 - d1) * (place - x1) ^ 2 / (x2 - x0)
    let a := (d0 - d1) / (x2 - x0)
    0 < a ∧ value - a * (x0 - place) ^ 2 = y0 ∧ value - a * (x1 - place) ^ 2 = y1 ∧ value - a * (x2 - place) ^ 2 = y2 := by
  intro d0 d1 hd place value a
  have e0 : y0 = y1 - d0 * (x1 - x0) := by have : x1 - x0 ≠ 0 := by linarith
                                           simp only [d0]; field_simp; ring
  have e2 : y2 = y1 + d1 * (x2 - x1) := by have : x2 - x1 ≠ 0 := by linarith
                                           simp only [d1]; field_simp; ring
  have hD : d0 - d1 ≠ 0 := by linarith
  have hX : x2 - x0 ≠ 0 := by linarith
  refine ⟨div_pos (by linarith) (by linarith), ?_, ?_, ?_⟩
  · rw [e0]; simp only [value, a, place]; field_simp; ring
  · simp only [value, a]; ring
  · rw [e2]; simp only [value, a, place]; field_simp; ring

end QMKitChecks.Tones
