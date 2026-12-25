/-
A cloud of helium flown through one Bragg pulse after another, as `demos/parts/ladder.js` works it out for the lab on atom interferometers.
-/
import QMKitChecks.Dft
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-!
# The ladder of momentum states

An atom on rung `r` has the momentum `2r − 1 + q` in `ħk`. Only pulses change `r`, and `q` never changes.

* `mix_exact` : between the 41 velocities at which a pulse is worked out, the code draws the one polynomial that goes through all of them.
* `mirrored` : the pulse for an atom on the upper rung is that for the lower one, seen in a mirror.
* `hit_frame`, `hit_keeps` : a pulse at the time `t` is the same pulse for every `t`, seen from states that turn freely, with the phase of the light on every rung that is climbed.
* `fringe_right` : what `fringe` gives for a phase is what `shares` finds after a pulse with that phase.
* `look_right`, `look_total` : the picture of the cloud is the sum of its waves at each place, and all places together hold what the rung holds.
* `where_start`, `where_step` : the drawn way of an atom is the straight flight with the momentum of the rung that it is on.
* `fall_shifts`, `fall_three` : the phase of falling does not depend on when the clock was started, if the two ways close, and is `2k·g·T²` for three pulses.
* `halves_right`, `partner_right` : what one atom of a pair is left in, once the other is found, is the mixture that `halves` and `add` make.

Left out: the leaving out of what is below a threshold, that the cloud's rungs end at −3 and 4, how good the polynomial is, and the pulse itself, which is in `Bragg.lean`.
-/

open Finset Real

namespace QMKitChecks.Ladder

/-! ### A pulse at the velocities in between -/

section nodes
open Polynomial Lagrange Polynomial.Chebyshev

/-- The angle of the `i`-th node. -/
noncomputable def angleOf (n i : ℕ) : ℝ := π * (i + 1 / 2) / n

/-- `this.nodes`. -/
noncomputable def node (reach : ℝ) (n i : ℕ) : ℝ := reach * cos (angleOf n i)

/-- `bary`. -/
noncomputable def bary (n i : ℕ) : ℝ := (if i % 2 = 1 then -1 else 1) * sin (angleOf n i)

open Classical in
/-- A row of `this.mix`: what each node counts for at the velocity `q`. -/
noncomputable def mix (reach : ℝ) (n : ℕ) (q : ℝ) (i : ℕ) : ℝ :=
  if ∃ k < n, node reach n k = q then (if node reach n i = q then 1 else 0)
  else bary n i / (q - node reach n i) / ∑ k ∈ range n, bary n k / (q - node reach n k)

lemma angle_mem {n i : ℕ} (h : i < n) : 0 < angleOf n i ∧ angleOf n i < π := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast h
  refine ⟨by rw [angleOf]; positivity, ?_⟩
  rw [angleOf, div_lt_iff₀ hn]
  exact mul_lt_mul_of_pos_left (by linarith) pi_pos

lemma node_inj {reach : ℝ} (hr : 0 < reach) (n : ℕ) : Set.InjOn (node reach n) (range n) := fun i hi j hj h => by
  have hi := mem_range.1 (mem_coe.1 hi); have hj := mem_range.1 (mem_coe.1 hj)
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a := angle_mem hi; have b := angle_mem hj
  have := injOn_cos ⟨a.1.le, a.2.le⟩ ⟨b.1.le, b.2.le⟩ (mul_left_cancel₀ hr.ne' h)
  rw [angleOf, angleOf, div_left_inj₀ hn.ne'] at this
  have := mul_left_cancel₀ pi_ne_zero this
  exact_mod_cast (by linarith : (i : ℝ) = j)

/-- `sin (nθ)` at the nodes is 1 and −1 in turn, and `cos (nθ)` is 0. -/
lemma turn_node {n i : ℕ} (h : i < n) : sin (n * angleOf n i) = (if i % 2 = 1 then -1 else 1) ∧ cos (n * angleOf n i) = 0 := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have e : (n : ℝ) * angleOf n i = π / 2 + i * π := by rw [angleOf]; field_simp; ring
  rw [e, sin_add_nat_mul_pi, cos_add_nat_mul_pi, sin_pi_div_two, cos_pi_div_two, mul_zero, mul_one]
  refine ⟨?_, rfl⟩
  split_ifs with h2
  · exact Odd.neg_one_pow (Nat.odd_iff.2 h2)
  · exact Even.neg_one_pow (Nat.even_iff.2 (by omega))

/-- The weights of the code are those of the polynomial through the nodes, but for a factor that all share. -/
lemma bary_weight {reach : ℝ} (hr : 0 < reach) {n : ℕ} (hn : 0 < n) : ∃ c : ℝ, c ≠ 0 ∧ ∀ i < n, nodalWeight (range n) (node reach n) i = c * bary n i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : (T ℝ n).natDegree = n := by rw [natDegree_T]; simp
  have hl : (C reach⁻¹ * X : ℝ[X]).natDegree = 1 := natDegree_C_mul_X _ (inv_ne_zero hr.ne')
  set P : ℝ[X] := (T ℝ n).comp (C reach⁻¹ * X) with hP
  have dP : P.natDegree = n := by rw [hP, natDegree_comp, hd, hl, mul_one]
  have P0 : P ≠ 0 := fun h => by rw [h] at dP; simp at dP; omega
  have at_ : ∀ i, eval (node reach n i) (C reach⁻¹ * X : ℝ[X]) = cos (angleOf n i) := fun i => by simp [node, hr.ne']
  have zero : ∀ i ∈ range n, eval (node reach n i) P = 0 := fun i hi => by
    rw [hP, eval_comp, at_, T_real_cos]; exact_mod_cast (turn_node (mem_range.1 hi)).2
  have whole : P = C P.leadingCoeff * nodal (range n) (node reach n) := by
    refine eq_of_degree_sub_lt_of_eval_index_eq (range n) (node_inj hr n) ?_ fun i hi => by rw [zero i hi, eval_mul, eval_nodal_at_node hi, mul_zero]
    have e : P.degree = (C P.leadingCoeff * nodal (range n) (node reach n)).degree := by
      rw [degree_C_mul (leadingCoeff_ne_zero.2 P0), degree_nodal, degree_eq_natDegree P0, dP, card_range]
    refine (degree_sub_lt_left e P0 ?_).trans_eq ?_
    · rw [leadingCoeff_mul, leadingCoeff_C, nodal_monic.leadingCoeff, mul_one]
    · rw [degree_eq_natDegree P0, dP, card_range]
  have L0 := leadingCoeff_ne_zero.2 P0
  refine ⟨P.leadingCoeff * reach / n, by positivity, fun i hi => ?_⟩
  have s : sin (angleOf n i) ≠ 0 := (sin_pos_of_pos_of_lt_pi (angle_mem hi).1 (angle_mem hi).2).ne'
  have d1 : eval (node reach n i) (derivative P) = P.leadingCoeff * eval (node reach n i) (derivative (nodal (range n) (node reach n))) := by
    conv_lhs => rw [whole]
    rw [derivative_C_mul, eval_mul, eval_C]
  have d2 : eval (node reach n i) (derivative P) = reach⁻¹ * (n * (U ℝ (n - 1 : ℤ)).eval (cos (angleOf n i))) := by
    rw [hP, derivative_comp, derivative_C_mul_X, T_derivative_eq_U, eval_mul, eval_C, eval_comp, at_, eval_mul]; simp
  have u : (U ℝ (n - 1 : ℤ)).eval (cos (angleOf n i)) * sin (angleOf n i) = if i % 2 = 1 then -1 else 1 := by
    rw [U_real_cos, ← (turn_node hi).1]; congr 1; push_cast; ring
  rw [nodalWeight_eq_eval_derivative_nodal (mem_range.2 hi), bary, ← u]
  set w := eval (node reach n i) (derivative (nodal (range n) (node reach n)))
  set v := (U ℝ (n - 1 : ℤ)).eval (cos (angleOf n i))
  have e : P.leadingCoeff * w = reach⁻¹ * (n * v) := d1.symm.trans d2
  have v2 : (v * sin (angleOf n i)) ^ 2 = 1 := by rw [u]; split_ifs <;> norm_num
  have v0 : v ≠ 0 := fun h => by rw [h] at v2; norm_num at v2
  have w0 : w ≠ 0 := fun h => by rw [h, mul_zero] at e; exact (by positivity : reach⁻¹ * (n * v) ≠ 0) e.symm
  field_simp at e ⊢
  linear_combination (-1 : ℝ) * v2 * n - v * sin (angleOf n i) ^ 2 * e

/-- **The numbers of `mix` draw the polynomial through all the nodes**: applied to the values of any polynomial of a degree below their number, 41 in the code, they give its value at `q`. -/
theorem mix_exact {reach : ℝ} (hr : 0 < reach) {n : ℕ} (hn : 0 < n) (p : ℝ[X]) (hp : p.degree < n) (q : ℝ) : ∑ i ∈ range n, mix reach n q i * p.eval (node reach n i)
    = p.eval q := by
  classical
  by_cases h : ∃ k < n, node reach n k = q
  · obtain ⟨k, hk, rfl⟩ := h
    rw [sum_eq_single k]
    · rw [mix, ite_eq_left ⟨k, hk, rfl⟩, ite_eq_left rfl, one_mul]
    · intro i hi hik
      rw [mix, ite_eq_left ⟨k, hk, rfl⟩, ite_eq_right fun e => hik (node_inj hr n hi (mem_coe.2 (mem_range.2 hk)) e), zero_mul]
    · exact fun h => absurd (mem_range.2 hk) h
  · obtain ⟨c, hc, hb⟩ := bary_weight hr hn
    have away : ∀ i ∈ range n, q ≠ node reach n i := fun i hi e => h ⟨i, mem_range.1 hi, e.symm⟩
    have e : ∀ f : ℕ → ℝ, ∑ i ∈ range n, nodalWeight (range n) (node reach n) i * (q - node reach n i)⁻¹ * f i = c * ∑ i ∈ range n, bary n i / (q - node reach n i)
        * f i := fun f => by
      rw [mul_sum]; exact sum_congr rfl fun i hi => by rw [hb i (mem_range.1 hi), div_eq_mul_inv]; ring
    have e1 := e fun _ => 1
    simp only [mul_one] at e1
    conv_rhs => rw [eq_interpolate (node_inj hr n) (by rwa [card_range]) (f := p), eval_interpolate_not_at_node' _ (node_inj hr n) away, e, e1, mul_div_mul_left _ _ hc]
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ => by rw [mix, ite_eq_right h, div_eq_mul_inv _ (∑ k ∈ range n, _)]; ring

end nodes

/-! ### A pulse, and the phases around it -/

section pulse
open Complex
open scoped ComplexConjugate

/-- `momentum(r)` with the spread of the cloud: `2r − 1 + q`. -/
def momentum (q : ℝ) (r : ℤ) : ℝ := 2 * r - 1 + q

/-- **The upper rung is the lower one in a mirror.** If numbers on the rungs move as a pulse of light with the strength `Ω` moves them, for the velocity `q`, then the same numbers read from rung
`1 − r` move so for the velocity `−q`. That is how `#column` finds what a pulse makes of an atom on a rung at or below 0 from one that starts above. -/
theorem mirrored {Ω : ℝ → ℝ} {q : ℝ} {c : ℤ → ℝ → ℂ} (h : ∀ r t, HasDerivAt (c r) (-I * ((momentum q r ^ 2 : ℝ) * c r t + Ω t / 2 * (c (r - 1) t + c (r + 1) t))) t)
    (r : ℤ) (t : ℝ) :
    HasDerivAt (c (1 - r)) (-I * ((momentum (-q) r ^ 2 : ℝ) * c (1 - r) t + Ω t / 2 * (c (1 - (r - 1)) t + c (1 - (r + 1)) t))) t := by
  convert h (1 - r) t using 1
  rw [show momentum (-q) r ^ 2 = momentum q (1 - r) ^ 2 by rw [momentum, momentum]; push_cast; ring, show (1 : ℤ) - (r - 1) = 1 - r + 1 by ring,
    show (1 : ℤ) - (r + 1) = 1 - r - 1 by ring, add_comm (c (1 - r + 1) t)]

/-- The list of velocities read backwards is that of `−q`. -/
theorem q_reversed (half : ℕ) (dq : ℝ) {j : ℕ} (h : j ≤ 2 * half) : (((2 * half - j : ℕ) : ℝ) - half) * dq = -((j - half) * dq) := by
  rw [Nat.cast_sub h]; push_cast; ring

variable {R : ℕ} (low pair : ℤ) (rate q φ t : ℝ) (U : Fin R → Fin R → ℂ)

/-- The rung of a place in the list, `i + RUNGS.low`. -/
def rung (i : Fin R) : ℤ := i + low

/-- The angle `w` in `hit`, from rung `s` to `u`, for a pulse that joins the rungs `pair` and `pair + 1`. -/
noncomputable def turned (pair s u : ℤ) : ℝ := (((u - pair) + (s - pair) - 1 : ℤ) : ℝ) * (4 * (u - s)) * t * rate + φ * (u - s) + 4 * (u - s) * q * t * rate

/-- `hit`, at one velocity: every rung gets its share of every rung there is, turned by that angle. `U` is `#column`, by the rungs. -/
noncomputable def hit (a : Fin R → ℂ) (f : Fin R) : ℂ := ∑ i, U f i * cexp (turned rate q φ t pair (rung low i) (rung low f) * I) * a i

/-- How far rung `i` has turned by itself since the time 0, seen from halfway between the pulse's two rungs, and by the phase `φ` for each rung that it is up. -/
noncomputable def own (i : Fin R) : ℂ := cexp ((momentum q (rung low i - pair) ^ 2 * rate * t + φ * rung low i : ℝ) * I)

/-- **A pulse at the time `t` is the pulse `U` between states that turn by themselves.** The cloud is kept without the turning. To let it turn for the time `t`, meet the pulse, and take the
turning off again gives what `hit` adds up, for every `t`; and `φ` comes on top once for each rung that is climbed. -/
theorem hit_frame (a : Fin R → ℂ) (f : Fin R) : hit low pair rate q φ t U a f = own low pair rate q φ t f * ∑ i, U f i * (conj (own low pair rate q φ t i) * a i) := by
  rw [hit, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have e : cexp (turned rate q φ t pair (rung low i) (rung low f) * I) = own low pair rate q φ t f * conj (own low pair rate q φ t i) := by
    rw [own, own, ← exp_conj, ← Complex.exp_add]
    congr 1
    rw [map_mul, conj_I, conj_ofReal, turned, momentum, momentum]
    push_cast; ring
  rw [e]; ring

/-- Seen from the pulse's own pair, the rates of two rungs differ from those seen from the lowest pair by the same amount for each rung between them, whatever `q` is. That is a phase of the light
that runs on evenly, as the light has that is tuned to a higher pair. -/
theorem tuned (pair s u : ℤ) : momentum q (u - pair) ^ 2 - momentum q (s - pair) ^ 2 = momentum q u ^ 2 - momentum q s ^ 2 - 8 * pair * (u - s) := by
  simp only [momentum]; push_cast; ring

/-- **A pulse that loses no atom keeps every atom at any time and phase.** -/
theorem hit_keeps (hU : ∀ x : Fin R → ℂ, ∑ f, normSq (∑ i, U f i * x i) = ∑ i, normSq (x i)) (a : Fin R → ℂ) : ∑ f, normSq (hit low pair rate q φ t U a f) = ∑ i, normSq (a i) := by
  have one (i : Fin R) : normSq (own low pair rate q φ t i) = 1 := by rw [own, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; norm_num
  simp only [hit_frame, normSq_mul, one, one_mul, hU, normSq_conj]

end pulse

/-! ### The fringe -/

section fringe
open Complex
open scoped ComplexConjugate
variable {R n : ℕ} (low pair : ℤ) (rate : ℝ) (q w : Fin n → ℝ) (t : ℝ) (U : Fin n → Fin R → Fin R → ℂ)

/-- `shares`: how much of a cloud is on a rung, over the velocities `j` with their weights. -/
noncomputable def share (c : Fin n → ℂ) : ℝ := ∑ j, w j * normSq (c j)

/-- `overlap`: `Σ w·a·b*`. -/
noncomputable def overlap (a b : Fin n → ℂ) : ℂ := ∑ j, w j * (a j * conj (b j))

/-- `parts[a]` in `fringe`: what comes of rung `a` alone, with no phase. -/
noncomputable def part (c : Fin n → Fin R → ℂ) (a : Fin R) (j : Fin n) (f : Fin R) : ℂ := hit low pair rate (q j) 0 t (U j) (fun i => if i = a then c j a else 0) f

/-- What `fringe` returns: for every pair of rungs `a ≥ b`, the overlap of what came of them, turned by the phase as often as they are rungs apart, and twice where they differ. -/
noncomputable def fringe (c : Fin n → Fin R → ℂ) (φ : ℝ) (f : Fin R) : ℝ :=
  ∑ a : Fin R, ∑ b : Fin R, if b ≤ a then
    (if a = b then 1 else 2) * ((overlap w (part low pair rate q t U c a · f) (part low pair rate q t U c b · f)).re * Real.cos (((a : ℕ) - (b : ℕ) : ℝ) * φ)
      + (overlap w (part low pair rate q t U c a · f) (part low pair rate q t U c b · f)).im * Real.sin (((a : ℕ) - (b : ℕ) : ℝ) * φ)) else 0

/-- Each pair of two different rungs comes twice in a sum over all pairs. -/
lemma twice (S : Fin R → Fin R → ℝ) (sym : ∀ a b, S a b = S b a) : ∑ a, ∑ b, S a b = ∑ a : Fin R, ∑ b : Fin R, if b ≤ a then (if a = b then 1 else 2) * S a b else 0 := by
  have s1 : ∑ a : Fin R, ∑ b : Fin R, S a b = ∑ a : Fin R, ∑ b : Fin R, (if b ≤ a then S a b else 0) + ∑ a : Fin R, ∑ b : Fin R, if a < b then S a b else 0 := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun b _ => ?_
    by_cases h : b ≤ a
    · rw [ite_eq_left h, ite_eq_right (not_lt.2 h), add_zero]
    · rw [ite_eq_right h, ite_eq_left (not_le.1 h), zero_add]
  have s2 : ∑ a : Fin R, ∑ b : Fin R, (if a < b then S a b else 0) = ∑ a : Fin R, ∑ b : Fin R, if b < a then S a b else 0 := by
    rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [sym]
  rw [s1, s2, ← sum_add_distrib]; refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]; refine sum_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · rw [ite_eq_right (not_le.2 h), ite_eq_right (not_lt.2 h.le), ite_eq_right (not_le.2 h), add_zero]
  · subst h; simp
  · rw [ite_eq_left h.le, ite_eq_left h, ite_eq_left h.le, ite_eq_right h.ne']; ring

/-- What two rungs that are `x − y` apart add between them. -/
noncomputable def between (z : ℂ) (x y φ : ℝ) : ℝ := z.re * Real.cos ((x - y) * φ) + z.im * Real.sin ((x - y) * φ)

lemma between_eq (z : ℂ) (x y φ : ℝ) : between z x y φ = (cexp (((y - x) * φ : ℝ) * I) * z).re := by
  rw [Complex.mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, show (y - x) * φ = -((x - y) * φ) by ring, Real.cos_neg, Real.sin_neg, between]; ring

/-- What is left on one rung, squared, as a sum over pairs of rungs that lead there. -/
lemma pairs_of (z : Fin R → ℂ) (x : Fin R → ℝ) (y φ : ℝ) : normSq (∑ a, cexp ((φ * (y - x a) : ℝ) * I) * z a) = ∑ a, ∑ b, between (z a * conj (z b)) (x a) (x b) φ := by
  rw [← ofReal_re (normSq _), ← mul_conj, map_sum, sum_mul_sum, re_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [re_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [between_eq, map_mul, ← exp_conj, map_mul, conj_I, conj_ofReal, show (((x b - x a) * φ : ℝ) : ℂ) * I = (φ * (y - x a) : ℝ) * I + (φ * (y - x b) : ℝ) * -I by
    push_cast; ring, Complex.exp_add]
  congr 1; ring

lemma between_overlap (a b : Fin n → ℂ) (x y φ : ℝ) : between (overlap w a b) x y φ = ∑ j, w j * between (a j * conj (b j)) x y φ := by
  simp only [between, overlap, re_sum, im_sum, re_ofReal_mul, im_ofReal_mul, mul_add, sum_add_distrib, sum_mul]
  congr 1 <;> exact sum_congr rfl fun j _ => by ring

lemma between_symm (a b : Fin n → ℂ) (x y φ : ℝ) : between (overlap w a b) x y φ = between (overlap w b a) y x φ := by
  have : overlap w b a = conj (overlap w a b) := by
    rw [overlap, overlap, map_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul, map_mul, conj_conj, conj_ofReal, mul_comm (b j)]
  rw [this, between, between, conj_re, conj_im, show (y - x) * φ = -((x - y) * φ) by ring, Real.cos_neg, Real.sin_neg]; ring

/-- A pulse with a phase, rung by rung. -/
lemma hit_parts (c : Fin n → Fin R → ℂ) (φ : ℝ) (f : Fin R) (j : Fin n) :
    hit low pair rate (q j) φ t (U j) (c j) f = ∑ a : Fin R, cexp ((φ * (((f : ℕ) : ℝ) - ((a : ℕ) : ℝ)) : ℝ) * I) * part low pair rate q t U c a j f := by
  rw [hit]
  refine sum_congr rfl fun a _ => ?_
  rw [part, hit, sum_eq_single a (fun i _ h => by rw [ite_eq_right h, mul_zero]) (by simp), ite_eq_left rfl,
    show (turned rate (q j) φ t pair (rung low a) (rung low f) : ℂ) * I = (φ * (((f : ℕ) : ℝ) - ((a : ℕ) : ℝ)) : ℝ) * I + turned rate (q j) 0 t pair (rung low a)
        (rung low f) * I by
      rw [turned, turned, rung, rung]; push_cast; ring, Complex.exp_add]
  ring

/-- **`fringe` is what `shares` would say after the pulse**, for every phase of its light and every output. So the lab may work out one sum and move the phase in it, and need not fly the cloud
again. The code leaves out rungs that are as good as empty. -/
theorem fringe_right (c : Fin n → Fin R → ℂ) (φ : ℝ) (f : Fin R) : fringe low pair rate q w t U c φ f = share w fun j => hit low pair rate (q j) φ t (U j) (c j) f := by
  set S : Fin R → Fin R → ℝ := fun a b => between (overlap w (part low pair rate q t U c a · f) (part low pair rate q t U c b · f)) ((a : ℕ) : ℝ) ((b : ℕ) : ℝ) φ with hS
  have h : share w (fun j => hit low pair rate (q j) φ t (U j) (c j) f) = ∑ a, ∑ b, S a b := by
    rw [share, sum_congr rfl fun j _ => by rw [hit_parts, pairs_of]]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => (between_overlap w _ _ _ _ _).symm
  rw [h, twice S fun a b => between_symm w _ _ _ _ _]
  rfl

end fringe

/-! ### The picture of the cloud -/

section look
open Complex
variable (M h : ℕ) (c : ℕ → ℂ)

/-- `k` in `look`: where the wave `m` of the `2h + 1` that are taken goes in the list of `2M` numbers for the transform. The one of the velocity 0 is `m = h`. -/
def spot (m : ℕ) : ℕ := if h < m then h + 2 * M - m else h - m

/-- The list `a + ib` that goes into the transform. -/
def filled (k : ℕ) : ℂ := ∑ m ∈ range (2 * h + 1), if spot M h m = k then c m else 0

/-- `m` in `look`: which number of the transform belongs to the place `l`. -/
def mid (l : ℕ) : ℕ := if l < M then l + M else l - M

/-- What the transform makes of the list at the place `l`. -/
noncomputable def drawn (l : ℕ) : ℂ := ∑ k ∈ range (2 * M), filled M h c k * cexp (-(2 * π * I * k * (mid M l : ℂ) / (2 * M : ℕ)))

variable {M h}

lemma spot_lt (hh : 2 * h + 1 ≤ 2 * M) {m : ℕ} (hm : m < 2 * h + 1) : spot M h m < 2 * M := by rw [spot]; split_ifs <;> omega

lemma spot_inj (hh : 2 * h + 1 ≤ 2 * M) : Set.InjOn (spot M h) (range (2 * h + 1)) := fun a ha b hb e => by
  have ha := mem_range.1 (mem_coe.1 ha); have hb := mem_range.1 (mem_coe.1 hb)
  rw [spot, spot] at e; split_ifs at e <;> omega

/-- **The transform adds up the waves at the place**: at `l` of `2M` places the wave of the velocity `m − h` stands at `2π(m − h)(l − M)/2M`, with the place 0 in the middle. -/
theorem drawn_eq (hh : 2 * h + 1 ≤ 2 * M) {l : ℕ} (hl : l < 2 * M) :
    drawn M h c l = ∑ m ∈ range (2 * h + 1), c m * cexp ((2 * π * ((m : ℝ) - h) * ((l : ℝ) - M) / (2 * M) : ℝ) * I) := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  simp only [drawn, filled, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  have hm := mem_range.1 hm
  rw [sum_eq_single (spot M h m) (fun k _ hk => by rw [ite_eq_right hk.symm, zero_mul]) (fun h' => absurd (mem_range.2 (spot_lt hh hm)) h'), ite_eq_left rfl]
  congr 1
  -- the two angles differ by whole turns
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (spot M h m : ℂ) * (mid M l : ℂ) + ((m : ℂ) - h) * ((l : ℂ) - M) = z * (2 * M) := by
    have s : ((spot M h m : ℕ) : ℤ) = h - m + (if h < m then 1 else 0) * (2 * M) := by rw [spot]; split_ifs <;> omega
    have r : ((mid M l : ℕ) : ℤ) = l - M + (if l < M then 1 else 0) * (2 * M) := by rw [mid]; split_ifs <;> omega
    refine ⟨((h : ℤ) - m) * (if l < M then 1 else 0) + (if h < m then 1 else 0) * (l - M + (if l < M then 1 else 0) * (2 * M)), ?_⟩
    have : ((spot M h m : ℕ) : ℤ) * ((mid M l : ℕ) : ℤ) + ((m : ℤ) - h) * ((l : ℤ) - M)
        = (((h : ℤ) - m) * (if l < M then 1 else 0) + (if h < m then 1 else 0) * (l - M + (if l < M then 1 else 0) * (2 * M))) * (2 * M) := by rw [s, r]; ring
    exact_mod_cast this
  rw [show -(2 * π * I * (spot M h m : ℂ) * (mid M l : ℂ) / (2 * M : ℕ))
      = ((2 * π * ((m : ℝ) - h) * ((l : ℝ) - M) / (2 * M) : ℝ) : ℂ) * I - z * (2 * π * I) by
    push_cast; field_simp; linear_combination (-1 : ℂ) * hz, Complex.exp_sub, exp_int_mul_two_pi_mul_I, div_one]

/-- **The places together hold what the waves hold**, `2M` times over; the code has divided by that before. -/
theorem drawn_total (hh : 2 * h + 1 ≤ 2 * M) : ∑ l ∈ range (2 * M), normSq (drawn M h c l) = 2 * M * ∑ m ∈ range (2 * h + 1), normSq (c m) := by
  set F : ℕ → ℂ := fun j => ∑ k ∈ range (2 * M), filled M h c k * cexp (-(2 * π * I * k * (j : ℂ) / (2 * M : ℕ))) with hF
  have h1 : ∑ l ∈ range (2 * M), normSq (drawn M h c l) = ∑ j ∈ range (2 * M), normSq (F j) := by
    refine sum_nbij' (mid M) (mid M) ?_ ?_ ?_ ?_ fun l _ => rfl
    all_goals intro l hl; have := mem_range.1 hl
    · exact mem_range.2 (by rw [mid]; split_ifs <;> omega)
    · exact mem_range.2 (by rw [mid]; split_ifs <;> omega)
    · rw [mid, mid]; split_ifs <;> omega
    · rw [mid, mid]; split_ifs <;> omega
  have h2 := sumSq_dft (n := 2 * M) fun k => filled M h c k
  simp only [sumSq] at h2
  rw [Fin.sum_univ_eq_sum_range (fun k => normSq (filled M h c k))] at h2
  have h3 (j : Fin (2 * M)) : dft (fun k : Fin (2 * M) => filled M h c k) j = F j := by
    rw [dft, hF]; exact Fin.sum_univ_eq_sum_range (fun k => filled M h c k * cexp (-(2 * π * I * (k : ℂ) * ((j : ℕ) : ℂ) / (2 * M : ℕ)))) (2 * M)
  simp only [h3] at h2
  rw [Fin.sum_univ_eq_sum_range (fun j => normSq (F j))] at h2
  have h4 : ∑ k ∈ range (2 * M), normSq (filled M h c k) = ∑ m ∈ range (2 * h + 1), normSq (c m) := by
    have at_ : ∀ m ∈ range (2 * h + 1), filled M h c (spot M h m) = c m := fun m hm => by
      rw [filled, sum_eq_single m (fun a ha hne => ite_eq_right fun e => hne (spot_inj hh (mem_coe.2 ha) (mem_coe.2 hm) e)) (fun h' => absurd hm h'), ite_eq_left rfl]
    have e : ∑ m ∈ range (2 * h + 1), normSq (c m) = ∑ m ∈ range (2 * h + 1), normSq (filled M h c (spot M h m)) := sum_congr rfl fun m hm => by rw [at_ m hm]
    rw [e, ← sum_image (f := fun k => normSq (filled M h c k)) (g := spot M h) (spot_inj hh)]
    symm
    refine sum_subset (fun k hk => ?_) fun k _ hk => ?_
    · obtain ⟨m, hm, rfl⟩ := mem_image.1 hk; exact mem_range.2 (spot_lt hh (mem_range.1 hm))
    · rw [filled, sum_eq_zero fun m hm => ite_eq_right fun e => hk (mem_image.2 ⟨m, hm, e⟩), map_zero]
  rw [h1, h2, h4]; push_cast; ring

/-- **The picture is the cloud at the time `t`**: with `dq = 2π/(k·window·fine)`, `dx = window/points` and every `skip`-th velocity, so that `2M·skip = points·fine`, the place `x = (l − M)·dx` gets
the sum of the waves `e^{iqkx}`, each turned by `(2p + q)·q·rate·t` for the momentum `p` of its rung. That is its kinetic energy, less `p²`, which all have alike. -/
theorem look_right (hh : 2 * h + 1 ≤ 2 * M) {l : ℕ} (hl : l < 2 * M) {k window points fine skip : ℝ} (hk : k ≠ 0) (hw : window ≠ 0) (hp : points ≠ 0) (hf : fine ≠ 0)
    (hs : 2 * M * skip = points * fine) (cloud : ℕ → ℂ) (size : ℕ → ℝ) (p rate t : ℝ) :
    let q := fun m : ℕ => ((m : ℝ) - h) * skip * (2 * π / (k * window * fine))
    drawn M h (fun m => size m * cloud m * cexp ((-(2 * p + q m) * q m * rate * t : ℝ) * I)) l
      = ∑ m ∈ range (2 * h + 1), size m * cloud m * cexp ((q m * k * (((l : ℝ) - M) * (window / points)) - ((p + q m) ^ 2 - p ^ 2) * rate * t : ℝ) * I) := by
  intro q
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  rw [drawn_eq _ hh hl]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_assoc (_ * _), ← Complex.exp_add]
  congr 2
  rw [← add_mul, ← ofReal_add]
  congr 2
  have e : q m * k * (((l : ℝ) - M) * (window / points)) = 2 * π * ((m : ℝ) - h) * ((l : ℝ) - M) / (2 * M) := by
    simp only [q]; field_simp; linear_combination ((m : ℝ) - h) * (l - M) * hs
  rw [e]; ring

end look

/-! ### The ways through the lab -/

section ways
variable (v : ℕ → ℝ)

/-- The loop of `where`: over the pulses that come before `t`, with `v i` the speed after `i` of them. -/
noncomputable def walk : List ℝ → ℕ → ℝ → ℝ → ℝ → ℝ
  | [], i, since, x, t => x + v i * (t - since)
  | p :: ps, i, since, x, t => if p < t then walk ps (i + 1) (max p since) (x + v i * (max p since - since)) t else x + v i * (t - since)

/-- `where(way, pulses, at, t)`: `pulses` are the times of the pulses, and `v i` is the momentum of the rung after `i` pulses, times the recoil. -/
noncomputable def place (pulses : List ℝ) (at_ t : ℝ) : ℝ := if t < at_ then v 0 * (t - at_) else walk v pulses 0 (min at_ t) 0 t

lemma walk_here (ps : List ℝ) (i : ℕ) {s t : ℝ} (x : ℝ) (h : ∀ p ∈ ps, p < t → p ≤ s) : ∃ n, walk v ps i s x t = x + v (i + n) * (t - s) ∧ n = ps.countP (· < t) ∨
    ¬ps.Pairwise (· ≤ ·) := by
  induction ps generalizing i with
  | nil => exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  | cons p ps ih =>
    by_cases so : (p :: ps).Pairwise (· ≤ ·)
    · rw [walk]
      split_ifs with hp
      · rw [max_eq_right (h p (by simp) hp), sub_self, mul_zero, add_zero]
        obtain ⟨n, ⟨e, hn⟩ | e⟩ := ih (i + 1) fun q hq => h q (by simp [hq])
        · exact ⟨n + 1, Or.inl ⟨by rw [e, add_right_comm, add_assoc], by rw [hn, List.countP_cons_of_pos (by simpa using hp)]⟩⟩
        · exact absurd (List.pairwise_cons.1 so).2 e
      · refine ⟨0, Or.inl ⟨rfl, ?_⟩⟩
        symm; rw [List.countP_eq_zero]
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simpa using hp
        · have := (List.pairwise_cons.1 so).1 q hq; simp; linarith [not_lt.1 hp]
    · exact ⟨0, Or.inr so⟩

lemma walk_step {ps : List ℝ} (so : ps.Pairwise (· ≤ ·)) (i : ℕ) {since s t : ℝ} (x : ℝ) (hs : since ≤ s) (hst : s ≤ t) (h : ∀ p ∈ ps, p < t → p ≤ s) :
    walk v ps i since x t - walk v ps i since x s = v (i + ps.countP (· < t)) * (t - s) := by
  induction ps generalizing i since x with
  | nil => simp only [walk, List.countP_nil, add_zero]; ring
  | cons p ps ih =>
    have so' := (List.pairwise_cons.1 so).2
    by_cases hp : p < t
    · rw [walk, walk, ite_eq_left hp, List.countP_cons_of_pos (by simpa using hp), show i + (ps.countP (· < t) + 1) = i + 1 + ps.countP (· < t) by ring]
      by_cases hps : p < s
      · rw [ite_eq_left hps]
        exact ih so' _ _ (max_le hps.le hs) fun q hq => h q (by simp [hq])
      · have e : p = s := le_antisymm (h p (by simp) hp) (not_lt.1 hps)
        subst e
        rw [ite_eq_right (lt_irrefl p), max_eq_left hs]
        obtain ⟨n, ⟨e, hn⟩ | e⟩ := walk_here v ps (i + 1) (x + v i * (p - since)) fun q hq => h q (by simp [hq])
        · rw [e, hn]; ring
        · exact absurd so' e
    · have none : (p :: ps).countP (· < t) = 0 := by
        rw [List.countP_eq_zero]
        intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        · simpa using hp
        · have := (List.pairwise_cons.1 so).1 q hq; simp; linarith [not_lt.1 hp]
      rw [walk, walk, ite_eq_right hp, ite_eq_right (by linarith [not_lt.1 hp]), none, add_zero]; ring

/-- The way starts at 0. -/
theorem where_start (pulses : List ℝ) (at_ : ℝ) (so : pulses.Pairwise (· ≤ ·)) : place v pulses at_ at_ = 0 := by
  rw [place, ite_eq_right (lt_irrefl _), min_self]
  obtain ⟨n, ⟨e, -⟩ | e⟩ := walk_here v pulses 0 (s := at_) (t := at_) 0 fun p hp h' => h'.le
  · rw [e]; ring
  · exact absurd so e

/-- **Between two pulses the atom goes straight on, with the momentum of its rung**: as many pulses as came before `t` have changed the rung. Since the stretch may start right at a pulse, the way
has no jumps. -/
theorem where_step {pulses : List ℝ} (so : pulses.Pairwise (· ≤ ·)) {at_ s t : ℝ} (hs : at_ ≤ s) (hst : s ≤ t) (h : ∀ p ∈ pulses, p < t → p ≤ s) :
    place v pulses at_ t - place v pulses at_ s = v (pulses.countP (· < t)) * (t - s) := by
  rw [place, place, ite_eq_right (by linarith), ite_eq_right (by linarith), min_eq_left hs, min_eq_left (hs.trans hst), walk_step v so 0 0 hs hst h, zero_add]

/-- `fall(a, b, pulses)`: `a i` and `b i` are the rungs of the two ways after `i` pulses, and `T i` is the time of pulse `i`. -/
def fall (k g : ℝ) (T : ℕ → ℝ) (n : ℕ) (a b : ℕ → ℤ) : ℝ := ∑ i ∈ range n, ((a (i + 1) - a i : ℤ) - (b (i + 1) - b i : ℤ) : ℝ) * k * g * T i * T i

/-- `fall` is the lattice's own phase: the light's phase goes by `2k` along the way, each rung takes it up once, and the atom has fallen `g·T²/2` at the pulse. -/
theorem fall_light (k g : ℝ) (T : ℕ → ℝ) (n : ℕ) (a b : ℕ → ℤ) :
    fall k g T n a b = ∑ i ∈ range n, ((a (i + 1) - a i : ℤ) : ℝ) * (2 * k * (g * T i ^ 2 / 2)) - ∑ i ∈ range n, ((b (i + 1) - b i : ℤ) : ℝ) * (2 * k * (g * T i ^ 2 / 2)) := by
  rw [fall, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by push_cast; ring

/-- **The phase of falling is the same whenever the clock was started**, for two ways that part and meet: from one rung, to one rung, and with nothing left between them, which is the second
condition. -/
theorem fall_shifts (k g : ℝ) (T : ℕ → ℝ) {n : ℕ} {a b : ℕ → ℤ} (h0 : a 0 = b 0) (hn : a n = b n) (meet : ∑ i ∈ range n, ((a (i + 1) - a i : ℤ) - (b (i + 1) - b i
    : ℤ) : ℝ) * T i = 0) (s : ℝ) :
    fall k g (fun i => T i + s) n a b = fall k g T n a b := by
  have e : ∑ i ∈ range n, ((a (i + 1) - a i : ℤ) - (b (i + 1) - b i : ℤ) : ℝ) = 0 := by
    have h1 := sum_range_sub (fun i => (a i : ℝ)) n
    have h2 := sum_range_sub (fun i => (b i : ℝ)) n
    rw [sum_sub_distrib]; push_cast; rw [h1, h2, h0, hn]; ring
  have : fall k g (fun i => T i + s) n a b = fall k g T n a b + 2 * s * k * g * ∑ i ∈ range n, ((a (i + 1) - a i : ℤ) - (b (i + 1) - b i : ℤ) : ℝ) * T i
      + s ^ 2 * k * g * ∑ i ∈ range n, ((a (i + 1) - a i : ℤ) - (b (i + 1) - b i : ℤ) : ℝ) := by
    rw [fall, fall, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [this, meet, e]; ring

/-- **Three pulses `T` apart, the second a mirror, give `2k·g·T²`**, whenever the first one comes. One way is up between the first two and the other between the last two. -/
theorem fall_three (k g s T : ℝ) (a b : ℕ → ℤ) (r : ℤ) (ha : a 0 = r ∧ a 1 = r + 1 ∧ a 2 = r ∧ a 3 = r) (hb : b 0 = r ∧ b 1 = r ∧ b 2 = r + 1 ∧ b 3 = r) :
    fall k g (fun i => s + i * T) 3 a b = 2 * k * g * T ^ 2 := by
  obtain ⟨a0, a1, a2, a3⟩ := ha; obtain ⟨b0, b1, b2, b3⟩ := hb
  simp only [fall, sum_range_succ, range_zero, sum_empty, a0, a1, a2, a3, b0, b1, b2, b3, zero_add, Nat.reduceAdd]
  push_cast; ring

end ways

/-! ### The other atom of a pair -/

section pair
open Complex
open scoped ComplexConjugate
variable (a d : ℝ) (c : ℂ)

/-- `off` in `halves`: half of the distance between the two worths. -/
noncomputable def off : ℝ := √(((a - d) / 2) ^ 2 + normSq c)

/-- `value`: `(a + d)/2` and `off` more or less. -/
noncomputable def worth (up : Bool) : ℝ := (a + d) / 2 + if up then off a d c else -off a d c

/-- `[u, v]` before it is made 1 long. -/
noncomputable def raw (up : Bool) : ℂ × ℂ :=
  if |worth a d c up - d| < |worth a d c up - a| then (c, ((worth a d c up - a : ℝ) : ℂ)) else (((worth a d c up - d : ℝ) : ℂ), conj c)

/-- `[u, v]` as `halves` returns it. -/
noncomputable def state (up : Bool) : ℂ × ℂ := (raw a d c up).map (· / √(normSq (raw a d c up).1 + normSq (raw a d c up).2)) (· / √(normSq (raw a d c up).1 + normSq
    (raw a d c up).2))

variable {a d c}

lemma worths (up : Bool) : (worth a d c up - a) * (worth a d c up - d) = normSq c := by
  have h : off a d c ^ 2 = ((a - d) / 2) ^ 2 + normSq c := by rw [off, sq_sqrt (add_nonneg (sq_nonneg _) (normSq_nonneg c))]
  cases up <;> simp only [worth, ite_true, Bool.false_eq_true, ite_false] <;> linear_combination h

/-- The parts of a state, times each other. -/
lemma state_parts (h : off a d c ≠ 0) (up : Bool) : let gap := 2 * worth a d c up - a - d
    normSq (state a d c up).1 = (worth a d c up - d) / gap ∧ normSq (state a d c up).2 = (worth a d c up - a) / gap ∧ (state a d c up).1 * conj (state a d c up).2
        = c / (gap : ℝ) := by
  intro gap
  set y := worth a d c up with hy
  have g0 : gap ≠ 0 := by
    have : gap = if up then 2 * off a d c else -(2 * off a d c) := by simp only [gap, worth]; split_ifs <;> ring
    rw [this]; split_ifs <;> simpa using h
  have w : (y - a) * (y - d) = normSq c := worths up
  have key : ∀ (u v : ℂ) (z : ℝ), z ≠ 0 → raw a d c up = (u, v) → normSq u = (y - d) * z → normSq v = (y - a) * z → u * conj v = c * z →
      normSq (state a d c up).1 = (y - d) / gap ∧ normSq (state a d c up).2 = (y - a) / gap ∧ (state a d c up).1 * conj (state a d c up).2 = c / (gap : ℝ) := by
    intro u v z hz hr h1 h2 h3
    have s : normSq u + normSq v = gap * z := by rw [h1, h2]; simp only [gap]; ring
    have p : 0 < gap * z := lt_of_le_of_ne (s ▸ add_nonneg (normSq_nonneg _) (normSq_nonneg _)) (mul_ne_zero g0 hz).symm
    have r : √(gap * z) * √(gap * z) = gap * z := Real.mul_self_sqrt p.le
    have rc : ((√(gap * z) : ℝ) : ℂ) * (√(gap * z) : ℝ) = (gap : ℂ) * z := by exact_mod_cast r
    have r0 : ((√(gap * z) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 p).ne'
    have gc : (gap : ℂ) ≠ 0 := by exact_mod_cast g0
    have zc : (z : ℂ) ≠ 0 := by exact_mod_cast hz
    simp only [state, hr, Prod.map, s]
    refine ⟨?_, ?_, ?_⟩
    · rw [map_div₀, normSq_ofReal, r, h1]; field_simp
    · rw [map_div₀, normSq_ofReal, r, h2]; field_simp
    · rw [map_div₀, conj_ofReal, div_mul_div_comm, rc, h3]; field_simp
  by_cases hc : |y - d| < |y - a|
  · have z : y - a ≠ 0 := fun h => by rw [h, abs_zero] at hc; exact absurd hc (not_lt.2 (abs_nonneg _))
    exact key c ((y - a : ℝ) : ℂ) (y - a) z (ite_eq_left hc) (by linarith) (by rw [normSq_ofReal]) (by rw [conj_ofReal])
  · have z : y - d ≠ 0 := fun h => by
      rw [h, abs_zero, not_lt] at hc
      have := abs_eq_zero.1 (le_antisymm hc (abs_nonneg _))
      exact g0 (by simp only [gap]; linarith)
    exact key ((y - d : ℝ) : ℂ) (conj c) (y - d) z (ite_eq_right hc) (by rw [normSq_ofReal]) (by rw [normSq_conj]; exact w.symm) (by rw [conj_conj, mul_comm])

/-- Two states with such parts have nothing of each other. -/
lemma apart_zero {o : ℝ} (h : o ≠ 0) (hs : o ^ 2 = ((a - d) / 2) ^ 2 + normSq c) {u v u' v' : ℂ} (p1 : normSq u = ((a - d) / 2 + o) / (2 * o)) (p2 : normSq v
    = ((d - a) / 2 + o) / (2 * o))
    (p3 : u * conj v = c / (2 * o : ℝ)) (m1 : normSq u' = ((a - d) / 2 - o) / -(2 * o)) (m2 : normSq v' = ((d - a) / 2 - o) / -(2 * o)) (m3 : u' * conj v' = c / (-(2 * o) : ℝ)) :
    u * conj u' + v * conj v' = 0 := by
  rw [← normSq_eq_zero]
  have e : normSq (u * conj u' + v * conj v') = normSq u * normSq u' + normSq v * normSq v' + 2 * ((u * conj v) * conj (u' * conj v')).re := by
    rw [normSq_add, normSq_mul, normSq_mul, normSq_conj, normSq_conj]
    congr 3
    simp only [map_mul, conj_conj]; ring
  have q : ((c / (2 * o : ℝ)) * conj (c / (-(2 * o) : ℝ))).re = normSq c / ((2 * o) * -(2 * o)) := by
    rw [map_div₀, conj_ofReal, div_mul_div_comm, mul_conj, ← ofReal_mul, ← ofReal_div, ofReal_re]
  rw [e, p1, p2, m1, m2, p3, m3, q]
  field_simp; linear_combination (8 : ℝ) * hs

/-- **`halves` takes the mixture apart into two states** that are 1 long and have nothing of each other: each times its worth, they add up to `[[a, c], [c*, d]]` again. Where `off` is below `10⁻¹⁵`
the code gives the two states it was asked in, with the mean worth, which is right to that much. -/
theorem halves_right (h : off a d c ≠ 0) :
    (∀ up, normSq (state a d c up).1 + normSq (state a d c up).2 = 1)
    ∧ worth a d c true * normSq (state a d c true).1 + worth a d c false * normSq (state a d c false).1 = a
    ∧ worth a d c true * normSq (state a d c true).2 + worth a d c false * normSq (state a d c false).2 = d
    ∧ worth a d c true * ((state a d c true).1 * conj (state a d c true).2) + worth a d c false * ((state a d c false).1 * conj (state a d c false).2) = c
    ∧ (state a d c true).1 * conj (state a d c false).1 + (state a d c true).2 * conj (state a d c false).2 = 0 := by
  have p := state_parts (c := c) h true
  have m := state_parts (c := c) h false
  have g1 : 2 * worth a d c true - a - d = 2 * off a d c := by simp only [worth, ite_true]; ring
  have g2 : 2 * worth a d c false - a - d = -(2 * off a d c) := by simp only [worth, Bool.false_eq_true, ite_false]; ring
  simp only [g1, g2] at p m
  obtain ⟨p1, p2, p3⟩ := p; obtain ⟨m1, m2, m3⟩ := m
  have hw : worth a d c true = (a + d) / 2 + off a d c := by simp [worth]
  have hv : worth a d c false = (a + d) / 2 - off a d c := by simp [worth]; ring
  have hs : off a d c ^ 2 = ((a - d) / 2) ^ 2 + normSq c := by rw [off, sq_sqrt (add_nonneg (sq_nonneg _) (normSq_nonneg c))]
  have hc : ((off a d c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  refine ⟨fun up => ?_, ?_, ?_, ?_, ?_⟩
  · cases up
    · rw [m1, m2, hv]; field_simp; ring
    · rw [p1, p2, hw]; field_simp; ring
  · rw [p1, m1, hw, hv]; field_simp; ring
  · rw [p2, m2, hw, hv]; field_simp; ring
  · rw [p3, m3, hw, hv]; push_cast; field_simp; ring
  · exact apart_zero h hs (by rw [p1, hw]; ring) (by rw [p2, hw]; ring) p3 (by rw [m1, hv]; ring) (by rw [m2, hv]; ring) m3

variable {n : ℕ}

/-- **What is left of a pair once one of its atoms is found.** The two atoms start on different rungs, as `f₁` and `f₀`, and either may be the one that is found, at velocity `j` with the amplitude
`e₀ j` or `e₁ j`. The other is then `e₀ j·f₁ + e₁ j·f₀`, with the weight `w j` and a half. The two clouds that the lab flies on, by `halves` and `add`, are that very mixture, and neither has a worth
below 0, so that the code's `max(value, 0)` changes nothing. -/
theorem partner_right (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (e₀ e₁ : Fin n → ℂ) (h : off (share w e₀ / 2) (share w e₁ / 2) (overlap w e₀ e₁ / 2) ≠ 0) :
    let s := state (share w e₀ / 2) (share w e₁ / 2) (overlap w e₀ e₁ / 2)
    let y := worth (share w e₀ / 2) (share w e₁ / 2) (overlap w e₀ e₁ / 2)
    (∀ up, 0 ≤ y up) ∧ ∀ f₁ f₀ g₁ g₀ : ℂ,
      ∑ up, y up * (((s up).1 * f₁ + (s up).2 * f₀) * conj ((s up).1 * g₁ + (s up).2 * g₀)) = ∑ j, w j * ((e₀ j * f₁ + e₁ j * f₀) * conj (e₀ j * g₁ + e₁ j * g₀)) / 2 := by
  intro s y
  obtain ⟨h1, h2, h3, h4, h5⟩ := halves_right h
  have sum_eq (f₁ f₀ g₁ g₀ : ℂ) :
      ∑ up, y up * (((s up).1 * f₁ + (s up).2 * f₀) * conj ((s up).1 * g₁ + (s up).2 * g₀)) = ∑ j, w j * ((e₀ j * f₁ + e₁ j * f₀) * conj (e₀ j * g₁ + e₁ j * g₀)) / 2 := by
    have h2c : (y true : ℂ) * ((s true).1 * conj (s true).1) + y false * ((s false).1 * conj (s false).1) = (share w e₀ : ℝ) / 2 := by
      rw [mul_conj, mul_conj]; exact_mod_cast congrArg ofReal h2
    have h3c : (y true : ℂ) * ((s true).2 * conj (s true).2) + y false * ((s false).2 * conj (s false).2) = (share w e₁ : ℝ) / 2 := by
      rw [mul_conj, mul_conj]; exact_mod_cast congrArg ofReal h3
    have h4c : (y true : ℂ) * ((s true).2 * conj (s true).1) + y false * ((s false).2 * conj (s false).1) = conj (overlap w e₀ e₁) / 2 := by
      have := congrArg conj h4
      simp only [map_add, map_mul, map_div₀, conj_ofReal, conj_conj, map_ofNat] at this
      rw [← this]; ring
    have r : ∑ j, w j * ((e₀ j * f₁ + e₁ j * f₀) * conj (e₀ j * g₁ + e₁ j * g₀)) / 2 = (share w e₀ : ℝ) / 2 * (f₁ * conj g₁) + (share w e₁ : ℝ) / 2 * (f₀ * conj g₀)
        + overlap w e₀ e₁ / 2 * (f₁ * conj g₀) + conj (overlap w e₀ e₁) / 2 * (f₀ * conj g₁) := by
      simp only [share, overlap, map_sum, ofReal_sum, div_eq_mul_inv, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [map_mul, map_add, conj_conj, conj_ofReal, ofReal_mul, ← mul_conj]; ring
    rw [r, ← h2c, ← h3c, ← h4c]
    conv_rhs => rw [← h4]
    rw [Fintype.sum_bool]
    simp only [map_add, map_mul]; ring
  refine ⟨fun up => ?_, sum_eq⟩
  -- the worth is the mean of the mixture in its own state
  have v (up : Bool) : y up = ∑ j, w j * normSq (e₀ j * conj (s up).1 + e₁ j * conj (s up).2) / 2 := by
    have hs := sum_eq (conj (s up).1) (conj (s up).2) (conj (s up).1) (conj (s up).2)
    have r : ∑ j, (w j : ℂ) * ((e₀ j * conj (s up).1 + e₁ j * conj (s up).2) * conj (e₀ j * conj (s up).1 + e₁ j * conj (s up).2)) / 2
        = ((∑ j, w j * normSq (e₀ j * conj (s up).1 + e₁ j * conj (s up).2) / 2 : ℝ) : ℂ) := by
      push_cast; exact sum_congr rfl fun j _ => by rw [mul_conj]
    rw [r, Fintype.sum_bool] at hs
    have o : (s true).1 * conj (s false).1 + (s true).2 * conj (s false).2 = 0 := h5
    have o' : (s false).1 * conj (s true).1 + (s false).2 * conj (s true).2 = 0 := by
      have := congrArg conj o; simp only [map_add, map_mul, conj_conj, map_zero] at this; rw [← this]; ring
    have u (up : Bool) : (s up).1 * conj (s up).1 + (s up).2 * conj (s up).2 = 1 := by rw [mul_conj, mul_conj]; exact_mod_cast congrArg ofReal (h1 up)
    have : (y up : ℂ) = ((∑ j, w j * normSq (e₀ j * conj (s up).1 + e₁ j * conj (s up).2) / 2 : ℝ) : ℂ) := by
      rw [← hs]
      cases up
      · rw [o, u false]; simp
      · rw [o', u true]; simp
    exact_mod_cast this
  rw [v up]
  exact sum_nonneg fun j _ => by have := hw j; have := normSq_nonneg (e₀ j * conj (s up).1 + e₁ j * conj (s up).2); positivity

end pair

end QMKitChecks.Ladder
