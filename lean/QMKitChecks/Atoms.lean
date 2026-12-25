/-
The atoms of the periodic table lab, `demos/parts/atoms.js`: one electron on a grid of radii, the field of the others, and the turns that make the two agree.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
/-!
# An atom that is at rest in its own field

The radii are evenly spaced in their logarithm, `r = e^s` with steps `H`, and a wave is kept as `y`, with `u(r) = √r·y(ln r)`.

* `radial` : if `y'' = ((l + ½)² + 2r²(V − E)) y` then `u` solves the radial Schrödinger equation with `l(l + 1)`. That is the `q` of `nodes` and `wave`.
* `out_step`, `back_step` : both walks go by Numerov's rule for that equation, the one from the nucleus and the one from outside.
* `nodes_grow` : the number of zeros that `nodes` counts never falls as the energy grows, with its early end taken into account.
* `level_right` : so the halving in `level` closes in on the one energy at which the count passes the number of inner zeros, to the width that it stops at.
* `wave_steps`, `wave_whole` : the wave that is joined from both ends goes by the rule at every radius but the one where they are joined, and holds one electron.
* `field_right`, `field_outside` : the push of the others is that of thin shells, each like a charge at the nucleus from outside and like none from inside. Far out all that is left is the charge
  of the ion.
* `exchange_rate` : exchange is the rate at which the energy `−¾(3/π)^⅓ n^{4/3}` of an even electron gas changes with its density.
* `turns_total`, `settled_near` : the turns of `settleField` end up with the right number of electrons from any start, and where they stop, the cloud is as near to its own waves as `off` says.

Not here: that the turns arrive, how far the energies on the grid are from those of the atom, that the ends of the grid do not matter, and whether the lowest subshell is the one that nature takes.
-/

open Finset Real

namespace QMKitChecks.Atoms

/-! ### The equation on a grid of logarithms -/

/-- `spin + 2 r² (V − E)`, which `nodes` and `wave` have in common. -/
noncomputable def q (l : ℕ) (r V E : ℝ) : ℝ := ((l : ℝ) + 1 / 2) ^ 2 + 2 * r * r * (V - E)

/-- **`u = √r·y(ln r)` solves the radial equation** `u'' = (l(l + 1)/r² + 2(V − E)) u`, if `y'' = q·y` in the logarithm. A `q` with `l(l + 1)` in place of `(l + ½)²` would be wrong. -/
theorem radial {l : ℕ} {V y y' : ℝ → ℝ} {E : ℝ} (h1 : ∀ s, HasDerivAt y (y' s) s) (h2 : ∀ s, HasDerivAt y' (q l (exp s) (V (exp s)) E * y s) s) :
    ∃ u' : ℝ → ℝ, ∀ r, 0 < r → HasDerivAt (fun r => √r * y (log r)) (u' r) r ∧ HasDerivAt u' ((l * (l + 1) / r ^ 2 + 2 * (V r - E)) * (√r * y (log r))) r := by
  refine ⟨fun r => (y (log r) / 2 + y' (log r)) / √r, fun r hr => ?_⟩
  have s0 : √r ≠ 0 := (sqrt_pos.2 hr).ne'
  have s2 : √r ^ 2 = r := sq_sqrt hr.le
  have d0 := hasDerivAt_sqrt hr.ne'
  have dl := hasDerivAt_log hr.ne'
  have d1 : HasDerivAt (fun r => y (log r)) (y' (log r) * r⁻¹) r := (h1 (log r)).comp r dl
  have d2 : HasDerivAt (fun r => y' (log r)) (q l r (V r) E * y (log r) * r⁻¹) r := by
    have := (h2 (log r)).comp r dl; rwa [exp_log hr] at this
  constructor
  · convert d0.mul d1 using 1
    field_simp; rw [s2]; ring
  · convert ((d1.div_const 2).add d2).div d0 s0 using 1
    simp only [Pi.add_apply, q]
    field_simp
    simp only [s2, pow_succ, pow_zero, one_mul]
    ring_nf
    simp only [s2]
    ring

/-! ### Two walks by Numerov's rule -/

section walks
variable (f : ℕ → ℝ)

/-- `f(i) = 1 − (H²/12) q(i)`. -/
noncomputable def factor (H : ℝ) (l : ℕ) (R V : ℕ → ℝ) (E : ℝ) (i : ℕ) : ℝ := 1 - H * H / 12 * q l (R i) (V i) E

/-- The walk from the nucleus, from its first two values. -/
noncomputable def out (a b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | i + 2 => ((12 - 10 * f (i + 1)) * out a b (i + 1) - f i * out a b i) / f (i + 2)

/-- The walk inward from the place `last`, `k` steps on: `back[last − k]`. It starts from 0 and `10⁻³⁰`. -/
noncomputable def back (last : ℕ) : ℕ → ℝ
  | 0 => 1e-30
  | 1 => (12 - 10 * f last) * 1e-30 / f (last - 1)
  | k + 2 => ((12 - 10 * f (last - (k + 1))) * back last (k + 1) - f (last - k) * back last k) / f (last - (k + 2))

/-- Numerov's rule at the place `i`: `f·y` bends by `H² q y` there, which is `12(1 − f)y`. -/
def Rule (y : ℕ → ℝ) (i : ℕ) : Prop := f (i + 1) * y (i + 1) - 2 * (f i * y i) + f (i - 1) * y (i - 1) = 12 * (1 - f i) * y i

variable {f}

/-- **The walk from the nucleus goes by the rule.** -/
theorem out_step {i : ℕ} (hf : f (i + 1) ≠ 0) (a b : ℝ) (hi : 0 < i) : Rule f (out f a b) i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Rule, out, mul_div_cancel₀ _ hf, Nat.add_sub_cancel]; ring

/-- **So does the walk inward**, up to the place that it starts at, with 0 beyond it. -/
theorem back_step (hf : ∀ i, f i ≠ 0) {last i : ℕ} (h0 : 0 < i) (h : i ≤ last) : Rule f (fun j => if j ≤ last then back f last (last - j) else 0) i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Rule]
  simp only [Nat.add_sub_cancel, h, ite_true, show j ≤ last by omega]
  by_cases h1 : j + 1 = last
  · subst h1
    rw [ite_eq_right (by omega), Nat.sub_self, show j + 1 - j = 1 by omega, back, back, Nat.add_sub_cancel, mul_div_cancel₀ _ (hf _)]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, last = j + 1 + (k + 1) := ⟨last - j - 2, by omega⟩
    rw [ite_eq_left (by omega), show j + 1 + (k + 1) - (j + 1 + 1) = k by omega, show j + 1 + (k + 1) - (j + 1) = k + 1 by omega, show j + 1 + (k + 1) - j = k + 2 by omega, back,
      show j + 1 + (k + 1) - (k + 1) = j + 1 by omega, show j + 1 + (k + 1) - k = j + 1 + 1 by omega, show j + 1 + (k + 1) - (k + 2) = j by omega, mul_div_cancel₀ _ (hf _)]
    ring

end walks

/-! ### Counting zeros -/

section count
variable {f f' : ℕ → ℝ} {c : ℝ}

/-- How often the wave has changed its sign between the places 1 and `m`, as the loop of `nodes` counts it: `c·b < 0`. That loop also makes the wave smaller when it is too large, which takes
no sign away. -/
noncomputable def changes (y : ℕ → ℝ) (m : ℕ) : ℕ := #{i ∈ Ico 1 m | y (i + 1) * y i < 0}

/-- The numbers `f·y` of two neighbours, one over the other. -/
noncomputable def ratio (f y : ℕ → ℝ) (i : ℕ) : ℝ := f (i + 1) * y (i + 1) / (f i * y i)

lemma ratio_step {y : ℕ → ℝ} {i : ℕ} (_a : f i ≠ 0) (b : f (i + 1) ≠ 0) (_c : y i ≠ 0) (d : y (i + 1) ≠ 0) (r : Rule f y (i + 1)) : ratio f y (i + 1) = 12 / f (i
    + 1) - 10 - 1 / ratio f y i := by
  rw [Rule, Nat.add_sub_cancel] at r
  rw [ratio, ratio]; field_simp; linear_combination r

lemma changes_ratio {y : ℕ → ℝ} {m : ℕ} (hf : ∀ i ≤ m, 0 < f i) (hy : ∀ i ≤ m, y i ≠ 0) : changes y m = #{i ∈ Ico 1 m | ratio f y i < 0} := by
  rw [changes]
  congr 1
  refine filter_congr fun i hi => ?_
  have hi := mem_Ico.1 hi
  have y0 := hy i (by omega)
  have e : ratio f y i = f (i + 1) / f i * (y (i + 1) * y i) / y i ^ 2 := by have := (hf i (by omega)).ne'; rw [ratio]; field_simp
  have p : 0 < f (i + 1) / f i := div_pos (hf _ (by omega)) (hf _ (by omega))
  have s : 0 < y i ^ 2 := by positivity
  rw [e, div_neg_iff]
  constructor
  · intro h; exact Or.inr ⟨mul_neg_of_pos_of_neg p h, s⟩
  · rintro (h | h)
    · exact absurd h.2 (not_lt.2 s.le)
    · exact (mul_neg_iff.1 h.1).resolve_right (fun h' => absurd h'.1 (not_lt.2 p.le)) |>.2

/-- Two walks of which the second has the smaller numbers `12/f − 10`: the second has turned over at least as often, and where as often, it is nearer to turning again. -/
lemma compare {M : ℕ} {x x' : ℕ → ℝ} {k k' : ℕ → ℝ} (hx : ∀ i < M, x i ≠ 0) (hx' : ∀ i < M, x' i ≠ 0) (h : ∀ i, i + 1 < M → x (i + 1) = k i - 1 / x i)
    (h' : ∀ i, i + 1 < M → x' (i + 1) = k' i - 1 / x' i) (hk : ∀ i, i + 1 < M → k' i ≤ k i) (h1 : x' 1 ≤ x 1) {m : ℕ} (hm : 1 ≤ m) (hmM : m < M) :
    #{i ∈ Ico 1 m | x i < 0} < #{i ∈ Ico 1 m | x' i < 0} ∨ #{i ∈ Ico 1 m | x i < 0} = #{i ∈ Ico 1 m | x' i < 0} ∧ x' m ≤ x m := by
  induction m, hm using Nat.le_induction with
  | base => right; exact ⟨by simp, h1⟩
  | succ m hm ih =>
    have grow (z : ℕ → ℝ) : #{i ∈ Ico 1 (m + 1) | z i < 0} = #{i ∈ Ico 1 m | z i < 0} + if z m < 0 then 1 else 0 := by
      rw [← Finset.insert_Ico_right_eq_Ico_add_one hm, filter_insert]
      split_ifs
      · rw [card_insert_of_notMem (by simp)]
      · rfl
    have ih := ih (by omega)
    have kk := hk m hmM
    rw [grow, grow, h m hmM, h' m hmM]
    rcases lt_or_gt_of_ne (hx m (by omega)) with a | a <;> rcases lt_or_gt_of_ne (hx' m (by omega)) with b | b
    · rw [ite_eq_left a, ite_eq_left b]
      rcases ih with ih | ⟨e, ih⟩
      · left; omega
      · right; refine ⟨by omega, ?_⟩
        have := one_div_le_one_div_of_neg_of_le a ih; linarith
    · rw [ite_eq_left a, ite_eq_right (not_lt.2 b.le)]
      rcases ih with ih | ⟨e, ih⟩
      · rcases Nat.lt_or_ge (#{i ∈ Ico 1 m | x i < 0} + 1) (#{i ∈ Ico 1 m | x' i < 0}) with g | g
        · left; omega
        · right; refine ⟨by omega, ?_⟩
          have := one_div_neg.2 a; have := one_div_pos.2 b; linarith
      · linarith
    · rw [ite_eq_right (not_lt.2 a.le), ite_eq_left b]
      left; rcases ih with ih | ⟨e, ih⟩ <;> omega
    · rw [ite_eq_right (not_lt.2 a.le), ite_eq_right (not_lt.2 b.le)]
      rcases ih with ih | ⟨e, ih⟩
      · left; omega
      · right; refine ⟨by omega, ?_⟩
        have := one_div_le_one_div_of_le b ih; linarith

/-- The loop of `nodes`, with so many places left and at the place `i`. It ends early after the tenth place, where the next `f` is below 0.8. -/
noncomputable def loop (f y : ℕ → ℝ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | left + 1, i => if f (i + 1) < 0.8 ∧ 9 < i then 0 else (if y (i + 1) * y i < 0 then 1 else 0) + loop f y left (i + 1)

/-- `nodes`, on a grid of `N` places. -/
noncomputable def nodes (f y : ℕ → ℝ) (N : ℕ) : ℕ := loop f y (N - 2) 1

/-- The place at which that loop ends. -/
noncomputable def stop (f : ℕ → ℝ) : ℕ → ℕ → ℕ
  | 0, i => i
  | left + 1, i => if f (i + 1) < 0.8 ∧ 9 < i then i else stop f left (i + 1)

lemma le_stop (f : ℕ → ℝ) (left i : ℕ) : i ≤ stop f left i := by
  induction left generalizing i with
  | zero => exact le_rfl
  | succ left ih => rw [stop]; split_ifs; exacts [le_rfl, (Nat.le_succ i).trans (ih (i + 1))]

lemma loop_eq (f y : ℕ → ℝ) (left i : ℕ) : loop f y left i = #{j ∈ Ico i (stop f left i) | y (j + 1) * y j < 0} := by
  induction left generalizing i with
  | zero => simp [loop, stop]
  | succ left ih =>
    rw [loop, stop]
    split_ifs with h1 h2
    · simp
    · rw [ih, ← Finset.insert_Ico_add_one_left_eq_Ico (by have := le_stop f left (i + 1); omega : i < stop f left (i + 1)), filter_insert, ite_eq_left h2,
        card_insert_of_notMem (by simp), add_comm]
    · rw [ih, ← Finset.insert_Ico_add_one_left_eq_Ico (by have := le_stop f left (i + 1); omega : i < stop f left (i + 1)), filter_insert, ite_eq_right h2, zero_add]

lemma nodes_eq (f y : ℕ → ℝ) (N : ℕ) : nodes f y N = changes y (stop f (N - 2) 1) := loop_eq f y _ _

lemma stop_mono (h : ∀ i, f i ≤ f' i) (left i : ℕ) : stop f left i ≤ stop f' left i := by
  induction left generalizing i with
  | zero => exact le_rfl
  | succ left ih =>
    rw [stop, stop]
    split_ifs with h1 h3 h2
    · exact le_rfl
    · exact (Nat.le_succ i).trans (le_stop f' left _)
    · exact absurd ⟨(h _).trans_lt h2.1, h2.2⟩ h1
    · exact ih _

lemma changes_mono (y : ℕ → ℝ) {m m' : ℕ} (h : m ≤ m') : changes y m ≤ changes y m' :=
  card_le_card (filter_subset_filter _ (Ico_subset_Ico_right h))

/-- **More energy, more zeros.** `f` and `f'` belong to one potential and two energies, so that `f'` is nowhere smaller, and both walks start with the same two values, the second `c` times the
first. Then the second walk counts at least as many changes of sign as the first, up to where each one ends. Up to where the first one ends its `f` must be above 0, and neither wave may be 0
right at a place of the grid. -/
theorem nodes_grow {N : ℕ} (hf : ∀ i ≤ stop f (N - 2) 1, 0 < f i) (h : ∀ i, f i ≤ f' i) {a : ℝ} (ha : 0 < a) (hc : 1 ≤ c) (h0 : f 0 ≤ 12)
    (hy : ∀ i ≤ stop f (N - 2) 1, out f a (a * c) i ≠ 0) (hy' : ∀ i ≤ stop f (N - 2) 1, out f' a (a * c) i ≠ 0) : nodes f (out f a (a * c)) N ≤ nodes f' (out f' a (a * c)) N := by
  rw [nodes_eq, nodes_eq]
  refine le_trans ?_ (changes_mono _ (stop_mono h _ 1))
  have M1 := le_stop f (N - 2) 1
  set M := stop f (N - 2) 1 with hM
  have hf' : ∀ i ≤ M, 0 < f' i := fun i hi => (hf i hi).trans_le (h i)
  rw [changes_ratio hf hy, changes_ratio hf' hy']
  rcases M1.eq_or_lt with e | M1
  · rw [← e]; simp
  set x := ratio f (out f a (a * c)) with hxd
  set x' := ratio f' (out f' a (a * c)) with hxd'
  have n0 : ∀ i < M, x i ≠ 0 := fun i hi => div_ne_zero (mul_ne_zero (hf _ hi).ne' (hy _ hi)) (mul_ne_zero (hf _ hi.le).ne' (hy _ hi.le))
  have n0' : ∀ i < M, x' i ≠ 0 := fun i hi => div_ne_zero (mul_ne_zero (hf' _ hi).ne' (hy' _ hi)) (mul_ne_zero (hf' _ hi.le).ne' (hy' _ hi.le))
  have s : ∀ i, i + 1 < M → x (i + 1) = 12 / f (i + 1) - 10 - 1 / x i := fun i hi =>
    ratio_step (hf i (by omega)).ne' (hf _ hi.le).ne' (hy i (by omega)) (hy _ hi.le) (out_step (hf _ hi).ne' a (a * c) (by omega))
  have s' : ∀ i, i + 1 < M → x' (i + 1) = 12 / f' (i + 1) - 10 - 1 / x' i := fun i hi =>
    ratio_step (hf' i (by omega)).ne' (hf' _ hi.le).ne' (hy' i (by omega)) (hy' _ hi.le) (out_step (hf' _ hi).ne' a (a * c) (by omega))
  have first : x' 1 ≤ x 1 := by
    have e : x 0 = f 1 * c / f 0 := by rw [hxd, ratio]; simp only [out]; field_simp
    have e' : x' 0 = f' 1 * c / f' 0 := by rw [hxd', ratio]; simp only [out]; field_simp
    have c0 : 0 < c := by linarith
    have p0 := hf 0 (by omega); have p1 := hf 1 M1.le; have p0' := hf' 0 (by omega); have p1' := hf' 1 M1.le
    have t := s 0 M1; have t' := s' 0 M1
    rw [zero_add] at t t'
    rw [t, t', e, e', one_div_div, one_div_div]
    have a1 : f 0 / (f' 1 * c) ≤ f' 0 / (f' 1 * c) := div_le_div_of_nonneg_right (h 0) (by positivity)
    have a2 : 12 / f 1 - 12 / f' 1 - (f 0 / (f 1 * c) - f 0 / (f' 1 * c)) = (12 - f 0 / c) * (1 / f 1 - 1 / f' 1) := by field_simp
    have a3 : 0 ≤ 1 / f 1 - 1 / f' 1 := sub_nonneg.2 (one_div_le_one_div_of_le p1 (h 1))
    have a4 : f 0 / c ≤ 12 := (div_le_self p0.le hc).trans h0
    have := mul_nonneg (sub_nonneg.2 a4) a3
    linarith
  clear_value M
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have grow (z : ℕ → ℝ) : #{i ∈ Ico 1 (m + 1) | z i < 0} = #{i ∈ Ico 1 m | z i < 0} + if z m < 0 then 1 else 0 := by
    rw [← Finset.insert_Ico_right_eq_Ico_add_one (by omega), filter_insert]
    split_ifs
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  rw [grow, grow]
  rcases compare n0 n0' s s' (fun i hi => by have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 12) (hf (i + 1) hi.le) (h (i + 1)); linarith) first
    (by omega : 1 ≤ m) (by omega) with g | ⟨g, g'⟩
  · split_ifs <;> omega
  · rw [g]
    split_ifs with h1 h2 <;> first | omega | exact absurd (g'.trans_lt h1) h2

/-- What `nodes` is given for two energies: `f` grows with the energy at every radius. -/
theorem factor_mono (H : ℝ) (l : ℕ) (R V : ℕ → ℝ) {E E' : ℝ} (h : E ≤ E') (i : ℕ) : factor H l R V E i ≤ factor H l R V E' i := by
  have : factor H l R V E' i - factor H l R V E i = H ^ 2 * R i ^ 2 * (E' - E) / 6 := by rw [factor, factor, q, q]; ring
  have : 0 ≤ H ^ 2 * R i ^ 2 * (E' - E) / 6 := by have := sub_nonneg.2 h; positivity
  linarith

end count

/-! ### Halving -/

section halving
variable (nodes : ℝ → ℕ) (inner : ℕ)

/-- The two bounds that `level` starts with, made closer by a guess where the guess holds. -/
noncomputable def begin_ (low high near : ℝ) : ℝ × ℝ :=
  if near < 0 then (if 1.02 * near > low ∧ nodes (1.02 * near) ≤ inner then 1.02 * near else low, if 0.98 * near < high ∧ nodes (0.98 * near) > inner then 0.98
      * near else high) else (low, high)

/-- One turn of the loop. -/
noncomputable def turn (b : ℝ × ℝ) : ℝ × ℝ := if nodes ((b.1 + b.2) / 2) > inner then (b.1, (b.1 + b.2) / 2) else ((b.1 + b.2) / 2, b.2)

variable {nodes inner}

/-- **`level` finds the energy where the count passes `inner`**, the number of zeros that the wave has inside: every energy below it has no more than that, every energy above it has more, and
once the loop has ended the answer is within half of the width that it ends at. This needs a count that never falls (`nodes_grow`), and that the subshell is held at all, which `high` says. A guess
that is far off does no harm. -/
theorem level_right (mono : ∀ E E', E ≤ E' → nodes E ≤ nodes E') {low high : ℝ} (hl : nodes low ≤ inner) (hh : inner < nodes high) (near : ℝ) (n : ℕ) :
    let b := (turn nodes inner)^[n] (begin_ nodes inner low high near)
    ∃ e, (∀ E < e, nodes E ≤ inner) ∧ (∀ E > e, inner < nodes E) ∧ |(b.1 + b.2) / 2 - e| ≤ (b.2 - b.1) / 2 := by
  intro b
  have key : nodes b.1 ≤ inner ∧ inner < nodes b.2 := by
    simp only [b]
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id, begin_]
      split_ifs with h h1 h2 h2 <;> constructor <;> first | assumption | exact h1.2 | exact h2.2
    | succ n ih =>
      rw [Function.iterate_succ_apply', turn]
      split_ifs with h
      · exact ⟨ih.1, h⟩
      · exact ⟨not_lt.1 h, ih.2⟩
  -- the energies with a small count end somewhere
  set S := {E | nodes E ≤ inner} with hS
  have ne : S.Nonempty := ⟨b.1, key.1⟩
  have up : ∀ E ∈ S, E ≤ b.2 := fun E hE => by
    by_contra h
    exact absurd (mono _ _ (not_le.1 h).le) (not_le.2 (lt_of_le_of_lt hE key.2))
  have bdd : BddAbove S := ⟨b.2, up⟩
  refine ⟨sSup S, fun E hE => ?_, fun E hE => ?_, ?_⟩
  · obtain ⟨E', h1, h2⟩ := exists_lt_of_lt_csSup ne hE
    exact (mono _ _ h2.le).trans h1
  · by_contra h
    exact absurd (le_csSup bdd (not_lt.1 h : E ∈ S)) (not_le.2 hE)
  · have a := le_csSup bdd (key.1 : b.1 ∈ S)
    have c := csSup_le ne up
    rw [abs_le]; constructor <;> linarith

/-- Each turn halves the width, so the loop ends. -/
theorem turn_width (b : ℝ × ℝ) : (turn nodes inner b).2 - (turn nodes inner b).1 = (b.2 - b.1) / 2 := by rw [turn]; split_ifs <;> ring

end halving

/-! ### The wave -/

section wave
variable (f R : ℕ → ℝ) (H a b s : ℝ) (join last N : ℕ)

/-- What `wave` has before the last line: the walk from the nucleus up to the place `join`, made smaller by some `s` on the way, and the walk inward from there on, made to fit. -/
noncomputable def joined (i : ℕ) : ℝ := if i < join then s * out f a b i else if i ≤ last then back f last (last - i) * (s * out f a b join / back f last (last - join)) else 0

/-- `norm`. -/
noncomputable def norm (y : ℕ → ℝ) : ℝ := ∑ i ∈ range N, y i * y i * R i * R i * H

/-- What `wave` returns. -/
noncomputable def wave (i : ℕ) : ℝ := joined f a b s join last i / √(norm R H N (joined f a b s join last))

variable {f R H a b s join last N}

lemma rule_scale {y : ℕ → ℝ} {i : ℕ} (h : Rule f y i) (c : ℝ) : Rule f (fun j => y j * c) i := by rw [Rule] at h ⊢; linear_combination c * h

/-- **The wave goes by Numerov's rule on both sides of the place where it is joined**, and both sides have one value there. At that place itself the rule holds only for the right energy. -/
theorem wave_steps (hf : ∀ i, f i ≠ 0) (hj : join ≤ last) (hb : back f last (last - join) ≠ 0) {i : ℕ} (h0 : 0 < i) (hi : i ≤ last) (hij : i ≠ join) : Rule f
    (wave f R H a b s join last N) i := by
  set w := √(norm R H N (joined f a b s join last)) with hw
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have e := rule_scale (out_step (hf _) a b h0) (s / w)
    have v : ∀ j ≤ join, wave f R H a b s join last N j = out f a b j * (s / w) := fun j hj' => by
      rw [wave, ← hw, joined]
      split_ifs with h1 h2
      · ring
      · have : j = join := by omega
        subst this; field_simp
      · omega
    rw [Rule] at e ⊢
    rwa [v _ (by omega), v _ (by omega), v _ (by omega)]
  · have e := rule_scale (back_step hf h0 hi) (s * out f a b join / back f last (last - join) / w)
    have v : ∀ j ≥ join, wave f R H a b s join last N j = (if j ≤ last then back f last (last - j) else 0) * (s * out f a b join / back f last (last - join) / w) := fun j hj' => by
      rw [wave, ← hw, joined, ite_eq_right (by omega)]
      split_ifs <;> ring
    rw [Rule] at e ⊢
    rwa [v _ (by omega), v _ (by omega), v _ (by omega)]

/-- **One electron**: `Σ y² r² H`, which stands for `∫u² dr`, is 1. -/
theorem wave_whole (hn : 0 < norm R H N (joined f a b s join last)) : ∑ i ∈ range N, wave f R H a b s join last N i ^ 2 * R i ^ 2 * H = 1 := by
  set n := norm R H N (joined f a b s join last) with h
  have e : ∑ i ∈ range N, wave f R H a b s join last N i ^ 2 * R i ^ 2 * H = n * n⁻¹ := by
    conv_rhs => rw [h, norm, sum_mul, ← norm, ← h]
    exact sum_congr rfl fun i _ => by rw [wave, ← h, div_pow, sq_sqrt hn.le]; ring
  rw [e, mul_inv_cancel₀ hn.ne']

end wave

/-! ### The field of the others -/

section field
variable (R cloud : ℕ → ℝ) (H z : ℝ) (N : ℕ)

/-- `within` at the start of turn `i`. -/
def within (i : ℕ) : ℝ := ∑ j ∈ range i, cloud j * R j * H

/-- `beyond` when the second loop comes to the place `i`. -/
def beyond (i : ℕ) : ℝ := ∑ j ∈ Ico (i + 1) N, cloud j * H

/-- `field(z, cloud, false)`. -/
noncomputable def field (i : ℕ) : ℝ := (within R cloud H i + cloud i * R i * H / 2 - z) / R i + (beyond cloud H N i + cloud i * H / 2)

/-- What exchange adds. `cloud/(4πr²)` is the density. -/
noncomputable def exchange (i : ℕ) : ℝ := -((3 * cloud i / (4 * π * R i * R i) / π) ^ (1 / 3 : ℝ))

variable {R cloud H z N}

/-- **The others push like thin shells of charge**: the shell at `r'` with `cloud·r'·H` electrons gives `1/r'` inside of it and `1/r` outside, that is one over the larger of the two radii. The
shell at the place itself, of which the code counts one half as within and one half as beyond, comes in with all of its charge. -/
theorem field_right (hR : ∀ i, 0 < R i) (mono : ∀ i j, i ≤ j → R i ≤ R j) {i : ℕ} (hi : i < N) : field R cloud H z N i = -z / R i + ∑ j ∈ range N, cloud j * R j
    * H / max (R i) (R j) := by
  have r := (hR i).ne'
  rw [← sum_range_add_sum_Ico _ hi.le, sum_eq_sum_Ico_succ_bot hi, field, within, beyond, max_self]
  have a : ∑ j ∈ range i, cloud j * R j * H / max (R i) (R j) = (∑ j ∈ range i, cloud j * R j * H) / R i := by
    rw [div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun j hj => by rw [max_eq_left (mono j i (mem_range.1 hj).le), div_eq_mul_inv]
  have b : ∑ j ∈ Ico (i + 1) N, cloud j * R j * H / max (R i) (R j) = ∑ j ∈ Ico (i + 1) N, cloud j * H :=
    sum_congr rfl fun j hj => by
      have := (hR j).ne'
      rw [max_eq_right (mono i j (by have := mem_Ico.1 hj; omega))]; field_simp
  set u := ∑ j ∈ range i, cloud j * R j * H
  set v := ∑ j ∈ Ico (i + 1) N, cloud j * H
  rw [a, b]; field_simp; ring

/-- **Far out only the charge of the ion is left**, `−(z − electrons)/r`, wherever no electron is further out. -/
theorem field_outside (hR : ∀ i, 0 < R i) (mono : ∀ i j, i ≤ j → R i ≤ R j) {i : ℕ} (hi : i < N) (out : ∀ j, i < j → cloud j = 0) :
    field R cloud H z N i = -(z - ∑ j ∈ range N, cloud j * R j * H) / R i := by
  have e : ∑ j ∈ range N, cloud j * R j * H / max (R i) (R j) = (∑ j ∈ range N, cloud j * R j * H) / R i := by
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rcases Nat.lt_or_ge i j with h | h
    · rw [out j h]; ring
    · rw [max_eq_left (mono j i h), div_eq_mul_inv]
  rw [field_right hR mono hi, e]; ring

/-- **Exchange is the rate of the energy of an even electron gas**, `−¾(3/π)^⅓ n^{4/3}` for the density `n`. (Slater's first form, one and a half times as much, is not that rate.) -/
theorem exchange_rate {n : ℝ} (hn : 0 < n) : HasDerivAt (fun n : ℝ => -(3 / 4) * (3 / π) ^ (1 / 3 : ℝ) * n ^ (4 / 3 : ℝ)) (-((3 * n / π) ^ (1 / 3 : ℝ))) n := by
  have h := (hasDerivAt_rpow_const (p := (4 / 3 : ℝ)) (Or.inl hn.ne')).const_mul (-(3 / 4) * (3 / π) ^ (1 / 3 : ℝ))
  convert h using 1
  rw [show 3 * n / π = 3 / π * n by ring, mul_rpow (by positivity) hn.le, show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num]; ring

end field

/-! ### The turns -/

section turns
variable (R : ℕ → ℝ) (H : ℝ) (N : ℕ)

/-- How many electrons a cloud has. -/
def electrons (c : ℕ → ℝ) : ℝ := ∑ i ∈ range N, c i * R i * H

/-- One turn of `settleField`: `now` is the cloud that the waves in the field of the old one make, and the old one goes 0.45 of the way there. -/
def mixed (now c : ℕ → ℝ) (i : ℕ) : ℝ := c i + 0.45 * (now i - c i)

/-- `off`: how far the two clouds are from each other. -/
def off (now c : ℕ → ℝ) : ℝ := ∑ i ∈ range N, |now i - c i| * R i * H

/-- `now` for the subshells `s` with `count` electrons each and the waves `y`. -/
def cloudOf {ι : Type*} (s : Finset ι) (count : ι → ℝ) (y : ι → ℕ → ℝ) (i : ℕ) : ℝ := ∑ k ∈ s, count k * y k i * y k i * R i

variable {R H N}

/-- The waves of `count` electrons make a cloud of so many. -/
theorem cloud_whole {ι : Type*} (s : Finset ι) (count : ι → ℝ) (y : ι → ℕ → ℝ) (h : ∀ k ∈ s, ∑ i ∈ range N, y k i ^ 2 * R i ^ 2 * H = 1) :
    electrons R H N (cloudOf R s count y) = ∑ k ∈ s, count k := by
  simp only [electrons, cloudOf, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  refine Eq.trans ?_ ((congrArg (count k * ·) (h k hk)).trans (mul_one _))
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- **The number of electrons comes right by itself**: whatever cloud the turns start from, empty or that of the atom before, what is missing goes down by 0.55 with every turn. -/
theorem turns_total {all : ℝ} (now : (ℕ → ℝ) → ℕ → ℝ) (h : ∀ c, electrons R H N (now c) = all) (c : ℕ → ℝ) (k : ℕ) :
    electrons R H N ((fun c => mixed (now c) c)^[k] c) - all = 0.55 ^ k * (electrons R H N c - all) := by
  have one (now c : ℕ → ℝ) : electrons R H N (mixed now c) = electrons R H N c + 0.45 * (electrons R H N now - electrons R H N c) := by
    simp only [electrons, mixed]; rw [← sum_sub_distrib, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', one, h]; linear_combination (0.55 : ℝ) * ih

/-- **Where the turns stop, the cloud is that of its own waves to a ten-thousandth of an electron for each one there is.** `now` are the waves in the field of the cloud `c`, and what is returned
is the mixture after that. The number of turns may run out first, and then this says nothing. -/
theorem settled_near (hR : ∀ i, 0 ≤ R i) (hH : 0 ≤ H) {now c : ℕ → ℝ} {all : ℝ} (stop : off R H N now c < 2e-4 * all) :
    off R H N now (mixed now c) < 1.1e-4 * all ∧ |electrons R H N now - electrons R H N (mixed now c)| < 1.1e-4 * all := by
  have e : off R H N now (mixed now c) = 0.55 * off R H N now c := by
    simp only [off, mixed]
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show now i - (c i + 0.45 * (now i - c i)) = 0.55 * (now i - c i) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.55)]; ring
  have a : off R H N now (mixed now c) < 1.1e-4 * all := by rw [e]; linarith
  refine ⟨a, lt_of_le_of_lt ?_ a⟩
  rw [electrons, electrons, off, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => le_of_eq ?_)
  rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg (hR i), abs_of_nonneg hH]

end turns
end QMKitChecks.Atoms
