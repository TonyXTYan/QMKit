/-
The bets of an agent who does not know the phase between two slits, and what each dot teaches them: `prior` and `Phases` in `demos/parts/bets.js`.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Fold

/-!
# Bets on a phase

The lab gives an agent weights over the phases `φ` on a list, and for each `φ` the chance of a dot at each place. A dot multiplies the weights. This file
follows the code from the two waves to the bets, with the rule for the sum over the screen and with the cut that sets very small weights to 0.

* `prior_most` : the weights that an agent begins with are largest at the phase they believe in, and never 0. With `sure = 0` they are all alike.
* `turned` : `a + b cos φ + c sin φ` is `|ψ|²` when the wave of the upper slit is turned by `φ`, with the signs that `parts` has.
* `chances_eq` : **the bets are the predictive chances**: the mean of `p(y|φ)` over what the agent thinks of `φ`, each phase divided by its own chance to be on
  the screen.
* `chances_whole`, `chances_nonneg`, `chances_le` : they add up to 1 over the screen, by the rule that the lab adds with, are never negative, and never above
  `most`.
* `bayes`, `order` : the bet on a dot times the bet on the next one, once the first has been seen, is the chance of both. So the update is Bayes's rule, and two
  dots teach the same in either order.
* `told_eq` : after any run of dots the weights are the product of the chances of all dots up to a common factor, but for phases that have fallen below `10⁻²⁸⁰`
  of the best one at some dot. Those are 0 for good.
* `cut_small` : what one dot's cut takes from an agent is a share of at most `n · 10⁻²⁸⁰ e^(2 sure)` of all that they think.

A phase that the cut has set to 0 might have come back with later dots. How much that could change the bets has no bound here. That the wave of each slit is the
free one is in `SlitPaths.lean`, and that rounding does no harm is not proved.
-/

open Real Finset

namespace QMKitChecks.Bets

/-! ### The first weights -/

/-- `prior({ sure, phase })(angle)`. -/
noncomputable def prior (sure phase angle : ℝ) : ℝ := exp (sure * (cos (angle - phase) - 1))

/-- **An agent's first weights** lie between `e^(-2 sure)` and 1, and 1 is what the phase they believe in has. So no phase is ruled out before the first dot. -/
theorem prior_most {sure : ℝ} (h : 0 ≤ sure) (phase angle : ℝ) :
    exp (-(2 * sure)) ≤ prior sure phase angle ∧ prior sure phase angle ≤ 1 ∧ prior sure phase phase = 1 ∧ prior 0 phase angle = 1 := by
  refine ⟨exp_le_exp.2 ?_, ?_, by simp [prior], by simp [prior]⟩
  · nlinarith [neg_one_le_cos (angle - phase)]
  · rw [prior, exp_le_one_iff]; nlinarith [cos_le_one (angle - phase)]

/-! ### The wave of two slits, one of them turned -/

/-- What `parts` gives for one place, from the waves of the lower and of the upper slit there: `a`, `b` and `c`. -/
def parts (one two : ℂ) : ℝ × ℝ × ℝ :=
  (one.re * one.re + one.im ^ 2 + two.re ^ 2 + two.im ^ 2, 2 * (one.re * two.re + one.im * two.im), 2 * (one.im * two.re - one.re * two.im))

/-- The chance per length at a place with these parts, for the phase `φ`. -/
noncomputable def density (p : ℝ × ℝ × ℝ) (φ : ℝ) : ℝ := p.1 + p.2.1 * cos φ + p.2.2 * sin φ

/-- **`a + b cos φ + c sin φ` is `|ψ₁ + e^{iφ}ψ₂|²`.** -/
theorem turned (one two : ℂ) (φ : ℝ) : density (parts one two) φ = ‖one + Complex.exp (φ * Complex.I) * two‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [density, parts, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination (-(two.re ^ 2 + two.im ^ 2)) * sin_sq_add_cos_sq φ

/-- So the `max(…, 0)` of the code only catches rounding. -/
theorem density_nonneg (one two : ℂ) (φ : ℝ) : 0 ≤ density (parts one two) φ := by rw [turned]; positivity

/-- No phase gives a place more than `a + √(b² + c²)`. -/
theorem density_le (p : ℝ × ℝ × ℝ) (φ : ℝ) : density p φ ≤ p.1 + √(p.2.1 ^ 2 + p.2.2 ^ 2) := by
  have h : p.2.1 * cos φ + p.2.2 * sin φ ≤ √(p.2.1 ^ 2 + p.2.2 ^ 2) := by
    apply le_sqrt_of_sq_le
    nlinarith [sq_nonneg (p.2.1 * sin φ - p.2.2 * cos φ), sin_sq_add_cos_sq φ,
      show (p.2.1 ^ 2 + p.2.2 ^ 2) * (sin φ ^ 2 + cos φ ^ 2) = p.2.1 ^ 2 + p.2.2 ^ 2 by rw [sin_sq_add_cos_sq, mul_one]]
  rw [density]; linarith

/-! ### The screen -/

/-- The sum that the constructor takes over the screen from `-reach` to `reach` in `steps` steps: all values, less half of the first and the last. -/
noncomputable def over (reach : ℝ) (steps : ℕ) (v : ℕ → ℝ) : ℝ := 2 * reach / steps * (∑ i ∈ range (steps + 1), v i - (v 0 + v steps) / 2)

theorem over_add (reach : ℝ) (steps : ℕ) (u v : ℕ → ℝ) : over reach steps (fun i => u i + v i) = over reach steps u + over reach steps v := by
  simp only [over, sum_add_distrib]; ring

theorem over_mul (reach : ℝ) (steps : ℕ) (r : ℝ) (v : ℕ → ℝ) : over reach steps (fun i => v i * r) = over reach steps v * r := by
  simp only [over, ← sum_mul]; ring

/-- `on[j]`: the chance to be on the screen at all, for the phase `φ`, from the three sums of `parts`. `p i` are the parts at the `i`-th place of the screen. -/
noncomputable def on (reach : ℝ) (steps : ℕ) (p : ℕ → ℝ × ℝ × ℝ) (φ : ℝ) : ℝ :=
  over reach steps (fun i => (p i).1) + over reach steps (fun i => (p i).2.1) * cos φ + over reach steps (fun i => (p i).2.2) * sin φ

/-- Three sums do for all phases: this is the sum over the screen of the chance that `φ` gives. -/
theorem on_eq (reach : ℝ) (steps : ℕ) (p : ℕ → ℝ × ℝ × ℝ) (φ : ℝ) : on reach steps p φ = over reach steps fun i => density (p i) φ := by
  simp only [on, density, over_add, over_mul]

/-! ### What an agent bets -/

variable {ι : Type*} [Fintype ι]

/-- `bets(first, told)`, for the weights `w = told · first` over the phases `angles`: `flat`, `along` and `across`. -/
noncomputable def bets (angles on w : ι → ℝ) : ℝ × ℝ × ℝ :=
  ((∑ j, w j / on j) / ∑ j, w j, (∑ j, w j * cos (angles j) / on j) / ∑ j, w j, (∑ j, w j * sin (angles j) / on j) / ∑ j, w j)

/-- `chances(bets, parts)` at one place. -/
def chances (b p : ℝ × ℝ × ℝ) : ℝ := p.1 * b.1 + p.2.1 * b.2.1 + p.2.2 * b.2.2

/-- **The bet on a place** is the mean over the phases, by what the agent thinks of each, of the chance that the phase gives to that place on the screen. -/
theorem chances_eq (angles on w : ι → ℝ) (p : ℝ × ℝ × ℝ) :
    chances (bets angles on w) p = (∑ j, w j * (density p (angles j) / on j)) / ∑ j, w j := by
  simp only [chances, bets, density, ← mul_div_assoc, mul_sum, ← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- **All bets add up to 1** over the screen, whatever the agent thinks, by the same rule that `on` is worked out with. -/
theorem chances_whole (reach : ℝ) (steps : ℕ) (p : ℕ → ℝ × ℝ × ℝ) (angles w : ι → ℝ) (hon : ∀ j, on reach steps p (angles j) ≠ 0) (hw : ∑ j, w j ≠ 0) :
    over reach steps (fun i => chances (bets angles (fun j => on reach steps p (angles j)) w) (p i)) = 1 := by
  have e : ∀ b : ℝ × ℝ × ℝ, over reach steps (fun i => chances b (p i))
      = over reach steps (fun i => (p i).1) * b.1 + over reach steps (fun i => (p i).2.1) * b.2.1 + over reach steps (fun i => (p i).2.2) * b.2.2 := fun b => by
    simp only [chances, over_add, over_mul]
  have h := chances_eq angles (fun j => on reach steps p (angles j)) w
    (over reach steps (fun i => (p i).1), over reach steps (fun i => (p i).2.1), over reach steps (fun i => (p i).2.2))
  rw [e]
  rw [chances] at h
  rw [h, div_eq_one_iff_eq hw]
  refine sum_congr rfl fun j _ => ?_
  rw [show density _ (angles j) = on reach steps p (angles j) from rfl, div_self (hon j), mul_one]

theorem chances_nonneg {angles on w : ι → ℝ} (hon : ∀ j, 0 < on j) (hw : ∀ j, 0 ≤ w j) {p : ℝ × ℝ × ℝ} (hp : ∀ φ, 0 ≤ density p φ) :
    0 ≤ chances (bets angles on w) p := by
  rw [chances_eq]
  exact div_nonneg (sum_nonneg fun j _ => mul_nonneg (hw j) (div_nonneg (hp _) (hon j).le)) (sum_nonneg fun j _ => hw j)

/-- **No bet is above `most`**, the largest `a + √(b² + c²)` over the screen divided by the least of `on`. The picture takes its scale from that. -/
theorem chances_le {angles on w : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (h0 : 0 < ∑ j, w j) {least top : ℝ} (hl : 0 < least) (hon : ∀ j, least ≤ on j)
    {p : ℝ × ℝ × ℝ} (hp : ∀ φ, 0 ≤ density p φ) (ht : p.1 + √(p.2.1 ^ 2 + p.2.2 ^ 2) ≤ top) : chances (bets angles on w) p ≤ top / least := by
  rw [chances_eq, div_le_iff₀ h0, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div₀ ((hp 0).trans ((density_le _ _).trans ht)) ((density_le _ _).trans ht) hl (hon j)) (hw j)

/-! ### What a dot teaches -/

/-- What a dot does to the weight of the phase `j` before the cut: times the chance that this phase gives to the place of the dot. -/
noncomputable def times (angles on : ι → ℝ) (p : ℝ × ℝ × ℝ) (told : ι → ℝ) (j : ι) : ℝ := told j * (max (density p (angles j)) 0 / on j)

/-- The largest of some weights, as the loop of `see` finds it, which starts from 0. -/
noncomputable def largest (w : ι → ℝ) : ℝ := univ.fold max 0 w

/-- `10⁻ⁿ`. -/
@[irreducible] noncomputable def tenth (n : ℕ) : ℝ := (1 / 10) ^ n

theorem tenth_pos (n : ℕ) : 0 < tenth n := by unfold tenth; positivity

/-- `1e-280` of the code: below this share of the best weight, a weight is set to 0. -/
noncomputable def tiny : ℝ := tenth 280

theorem tiny_pos : 0 < tiny := tenth_pos 280

/-- `see(y)`, `p` being the parts at `y`: times the chance, over the largest, and 0 for what is below `10⁻²⁸⁰` of that. -/
noncomputable def see (angles on : ι → ℝ) (p : ℝ × ℝ × ℝ) (told : ι → ℝ) (j : ι) : ℝ :=
  if times angles on p told j < tiny * largest (times angles on p told) then 0 else times angles on p told j / largest (times angles on p told)

theorem le_largest (w : ι → ℝ) (j : ι) : w j ≤ largest w := (le_fold_max _).2 (.inr ⟨j, mem_univ j, le_rfl⟩)

theorem largest_nonneg (w : ι → ℝ) : 0 ≤ largest w := (le_fold_max _).2 (.inl le_rfl)

theorem largest_pos {w : ι → ℝ} (h : ∃ j, 0 < w j) : 0 < largest w := h.elim fun j hj => hj.trans_le (le_largest w j)

/-- The best phase has the weight 1 after each dot, and all others lie between 0 and 1. -/
theorem see_range {angles on told : ι → ℝ} (hon : ∀ j, 0 < on j) (ht : ∀ j, 0 ≤ told j) {p : ℝ × ℝ × ℝ} (h : ∃ j, 0 < times angles on p told j) (j : ι) :
    0 ≤ see angles on p told j ∧ see angles on p told j ≤ 1 := by
  have hm := largest_pos h
  rw [see]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (mul_nonneg (ht j) (div_nonneg (le_max_right _ _) (hon j).le)) hm.le, (div_le_one hm).2 (le_largest _ j)⟩

/-- A common factor in the weights changes no bet. So the lab may divide by the largest. -/
theorem bets_scale (angles on w : ι → ℝ) {K : ℝ} (hK : K ≠ 0) : bets angles on (fun j => K * w j) = bets angles on w := by
  simp only [bets, mul_assoc, mul_div_assoc, ← mul_sum, mul_div_mul_left _ _ hK]

/-- The chance of two dots in a row for an agent with the weights `w`, who takes the particles to be alike: for each phase the product, and the mean of these. -/
noncomputable def both (angles on w : ι → ℝ) (p q : ℝ × ℝ × ℝ) : ℝ := (∑ j, w j * (density p (angles j) / on j) * (density q (angles j) / on j)) / ∑ j, w j

/-- **The update is Bayes's rule**: the bet on a dot, times the bet on the next one after the first has been seen, is the chance of the two together. This is
where the cut sets nothing to 0 that was not 0 before. `first` are the agent's own first weights, and the dots change the ones that all agents share. -/
theorem bayes {angles on told first : ι → ℝ} {p : ℝ × ℝ × ℝ} (hp : ∀ φ, 0 ≤ density p φ) (hsome : 0 < largest (times angles on p told))
    (hcut : ∀ j, times angles on p told j < tiny * largest (times angles on p told) → times angles on p told j = 0)
    (hbet : ∑ j, told j * first j * (density p (angles j) / on j) ≠ 0) (q : ℝ × ℝ × ℝ) :
    chances (bets angles on fun j => told j * first j) p * chances (bets angles on fun j => see angles on p told j * first j) q
      = both angles on (fun j => told j * first j) p q := by
  set M := largest (times angles on p told) with hM
  have e : (fun j => see angles on p told j * first j) = fun j => M⁻¹ * (told j * first j * (density p (angles j) / on j)) := by
    funext j
    have h1 : see angles on p told j = times angles on p told j / M := by
      rw [see]
      split_ifs with h
      · rw [hcut j h, zero_div]
      · rfl
    rw [h1, times, max_eq_left (hp _)]; ring
  rw [e, bets_scale _ _ _ (inv_ne_zero hsome.ne'), chances_eq, chances_eq, both]
  exact div_mul_div_cancel₀' hbet _ _ 

/-- **The order of two dots does not matter**: the chance of both is the same either way. -/
theorem order (angles on w : ι → ℝ) (p q : ℝ × ℝ × ℝ) : both angles on w p q = both angles on w q p := by
  simp only [both, mul_right_comm]

/-! ### A run of dots -/

/-- `told` after the dots with these parts, the first dot first. -/
noncomputable def after (angles on : ι → ℝ) (dots : List (ℝ × ℝ × ℝ)) : ι → ℝ := dots.foldl (fun told p => see angles on p told) fun _ => 1

/-- The chance of all these dots, if the phase is the `j`-th. -/
noncomputable def together (angles on : ι → ℝ) (dots : List (ℝ × ℝ × ℝ)) (j : ι) : ℝ := (dots.map fun p => density p (angles j) / on j).prod

theorem after_append (angles on : ι → ℝ) (dots : List (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) :
    after angles on (dots ++ [p]) = see angles on p (after angles on dots) := by simp [after]

omit [Fintype ι] in
theorem together_append (angles on : ι → ℝ) (dots : List (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) (j : ι) :
    together angles on (dots ++ [p]) j = together angles on dots j * (density p (angles j) / on j) := by simp [together]

/-- **What the dots say of each phase** is the chance that the phase gives to all of them, times a factor `K` that is the same for all phases. The exceptions
are phases that at some dot fell below `10⁻²⁸⁰` of the best one. They have the weight 0 from then on. Each dot has to be possible for some phase that is still
in, as every real dot is. -/
theorem told_eq {angles on : ι → ℝ} (hon : ∀ j, 0 < on j) (dots : List (ℝ × ℝ × ℝ)) (hd : ∀ p ∈ dots, ∀ φ, 0 ≤ density p φ)
    (hsome : ∀ early p, early ++ [p] <+: dots → ∃ j, 0 < after angles on early j ∧ 0 < density p (angles j)) :
    ∃ K, 0 < K ∧ ∀ j, after angles on dots j = K * together angles on dots j ∨
      after angles on dots j = 0 ∧ ∃ early, early <+: dots ∧ ∃ i, together angles on early j < tiny * together angles on early i := by
  induction dots using List.reverseRecOn with
  | nil => exact ⟨1, one_pos, fun j => .inl (by simp [after, together])⟩
  | append_singleton dots p ih =>
    obtain ⟨K, hK, h⟩ := ih (fun q hq => hd q (List.mem_append_left _ hq)) fun early q hq => hsome early q (hq.trans (List.prefix_append _ _))
    have hp := hd p (List.mem_append_right _ (List.mem_singleton_self p))
    have pos : ∀ j, 0 ≤ together angles on dots j := fun j => List.prod_nonneg fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact div_nonneg (hd q (List.mem_append_left _ hq) _) (hon j).le
    set w := times angles on p (after angles on dots) with hw
    have hM : 0 < largest w := by
      obtain ⟨j, h1, h2⟩ := hsome dots p (List.prefix_refl _)
      exact largest_pos ⟨j, mul_pos h1 (div_pos (lt_max_of_lt_left h2) (hon j))⟩
    have w_le : ∀ j, w j ≤ K * together angles on (dots ++ [p]) j := fun j => by
      rw [hw, times, max_eq_left (hp _), together_append, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (hp _) (hon j).le)
      rcases h j with e | ⟨e, -⟩
      · exact e.le
      · rw [e]; exact mul_nonneg hK.le (pos j)
    refine ⟨K / largest w, by positivity, fun j => ?_⟩
    rw [after_append, see, ← hw]
    rcases h j with e | ⟨e, early, he, i, hi⟩
    · have ej : w j = K * together angles on (dots ++ [p]) j := by rw [hw, times, max_eq_left (hp _), together_append, e, mul_assoc]
      split_ifs with hlt
      · refine .inr ⟨rfl, _, List.prefix_refl _, ?_⟩
        obtain ⟨i, hi⟩ : ∃ i, largest w ≤ w i := by
          rcases (le_fold_max (b := 0) (f := w) (s := univ) (largest w)).1 le_rfl with h0 | ⟨i, -, hi⟩
          · exact absurd h0 (not_le.2 hM)
          · exact ⟨i, hi⟩
        refine ⟨i, lt_of_mul_lt_mul_left ?_ hK.le⟩
        rw [← ej, mul_left_comm]
        exact hlt.trans_le (mul_le_mul_of_nonneg_left (hi.trans (w_le i)) tiny_pos.le)
      · exact .inl (by rw [ej]; ring)
    · refine .inr ⟨?_, early, he.trans (List.prefix_append _ _), i, hi⟩
      have : w j = 0 := by rw [hw, times, e, zero_mul]
      rw [this, zero_div, ite_self]

/-- **What the cut takes at one dot**: of an agent whose first weights lie between `e^(-2 sure)` and 1, as those of `prior` do, it is a share of at most
`n · 10⁻²⁸⁰ · e^(2 sure)`, for `n` phases. With the 720 phases of the lab and its largest `sure`, 12, that is below `10⁻²⁶⁶`. -/
theorem cut_small {w first : ι → ℝ} {sure : ℝ} (hw : ∀ j, 0 ≤ w j) (hsome : ∃ j, 0 < w j) (h0 : ∀ j, exp (-(2 * sure)) ≤ first j) (h1 : ∀ j, first j ≤ 1) :
    ∑ j with w j < tiny * largest w, w j * first j ≤ Fintype.card ι * (tiny * exp (2 * sure)) * ∑ j, w j * first j := by
  have hM := largest_pos hsome
  have ht := tiny_pos
  have f0 : ∀ j, 0 ≤ first j := fun j => (exp_pos _).le.trans (h0 j)
  obtain ⟨i, hi⟩ : ∃ i, largest w ≤ w i := by
    rcases (le_fold_max (b := 0) (f := w) (s := univ) (largest w)).1 le_rfl with h | ⟨i, -, hi⟩
    · exact absurd h (not_le.2 hM)
    · exact ⟨i, hi⟩
  have low : largest w ≤ exp (2 * sure) * ∑ j, w j * first j := by
    have a : w i * first i ≤ ∑ j, w j * first j := single_le_sum (f := fun j => w j * first j) (fun j _ => mul_nonneg (hw j) (f0 j)) (mem_univ i)
    have b : w i * exp (-(2 * sure)) ≤ w i * first i := mul_le_mul_of_nonneg_left (h0 i) (hw i)
    calc largest w ≤ w i := hi
      _ = exp (2 * sure) * (w i * exp (-(2 * sure))) := by rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (b.trans a) (exp_pos _).le
  calc ∑ j with w j < tiny * largest w, w j * first j ≤ ∑ j with w j < tiny * largest w, tiny * largest w :=
        sum_le_sum fun j hj => by
          have := (mem_filter.1 hj).2
          nlinarith [hw j, h1 j, f0 j]
    _ ≤ ∑ _j : ι, tiny * largest w := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = Fintype.card ι * (tiny * largest w) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ Fintype.card ι * (tiny * (exp (2 * sure) * ∑ j, w j * first j)) := by gcongr
    _ = _ := by ring

end QMKitChecks.Bets
