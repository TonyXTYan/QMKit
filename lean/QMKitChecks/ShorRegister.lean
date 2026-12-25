/-
The register in `shor`: what a reading's amplitude and chance are.
-/
import QMKitChecks.Shor
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The register after the Fourier transform

Before it the register holds the numbers `s, s + r, s + 2r, …` below `Q`, `teeth` of them, all with the same weight. `s` is what the other register gave and `r` the period.

* `power_eq` : `shor.power` squares its way to `a^e mod N`.
* `teeth_eq` : how many numbers there are, `⌊Q/r⌋ + 1` for the first `Q mod r` offsets and `⌊Q/r⌋` for the rest.
* `comb_eq` : the closed form for the sum of their phases, a ratio of two sines, with the angles reduced as in the code.
* `amplitude_eq` : so `Register.amplitude` is the transform of that state.
* `probability_eq` : `Register.probability` is the mean of the squared amplitudes over all offsets, each with the chance `teeth / Q` that it has.
-/

namespace QMKitChecks.Shor

open Complex Finset
open scoped Real

/-! ### Powers -/

/-- The loop in `power`, with `out` and `b` as they stand and `e` still to be done. -/
def powerLoop (N out b e : ℕ) : ℕ :=
  if _h : e = 0 then out else powerLoop N (if e % 2 = 1 then out * b % N else out) (b * b % N) (e / 2)
termination_by e
decreasing_by omega

lemma powerLoop_eq (N e : ℕ) : ∀ out b, out % N = out → powerLoop N out b e = out * b ^ e % N := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro out b ho
    rw [powerLoop]
    split_ifs with h h2
    · rw [h, pow_zero, mul_one, ho]
    · rw [ih (e / 2) (by omega) _ _ (Nat.mod_mod _ _)]
      have h3 : out * b ^ e = out * b * (b * b) ^ (e / 2) := by
        conv_lhs => rw [show e = 2 * (e / 2) + 1 by omega]
        rw [pow_succ, pow_mul, sq]; ring
      rw [h3]
      exact Nat.ModEq.mul (Nat.mod_modEq _ _) ((Nat.mod_modEq _ _).pow _)
    · rw [ih (e / 2) (by omega) _ _ ho]
      have h3 : b ^ e = (b * b) ^ (e / 2) := by
        conv_lhs => rw [show e = 2 * (e / 2) by omega]
        rw [pow_mul, sq]
      rw [h3]
      exact Nat.ModEq.mul_left _ ((Nat.mod_modEq _ _).pow _)

/-- **Repeated squaring gives the power.** -/
theorem power_eq (N a e : ℕ) : powerLoop N (1 % N) (a % N) e = a ^ e % N := by
  rw [powerLoop_eq _ _ _ _ (Nat.mod_mod _ _), Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, one_mul]

/-! ### The comb -/

/-- `⌈(Q - s) / r⌉`, how many of `s, s + r, …` are below `Q`. -/
def teeth (Q r s : ℕ) : ℕ := (Q - s + (r - 1)) / r

/-- Those are the numbers below `Q` that leave the rest `s`. -/
lemma lt_teeth {Q r s j : ℕ} (hr : 0 < r) : j < teeth Q r s ↔ s + j * r < Q := by
  rw [teeth, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hr, add_mul]; omega

lemma teeth_eq {Q r s : ℕ} (hs : s < r) : teeth Q r s = if s < Q % r then Q / r + 1 else Q / r := by
  have hr : 0 < r := by omega
  have h1 := Nat.div_add_mod Q r
  have h2 := Nat.mod_lt Q hr
  have key : ∀ j, s + j * r < Q ↔ j < if s < Q % r then Q / r + 1 else Q / r := fun j => by
    rw [← h1, mul_comm r]
    have e : (Q / r * r + Q % r) / r = Q / r := by rw [mul_comm, h1]
    have e' : (Q / r * r + Q % r) % r = Q % r := by rw [mul_comm, h1]
    rw [e, e']
    split_ifs with h
    · constructor
      · intro h3; by_contra h4
        have := Nat.mul_le_mul_right r (show Q / r + 1 ≤ j by omega)
        rw [add_mul] at this; omega
      · intro h3; have := Nat.mul_le_mul_right r (show j ≤ Q / r by omega); omega
    · constructor
      · intro h3; by_contra h4
        have := Nat.mul_le_mul_right r (show Q / r ≤ j by omega); omega
      · intro h3
        have := Nat.mul_le_mul_right r (show j + 1 ≤ Q / r by omega)
        rw [add_mul] at this; omega
  have h3 : ∀ j, j < teeth Q r s ↔ j < if s < Q % r then Q / r + 1 else Q / r := fun j => (lt_teeth hr).trans (key j)
  exact le_antisymm (by by_contra h; exact lt_irrefl _ ((h3 _).mp (not_le.mp h))) (by by_contra h; exact lt_irrefl _ ((h3 _).mpr (not_le.mp h)))

/-- `turn` in the code: half the angle that `n` steps of `y / Q` turns make, reduced. -/
noncomputable def turn (Q y n : ℕ) : ℝ := π * (n * y % (2 * Q) : ℕ) / Q

/-- `_sum` in the code: the size, with a sign, of the sum over `n` teeth, and its phase. -/
noncomputable def combSize (Q r c n : ℕ) : ℝ := if r * c % Q = 0 then n else Real.sin (turn Q (r * c % Q) n) / Real.sin (turn Q (r * c % Q) 1)
noncomputable def combPhase (Q r c n : ℕ) : ℝ := if r * c % Q = 0 then 0 else turn Q (r * c % Q) (n - 1)

/-- Reducing the angle takes away whole turns. -/
lemma turn_eq {Q : ℕ} (hQ : 0 < Q) (y n : ℕ) : ∃ m : ℕ, π * (n * y : ℕ) / Q = turn Q y n + m * (2 * π) := by
  refine ⟨n * y / (2 * Q), ?_⟩
  have h : ((n * y : ℕ) : ℝ) = (2 * Q : ℕ) * (n * y / (2 * Q) : ℕ) + (n * y % (2 * Q) : ℕ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
  have : (Q : ℝ) ≠ 0 := by positivity
  rw [turn, h]; push_cast; field_simp; ring

/-- **The sum of the phases in closed form.** -/
theorem comb_eq {Q : ℕ} (hQ : 0 < Q) (r c : ℕ) {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ range n, exp (2 * π * I * (j * r * c : ℕ) / Q) = exp (combPhase Q r c n * I) * combSize Q r c n := by
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  set y := r * c % Q with hy
  have h0 : ∀ j : ℕ, exp (2 * π * I * (j * r * c : ℕ) / Q) = exp (2 * π * I * y / Q) ^ j := fun j => by
    rw [← exp_nat_mul]
    have h : ((r * c : ℕ) : ℂ) = Q * (r * c / Q : ℕ) + y := by exact_mod_cast (Nat.div_add_mod _ _).symm
    have : 2 * π * I * (j * r * c : ℕ) / Q = j * (2 * π * I * y / Q) + (j * (r * c / Q) : ℕ) * (2 * π * I) := by
      rw [mul_assoc j r c, Nat.cast_mul, h]; push_cast; field_simp; ring
    rw [this, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
  rw [Finset.sum_congr rfl fun j _ => h0 j]
  rw [combPhase, combSize, ← hy]
  split_ifs with h
  · simp [h]
  have hyQ : y < Q := Nat.mod_lt _ hQ
  have hy0 : 0 < y := Nat.pos_of_ne_zero h
  -- the angles as they are, without the whole turns
  obtain ⟨m₁, e₁⟩ := turn_eq hQ y n
  obtain ⟨m₂, e₂⟩ := turn_eq hQ y 1
  obtain ⟨m₃, e₃⟩ := turn_eq hQ y (n - 1)
  set θ : ℝ := π * y / Q with hθ
  have t1 : Real.sin (turn Q y n) = Real.sin (n * θ) := by
    rw [← Real.sin_add_nat_mul_two_pi _ m₁, ← e₁]; congr 1; rw [hθ]; push_cast; ring
  have t2 : Real.sin (turn Q y 1) = Real.sin θ := by
    rw [← Real.sin_add_nat_mul_two_pi _ m₂, ← e₂]; congr 1; rw [hθ]; push_cast; ring
  have t3 : exp ((turn Q y (n - 1) : ℝ) * I) = exp (((n - 1 : ℕ) * θ : ℝ) * I) := by
    have : ((n - 1 : ℕ) * θ : ℝ) = turn Q y (n - 1) + m₃ * (2 * π) := by rw [← e₃, hθ]; push_cast; ring
    rw [this]; push_cast
    rw [add_mul, exp_add, show (m₃ : ℂ) * (2 * π) * I = m₃ * (2 * π * I) by ring, exp_nat_mul_two_pi_mul_I, mul_one]
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hθ0 : 0 < θ := by rw [hθ]; have : (0 : ℝ) < y := by exact_mod_cast hy0
                         positivity
  have hθ1 : θ < π := by
    rw [hθ, div_lt_iff₀ hQr]; exact mul_lt_mul_of_pos_left (by exact_mod_cast hyQ) Real.pi_pos
  have hs : (Real.sin θ : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_pos_of_lt_pi hθ0 hθ1).ne'
  rw [t1, t2, t3]
  have hz : exp (2 * π * I * y / Q) = exp (θ * I) * exp (θ * I) := by rw [← exp_add]; congr 1; rw [hθ]; push_cast; ring
  -- `z² - 1 = 2i sin θ · z` for `z = e^{iθ}`, and the same for `nθ`
  have two : ∀ a : ℝ, exp (a * I) * exp (a * I) - 1 = 2 * I * Real.sin a * exp (a * I) := fun a => by
    have h1 : exp (a * I) = Real.cos a + Real.sin a * I := by rw [exp_mul_I]; push_cast; ring
    have h2 : (Real.cos a : ℂ) ^ 2 + Real.sin a ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq a
    rw [h1]
    linear_combination h2 - (Real.sin a : ℂ) ^ 2 * I_sq
  have hne : exp (θ * I) * exp (θ * I) ≠ 1 := fun h1 => by
    have := two θ
    rw [h1, sub_self] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hs) (exp_ne_zero _) this.symm
  rw [hz, geom_sum_eq hne, div_eq_iff (sub_ne_zero.mpr hne), two θ]
  have hp : (exp (θ * I) * exp (θ * I)) ^ n = exp ((n * θ : ℝ) * I) * exp ((n * θ : ℝ) * I) := by
    rw [mul_pow, ← exp_nat_mul]; push_cast; ring_nf
  have hq : exp ((n * θ : ℝ) * I) = exp (((n - 1 : ℕ) * θ : ℝ) * I) * exp (θ * I) := by
    rw [← exp_add]; congr 1
    have : (n : ℂ) = (n - 1 : ℕ) + 1 := by exact_mod_cast (Nat.succ_pred_eq_of_pos hn).symm
    push_cast [this]; ring_nf
  rw [hp, two, hq]; field_simp; rw [ofReal_div, div_mul_cancel₀ _ hs]

/-! ### Amplitudes and chances -/

/-- `Register.amplitude`. -/
noncomputable def amplitude (Q r c s n : ℕ) : ℂ := exp ((combPhase Q r c n + 2 * π * (s * c % Q : ℕ) / Q : ℝ) * I) * combSize Q r c n / √(Q * n)

/-- **It is the transform of a comb** of `n` teeth from `s` on, `r` apart, each of the weight `1 / √n`. -/
theorem amplitude_eq {Q : ℕ} (hQ : 0 < Q) (r c s : ℕ) {n : ℕ} (hn : 0 < n) :
    amplitude Q r c s n = 1 / √Q * ∑ j ∈ range n, 1 / √n * exp (2 * π * I * ((s + j * r) * c : ℕ) / Q) := by
  have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have h1 : ∀ j ∈ range n, (1 / √n : ℂ) * exp (2 * π * I * ((s + j * r) * c : ℕ) / Q)
      = 1 / √n * exp (2 * π * I * (s * c : ℕ) / Q) * exp (2 * π * I * (j * r * c : ℕ) / Q) := fun j _ => by
    rw [mul_assoc (1 / √n : ℂ), ← exp_add]; congr 2; push_cast; field_simp
  have h2 : exp (2 * π * I * (s * c : ℕ) / Q) = exp ((2 * π * (s * c % Q : ℕ) / Q : ℝ) * I) := by
    have h : ((s * c : ℕ) : ℂ) = Q * (s * c / Q : ℕ) + (s * c % Q : ℕ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
    have : 2 * π * I * (s * c : ℕ) / Q = (2 * π * (s * c % Q : ℕ) / Q : ℝ) * I + (s * c / Q : ℕ) * (2 * π * I) := by rw [h]; push_cast; field_simp; ring
    rw [this, exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
  rw [sum_congr rfl h1, ← mul_sum, comb_eq hQ r c hn, h2, amplitude, ofReal_add, add_mul, exp_add, Real.sqrt_mul (Nat.cast_nonneg _)]
  push_cast; ring

/-- `Register.probability`. -/
noncomputable def probability (Q r c : ℕ) : ℝ :=
  ((Q % r : ℕ) * combSize Q r c (Q / r + 1) ^ 2 + (r - Q % r : ℕ) * combSize Q r c (Q / r) ^ 2) / Q ^ 2

/-- **The chance of a reading** is the mean over what the other register gave: `s` with the chance `teeth / Q`. -/
theorem probability_eq {Q r : ℕ} (hr : 0 < r) (hrQ : r ≤ Q) (c : ℕ) :
    probability Q r c = ∑ s ∈ range r, (teeth Q r s : ℝ) / Q * normSq (amplitude Q r c s (teeth Q r s)) := by
  have hQ : 0 < Q := by omega
  have hd : 0 < Q / r := Nat.div_pos hrQ hr
  have h1 : ∀ s ∈ range r, (teeth Q r s : ℝ) / Q * normSq (amplitude Q r c s (teeth Q r s)) = combSize Q r c (if s < Q % r then Q / r + 1 else Q / r) ^ 2 / Q ^ 2 := by
    intro s hs
    rw [← teeth_eq (mem_range.mp hs)]
    have hn : 0 < teeth Q r s := by rw [teeth_eq (mem_range.mp hs)]; split_ifs <;> omega
    set n := teeth Q r s
    have a : (0 : ℝ) < Q := by exact_mod_cast hQ
    have b : (0 : ℝ) < n := by exact_mod_cast hn
    rw [amplitude, normSq_div, normSq_mul, normSq_ofReal, normSq_ofReal, Real.mul_self_sqrt (by positivity), normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
    field_simp
  rw [sum_congr rfl h1]
  simp only [div_eq_mul_inv (_ ^ 2) ((Q : ℝ) ^ 2), ← sum_mul]
  rw [probability, div_eq_mul_inv]
  congr 1
  have h2 := Nat.mod_lt Q hr
  rw [← sum_filter_add_sum_filter_not (range r) fun s => s < Q % r]
  rw [sum_congr rfl fun s hs => by rw [ite_eq_left (mem_filter.mp hs).2], sum_congr (s₁ := (range r).filter fun s => ¬ s < Q % r) rfl fun s hs => by rw [ite_eq_right (mem_filter.mp hs).2],
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have c1 : ((range r).filter fun s => s < Q % r).card = Q % r := by
    rw [show (range r).filter (fun s => s < Q % r) = range (Q % r) by ext s; simp; omega, card_range]
  have c2 : ((range r).filter fun s => ¬ s < Q % r).card = r - Q % r := by
    have := card_filter_add_card_filter_not (s := range r) fun s => s < Q % r
    rw [card_range] at this; omega
  rw [c1, c2]

end QMKitChecks.Shor
