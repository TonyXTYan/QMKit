/-
# Recurrences that keep the size of their members apart

`tame` and `whole` in `python/qmkit/_recurrence.py` and in `js/qmkit.js`. Hydrogen, the oscillator and the number states all run a recurrence whose members
can be far too large or too small for a double, while their product with a Gaussian or a factorial is of ordinary size. So the code carries two neighbours and
a power, `(before, now, power)`, which stand for `before·e^power` and `now·e^power`, and moves the size of the two into the power whenever it has strayed far
from 1.

* `whole_eq` : `whole` in its two halves is `now·e^power`.
* `tame_same`, `rescaled_same` : `tame` changes neither of the two values that a triple stands for, and no more does any other positive size taken out of
  both.
* `run_whole` : a recurrence `x (j+1) = a j · x j + b j · x (j−1)` that is run on triples, with any such rescaling after every step, gives
  `whole now power = x j` for every `j`.
* `run_tame` : the same with the code's own `tame`.
* `tame_small` : after `tame` the larger of the two is between `1e-100` and `1e100`, unless both are 0.

Not here: rounding, and what happens where `e^power` itself has left the range of a double.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real

namespace QMKitChecks.Recurrence

/-- Two neighbours of a recurrence and the power of e that both are still to be multiplied by. -/
structure Triple where
  /-- The member before the present one, without its power. -/
  before : ℝ
  /-- The present member, without its power. -/
  now : ℝ
  /-- The logarithm of the size taken out of both. -/
  power : ℝ

/-- `whole(now, power)`: now·e^power, in two halves. -/
noncomputable def whole (now power : ℝ) : ℝ := now * exp (power / 2) * exp (power / 2)

/-- The two halves make the whole. -/
theorem whole_eq (now power : ℝ) : whole now power = now * exp power := by
  rw [whole, mul_assoc, ← exp_add, add_halves]

/-- A triple stands for the members `u` and `v` when they are its two numbers times `e^power`. -/
def Stands (s : Triple) (u v : ℝ) : Prop := s.before * exp s.power = u ∧ s.now * exp s.power = v

/-- What the code reads off at the end is the present member. -/
theorem Stands.whole {s : Triple} {u v : ℝ} (h : Stands s u v) : whole s.now s.power = v := by
  rw [whole_eq, h.2]

/-- The pair of neighbours divided by `size`, which goes into the power. -/
noncomputable def rescaled (size : ℝ) (s : Triple) : Triple := ⟨s.before / size, s.now / size, s.power + log size⟩

/-- `tame(before, now, power)`: the size of the larger of the two goes into the power where it is above `1e100`, or below `1e-100` and not 0. -/
noncomputable def tame (s : Triple) : Triple :=
  let size := max |s.before| |s.now|
  if 1e100 < size ∨ size < 1e-100 ∧ 0 < size then rescaled size s else s

/-- A way of rescaling is harmless when the triple it gives stands for the same two members. -/
def Same (r : Triple → Triple) : Prop := ∀ s u v, Stands s u v → Stands (r s) u v

/-- **Any positive size** can be taken out of the two neighbours without a change in what they stand for. -/
theorem rescaled_same {size : ℝ} (h : 0 < size) : Same (rescaled size) := by
  rintro s u v ⟨hu, hv⟩
  constructor
  · rw [← hu]; simp only [rescaled]; rw [exp_add, exp_log h]; field_simp
  · rw [← hv]; simp only [rescaled]; rw [exp_add, exp_log h]; field_simp

/-- No rescaling at all is harmless too. -/
theorem id_same : Same id := fun _ _ _ h => h

/-- **`tame` changes neither value.** -/
theorem tame_same : Same tame := by
  intro s u v h
  unfold tame
  simp only
  split
  · rename_i hs
    refine rescaled_same ?_ s u v h
    rcases hs with hs | hs
    · exact lt_trans (by norm_num) hs
    · exact hs.2
  · exact h

/-- In the code's own terms: `whole` of what `tame` gives is `whole` of what went in. -/
theorem whole_tame (s : Triple) : whole (tame s).now (tame s).power = whole s.now s.power := by
  rw [(tame_same s _ _ ⟨rfl, rfl⟩).whole, whole_eq]

/-- What `tame` is for: the larger of the two neighbours is afterwards between `1e-100` and `1e100`, unless both are 0. -/
theorem tame_small (s : Triple) (h : s.before ≠ 0 ∨ s.now ≠ 0) :
    1e-100 ≤ max |(tame s).before| |(tame s).now| ∧ max |(tame s).before| |(tame s).now| ≤ 1e100 := by
  have h0 : 0 < max |s.before| |s.now| := by
    rcases h with h | h
    · exact lt_max_of_lt_left (abs_pos.2 h)
    · exact lt_max_of_lt_right (abs_pos.2 h)
  unfold tame
  simp only
  split
  · have e : max |(rescaled (max |s.before| |s.now|) s).before| |(rescaled (max |s.before| |s.now|) s).now| = 1 := by
      simp only [rescaled, abs_div, abs_of_pos h0]
      rw [max_div_div_right h0.le, div_self h0.ne']
    rw [e]
    constructor <;> norm_num
  · rename_i hs
    push Not at hs
    exact ⟨not_lt.1 fun h1 => absurd (hs.2 h1) (not_le.2 h0), hs.1⟩

/-! ### Steps -/

/-- One step `x (j+1) = a · x j + b · x (j−1)`: the present member moves back and the new one takes its place, before any rescaling. -/
def step (a b : ℝ) (s : Triple) : Triple := ⟨s.now, a * s.now + b * s.before, s.power⟩

/-- A step on the triple is a step on the members it stands for. -/
theorem Stands.step {s : Triple} {u v : ℝ} (h : Stands s u v) (a b : ℝ) : Stands (step a b s) v (a * v + b * u) := by
  refine ⟨h.2, ?_⟩
  rw [← h.1, ← h.2]
  simp only [Recurrence.step]
  ring

/-- A step by one factor alone, `(before, c·now, power)`, as the first loops of the hydrogen functions take it. The member before stays as it was (there it is
0). -/
theorem Stands.times {s : Triple} {u v : ℝ} (h : Stands s u v) (c : ℝ) : Stands ⟨s.before, c * s.now, s.power⟩ u (c * v) := by
  refine ⟨h.1, ?_⟩
  rw [← h.2]
  ring

/-- `n` steps with the coefficients `a` and `b`, and the rescaling `r j` after step `j`. -/
def run (a b : ℕ → ℝ) (r : ℕ → Triple → Triple) (start : Triple) : ℕ → Triple
  | 0 => start
  | j + 1 => r j (step (a j) (b j) (run a b r start j))

/-- After `j` steps the triple stands for the member `j`, and for the one before it. -/
theorem run_stands {a b : ℕ → ℝ} {r : ℕ → Triple → Triple} (hr : ∀ j, Same (r j)) {x : ℕ → ℝ} {start : Triple} {first : ℝ}
    (h0 : Stands start first (x 0)) (h1 : x 1 = a 0 * x 0 + b 0 * first) (hx : ∀ j, x (j + 2) = a (j + 1) * x (j + 1) + b (j + 1) * x j) :
    ∀ j, Stands (run a b r start j) (if j = 0 then first else x (j - 1)) (x j)
  | 0 => by simpa [run] using h0
  | 1 => by
    have := hr 0 _ _ _ (h0.step (a 0) (b 0))
    rw [← h1] at this
    simpa [run] using this
  | j + 2 => by
    have ih := run_stands hr h0 h1 hx (j + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at ih
    have := hr (j + 1) _ _ _ (ih.step (a (j + 1)) (b (j + 1)))
    rw [← hx] at this
    simpa [run] using this

/-- **The recurrence on triples gives the recurrence itself.** The member before the first is `first`; where `b 0 = 0`, or where the code starts from 0, it
does not matter. Whatever harmless rescaling `r j` follows step `j`, `now·e^power` is the member `x j`. -/
theorem run_whole {a b : ℕ → ℝ} {r : ℕ → Triple → Triple} (hr : ∀ j, Same (r j)) {x : ℕ → ℝ} {start : Triple} {first : ℝ}
    (h0 : Stands start first (x 0)) (h1 : x 1 = a 0 * x 0 + b 0 * first) (hx : ∀ j, x (j + 2) = a (j + 1) * x (j + 1) + b (j + 1) * x j) (j : ℕ) :
    whole (run a b r start j).now (run a b r start j).power = x j :=
  (run_stands hr h0 h1 hx j).whole

/-- **With the code's own `tame` after every step**, started from `(before, now, power)`. -/
theorem run_tame {a b : ℕ → ℝ} {x : ℕ → ℝ} (start : Triple) (h0 : x 0 = start.now * exp start.power)
    (h1 : x 1 = a 0 * x 0 + b 0 * (start.before * exp start.power)) (hx : ∀ j, x (j + 2) = a (j + 1) * x (j + 1) + b (j + 1) * x j) (j : ℕ) :
    whole (run a b (fun _ => tame) start j).now (run a b (fun _ => tame) start j).power = x j :=
  run_whole (fun _ => tame_same) ⟨rfl, h0.symm⟩ h1 hx j

end QMKitChecks.Recurrence
