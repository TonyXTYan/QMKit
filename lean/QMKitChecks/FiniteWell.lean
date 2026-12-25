/-
The finite well: the halving in `FiniteWell` closes in on the one root of each bracket, and the wave that `psi` makes of it solves the equation, has no jump in
value or slope, and has norm 1.
-/
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The finite well

`FiniteWell` in `python/qmkit/wells.py` looks for `g = l a`, the phase from the middle to the wall. It goes through the quarter waves that start below `γ₀`, and on
each one halves a bracket
round the root of `tan g - √(γ₀²/g² - 1)` for an even state, and of `-1/tan g - √(γ₀²/g² - 1)` for an odd one. The brackets are counted by `q = 0, 1, 2, …` here: `j
= q/2` in the code's loop,
even states where `q` is even.

* `halving` : `_bisect` ends within `(hi - lo)/2^(k + 1)` of the root after `k` halvings, for any function that is below 0 before its root and not after.
`condensate.py` uses it too.
* `side_mono`, `found` : the function of each bracket increases, has one root there, and is below 0 before it and above 0 after it. So `_bisect` closes in on that
root.
* `count_eq` : the loop has `⌈2γ₀/π⌉` brackets.
* `solves` : with the exact root, the wave of `psi` has a slope everywhere, the walls included, the slope is continuous, and the wave solves the equation inside and
outside.
* `norm_one` : `∫ ψ² dx = 1`.

In exact arithmetic the code would halve 200 times. That rounding ends it sooner, at the last bit, is not modelled.
-/

open Real Set Filter MeasureTheory

namespace QMKitChecks.FiniteWell

/-! ### Halving -/

/-- One turn of the loop in `_bisect`, for the pair `(lo, hi)`. Where the code breaks off, nothing changes any more. -/
noncomputable def halve (f : ℝ → ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  if 0.5 * (s.1 + s.2) ≤ s.1 ∨ s.2 ≤ 0.5 * (s.1 + s.2) then s else if f (0.5 * (s.1 + s.2)) < 0 then (0.5 * (s.1 + s.2), s.2) else (s.1, 0.5 * (s.1 + s.2))

/-- What `_bisect` returns after `k` halvings. -/
noncomputable def bisect (f : ℝ → ℝ) (lo hi : ℝ) (k : ℕ) : ℝ := 0.5 * (((halve f)^[k] (lo, hi)).1 + ((halve f)^[k] (lo, hi)).2)

/-- The root stays between the two ends, and each turn halves the distance between them. The function is asked for only between the ends, never at them. -/
theorem halve_keeps {f : ℝ → ℝ} {lo hi z : ℝ} (h1 : lo < z) (h2 : z < hi) (hn : ∀ y, lo < y → y < z → f y < 0) (hp : ∀ y, z ≤ y → y < hi → 0 ≤ f y) (k : ℕ) :
    lo ≤ ((halve f)^[k] (lo, hi)).1 ∧ ((halve f)^[k] (lo, hi)).1 ≤ z ∧ z ≤ ((halve f)^[k] (lo, hi)).2 ∧ ((halve f)^[k] (lo, hi)).2 ≤ hi
      ∧ ((halve f)^[k] (lo, hi)).2 - ((halve f)^[k] (lo, hi)).1 = (hi - lo) / 2 ^ k := by
  induction k with
  | zero => simp [h1.le, h2.le]
  | succ k ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    rw [Function.iterate_succ_apply']
    set s := (halve f)^[k] (lo, hi)
    have hw : s.1 < s.2 := by
      have : 0 < (hi - lo) / 2 ^ k := div_pos (by linarith) (by positivity)
      linarith
    have hm : ¬(0.5 * (s.1 + s.2) ≤ s.1 ∨ s.2 ≤ 0.5 * (s.1 + s.2)) := by
      rw [not_or]; constructor <;> norm_num <;> linarith
    rw [halve, ite_eq_right hm, pow_succ, ← div_div, ← e]
    split_ifs with h
    · have : 0.5 * (s.1 + s.2) ≤ z := by
        by_contra hc
        exact absurd (hp _ (le_of_not_ge hc) (by norm_num; linarith)) (not_le.2 h)
      refine ⟨by norm_num; linarith, this, c, d, by norm_num; ring⟩
    · have : z ≤ 0.5 * (s.1 + s.2) := by
        by_contra hc
        exact h (hn _ (by norm_num; linarith) (not_le.1 hc))
      refine ⟨a, b, this, by norm_num; linarith, by norm_num; ring⟩

/-- **After `k` halvings `_bisect` is within `(hi - lo)/2^(k + 1)` of the root.** -/
theorem halving {f : ℝ → ℝ} {lo hi z : ℝ} (h1 : lo < z) (h2 : z < hi) (hn : ∀ y, lo < y → y < z → f y < 0) (hp : ∀ y, z ≤ y → y < hi → 0 ≤ f y) (k : ℕ) :
    |bisect f lo hi k - z| ≤ (hi - lo) / 2 ^ (k + 1) := by
  obtain ⟨-, b, c, -, e⟩ := halve_keeps h1 h2 hn hp k
  rw [bisect, pow_succ, ← div_div, ← e, abs_le]
  constructor <;> norm_num <;> linarith

/-! ### The brackets -/

/-- `even` in `FiniteWell._solve`. -/
noncomputable def even (g0 g : ℝ) : ℝ := tan g - √(max (g0 * g0 / (g * g) - 1) 0)

/-- `odd` in `FiniteWell._solve`. -/
noncomputable def odd (g0 g : ℝ) : ℝ := -1 / tan g - √(max (g0 * g0 / (g * g) - 1) 0)

/-- The function that is halved in bracket `q`. -/
noncomputable def side (g0 : ℝ) (q : ℕ) : ℝ → ℝ := if q % 2 = 0 then even g0 else odd g0

/-- The low end of bracket `q`, with `j = q/2` as in the code. -/
noncomputable def low (q : ℕ) : ℝ := if q % 2 = 0 then (q / 2 : ℕ) * π else (q / 2 : ℕ) * π + π / 2

/-- The high end of bracket `q`. -/
noncomputable def high (g0 : ℝ) (q : ℕ) : ℝ := if q % 2 = 0 then min ((q / 2 : ℕ) * π + π / 2) g0 else min (((q / 2 : ℕ) + 1) * π) g0

lemma low_eq (q : ℕ) : low q = q * (π / 2) := by
  rw [low]
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j := ⟨q / 2, by omega⟩
    rw [Nat.mul_div_cancel_left _ two_pos]; push_cast; ring
  · obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j + 1 := ⟨q / 2, by omega⟩
    rw [show (2 * j + 1) / 2 = j by omega]; push_cast; ring

lemma high_eq (g0 : ℝ) (q : ℕ) : high g0 q = min ((q + 1) * (π / 2)) g0 := by
  rw [high]
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j := ⟨q / 2, by omega⟩
    rw [Nat.mul_div_cancel_left _ two_pos]; push_cast; ring_nf
  · obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j + 1 := ⟨q / 2, by omega⟩
    rw [show (2 * j + 1) / 2 = j by omega]; push_cast; ring_nf

/-- The brackets come one after the other, so the roots are in order already, and the energies with them. -/
theorem in_order (g0 : ℝ) (q : ℕ) : high g0 q ≤ low (q + 1) := by
  rw [high_eq, low_eq]; push_cast; exact min_le_left _ _

/-- The number of brackets: `j` goes up while `jπ < γ₀`, so to `⌈γ₀/π⌉`, and each `j` gives one bracket, or two if `jπ + π/2 < γ₀`. -/
noncomputable def count (g0 : ℝ) : ℕ := ∑ j ∈ Finset.range ⌈g0 / π⌉₊, (1 + if j * π + π / 2 < g0 then 1 else 0)

/-- **The code finds `⌈2γ₀/π⌉` states**, the number that the well has. -/
theorem count_eq (g0 : ℝ) : count g0 = ⌈2 * g0 / π⌉₊ := by
  have hp := pi_pos
  have key (n : ℕ) : ∑ j ∈ Finset.range n, (1 + if (j : ℝ) * π + π / 2 < g0 then 1 else 0) = ((Finset.range (2 * n)).filter fun q : ℕ => q % 2 = 0 ∨ (q : ℝ) * (π / 2) < g0).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.range_add_one, Finset.filter_insert, Finset.range_add_one,
          Finset.filter_insert]
      rw [ite_eq_left (Or.inl (by omega) : 2 * n % 2 = 0 ∨ ((2 * n : ℕ) : ℝ) * (π / 2) < g0)]
      have e : ((2 * n + 1) % 2 = 0 ∨ ((2 * n + 1 : ℕ) : ℝ) * (π / 2) < g0) ↔ (n : ℝ) * π + π / 2 < g0 := by
        rw [or_iff_right (by omega)]; push_cast
        rw [show (2 * (n : ℝ) + 1) * (π / 2) = n * π + π / 2 by ring]
      simp only [e]
      split_ifs
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp)]
      · rw [Finset.card_insert_of_notMem (by simp)]
  rw [count, key]
  have : (Finset.range (2 * ⌈g0 / π⌉₊)).filter (fun q : ℕ => q % 2 = 0 ∨ (q : ℝ) * (π / 2) < g0) = Finset.range ⌈2 * g0 / π⌉₊ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
    have h2 : (q : ℝ) < 2 * g0 / π ↔ (q : ℝ) * (π / 2) < g0 := by
      rw [lt_div_iff₀ hp]; constructor <;> intro h <;> linarith
    have h1 : q < 2 * ⌈g0 / π⌉₊ ↔ ((q / 2 : ℕ) : ℝ) * π < g0 := by
      rw [← lt_div_iff₀ hp, ← Nat.lt_ceil]; omega
    rw [h1, h2]
    obtain ⟨j, rfl | rfl⟩ : ∃ j, q = 2 * j ∨ q = 2 * j + 1 := ⟨q / 2, by omega⟩
    · rw [Nat.mul_div_cancel_left _ two_pos]
      push_cast
      rw [show 2 * (j : ℝ) * (π / 2) = j * π by ring]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, Or.inl (by omega)⟩
    · rw [show (2 * j + 1) / 2 = j by omega]
      push_cast
      constructor
      · rintro ⟨-, h | h⟩
        · omega
        · exact h
      · exact fun h => ⟨by linarith, Or.inr h⟩
  rw [this, Finset.card_range]

/-! ### One root in each -/

/-- Both functions are the tangent of what is left of the quarter wave, less the same root. -/
lemma side_eq (g0 : ℝ) (q : ℕ) (g : ℝ) : side g0 q g = tan (g - q * (π / 2)) - √(max (g0 * g0 / (g * g) - 1) 0) := by
  rw [side]
  split_ifs with h
  · obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j := ⟨q / 2, by omega⟩
    rw [even]; push_cast
    rw [show g - 2 * (j : ℝ) * (π / 2) = g - j * π by ring, tan_sub_nat_mul_pi]
  · obtain ⟨j, rfl⟩ : ∃ j, q = 2 * j + 1 := ⟨q / 2, by omega⟩
    rw [odd]; push_cast
    rw [show g - (2 * (j : ℝ) + 1) * (π / 2) = g - π / 2 - j * π by ring, tan_sub_nat_mul_pi,
      show g - π / 2 = -(π / 2 - g) by ring, tan_neg, tan_pi_div_two_sub, neg_div, one_div]

/-- Within a bracket: the phase is above 0, what is left of the quarter wave lies between 0 and `π/2`, and `g < γ₀`. -/
lemma inside {g0 : ℝ} {q : ℕ} {g : ℝ} (h : g ∈ Ioo (low q) (high g0 q)) : 0 < g ∧ 0 < g - q * (π / 2) ∧ g - q * (π / 2) < π / 2 ∧ g < g0 := by
  obtain ⟨h1, h2⟩ := h
  rw [low_eq] at h1
  rw [high_eq, lt_min_iff] at h2
  have : 0 ≤ (q : ℝ) * (π / 2) := by positivity
  exact ⟨by linarith, by linarith, by linarith [h2.1], h2.2⟩

/-- **The function of each bracket increases**, all the way between the two ends. -/
theorem side_mono (g0 : ℝ) (q : ℕ) : StrictMonoOn (side g0 q) (Ioo (low q) (high g0 q)) := by
  intro x hx y hy hxy
  obtain ⟨x0, x1, x2, -⟩ := inside hx
  obtain ⟨-, y1, y2, -⟩ := inside hy
  rw [side_eq, side_eq]
  have ht : tan (x - q * (π / 2)) < tan (y - q * (π / 2)) := tan_lt_tan_of_nonneg_of_lt_pi_div_two x1.le y2 (by linarith)
  have hr : √(max (g0 * g0 / (y * y) - 1) 0) ≤ √(max (g0 * g0 / (x * x) - 1) 0) := by
    apply sqrt_le_sqrt
    apply max_le_max_right
    have : g0 * g0 / (y * y) ≤ g0 * g0 / (x * x) := div_le_div_of_nonneg_left (mul_self_nonneg _) (by positivity) (by nlinarith)
    linarith
  linarith

/-- In a bracket the function is `(g sin θ - √(γ₀² - g²) cos θ)/(g cos θ)`, with `θ` what is left of the quarter wave. -/
lemma side_quot {g0 : ℝ} {q : ℕ} {g : ℝ} (h : g ∈ Ioo (low q) (high g0 q)) :
    side g0 q g * (g * cos (g - q * (π / 2))) = g * sin (g - q * (π / 2)) - √(g0 ^ 2 - g ^ 2) * cos (g - q * (π / 2)) ∧ 0 < g * cos (g - q * (π / 2)) := by
  obtain ⟨g1, t1, t2, g2⟩ := inside h
  have hc : 0 < cos (g - q * (π / 2)) := cos_pos_of_mem_Ioo ⟨by linarith, t2⟩
  have hm : 0 ≤ g0 * g0 / (g * g) - 1 := by rw [sub_nonneg, one_le_div (by positivity)]; nlinarith
  have hr : √(max (g0 * g0 / (g * g) - 1) 0) = √(g0 ^ 2 - g ^ 2) / g := by
    rw [max_eq_left hm, show g0 * g0 / (g * g) - 1 = (g0 ^ 2 - g ^ 2) / g ^ 2 by field_simp, sqrt_div (by nlinarith), sqrt_sq g1.le]
  refine ⟨?_, by positivity⟩
  rw [side_eq, hr, tan_eq_sin_div_cos]
  generalize g - q * (π / 2) = t at *
  field_simp

/-- **Each bracket holds exactly one root, and `_bisect` closes in on it.** The function is below 0 before the root and above 0 after it, and after `k` halvings the
code is
within `(high - low)/2^(k + 1)` of it. -/
theorem found {g0 : ℝ} {q : ℕ} (hq : low q < g0) : ∃ z ∈ Ioo (low q) (high g0 q), side g0 q z = 0 ∧ (∀ y ∈ Ioo (low q) (high g0 q), side g0 q y = 0 → y = z)
    ∧ (∀ y ∈ Ioo (low q) z, side g0 q y < 0) ∧ (∀ y ∈ Ioo z (high g0 q), 0 < side g0 q y)
    ∧ ∀ k, |bisect (side g0 q) (low q) (high g0 q) k - z| ≤ (high g0 q - low q) / 2 ^ (k + 1) := by
  have hp := pi_pos
  have hlow : 0 ≤ low q := by rw [low_eq]; positivity
  have hlt : low q < high g0 q := by rw [high_eq, lt_min_iff]; refine ⟨?_, hq⟩; rw [low_eq]; linarith
  set F : ℝ → ℝ := fun g => g * sin (g - q * (π / 2)) - √(g0 ^ 2 - g ^ 2) * cos (g - q * (π / 2)) with hF
  have hc : ContinuousOn F (Icc (low q) (high g0 q)) := by fun_prop
  have h1 : F (low q) < 0 := by
    have : 0 < √(g0 ^ 2 - low q ^ 2) := sqrt_pos.2 (by nlinarith)
    simp only [hF]
    rw [show low q - q * (π / 2) = 0 by rw [low_eq]; ring, sin_zero, cos_zero]
    linarith
  have h2 : 0 < F (high g0 q) := by
    simp only [hF]
    have hh : 0 < high g0 q := hlow.trans_lt hlt
    rcases le_total ((q + 1) * (π / 2)) g0 with h | h
    · have e : high g0 q = (q + 1) * (π / 2) := by rw [high_eq, min_eq_left h]
      rw [show high g0 q - q * (π / 2) = π / 2 by rw [e]; ring, sin_pi_div_two, cos_pi_div_two]
      linarith
    · have e : high g0 q = g0 := by rw [high_eq, min_eq_right h]
      rw [e] at hh ⊢
      rw [sub_self, sqrt_zero, zero_mul, sub_zero]
      rw [low_eq] at hq
      exact mul_pos hh (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo hlt.le hc ⟨h1, h2⟩
  have hs : side g0 q z = 0 := by
    obtain ⟨e, hpos⟩ := side_quot hz
    have : side g0 q z * (z * cos (z - q * (π / 2))) = 0 := by rw [e]; exact hz0
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hm := side_mono g0 q
  have hn : ∀ y ∈ Ioo (low q) z, side g0 q y < 0 := fun y hy => hs ▸ hm ⟨hy.1, hy.2.trans hz.2⟩ hz hy.2
  have hp' : ∀ y ∈ Ioo z (high g0 q), 0 < side g0 q y := fun y hy => hs ▸ hm hz ⟨hz.1.trans hy.1, hy.2⟩ hy.1
  refine ⟨z, hz, hs, fun y hy h => hm.injOn hy hz (h.trans hs.symm), hn, hp', fun k => halving hz.1 hz.2 (fun y a b => hn y ⟨a, b⟩) (fun y a b => ?_) k⟩
  rcases a.eq_or_lt with rfl | a
  · exact hs.ge
  · exact (hp' y ⟨a, b⟩).le

/-! ### A wave put together at the walls -/

/-- What `psi` puts together: `u` between the walls, and outside its value at the right wall, which fades. On the left that is multiplied by `s`, 1 for an even wave
and -1 for an odd one. -/
noncomputable def patch (u : ℝ → ℝ) (a κ s x : ℝ) : ℝ := if |x| < a then u x else (if 0 < x then 1 else s) * (u a * exp (-κ * (|x| - a)))

lemma patch_in {u : ℝ → ℝ} {a κ s x : ℝ} (h1 : -a < x) (h2 : x < a) : patch u a κ s x = u x := by
  rw [patch, ite_eq_left (abs_lt.2 ⟨h1, h2⟩)]

lemma patch_right {u : ℝ → ℝ} {a κ s x : ℝ} (ha : 0 < a) (h : a ≤ x) : patch u a κ s x = u a * exp (-κ * (x - a)) := by
  have hx := ha.trans_le h
  rw [patch, abs_of_pos hx, ite_eq_right h.not_gt, ite_eq_left hx, one_mul]

lemma patch_left {u : ℝ → ℝ} {a κ s x : ℝ} (ha : 0 < a) (h : x ≤ -a) : patch u a κ s x = s * (u a * exp (-κ * (-x - a))) := by
  have hx : x < 0 := by linarith
  rw [patch, abs_of_neg hx, ite_eq_right (by linarith), ite_eq_right hx.not_gt]

/-- Two functions with the same slope at a place, one used to the left of it and one to the right, make one with that slope. -/
lemma glue {h f g : ℝ → ℝ} {d c : ℝ} (hf : HasDerivAt f d c) (hg : HasDerivAt g d c) (h1 : ∀ᶠ x in nhds c, x ∈ Iic c → h x = f x)
    (h2 : ∀ᶠ x in nhds c, x ∈ Ici c → h x = g x) : HasDerivAt h d c := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := c)]
  exact (hf.hasDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 h1) (h1.self_of_nhds self_mem_Iic)).union
    (hg.hasDerivWithinAt.congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 h2) (h2.self_of_nhds self_mem_Ici))

/-- Where values fit at both walls the wave has no jump. -/
lemma patch_cont {u : ℝ → ℝ} {a κ s : ℝ} (ha : 0 < a) (hu : Continuous u) (hs : u (-a) = s * u a) : Continuous (patch u a κ s) := by
  have e : patch u a κ s = fun x => u (max (-a) (min a x)) * exp (-κ * (max |x| a - a)) := by
    funext x
    rcases le_total a x with h | h
    · rw [patch_right ha h, min_eq_left h, max_eq_right (by linarith), abs_of_pos (ha.trans_le h), max_eq_left h]
    · rcases le_total x (-a) with h' | h'
      · rw [patch_left ha h', min_eq_right h, max_eq_left h', abs_of_neg (by linarith), max_eq_left (by linarith), hs, mul_assoc]
      · rw [min_eq_right h, max_eq_right h', max_eq_right (abs_le.2 ⟨h', h⟩), sub_self, mul_zero, exp_zero, mul_one]
        rcases h.eq_or_lt with rfl | h
        · rw [patch_right ha le_rfl]; simp
        · rcases h'.eq_or_lt with rfl | h'
          · rw [patch_left ha le_rfl, hs]; simp
          · exact patch_in h' h
  rw [e]
  fun_prop

/-- Between the walls and outside, the slope of a patched wave is patched too, from the slope `w` of what is inside. -/
lemma patch_slope {u w : ℝ → ℝ} {a κ s : ℝ} (ha : 0 < a) (hu : ∀ x, HasDerivAt u (w x) x) (hw : w a = -κ * u a) {x : ℝ} (h1 : x ≠ a) (h2 : x ≠ -a) :
    HasDerivAt (patch u a κ s) (patch w a κ (-s) x) x := by
  have hr (x : ℝ) : HasDerivAt (fun x => u a * exp (-κ * (x - a))) (w a * exp (-κ * (x - a))) x :=
    ((((hasDerivAt_id' x).sub_const a).const_mul (-κ)).exp.const_mul (u a)).congr_deriv (by rw [hw]; ring)
  have hl (x : ℝ) : HasDerivAt (fun x => s * (u a * exp (-κ * (-x - a)))) (-s * (w a * exp (-κ * (-x - a)))) x :=
    ((((hasDerivAt_id' x).fun_neg.sub_const a).const_mul (-κ)).exp.const_mul (u a) |>.const_mul s).congr_deriv (by rw [hw]; ring)
  rcases h1.lt_or_gt with h | h
  · rcases h2.lt_or_gt with h' | h'
    · rw [patch_left ha h'.le]
      refine (hl x).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h'] with y hy using patch_left ha (le_of_lt hy)
    · rw [patch_in h' h]
      refine (hu x).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h' h] with y hy using patch_in hy.1 hy.2
  · rw [patch_right ha h.le]
    refine (hr x).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy using patch_right ha (le_of_lt hy)

/-- At the walls too, if the values fit there and so do the slopes. -/
lemma patch_slope_all {u w : ℝ → ℝ} {a κ s : ℝ} (ha : 0 < a) (hu : ∀ x, HasDerivAt u (w x) x) (hw : w a = -κ * u a) (hs : u (-a) = s * u a)
    (hs' : w (-a) = -s * w a) (x : ℝ) :
    HasDerivAt (patch u a κ s) (patch w a κ (-s) x) x := by
  by_cases h1 : x = a
  · subst h1
    have hr : HasDerivAt (fun y => u x * exp (-κ * (y - x))) (w x) x :=
      ((((hasDerivAt_id' x).sub_const x).const_mul (-κ)).exp.const_mul (u x)).congr_deriv (by rw [hw, sub_self, mul_zero, exp_zero]; ring)
    rw [patch_right ha le_rfl, sub_self, mul_zero, exp_zero, mul_one]
    refine glue (hu x) hr ?_ (Eventually.of_forall fun y hy => patch_right ha hy)
    filter_upwards [Ioi_mem_nhds (by linarith : -x < x)] with y hy hy'
    rcases (mem_Iic.1 hy').eq_or_lt with rfl | h
    · rw [patch_right ha le_rfl]; simp
    · exact patch_in hy h
  · by_cases h2 : x = -a
    · subst h2
      have hl : HasDerivAt (fun x => s * (u a * exp (-κ * (-x - a)))) (-s * w a) (-a) :=
        ((((hasDerivAt_id' (-a)).fun_neg.sub_const a).const_mul (-κ)).exp.const_mul (u a) |>.const_mul s).congr_deriv
          (by rw [hw, neg_neg, sub_self, mul_zero, exp_zero]; ring)
      rw [patch_left ha le_rfl, neg_neg, sub_self, mul_zero, exp_zero, mul_one]
      refine glue hl (hs' ▸ hu (-a)) (Eventually.of_forall fun y hy => patch_left ha hy) ?_
      filter_upwards [Iio_mem_nhds (by linarith : -a < a)] with y hy hy'
      rcases (mem_Ici.1 hy').eq_or_lt with rfl | h
      · rw [patch_left ha le_rfl, hs]; simp
      · exact patch_in h hy
    · exact patch_slope ha hu hw h1 h2

/-- The square of a patched wave adds up to what is inside and `u(a)²/κ` outside. -/
lemma patch_sq {u : ℝ → ℝ} {a κ s : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hu : Continuous u) (h1 : s ^ 2 = 1) :
    Integrable (fun x => patch u a κ s x ^ 2) ∧ ∫ x, patch u a κ s x ^ 2 = (∫ x in -a..a, u x ^ 2) + u a ^ 2 / κ := by
  have hr : EqOn (fun x => patch u a κ s x ^ 2) (fun x => u a ^ 2 * exp (2 * κ * a) * exp (-(2 * κ) * x)) (Ioi a) := fun x hx => by
    simp only
    rw [patch_right ha (le_of_lt hx), mul_pow, mul_assoc, ← exp_add, ← exp_nat_mul]
    congr 2; push_cast; ring
  have hl : EqOn (fun x => patch u a κ s x ^ 2) (fun x => u a ^ 2 * exp (2 * κ * a) * exp (2 * κ * x)) (Iic (-a)) := fun x hx => by
    simp only
    rw [patch_left ha hx, mul_pow, h1, one_mul, mul_pow, mul_assoc, ← exp_add, ← exp_nat_mul]
    congr 2; push_cast; ring
  have hm : EqOn (fun x => patch u a κ s x ^ 2) (fun x => u x ^ 2) (Ioo (-a) a) := fun x hx => by simp only [patch_in hx.1 hx.2]
  have ir : IntegrableOn (fun x => patch u a κ s x ^ 2) (Ioi a) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (by linarith : -(2 * κ) < 0) a).const_mul _) hr.symm measurableSet_Ioi
  have il : IntegrableOn (fun x => patch u a κ s x ^ 2) (Iic (-a)) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic (by linarith : 0 < 2 * κ) (-a)).const_mul _) hl.symm measurableSet_Iic
  have im : IntegrableOn (fun x => patch u a κ s x ^ 2) (Ioc (-a) a) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((hu.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun hm.symm measurableSet_Ioo
  have ila : IntegrableOn (fun x => patch u a κ s x ^ 2) (Iic a) := by
    rw [← Iic_union_Ioc_eq_Iic (by linarith : -a ≤ a)]; exact il.union im
  have e1 : exp (2 * κ * -a) = (exp (2 * κ * a))⁻¹ := by rw [← exp_neg, mul_neg]
  have e2 : exp (-(2 * κ) * a) = (exp (2 * κ * a))⁻¹ := by rw [← exp_neg, neg_mul]
  constructor
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := a)]; exact ila.union ir
  · rw [← intervalIntegral.integral_Iic_add_Ioi ila ir, ← sub_add_cancel (∫ x in Iic a, patch u a κ s x ^ 2) (∫ x in Iic (-a), patch u a κ s x ^ 2),
      intervalIntegral.integral_Iic_sub_Iic il ila, setIntegral_congr_fun measurableSet_Ioi hr, setIntegral_congr_fun measurableSet_Iic hl,
      integral_const_mul, integral_const_mul, integral_exp_mul_Ioi (by linarith), integral_exp_mul_Iic (by linarith),
      intervalIntegral.integral_congr_Ioo_of_le (by linarith : -a ≤ a) hm]
    rw [e1, e2]
    field_simp
    ring

/-! ### The states -/

/-- `gamma0` in `FiniteWell`. -/
noncomputable def gamma0 (V0 a m hbar : ℝ) : ℝ := a * √(2 * m * V0) / hbar

/-- `E` of a state in `FiniteWell._solve`, with `l = g/a`. -/
noncomputable def energy (V0 a m hbar g : ℝ) : ℝ := (hbar * (g / a)) ^ 2 / (2 * m) - V0

/-- `kappa` of a state in `FiniteWell._solve`. -/
noncomputable def kappa (V0 a m hbar g : ℝ) : ℝ := √(max (-2 * m * energy V0 a m hbar g) 0) / hbar

/-- `FiniteWell.psi`, with `norm` and `edge` as there, for the state of bracket `q`. -/
noncomputable def psi (a : ℝ) (q : ℕ) (l κ x : ℝ) : ℝ :=
  if q % 2 = 0 then 1 / √(a + sin (2 * l * a) / (2 * l) + cos (l * a) ^ 2 / κ) * (if |x| < a then cos (l * x) else cos (l * a) * exp (-κ * (|x| - a)))
  else 1 / √(a - sin (2 * l * a) / (2 * l) + sin (l * a) ^ 2 / κ) * (if |x| < a then sin (l * x) else SignType.sign x * sin (l * a) * exp (-κ * (|x| - a)))

/-- The well itself: `-V₀` between the walls and 0 outside. -/
noncomputable def potential (V0 a x : ℝ) : ℝ := if |x| < a then -V0 else 0

/-- What the equation needs of a root: `κ > 0`, the two rates have the sum of squares that belongs to `V₀`, and the slope of what is inside fits at the wall. -/
lemma fits {V0 a m hbar : ℝ} (hV : 0 < V0) (ha : 0 < a) (hm : 0 < m) (hh : 0 < hbar) {q : ℕ} {z : ℝ} (hz : z ∈ Ioo (low q) (high (gamma0 V0 a m hbar) q))
    (h0 : side (gamma0 V0 a m hbar) q z = 0) :
    energy V0 a m hbar z < 0 ∧ 0 < z / a ∧ 0 < kappa V0 a m hbar z ∧ kappa V0 a m hbar z ^ 2 = -(2 * m / hbar ^ 2) * energy V0 a m hbar z ∧
    if q % 2 = 0 then cos z ≠ 0 ∧ z / a * sin z = kappa V0 a m hbar z * cos z else sin z ≠ 0 ∧ z / a * cos z = -kappa V0 a m hbar z * sin z := by
  obtain ⟨z0, -, -, zg⟩ := inside hz
  have hl : 0 < z / a := by positivity
  have hg : gamma0 V0 a m hbar ^ 2 = a ^ 2 * (2 * m * V0) / hbar ^ 2 := by rw [gamma0, div_pow, mul_pow, sq_sqrt (by positivity)]
  have hE : -2 * m * energy V0 a m hbar z = hbar ^ 2 / a ^ 2 * (gamma0 V0 a m hbar ^ 2 - z ^ 2) := by rw [hg, energy]; field_simp; ring
  have hgz : 0 < gamma0 V0 a m hbar ^ 2 - z ^ 2 := by nlinarith
  have hEpos : 0 < -2 * m * energy V0 a m hbar z := by rw [hE]; positivity
  have hEneg : energy V0 a m hbar z < 0 := by
    by_contra hc
    nlinarith [mul_nonneg hm.le (not_lt.1 hc)]
  have hκ : 0 < kappa V0 a m hbar z := by rw [kappa, max_eq_left hEpos.le]; positivity
  have hκ2 : kappa V0 a m hbar z ^ 2 = -(2 * m / hbar ^ 2) * energy V0 a m hbar z := by
    rw [kappa, max_eq_left hEpos.le, div_pow, sq_sqrt hEpos.le]; ring
  have hr : √(max (gamma0 V0 a m hbar * gamma0 V0 a m hbar / (z * z) - 1) 0) = kappa V0 a m hbar z / (z / a) := by
    have : gamma0 V0 a m hbar * gamma0 V0 a m hbar / (z * z) - 1 = (kappa V0 a m hbar z / (z / a)) ^ 2 := by
      rw [div_pow, hκ2, show -(2 * m / hbar ^ 2) * energy V0 a m hbar z = (-2 * m * energy V0 a m hbar z) / hbar ^ 2 by ring, hE]
      field_simp
    rw [this, max_eq_left (sq_nonneg _), sqrt_sq (by positivity)]
  have hpos : 0 < kappa V0 a m hbar z / (z / a) := by positivity
  refine ⟨hEneg, hl, hκ, hκ2, ?_⟩
  generalize kappa V0 a m hbar z = κ at *
  rw [side] at h0
  split_ifs at h0 ⊢ with hq
  · rw [even, hr, sub_eq_zero, tan_eq_sin_div_cos] at h0
    have hc : cos z ≠ 0 := fun hc => by rw [hc, div_zero] at h0; exact hpos.ne h0
    refine ⟨hc, ?_⟩
    rw [div_eq_div_iff hc hl.ne'] at h0
    linear_combination h0
  · rw [odd, hr, sub_eq_zero, tan_eq_sin_div_cos, div_div_eq_mul_div] at h0
    have hs : sin z ≠ 0 := fun hs => by rw [hs, div_zero] at h0; exact hpos.ne h0
    refine ⟨hs, ?_⟩
    rw [div_eq_div_iff hs hl.ne'] at h0
    linear_combination -h0

lemma cos_sq_sum {l : ℝ} (hl : l ≠ 0) (a : ℝ) : ∫ x in -a..a, cos (l * x) ^ 2 = a + sin (2 * l * a) / (2 * l) := by
  have hd (x : ℝ) : HasDerivAt (fun x => x / 2 + sin (2 * l * x) / (4 * l)) (cos (l * x) ^ 2) x := by
    refine (((hasDerivAt_id' x).div_const 2).fun_add (((hasDerivAt_id' x).const_mul (2 * l)).sin.div_const (4 * l))).congr_deriv ?_
    rw [cos_sq, ← mul_assoc]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (by apply Continuous.intervalIntegrable; fun_prop), mul_neg, sin_neg]
  field_simp; ring

lemma sin_sq_sum {l : ℝ} (hl : l ≠ 0) (a : ℝ) : ∫ x in -a..a, sin (l * x) ^ 2 = a - sin (2 * l * a) / (2 * l) := by
  have hd (x : ℝ) : HasDerivAt (fun x => x / 2 - sin (2 * l * x) / (4 * l)) (sin (l * x) ^ 2) x := by
    refine (((hasDerivAt_id' x).div_const 2).fun_sub (((hasDerivAt_id' x).const_mul (2 * l)).sin.div_const (4 * l))).congr_deriv ?_
    rw [sin_sq_eq_half_sub, ← mul_assoc]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (by apply Continuous.intervalIntegrable; fun_prop), mul_neg, sin_neg]
  field_simp; ring

/-- `psi` as a patched wave. -/
lemma psi_eq {a : ℝ} (ha : 0 < a) (q : ℕ) (l κ : ℝ) : ∃ u w : ℝ → ℝ, ∃ s : ℝ, ∃ c : ℝ, psi a q l κ = (fun x => c * patch u a κ s x) ∧ s ^ 2 = 1
    ∧ (∀ x, HasDerivAt u (w x) x) ∧ (∀ x, HasDerivAt w (-l ^ 2 * u x) x) ∧ u (-a) = s * u a ∧ w (-a) = -s * w a
    ∧ (if q % 2 = 0 then u a = cos (l * a) ∧ w a = -l * sin (l * a) else u a = sin (l * a) ∧ w a = l * cos (l * a))
    ∧ (l ≠ 0 → c = 1 / √((∫ x in -a..a, u x ^ 2) + u a ^ 2 / κ)) := by
  have hc (x : ℝ) : HasDerivAt (fun x => cos (l * x)) (-l * sin (l * x)) x := ((hasDerivAt_id' x).const_mul l).cos.congr_deriv (by ring)
  have hs (x : ℝ) : HasDerivAt (fun x => sin (l * x)) (l * cos (l * x)) x := ((hasDerivAt_id' x).const_mul l).sin.congr_deriv (by ring)
  by_cases hq : q % 2 = 0
  · refine ⟨fun x => cos (l * x), fun x => -l * sin (l * x), 1, 1 / √(a + sin (2 * l * a) / (2 * l) + cos (l * a) ^ 2 / κ), ?_, by norm_num, hc,
      fun x => ((hs x).const_mul (-l)).congr_deriv (by ring), by simp, by simp, by simp [hq], fun hl => by rw [cos_sq_sum hl]⟩
    funext x
    simp only [psi, patch, ite_eq_left hq, ite_self, one_mul]
  · refine ⟨fun x => sin (l * x), fun x => l * cos (l * x), -1, 1 / √(a - sin (2 * l * a) / (2 * l) + sin (l * a) ^ 2 / κ), ?_, by norm_num, hs,
      fun x => ((hc x).const_mul l).congr_deriv (by ring), by simp, by simp, by simp [hq], fun hl => by rw [sin_sq_sum hl]⟩
    funext x
    simp only [psi, patch, ite_eq_right hq]
    by_cases hx : |x| < a
    · simp only [ite_eq_left hx]
    · have h0 : x ≠ 0 := fun h => hx (by simpa [h] using ha)
      simp only [ite_eq_right hx]
      rcases h0.lt_or_gt with h | h
      · rw [sign_neg h, ite_eq_right h.not_gt]; simp
      · rw [sign_pos h, ite_eq_left h]; simp

/-- **The wave of `psi` is a state of the well.** Let `z` be the root of its bracket. Then the wave has a slope at every place, the walls included, and the slope is
continuous, so neither
jumps. Everywhere but at the walls the slope has a slope, and that is `(2m/ħ²)(V - E) ψ`. The energy is below 0. -/
theorem solves {V0 a m hbar : ℝ} (hV : 0 < V0) (ha : 0 < a) (hm : 0 < m) (hh : 0 < hbar) {q : ℕ} {z : ℝ} (hz : z ∈ Ioo (low q) (high (gamma0 V0 a m hbar) q))
    (h0 : side (gamma0 V0 a m hbar) q z = 0) :
    energy V0 a m hbar z < 0 ∧ ∃ slope : ℝ → ℝ, Continuous slope ∧ (∀ x, HasDerivAt (psi a q (z / a) (kappa V0 a m hbar z)) (slope x) x) ∧
      ∀ x, |x| ≠ a → HasDerivAt slope (2 * m / hbar ^ 2 * (potential V0 a x - energy V0 a m hbar z) * psi a q (z / a) (kappa V0 a m hbar z) x) x := by
  obtain ⟨hE, hl, hκ, hκ2, hfit⟩ := fits hV ha hm hh hz h0
  refine ⟨hE, ?_⟩
  obtain ⟨u, w, s, c, e, hs, hu, hw, hus, hws, hua, -⟩ := psi_eq ha q (z / a) (kappa V0 a m hbar z)
  have hwa : w a = -kappa V0 a m hbar z * u a := by
    rw [div_mul_cancel₀ z ha.ne'] at hua
    split_ifs at hfit hua
    · rw [hua.1, hua.2]; linear_combination -hfit.2
    · rw [hua.1, hua.2, hfit.2]
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun x => (hw x).continuousAt
  refine ⟨fun x => c * patch w a (kappa V0 a m hbar z) (-s) x, (patch_cont ha hwc hws).const_mul c, fun x => ?_, fun x hx => ?_⟩
  · rw [e]; exact (patch_slope_all ha hu hwa hus hws x).const_mul c
  · have h1 : x ≠ a := fun h => hx (by rw [h, abs_of_pos ha])
    have h2 : x ≠ -a := fun h => hx (by rw [h, abs_neg, abs_of_pos ha])
    rw [e]
    by_cases hin : |x| < a
    · obtain ⟨x1, x2⟩ := abs_lt.1 hin
      have hev : patch w a (kappa V0 a m hbar z) (-s) =ᶠ[nhds x] w := by filter_upwards [Ioo_mem_nhds x1 x2] with y hy using patch_in hy.1 hy.2
      refine (((hw x).congr_of_eventuallyEq hev).const_mul c).congr_deriv ?_
      beta_reduce
      rw [patch_in x1 x2, potential, ite_eq_left hin, energy]
      field_simp; ring
    · have key : ∀ y, a < |y| → HasDerivAt (patch w a (kappa V0 a m hbar z) (-s)) (kappa V0 a m hbar z ^ 2 * patch u a (kappa V0 a m hbar z) s y) y := by
        intro y hy
        generalize kappa V0 a m hbar z = κ at *
        rcases lt_abs.1 hy with h | h
        · rw [patch_right ha h.le]
          have hev : patch w a κ (-s) =ᶠ[nhds y] fun x => w a * exp (-κ * (x - a)) := by filter_upwards [Ioi_mem_nhds h] with t ht using patch_right ha (le_of_lt ht)
          exact ((((((hasDerivAt_id' y).sub_const a).const_mul (-κ)).exp.const_mul (w a))).congr_of_eventuallyEq hev).congr_deriv (by rw [hwa]; ring)
        · have h' : y < -a := by linarith
          rw [patch_left ha h'.le]
          have hev : patch w a κ (-s) =ᶠ[nhds y] fun x => -s * (w a * exp (-κ * (-x - a))) := by
            filter_upwards [Iio_mem_nhds h'] with t ht using patch_left ha (le_of_lt ht)
          exact ((((((hasDerivAt_id' y).fun_neg.sub_const a).const_mul (-κ)).exp.const_mul (w a) |>.const_mul (-s))).congr_of_eventuallyEq hev).congr_deriv (by rw [hwa]; ring)
      refine ((key x (lt_of_le_of_ne (not_lt.1 hin) (Ne.symm hx))).const_mul c).congr_deriv ?_
      rw [potential, ite_eq_right hin, hκ2]; ring

/-- **The factor `norm` makes `∫ ψ² dx = 1`.** -/
theorem norm_one {V0 a m hbar : ℝ} (hV : 0 < V0) (ha : 0 < a) (hm : 0 < m) (hh : 0 < hbar) {q : ℕ} {z : ℝ} (hz : z ∈ Ioo (low q) (high (gamma0 V0 a m hbar) q))
    (h0 : side (gamma0 V0 a m hbar) q z = 0) : ∫ x, psi a q (z / a) (kappa V0 a m hbar z) x ^ 2 = 1 := by
  obtain ⟨-, hl, hκ, -, hfit⟩ := fits hV ha hm hh hz h0
  obtain ⟨u, w, s, c, e, hs, hu, -, -, -, hua, hc⟩ := psi_eq ha q (z / a) (kappa V0 a m hbar z)
  have huc : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hu0 : u a ≠ 0 := by
    rw [div_mul_cancel₀ z ha.ne'] at hua
    split_ifs at hfit hua
    · rw [hua.1]; exact hfit.1
    · rw [hua.1]; exact hfit.1
  have hD : 0 < (∫ x in -a..a, u x ^ 2) + u a ^ 2 / kappa V0 a m hbar z :=
    add_pos_of_nonneg_of_pos (intervalIntegral.integral_nonneg (by linarith) fun x _ => sq_nonneg _) (by positivity)
  simp_rw [e, mul_pow]
  rw [integral_const_mul, (patch_sq ha hκ huc hs).2, hc hl.ne', div_pow, sq_sqrt hD.le, one_pow, one_div_mul_cancel hD.ne']

end QMKitChecks.FiniteWell
