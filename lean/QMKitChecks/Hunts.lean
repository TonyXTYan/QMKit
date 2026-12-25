/-
The small searches in the labs' pages: `bestStrength` in `demos/feedback-cooling.js`, `lowest` in `demos/squeezing.js`, the golden section and the halving in `solve` of
`demos/superposed-bragg.js`, `jitterFor` in `demos/hong-ou-mandel.js`, and the search for a place among sums in `demos/eigenstates.js` and `demos/reference-frames.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Searches that close in

* `stays_inside`, `closing_in` : if a curve only falls up to its lowest place and only rises after it, that place never leaves the stretch that is kept, whatever two points
  inside are looked at. So the middle of what is left after `n` rounds is off by at most `(b − a)·qⁿ/2`: by thirds `q` is 2/3 (`thirds`), by the golden section 0.618
  (`golden`).
* `golden_again` : the golden section may keep one of its two values, since the point that is left is one of the two for the shorter stretch.
* `halved` : halving keeps a place in between where a continuous curve has the value that is asked for.
* `place_found` : the search among running sums ends at the first place whose sum is above the number that was drawn, so **each place comes with the chance of its weight**.
-/

namespace QMKitChecks.Hunts

open Finset

/-! ### The lowest place of a dip -/

/-- One round: of a stretch and two points in it, what is kept. -/
noncomputable def keep (f : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  if f (u s.1 s.2) < f (v s.1 s.2) then (s.1, v s.1 s.2) else (u s.1 s.2, s.2)

/-- One dip: the curve falls up to `x` and rises from there. -/
def Dip (f : ℝ → ℝ) (x : ℝ) (s : Set ℝ) : Prop := StrictAntiOn f (s ∩ Set.Iic x) ∧ StrictMonoOn f (s ∩ Set.Ici x)

theorem stays_inside {f : ℝ → ℝ} {x : ℝ} {S : Set ℝ} (hf : Dip f x S) {u v : ℝ → ℝ → ℝ} {s : ℝ × ℝ} (hu : u s.1 s.2 ∈ S) (hv : v s.1 s.2 ∈ S)
    (huv : u s.1 s.2 < v s.1 s.2) (hx : x ∈ Set.Icc s.1 s.2) : x ∈ Set.Icc (keep f u v s).1 (keep f u v s).2 := by
  rw [keep]
  split_ifs with h
  · refine ⟨hx.1, ?_⟩
    by_contra hc
    have hc := not_le.1 hc
    exact absurd (hf.1 ⟨hu, (huv.trans hc).le⟩ ⟨hv, hc.le⟩ huv) h.not_gt
  · refine ⟨?_, hx.2⟩
    by_contra hc
    have hc := not_le.1 hc
    exact h (hf.2 ⟨hu, hc.le⟩ ⟨hv, (hc.trans huv).le⟩ huv)

/-- **After `n` rounds the middle of what is left is within `(b − a)·qⁿ/2` of the lowest place**, if each round keeps the share `q` of the stretch. -/
theorem closing_in {f : ℝ → ℝ} {x a b q : ℝ} (hab : a < b) (hq : 0 < q) (hf : Dip f x (Set.Icc a b)) (hx : x ∈ Set.Icc a b) {u v : ℝ → ℝ → ℝ}
    (hu : ∀ a b, a < b → u a b = b - q * (b - a)) (hv : ∀ a b, a < b → v a b = a + q * (b - a)) (h1 : 1 / 2 < q) (h2 : q < 1) (n : ℕ) :
    let s := (keep f u v)^[n] (a, b)
    |(s.1 + s.2) / 2 - x| ≤ (b - a) * q ^ n / 2 := by
  have key : ∀ n, let s := (keep f u v)^[n] (a, b)
      s.2 - s.1 = (b - a) * q ^ n ∧ x ∈ Set.Icc s.1 s.2 ∧ a ≤ s.1 ∧ s.2 ≤ b := by
    intro n
    induction n with
    | zero => simp [hx.1, hx.2]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set s := (keep f u v)^[n] (a, b)
      obtain ⟨e, hs, ha, hb⟩ := ih
      have hp : 0 < (b - a) * q ^ n := mul_pos (sub_pos.2 hab) (pow_pos hq n)
      have hl : s.1 < s.2 := by linarith
      have eu := hu _ _ hl
      have ev := hv _ _ hl
      have d : 0 < s.2 - s.1 := sub_pos.2 hl
      have huv : u s.1 s.2 < v s.1 s.2 := by rw [eu, ev]; nlinarith
      have lu : s.1 ≤ u s.1 s.2 := by rw [eu]; nlinarith
      have lv : v s.1 s.2 ≤ s.2 := by rw [ev]; nlinarith
      refine ⟨?_, stays_inside hf ⟨ha.trans lu, (huv.le.trans lv).trans hb⟩ ⟨(ha.trans lu).trans huv.le, lv.trans hb⟩ huv hs, ?_, ?_⟩
      · rw [keep]; split_ifs
        · show v s.1 s.2 - s.1 = _; rw [ev, pow_succ, ← mul_assoc, ← e]; ring
        · show s.2 - u s.1 s.2 = _; rw [eu, pow_succ, ← mul_assoc, ← e]; ring
      · rw [keep]; split_ifs <;> [exact ha; exact ha.trans lu]
      · rw [keep]; split_ifs <;> [exact lv.trans hb; exact hb]
  intro s
  obtain ⟨e, ⟨h3, h4⟩, -, -⟩ := key n
  have e : s.2 - s.1 = (b - a) * q ^ n := e
  have h3 : s.1 ≤ x := h3
  have h4 : x ≤ s.2 := h4
  rw [← e, abs_le]; constructor <;> linarith

/-- `bestStrength` by thirds, 40 rounds between `log 0.01` and `log 10`: closer than `4·10⁻⁷` in the logarithm. -/
theorem thirds {f : ℝ → ℝ} {x a b : ℝ} (hab : a < b) (hf : Dip f x (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (n : ℕ) :
    let s := (keep f (fun a b => a + (b - a) / 3) (fun a b => b - (b - a) / 3))^[n] (a, b)
    |(s.1 + s.2) / 2 - x| ≤ (b - a) * (2 / 3) ^ n / 2 :=
  closing_in hab (by norm_num) hf hx (fun a b _ => by ring) (fun a b _ => by ring) (by norm_num) (by norm_num) n

/-- `(√5 − 1)/2`. -/
noncomputable def gold : ℝ := (√5 - 1) / 2

theorem gold_sq : gold ^ 2 = 1 - gold := by
  have : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  rw [gold]; linear_combination this / 4

theorem gold_mem : 1 / 2 < gold ∧ gold < 1 := by
  have h1 : (2 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h2 : √5 < (3 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> rw [gold] <;> linarith

/-- `lowest` by the golden section. -/
theorem golden {f : ℝ → ℝ} {x a b : ℝ} (hab : a < b) (hf : Dip f x (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (n : ℕ) :
    let s := (keep f (fun a b => b - gold * (b - a)) (fun a b => a + gold * (b - a)))^[n] (a, b)
    |(s.1 + s.2) / 2 - x| ≤ (b - a) * gold ^ n / 2 :=
  closing_in hab (by have := gold_mem.1; linarith) hf hx (fun _ _ _ => rfl) (fun _ _ _ => rfl) gold_mem.1 gold_mem.2 n

/-- **One value can be kept from round to round**: `solve` looks at one new point only. The lower point is the upper one of the stretch from `a` to the upper point, and the
upper point the lower one of the stretch from the lower point to `b`. -/
theorem golden_again (a b : ℝ) : a + gold * ((a + gold * (b - a)) - a) = b - gold * (b - a) ∧
    b - gold * (b - (b - gold * (b - a))) = a + gold * (b - a) := by
  constructor
  · linear_combination (b - a) * gold_sq
  · linear_combination -(b - a) * gold_sq

/-! ### Halving -/

/-- One round of `jitterFor`, and of the search for a beam splitter: the lower end goes up if the curve is still above the value there. -/
noncomputable def half (f : ℝ → ℝ) (p : ℝ) (s : ℝ × ℝ) : ℝ × ℝ := if p < f ((s.1 + s.2) / 2) then ((s.1 + s.2) / 2, s.2) else (s.1, (s.1 + s.2) / 2)

/-- **Halving closes in on a place where the curve has the value**: if it starts above it and ends at or below it, then after `n` rounds there is a place with `f x = p` within
`(b − a)/2ⁿ` of the upper end, which is what the lab takes. -/
theorem halved {f : ℝ → ℝ} (hf : Continuous f) {a b p : ℝ} (hab : a ≤ b) (ha : p < f a) (hb : f b ≤ p) (n : ℕ) :
    let s := (half f p)^[n] (a, b)
    s.2 - s.1 = (b - a) / 2 ^ n ∧ ∃ x ∈ Set.Icc s.1 s.2, f x = p := by
  have key : ∀ n, let s := (half f p)^[n] (a, b)
      s.2 - s.1 = (b - a) / 2 ^ n ∧ p < f s.1 ∧ f s.2 ≤ p := by
    intro n
    induction n with
    | zero => simp [ha, hb]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set s := (half f p)^[n] (a, b)
      obtain ⟨e, h1, h2⟩ := ih
      have e' : (b - a) / 2 ^ (n + 1) = (s.2 - s.1) / 2 := by rw [e, pow_succ]; field_simp
      rw [half]
      split_ifs with h
      · exact ⟨by rw [e']; show s.2 - (s.1 + s.2) / 2 = _; ring, h, h2⟩
      · exact ⟨by rw [e']; show (s.1 + s.2) / 2 - s.1 = _; ring, h1, not_lt.1 h⟩
  intro s
  obtain ⟨e, h1, h2⟩ := key n
  have h1 : p < f s.1 := h1
  have h2 : f s.2 ≤ p := h2
  have hs : s.1 ≤ s.2 := by have : 0 ≤ (b - a) / 2 ^ n := div_nonneg (sub_nonneg.2 hab) (by positivity)
                            have e : s.2 - s.1 = (b - a) / 2 ^ n := e
                            linarith
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hs hf.continuousOn ⟨h2, h1.le⟩
  exact ⟨e, x, hx, he⟩

/-! ### A place among sums -/

/-- `while (lo < hi) { mid = (lo + hi) >> 1; if (upTo[mid] > want) hi = mid; else lo = mid + 1; }` -/
noncomputable def place (upTo : ℕ → ℝ) (want : ℝ) (lo hi : ℕ) : ℕ :=
  if h : lo < hi then (if want < upTo ((lo + hi) / 2) then place upTo want lo ((lo + hi) / 2) else place upTo want ((lo + hi) / 2 + 1) hi) else lo
termination_by hi - lo
decreasing_by all_goals omega

theorem place_between {upTo : ℕ → ℝ} (hm : Monotone upTo) (want : ℝ) (lo hi : ℕ) (h : lo ≤ hi) (h0 : ∀ j < lo, upTo j ≤ want) (h1 : want < upTo hi) :
    (∀ j < place upTo want lo hi, upTo j ≤ want) ∧ want < upTo (place upTo want lo hi) := by
  fun_induction place upTo want lo hi with
  | case1 lo hi hl hw ih => exact ih (by omega) h0 hw
  | case2 lo hi hl hw ih => exact ih (by omega) (fun j hj => (hm (by omega)).trans (not_lt.1 hw)) h1
  | case3 lo hi hl => obtain rfl : lo = hi := by omega
                      exact ⟨h0, h1⟩

/-- **It ends at the place `i` just for the numbers from the sum before `i` up to that with `i`**, a stretch as long as the weight of `i`. The numbers drawn are below the sum of all
`n + 1` weights. -/
theorem place_found {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (n : ℕ) {want : ℝ} (h0 : 0 ≤ want) (h1 : want < ∑ j ∈ range (n + 1), w j) (i : ℕ) :
    place (fun i => ∑ j ∈ range (i + 1), w j) want 0 n = i ↔ ∑ j ∈ range i, w j ≤ want ∧ want < ∑ j ∈ range (i + 1), w j := by
  have hm : Monotone fun i => ∑ j ∈ range (i + 1), w j := fun a b h => sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => hw _
  obtain ⟨h2, h3⟩ := place_between hm want 0 n (Nat.zero_le _) (by simp) h1
  set k := place (fun i => ∑ j ∈ range (i + 1), w j) want 0 n
  have low : ∑ j ∈ range k, w j ≤ want := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk]; simpa using h0
    · have := h2 (k - 1) (by omega); simpa [Nat.sub_add_cancel hk] using this
  constructor
  · rintro rfl; exact ⟨low, h3⟩
  · rintro ⟨h4, h5⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have : ∑ j ∈ range (k + 1), w j ≤ ∑ j ∈ range i, w j := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun _ _ _ => hw _
      linarith
    · have : ∑ j ∈ range (i + 1), w j ≤ ∑ j ∈ range k, w j := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h) fun _ _ _ => hw _
      linarith

end QMKitChecks.Hunts
