/-
How the labs draw what is found: the dots of `sampleRow` and `SlitRun`, the pairs of `BellRun`, `EraserRun` and `GhostRun`, and the shares of `Tunnelling`, all
in `demos/parts/sim.js`.
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import QMKitChecks.Records

/-!
# Drawing by chance

Everything is drawn from numbers that `random` spreads evenly between 0 and 1. A chance is here the length of the numbers that lead to an outcome.

* `pick_iff`, `pick_chance` : the loop that takes one weight after the other from a number **finds each place with the chance of its weight**. `sampleRow`,
  `BellRun.pair` and `GhostRun` all have it.
* `drop_eq`, `lands_eq` : each particle of a pass has a number of its own, in order, and **lands in the beat in which the chance of arrival passes its number**.
  So a particle that got the number `u` lands in one beat only, and its chance to land in it is what arrives in that beat.
* `heard_eq`, `heard_whole`, `heard_correlation` : detectors that answer wrongly or not at all: the four chances of a pair as the lab has them, and the
  correlation that they give.
* `local_below_two`, `missed_limit` : whatever such detectors do, a source that sends each side its answer along never gets past 2. A perfect pair does so just
  as long as less than `1 - 2/(1 + √2)`, about 17%, is missed on each side.
* `contrast_true` : what `contrast` works out from the dots of an eraser tends to the visibility. `brightest` : no place is brighter than the middle, as its way
  to draw a place needs.
* `shares_whole`, `share_inside` : before, inside and beyond the obstacle add up to all, and no share is negative.
* `pair_spread` : a ghost pair is drawn with the spread and the correlation that it should have.
-/

open Real MeasureTheory

namespace QMKitChecks.Clicks

/-! ### One place out of many -/

/-- The loop `while (j < last && (u -= weights[j]) >= 0) j++`: the place at which it ends. -/
noncomputable def pick : List ℝ → ℝ → ℕ
  | [], _ => 0
  | [_], _ => 0
  | w :: v :: rest, u => if 0 ≤ u - w then pick (v :: rest) (u - w) + 1 else 0

/-- **It ends at the place `j` just for the numbers between the sum of the weights before `j` and that sum with `j`.** What is above all weights goes to the
last place. -/
theorem pick_iff (w : List ℝ) (hw : ∀ x ∈ w, 0 ≤ x) (u : ℝ) (hu : 0 ≤ u) (j : ℕ) (hj : j < w.length) :
    pick w u = j ↔ (w.take j).sum ≤ u ∧ (j + 1 = w.length ∨ u < (w.take (j + 1)).sum) := by
  induction w generalizing u j with
  | nil => simp at hj
  | cons x l ih =>
    cases l with
    | nil =>
      obtain rfl : j = 0 := by simpa using hj
      simp [pick, hu]
    | cons y l =>
      have hl : ∀ z ∈ y :: l, 0 ≤ z := fun z hz => hw z (List.mem_cons_of_mem _ hz)
      rw [pick]
      split_ifs with h
      · cases j with
        | zero =>
          constructor
          · intro hh; omega
          · rintro ⟨-, b⟩
            have : u < x := by simpa using b
            linarith
        | succ j =>
          have := ih hl (u - x) h j (by simpa using hj)
          have t : ∀ k, ((x :: y :: l).take (k + 1)).sum = x + ((y :: l).take k).sum := fun k => by rw [List.take_succ_cons, List.sum_cons]
          rw [Nat.add_right_cancel_iff, this, t, t, List.length_cons (a := x), Nat.add_right_cancel_iff]
          constructor <;> rintro ⟨a, b⟩ <;> refine ⟨by linarith, b.imp id fun b => by linarith⟩
      · cases j with
        | zero => simp [hu]; linarith
        | succ j =>
          have : 0 ≤ ((y :: l).take j).sum := List.sum_nonneg fun z hz => hl z (List.mem_of_mem_take hz)
          rw [List.take_succ_cons, List.sum_cons]
          constructor
          · intro h; omega
          · rintro ⟨a, -⟩; linarith

/-- **Each place comes with the chance of its weight**: the numbers `u` between 0 and 1 for which `u · total` ends at `j` fill the length `w[j]/total`. -/
theorem pick_chance (w : List ℝ) (hw : ∀ x ∈ w, 0 ≤ x) (h0 : 0 < w.sum) (j : ℕ) (hj : j < w.length) :
    volume {u : ℝ | u ∈ Set.Ico 0 1 ∧ pick w (u * w.sum) = j} = ENNReal.ofReal (w[j] / w.sum) := by
  have lower : 0 ≤ (w.take j).sum := List.sum_nonneg fun z hz => hw z (List.mem_of_mem_take hz)
  have next : (w.take (j + 1)).sum = (w.take j).sum + w[j] := List.sum_take_succ w j hj
  have upper : (w.take (j + 1)).sum ≤ w.sum := by
    have h := congrArg List.sum (List.take_append_drop (j + 1) w)
    rw [List.sum_append] at h
    have : 0 ≤ (w.drop (j + 1)).sum := List.sum_nonneg fun z hz => hw z (List.mem_of_mem_drop hz)
    linarith
  have e : {u : ℝ | u ∈ Set.Ico 0 1 ∧ pick w (u * w.sum) = j} = Set.Ico ((w.take j).sum / w.sum) ((w.take (j + 1)).sum / w.sum) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, div_le_iff₀ h0, lt_div_iff₀ h0]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      obtain ⟨c1, c2⟩ := (pick_iff w hw _ (mul_nonneg a h0.le) j hj).1 c
      refine ⟨c1, c2.elim (fun c2 => ?_) id⟩
      rw [c2, List.take_length]; nlinarith
    · rintro ⟨a, b⟩
      have u0 : 0 ≤ u := by by_contra h; nlinarith [not_le.1 h]
      exact ⟨⟨u0, by by_contra h; nlinarith [not_lt.1 h]⟩, (pick_iff w hw _ (mul_nonneg u0 h0.le) j hj).2 ⟨a, .inr b⟩⟩
  rw [e, volume_Ico, next]; congr 1; ring

/-! ### When a particle lands -/

/-- The loop of `#land` over the numbers that are left, the least first: those below what has arrived by now land and are gone. -/
noncomputable def drop (arrived : ℝ) : List ℝ → List ℝ
  | [] => []
  | u :: rest => if u < arrived then drop arrived rest else u :: rest

/-- As the numbers are in order, what is left is all numbers that have not been reached. -/
theorem drop_eq (l : List ℝ) (h : l.Pairwise (· ≤ ·)) (arrived : ℝ) : drop arrived l = l.filter fun u => arrived ≤ u := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [drop]
    split_ifs with hu
    · rw [ih h2, List.filter_cons_of_neg (by simpa using hu)]
    · have : ∀ v ∈ u :: l, decide (arrived ≤ v) = true := fun v hv => by
        rcases List.mem_cons.1 hv with rfl | hv
        · simpa using not_lt.1 hu
        · simpa using (not_lt.1 hu).trans (h1 v hv)
      rw [List.filter_eq_self.2 this]

/-- **How many land in one beat**, in which what has arrived goes from `before` to `now`: as many as there are numbers from `before` up to `now`. So each number
that is drawn makes one dot, in the one beat in which it is reached, and none if less than that arrives in all. -/
theorem lands_eq (l : List ℝ) (h : l.Pairwise (· ≤ ·)) {before now : ℝ} (hn : before ≤ now) :
    (drop before l).length - (drop now (drop before l)).length = (l.filter fun u => before ≤ u ∧ u < now).length := by
  have h' : (drop before l).Pairwise (· ≤ ·) := by rw [drop_eq l h]; exact h.filter _
  rw [drop_eq _ h', drop_eq l h, List.filter_filter]
  have e : l.filter (fun u => decide (now ≤ u) && decide (before ≤ u)) = l.filter fun u => now ≤ u := by
    refine List.filter_congr fun u _ => ?_
    by_cases hu : now ≤ u
    · simp [hu, hn.trans hu]
    · simp [hu]
  rw [e]
  clear h h' e
  induction l with
  | nil => rfl
  | cons u l ih =>
    have len : (l.filter fun u => now ≤ u).length ≤ (l.filter fun u => before ≤ u).length := by
      simp only [← List.countP_eq_length_filter]
      exact List.countP_mono_left fun v _ hv => by simp at hv ⊢; exact hn.trans hv
    simp only [List.filter_cons]
    by_cases h1 : before ≤ u <;> by_cases h2 : now ≤ u
    · have : ¬u < now := not_lt.2 h2
      simp only [h1, h2, this, and_false, decide_true, decide_false, ite_true, List.length_cons, Bool.false_eq_true, ite_false]
      omega
    · have : u < now := not_le.1 h2
      simp only [h1, h2, this, and_self, decide_true, decide_false, ite_true, List.length_cons, Bool.false_eq_true, ite_false]
      omega
    · exact absurd (hn.trans h2) h1
    · simp only [h1, h2, false_and, decide_false, Bool.false_eq_true, ite_false]
      exact ih

/-- The numbers of one particle that make it land in that beat fill the length by which the chance has grown. -/
theorem lands_chance {before now : ℝ} (h0 : 0 ≤ before) (h1 : now ≤ 1) : volume {u : ℝ | u ∈ Set.Ico 0 1 ∧ before ≤ u ∧ u < now} =
    ENNReal.ofReal (now - before) := by
  have : {u : ℝ | u ∈ Set.Ico 0 1 ∧ before ≤ u ∧ u < now} = Set.Ico before now := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨⟨h0.trans h.1, h.2.trans_le h1⟩, h⟩⟩
  rw [this, volume_Ico]

/-! ### Detectors with faults -/

/-- The chance that a perfect pair with the correlation `E` answers `a` and `b`, `true` for `+`. -/
noncomputable def pair (E : ℝ) (a b : Bool) : ℝ := if a = b then (1 + E) / 4 else (1 - E) / 4

/-- What a side writes down that found `a`: with the chance `missed` it sees nothing and writes `blank`, and otherwise what it found, or with the chance `wrong`
the other answer. -/
noncomputable def written (wrong missed : ℝ) (blank a : Bool) (as : Bool) : ℝ :=
  missed * (if as = blank then 1 else 0) + (1 - missed) * (if as = a then 1 - wrong else wrong)

/-- What is written down of a pair. What the left side misses goes down as `+` and what the right one does as `-`. -/
noncomputable def heard (E wrong missed : ℝ) (as bs : Bool) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, pair E a b * written wrong missed true a as * written wrong missed false b bs

/-- `chances` of `BellRun`, in the order `++`, `+-`, `-+`, `--`, from the correlation `e` that wrong answers leave. -/
noncomputable def chances (e missed : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let (pp, pm, mp, mm) := ((1 + e) / 4, (1 - e) / 4, (1 - e) / 4, (1 + e) / 4)
  ((1 - missed) * (pp + missed * mp), pm + missed * (pp + mm) + missed ^ 2 * mp, (1 - missed) ^ 2 * mp, (1 - missed) * (mm + missed * mp))

/-- **The four chances of the lab** are those of such detectors, each with its faults by itself, once `(1 - 2 wrong)²` of the correlation is kept. -/
theorem heard_eq (E wrong missed : ℝ) : chances ((1 - 2 * wrong) ^ 2 * E) missed
    = (heard E wrong missed true true, heard E wrong missed true false, heard E wrong missed false true, heard E wrong missed false false) := by
  simp only [chances, heard, pair, written, Fintype.sum_bool, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

/-- They add up to 1, and none is negative. -/
theorem heard_whole {e missed : ℝ} (h1 : -1 ≤ e) (h2 : e ≤ 1) (h3 : 0 ≤ missed) (h4 : missed ≤ 1) : let c := chances e missed
    c.1 + c.2.1 + c.2.2.1 + c.2.2.2 = 1 ∧ 0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧ 0 ≤ c.2.2.1 ∧ 0 ≤ c.2.2.2 := by
  have a : 0 ≤ (1 + e) / 4 := by linarith
  have b : 0 ≤ (1 - e) / 4 := by linarith
  have c : 0 ≤ 1 - missed := by linarith
  simp only [chances]
  refine ⟨by ring, by positivity, by positivity, by positivity, by positivity⟩

/-- **The correlation of what is written down** is `(1 - missed)² E - missed²`, the `expected` of the lab. -/
theorem heard_correlation (e missed : ℝ) : let c := chances e missed; c.1 - c.2.1 - c.2.2.1 + c.2.2.2 = (1 - missed) ^ 2 * e - missed ^ 2 := by
  simp only [chances]; ring

/-- **No fault of the detectors gets a source past 2 that sends both answers along.** `E` are its four correlations. -/
theorem local_below_two {E₀ E₁ E₂ E₃ kept missed : ℝ} (h : Records.chsh E₀ E₁ E₂ E₃ ≤ 2) (k0 : 0 ≤ kept) (k1 : kept ≤ 1) (m0 : 0 ≤ missed) (m1 : missed ≤ 1) :
    Records.chsh ((1 - missed) ^ 2 * (kept * E₀) - missed ^ 2) ((1 - missed) ^ 2 * (kept * E₁) - missed ^ 2) ((1 - missed) ^ 2 * (kept * E₂) - missed ^ 2)
      ((1 - missed) ^ 2 * (kept * E₃) - missed ^ 2) ≤ 2 := by
  rw [Records.chsh] at h ⊢
  have e : (1 - missed) ^ 2 * (kept * E₀) - missed ^ 2 - ((1 - missed) ^ 2 * (kept * E₁) - missed ^ 2) + ((1 - missed) ^ 2 * (kept * E₂) - missed ^ 2)
      + ((1 - missed) ^ 2 * (kept * E₃) - missed ^ 2) = (1 - missed) ^ 2 * kept * (E₀ - E₁ + E₂ + E₃) - 2 * missed ^ 2 := by ring
  have a : |(1 - missed) ^ 2 * kept * (E₀ - E₁ + E₂ + E₃)| ≤ (1 - missed) ^ 2 * 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have : (1 - missed) ^ 2 * kept ≤ (1 - missed) ^ 2 := mul_le_of_le_one_right (sq_nonneg _) k1
    exact mul_le_mul this h (abs_nonneg _) (sq_nonneg _)
  have b := abs_sub ((1 - missed) ^ 2 * kept * (E₀ - E₁ + E₂ + E₃)) (2 * missed ^ 2)
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * missed ^ 2)] at b
  rw [e]
  nlinarith

/-- **How much may be missed**: at the best angles a perfect pair has `S = 2√2 (1 - missed)² + 2 missed²`, and that is above 2 just as long as more than `2/(1 +
√2)` is seen on each side. -/
theorem missed_limit {missed : ℝ} (m1 : missed < 1) :
    let E := fun a b : ℝ => (1 - missed) ^ 2 * -cos (a - b) - missed ^ 2
    let S := Records.chsh (E 0 (π / 4)) (E 0 (3 * π / 4)) (E (π / 2) (π / 4)) (E (π / 2) (3 * π / 4))
    S = 2 * √2 * (1 - missed) ^ 2 + 2 * missed ^ 2 ∧ (2 < S ↔ 2 / (1 + √2) < 1 - missed) := by
  intro E S
  have c1 : cos (0 - π / 4) = √2 / 2 := by rw [zero_sub, cos_neg, cos_pi_div_four]
  have c2 : cos (0 - 3 * π / 4) = -(√2 / 2) := by rw [zero_sub, cos_neg, show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
  have c3 : cos (π / 2 - π / 4) = √2 / 2 := by rw [show π / 2 - π / 4 = π / 4 by ring, cos_pi_div_four]
  have c4 : cos (π / 2 - 3 * π / 4) = √2 / 2 := by rw [show π / 2 - 3 * π / 4 = -(π / 4) by ring, cos_neg, cos_pi_div_four]
  have s0 : 0 < √2 := by positivity
  have hS : S = 2 * √2 * (1 - missed) ^ 2 + 2 * missed ^ 2 := by
    simp only [S, E, Records.chsh, c1, c2, c3, c4]
    rw [show (1 - missed) ^ 2 * -(√2 / 2) - missed ^ 2 - ((1 - missed) ^ 2 * - -(√2 / 2) - missed ^ 2) + ((1 - missed) ^ 2 * -(√2 / 2) - missed ^ 2)
      + ((1 - missed) ^ 2 * -(√2 / 2) - missed ^ 2) = -(2 * √2 * (1 - missed) ^ 2 + 2 * missed ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]
  refine ⟨hS, ?_⟩
  rw [hS, div_lt_iff₀ (by positivity)]
  have seen : 0 < 1 - missed := by linarith
  have key : 2 * √2 * (1 - missed) ^ 2 + 2 * missed ^ 2 - 2 = 2 * (1 - missed) * ((1 - missed) * (1 + √2) - 2) := by ring
  constructor
  · intro h
    have : 0 < 2 * (1 - missed) * ((1 - missed) * (1 + √2) - 2) := by rw [← key]; linarith
    have := (mul_pos_iff_of_pos_left (by linarith : 0 < 2 * (1 - missed))).1 this
    linarith
  · intro h
    have : 0 < 2 * (1 - missed) * ((1 - missed) * (1 + √2) - 2) := mul_pos (by linarith) (by linarith)
    linarith

/-! ### An eraser -/

/-- **What `contrast` tends to**, with `light` the brightness at the places of its sum, `wave` the cosine of the fringes there, and `light/2 · (1 ± V wave)`
what the two answers get. The mean of `±wave` over all pairs, divided by the mean of `wave²`, is `V`. -/
theorem contrast_true {ι : Type*} (s : Finset ι) (light wave : ι → ℝ) (V : ℝ) (h : ∑ i ∈ s, light i ≠ 0) (h' : ∑ i ∈ s, light i * wave i ^ 2 ≠ 0) :
    (∑ i ∈ s, (light i / 2 * (1 + V * wave i) * wave i + light i / 2 * (1 - V * wave i) * -wave i)) / (∑ i ∈ s, light i)
      / ((∑ i ∈ s, light i * wave i ^ 2) / ∑ i ∈ s, light i) = V := by
  have e : ∑ i ∈ s, (light i / 2 * (1 + V * wave i) * wave i + light i / 2 * (1 - V * wave i) * -wave i) = V * ∑ i ∈ s, light i * wave i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]; field_simp

/-- **The light is nowhere brighter than in the middle.** So `peak`, by which `fire` keeps or drops a place, is no less than any brightness. -/
theorem brightest {width wavelength distance : ℝ} (hw : 0 < width) (hl : 0 < wavelength) (hd : 0 < distance) (x : ℝ) :
    Records.total width wavelength distance x ≤ Records.total width wavelength distance 0 := by
  have hs : 0 < width / (wavelength * distance) := by positivity
  simp only [Records.total, mul_zero, sinc_zero, one_pow, mul_one]
  refine mul_le_of_le_one_right hs.le ?_
  exact (sq_le_one_iff_abs_le_one _).2 (abs_sinc_le_one _)

/-! ### A wall and the two beams of a ghost image -/

/-- `left(e)` in `shares`: how much of the cell round `x` lies left of the face `e`. -/
noncomputable def left (x dx e : ℝ) : ℝ := min (max ((e - x) / dx + 0.5) 0) 1

/-- It is the length of the cell's part on the left, as a share of the cell. -/
theorem left_eq {x dx e : ℝ} (hd : 0 < dx) : left x dx e = (min (max e (x - dx / 2)) (x + dx / 2) - (x - dx / 2)) / dx := by
  rw [left]
  rcases le_total e (x - dx / 2) with h | h
  · have a : (e - x) / dx + 0.5 ≤ 0 := by
      have : (e - x) / dx ≤ -(1 / 2) := by rw [div_le_iff₀ hd]; linarith
      norm_num; linarith
    rw [max_eq_right a, max_eq_right h, min_eq_left zero_le_one, min_eq_left (by linarith), sub_self, zero_div]
  · have a : 0 ≤ (e - x) / dx + 0.5 := by
      have : -(1 / 2) ≤ (e - x) / dx := by rw [le_div_iff₀ hd]; linarith
      norm_num; linarith
    rw [max_eq_left a, max_eq_left h]
    rcases le_total e (x + dx / 2) with h2 | h2
    · have b : (e - x) / dx + 0.5 ≤ 1 := by
        have : (e - x) / dx ≤ 1 / 2 := by rw [div_le_iff₀ hd]; linarith
        norm_num; linarith
      rw [min_eq_left b, min_eq_left h2]; field_simp; ring
    · have b : 1 ≤ (e - x) / dx + 0.5 := by
        have : 1 / 2 ≤ (e - x) / dx := by rw [le_div_iff₀ hd]; linarith
        norm_num; linarith
      rw [min_eq_right b, min_eq_right h2]; field_simp; ring

/-- **Before, inside and beyond add up to all**, with `p i` the chance in the column at `x i` and the obstacle from `a` to `b`. -/
theorem shares_whole {ι : Type*} (s : Finset ι) (p x : ι → ℝ) (dx a b : ℝ) :
    ∑ i ∈ s, p i * left (x i) dx a + ∑ i ∈ s, p i * (left (x i) dx b - left (x i) dx a) + ∑ i ∈ s, p i * (1 - left (x i) dx b) = ∑ i ∈ s, p i := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

/-- No part of a cell is negative. -/
theorem share_inside {x dx a b : ℝ} (hd : 0 < dx) (hab : a ≤ b) : 0 ≤ left x dx a ∧ 0 ≤ left x dx b - left x dx a ∧ 0 ≤ 1 - left x dx b := by
  refine ⟨le_min (le_max_right _ _) zero_le_one, sub_nonneg.2 ?_, sub_nonneg.2 (min_le_right _ _)⟩
  have : (a - x) / dx ≤ (b - x) / dx := by gcongr
  exact min_le_min_right _ (max_le_max_right _ (by linarith))

/-- **The spread of a ghost pair**: with `size = √v`, `slope = cov/v` and `blur = √(v - cov²/v)` the second place, `slope · size · X + blur · Y` for two
standard normal numbers, has the variance `v` too, and its mean product with the first one, `size · X`, is `cov`. -/
theorem pair_spread {v cov : ℝ} (hv : 0 < v) (hc : cov ^ 2 ≤ v ^ 2) :
    (cov / v * √v) ^ 2 + √(v - cov * cov / v) ^ 2 = v ∧ √v * (cov / v * √v) = cov := by
  have h : 0 ≤ v - cov * cov / v := by rw [sub_nonneg, div_le_iff₀ hv]; nlinarith
  constructor
  · rw [sq_sqrt h, mul_pow, sq_sqrt hv.le]; field_simp; ring
  · rw [mul_left_comm, mul_self_sqrt hv.le]; field_simp

end QMKitChecks.Clicks
