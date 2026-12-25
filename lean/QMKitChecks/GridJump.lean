/-
The levels of `solve1d.eigen` in a potential with jumps, such as a finite well: how far the grid can move each.
-/
import QMKitChecks.Sturm

/-!
# What the grid does to a level where the potential jumps

`GridError.lean` needs a largest `V''`. A finite well has none, because its walls are jumps. Here `V` is a potential of that kind plus any finite
number of jumps, each of a height `J` at a place `s`. The grid only knows `V` at its points, so it cannot tell where between two of them the jump is.

* `grid_error_jumps` : the level `i` of the grid is as close to that of the state with `i` zeros as `grid_error` says, but for
  `|J| · miss (k h) δ` more for each jump, on either side. `k` is the largest wave number of the state, `k² = (E - v) / c`, and `δ` says by how much
  of a cell the jump is off the middle between two points (`off`).
* `miss κ δ` is the smaller of `κ / 2` and `|δ| κ + κ^(3/2)`. So a jump costs a share of `h` at most. Where it is half way between two points it costs
  `h^(3/2)` at most, and simulations show `h²`.
* A jump right at a point of the grid counts as half way if `V` has the mean of both sides there: `off` is then `θ - 1/2`, with `θ` the share of the
  jump that the value at the point holds.
* `grid_levels` : all of it for the levels of a stepwise potential, whose states exist by `exists_state`.
-/

namespace QMKitChecks.GridError

open Matrix Set MeasureTheory QMKitChecks.Levels

/-- What the particle feels of a jump at `s`. -/
noncomputable def after (s u : ℝ) : ℝ := if s ≤ u then 1 else 0

/-- What the grid is given of it at a point `x`. If the jump is right there, it is a share `θ`. -/
noncomputable def seen (s θ x : ℝ) : ℝ := if s < x then 1 else if x = s then θ else 0

/-- How far off the middle of a cell the jump is, in cells; right at a point, `θ - 1/2`. -/
noncomputable def off (h s θ : ℝ) : ℝ := if Int.fract (s / h) = 0 then θ - 1 / 2 else Int.fract (s / h) - 1 / 2

/-- What a jump of the height 1 costs, with `κ = k h`. -/
noncomputable def miss (κ δ : ℝ) : ℝ := min (κ / 2) (|δ| * κ + κ * √κ)

lemma miss_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (δ : ℝ) : 0 ≤ miss κ δ := le_min (by positivity) (by positivity)

/-- A jump is in one cell, or at a point of the grid. -/
lemma jump_place {h s : ℝ} (hh : 0 < h) {n : ℕ} (hs : s ∈ Ioo 0 ((n + 1 : ℕ) * h)) (θ : ℝ) :
    (∃ j ≤ n, ∃ σ ∈ Ioo (0 : ℝ) 1, s = (j + σ) * h ∧ off h s θ = σ - 1 / 2) ∨ ∃ j < n, s = (j + 1 : ℕ) * h ∧ off h s θ = θ - 1 / 2 := by
  have h0 : 0 < s / h := div_pos hs.1 hh
  have h1 : s / h < (n + 1 : ℕ) := by rw [div_lt_iff₀ hh]; exact hs.2
  have h2 : (⌊s / h⌋₊ : ℝ) + Int.fract (s / h) = s / h := by
    rw [natCast_floor_eq_intCast_floor h0.le]; exact Int.floor_add_fract _
  have h3 : ⌊s / h⌋₊ < n + 1 := (Nat.floor_lt h0.le).mpr h1
  have h4 : s = (⌊s / h⌋₊ + Int.fract (s / h)) * h := by rw [h2]; field_simp
  rcases (Int.fract_nonneg (s / h)).eq_or_lt with h5 | h5
  · right
    rw [← h5, add_zero] at h4
    have h6 : ⌊s / h⌋₊ ≠ 0 := fun h => by rw [h] at h4; simp at h4; exact hs.1.ne' h4
    refine ⟨⌊s / h⌋₊ - 1, by omega, ?_, by rw [off, ite_eq_left h5.symm]⟩
    rwa [show ⌊s / h⌋₊ - 1 + 1 = ⌊s / h⌋₊ by omega]
  · exact .inl ⟨⌊s / h⌋₊, by omega, _, ⟨h5, Int.fract_lt_one _⟩, h4, by rw [off, ite_eq_right h5.ne']⟩

lemma after_int (s a b : ℝ) : IntervalIntegrable (after s) volume a b := by
  have : after s = (Ici s).indicator fun _ => 1 := by ext u; simp [after, indicator_apply]
  rw [this, intervalIntegrable_iff]
  exact (integrableOn_const (by simp)).indicator measurableSet_Ici

/-! ### The levels are not too low: sums over the grid -/

section low
variable {h : ℝ} (hh : 0 < h) {n : ℕ}

lemma tail_sum (p : ℕ → ℝ) (j : ℕ) : ∀ N ≥ j + 1, ∑ k ∈ Finset.range N, (if j < k then (p k + p (k + 1)) / 2 else 0)
    = (∑ k ∈ Finset.range N, if j < k then p k else 0) - p (j + 1) / 2 + p N / 2 := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.sum_eq_zero fun k hk => ite_eq_right (by have := Finset.mem_range.mp hk; omega),
      Finset.sum_eq_zero fun k hk => ite_eq_right (by have := Finset.mem_range.mp hk; omega)]
    ring
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ite_eq_left (show j < N by omega), ite_eq_left (show j < N by omega)]; ring

include hh

/-- A jump, seen under every hat, against what the grid has of it: `j` is the point of the grid before it or at it. -/
lemma jump_sum {s : ℝ} {j : ℕ} (hj : j ≤ n) {σ : ℝ} (hσ : σ ∈ Ico (0 : ℝ) 1) (hs : s = (j + σ) * h) {p : ℕ → ℝ} (p0 : p 0 = 0) (p1 : p (n + 1) = 0) :
    ∑ k ∈ Finset.range n, p (k + 1) * ∫ u in 0..((n + 1 : ℕ) * h), after s u * hat h (k + 1) u
      = h * ((∑ k ∈ Finset.range (n + 1), if j < k then p k else 0) + ((1 - σ) ^ 2 * p j - σ ^ 2 * p (j + 1)) / 2) := by
  have hL : (0 : ℝ) ≤ (n + 1 : ℕ) * h := by positivity
  have hus : ∀ j < n + 1, uIcc ((j : ℝ) * h) ((j + 1 : ℕ) * h) ⊆ uIcc 0 ((n + 1 : ℕ) * h) := fun j hj => by
    rw [uIcc_of_le (cell_le hh j), uIcc_of_le hL]; exact cell_sub hh hj
  have ij : IntervalIntegrable (fun u => after s u * joined h (n + 1) p u) volume 0 ((n + 1 : ℕ) * h) :=
    (after_int s _ _).mul_continuousOn (joined_cont _ _ _).continuousOn
  have s0 : (j : ℝ) * h ≤ s := by rw [hs]; nlinarith [mul_nonneg hσ.1 hh.le]
  have s1 : s < (j + 1 : ℕ) * h := by rw [hs]; push_cast; nlinarith [mul_pos (sub_pos.mpr hσ.2) hh]
  rw [← integral_joined (after_int s _ _) p0 p1, ← integral_cells fun k hk => ij.mono_set (hus k hk)]
  have line : ∀ k : ℕ, ∀ a b, ∫ u in a..b, (p k * (k + 1 - u / h) + p (k + 1) * (u / h - k))
      = (p k * (k + 1) - p (k + 1) * k) * (b - a) + (p (k + 1) - p k) / h * (b ^ 2 - a ^ 2) / 2 := fun k a b => by
    rw [intervalIntegral.integral_congr (g := fun u => (p k * (k + 1) - p (k + 1) * k) + (p (k + 1) - p k) / h * u + 0 * u ^ 2) fun u _ => by ring, integral_quad]
    ring
  have cell : ∀ k ∈ Finset.range (n + 1), ∫ u in (k * h)..((k + 1 : ℕ) * h), after s u * joined h (n + 1) p u
      = h * (if j < k then (p k + p (k + 1)) / 2 else 0) + if k = j then h * ((1 - σ) ^ 2 * p j + (1 - σ ^ 2) * p (j + 1)) / 2 else 0 := by
    intro k hk
    have hk := Finset.mem_range.mp hk
    rcases lt_trichotomy k j with h1 | rfl | h1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) (cell_le hh k) fun u hu => ?_]
      · simp
      · have : ((k + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast h1
        have : u < s := hu.2.trans_le ((mul_le_mul_of_nonneg_right this hh.le).trans s0)
        simp [after, not_le.mpr this]
    · rw [ite_eq_right (by omega), ite_eq_left rfl]
      have hu1 : uIcc ((k : ℝ) * h) s ⊆ uIcc ((k : ℝ) * h) ((k + 1 : ℕ) * h) := by
        rw [uIcc_of_le s0, uIcc_of_le (cell_le hh k)]; exact Icc_subset_Icc le_rfl s1.le
      have hu2 : uIcc s ((k + 1 : ℕ) * h) ⊆ uIcc ((k : ℝ) * h) ((k + 1 : ℕ) * h) := by
        rw [uIcc_of_le s1.le, uIcc_of_le (cell_le hh k)]; exact Icc_subset_Icc s0 le_rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals ((ij.mono_set (hus k hk)).mono_set hu1) ((ij.mono_set (hus k hk)).mono_set hu2),
        intervalIntegral.integral_congr_Ioo_of_le (f := fun u => after s u * joined h (n + 1) p u) (g := fun _ => 0) s0 (fun u hu => by simp [after, not_le.mpr hu.2]),
        intervalIntegral.integral_zero, intervalIntegral.integral_congr (a := s) (f := fun u => after s u * joined h (n + 1) p u)
          (g := fun u => p k * (k + 1 - u / h) + p (k + 1) * (u / h - k)) fun u hu => ?_, line, hs]
      · push_cast; field_simp; ring
      · rw [uIcc_of_le s1.le] at hu
        simp only [after, ite_eq_left hu.1, one_mul]
        exact joined_cell hh hk p ⟨s0.trans hu.1, hu.2⟩
    · rw [ite_eq_left h1, ite_eq_right (by omega), intervalIntegral.integral_congr (g := fun u => p k * (k + 1 - u / h) + p (k + 1) * (u / h - k)) fun u hu => ?_, line]
      · push_cast; field_simp; ring
      · rw [uIcc_of_le (cell_le hh k)] at hu
        have : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
        have : s ≤ u := s1.le.trans ((mul_le_mul_of_nonneg_right this hh.le).trans hu.1)
        simp only [after, ite_eq_left this, one_mul]
        exact joined_cell hh hk p hu
  rw [Finset.sum_congr rfl cell, Finset.sum_add_distrib, ← Finset.mul_sum, tail_sum p j (n + 1) (by omega), p1, Finset.sum_ite_eq' _ j,
    ite_eq_left (Finset.mem_range.mpr (by omega))]
  ring

/-- What the grid has of the jump, where it is between two points. -/
lemma seen_between {s θ : ℝ} {j : ℕ} {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 1) (hs : s = (j + σ) * h) (k : ℕ) : seen s θ (k * h) = if j < k then 1 else 0 := by
  rcases lt_or_ge j k with h1 | h1
  · have : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast h1
    push_cast at this
    have : s < k * h := by rw [hs]; exact mul_lt_mul_of_pos_right (by linarith [hσ.2]) hh
    simp [seen, this, h1]
  · have : (k : ℝ) ≤ j := by exact_mod_cast h1
    have : (k : ℝ) * h < s := by rw [hs]; exact mul_lt_mul_of_pos_right (by linarith [hσ.1]) hh
    simp [seen, not_lt.mpr this.le, this.ne, not_lt.mpr h1]

/-- The same where it is right at one. -/
lemma seen_at {s θ : ℝ} {j : ℕ} (hs : s = j * h) (k : ℕ) : seen s θ (k * h) = (if j < k then 1 else 0) + if k = j then θ else 0 := by
  have h1 : s < k * h ↔ j < k := by rw [hs, mul_lt_mul_iff_left₀ hh]; exact Nat.cast_lt
  have h2 : (k : ℝ) * h = s ↔ k = j := by rw [hs, mul_left_inj' hh.ne']; exact Nat.cast_inj
  simp only [seen, h1, h2]
  split_ifs <;> first | omega | simp

/-- **What the grid gets wrong of a jump** is at most `h / 2` times the largest `y²`, and `h |δ|` times that if `y²` hardly changes in one cell. -/
lemma jump_low {s θ : ℝ} (hs : s ∈ Ioo 0 ((n + 1 : ℕ) * h)) (hθ : θ ∈ Icc (0 : ℝ) 1) {p : ℕ → ℝ} (p0 : p 0 = 0) (p1 : p (n + 1) = 0) (hp : ∀ k, 0 ≤ p k)
    {P R : ℝ} (hP : ∀ k ≤ n + 1, p k ≤ P) (hR : ∀ k ≤ n, |p (k + 1) - p k| ≤ R) :
    |(∑ k ∈ Finset.range n, p (k + 1) * ∫ u in 0..((n + 1 : ℕ) * h), after s u * hat h (k + 1) u) - h * ∑ k ∈ Finset.range n, seen s θ ((k + 1 : ℕ) * h) * p (k + 1)|
      ≤ h * min (P / 2) (|off h s θ| * P + R / 8) := by
  have shift : ∑ k ∈ Finset.range n, seen s θ ((k + 1 : ℕ) * h) * p (k + 1) = ∑ k ∈ Finset.range (n + 1), seen s θ ((k : ℕ) * h) * p k := by
    rw [Finset.sum_range_succ' _ n, p0, mul_zero, add_zero]
  have hP0 : 0 ≤ P := (hp 0).trans (hP 0 (by omega))
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0 (by omega))
  rcases jump_place hh hs θ with ⟨j, hj, σ, hσ, hsj, ho⟩ | ⟨j, hj, hsj, ho⟩
  · have e : ∑ k ∈ Finset.range (n + 1), seen s θ ((k : ℕ) * h) * p k = ∑ k ∈ Finset.range (n + 1), if j < k then p k else 0 :=
      Finset.sum_congr rfl fun k _ => by rw [seen_between hh hσ hsj k, ite_mul, one_mul, zero_mul]
    rw [shift, e, jump_sum hh hj ⟨hσ.1.le, hσ.2⟩ hsj p0 p1, ho,
      show ∀ X Y : ℝ, h * (X + Y) - h * X = h * Y by intros; ring, abs_mul, abs_of_pos hh]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hh.le
    · have a1 := hp j; have a2 := hp (j + 1); have a3 := hP j (by omega); have a4 := hP (j + 1) (by omega)
      have b1 : (1 - σ) ^ 2 * p j ≤ 1 * P := mul_le_mul (by nlinarith [hσ.1, hσ.2]) a3 a1 zero_le_one
      have b2 : σ ^ 2 * p (j + 1) ≤ 1 * P := mul_le_mul (by nlinarith [hσ.1, hσ.2]) a4 a2 zero_le_one
      have b3 : 0 ≤ (1 - σ) ^ 2 * p j := mul_nonneg (sq_nonneg _) a1
      have b4 : 0 ≤ σ ^ 2 * p (j + 1) := mul_nonneg (sq_nonneg _) a2
      rw [abs_le]; constructor <;> linarith
    · have a3 := hP j (by omega); have a4 := hP (j + 1) (by omega)
      have a5 := hR j hj
      -- measured from the point that is nearer
      rcases le_total σ (1 / 2) with h1 | h1
      · rw [show ((1 - σ) ^ 2 * p j - σ ^ 2 * p (j + 1)) / 2 = -((σ - 1 / 2) * p j) - σ ^ 2 / 2 * (p (j + 1) - p j) by ring]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_neg, abs_mul, abs_of_nonneg (hp j)]; exact mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          have : σ ^ 2 / 2 ≤ 1 / 8 := by nlinarith [hσ.1]
          exact (mul_le_mul this a5 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      · rw [show ((1 - σ) ^ 2 * p j - σ ^ 2 * p (j + 1)) / 2 = -((σ - 1 / 2) * p (j + 1)) - (1 - σ) ^ 2 / 2 * (p (j + 1) - p j) by ring]
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_neg, abs_mul, abs_of_nonneg (hp _)]; exact mul_le_mul_of_nonneg_left a4 (abs_nonneg _)
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          have : (1 - σ) ^ 2 / 2 ≤ 1 / 8 := by nlinarith [hσ.2]
          exact (mul_le_mul this a5 (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · have e : ∑ k ∈ Finset.range (n + 1), seen s θ ((k : ℕ) * h) * p k = (∑ k ∈ Finset.range (n + 1), if j + 1 < k then p k else 0) + θ * p (j + 1) := by
      rw [Finset.sum_congr rfl (g := fun k => (if j + 1 < k then p k else 0) + if k = j + 1 then θ * p k else 0) fun k _ => by
          rw [seen_at hh hsj k, add_mul, ite_mul, ite_mul, one_mul, zero_mul],
        Finset.sum_add_distrib, Finset.sum_ite_eq' _ (j + 1), ite_eq_left (Finset.mem_range.mpr (by omega))]
    rw [shift, e, jump_sum hh (j := j + 1) (σ := 0) (by omega) ⟨le_rfl, one_pos⟩ (by rw [hsj]; push_cast; ring) p0 p1, ho,
      show ∀ X Y : ℝ, h * (X + ((1 - 0) ^ 2 * Y - 0 ^ 2 * p (j + 1 + 1)) / 2) - h * (X + θ * Y) = h * -((θ - 1 / 2) * Y) by intros; ring,
      abs_mul, abs_of_pos hh]
    have a1 := hp (j + 1); have a3 := hP (j + 1) (by omega)
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    rw [abs_neg, abs_mul, abs_of_nonneg a1]
    have a4 : |θ - 1 / 2| * p (j + 1) ≤ |θ - 1 / 2| * P := mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
    refine le_min (a4.trans ?_) (by linarith)
    have : |θ - 1 / 2| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
    nlinarith

omit hh in
/-- A grid vector of an energy up to `c k²` is nowhere large, and changes little from one point to the next. -/
lemma vector_small {κ : ℝ} (hκ : 0 < κ) {y : ℕ → ℝ} (y0 : y 0 = 0) (y1 : y (n + 1) = 0)
    (hS : ∑ j ∈ Finset.range (n + 1), (y (j + 1) - y j) ^ 2 ≤ κ ^ 2 * ∑ j ∈ Finset.range n, y (j + 1) ^ 2) :
    (∀ k ≤ n + 1, y k ^ 2 ≤ κ * ∑ j ∈ Finset.range n, y (j + 1) ^ 2) ∧ ∀ k ≤ n, |y (k + 1) ^ 2 - y k ^ 2| ≤ 2 * (κ * √κ) * ∑ j ∈ Finset.range n, y (j + 1) ^ 2 := by
  set S := ∑ j ∈ Finset.range (n + 1), (y (j + 1) - y j) ^ 2
  set Q := ∑ j ∈ Finset.range n, y (j + 1) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have both : ∑ j ∈ Finset.range (n + 1), (y (j + 1) + y j) ^ 2 ≤ 4 * Q := by
    have h1 : ∑ j ∈ Finset.range (n + 1), (y (j + 1) + y j) ^ 2 ≤ ∑ j ∈ Finset.range (n + 1), (2 * y (j + 1) ^ 2 + 2 * y j ^ 2) :=
      Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (y (j + 1) - y j)]
    refine h1.trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_succ, y1, Finset.sum_range_succ' (fun j => 2 * y j ^ 2), y0, ← Finset.mul_sum]
    ring
  -- each step of `y²`, with a free number `τ`
  have step : ∀ τ > 0, ∀ j, |y (j + 1) ^ 2 - y j ^ 2| ≤ ((y (j + 1) - y j) ^ 2 / τ + τ * (y (j + 1) + y j) ^ 2) / 2 := fun τ hτ j => by
    rw [show y (j + 1) ^ 2 - y j ^ 2 = (y (j + 1) - y j) * (y (j + 1) + y j) by ring, abs_mul]
    set a := y (j + 1) - y j
    set b := y (j + 1) + y j
    have h1 : 0 ≤ (|a| - τ * |b|) ^ 2 / τ := by positivity
    have h2 : (|a| - τ * |b|) ^ 2 / τ = a ^ 2 / τ + τ * b ^ 2 - 2 * (|a| * |b|) := by rw [← sq_abs a, ← sq_abs b]; field_simp; ring
    linarith
  have sup : ∀ k ≤ n + 1, y k ^ 2 ≤ κ * Q := fun k hk => by
    have h1 : y k ^ 2 = ∑ j ∈ Finset.range k, (y (j + 1) ^ 2 - y j ^ 2) := by rw [Finset.sum_range_sub (fun j => y j ^ 2), y0]; ring
    have h2 : -(y k ^ 2) = ∑ j ∈ Finset.Ico k (n + 1), (y (j + 1) ^ 2 - y j ^ 2) := by rw [Finset.sum_Ico_sub (fun j => y j ^ 2) hk, y1]; ring
    have h3 : 2 * y k ^ 2 ≤ ∑ j ∈ Finset.range (n + 1), |y (j + 1) ^ 2 - y j ^ 2| := by
      rw [← Finset.sum_range_add_sum_Ico _ hk]
      have a1 := (le_abs_self _).trans (Finset.abs_sum_le_sum_abs (fun j => y (j + 1) ^ 2 - y j ^ 2) (Finset.range k))
      have a2 := (neg_le_abs _).trans (Finset.abs_sum_le_sum_abs (fun j => y (j + 1) ^ 2 - y j ^ 2) (Finset.Ico k (n + 1)))
      rw [← h1] at a1
      rw [← h2, neg_neg] at a2
      linarith
    have h4 := h3.trans (Finset.sum_le_sum fun j _ => step (κ / 2) (by positivity) j)
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at h4
    have h5 : S / (κ / 2) ≤ 2 * κ * Q := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h6 := mul_le_mul_of_nonneg_left both (show 0 ≤ κ / 2 by positivity)
    linarith
  refine ⟨sup, fun k hk => ?_⟩
  set w := √κ
  have hw : 0 < w := Real.sqrt_pos.mpr hκ
  have hw2 : w ^ 2 = κ := Real.sq_sqrt hκ.le
  refine (step (w / 2) (by positivity) k).trans ?_
  have h1 : (y (k + 1) - y k) ^ 2 ≤ κ ^ 2 * Q :=
    (Finset.single_le_sum (f := fun j => (y (j + 1) - y j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by omega : k < n + 1))).trans hS
  have h2 : (y (k + 1) + y k) ^ 2 ≤ 4 * (κ * Q) := by nlinarith [sq_nonneg (y (k + 1) - y k), sup k (by omega), sup (k + 1) (by omega)]
  have h3 : (y (k + 1) - y k) ^ 2 / (w / 2) ≤ 2 * (κ * w) * Q := by
    rw [div_le_iff₀ (by positivity)]
    calc (y (k + 1) - y k) ^ 2 ≤ κ ^ 2 * Q := h1
      _ = 2 * (κ * w) * Q * (w / 2) := by rw [← hw2]; ring
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ w / 2 by positivity)
  linarith

end low

/-! ### The levels are not too high: averages of waves -/

section high
variable {h : ℝ} (hh : 0 < h) {n : ℕ}

/-- The same for a wave: with `∫ φ'² ≤ k² ∫ φ²` it is nowhere large, and changes little within `h`. -/
lemma wave_small {L k : ℝ} (hh : 0 < h) (hL : 0 ≤ L) (hk : 0 < k) {φ g : ℝ → ℝ} (hφ : Wave L φ g) (hg : ∫ u in 0..L, g u ^ 2 ≤ k ^ 2 * ∫ u in 0..L, φ u ^ 2) :
    (∀ u ∈ Icc 0 L, φ u ^ 2 ≤ k * ∫ u in 0..L, φ u ^ 2) ∧
      ∀ u ∈ Icc 0 L, ∀ s ∈ Icc 0 L, |u - s| ≤ h → |φ u ^ 2 - φ s ^ 2| ≤ 2 * (k * √(k * h)) * ∫ u in 0..L, φ u ^ 2 := by
  set N := ∫ u in 0..L, φ u ^ 2 with hN
  have hN0 : 0 ≤ N := intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _
  have i2 : IntervalIntegrable (fun u => φ u ^ 2) volume 0 L := (hφ.cont.fun_pow 2).intervalIntegrable_of_Icc hL
  have hus : ∀ {a b}, a ∈ Icc 0 L → b ∈ Icc 0 L → a ≤ b → uIcc a b ⊆ uIcc 0 L := fun ha hb hab => by
    rw [uIcc_of_le hab, uIcc_of_le hL]; exact Icc_subset_Icc ha.1 hb.2
  -- a change of `φ²`, with a free number `t`
  have change : ∀ t > 0, ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b → |φ b ^ 2 - φ a ^ 2| ≤ ∫ u in a..b, (t * φ u ^ 2 + g u ^ 2 / t) := fun t ht a ha b hb hab => by
    have i1 : IntervalIntegrable (fun u => 2 * φ u * g u) volume 0 L := by
      have := hφ.int.mul_continuousOn (g := fun u => 2 * φ u) (by rw [uIcc_of_le hL]; exact continuousOn_const.mul hφ.cont)
      exact this.congr fun u _ => by ring
    have h1 : ∫ u in a..b, 2 * φ u * g u = φ b ^ 2 - φ a ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun u => φ u ^ 2) hab ((hφ.cont.fun_pow 2).mono (Icc_subset_Icc ha.1 hb.2))
        (fun u hu => ((hφ.slope u ⟨ha.1.trans hu.1.le, hu.2.trans_le hb.2⟩).pow 2).congr_deriv (by push_cast; ring)) (i1.mono_set (hus ha hb hab))
    rw [← h1, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall fun u _ => ?_)
      (((i2.const_mul t).add (hφ.sq.div_const t)).mono_set (hus ha hb hab))
    rw [Real.norm_eq_abs, abs_le]
    have h2 : 0 ≤ (t * φ u - g u) ^ 2 / t := by positivity
    have h3 : 0 ≤ (t * φ u + g u) ^ 2 / t := by positivity
    have h4 : (t * φ u - g u) ^ 2 / t = t * φ u ^ 2 + g u ^ 2 / t - 2 * φ u * g u := by field_simp; ring
    have h5 : (t * φ u + g u) ^ 2 / t = t * φ u ^ 2 + g u ^ 2 / t + 2 * φ u * g u := by field_simp; ring
    constructor <;> linarith
  have ii : ∀ t : ℝ, IntervalIntegrable (fun u => t * φ u ^ 2 + g u ^ 2 / t) volume 0 L := fun t => (i2.const_mul t).add (hφ.sq.div_const t)
  have sup : ∀ u ∈ Icc 0 L, φ u ^ 2 ≤ k * N := fun u hu => by
    have h1 := (le_abs_self _).trans (change k hk 0 ⟨le_rfl, hL⟩ u hu hu.1)
    have h2 := (neg_le_abs _).trans (change k hk u hu L ⟨hL, le_rfl⟩ hu.2)
    rw [hφ.left] at h1
    rw [hφ.right] at h2
    have h3 := intervalIntegral.integral_add_adjacent_intervals ((ii k).mono_set (hus ⟨le_rfl, hL⟩ hu hu.1)) ((ii k).mono_set (hus hu ⟨hL, le_rfl⟩ hu.2))
    rw [intervalIntegral.integral_add (i2.const_mul k) (hφ.sq.div_const k), intervalIntegral.integral_const_mul, intervalIntegral.integral_div] at h3
    have h4 : (∫ u in 0..L, g u ^ 2) / k ≤ k * N := by rw [div_le_iff₀ hk]; linarith
    linarith
  refine ⟨sup, ?_⟩
  -- it is enough to go to the right
  have right : ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L, a ≤ b → b - a ≤ h → |φ b ^ 2 - φ a ^ 2| ≤ 2 * (k * √(k * h)) * N := fun a ha b hb hab hle => by
    set w := √(k * h) with hw
    have hw0 : 0 < w := Real.sqrt_pos.mpr (by positivity)
    have hw2 : w ^ 2 = k * h := Real.sq_sqrt (by positivity)
    refine (change (w / h) (by positivity) a ha b hb hab).trans ?_
    have hsub := hus ha hb hab
    rw [intervalIntegral.integral_add ((i2.mono_set hsub).const_mul _) ((hφ.sq.mono_set hsub).div_const _), intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
    have h1 : ∫ u in a..b, φ u ^ 2 ≤ h * (k * N) := by
      refine (intervalIntegral.integral_mono_on hab (i2.mono_set hsub) intervalIntegrable_const fun u hu => sup u ⟨ha.1.trans hu.1, hu.2.trans hb.2⟩).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    have h2 : ∫ u in a..b, g u ^ 2 ≤ k ^ 2 * N :=
      (intervalIntegral.integral_mono_interval ha.1 hab hb.2 (Filter.Eventually.of_forall fun _ => sq_nonneg _) hφ.sq).trans hg
    have h3 : w / h * ∫ u in a..b, φ u ^ 2 ≤ w * k * N := (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp)
    have h4 : (∫ u in a..b, g u ^ 2) / (w / h) ≤ w * k * N := by
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ k ^ 2 * N := h2
        _ = k * (k * h) / h * N := by field_simp
        _ = w * k * N * (w / h) := by rw [← hw2]; ring
    linarith
  intro u hu s hs hus'
  rcases le_total u s with h1 | h1
  · rw [abs_sub_comm]; exact right u hu s hs h1 (by rw [abs_sub_comm] at hus'; exact (le_abs_self _).trans hus')
  · exact right s hs u hu h1 ((le_abs_self _).trans hus')

include hh

/-- The straight lines through what the grid has of a jump are above it before the jump and below it after, by `wl` and `wr`. -/
lemma jump_shape {s θ : ℝ} (hs : s ∈ Ioo 0 ((n + 1 : ℕ) * h)) (hθ : θ ∈ Icc (0 : ℝ) 1) : ∃ p q, ∃ α β α' β' : ℝ, 0 ≤ p ∧ p ≤ s ∧ s - p ≤ h ∧ s ≤ q ∧ q - s ≤ h ∧ q ≤ (n + 1 : ℕ) * h ∧
    (∀ u ∈ Icc p s, 0 ≤ α + β * u) ∧ (∀ u ∈ Icc s q, 0 ≤ α' + β' * u) ∧
    (∫ u in p..s, (α + β * u)) - (∫ u in s..q, (α' + β' * u)) = h * off h s θ ∧ (∫ u in p..s, (α + β * u)) + (∫ u in s..q, (α' + β' * u)) ≤ h / 2 ∧
    ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), joined h (n + 1) (fun j => seen s θ (j * h)) u
      = after s u + (if u ∈ Ico p s then α + β * u else 0) - if u ∈ Icc s q then α' + β' * u else 0 := by
  have lin : ∀ a b p q : ℝ, ∫ u in p..q, (a + b * u) = a * (q - p) + b * (q ^ 2 - p ^ 2) / 2 := fun a b p q => by
    have := integral_quad a b 0 p q; simpa using this
  have pick : ∀ {u} (_ : u ∈ Icc 0 ((n + 1 : ℕ) * h)), ∃ k < n + 1, u ∈ Icc ((k : ℝ) * h) ((k + 1 : ℕ) * h) := in_some_cell hh
  rcases jump_place hh hs θ with ⟨j, hj, σ, hσ, hsj, ho⟩ | ⟨j, hj, hsj, ho⟩
  · have s0 : (j : ℝ) * h < s := by rw [hsj]; nlinarith [mul_pos hσ.1 hh]
    have s1 : s < (j + 1 : ℕ) * h := by rw [hsj]; push_cast; nlinarith [mul_pos (sub_pos.mpr hσ.2) hh]
    refine ⟨j * h, (j + 1 : ℕ) * h, -j, 1 / h, j + 1, -1 / h, by positivity, s0.le, ?_, s1.le, ?_, (point_mem hh (by omega)).2, fun u hu => ?_, fun u hu => ?_, ?_, ?_, fun u hu => ?_⟩
    · rw [hsj]; nlinarith [hσ.2]
    · rw [hsj]; push_cast; nlinarith [hσ.1]
    · have := (in_cell hh ⟨hu.1, hu.2.trans s1.le⟩).1; rw [one_div, inv_mul_eq_div]; linarith
    · have := (in_cell hh ⟨s0.le.trans hu.1, hu.2⟩).2; rw [show (j : ℝ) + 1 + -1 / h * u = j + 1 - u / h by ring]; linarith
    · rw [lin, lin, ho, hsj]; push_cast; field_simp; ring
    · rw [lin, lin, hsj]; push_cast; field_simp; nlinarith [hσ.1, hσ.2, mul_nonneg hσ.1.le (sub_nonneg.mpr hσ.2.le)]
    · obtain ⟨k, hk, huk⟩ := pick hu
      rw [joined_cell hh hk _ huk, seen_between hh hσ hsj k, seen_between hh hσ hsj (k + 1)]
      obtain ⟨x0, x1⟩ := in_cell hh huk
      have ends : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) * h ≤ b * h := fun hab => mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh.le
      rcases lt_trichotomy k j with h1 | rfl | h1
      · have hu1 : u ≤ j * h := huk.2.trans (ends h1)
        rw [ite_eq_right (by omega), ite_eq_right (by omega), after, ite_eq_right (not_le.mpr (hu1.trans_lt s0)), ite_eq_right (fun h : u ∈ Icc s _ => absurd h.1 (not_le.mpr (hu1.trans_lt s0)))]
        split_ifs with h2
        · have : u = j * h := le_antisymm hu1 h2.1
          rw [this]; field_simp; ring
        · ring
      · rw [ite_eq_right (by omega), ite_eq_left (by omega), after]
        rcases lt_or_ge u s with h2 | h2
        · rw [ite_eq_right (not_le.mpr h2), ite_eq_left ⟨huk.1, h2⟩, ite_eq_right (fun h : u ∈ Icc s _ => absurd h.1 (not_le.mpr h2))]; ring
        · rw [ite_eq_left h2, ite_eq_right (fun h : u ∈ Ico _ s => absurd h.2 (not_lt.mpr h2)), ite_eq_left ⟨h2, huk.2⟩]; ring
      · have hu1 : ((j + 1 : ℕ) : ℝ) * h ≤ u := (ends h1).trans huk.1
        rw [ite_eq_left h1, ite_eq_left (by omega), after, ite_eq_left (s1.le.trans hu1), ite_eq_right (fun h : u ∈ Ico _ s => absurd h.2 (not_lt.mpr (s1.le.trans hu1)))]
        split_ifs with h2
        · have : u = (j + 1 : ℕ) * h := le_antisymm h2.2 hu1
          rw [this]; push_cast; field_simp; ring
        · ring
  · have e2 : ((j + 1 : ℕ) : ℝ) * h - j * h = h := by push_cast; ring
    have e3 : ((j + 1 + 1 : ℕ) : ℝ) * h - (j + 1 : ℕ) * h = h := by push_cast; ring
    refine ⟨j * h, (j + 1 + 1 : ℕ) * h, -(θ * j), θ / h, (1 - θ) * (j + 2), -(1 - θ) / h, by positivity, by rw [hsj]; exact cell_le hh j, by rw [hsj, e2],
      by rw [hsj]; exact cell_le hh (j + 1), by rw [hsj, e3], (point_mem hh (by omega)).2, fun u hu => ?_, fun u hu => ?_, ?_, ?_, fun u hu => ?_⟩
    · rw [hsj] at hu
      have := mul_nonneg hθ.1 (sub_nonneg.mpr (in_cell hh hu).1)
      rw [show -(θ * j) + θ / h * u = θ * (u / h - j) by ring]; exact this
    · rw [hsj] at hu
      have := mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr (in_cell hh hu).2)
      rw [show (1 - θ) * (j + 2) + -(1 - θ) / h * u = (1 - θ) * (((j + 1 : ℕ) : ℝ) + 1 - u / h) by push_cast; ring]; exact this
    · rw [lin, lin, ho, hsj]; push_cast; field_simp; ring
    · rw [lin, lin, hsj]; push_cast; field_simp; nlinarith
    · obtain ⟨k, hk, huk⟩ := pick hu
      rw [joined_cell hh hk _ huk, seen_at hh hsj k, seen_at hh hsj (k + 1)]
      have ends : ∀ {a b : ℕ}, a ≤ b → (a : ℝ) * h ≤ b * h := fun hab => mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh.le
      have p0 : (j : ℝ) * h < s := by rw [hsj]; push_cast; linarith
      have p1 : s < (j + 1 + 1 : ℕ) * h := by rw [hsj]; push_cast; linarith
      rcases lt_trichotomy k j with h1 | rfl | h1
      · have hu1 : u ≤ j * h := huk.2.trans (ends h1)
        rw [ite_eq_right (show ¬ j + 1 < k by omega), ite_eq_right (show ¬ k = j + 1 by omega), ite_eq_right (show ¬ j + 1 < k + 1 by omega),
          ite_eq_right (show ¬ k + 1 = j + 1 by omega), after, ite_eq_right (not_le.mpr (hu1.trans_lt p0)), ite_eq_right (fun h : u ∈ Icc s _ => absurd h.1 (not_le.mpr (hu1.trans_lt p0)))]
        split_ifs with h2
        · have : u = j * h := le_antisymm hu1 h2.1
          rw [this]; field_simp; ring
        · ring
      · rw [ite_eq_right (show ¬ k + 1 < k by omega), ite_eq_right (show ¬ k = k + 1 by omega), ite_eq_right (show ¬ k + 1 < k + 1 by omega), ite_eq_left rfl, after]
        rcases (huk.2.trans_eq hsj.symm).lt_or_eq with h2 | h2
        · rw [ite_eq_right (not_le.mpr h2), ite_eq_left ⟨huk.1, h2⟩, ite_eq_right (fun h : u ∈ Icc s _ => absurd h.1 (not_le.mpr h2))]; ring
        · rw [ite_eq_left h2.ge, ite_eq_right (fun h : u ∈ Ico _ s => absurd h.2 (not_lt.mpr h2.ge)), ite_eq_left ⟨h2.ge, h2.le.trans p1.le⟩, h2, hsj]
          push_cast; field_simp; ring
      · have hu1 : s ≤ u := hsj ▸ (ends (show j + 1 ≤ k by omega)).trans huk.1
        rw [after, ite_eq_left hu1, ite_eq_right (fun h : u ∈ Ico _ s => absurd h.2 (not_lt.mpr hu1))]
        rcases (show j + 1 ≤ k by omega).eq_or_lt with rfl | h3
        · rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left ⟨hu1, huk.2⟩]
          push_cast; ring
        · have hu2 : ((j + 1 + 1 : ℕ) : ℝ) * h ≤ u := (ends (show j + 1 + 1 ≤ k by omega)).trans huk.1
          rw [ite_eq_left h3, ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
          split_ifs with h2
          · have : u = (j + 1 + 1 : ℕ) * h := le_antisymm h2.2 hu2
            rw [this]; push_cast; field_simp; ring
          · ring

/-- **What a wave sees of the difference** is at most `h / 2` times its largest `f = φ²`, and `h |δ|` times that if `f` hardly changes within `h`. -/
lemma jump_high {s θ : ℝ} (hs : s ∈ Ioo 0 ((n + 1 : ℕ) * h)) (hθ : θ ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 ((n + 1 : ℕ) * h)))
    (hf0 : ∀ u, 0 ≤ f u) {F R : ℝ} (hF : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), f u ≤ F) (hR : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), |u - s| ≤ h → |f u - f s| ≤ R) :
    |(∫ u in 0..((n + 1 : ℕ) * h), f u * joined h (n + 1) (fun j => seen s θ (j * h)) u) - ∫ u in 0..((n + 1 : ℕ) * h), after s u * f u|
      ≤ h * min (F / 2) (|off h s θ| * F + R / 2) := by
  have hL : (0 : ℝ) ≤ (n + 1 : ℕ) * h := by positivity
  obtain ⟨p, q, α, β, α', β', p0, ps, sp, sq, qs, qL, wl, wr, dif, tot, shape⟩ := jump_shape hh hs hθ
  have hsI : s ∈ Icc 0 ((n + 1 : ℕ) * h) := Ioo_subset_Icc_self hs
  have hF0 : 0 ≤ F := (hf0 s).trans (hF s hsI)
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR s hsI (by simp [hh.le]))
  have sub1 : Icc p s ⊆ Icc 0 ((n + 1 : ℕ) * h) := Icc_subset_Icc p0 hs.2.le
  have sub2 : Icc s q ⊆ Icc 0 ((n + 1 : ℕ) * h) := Icc_subset_Icc hs.1.le qL
  have ij : IntervalIntegrable (fun u => f u * joined h (n + 1) (fun j => seen s θ (j * h)) u) volume 0 ((n + 1 : ℕ) * h) :=
    (hf.fun_mul (joined_cont _ _ _).continuousOn).intervalIntegrable_of_Icc hL
  have ia : IntervalIntegrable (fun u => after s u * f u) volume 0 ((n + 1 : ℕ) * h) := (after_int s _ _).mul_continuousOn (by rwa [uIcc_of_le hL])
  have cl : ContinuousOn (fun u => f u * (α + β * u)) (Icc p s) := (hf.mono sub1).fun_mul (by fun_prop)
  have cr : ContinuousOn (fun u => f u * (α' + β' * u)) (Icc s q) := (hf.mono sub2).fun_mul (by fun_prop)
  have key : (∫ u in 0..((n + 1 : ℕ) * h), f u * joined h (n + 1) (fun j => seen s θ (j * h)) u) - (∫ u in 0..((n + 1 : ℕ) * h), after s u * f u)
      = (∫ u in p..s, f u * (α + β * u)) - ∫ u in s..q, f u * (α' + β' * u) := by
    have hus : ∀ {a b}, 0 ≤ a → a ≤ b → b ≤ (n + 1 : ℕ) * h → uIcc a b ⊆ uIcc 0 ((n + 1 : ℕ) * h) := fun ha hab hb => by
      rw [uIcc_of_le hab, uIcc_of_le hL]; exact Icc_subset_Icc ha hb
    rw [← intervalIntegral.integral_sub ij ia]
    have id := ij.sub ia
    rw [← intervalIntegral.integral_add_adjacent_intervals (id.mono_set (hus le_rfl p0 (ps.trans hs.2.le))) (id.mono_set (hus p0 (ps.trans hs.2.le) le_rfl)),
      ← intervalIntegral.integral_add_adjacent_intervals (id.mono_set (hus p0 ps hs.2.le)) (id.mono_set (hus hs.1.le hs.2.le le_rfl)),
      ← intervalIntegral.integral_add_adjacent_intervals (id.mono_set (hus hs.1.le sq qL)) (id.mono_set (hus (hs.1.le.trans sq) qL le_rfl)),
      intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) p0 fun u hu => ?_,
      intervalIntegral.integral_congr_Ioo_of_le (a := p) (g := fun u => f u * (α + β * u)) ps fun u hu => ?_,
      intervalIntegral.integral_congr_Ioo_of_le (a := s) (g := fun u => -(f u * (α' + β' * u))) sq fun u hu => ?_,
      intervalIntegral.integral_congr_Ioo_of_le (a := q) (g := fun _ => 0) qL fun u hu => ?_, intervalIntegral.integral_zero, intervalIntegral.integral_neg,
      intervalIntegral.integral_zero]
    · ring
    · have hu' : u ∈ Icc 0 ((n + 1 : ℕ) * h) := ⟨((hs.1.le.trans sq).trans hu.1.le), hu.2.le⟩
      simp only [shape u hu']
      rw [ite_eq_right (fun h : u ∈ Ico _ s => absurd h.2 (not_lt.mpr (sq.trans hu.1.le))), ite_eq_right (fun h => absurd h.2 (not_le.mpr hu.1))]; ring
    · simp only [shape u (sub2 (Ioo_subset_Icc_self hu))]
      rw [ite_eq_right (fun h : u ∈ Ico _ s => absurd h.2 (not_lt.mpr hu.1.le)), ite_eq_left (Ioo_subset_Icc_self hu)]; ring
    · simp only [shape u (sub1 (Ioo_subset_Icc_self hu))]
      rw [ite_eq_left ⟨hu.1.le, hu.2⟩, ite_eq_right (fun h : u ∈ Icc s _ => absurd h.1 (not_le.mpr hu.2))]; ring
    · have hu' : u ∈ Icc 0 ((n + 1 : ℕ) * h) := ⟨hu.1.le, hu.2.le.trans (ps.trans hs.2.le)⟩
      simp only [shape u hu']
      rw [ite_eq_right (fun h : u ∈ Ico p _ => absurd h.1 (not_le.mpr hu.2)), ite_eq_right (fun h : u ∈ Icc s _ => absurd h.1 (not_le.mpr (hu.2.trans_le ps)))]; ring
  rw [key]
  -- an average with a weight that is not negative
  have side : ∀ {a b x y F₁ F₂ : ℝ}, a ≤ b → ContinuousOn (fun u => f u * (x + y * u)) (Icc a b) → (∀ u ∈ Icc a b, 0 ≤ x + y * u) → (∀ u ∈ Icc a b, F₁ ≤ f u ∧ f u ≤ F₂) →
      F₁ * (∫ u in a..b, (x + y * u)) ≤ (∫ u in a..b, f u * (x + y * u)) ∧ (∫ u in a..b, f u * (x + y * u)) ≤ F₂ * ∫ u in a..b, (x + y * u) := fun {a b x y F₁ F₂} hab hc hw hf' => by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact ⟨intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _) (hc.intervalIntegrable_of_Icc hab) fun u hu =>
        mul_le_mul_of_nonneg_right (hf' u hu).1 (hw u hu),
      intervalIntegral.integral_mono_on hab (hc.intervalIntegrable_of_Icc hab) (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu =>
        mul_le_mul_of_nonneg_right (hf' u hu).2 (hw u hu)⟩
  have hA : 0 ≤ ∫ u in p..s, (α + β * u) := intervalIntegral.integral_nonneg ps wl
  have hB : 0 ≤ ∫ u in s..q, (α' + β' * u) := intervalIntegral.integral_nonneg sq wr
  set A := ∫ u in p..s, (α + β * u)
  set B := ∫ u in s..q, (α' + β' * u)
  rw [mul_min_of_nonneg _ _ hh.le]
  refine le_min ?_ ?_
  · obtain ⟨a1, a2⟩ := side ps cl wl (F₁ := 0) (F₂ := F) fun u hu => ⟨hf0 u, hF u (sub1 hu)⟩
    obtain ⟨b1, b2⟩ := side sq cr wr (F₁ := 0) (F₂ := F) fun u hu => ⟨hf0 u, hF u (sub2 hu)⟩
    have := mul_le_mul_of_nonneg_left (show A ≤ h / 2 by linarith) hF0
    have := mul_le_mul_of_nonneg_left (show B ≤ h / 2 by linarith) hF0
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨a1, a2⟩ := side ps cl wl (F₁ := f s - R) (F₂ := f s + R) fun u hu => by
      have := abs_le.mp (hR u (sub1 hu) (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]; linarith [hu.1]))
      constructor <;> linarith
    obtain ⟨b1, b2⟩ := side sq cr wr (F₁ := f s - R) (F₂ := f s + R) fun u hu => by
      have := abs_le.mp (hR u (sub2 hu) (by rw [abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2]))
      constructor <;> linarith
    have h1 := mul_le_mul_of_nonneg_left tot hR0
    have h2 : |f s * (h * off h s θ)| ≤ h * (|off h s θ| * F) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hf0 s), abs_of_pos hh]
      have := mul_le_mul_of_nonneg_left (hF s hsI) (show 0 ≤ h * |off h s θ| by positivity)
      linarith
    rw [← dif] at h2
    have h3 := abs_le.mp h2
    rw [abs_le]; constructor <;> nlinarith

end high

/-! ### Both together -/

section levels
variable {ι : Type*} [Fintype ι]

/-- `W` with jumps of the heights `J` at the places `s`. -/
noncomputable def stepped (W : ℝ → ℝ) (J s : ι → ℝ) (u : ℝ) : ℝ := W u + ∑ i, J i * after (s i) u

/-- What the grid is given for it at a point `x`. -/
noncomputable def sampled (W : ℝ → ℝ) (J s θ : ι → ℝ) (x : ℝ) : ℝ := W x + ∑ i, J i * seen (s i) (θ i) x

lemma stepped_stepwise {L : ℝ} (hL : 0 ≤ L) {W : ℝ → ℝ} (hW : ContinuousOn W (Icc 0 L)) (J s : ι → ℝ) : Stepwise (stepped W J s) 0 L := by
  classical
  have : ∀ t : Finset ι, Stepwise (fun u => W u + ∑ i ∈ t, J i * after (s i) u) 0 L := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using Stepwise.of_cont hL hW
    | insert i t hi ih =>
      have := ih.add_step (J i) (s i)
      simp only [Finset.sum_insert hi]
      convert this using 2 with u
      simp only [after]; ring
  exact this Finset.univ

/-- **How far the grid puts a level in a potential with jumps.** `ψ` is a true state in `W` with the jumps, with the energy `E` and the zeros `z`
between the walls. The potential is nowhere below `v`, `W''` nowhere above `M`, and `E - v ≤ c k²`. Each jump of the height `J` moves the
level of the grid by at most `|J| · miss (k h) δ` more than `grid_error` allows. -/
theorem grid_error_jumps {h c E v M k : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {W ψ ψ' : ℝ → ℝ} {J s θ : ι → ℝ}
    (hψ : Standing ((n + 1 : ℕ) * h) c (stepped W J s) E ψ ψ') (z : Finset ℝ) (hz : ∀ u, u ∈ z ↔ u ∈ Ioo 0 ((n + 1 : ℕ) * h) ∧ ψ u = 0)
    (hW : ContinuousOn W (Icc 0 ((n + 1 : ℕ) * h))) (hs : ∀ i, s i ∈ Ioo 0 ((n + 1 : ℕ) * h)) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1)
    (hv : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), v ≤ stepped W J s u) (hv' : ∀ j ≤ n + 1, v ≤ sampled W J s θ ((j : ℕ) * h)) (hM0 : 0 ≤ M)
    (hM : ConcaveOn ℝ (Icc 0 ((n + 1 : ℕ) * h)) fun u => W u - M / 2 * u ^ 2) (hk : 0 < k) (hEk : E - v ≤ c * k ^ 2) (hn : z.card < n) :
    v + (E - v - (M * h ^ 2 / 12 + ∑ i, |J i| * miss (k * h) (off h (s i) (θ i)))) / (1 + (E - v) * h ^ 2 / (6 * c))
        ≤ level (grid_symm (sampled W J s θ) c h n) ⟨z.card, hn⟩ ∧
      ((E - v) * h ^ 2 / (6 * c) < 1 → level (grid_symm (sampled W J s θ) c h n) ⟨z.card, hn⟩
        ≤ v + (E - v + (M * h ^ 2 / 8 + ∑ i, |J i| * miss (k * h) (off h (s i) (θ i)))) / (1 - (E - v) * h ^ 2 / (6 * c))) := by
  set L := ((n + 1 : ℕ) : ℝ) * h with hLdef
  have hL : 0 < L := by positivity
  have hV := (stepped_stepwise hL.le hW J s).toMild
  obtain ⟨ζ, hζ⟩ := exists_zeros hL hψ.left hψ.right z hz
  have hE := floor_le hc hψ hζ hV hv
  have hκ : 0 < k * h := by positivity
  set e := ∑ i, |J i| * miss (k * h) (off h (s i) (θ i)) with he
  have he0 : 0 ≤ e := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (miss_nonneg hκ.le _)
  constructor
  · refine level_ge_of hh hc hψ hζ hE hV hv (fun j hj => hv' _ (by omega)) (fun y y0 y1 hy => ?_) hn
    replace hy := hy (by positivity)
    have hS : ∑ j ∈ Finset.range (n + 1), (y (j + 1) - y j) ^ 2 ≤ (k * h) ^ 2 * ∑ j ∈ Finset.range n, y (j + 1) ^ 2 := by
      have hQ0 : 0 ≤ ∑ j ∈ Finset.range n, y (j + 1) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h1 := hy.trans (mul_le_mul_of_nonneg_right hEk hQ0)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h1
      have h2 : c * ∑ j ∈ Finset.range (n + 1), (y (j + 1) - y j) ^ 2 ≤ c * ((k * h) ^ 2 * ∑ j ∈ Finset.range n, y (j + 1) ^ 2) := by linarith
      exact le_of_mul_le_mul_left h2 hc
    obtain ⟨hP, hR⟩ := vector_small hκ y0 y1 hS
    set Q := ∑ j ∈ Finset.range n, y (j + 1) ^ 2 with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hat_int : ∀ j ∈ Finset.range n, y (j + 1) ^ 2 * ∫ u in 0..L, stepped W J s u * hat h (j + 1) u
        = y (j + 1) ^ 2 * (∫ u in 0..L, W u * hat h (j + 1) u) + ∑ i, J i * (y (j + 1) ^ 2 * ∫ u in 0..L, after (s i) u * hat h (j + 1) u) := fun j _ => by
      have i1 : IntervalIntegrable (fun u => W u * hat h (j + 1) u) volume 0 L := (hW.fun_mul (hat_cont _ _).continuousOn).intervalIntegrable_of_Icc hL.le
      have i2 : ∀ i, IntervalIntegrable (fun u => J i * (after (s i) u * hat h (j + 1) u)) volume 0 L := fun i =>
        ((after_int (s i) _ _).mul_continuousOn (hat_cont _ _).continuousOn).const_mul _
      rw [intervalIntegral.integral_congr (g := fun u => W u * hat h (j + 1) u + ∑ i, J i * (after (s i) u * hat h (j + 1) u)) fun u _ => by
          simp only [stepped, add_mul, Finset.sum_mul, mul_assoc],
        intervalIntegral.integral_add i1 (by simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => i2 i), intervalIntegral.integral_finsetSum fun i _ => i2 i, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [intervalIntegral.integral_const_mul]; ring
    rw [Finset.sum_congr rfl hat_int, Finset.sum_add_distrib, Finset.sum_comm]
    have smooth : ∑ j ∈ Finset.range n, y (j + 1) ^ 2 * ∫ u in 0..L, W u * hat h (j + 1) u
        ≤ h * (∑ j ∈ Finset.range n, W ((j + 1 : ℕ) * h) * y (j + 1) ^ 2 + M * h ^ 2 / 12 * Q) := by
      rw [hQ, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => (mul_le_mul_of_nonneg_left (hat_potential hh hW hM (show j + 1 < n + 1 by have := Finset.mem_range.mp hj; omega))
        (sq_nonneg _)).trans_eq (by ring)
    have jumps : ∀ i, ∑ j ∈ Finset.range n, J i * (y (j + 1) ^ 2 * ∫ u in 0..L, after (s i) u * hat h (j + 1) u)
        ≤ h * (J i * ∑ j ∈ Finset.range n, seen (s i) (θ i) ((j + 1 : ℕ) * h) * y (j + 1) ^ 2) + h * (|J i| * miss (k * h) (off h (s i) (θ i)) * Q) := fun i => by
      have h1 := jump_low hh (hs i) (hθ i) (p := fun j => y j ^ 2) (by simp [y0]) (by simp [y1]) (fun _ => sq_nonneg _) hP hR
      have h2 : min (k * h * Q / 2) (|off h (s i) (θ i)| * (k * h * Q) + 2 * (k * h * √(k * h)) * Q / 8) ≤ miss (k * h) (off h (s i) (θ i)) * Q := by
        rw [miss, min_mul_of_nonneg _ _ hQ0]
        refine min_le_min (by linarith) ?_
        have : 0 ≤ k * h * √(k * h) * Q := by positivity
        linarith
      rw [← Finset.mul_sum]
      have h3 := (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hh.le))
      have h4 := (neg_le_abs _).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hh.le))
      rcases le_total 0 (J i) with h5 | h5
      · have := mul_le_mul_of_nonneg_left h3 h5
        rw [abs_of_nonneg h5]; linarith
      · have := mul_le_mul_of_nonneg_left h4 (neg_nonneg.mpr h5)
        rw [abs_of_nonpos h5]; linarith
    have all := add_le_add smooth (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => jumps i)
    refine all.trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← he]
    have h3 : ∑ j ∈ Finset.range n, sampled W J s θ ((j + 1 : ℕ) * h) * y (j + 1) ^ 2 = ∑ j ∈ Finset.range n, W ((j + 1 : ℕ) * h) * y (j + 1) ^ 2
        + ∑ i, J i * ∑ j ∈ Finset.range n, seen (s i) (θ i) ((j + 1 : ℕ) * h) * y (j + 1) ^ 2 := by
      simp only [sampled, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h3]; ring
  · refine level_le_of hh hc hψ hζ hE hV hv hv' (by positivity) (fun φ g hφ hg => ?_) hn
    have hN0 : 0 ≤ ∫ u in 0..L, φ u ^ 2 := intervalIntegral.integral_nonneg hL.le fun _ _ => sq_nonneg _
    have hg' : ∫ u in 0..L, g u ^ 2 ≤ k ^ 2 * ∫ u in 0..L, φ u ^ 2 := by
      have := hg.trans (mul_le_mul_of_nonneg_right hEk hN0)
      rw [mul_assoc] at this
      exact le_of_mul_le_mul_left this hc
    obtain ⟨hF, hR⟩ := wave_small hh hL.le hk hφ hg'
    have c2 := hφ.cont.fun_pow 2
    have i2 := c2.intervalIntegrable_of_Icc (μ := volume) hL.le
    set N := ∫ u in 0..L, φ u ^ 2 with hN
    have split : ∫ u in 0..L, φ u ^ 2 * joined h (n + 1) (fun j => sampled W J s θ (j * h)) u
        = (∫ u in 0..L, φ u ^ 2 * joined h (n + 1) (fun j => W (j * h)) u) + ∑ i, J i * ∫ u in 0..L, φ u ^ 2 * joined h (n + 1) (fun j => seen (s i) (θ i) (j * h)) u := by
      have i3 : ∀ y : ℕ → ℝ, IntervalIntegrable (fun u => φ u ^ 2 * joined h (n + 1) y u) volume 0 L := fun y =>
        (c2.fun_mul (joined_cont _ _ _).continuousOn).intervalIntegrable_of_Icc hL.le
      rw [intervalIntegral.integral_congr (g := fun u => φ u ^ 2 * joined h (n + 1) (fun j => W (j * h)) u
          + ∑ i, J i * (φ u ^ 2 * joined h (n + 1) (fun j => seen (s i) (θ i) (j * h)) u)) fun u _ => ?_,
        intervalIntegral.integral_add (i3 _) (by simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => (i3 _).const_mul (J i)),
        intervalIntegral.integral_finsetSum fun i _ => (i3 _).const_mul (J i)]
      · simp only [intervalIntegral.integral_const_mul]
      · simp only [joined, sampled, add_mul, Finset.sum_add_distrib, mul_add, Finset.sum_mul, Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have split' : ∫ u in 0..L, stepped W J s u * φ u ^ 2 = (∫ u in 0..L, W u * φ u ^ 2) + ∑ i, J i * ∫ u in 0..L, after (s i) u * φ u ^ 2 := by
      have i4 : ∀ i, IntervalIntegrable (fun u => J i * (after (s i) u * φ u ^ 2)) volume 0 L := fun i =>
        ((after_int (s i) _ _).mul_continuousOn (by rwa [uIcc_of_le hL.le])).const_mul _
      rw [intervalIntegral.integral_congr (g := fun u => W u * φ u ^ 2 + ∑ i, J i * (after (s i) u * φ u ^ 2)) fun u _ => by
          simp only [stepped, add_mul, Finset.sum_mul, mul_assoc],
        intervalIntegral.integral_add ((hW.fun_mul c2).intervalIntegrable_of_Icc hL.le) (by simpa [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun i _ => i4 i),
        intervalIntegral.integral_finsetSum fun i _ => i4 i]
      simp only [intervalIntegral.integral_const_mul]
    have smooth : ∫ u in 0..L, φ u ^ 2 * joined h (n + 1) (fun j => W (j * h)) u ≤ (∫ u in 0..L, W u * φ u ^ 2) + M * h ^ 2 / 8 * N := by
      rw [hN, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((hW.fun_mul c2).intervalIntegrable_of_Icc hL.le) (i2.const_mul _)]
      refine intervalIntegral.integral_mono_on hL.le ((c2.fun_mul (joined_cont _ _ _).continuousOn).intervalIntegrable_of_Icc hL.le)
        (((hW.fun_mul c2).intervalIntegrable_of_Icc hL.le).add (i2.const_mul _)) fun u hu => ?_
      have := mul_le_mul_of_nonneg_left (joined_le hh hM0 hM hu) (sq_nonneg (φ u))
      linarith
    have jumps : ∀ i, J i * (∫ u in 0..L, φ u ^ 2 * joined h (n + 1) (fun j => seen (s i) (θ i) (j * h)) u)
        ≤ J i * (∫ u in 0..L, after (s i) u * φ u ^ 2) + |J i| * miss (k * h) (off h (s i) (θ i)) * N := fun i => by
      have h1 := jump_high hh (hs i) (hθ i) c2 (fun _ => sq_nonneg _) hF fun u hu hus => hR u hu (s i) (Ioo_subset_Icc_self (hs i)) hus
      have h2 : h * min (k * N / 2) (|off h (s i) (θ i)| * (k * N) + 2 * (k * √(k * h)) * N / 2) = miss (k * h) (off h (s i) (θ i)) * N := by
        rw [miss, min_mul_of_nonneg _ _ hN0, mul_min_of_nonneg _ _ hh.le]
        congr 1 <;> ring
      rw [h2] at h1
      have h3 := (le_abs_self _).trans h1
      have h4 := (neg_le_abs _).trans h1
      rcases le_total 0 (J i) with h5 | h5
      · have := mul_le_mul_of_nonneg_left h3 h5
        rw [abs_of_nonneg h5]; linarith
      · have := mul_le_mul_of_nonneg_left h4 (neg_nonneg.mpr h5)
        rw [abs_of_nonpos h5]; linarith
    have all := add_le_add smooth (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => jumps i)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← he] at all
    rw [split, split']
    linarith

omit [Fintype ι] in
/-- Every state has more energy than the lowest value of the potential. -/
lemma floor_lt {L c E v : ℝ} (hc : 0 < c) {V ψ ψ' : ℝ → ℝ} {m : ℕ} {z : ℕ → ℝ} (hψ : Standing L c V E ψ ψ') (hz : Zeros L ψ m z)
    (hV : Mild L V) (hv : ∀ u ∈ Icc 0 L, v ≤ V u) : v < E := by
  have hL := hz.pos
  refine (floor_le hc hψ hz hV hv).lt_of_ne fun h => ?_
  subst h
  have h1 := piece_energy hz hψ hc.ne' hV (Nat.zero_le m)
  have h2 := piece_pos hz hψ (Nat.zero_le m)
  have hw := piece_wave hz hψ (Nat.zero_le m)
  have i2 := (hw.cont.fun_pow 2).intervalIntegrable_of_Icc (μ := volume) hL.le
  have h4 : v * (∫ u in 0..L, piece ψ z 0 u ^ 2) ≤ ∫ u in 0..L, V u * piece ψ z 0 u ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hL.le (i2.const_mul v) (hV.mul hL.le (hw.cont.fun_pow 2)) fun u hu =>
      mul_le_mul_of_nonneg_right (hv u hu) (sq_nonneg _)
  -- then the wave is flat, and 0 at the walls
  have h5 : ∫ u in 0..L, pieceSlope ψ' z 0 u ^ 2 ≤ 0 := by
    by_contra! h; have := mul_pos hc h; linarith
  have h6 := (wave_small one_pos hL.le (show 0 < 1 / (2 * L) by positivity) hw (h5.trans (by positivity))).1
  have h7 := intervalIntegral.integral_mono_on hL.le i2 intervalIntegrable_const h6
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h7
  have h8 : L * (1 / (2 * L) * ∫ u in 0..L, piece ψ z 0 u ^ 2) = (∫ u in 0..L, piece ψ z 0 u ^ 2) / 2 := by field_simp
  linarith

/-- **Every level of the grid, jumps and all.** For each `i` below `n` there is a true state with `i` zeros, and the level `i` of the grid
is as near to its energy as `grid_error_jumps` says, with `k` the wave number of that state at the lowest place of the potential. -/
theorem grid_levels {h c v M : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {W : ℝ → ℝ} {J s θ : ι → ℝ}
    (hW : ContinuousOn W (Icc 0 ((n + 1 : ℕ) * h))) (hs : ∀ i, s i ∈ Ioo 0 ((n + 1 : ℕ) * h)) (hθ : ∀ i, θ i ∈ Icc (0 : ℝ) 1)
    (hv : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), v ≤ stepped W J s u) (hv' : ∀ j ≤ n + 1, v ≤ sampled W J s θ ((j : ℕ) * h)) (hM0 : 0 ≤ M)
    (hM : ConcaveOn ℝ (Icc 0 ((n + 1 : ℕ) * h)) fun u => W u - M / 2 * u ^ 2) (i : Fin n) :
    ∃ E ψ ψ', Standing ((n + 1 : ℕ) * h) c (stepped W J s) E ψ ψ' ∧ (∃ z : Finset ℝ, z.card = i ∧ ∀ u, u ∈ z ↔ u ∈ Ioo 0 ((n + 1 : ℕ) * h) ∧ ψ u = 0) ∧
      let a := M * h ^ 2 / 8 + ∑ i, |J i| * miss (√((E - v) / c) * h) (off h (s i) (θ i))
      E - (a + (E - v) ^ 2 * h ^ 2 / (6 * c)) ≤ level (grid_symm (sampled W J s θ) c h n) i ∧
        ((E - v) * h ^ 2 / (6 * c) < 1 →
          level (grid_symm (sampled W J s θ) c h n) i ≤ E + (a + (E - v) ^ 2 * h ^ 2 / (6 * c)) / (1 - (E - v) * h ^ 2 / (6 * c))) := by
  have hL : (0 : ℝ) < (n + 1 : ℕ) * h := by positivity
  have hst := stepped_stepwise hL.le hW J s
  obtain ⟨B, hB⟩ := hst.mild.2
  obtain ⟨E, ψ, ψ', hψ, ⟨z, hzi, hz⟩, hE, -⟩ := exists_state hL hc hst hv (fun u hu => (abs_le.mp (hB u hu)).2) i
  refine ⟨E, ψ, ψ', hψ, ⟨z, hzi, hz⟩, ?_⟩
  intro a
  have hEv : v < E := by
    obtain ⟨ζ, hζ⟩ := exists_zeros hL hψ.left hψ.right z hz
    exact floor_lt hc hψ hζ hst.toMild hv
  have hK : 0 < E - v := sub_pos.mpr hEv
  have hk : 0 < √((E - v) / c) := Real.sqrt_pos.mpr (div_pos hK hc)
  have hEk : E - v ≤ c * √((E - v) / c) ^ 2 := by rw [Real.sq_sqrt (div_pos hK hc).le]; field_simp; exact le_rfl
  have hn : z.card < n := hzi ▸ i.2
  obtain ⟨h1, h2⟩ := grid_error_jumps hh hc hψ z hz hW hs hθ hv hv' hM0 hM hk hEk hn
  have hi : (⟨z.card, hn⟩ : Fin n) = i := Fin.ext hzi
  rw [hi] at h1 h2
  set e := ∑ i, |J i| * miss (√((E - v) / c) * h) (off h (s i) (θ i)) with he
  have he0 : 0 ≤ e := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (miss_nonneg (by positivity) _)
  set κ := (E - v) * h ^ 2 / (6 * c) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have h3 : (E - v) ^ 2 * h ^ 2 / (6 * c) = κ * (E - v) := by rw [hκ]; ring
  rw [h3]
  constructor
  · refine le_trans ?_ h1
    have h4 : E - v - (a + κ * (E - v)) ≤ (E - v - (M * h ^ 2 / 12 + e)) / (1 + κ) := by
      rw [le_div_iff₀ (by linarith)]
      have a1 : 0 ≤ M * h ^ 2 := by positivity
      have a2 : 0 ≤ κ * (κ * (E - v)) := by positivity
      have a3 : 0 ≤ κ * a := mul_nonneg hκ0 (by positivity)
      have a4 : a = M * h ^ 2 / 8 + e := rfl
      nlinarith
    linarith
  · intro hfine
    refine (h2 hfine).trans_eq ?_
    have h4 : 1 - κ ≠ 0 := by linarith
    have a4 : a = M * h ^ 2 / 8 + e := rfl
    rw [a4]; field_simp; ring

end levels

end QMKitChecks.GridError
