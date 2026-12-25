/-
Walls between grid points, absorbing edges and a tube of field: `coverage`, `absorbing_mask` and `flux_tube`. And how units and conventions are translated.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Edges, units and conventions

* `ramp_integral` : the ramps in `coverage` are the area under a hat of the width of two cells.
* `cover_exact`, `cover_square` : sums against the weights `(14h₀ − h₋₁ − h₊₁)/12` give `∫_a^b` exactly for constants and straight lines, and for `x²` to within
`0.0321·dx³`, wherever the
  edges fall. Both edges have to be two points or more from the ends of the grid. `cover_inside` : the weights are 1 inside and 0 outside.
* `mask_mem`, `mask_inside` : `absorbing_mask` lies between 0 and 1 and is 1 where nothing is to be absorbed. In exact arithmetic it is 0 at the first point of the
grid (`mask_first`).
* `tube_field`, `tube_round` : `flux_tube` is the potential of a uniform field in a tube, with nothing outside, and once around any circle that holds the tube it
adds up to
  `2πħ·flux`, which is `h/q` for each unit of `flux`.
* `convert_back`, `convert_through`, `convert_product` : units go there and back, through any others, and a product is converted by its factors.
`constants_convert`, `scaled_ones`, `recoil_ones`,
  `relativistic_ones`, `atomic_ones` : the constants of a system are those of nature in its units, and what `ones` says is 1 is 1.
* `turn_back`, `turn_through` : the same for conventions, powers below 0 included. `widths_agree`, `decays_agree`, `depths_agree` : the numbers in the tables name
the same thing.
* `fourier_core`, `fourier_back`, `fourier_weight` : and for the conventions of the Fourier transform. `centred_sign` : the signs that `infinite_well` gives a
centred well.
-/

namespace QMKitChecks.Edges

open Finset

/-! ### Walls between grid points -/

/-- `ramp`: the clipped parabola of `coverage`. -/
noncomputable def ramp (u : ℝ) : ℝ := let v := max (-1) (min u 1); if v < 0 then 1 / 2 * (1 + v) ^ 2 else 1 - 1 / 2 * (1 - v) ^ 2

lemma ramp_low {u : ℝ} (h : u ≤ -1) : ramp u = 0 := by
  have : max (-1) (min u 1) = -1 := by rw [min_eq_left (by linarith), max_eq_left h]
  simp only [ramp, this]; norm_num
lemma ramp_high {u : ℝ} (h : 1 ≤ u) : ramp u = 1 := by
  have : max (-1) (min u 1) = 1 := by rw [min_eq_right h, max_eq_right (by norm_num)]
  simp only [ramp, this]; norm_num
lemma ramp_right {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : ramp u = 1 - 1 / 2 * (1 - u) ^ 2 := by
  have : max (-1) (min u 1) = u := by rw [min_eq_left h1, max_eq_right (by linarith)]
  simp only [ramp, this]; rw [ite_eq_right (by linarith)]
lemma ramp_left {u : ℝ} (h0 : -1 ≤ u) (h1 : u ≤ 0) : ramp u = 1 / 2 * (1 + u) ^ 2 := by
  have : max (-1) (min u 1) = u := by rw [min_eq_left (by linarith), max_eq_right h0]
  simp only [ramp, this]
  rcases h1.eq_or_lt with h | h
  · rw [h]; norm_num
  · rw [ite_eq_left h]

/-- What a hat of the height 1 over two cells has below `u`. -/
theorem ramp_integral {u : ℝ} (h0 : -1 ≤ u) (h1 : u ≤ 1) : ∫ v in (-1 : ℝ)..u, (1 - |v|) = ramp u := by
  have neg : ∀ w, -1 ≤ w → w ≤ 0 → ∫ v in (-1 : ℝ)..w, (1 - |v|) = 1 / 2 * (1 + w) ^ 2 := fun w hw hw' => by
    have e : ∫ v in (-1 : ℝ)..w, (1 - |v|) = ∫ v in (-1 : ℝ)..w, (1 + v) := intervalIntegral.integral_congr fun v hv => by
      rw [Set.uIcc_of_le hw] at hv; rw [abs_of_nonpos (hv.2.trans hw')]; ring
    rw [e, intervalIntegral.integral_add intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _), integral_one, integral_id]; ring
  rcases le_total u 0 with h | h
  · rw [neg u h0 h, ramp_left h0 h]
  · have e : ∫ v in (0 : ℝ)..u, (1 - |v|) = ∫ v in (0 : ℝ)..u, (1 - v) := intervalIntegral.integral_congr fun v hv => by
      rw [Set.uIcc_of_le h] at hv; rw [abs_of_nonneg hv.1]
    have hc : Continuous fun v : ℝ => 1 - |v| := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _), neg 0 (by norm_num) le_rfl, e,
      intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _), integral_one, integral_id, ramp_right h h1]
    ring

/-- One edge at `t`, in steps of the grid: what of the weight at the point `j` belongs to it. `hat(s)` of the code is `ramp(t_b − j − s) − ramp(t_a − j − s)`. -/
noncomputable def edge (t j : ℝ) : ℝ := (14 * ramp (t - j - 0) - ramp (t - j - -1) - ramp (t - j - 1)) / 12

/-- `coverage(a, b)` at the point `j` of a grid with the first point `x₀`. -/
noncomputable def cover (x₀ dx a b : ℝ) (j : ℕ) : ℝ :=
  let hat (s : ℝ) := ramp ((b - (x₀ + dx * j)) / dx - s) - ramp ((a - (x₀ + dx * j)) / dx - s)
  (14 * hat 0 - hat (-1) - hat 1) / 12

lemma cover_eq {dx : ℝ} (hx : dx ≠ 0) (x₀ a b : ℝ) (j : ℕ) : cover x₀ dx a b j = edge ((b - x₀) / dx) j - edge ((a - x₀) / dx) j := by
  have h : ∀ c, (c - (x₀ + dx * j)) / dx = (c - x₀) / dx - j := fun c => by field_simp; ring
  simp only [cover, edge, h]; ring

/-- **1 inside and 0 outside**, from two points past an edge on. -/
theorem cover_inside {t j : ℝ} : (j ≤ t - 2 → edge t j = 1) ∧ (t + 2 ≤ j → edge t j = 0) := by
  constructor <;> intro h <;> unfold edge
  · rw [ramp_high (by linarith), ramp_high (by linarith), ramp_high (by linarith)]; norm_num
  · rw [ramp_low (by linarith), ramp_low (by linarith), ramp_low (by linarith)]; norm_num

/-- A sum against one edge is that over the points before it and four more. -/
private lemma edge_sum {n N : ℕ} (hn : 1 ≤ n) (hN : n + 2 < N) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (p : ℕ → ℝ) :
    ∑ j ∈ range N, edge (n + θ) j * p j = ∑ j ∈ range (n - 1), p j + (13 - (1 - 1 / 2 * (1 - θ) ^ 2)) / 12 * p (n - 1)
      + (14 * (1 - 1 / 2 * (1 - θ) ^ 2) - 1 - 1 / 2 * θ ^ 2) / 12 * p n + (14 * (1 / 2 * θ ^ 2) - (1 - 1 / 2 * (1 - θ) ^ 2)) / 12 * p (n + 1) - 1 / 2 * θ ^ 2 / 12 * p (n + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = m + 4 + M := ⟨N - (m + 4), by omega⟩
  have hrest : ∑ j ∈ range M, edge ((m + 1 : ℕ) + θ) (m + 4 + j : ℕ) * p (m + 4 + j) = 0 := Finset.sum_eq_zero fun j _ => by
    rw [cover_inside.2 (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]), zero_mul]
  have hfirst : ∑ j ∈ range m, edge ((m + 1 : ℕ) + θ) j * p j = ∑ j ∈ range m, p j := Finset.sum_congr rfl fun j hj => by
    have : (j : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.1 hj
    rw [cover_inside.1 (by push_cast; linarith), one_mul]
  rw [Finset.sum_range_add, hrest, add_zero, show m + 4 = m + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, hfirst]
  have r1 : ramp θ = 1 - 1 / 2 * (1 - θ) ^ 2 := ramp_right h0 h1
  have r2 : ramp (θ - 1) = 1 / 2 * θ ^ 2 := by rw [ramp_left (by linarith) (by linarith)]; ring
  have e0 : edge ((m + 1 : ℕ) + θ) (m : ℕ) = (13 - (1 - 1 / 2 * (1 - θ) ^ 2)) / 12 := by
    unfold edge
    rw [show ((m + 1 : ℕ) : ℝ) + θ - (m : ℕ) - 1 = θ by push_cast; ring, r1, ramp_high (by push_cast; linarith), ramp_high (by push_cast; linarith)]; ring
  have e1 : edge ((m + 1 : ℕ) + θ) (m + 1 : ℕ) = (14 * (1 - 1 / 2 * (1 - θ) ^ 2) - 1 - 1 / 2 * θ ^ 2) / 12 := by
    unfold edge
    rw [show ((m + 1 : ℕ) : ℝ) + θ - (m + 1 : ℕ) - 0 = θ by ring, show ((m + 1 : ℕ) : ℝ) + θ - (m + 1 : ℕ) - 1 = θ - 1 by ring, r1, r2, ramp_high (by linarith)]
  have e2 : edge ((m + 1 : ℕ) + θ) (m + 1 + 1 : ℕ) = (14 * (1 / 2 * θ ^ 2) - (1 - 1 / 2 * (1 - θ) ^ 2)) / 12 := by
    unfold edge
    rw [show ((m + 1 : ℕ) : ℝ) + θ - (m + 1 + 1 : ℕ) - 0 = θ - 1 by push_cast; ring, show ((m + 1 : ℕ) : ℝ) + θ - (m + 1 + 1 : ℕ) - -1 = θ by push_cast; ring, r1,
        r2,
      ramp_low (by push_cast; linarith)]; ring
  have e3 : edge ((m + 1 : ℕ) + θ) (m + 1 + 1 + 1 : ℕ) = -(1 / 2 * θ ^ 2 / 12) := by
    unfold edge
    rw [show ((m + 1 : ℕ) : ℝ) + θ - (m + 1 + 1 + 1 : ℕ) - -1 = θ - 1 by push_cast; ring, r2, ramp_low (by push_cast; linarith),
        ramp_low (by push_cast; linarith)]; ring
  rw [e0, e1, e2, e3, Nat.add_sub_cancel, show m + 1 + 2 = m + 1 + 1 + 1 by ring]
  ring

private lemma powers (m : ℕ) : (∑ _j ∈ range m, (1 : ℝ) = m) ∧ (∑ j ∈ range m, (j : ℝ) = m * (m - 1) / 2) ∧ ∑ j ∈ range m,
    (j : ℝ) ^ 2 = m * (m - 1) * (2 * m - 1) / 6 := by
  refine ⟨by simp, ?_, ?_⟩ <;> induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- How far an edge at the share `θ` between two points leaves a sum over `x²`. -/
noncomputable def wobble (θ : ℝ) : ℝ := -(θ * (1 - θ) * (1 - 2 * θ)) / 6

/-- The sums for one edge at `t`: `t + ½`, `t²/2 − 1/24…` and `t³/3`, each but for a number that does not depend on `t`. -/
private lemma edge_powers {t : ℝ} {N : ℕ} (h1 : 1 ≤ t) (hN : t < N - 2) :
    ∑ j ∈ range N, edge t j = t + 1 / 2 ∧ ∑ j ∈ range N, edge t j * j = t ^ 2 / 2 - 1 / 12 ∧ ∑ j ∈ range N,
        edge t j * (j : ℝ) ^ 2 = t ^ 3 / 3 + wobble (Int.fract t) := by
  obtain ⟨n, θ, h0, hθ, rfl, hf⟩ : ∃ (n : ℕ) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧ t = n + θ ∧ Int.fract t = θ := by
    refine ⟨⌊t⌋₊, t - ⌊t⌋₊, sub_nonneg.2 (Nat.floor_le (by linarith)), by linarith [Nat.lt_floor_add_one t], by ring, ?_⟩
    rw [Int.fract, natCast_floor_eq_intCast_floor (by linarith : (0 : ℝ) ≤ t)]
  have hn : 1 ≤ n := by
    by_contra h; have : n = 0 := by omega
    subst this; push_cast at h1; linarith
  have hN' : n + 2 < N := by
    have : ((n + 2 : ℕ) : ℝ) < N := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨p0, p1, p2⟩ := powers (n - 1)
  have hc : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
  rw [hf]
  refine ⟨?_, ?_, ?_⟩
  · have := edge_sum hn hN' h0 hθ.le fun _ => 1
    simp only [mul_one] at this
    rw [this, p0, hc]; ring
  · rw [edge_sum hn hN' h0 hθ.le fun j => (j : ℝ), p1, hc]; push_cast; ring
  · rw [edge_sum hn hN' h0 hθ.le fun j => (j : ℝ) ^ 2, p2, hc]; unfold wobble; push_cast; ring

lemma wobble_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : |wobble θ| ≤ 0.01605 := by
  unfold wobble
  rw [abs_le]
  -- the cubic is largest at `θ = (1 ∓ 1/√3)/2`
  constructor
  · nlinarith [mul_nonneg h0 (sq_nonneg (θ - 0.2113)), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (θ - 0.2113)), sq_nonneg (θ - 0.2113)]
  · nlinarith [mul_nonneg h0 (sq_nonneg (θ - 0.7887)), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (θ - 0.7887)), sq_nonneg (θ - 0.7887)]

/-- Both edges are two points or more from the ends of the grid: `x₁ ≤ a, b < x_{N−2}`. -/
def Within (x₀ dx a b : ℝ) (N : ℕ) : Prop := x₀ + dx ≤ a ∧ a ≤ b ∧ b < x₀ + dx * (N - 2)

/-- **Exact for constants and straight lines**, wherever the edges fall between the points. -/
theorem cover_exact {x₀ dx a b : ℝ} {N : ℕ} (hx : 0 < dx) (h : Within x₀ dx a b N) (α β : ℝ) :
    ∑ j ∈ range N, cover x₀ dx a b j * (α + β * (x₀ + dx * j)) * dx = ∫ x in a..b, (α + β * x) := by
  obtain ⟨ha, hab, hb⟩ := h
  have lo : ∀ c, x₀ + dx ≤ c → 1 ≤ (c - x₀) / dx := fun c hc => by rw [le_div_iff₀ hx]; linarith
  have hi : ∀ c, c < x₀ + dx * (N - 2) → (c - x₀) / dx < N - 2 := fun c hc => by rw [div_lt_iff₀ hx]; linarith
  obtain ⟨a0, a1, -⟩ := edge_powers (lo a ha) (hi a (hab.trans_lt hb))
  obtain ⟨b0, b1, -⟩ := edge_powers (lo b (ha.trans hab)) (hi b hb)
  have e : ∀ j ∈ range N, cover x₀ dx a b j * (α + β * (x₀ + dx * j)) * dx
      = dx * (α + β * x₀) * (edge ((b - x₀) / dx) j - edge ((a - x₀) / dx) j) + β * dx ^ 2 * (edge ((b - x₀) / dx) j * j - edge ((a - x₀) / dx) j * j)
          := fun j _ => by
    rw [cover_eq hx.ne']; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, a0, a1, b0, b1,
    intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  field_simp
  ring

/-- **To third order for `x²`**: what is left is `dx³` times the difference of two numbers, one for each edge, which depend only on where between two points it
falls. -/
theorem cover_square {x₀ dx a b : ℝ} {N : ℕ} (hx : 0 < dx) (h : Within x₀ dx a b N) :
    ∑ j ∈ range N, cover x₀ dx a b j * (x₀ + dx * j) ^ 2 * dx = (∫ x in a..b, x ^ 2) + dx ^ 3 * (wobble (Int.fract ((b - x₀) / dx)) - wobble (Int.fract ((a - x₀) / dx))) ∧
      |∑ j ∈ range N, cover x₀ dx a b j * (x₀ + dx * j) ^ 2 * dx - ∫ x in a..b, x ^ 2| ≤ 0.0321 * dx ^ 3 := by
  have main : ∑ j ∈ range N, cover x₀ dx a b j * (x₀ + dx * j) ^ 2 * dx = (∫ x in a..b,
      x ^ 2) + dx ^ 3 * (wobble (Int.fract ((b - x₀) / dx)) - wobble (Int.fract ((a - x₀) / dx))) := by
    obtain ⟨ha, hab, hb⟩ := h
    have lo : ∀ c, x₀ + dx ≤ c → 1 ≤ (c - x₀) / dx := fun c hc => by rw [le_div_iff₀ hx]; linarith
    have hi : ∀ c, c < x₀ + dx * (N - 2) → (c - x₀) / dx < N - 2 := fun c hc => by rw [div_lt_iff₀ hx]; linarith
    obtain ⟨a0, a1, a2⟩ := edge_powers (lo a ha) (hi a (hab.trans_lt hb))
    obtain ⟨b0, b1, b2⟩ := edge_powers (lo b (ha.trans hab)) (hi b hb)
    have e : ∀ j ∈ range N, cover x₀ dx a b j * (x₀ + dx * j) ^ 2 * dx
        = dx * x₀ ^ 2 * (edge ((b - x₀) / dx) j - edge ((a - x₀) / dx) j) + 2 * x₀ * dx ^ 2 * (edge ((b - x₀) / dx) j * j - edge ((a - x₀) / dx) j * j)
          + dx ^ 3 * (edge ((b - x₀) / dx) j * (j : ℝ) ^ 2 - edge ((a - x₀) / dx) j * (j : ℝ) ^ 2) := fun j _ => by
      rw [cover_eq hx.ne']; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, a0, a1, a2, b0, b1, b2, integral_pow]
    generalize wobble (Int.fract ((b - x₀) / dx)) = w
    generalize wobble (Int.fract ((a - x₀) / dx)) = w'
    push_cast
    field_simp
    ring
  refine ⟨main, ?_⟩
  rw [main, add_sub_cancel_left, abs_mul, abs_of_pos (pow_pos hx 3), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos hx 3).le
  refine (abs_sub _ _).trans ?_
  have h1 := wobble_le (Int.fract_nonneg ((b - x₀) / dx)) (Int.fract_lt_one _).le
  have h2 := wobble_le (Int.fract_nonneg ((a - x₀) / dx)) (Int.fract_lt_one _).le
  linarith

/-! ### The absorbing edge -/

/-- `absorbing_mask` at `x`, on a grid from `left` to `right`. -/
noncomputable def mask (left right width x : ℝ) : ℝ :=
  Real.cos (1 / 2 * Real.pi * max 0 (min (1 - min (x - left) (right - x) / width) 1)) ^ (1 / 8 : ℝ)

/-- The mask never adds anything: it lies between 0 and 1. -/
theorem mask_mem (left right width x : ℝ) : 0 ≤ mask left right width x ∧ mask left right width x ≤ 1 := by
  set s := max 0 (min (1 - min (x - left) (right - x) / width) 1)
  have h0 : 0 ≤ s := le_max_left _ _
  have h1 : s ≤ 1 := max_le zero_le_one (min_le_right _ _)
  have hc : 0 ≤ Real.cos (1 / 2 * Real.pi * s) := Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  exact ⟨Real.rpow_nonneg hc _, Real.rpow_le_one hc (Real.cos_le_one _) (by norm_num)⟩

/-- It is 1 from `width` on, so that nothing is lost in the middle. -/
theorem mask_inside {left right width x : ℝ} (hw : 0 < width) (h1 : left + width ≤ x) (h2 : x + width ≤ right) : mask left right width x = 1 := by
  have h : 1 ≤ min (x - left) (right - x) / width := by rw [le_div_iff₀ hw, one_mul]; exact le_min (by linarith) (by linarith)
  have : max 0 (min (1 - min (x - left) (right - x) / width) 1) = 0 := max_eq_left ((min_le_left _ _).trans (by linarith))
  rw [mask, this]; simp

/-- At the first point of the grid, which lies on its edge, it is 0. In double precision the code has 0.01 there. -/
theorem mask_first {left right : ℝ} (h : left ≤ right) (width : ℝ) : mask left right width left = 0 := by
  have : min (left - left) (right - left) = 0 := by rw [sub_self]; exact min_eq_left (by linarith)
  rw [mask, this, zero_div, sub_zero, min_self, max_eq_right zero_le_one, mul_one, show 1 / 2 * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two,
      Real.zero_rpow (by norm_num)]

/-! ### A tube of field -/

/-- `flux_tube`: `w` times `(−y, x)`. -/
noncomputable def tubeWeight (ħ flux R x y : ℝ) : ℝ := ħ * flux / max (x * x + y * y) (R * R)
noncomputable def tubeX (ħ flux R x y : ℝ) : ℝ := -tubeWeight ħ flux R x y * y
noncomputable def tubeY (ħ flux R x y : ℝ) : ℝ := tubeWeight ħ flux R x y * x

/-- **The field of the tube**, `∂A_y/∂x − ∂A_x/∂y`: uniform inside, with `2πħ·flux` over the whole cross-section `πR²`, and 0 outside. -/
theorem tube_field {ħ flux R x y : ℝ} (hR : 0 < R) :
    (x ^ 2 + y ^ 2 < R ^ 2 → ∃ p q, HasDerivAt (fun s => tubeY ħ flux R s y) p x ∧ HasDerivAt (fun s => tubeX ħ flux R x s) q y
        ∧ (p - q) * (Real.pi * R ^ 2) = 2 * Real.pi * ħ * flux) ∧
      (R ^ 2 < x ^ 2 + y ^ 2 → ∃ p q, HasDerivAt (fun s => tubeY ħ flux R s y) p x ∧ HasDerivAt (fun s => tubeX ħ flux R x s) q y ∧ p - q = 0) := by
  constructor
  · intro h
    refine ⟨ħ * flux / (R * R), -(ħ * flux / (R * R)), ?_, ?_, by field_simp; ring⟩
    · have hn : ∀ᶠ s in nhds x, tubeY ħ flux R s y = ħ * flux / (R * R) * s := by
        have : ∀ᶠ s in nhds x, s * s + y * y < R * R := (Continuous.tendsto (by fun_prop : Continuous fun s : ℝ => s * s + y * y) x).eventually (gt_mem_nhds (by nlinarith))
        filter_upwards [this] with s hs
        rw [tubeY, tubeWeight, max_eq_right hs.le]
      exact (by simpa using (hasDerivAt_id x).const_mul (ħ * flux / (R * R)) : HasDerivAt (fun s => ħ * flux / (R * R) * s) _ x).congr_of_eventuallyEq hn
    · have hn : ∀ᶠ s in nhds y, tubeX ħ flux R x s = -(ħ * flux / (R * R)) * s := by
        have : ∀ᶠ s in nhds y, x * x + s * s < R * R := (Continuous.tendsto (by fun_prop : Continuous fun s : ℝ => x * x + s * s) y).eventually (gt_mem_nhds (by nlinarith))
        filter_upwards [this] with s hs
        rw [tubeX, tubeWeight, max_eq_right hs.le]
      exact (by simpa using (hasDerivAt_id y).const_mul (-(ħ * flux / (R * R))) : HasDerivAt (fun s => -(ħ * flux / (R * R)) * s) _ y).congr_of_eventuallyEq hn
  · intro h
    have h0 : 0 < x * x + y * y := by nlinarith [sq_nonneg R]
    refine ⟨ħ * flux * (y * y - x * x) / (x * x + y * y) ^ 2, ħ * flux * (y * y - x * x) / (x * x + y * y) ^ 2, ?_, ?_, sub_self _⟩
    · have hn : ∀ᶠ s in nhds x, tubeY ħ flux R s y = ħ * flux * s / (s * s + y * y) := by
        have : ∀ᶠ s in nhds x, R * R < s * s + y * y := (Continuous.tendsto (by fun_prop : Continuous fun s : ℝ => s * s + y * y) x).eventually (lt_mem_nhds (by nlinarith))
        filter_upwards [this] with s hs
        rw [tubeY, tubeWeight, max_eq_left hs.le]; ring
      have hd := ((hasDerivAt_id x).const_mul (ħ * flux)).fun_div (((hasDerivAt_id x).fun_mul (hasDerivAt_id x)).add_const (y * y)) h0.ne'
      refine (hd.congr_deriv ?_).congr_of_eventuallyEq hn
      simp only [id]; congr 1; ring
    · have hn : ∀ᶠ s in nhds y, tubeX ħ flux R x s = -(ħ * flux) * s / (x * x + s * s) := by
        have : ∀ᶠ s in nhds y, R * R < x * x + s * s := (Continuous.tendsto (by fun_prop : Continuous fun s : ℝ => x * x + s * s) y).eventually (lt_mem_nhds (by nlinarith))
        filter_upwards [this] with s hs
        rw [tubeX, tubeWeight, max_eq_left hs.le]; ring
      have hd := ((hasDerivAt_id y).const_mul (-(ħ * flux))).fun_div (((hasDerivAt_id y).fun_mul (hasDerivAt_id y)).const_add (x * x)) h0.ne'
      refine (hd.congr_deriv ?_).congr_of_eventuallyEq hn
      simp only [id]; congr 1; ring

/-- **Once around a circle** of the radius `r` about the tube, anticlockwise, the potential adds up to `2πħ·flux` if the circle holds the tube, and to the share
`r²/R²` of it if not. -/
theorem tube_round (ħ flux : ℝ) {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (tubeX ħ flux R (r * Real.cos θ) (r * Real.sin θ) * (-(r * Real.sin θ)) + tubeY ħ flux R (r * Real.cos θ)
        (r * Real.sin θ) * (r * Real.cos θ))
      = 2 * Real.pi * ħ * flux * min 1 (r ^ 2 / R ^ 2) := by
  have hsq : ∀ θ : ℝ, r * Real.cos θ * (r * Real.cos θ) + r * Real.sin θ * (r * Real.sin θ) = r * r := fun θ => by linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  have e : ∀ θ, tubeX ħ flux R (r * Real.cos θ) (r * Real.sin θ) * (-(r * Real.sin θ)) + tubeY ħ flux R (r * Real.cos θ) (r * Real.sin θ) * (r * Real.cos θ)
      = ħ * flux / max (r * r) (R * R) * (r * r) := fun θ => by
    rw [tubeX, tubeY, tubeWeight, hsq]
    linear_combination ħ * flux / max (r * r) (R * R) * hsq θ
  simp only [e]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rcases le_total r R with h | h
  · have h1 : r * r ≤ R * R := by nlinarith
    rw [max_eq_right h1, min_eq_right (by rw [div_le_one (by positivity)]; nlinarith)]; field_simp
  · have h1 : R * R ≤ r * r := by nlinarith
    rw [max_eq_left h1, min_eq_left (by rw [le_div_iff₀ (by positivity)]; nlinarith)]; field_simp

/-! ### Units -/

/-- The sizes of the units of mass, length, time and temperature in kg, m, s and K. -/
structure Scale where
  size : Fin 4 → ℝ
  pos : ∀ i, 0 < size i

/-- `_size`: the size of the unit of a quantity with these exponents. -/
noncomputable def Scale.unit (S : Scale) (p : Fin 4 → ℝ) : ℝ := ∏ i, S.size i ^ p i

lemma Scale.unit_pos (S : Scale) (p : Fin 4 → ℝ) : 0 < S.unit p := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (S.pos i) _

/-- `units.convert`. -/
noncomputable def convert (v : ℝ) (p : Fin 4 → ℝ) (S T : Scale) : ℝ := v * (S.unit p / T.unit p)

/-- **There and back** is where it was. -/
theorem convert_back (v : ℝ) (p : Fin 4 → ℝ) (S T : Scale) : convert (convert v p S T) p T S = v := by
  have h1 := (S.unit_pos p).ne'; have h2 := (T.unit_pos p).ne'
  unfold convert; field_simp

/-- By way of any third system it is the same. -/
theorem convert_through (v : ℝ) (p : Fin 4 → ℝ) (S T U : Scale) : convert (convert v p S T) p T U = convert v p S U := by
  have h1 := (S.unit_pos p).ne'; have h2 := (T.unit_pos p).ne'; have h3 := (U.unit_pos p).ne'
  unfold convert; field_simp

/-- **A product is converted by its factors**, so that a formula that holds in one system holds in all: the exponents add. -/
theorem convert_product (v w : ℝ) (p q : Fin 4 → ℝ) (S T : Scale) : convert (v * w) (fun i => p i + q i) S T = convert v p S T * convert w q S T := by
  have h : ∀ S : Scale, S.unit (fun i => p i + q i) = S.unit p * S.unit q := fun S => by
    unfold Scale.unit; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => Real.rpow_add (S.pos i) _ _
  unfold convert; rw [h, h]; ring

/-- And a power by that power, as for a wave with `length^(−½)`. -/
theorem convert_power {v : ℝ} (hv : 0 ≤ v) (r : ℝ) (p : Fin 4 → ℝ) (S T : Scale) : convert (v ^ r) (fun i => r * p i) S T = convert v p S T ^ r := by
  have h : ∀ S : Scale, S.unit (fun i => r * p i) = S.unit p ^ r := fun S => by
    unfold Scale.unit
    rw [← Real.finsetProd_rpow _ _ fun i _ => (Real.rpow_pos_of_pos (S.pos i) _).le]
    exact Finset.prod_congr rfl fun i _ => by simp only; rw [mul_comm, Real.rpow_mul (S.pos i).le]
  unfold convert; rw [h, h, Real.mul_rpow hv (div_pos (S.unit_pos p) (T.unit_pos p)).le, Real.div_rpow (S.unit_pos p).le (T.unit_pos p).le]

/-- `_system`: the constants of nature, given in SI units, in units of the sizes `kg`, `metre`, `second` and `kelvin`. -/
structure Constants where
  ħ : ℝ
  c : ℝ
  kB : ℝ
  m : ℝ

noncomputable def system (k : Constants) (kg metre second kelvin : ℝ) : Constants where
  ħ := k.ħ / (kg * metre / second * metre)
  c := k.c * second / metre
  kB := k.kB * kelvin / (kg * metre / second * metre / second)
  m := k.m / kg

def si : Scale := ⟨fun _ => 1, fun _ => one_pos⟩
def sized (kg metre second kelvin : ℝ) (h : 0 < kg ∧ 0 < metre ∧ 0 < second ∧ 0 < kelvin) : Scale :=
  ⟨![kg, metre, second, kelvin], fun i => by fin_cases i <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩

/-- **The constants that a system carries are what `convert` makes of those of nature**, with the exponents of an action, a velocity, `k_B` and a mass. -/
theorem constants_convert (k : Constants) {kg metre second kelvin : ℝ} (h : 0 < kg ∧ 0 < metre ∧ 0 < second ∧ 0 < kelvin) :
    let S := sized kg metre second kelvin h
    let at' := system k kg metre second kelvin
    convert k.ħ ![1, 2, -1, 0] si S = at'.ħ ∧ convert k.c ![0, 1, -1, 0] si S = at'.c ∧ convert k.kB ![1, 2, -2, -1] si S = at'.kB ∧ convert k.m ![1, 0, 0,
        0] si S = at'.m := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : ∀ x : ℝ, 0 < x → x ^ (2 : ℝ) = x ^ 2 ∧ x ^ (-1 : ℝ) = 1 / x ∧ x ^ (-2 : ℝ) = 1 / x ^ 2 := fun x hx =>
    ⟨by norm_cast, by rw [Real.rpow_neg_one, one_div], by rw [Real.rpow_neg hx.le, one_div]; norm_cast⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [convert, Scale.unit, si, sized, system, Fin.prod_univ_four, e _ h2, e _ h3, e _ h4] <;> field_simp

/-- `scaled`: with a particle's mass and a length as units, and the time and temperature that the code takes, `ħ`, the mass and `k_B` are 1. -/
theorem scaled_ones {k : Constants} {m length : ℝ} (hħ : 0 < k.ħ) (hB : 0 < k.kB) (hm : 0 < m) (hl : 0 < length) :
    let second := m * length / k.ħ * length
    let at' := system { k with m := m } m length second (k.ħ / second / k.kB)
    at'.ħ = 1 ∧ at'.m = 1 ∧ at'.kB = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [system] <;> field_simp

/-- `recoil`: with `2m` and `1/k` as units, `ħ` and `k_B` are 1, the mass is ½, and `ħ²k²/2m` is the unit of energy. -/
theorem recoil_ones {k : Constants} {m q : ℝ} (hħ : 0 < k.ħ) (hB : 0 < k.kB) (hm : 0 < m) (hq : 0 < q) :
    let kg := 2 * m
    let metre := 1 / q
    let second := kg * metre / k.ħ * metre
    let at' := system { k with m := m } kg metre second (k.ħ / second / k.kB)
    at'.ħ = 1 ∧ at'.m = 1 / 2 ∧ at'.kB = 1 ∧ k.ħ ^ 2 * q ^ 2 / (2 * m) / (kg * metre / second * metre / second) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> try simp only [system]
  all_goals field_simp

/-- `relativistic`: with one energy `E`, `ħ = c = k_B = 1`. -/
theorem relativistic_ones {k : Constants} {E : ℝ} (hħ : 0 < k.ħ) (hc : 0 < k.c) (hB : 0 < k.kB) (hE : 0 < E) :
    let at' := system k (E / k.c / k.c) (k.ħ * k.c / E) (k.ħ / E) (E / k.kB)
    at'.ħ = 1 ∧ at'.c = 1 ∧ at'.kB = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [system] <;> field_simp

/-- `ATOMIC`: the size of the unit of mass is `ħ²/(a₀²E_h)`. That makes `ħ` 1, and `m_e` 1 as far as `E_h = ħ²/(m_e a₀²)` holds between the values of CODATA. -/
theorem atomic_ones {k : Constants} {a₀ Eh : ℝ} (hħ : 0 < k.ħ) (ha : 0 < a₀) (hE : 0 < Eh) (hm : 0 < k.m) :
    let at' := system k (k.ħ / a₀ * k.ħ / a₀ / Eh) a₀ (k.ħ / Eh) 1
    at'.ħ = 1 ∧ (Eh = k.ħ ^ 2 / (k.m * a₀ ^ 2) → at'.m = 1) := by
  refine ⟨?_, fun h => ?_⟩ <;> simp only [system]
  · field_simp
  · rw [h]; field_simp

/-! ### Conventions -/

/-- `conventions.convert`: a value is `A·v^p` in the convention `(A, p)`, with `v` in that of the library. -/
noncomputable def turn (v : ℝ) (f t : ℝ × ℝ) : ℝ := if f.2 = 1 ∧ t.2 = 1 then v * (t.1 / f.1) else t.1 * (v / f.1) ^ (t.2 / f.2)

/-- For values above 0 the short way for two powers of 1 is the long one. -/
lemma turn_eq (v : ℝ) (f t : ℝ × ℝ) : turn v f t = t.1 * (v / f.1) ^ (t.2 / f.2) := by
  unfold turn; split_ifs with h
  · rw [h.1, h.2, div_one, Real.rpow_one]; ring
  · rfl

/-- **There and back**, for values above 0, whatever the powers. -/
theorem turn_back {v : ℝ} {f t : ℝ × ℝ} (hv : 0 < v) (hf : 0 < f.1) (ht : 0 < t.1) (hp : f.2 ≠ 0) (hq : t.2 ≠ 0) : turn (turn v f t) t f = v := by
  have h1 : 0 < v / f.1 := div_pos hv hf
  rw [turn_eq, turn_eq, mul_div_cancel_left₀ _ ht.ne', ← Real.rpow_mul h1.le, div_mul_div_comm, mul_comm t.2 f.2, div_self (mul_ne_zero hp hq), Real.rpow_one]
  field_simp

/-- And for values of any sign where both powers are 1, as for a detuning. -/
theorem turn_back_signed (v : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : turn (turn v (a, 1) (b, 1)) (b, 1) (a, 1) = v := by
  simp only [turn, and_self, ite_true]; field_simp

/-- By way of a third convention it is the same. -/
theorem turn_through {v : ℝ} {f t u : ℝ × ℝ} (hv : 0 < v) (hf : 0 < f.1) (ht : 0 < t.1) (hq : t.2 ≠ 0) : turn (turn v f t) t u = turn v f u := by
  have h1 : 0 < v / f.1 := div_pos hv hf
  rw [turn_eq, turn_eq, turn_eq, mul_div_cancel_left₀ _ ht.ne', ← Real.rpow_mul h1.le]
  congr 2; field_simp

/-- **The five widths of a Gaussian are of one curve**: `ψ = e^{−x²/4σ²}` is `e^{−x²/2a²}` for the `amplitude` `a`, `e^{−x²/w²}` for the `waist`, `e^{−cx²}` for the
`exponent`, and `|ψ|²` is a half at half the `fwhm`. -/
theorem widths_agree {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Real.exp (-x ^ 2 / (2 * turn σ (1, 1) (√2, 1) ^ 2)) = Real.exp (-x ^ 2 / (4 * σ ^ 2)) ∧ Real.exp (-x ^ 2 / turn σ (1, 1) (2,
        1) ^ 2) = Real.exp (-x ^ 2 / (4 * σ ^ 2)) ∧
      Real.exp (-(turn σ (1, 1) (1 / 4, -2) * x ^ 2)) = Real.exp (-x ^ 2 / (4 * σ ^ 2)) ∧ Real.exp (-(turn σ (1, 1) (2 * √(2 * Real.log 2),
          1) / 2) ^ 2 / (4 * σ ^ 2)) ^ 2 = 1 / 2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : √(2 * Real.log 2) ^ 2 = 2 * Real.log 2 := Real.sq_sqrt (by positivity)
  have h4 : σ ^ (-2 : ℝ) = 1 / σ ^ 2 := by rw [Real.rpow_neg hσ.le, one_div]; norm_cast
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1; simp only [turn, and_self, ite_true, div_one, mul_pow, h2]; ring
  · congr 1; simp only [turn, and_self, ite_true, div_one]; ring
  · congr 1; rw [turn_eq]; simp only [div_one, h4]; ring
  · have e : -(turn σ (1, 1) (2 * √(2 * Real.log 2), 1) / 2) ^ 2 / (4 * σ ^ 2) = -(Real.log 2 / 2) := by
      simp only [turn, and_self, ite_true, div_one]
      rw [show (σ * (2 * √(2 * Real.log 2)) / 2) ^ 2 = σ ^ 2 * √(2 * Real.log 2) ^ 2 by ring, h3]; field_simp; ring
    rw [e, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(Real.log 2 / 2) = -Real.log 2 by push_cast; ring, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- The rate of a decay by its other names: the amplitude fades at half the rate of the population, after the `lifetime` `1/e` is left, and after the `half_life` a
half. -/
theorem decays_agree {Γ : ℝ} (hΓ : 0 < Γ) (t : ℝ) :
    Real.exp (-(turn Γ (1, 1) (1 / 2, 1) * t)) ^ 2 = Real.exp (-(Γ * t)) ∧ Real.exp (-(Γ * turn Γ (1, 1) (1, -1))) = Real.exp (-1) ∧
      Real.exp (-(Γ * turn Γ (1, 1) (Real.log 2, -1))) = 1 / 2 := by
  have h : Γ ^ (-1 : ℝ) = 1 / Γ := by rw [Real.rpow_neg_one, one_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.exp_nat_mul]; congr 1; simp only [turn, and_self, ite_true]; push_cast; ring
  · congr 1; rw [turn_eq]; simp only [div_one, h]; field_simp
  · rw [turn_eq]; simp only [div_one, h]
    rw [show Γ * (Real.log 2 * (1 / Γ)) = Real.log 2 by field_simp, Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- And the depth of a lattice: `V sin²θ` swings by the `cosine` depth `V/2` about its middle. -/
theorem depths_agree (V θ : ℝ) : V * Real.sin θ ^ 2 = V / 2 - turn V (1, 1) (1 / 2, 1) * Real.cos (2 * θ) := by
  simp only [turn, and_self, ite_true]; rw [Real.cos_two_mul, Real.cos_sq']; ring

/-! ### The Fourier transform and the wells -/

section Fourier

open Complex MeasureTheory

/-- The transform of the library, and that of the convention with `factor` and `scale`. -/
noncomputable def core (ψ : ℝ → ℂ) (k : ℝ) : ℂ := (1 / √(2 * Real.pi) : ℝ) * ∫ x : ℝ, ψ x * cexp (-(I * k * x))
noncomputable def other (factor scale : ℝ) (ψ : ℝ → ℂ) (q : ℝ) : ℂ := factor * ∫ x : ℝ, ψ x * cexp (-(I * scale * q * x))

/-- **`from_core`** gives the transform of the other convention, at `q = k/scale`: `φ'(q) = factor·√2π·φ(k)`. -/
theorem fourier_core (factor : ℝ) {scale : ℝ} (hs : scale ≠ 0) (ψ : ℝ → ℂ) (k : ℝ) : other factor scale ψ (k / scale) = core ψ k * (factor * √(2 * Real.pi) : ℝ)
    := by
  have h : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h' : ((√(2 * Real.pi) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  have hs' : (scale : ℂ) ≠ 0 := by exact_mod_cast hs
  have e : ∀ x : ℝ, cexp (-(I * scale * ((k / scale : ℝ) : ℂ) * x)) = cexp (-(I * k * x)) := fun x => by congr 1; push_cast; field_simp
  simp only [other, core, e]
  push_cast
  field_simp

/-- `to_core` undoes it. -/
theorem fourier_back {factor scale : ℝ} (hf : 0 < factor) (hs : scale ≠ 0) (k : ℝ) (φ : ℂ) :
    k / scale * scale = k ∧ φ * (factor * √(2 * Real.pi) : ℝ) / (factor * √(2 * Real.pi) : ℝ) = φ := by
  have h : (0 : ℝ) < factor * √(2 * Real.pi) := by positivity
  exact ⟨div_mul_cancel₀ k hs, mul_div_cancel_right₀ φ (by exact_mod_cast h.ne')⟩

/-- **`weight`**, which is `inverse/factor` with `inverse = |scale|/2π·factor`, makes `Σ|φ'|²·weight·dq` the norm again: `dq` is `dk/|scale|`. -/
theorem fourier_weight {factor scale : ℝ} (hf : 0 < factor) (hs : scale ≠ 0) (φ : ℂ) (dk : ℝ) :
    ‖φ * (factor * √(2 * Real.pi) : ℝ)‖ ^ 2 * (|scale| / (2 * Real.pi * factor) / factor) * (dk / |scale|) = ‖φ‖ ^ 2 * dk := by
  have h1 : √(2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have h2 : |scale| ≠ 0 := abs_ne_zero.2 hs
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, mul_pow, h1]
  field_simp

end Fourier

/-- **The signs of a well that is centred**: with `−1` where `n // 2` is odd, `sin(nπ(x + w/2)/w)` is `cos(nπx/w)` for odd `n` and `+sin(nπx/w)` for even `n`. -/
theorem centred_sign (n : ℕ) {w : ℝ} (hw : w ≠ 0) (x : ℝ) :
    (if n / 2 % 2 = 1 then -1 else 1) * Real.sin (n * Real.pi * (x + w / 2) / w) = if n % 2 = 1 then Real.cos (n * Real.pi * x / w) else Real.sin (n * Real.pi * x / w) := by
  set y := n * Real.pi * x / w
  have e : n * Real.pi * (x + w / 2) / w = y + n * (Real.pi / 2) := by simp only [y]; field_simp
  obtain ⟨m, r, hr, hn⟩ : ∃ m r : ℕ, r < 4 ∧ n = 4 * m + r := ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have e2 : y + n * (Real.pi / 2) = y + r * (Real.pi / 2) + m * (2 * Real.pi) := by rw [hn]; push_cast; ring
  rw [e, e2, Real.sin_add_nat_mul_two_pi]
  clear_value y
  subst hn
  interval_cases r
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.cast_one, one_mul, one_mul, Real.sin_add_pi_div_two]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), show ((2 : ℕ) : ℝ) * (Real.pi / 2) = Real.pi by push_cast; ring, Real.sin_add_pi]; ring
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show y + ((3 : ℕ) : ℝ) * (Real.pi / 2) = y + Real.pi / 2 + Real.pi by push_cast; ring, Real.sin_add_pi,
      Real.sin_add_pi_div_two]; ring

end QMKitChecks.Edges
