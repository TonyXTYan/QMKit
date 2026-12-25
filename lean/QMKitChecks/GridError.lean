/-
The levels of `solve1d.eigen` against those of the Schrödinger equation: how far the grid can move each.
-/
import QMKitChecks.Levels
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# What the grid does to a level

`solve1d.eigen` puts a particle on the `n` points `h, 2h, …, nh` between walls at `0` and `L = (n + 1) h`, and the second difference
in place of the second derivative. `Levels.lean` shows that it finds the levels of that matrix, `grid` here. This file shows how far
they are from the energies of `-c ψ'' + V ψ = E ψ`, with `c = ħ² / 2m` and `ψ = 0` at both walls.

* `grid_error` : if `ψ` has `i` zeros between the walls, the level `i` of the grid is within about `h² ((E - v)² / 6c + M / 8)` of `E`,
  where `V` is nowhere below `v` and `V''` nowhere above `M`. `level_ge` and `level_le` are the two sides, a little sharper.
  `concave_of_bounded` turns a bound on `V''` into the form in which they ask for it.
* `more_zeros` : a state with more zeros has no less energy. So counting zeros numbers the true levels.
* `box_level`, `box_error` : in an empty box, the grid's levels exactly, and a bound from both sides on how much they are too low.
* `box_state` : the true states of the empty box, with their zeros.

Both halves of `grid_error` go by counting dimensions, and neither needs a complete set of true states.

* Not too low (`level_ge`): join the values of a grid vector by straight lines. Among `i + 1` such waves some mixture is 0 at all `i` zeros
  of `ψ`, and between two of these no wave has less energy than `ψ` (`jacobi`). The lines have the kinetic energy of the grid
  exactly, and `line_energy` compares the rest.
* Not too high (`level_le`): cut `ψ` at its zeros. The `i + 1` pieces, each with a factor of its own, all have the energy `E`. The mean of
  such a wave under a hat round each point is a grid vector, with no more kinetic energy (`mean_steps`), hardly more potential energy
  (`mean_potential`) and hardly less of a norm (`mean_norm`).

That there is a `ψ` for every number of zeros is Sturm's theorem and not proved here. A jump in `V` is not covered, because there `V''` has no bound.
-/

namespace QMKitChecks.GridError

open Matrix Set MeasureTheory QMKitChecks.Levels

section spaces
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {μ : ℝ}

/-- If the energy is at least `μ` wherever `i` numbers vanish, at most `i` levels lie below `μ`. -/
theorem below_le_of_vanish {i : ℕ} (z : (Fin n → ℝ) →ₗ[ℝ] Fin i → ℝ)
    (h : ∀ x, z x = 0 → μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x) : below hA μ ≤ i := by
  classical
  by_contra! hlt
  let L : (Fin n → ℝ) →ₗ[ℝ] ({j // ¬ hA.eigenvalues j < μ} → ℝ) × (Fin i → ℝ) :=
    ((LinearMap.funLeft ℝ ℝ (Subtype.val : {j // ¬ hA.eigenvalues j < μ} → Fin n)).comp (along hA)).prod z
  have hdim : Module.finrank ℝ (({j // ¬ hA.eigenvalues j < μ} → ℝ) × (Fin i → ℝ)) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, Fintype.card_fin, Fintype.card_fin]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun j => hA.eigenvalues j < μ)
    rw [Finset.card_univ, Fintype.card_fin] at this
    unfold below at hlt
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  rw [LinearMap.mem_ker, Prod.ext_iff] at hx
  have h1 : ∀ j, ¬ hA.eigenvalues j < μ → along hA x j = 0 := fun j hj => congrFun hx.1 ⟨j, hj⟩
  have hne : along hA x ≠ 0 := fun h0 => hx0 (along_injective hA (by rw [h0, map_zero]))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hneg : ∑ j, (hA.eigenvalues j - μ) * along hA x j ^ 2 < 0 := by
    refine Finset.sum_neg' (fun j _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hj : hA.eigenvalues j < μ
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      · simp [h1 j hj]
    · have hb : hA.eigenvalues j < μ := by
        by_contra hb
        exact hj (h1 j hb)
      exact mul_neg_of_neg_of_pos (by linarith) (pow_two_pos_of_ne_zero hj)
  rw [by_levels] at hneg
  linarith [h x hx.2]

/-- If the energy is at most `μ` in a space of `i + 1` dimensions, so is the level `i`. -/
theorem level_le_of_space {i : ℕ} (hi : i < n) (g : (Fin (i + 1) → ℝ) →ₗ[ℝ] Fin n → ℝ) (hg : ∀ a, a ≠ 0 → g a ≠ 0)
    (h : ∀ a, g a ⬝ᵥ A *ᵥ g a ≤ μ * (g a ⬝ᵥ g a)) : level hA ⟨i, hi⟩ ≤ μ := by
  classical
  by_contra! hlt
  set ν := level hA ⟨i, hi⟩ with hν
  have hb : below hA ν ≤ i := (below_le_iff hA ν ⟨i, hi⟩).mpr le_rfl
  let L : (Fin (i + 1) → ℝ) →ₗ[ℝ] ({j // hA.eigenvalues j < ν} → ℝ) :=
    ((LinearMap.funLeft ℝ ℝ (Subtype.val : {j // hA.eigenvalues j < ν} → Fin n)).comp (along hA)).comp g
  have hdim : Module.finrank ℝ ({j // hA.eigenvalues j < ν} → ℝ) < Module.finrank ℝ (Fin (i + 1) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype, Fintype.card_fin]
    unfold below at hb
    omega
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  rw [LinearMap.mem_ker] at ha
  have h1 : ∀ j, hA.eigenvalues j < ν → along hA (g a) j = 0 := fun j hj => congrFun ha ⟨j, hj⟩
  have hne : along hA (g a) ≠ 0 := fun h0 => hg a ha0 (along_injective hA (by rw [h0, map_zero]))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hpos : 0 < ∑ j, (hA.eigenvalues j - μ) * along hA (g a) j ^ 2 := by
    refine Finset.sum_pos' (fun j _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hj : hA.eigenvalues j < ν
      · simp [h1 j hj]
      · exact mul_nonneg (by linarith) (sq_nonneg _)
    · have hb : ¬ hA.eigenvalues j < ν := fun hb => hj (h1 j hb)
      exact mul_pos (by linarith) (pow_two_pos_of_ne_zero hj)
  rw [by_levels] at hpos
  linarith [h a]

end spaces

/-- The wave with its two walls: 0 at the points `0` and `n + 1`. -/
def wall {n : ℕ} (x : Fin n → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => pad x j

lemma wall_end {n : ℕ} (x : Fin n → ℝ) : wall x (n + 1) = 0 := pad_end x

lemma sum_steps (Y : ℕ → ℝ) (h0 : Y 0 = 0) (m : ℕ) : ∑ j ∈ Finset.range (m + 1), (Y (j + 1) - Y j) ^ 2
    = ∑ j ∈ Finset.range m, (2 * Y (j + 1) ^ 2 - 2 * Y (j + 1) * Y (j + 2)) + Y (m + 1) ^ 2 := by
  induction m with
  | zero => simp [h0]
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ m]; ring

/-- The matrix of `solve1d.eigen`: `V` at the points `h, 2h, …, nh`, and `t = c / h²`. -/
noncomputable def grid (V : ℝ → ℝ) (c h : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  chain (fun i => V ((i + 1 : ℕ) * h) + 2 * (c / h ^ 2)) (fun _ => -(c / h ^ 2)) n

lemma grid_symm (V : ℝ → ℝ) (c h : ℝ) (n : ℕ) : (grid U c h n).IsHermitian := chain_symm _ _ n

lemma grid_form (V : ℝ → ℝ) (c h : ℝ) {n : ℕ} (x : Fin n → ℝ) : x ⬝ᵥ grid U c h n *ᵥ x
    = c / h ^ 2 * ∑ j ∈ Finset.range (n + 1), (wall x (j + 1) - wall x j) ^ 2
      + ∑ j ∈ Finset.range n, V ((j + 1 : ℕ) * h) * wall x (j + 1) ^ 2 := by
  rw [grid, dot_chain, sum_steps _ rfl, wall_end, mul_add, Finset.mul_sum, zero_pow two_ne_zero, mul_zero, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [wall]; ring

lemma dot_wall {n : ℕ} (x : Fin n → ℝ) : x ⬝ᵥ x = ∑ j ∈ Finset.range n, wall x (j + 1) ^ 2 := dot_self x


/-! ### Hats -/

/-- 1 at the point `j h`, 0 at every other point of the grid, and straight between them. -/
noncomputable def hat (h : ℝ) (j : ℕ) (u : ℝ) : ℝ := max 0 (1 - |u / h - j|)

lemma hat_nonneg (h : ℝ) (j : ℕ) (u : ℝ) : 0 ≤ hat h j u := le_max_left _ _

@[fun_prop] lemma hat_cont (h : ℝ) (j : ℕ) : Continuous (hat h j) := by unfold hat; fun_prop

section hats
variable {h : ℝ} (hh : 0 < h)
include hh

lemma in_cell {j : ℕ} {u : ℝ} (hu : u ∈ Icc (j * h) ((j + 1 : ℕ) * h)) : (j : ℝ) ≤ u / h ∧ u / h ≤ j + 1 := by
  rw [le_div_iff₀ hh, div_le_iff₀ hh]
  push_cast at hu
  exact hu

lemma hat_left {j : ℕ} {u : ℝ} (hu : u ∈ Icc (j * h) ((j + 1 : ℕ) * h)) : hat h j u = j + 1 - u / h := by
  obtain ⟨h1, h2⟩ := in_cell hh hu
  rw [hat, abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring

lemma hat_right {j : ℕ} {u : ℝ} (hu : u ∈ Icc (j * h) ((j + 1 : ℕ) * h)) : hat h (j + 1) u = u / h - j := by
  obtain ⟨h1, h2⟩ := in_cell hh hu
  rw [hat, abs_of_nonpos (by push_cast; linarith), max_eq_right (by push_cast; linarith)]; push_cast; ring

lemma hat_far {j k : ℕ} (h1 : k ≠ j) (h2 : k ≠ j + 1) {u : ℝ} (hu : u ∈ Icc (j * h) ((j + 1 : ℕ) * h)) : hat h k u = 0 := by
  obtain ⟨h3, h4⟩ := in_cell hh hu
  rw [hat, max_eq_left]
  rcases Nat.lt_or_gt_of_ne h1 with hk | hk
  · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (j : ℝ) + 2 ≤ k := by exact_mod_cast (show j + 2 ≤ k by omega)
    rw [abs_of_nonpos (by linarith)]; linarith

/-- The points of the grid joined by straight lines. -/
noncomputable def joined (h : ℝ) (N : ℕ) (y : ℕ → ℝ) (u : ℝ) : ℝ := ∑ k ∈ Finset.range (N + 1), y k * hat h k u

omit hh in
@[fun_prop] lemma joined_cont (h : ℝ) (N : ℕ) (y : ℕ → ℝ) : Continuous (joined h N y) := by unfold joined; fun_prop

lemma joined_cell {N j : ℕ} (hj : j < N) (y : ℕ → ℝ) {u : ℝ} (hu : u ∈ Icc (j * h) ((j + 1 : ℕ) * h)) :
    joined h N y u = y j * (j + 1 - u / h) + y (j + 1) * (u / h - j) := by
  rw [joined, Finset.sum_eq_add j (j + 1) (by omega)]
  · rw [hat_left hh hu, hat_right hh hu]
  · intro k _ hk
    rw [hat_far hh hk.1 hk.2 hu, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma cell_le (j : ℕ) : (j : ℝ) * h ≤ (j + 1 : ℕ) * h := by push_cast; nlinarith

lemma cell_sub {N j : ℕ} (hj : j < N) : Icc ((j : ℝ) * h) ((j + 1 : ℕ) * h) ⊆ Icc 0 (N * h) := by
  have : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj
  exact Icc_subset_Icc (by positivity) (by gcongr)

lemma point_mem {j N : ℕ} (hj : j ≤ N) : (j : ℝ) * h ∈ Icc 0 (N * h) := by
  have : (j : ℝ) ≤ N := by exact_mod_cast hj
  exact ⟨by positivity, by gcongr⟩

/-- Every place between the walls is in some cell. -/
lemma in_some_cell {n : ℕ} {u : ℝ} (hu : u ∈ Icc 0 ((n + 1 : ℕ) * h)) : ∃ j < n + 1, u ∈ Icc ((j : ℝ) * h) ((j + 1 : ℕ) * h) := by
  have h1 : 0 ≤ u / h := div_nonneg hu.1 hh.le
  have h2 : u / h ≤ (n + 1 : ℕ) := by rw [div_le_iff₀ hh]; exact hu.2
  rcases h2.eq_or_lt with h3 | h3
  · rw [div_eq_iff hh.ne'] at h3
    exact ⟨n, by omega, by rw [h3]; exact ⟨cell_le hh n, le_rfl⟩⟩
  · refine ⟨⌊u / h⌋₊, (Nat.floor_lt h1).mpr h3, ?_, ?_⟩
    · rw [← le_div_iff₀ hh]; exact Nat.floor_le h1
    · rw [← div_le_iff₀ hh]; push_cast; exact (Nat.lt_floor_add_one _).le

lemma find_cell {N : ℕ} {u : ℝ} (hu : u ∈ Ico 0 (N * h)) : ∃ j < N, u ∈ Ico ((j : ℝ) * h) ((j + 1 : ℕ) * h) := by
  have h0 : 0 ≤ u / h := div_nonneg hu.1 hh.le
  refine ⟨⌊u / h⌋₊, ?_, ?_, ?_⟩
  · rw [Nat.floor_lt h0, div_lt_iff₀ hh]; exact hu.2
  · rw [← le_div_iff₀ hh]; exact Nat.floor_le h0
  · rw [← div_lt_iff₀ hh]; push_cast; exact Nat.lt_floor_add_one _

omit hh in
lemma integral_cells {f : ℝ → ℝ} {N : ℕ} (hf : ∀ j < N, IntervalIntegrable f volume (j * h) ((j + 1 : ℕ) * h)) :
    ∑ j ∈ Finset.range N, ∫ u in (j * h)..((j + 1 : ℕ) * h), f u = ∫ u in 0..(N * h), f u := by
  have := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) * h) (f := f) (μ := volume) (n := N) hf
  simpa using this

omit hh in
lemma integrable_cells {f : ℝ → ℝ} {N : ℕ} (hf : ∀ j < N, IntervalIntegrable f volume (j * h) ((j + 1 : ℕ) * h)) :
    IntervalIntegrable f volume 0 (N * h) := by
  have := IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k : ℝ) * h) (f := f) (μ := volume) (n := N) hf
  simpa using this

omit hh in
lemma integral_quad (a b c p q : ℝ) : ∫ u in p..q, (a + b * u + c * u ^ 2) = a * (q - p) + b * (q ^ 2 - p ^ 2) / 2 + c * (q ^ 3 - p ^ 3) / 3 := by
  have h : ∀ u ∈ uIcc p q, HasDerivAt (fun u : ℝ => a * u + b * (u ^ 2 / 2) + c * (u ^ 3 / 3)) (a + b * u + c * u ^ 2) u := by
    intro u _
    have h1 := (hasDerivAt_id' u).const_mul a
    have h2 := ((hasDerivAt_pow 2 u).div_const 2).const_mul b
    have h3 := ((hasDerivAt_pow 3 u).div_const 3).const_mul c
    exact ((h1.add h2).add h3).congr_deriv (by push_cast; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

omit hh in
lemma integral_cube (q : ℝ) : ∫ u in 0..q, u ^ 3 = q ^ 4 / 4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => u ^ 4 / 4)
    (fun u _ => ((hasDerivAt_pow 4 u).div_const 4).congr_deriv (by push_cast; ring)) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

lemma sub_int {f : ℝ → ℝ} {N : ℕ} (hf : ContinuousOn f (Icc 0 (N * h))) {j : ℕ} (hj : j < N) :
    ContinuousOn f (Icc ((j : ℝ) * h) ((j + 1 : ℕ) * h)) := hf.mono (cell_sub hh hj)

/-- An average with a hat is over two cells. -/
lemma integral_hat {f : ℝ → ℝ} {N j : ℕ} (hf : ContinuousOn f (Icc 0 (N * h))) (hj : j + 1 < N) :
    ∫ u in 0..(N * h), f u * hat h (j + 1) u = (∫ u in (j * h)..((j + 1 : ℕ) * h), f u * (u / h - j))
      + ∫ u in ((j + 1 : ℕ) * h)..((j + 1 + 1 : ℕ) * h), f u * ((j + 1 : ℕ) + 1 - u / h) := by
  have hint : ∀ k < N, IntervalIntegrable (fun u => f u * hat h (j + 1) u) volume (k * h) ((k + 1 : ℕ) * h) := fun k hk =>
    ((sub_int hh hf hk).mul (hat_cont h (j + 1)).continuousOn).intervalIntegrable_of_Icc (cell_le hh k)
  rw [← integral_cells hint, Finset.sum_eq_add j (j + 1) (by omega)]
  · congr 1
    · refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (cell_le hh j)] at hu
      simp only [hat_right hh hu]
    · refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (cell_le hh (j + 1))] at hu
      simp only [hat_left hh hu]
  · intro k _ hk
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le (cell_le hh k)] at hu
    simp only [hat_far hh (j := k) (k := j + 1) (by omega) (by omega) hu, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma hat_mass {N j : ℕ} (hj : j + 1 < N) : ∫ u in 0..(N * h), hat h (j + 1) u = h := by
  have := integral_hat hh (f := fun _ => 1) (N := N) (j := j) continuousOn_const hj
  simp only [one_mul] at this
  rw [this, intervalIntegral.integral_congr (g := fun u => (-j : ℝ) + 1 / h * u + 0 * u ^ 2) fun u _ => by ring,
    intervalIntegral.integral_congr (a := ((j + 1 : ℕ) : ℝ) * h) (g := fun u => ((j + 1 : ℕ) + 1 : ℝ) + (-1 / h) * u + 0 * u ^ 2) fun u _ => by ring,
    integral_quad, integral_quad]
  push_cast; field_simp; ring

lemma hat_mean {N j : ℕ} (hj : j + 1 < N) : ∫ u in 0..(N * h), u * hat h (j + 1) u = (j + 1) * h ^ 2 := by
  rw [integral_hat hh (f := fun u => u) continuousOn_id hj,
    intervalIntegral.integral_congr (g := fun u => 0 + (-j : ℝ) * u + 1 / h * u ^ 2) fun u _ => by ring,
    intervalIntegral.integral_congr (a := ((j + 1 : ℕ) : ℝ) * h) (g := fun u => 0 + ((j + 1 : ℕ) + 1 : ℝ) * u + (-1 / h) * u ^ 2)
      fun u _ => by ring,
    integral_quad, integral_quad]
  push_cast; field_simp; ring

/-- Only the values beside the walls count, if `y` is 0 at the walls. -/
lemma integral_joined {f : ℝ → ℝ} {n : ℕ} (hf : IntervalIntegrable f volume 0 ((n + 1 : ℕ) * h)) {y : ℕ → ℝ} (h0 : y 0 = 0) (h1 : y (n + 1) = 0) :
    ∫ u in 0..((n + 1 : ℕ) * h), f u * joined h (n + 1) y u
      = ∑ j ∈ Finset.range n, y (j + 1) * ∫ u in 0..((n + 1 : ℕ) * h), f u * hat h (j + 1) u := by
  have h2 : ∀ u, f u * joined h (n + 1) y u = ∑ j ∈ Finset.range n, y (j + 1) * (f u * hat h (j + 1) u) := by
    intro u
    rw [joined, Finset.sum_range_succ, h1, zero_mul, add_zero, Finset.sum_range_succ', h0, zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [h2]
  rw [intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
  · intro j _
    exact (hf.mul_continuousOn (hat_cont h (j + 1)).continuousOn).const_mul _

/-! ### A potential that is not too hollow -/

/-- The mean of `V` under a hat is at most `V` at its middle plus `M h² / 12`, if `V'' ≤ M`. -/
lemma hat_potential {V : ℝ → ℝ} {M : ℝ} {N j : ℕ} (hV : ContinuousOn V (Icc 0 (N * h)))
    (hM : ConcaveOn ℝ (Icc 0 (N * h)) fun u => V u - M / 2 * u ^ 2) (hj : j + 1 < N) :
    ∫ u in 0..(N * h), V u * hat h (j + 1) u ≤ h * (V ((j + 1 : ℕ) * h) + M * h ^ 2 / 12) := by
  set p : ℝ := (j + 1 : ℕ) * h with hp
  have e1 : ((j : ℕ) : ℝ) * h = p - h := by rw [hp]; push_cast; ring
  have e2 : ((j + 1 + 1 : ℕ) : ℝ) * h = p + h := by rw [hp]; push_cast; ring
  have hs1 := cell_sub hh (show j < N by omega)
  have hs2 := cell_sub hh hj
  rw [← hp, e1] at hs1
  rw [← hp, e2] at hs2
  have c1 : ContinuousOn (fun s => V (p - s)) (Icc 0 h) := hV.comp (by fun_prop) fun s hs => hs1 ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have c2 : ContinuousOn (fun s => V (p + s)) (Icc 0 h) := hV.comp (by fun_prop) fun s hs => hs2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have i1 : ∫ u in (p - h)..p, V u * (u / h - j) = ∫ s in 0..h, V (p - s) * (1 - s / h) := by
    have := intervalIntegral.integral_comp_sub_left (a := 0) (b := h) (fun u => V u * (u / h - j)) p
    rw [sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hp]; push_cast; field_simp; ring
  have i2 : ∫ u in p..(p + h), V u * ((j + 1 : ℕ) + 1 - u / h) = ∫ s in 0..h, V (p + s) * (1 - s / h) := by
    have := intervalIntegral.integral_comp_add_left (a := 0) (b := h) (fun u => V u * ((j + 1 : ℕ) + 1 - u / h)) p
    rw [add_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hp]; push_cast; field_simp; ring
  have w1 : ContinuousOn (fun s : ℝ => 1 - s / h) (Icc 0 h) := by fun_prop
  rw [integral_hat hh hV hj, ← hp, e1, e2, i1, i2, ← intervalIntegral.integral_add ((c1.fun_mul w1).intervalIntegrable_of_Icc hh.le)
    ((c2.fun_mul w1).intervalIntegrable_of_Icc hh.le)]
  have key : ∀ s ∈ Icc 0 h, V (p - s) * (1 - s / h) + V (p + s) * (1 - s / h)
      ≤ (2 * V p + -(2 * V p / h) * s + M * s ^ 2) + -(M / h) * s ^ 3 := by
    intro s hs
    have := hM.2 (hs1 ⟨by linarith [hs.2], by linarith [hs.1]⟩ : p - s ∈ _) (hs2 ⟨by linarith [hs.1], by linarith [hs.2]⟩ : p + s ∈ _)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * (p - s) + 1 / 2 * (p + s) = p by ring] at this
    have h1 : V (p - s) + V (p + s) ≤ 2 * V p + M * s ^ 2 := by nlinarith
    have h2 : 0 ≤ 1 - s / h := by rw [sub_nonneg, div_le_one hh]; exact hs.2
    calc _ = (V (p - s) + V (p + s)) * (1 - s / h) := by ring
      _ ≤ (2 * V p + M * s ^ 2) * (1 - s / h) := mul_le_mul_of_nonneg_right h1 h2
      _ = _ := by field_simp; ring
  refine (intervalIntegral.integral_mono_on hh.le (((c1.fun_mul w1).fun_add (c2.fun_mul w1)).intervalIntegrable_of_Icc hh.le)
    (Continuous.intervalIntegrable (by fun_prop) _ _) key).trans_eq ?_
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_quad, intervalIntegral.integral_const_mul, integral_cube]
  field_simp; ring

/-- The straight line between two points of `V` is at most `M h² / 8` above it. -/
lemma chord_potential {V : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) {N j : ℕ} (hM : ConcaveOn ℝ (Icc 0 (N * h)) fun u => V u - M / 2 * u ^ 2)
    (hj : j < N) {u : ℝ} (hu : u ∈ Icc (j * h) ((j + 1 : ℕ) * h)) :
    V (j * h) * (j + 1 - u / h) + V ((j + 1 : ℕ) * h) * (u / h - j) ≤ V u + b := by
  obtain ⟨h1, h2⟩ := in_cell hh hu
  have := hM.2 (cell_sub hh hj ⟨le_rfl, cell_le hh j⟩) (cell_sub hh hj ⟨cell_le hh j, le_rfl⟩)
    (sub_nonneg.mpr h2) (sub_nonneg.mpr h1) (by ring)
  simp only [smul_eq_mul] at this
  set s := u / h with hs
  have hu' : u = s * h := by rw [hs]; field_simp
  rw [show ((j : ℝ) + 1 - s) * (j * h) + (s - j) * ((j + 1 : ℕ) * h) = u by rw [hu']; push_cast; ring] at this
  have h3 : (s - j) * (j + 1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * (s - j) - 1)]
  have h4 : M * h ^ 2 * ((s - j) * (j + 1 - s)) ≤ M * h ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : ((j : ℝ) + 1 - s) * (M / 2 * (j * h) ^ 2) + (s - j) * (M / 2 * (((j + 1 : ℕ) : ℝ) * h) ^ 2) - M / 2 * u ^ 2
      = M * h ^ 2 * ((s - j) * (j + 1 - s)) / 2 := by rw [hu']; push_cast; ring
  linarith

end hats

/-! ### Averages with a weight -/

/-- The square of a mean is at most the mean of the square. -/
lemma cauchy {a b W : ℝ} (hab : a ≤ b) {w g : ℝ → ℝ} (hw : ∀ u ∈ Icc a b, 0 ≤ w u) (hW : 0 < W) (hm : ∫ u in a..b, w u = W)
    (i0 : IntervalIntegrable w volume a b) (i1 : IntervalIntegrable (fun u => g u * w u) volume a b)
    (i2 : IntervalIntegrable (fun u => g u ^ 2 * w u) volume a b) :
    (∫ u in a..b, g u * w u) ^ 2 ≤ W * ∫ u in a..b, g u ^ 2 * w u := by
  set I := ∫ u in a..b, g u * w u
  set l := I / W with hl
  have h0 : 0 ≤ ∫ u in a..b, (g u - l) ^ 2 * w u :=
    intervalIntegral.integral_nonneg hab fun u hu => mul_nonneg (sq_nonneg _) (hw u hu)
  have h1 : ∫ u in a..b, (g u - l) ^ 2 * w u = (∫ u in a..b, g u ^ 2 * w u) - 2 * l * I + l ^ 2 * W := by
    rw [← hm, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub i2 (i1.const_mul _),
      ← intervalIntegral.integral_add (i2.sub (i1.const_mul _)) (i0.const_mul _)]
    exact intervalIntegral.integral_congr fun u _ => by ring
  rw [h1] at h0
  have h2 : l * W = I := by rw [hl]; field_simp
  nlinarith [mul_nonneg hW.le h0]

/-! ### Waves that may have corners -/

/-- `φ` is continuous between two walls, 0 at both, and has the slope `g` to the right of every point, with a finite `∫ g²`. -/
structure Wave (L : ℝ) (φ g : ℝ → ℝ) : Prop where
  cont : ContinuousOn φ (Icc 0 L)
  slope : ∀ u ∈ Ico 0 L, HasDerivWithinAt φ (g u) (Ioi u) u
  left : φ 0 = 0
  right : φ L = 0
  int : IntervalIntegrable g volume 0 L
  sq : IntervalIntegrable (fun u => g u ^ 2) volume 0 L

/-- By parts, against a smooth `C`. -/
lemma Wave.by_parts {L : ℝ} (hL : 0 ≤ L) {φ g : ℝ → ℝ} (hφ : Wave L φ g) {C C' : ℝ → ℝ} (hC : ∀ u, HasDerivAt C (C' u) u)
    (hC' : Continuous C') : ∫ u in 0..L, g u * C u = -∫ u in 0..L, φ u * C' u := by
  have cC : Continuous C := continuous_iff_continuousAt.mpr fun u => (hC u).continuousAt
  have i1 : IntervalIntegrable (fun u => g u * C u) volume 0 L := hφ.int.mul_continuousOn cC.continuousOn
  have i2 : IntervalIntegrable (fun u => φ u * C' u) volume 0 L := (hφ.cont.mul hC'.continuousOn).intervalIntegrable_of_Icc hL
  have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hL (hφ.cont.mul cC.continuousOn)
    (fun u hu => (hφ.slope u ⟨hu.1.le, hu.2⟩).mul (hC u).hasDerivWithinAt) (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2] at this
  simp only [Pi.mul_apply, hφ.left, hφ.right, zero_mul, sub_zero] at this
  linarith

/-- In one cell, `φ` differs from the straight line between its ends by little, if its slope is not large. -/
lemma cell_line {p h : ℝ} (hh : 0 < h) {φ g : ℝ → ℝ} (hc : ContinuousOn φ (Icc p (p + h)))
    (hs : ∀ u ∈ Ioo p (p + h), HasDerivWithinAt φ (g u) (Ioi u) u) (i1 : IntervalIntegrable g volume p (p + h))
    (i2 : IntervalIntegrable (fun u => g u ^ 2) volume p (p + h)) :
    (∫ u in p..(p + h), φ u ^ 2) - h ^ 2 / 6 * (∫ u in p..(p + h), g u ^ 2)
      ≤ 2 * (∫ u in p..(p + h), φ u * (φ p + (φ (p + h) - φ p) / h * (u - p))) - h * (φ p ^ 2 + φ (p + h) ^ 2) / 2 := by
  have hle : p ≤ p + h := by linarith
  set a := φ p
  set b := φ (p + h) with hb
  set d := (b - a) / h with hd
  let η : ℝ → ℝ := fun u => φ u - (a + d * (u - p))
  have hη : ContinuousOn η (Icc p (p + h)) := hc.sub (by fun_prop)
  have hη' : ∀ u ∈ Ioo p (p + h), HasDerivWithinAt η (g u - d) (Ioi u) u := fun u hu => by
    have h1 : HasDerivAt (fun u : ℝ => a + d * (u - p)) d u := by
      simpa using (((hasDerivAt_id u).sub_const p).const_mul d).const_add a
    exact (hs u hu).sub h1.hasDerivWithinAt
  have hη0 : η p = 0 := by simp [η, a]
  have hη1 : η (p + h) = 0 := by simp only [η, hd]; rw [← hb]; field_simp; ring
  have j1 : IntervalIntegrable (fun u => g u - d) volume p (p + h) := i1.sub intervalIntegrable_const
  have hsq : ∀ u, (g u - d) ^ 2 = g u ^ 2 - 2 * d * g u + d ^ 2 := fun u => by ring
  have j2 : IntervalIntegrable (fun u => (g u - d) ^ 2) volume p (p + h) := by
    simp only [hsq]
    exact (i2.sub (i1.const_mul _)).add intervalIntegrable_const
  set I := ∫ u in p..(p + h), (g u - d) ^ 2 with hI
  -- the slope from either end
  have side : ∀ {q r : ℝ}, p ≤ q → q ≤ r → r ≤ p + h → (η r - η q) ^ 2 ≤ (r - q) * ∫ u in q..r, (g u - d) ^ 2 := by
    intro q r hq hqr hr
    have hsub : uIcc q r ⊆ uIcc p (p + h) := by rw [uIcc_of_le hqr, uIcc_of_le hle]; exact Icc_subset_Icc hq hr
    rcases hqr.eq_or_lt with rfl | hlt
    · simp
    have h1 : ∫ u in q..r, (g u - d) = η r - η q :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hqr (hη.mono (Icc_subset_Icc hq hr))
        (fun u hu => hη' u ⟨hq.trans_lt hu.1, hu.2.trans_le hr⟩) (j1.mono_set hsub)
    have := cauchy (W := r - q) hqr (w := fun _ => 1) (g := fun u => g u - d) (fun _ _ => zero_le_one) (by linarith) (by simp)
      intervalIntegrable_const (by simpa using j1.mono_set hsub) (by simpa using j2.mono_set hsub)
    simpa only [mul_one, h1] using this
  have hpt : ∀ u ∈ Icc p (p + h), η u ^ 2 ≤ (-(p * (p + h)) * (I / h) + (2 * p + h) * (I / h) * u + -(I / h) * u ^ 2) := by
    intro u hu
    have h1 := side le_rfl hu.1 hu.2
    have h2 := side hu.1 hu.2 le_rfl
    rw [hη0, sub_zero] at h1
    rw [hη1, zero_sub, neg_sq] at h2
    have h3 : (∫ v in p..u, (g v - d) ^ 2) + ∫ v in u..(p + h), (g v - d) ^ 2 = I :=
      intervalIntegral.integral_add_adjacent_intervals
        (j2.mono_set (by rw [uIcc_of_le hu.1, uIcc_of_le hle]; exact Icc_subset_Icc le_rfl hu.2))
        (j2.mono_set (by rw [uIcc_of_le hu.2, uIcc_of_le hle]; exact Icc_subset_Icc hu.1 le_rfl))
    have h4 : h * η u ^ 2 ≤ (u - p) * (p + h - u) * I := by
      have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ p + h - u by linarith [hu.2])
      have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ u - p by linarith [hu.1])
      rw [← h3]; nlinarith
    have h7 : -(p * (p + h)) * (I / h) + (2 * p + h) * (I / h) * u + -(I / h) * u ^ 2 = (u - p) * (p + h - u) * I / h := by ring
    rw [h7, le_div_iff₀ hh]; linarith
  have h1 : ∫ u in p..(p + h), η u ^ 2 ≤ h ^ 2 / 6 * I := by
    refine (intervalIntegral.integral_mono_on hle ((hη.fun_pow 2).intervalIntegrable_of_Icc hle)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hpt).trans_eq ?_
    rw [integral_quad]; field_simp; ring
  have h2 : I = (∫ u in p..(p + h), g u ^ 2) - (b - a) ^ 2 / h := by
    have h3 : ∫ u in p..(p + h), g u = b - a := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle hc hs i1
    rw [hI]
    simp only [hsq]
    rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const, intervalIntegral.integral_sub i2 (i1.const_mul _),
      intervalIntegral.integral_const_mul, h3, intervalIntegral.integral_const, hd, smul_eq_mul]
    field_simp; ring
  have c1 : ContinuousOn (fun u => φ u * (a + d * (u - p))) (Icc p (p + h)) := hc.mul (by fun_prop)
  have h3 : ∫ u in p..(p + h), η u ^ 2 = (∫ u in p..(p + h), φ u ^ 2) - 2 * (∫ u in p..(p + h), φ u * (a + d * (u - p)))
      + h * (a ^ 2 + a * b + b ^ 2) / 3 := by
    have h4 : ∫ u in p..(p + h), ((a - d * p) ^ 2 + 2 * (a - d * p) * d * u + d ^ 2 * u ^ 2) = h * (a ^ 2 + a * b + b ^ 2) / 3 := by
      rw [integral_quad, hd]; field_simp; ring
    rw [← h4, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ((hc.fun_pow 2).intervalIntegrable_of_Icc hle)
      ((c1.intervalIntegrable_of_Icc hle).const_mul _), ← intervalIntegral.integral_add
      (((hc.fun_pow 2).intervalIntegrable_of_Icc hle).sub ((c1.intervalIntegrable_of_Icc hle).const_mul _)) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [η]; ring
  rw [h3, h2] at h1
  have h5 : h ^ 2 / 6 * ((∫ u in p..(p + h), g u ^ 2) - (b - a) ^ 2 / h) = h ^ 2 / 6 * (∫ u in p..(p + h), g u ^ 2) - h * (b - a) ^ 2 / 6 := by
    field_simp
  rw [h5] at h1
  nlinarith

/-! ### From a wave to the grid: averages under hats -/

section up
variable {h : ℝ} (hh : 0 < h) {n : ℕ} {φ g : ℝ → ℝ}

/-- The vector that stands for `φ`: its mean under each hat, and 0 at the walls. -/
noncomputable def mean (h : ℝ) (n : ℕ) (φ : ℝ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 ∨ n < j then 0 else (∫ u in 0..((n + 1 : ℕ) * h), φ u * hat h j u) / h

/-- How much of the hat `j` lies to the left of `u`; for the walls 1 and 0. -/
noncomputable def part (h : ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | j + 1, u => if j < n then (∫ v in 0..u, hat h (j + 1) v) / h else 0

lemma part_deriv (j : ℕ) (hj : j < n) (u : ℝ) : HasDerivAt (part h n (j + 1)) (hat h (j + 1) u / h) u := by
  have : part h n (j + 1) = fun u => (∫ v in 0..u, hat h (j + 1) v) / h := by ext u; simp [part, hj]
  rw [this]
  exact (((hat_cont h (j + 1)).integral_hasStrictDerivAt 0 u).hasDerivAt).div_const h

lemma part_cont (j : ℕ) : Continuous (part h n j) := by
  cases j with
  | zero => exact continuous_const
  | succ j =>
    by_cases hj : j < n
    · exact continuous_iff_continuousAt.mpr fun u => (part_deriv j hj u).continuousAt
    · have : part h n (j + 1) = fun _ => 0 := by ext u; simp [part, hj]
      rw [this]; exact continuous_const

include hh

omit hh in
lemma part_zero (j : ℕ) (hj : j < n) : part h n (j + 1) 0 = 0 := by simp [part, hj]

lemma part_one (j : ℕ) (hj : j < n) : part h n (j + 1) ((n + 1 : ℕ) * h) = 1 := by
  simp only [part, hj, ite_true]
  rw [hat_mass hh (by omega), div_self hh.ne']

lemma hat_before {j : ℕ} {v : ℝ} (hv : v ≤ 0) : hat h (j + 1) v = 0 := by
  have : v / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg hv hh.le
  rw [hat, max_eq_left]
  push_cast
  have := neg_abs_le (v / h - (j + 1))
  have : (0 : ℝ) ≤ j := j.cast_nonneg
  linarith

lemma part_anti {j : ℕ} {u : ℝ} (hu : u ∈ Icc 0 ((n + 1 : ℕ) * h)) : part h n (j + 1) u ≤ part h n j u := by
  have hi : ∀ k a b, IntervalIntegrable (hat h k) volume a b := fun k a b => (hat_cont h k).intervalIntegrable a b
  cases j with
  | zero =>
    by_cases hn : 0 < n
    · rw [show part h n 0 u = 1 from rfl, ← part_one hh 0 hn]
      simp only [part, hn, ite_true]
      gcongr
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (0 + 1) 0 u) (hi (0 + 1) u ((n + 1 : ℕ) * h))
      have h2 := intervalIntegral.integral_nonneg (μ := volume) hu.2 fun v _ => hat_nonneg h (0 + 1) v
      linarith
    · simp [part, hn]
  | succ j =>
    by_cases hj : j < n
    · by_cases hj' : j + 1 < n
      · simp only [part, hj, hj', ite_true]
        gcongr
        have h1 : ∀ v, hat h (j + 1 + 1) v = hat h (j + 1) (v - h) := by
          intro v; simp only [hat]; congr 3; push_cast; field_simp; ring
        simp only [h1]
        rw [intervalIntegral.integral_comp_sub_right (hat h (j + 1)) h, zero_sub]
        have h2 : ∫ v in (-h)..0, hat h (j + 1) v = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => 0) fun v hv => ?_, intervalIntegral.integral_zero]
          rw [uIcc_of_le (by linarith)] at hv
          exact hat_before hh hv.2
        have h3 := intervalIntegral.integral_add_adjacent_intervals (hi (j + 1) (-h) (u - h)) (hi (j + 1) (u - h) u)
        have h4 := intervalIntegral.integral_add_adjacent_intervals (hi (j + 1) (-h) 0) (hi (j + 1) 0 u)
        have h5 := intervalIntegral.integral_nonneg (μ := volume) (show u - h ≤ u by linarith) fun v _ => hat_nonneg h (j + 1) v
        linarith
      · simp only [part, hj, hj', ite_true, ite_false]
        exact div_nonneg (intervalIntegral.integral_nonneg hu.1 fun v _ => hat_nonneg _ _ _) hh.le
    · have hj' : ¬ j + 1 < n := by omega
      simp [part, hj, hj']

lemma part_mass {j : ℕ} (hj : j ≤ n + 1) : ∫ u in 0..((n + 1 : ℕ) * h), part h n j u = ((n + 1 : ℕ) - j) * h := by
  cases j with
  | zero => simp [part]
  | succ j =>
    by_cases hj' : j < n
    · have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := (n + 1 : ℕ) * h) (f := fun u => u * part h n (j + 1) u)
        (f' := fun u => 1 * part h n (j + 1) u + u * (hat h (j + 1) u / h))
        (fun u _ => (hasDerivAt_id u).mul (part_deriv j hj' u))
        (Continuous.intervalIntegrable (by have := part_cont (h := h) (n := n) (j + 1); fun_prop) _ _)
      have h2 : ∀ u, u * (hat h (j + 1) u / h) = u * hat h (j + 1) u / h := fun u => by ring
      simp only [one_mul, h2] at h1
      rw [intervalIntegral.integral_add ((part_cont _).intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_div, hat_mean hh (by omega), part_one hh j hj'] at h1
      have h3 : ((j : ℝ) + 1) * h ^ 2 / h = (j + 1) * h := by field_simp
      rw [h3] at h1
      push_cast at h1 ⊢
      linarith
    · have : j = n := by omega
      subst this
      simp [part]

lemma mean_part (hφ : Wave ((n + 1 : ℕ) * h) φ g) {j : ℕ} (hj : j ≤ n + 1) :
    ∫ u in 0..((n + 1 : ℕ) * h), g u * part h n j u = -mean h n φ j := by
  have hL : (0 : ℝ) ≤ (n + 1 : ℕ) * h := by positivity
  cases j with
  | zero =>
    have := hφ.by_parts hL (C := fun _ => 1) (C' := fun _ => 0) (fun u => hasDerivAt_const u _) continuous_const
    simpa [part, mean] using this
  | succ j =>
    by_cases hj' : j < n
    · rw [hφ.by_parts hL (part_deriv j hj') (by fun_prop), mean, ite_eq_right (by omega), ← intervalIntegral.integral_div]
      congr 1
      exact intervalIntegral.integral_congr fun u _ => by ring
    · have : j = n := by omega
      subst this
      simp [part, mean]

/-- **The averages climb no more than the wave.** -/
theorem mean_steps (hφ : Wave ((n + 1 : ℕ) * h) φ g) :
    ∑ j ∈ Finset.range (n + 1), (mean h n φ (j + 1) - mean h n φ j) ^ 2 ≤ h * ∫ u in 0..((n + 1 : ℕ) * h), g u ^ 2 := by
  have hL : (0 : ℝ) ≤ (n + 1 : ℕ) * h := by positivity
  have hc := fun j => part_cont (h := h) (n := n) j
  have i1 : ∀ j, IntervalIntegrable (fun u => g u * part h n j u) volume 0 ((n + 1 : ℕ) * h) := fun j => hφ.int.mul_continuousOn (hc j).continuousOn
  have i2 : ∀ j, IntervalIntegrable (fun u => g u ^ 2 * (part h n j u - part h n (j + 1) u)) volume 0 ((n + 1 : ℕ) * h) := fun j =>
    hφ.sq.mul_continuousOn ((hc j).sub (hc (j + 1))).continuousOn
  have h1 : ∀ j ∈ Finset.range (n + 1), (mean h n φ (j + 1) - mean h n φ j) ^ 2
      ≤ h * ∫ u in 0..((n + 1 : ℕ) * h), g u ^ 2 * (part h n j u - part h n (j + 1) u) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h2 : ∫ u in 0..((n + 1 : ℕ) * h), g u * (part h n j u - part h n (j + 1) u) = mean h n φ (j + 1) - mean h n φ j := by
      simp only [mul_sub]
      rw [intervalIntegral.integral_sub (i1 j) (i1 (j + 1)), mean_part hh hφ (by omega), mean_part hh hφ (by omega)]
      ring
    rw [← h2]
    refine cauchy hL (fun u hu => sub_nonneg.mpr (part_anti hh hu)) hh ?_ (((hc j).sub (hc (j + 1))).intervalIntegrable _ _)
      (hφ.int.mul_continuousOn ((hc j).sub (hc (j + 1))).continuousOn) (i2 j)
    rw [intervalIntegral.integral_sub ((hc j).intervalIntegrable _ _) ((hc (j + 1)).intervalIntegrable _ _), part_mass hh (by omega), part_mass hh (by omega)]
    push_cast; ring
  refine (Finset.sum_le_sum h1).trans_eq ?_
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum fun j _ => i2 j]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun j => part h n j u) (n + 1)]
  simp [part]

/-- **Little of the wave is lost in the averages.** -/
theorem mean_norm (hφ : Wave ((n + 1 : ℕ) * h) φ g) : (∫ u in 0..((n + 1 : ℕ) * h), φ u ^ 2) - h ^ 2 / 6 * ∫ u in 0..((n + 1 : ℕ) * h), g u ^ 2
    ≤ h * ∑ j ∈ Finset.range n, mean h n φ (j + 1) ^ 2 := by
  have hL : (0 : ℝ) ≤ (n + 1 : ℕ) * h := by positivity
  let y : ℕ → ℝ := fun j => φ (j * h)
  have y0 : y 0 = 0 := by simp [y, hφ.left]
  have y1 : y (n + 1) = 0 := by simp only [y]; exact hφ.right
  have hsub := fun j (hj : j < n + 1) => cell_sub hh hj
  have hus : ∀ j < n + 1, uIcc ((j : ℝ) * h) ((j + 1 : ℕ) * h) ⊆ uIcc 0 ((n + 1 : ℕ) * h) := fun j hj => by
    rw [uIcc_of_le (cell_le hh j), uIcc_of_le hL]; exact hsub j hj
  have c1 : ContinuousOn (fun u => φ u * joined h (n + 1) y u) (Icc 0 ((n + 1 : ℕ) * h)) := hφ.cont.fun_mul (joined_cont _ _ _).continuousOn
  have cell : ∀ j ∈ Finset.range (n + 1), (∫ u in (j * h)..((j + 1 : ℕ) * h), φ u ^ 2) - h ^ 2 / 6 * (∫ u in (j * h)..((j + 1 : ℕ) * h), g u ^ 2)
      ≤ 2 * (∫ u in (j * h)..((j + 1 : ℕ) * h), φ u * joined h (n + 1) y u) - h * (y j ^ 2 + y (j + 1) ^ 2) / 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e : ((j + 1 : ℕ) : ℝ) * h = j * h + h := by push_cast; ring
    have h1 : ∫ u in (j * h)..((j + 1 : ℕ) * h), φ u * joined h (n + 1) y u
        = ∫ u in (j * h)..((j + 1 : ℕ) * h), φ u * (φ (j * h) + (φ (j * h + h) - φ (j * h)) / h * (u - j * h)) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le (cell_le hh j)] at hu
      simp only [joined_cell hh hj y hu, y, e]
      field_simp; ring
    rw [h1]
    simp only [y, e]
    have hs := hsub j hj
    have hu := hus j hj
    rw [e] at hs hu
    refine cell_line hh (hφ.cont.mono hs) (fun u hu => hφ.slope u ⟨(hs ⟨hu.1.le, hu.2.le⟩).1, ?_⟩) (hφ.int.mono_set hu) (hφ.sq.mono_set hu)
    exact hu.2.trans_le (hs ⟨by linarith, le_rfl⟩).2
  have := Finset.sum_le_sum cell
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    integral_cells fun j hj => ((hφ.cont.fun_pow 2).intervalIntegrable_of_Icc hL).mono_set (hus j hj),
    integral_cells fun j hj => hφ.sq.mono_set (hus j hj),
    integral_cells fun j hj => (c1.intervalIntegrable_of_Icc hL).mono_set (hus j hj), integral_joined hh (hφ.cont.intervalIntegrable_of_Icc hL) y0 y1] at this
  have h2 : ∑ j ∈ Finset.range (n + 1), h * (y j ^ 2 + y (j + 1) ^ 2) / 2 = h * ∑ j ∈ Finset.range n, y (j + 1) ^ 2 := by
    simp only [mul_add, add_div, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ n, y0, y1, Finset.mul_sum, zero_pow two_ne_zero, mul_zero, zero_div, add_zero,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∀ j ∈ Finset.range n, y (j + 1) * ∫ u in 0..((n + 1 : ℕ) * h), φ u * hat h (j + 1) u = h * (y (j + 1) * mean h n φ (j + 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [mean, ite_eq_right (by omega)]; field_simp
  rw [h2, Finset.sum_congr rfl h3, ← Finset.mul_sum] at this
  have h4 : 0 ≤ ∑ j ∈ Finset.range n, (mean h n φ (j + 1) - y (j + 1)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : ∑ j ∈ Finset.range n, (mean h n φ (j + 1) - y (j + 1)) ^ 2 = (∑ j ∈ Finset.range n, mean h n φ (j + 1) ^ 2)
      - 2 * (∑ j ∈ Finset.range n, y (j + 1) * mean h n φ (j + 1)) + ∑ j ∈ Finset.range n, y (j + 1) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h5] at h4
  have := mul_nonneg hh.le h4
  nlinarith

/-- The averages see at most the values of the potential at the points of the grid, joined by straight lines. -/
theorem mean_potential (hφ : Wave ((n + 1 : ℕ) * h) φ g) {U : ℕ → ℝ} (hU : ∀ j ≤ n + 1, 0 ≤ U j) :
    h * ∑ j ∈ Finset.range n, U (j + 1) * mean h n φ (j + 1) ^ 2 ≤ ∫ u in 0..((n + 1 : ℕ) * h), φ u ^ 2 * joined h (n + 1) U u := by
  have hL : (0 : ℝ) ≤ (n + 1 : ℕ) * h := by positivity
  let y : ℕ → ℝ := fun j => if j = 0 ∨ n < j then 0 else U j
  have y0 : y 0 = 0 := by simp [y]
  have y1 : y (n + 1) = 0 := by simp [y]
  have hy : ∀ j ≤ n + 1, y j ≤ U j := fun j hj => by
    simp only [y]; split_ifs
    · exact hU _ hj
    · exact le_rfl
  have h1 : ∀ j ∈ Finset.range n, h * (U (j + 1) * mean h n φ (j + 1) ^ 2) ≤ y (j + 1) * ∫ u in 0..((n + 1 : ℕ) * h), φ u ^ 2 * hat h (j + 1) u := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hyj : y (j + 1) = U (j + 1) := by simp only [y]; rw [ite_eq_right (by omega)]
    have c := cauchy hL (w := hat h (j + 1)) (g := φ) (fun _ _ => hat_nonneg _ _ _) hh (hat_mass hh (by omega)) ((hat_cont _ _).intervalIntegrable _ _)
      ((hφ.cont.fun_mul (hat_cont _ _).continuousOn).intervalIntegrable_of_Icc hL)
      (((hφ.cont.fun_pow 2).fun_mul (hat_cont _ _).continuousOn).intervalIntegrable_of_Icc hL)
    rw [hyj, mean, ite_eq_right (by omega)]
    have h2 : h * (U (j + 1) * ((∫ u in 0..((n + 1 : ℕ) * h), φ u * hat h (j + 1) u) / h) ^ 2)
        = U (j + 1) * ((∫ u in 0..((n + 1 : ℕ) * h), φ u * hat h (j + 1) u) ^ 2 / h) := by field_simp
    rw [h2]
    refine mul_le_mul_of_nonneg_left ?_ (hU _ (by omega))
    rw [div_le_iff₀ hh]; linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← integral_joined hh ((hφ.cont.fun_pow 2).intervalIntegrable_of_Icc hL) y0 y1]
  exact intervalIntegral.integral_mono_on hL (((hφ.cont.fun_pow 2).fun_mul (joined_cont _ _ _).continuousOn).intervalIntegrable_of_Icc hL)
    (((hφ.cont.fun_pow 2).fun_mul (joined_cont _ _ _).continuousOn).intervalIntegrable_of_Icc hL) fun u _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hy j (by have := Finset.mem_range.mp hj; omega)) (hat_nonneg _ _ _)) (sq_nonneg _)

/-- Joined by straight lines, the values of `V` are nowhere more than `M h² / 8` above it. -/
lemma joined_le {V : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ConcaveOn ℝ (Icc 0 ((n + 1 : ℕ) * h)) fun u => V u - M / 2 * u ^ 2) {u : ℝ}
    (hu : u ∈ Icc 0 ((n + 1 : ℕ) * h)) : joined h (n + 1) (fun j => V (j * h)) u ≤ V u + b := by
  obtain ⟨j, hj, huj⟩ := in_some_cell hh hu
  rw [joined_cell hh hj _ huj]
  exact chord_potential hh hM0 hM hj huj

end up

/-! ### The true states -/

/-- What is asked of a potential here: it is bounded and has an integral. It may jump. -/
structure Mild (L : ℝ) (V : ℝ → ℝ) : Prop where
  int : IntervalIntegrable V volume 0 L
  bound : ∃ B, ∀ u ∈ Icc 0 L, |V u| ≤ B

lemma Mild.of_cont {L : ℝ} (hL : 0 ≤ L) {V : ℝ → ℝ} (hV : ContinuousOn V (Icc 0 L)) : Mild L V :=
  ⟨hV.intervalIntegrable_of_Icc hL, isCompact_Icc.exists_bound_of_continuousOn hV⟩

/-- Times a wave it still has an integral. -/
lemma Mild.mul {L : ℝ} (hL : 0 ≤ L) {V : ℝ → ℝ} (hV : Mild L V) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) :
    IntervalIntegrable (fun u => V u * f u) volume 0 L := hV.int.mul_continuousOn (by rwa [uIcc_of_le hL])

/-- `ψ` solves `-c ψ'' + V ψ = E ψ` between two walls, where it is 0. `c` is `ħ² / 2m`, and `ψ'` is the slope. It is continuous, and
where `V` jumps `ψ''` is taken to the right of the jump. -/
structure Standing (L c : ℝ) (V : ℝ → ℝ) (E : ℝ) (ψ ψ' : ℝ → ℝ) : Prop where
  slope : ∀ u ∈ Icc 0 L, HasDerivWithinAt ψ (ψ' u) (Icc 0 L) u
  cont' : ContinuousOn ψ' (Icc 0 L)
  curve : ∀ u ∈ Ico 0 L, HasDerivWithinAt ψ' ((V u - E) / c * ψ u) (Ioi u) u
  left : ψ 0 = 0
  right : ψ L = 0

/-- The zeros of `ψ` in order: `m` between the walls, and the walls themselves. -/
structure Zeros (L : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (z : ℕ → ℝ) : Prop where
  first : z 0 = 0
  last : z (m + 1) = L
  lt : ∀ k ≤ m, z k < z (k + 1)
  zero : ∀ k ≤ m + 1, ψ (z k) = 0
  ne : ∀ k ≤ m, ∀ u ∈ Ioo (z k) (z (k + 1)), ψ u ≠ 0

section true
variable {L c E : ℝ} {V ψ ψ' : ℝ → ℝ} {m : ℕ} {z : ℕ → ℝ}

lemma Zeros.mono (hz : Zeros L ψ m z) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ m + 1) : z j ≤ z k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (hz.lt k (by omega)).le

lemma Zeros.mem (hz : Zeros L ψ m z) {k : ℕ} (hk : k ≤ m + 1) : z k ∈ Icc 0 L :=
  ⟨hz.first ▸ hz.mono (Nat.zero_le k) hk, hz.last ▸ hz.mono hk le_rfl⟩

lemma Zeros.pos (hz : Zeros L ψ m z) : 0 < L := by
  have := (hz.lt 0 (Nat.zero_le m)).trans_le (hz.mem (show 0 + 1 ≤ m + 1 by omega)).2
  rwa [hz.first] at this

/-- Any wave with finitely many zeros has them in order. -/
lemma exists_zeros (hL : 0 < L) (h0 : ψ 0 = 0) (h1 : ψ L = 0) (s : Finset ℝ) (hs : ∀ u, u ∈ s ↔ u ∈ Ioo 0 L ∧ ψ u = 0) :
    ∃ z, Zeros L ψ s.card z := by
  let e := s.orderEmbOfFin rfl
  have he : ∀ i, e i ∈ Ioo 0 L ∧ ψ (e i) = 0 := fun i => (hs _).mp (s.orderEmbOfFin_mem rfl i)
  let z : ℕ → ℝ := fun k => Nat.casesOn k 0 fun k => if h : k < s.card then e ⟨k, h⟩ else L
  have z1 : ∀ {k} (h : k < s.card), z (k + 1) = e ⟨k, h⟩ := fun h => by simp [z, h]
  have z2 : ∀ {k}, ¬ k < s.card → z (k + 1) = L := fun h => by simp [z, h]
  have hin : ∀ k, z k ∈ Icc 0 L := by
    intro k
    cases k with
    | zero => exact ⟨le_rfl, hL.le⟩
    | succ k =>
      by_cases h : k < s.card
      · rw [z1 h]; exact Ioo_subset_Icc_self (he _).1
      · rw [z2 h]; exact ⟨hL.le, le_rfl⟩
  refine ⟨z, rfl, z2 (lt_irrefl _), fun k hk => ?_, fun k _ => ?_, fun k hk u hu h => ?_⟩
  · cases k with
    | zero =>
      by_cases h : 0 < s.card
      · rw [z1 h]; exact (he _).1.1
      · rw [z2 h]; exact hL
    | succ k =>
      rw [z1 (show k < s.card by omega)]
      by_cases h : k + 1 < s.card
      · rw [z1 h]; exact e.strictMono (by simp)
      · rw [z2 h]; exact (he _).1.2
  · cases k with
    | zero => exact h0
    | succ k =>
      by_cases h : k < s.card
      · rw [z1 h]; exact (he _).2
      · rw [z2 h]; exact h1
  · have hus : u ∈ s := (hs u).mpr ⟨⟨(hin k).1.trans_lt hu.1, hu.2.trans_le (hin (k + 1)).2⟩, h⟩
    obtain ⟨i, hi⟩ : ∃ i, e i = u := by
      have : u ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hus
      exact this
    subst hi
    have hlt : (i : ℕ) < k := by
      by_cases h : k < s.card
      · have := hu.2; rw [z1 h] at this
        exact e.lt_iff_lt.mp this
      · omega
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have := hu.1
    rw [z1 (show k < s.card by omega)] at this
    have : k < (i : ℕ) := e.lt_iff_lt.mp this
    omega

lemma Standing.cont (hψ : Standing L c V E ψ ψ') : ContinuousOn ψ (Icc 0 L) := fun u hu => (hψ.slope u hu).continuousWithinAt

/-- A state that is 0 with its slope anywhere is 0 everywhere. -/
lemma Standing.unique (hψ : Standing L c V E ψ ψ') (hV : Mild L V) {p : ℝ} (hp : p ∈ Icc 0 L) (h0 : ψ p = 0) (h1 : ψ' p = 0) :
    ∀ u ∈ Icc 0 L, ψ u = 0 := by
  obtain ⟨B₀, hB₀⟩ := hV.bound
  set B := (B₀ + |E|) / |c| with hBdef
  have hB : ∀ u ∈ Icc 0 L, |(V u - E) / c| ≤ B := fun u hu => by
    rw [abs_div]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hB₀ u hu])) (abs_nonneg _)
  let e : ℝ → ℝ := fun u => ψ u ^ 2 + ψ' u ^ 2
  have ce : ContinuousOn e (Icc 0 L) := (hψ.cont.fun_pow 2).add (hψ.cont'.fun_pow 2)
  have de : ∀ u ∈ Ioo 0 L, HasDerivWithinAt e (2 * (1 + (V u - E) / c) * (ψ u * ψ' u)) (Ioi u) u := fun u hu => by
    have h1 := (((hψ.slope u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt (s := Ioi u)).pow 2
    have h2 := (hψ.curve u ⟨hu.1.le, hu.2⟩).pow 2
    exact (h1.add h2).congr_deriv (by push_cast; ring)
  have small : ∀ u ∈ Ioo 0 L, |2 * (1 + (V u - E) / c) * (ψ u * ψ' u)| ≤ (1 + B) * e u := fun u hu => by
    have h2 : |1 + (V u - E) / c| ≤ 1 + B := (abs_add_le _ _).trans (by rw [abs_one]; gcongr; exact hB u (Ioo_subset_Icc_self hu))
    have h3 : 2 * |ψ u * ψ' u| ≤ e u := by
      rw [abs_mul]; have := sq_nonneg (|ψ u| - |ψ' u|); have := sq_abs (ψ u); have := sq_abs (ψ' u); simp only [e]; nlinarith
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |1 + (V u - E) / c| * |ψ u * ψ' u| = |1 + (V u - E) / c| * (2 * |ψ u * ψ' u|) := by ring
      _ ≤ (1 + B) * e u := mul_le_mul h2 h3 (by positivity) ((abs_nonneg _).trans h2)
  have grow : ∀ s : ℝ, ∀ u ∈ Ioo 0 L, HasDerivWithinAt (fun u => e u * Real.exp (s * u))
      ((2 * (1 + (V u - E) / c) * (ψ u * ψ' u) + s * e u) * Real.exp (s * u)) (Ioi u) u := fun s u hu => by
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (s * u)) (Real.exp (s * u) * (s * 1)) u := ((hasDerivAt_id u).const_mul s).exp
    exact ((de u hu).mul h2.hasDerivWithinAt).congr_deriv (by ring)
  have cg : ∀ s : ℝ, ContinuousOn (fun u => e u * Real.exp (s * u)) (Icc 0 L) := fun s => ce.mul (by fun_prop)
  have up : MonotoneOn (fun u => e u * Real.exp ((1 + B) * u)) (Icc 0 L) := fun x hx y hy hxy => by
    have := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hxy ((cg (1 + B)).mono (Icc_subset_Icc hx.1 hy.2)) (φ := fun _ => 0)
      (fun u hu => grow _ u ⟨hx.1.trans_lt hu.1, hu.2.trans_le hy.2⟩) (by simp) fun u hu =>
        mul_nonneg (by linarith [(abs_le.mp (small u ⟨hx.1.trans_lt hu.1, hu.2.trans_le hy.2⟩)).1]) (Real.exp_pos _).le
    rw [intervalIntegral.integral_zero] at this
    exact sub_nonneg.mp this
  have down : AntitoneOn (fun u => e u * Real.exp (-(1 + B) * u)) (Icc 0 L) := fun x hx y hy hxy => by
    have := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hxy ((cg (-(1 + B))).mono (Icc_subset_Icc hx.1 hy.2)) (φ := fun _ => 0)
      (fun u hu => grow _ u ⟨hx.1.trans_lt hu.1, hu.2.trans_le hy.2⟩) (by simp) fun u hu =>
        mul_nonpos_of_nonpos_of_nonneg (by linarith [(abs_le.mp (small u ⟨hx.1.trans_lt hu.1, hu.2.trans_le hy.2⟩)).2]) (Real.exp_pos _).le
    rw [intervalIntegral.integral_zero] at this
    exact sub_nonpos.mp this
  have ep : e p = 0 := by simp [e, h0, h1]
  intro u hu
  have h2 : e u ≤ 0 := by
    rcases le_total u p with h | h
    · have := up hu hp h
      simp only [ep, zero_mul] at this
      exact nonpos_of_mul_nonpos_left this (Real.exp_pos _)
    · have := down hp hu h
      simp only [ep, zero_mul] at this
      exact nonpos_of_mul_nonpos_left this (Real.exp_pos _)
  have h3 : ψ u ^ 2 ≤ 0 := by have := sq_nonneg (ψ' u); simp only [e] at h2; linarith
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _))

/-- `φ² ψ' / ψ` goes to 0 where both waves do. -/
lemma touch {p q x C : ℝ} {φ : ℝ → ℝ} (hx : x ∈ Icc p q) (hd : HasDerivWithinAt ψ (ψ' x) (Icc p q) x) (hc : ContinuousOn ψ' (Icc p q))
    (h0 : ψ x = 0) (h1 : ψ' x ≠ 0) (hφ : ∀ u ∈ Icc p q, |φ u| ≤ C * |u - x|) :
    ContinuousWithinAt (fun u => φ u ^ 2 * ψ' u / ψ u) (Icc p q) x := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm : 0 < |ψ' x| / 2 := by positivity
  have h2 := (hasDerivWithinAt_iff_isLittleO.mp hd).def hm
  have hF : φ x ^ 2 * ψ' x / ψ x = 0 := by rw [h0, div_zero]
  rw [ContinuousWithinAt, hF]
  refine squeeze_zero_norm' (a := fun u => C ^ 2 * B / (|ψ' x| / 2) * |u - x|) ?_ ?_
  · filter_upwards [h2, self_mem_nhdsWithin] with u hu hmem
    rcases eq_or_ne u x with rfl | hne
    · simp [h0]
    have hpos : 0 < |u - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs] at hu
    have h3 : |ψ' x| / 2 * |u - x| ≤ |ψ u| := by
      have h4 := abs_sub_abs_le_abs_sub ((u - x) * ψ' x) (ψ u)
      rw [abs_sub_comm, abs_mul] at h4
      nlinarith
    have h5 : |φ u| ^ 2 ≤ (C * |u - x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hφ u hmem) 2
    have h6 := hB u hmem
    rw [Real.norm_eq_abs] at h6
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, div_le_iff₀ (lt_of_lt_of_le (by positivity) h3)]
    have h7 : |φ u| ^ 2 * |ψ' u| ≤ (C * |u - x|) ^ 2 * B := mul_le_mul h5 h6 (abs_nonneg _) (sq_nonneg _)
    have h8 : 0 ≤ C ^ 2 * B / (|ψ' x| / 2) * |u - x| := by
      have : 0 ≤ B := (abs_nonneg _).trans h6
      positivity
    refine h7.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 h8))
    field_simp
  · have : ContinuousWithinAt (fun u => C ^ 2 * B / (|ψ' x| / 2) * |u - x|) (Icc p q) x := by fun_prop
    simpa [ContinuousWithinAt] using this

/-- **Jacobi's identity.** Between two neighbouring zeros of a state, no wave that is 0 at both has less energy. -/
lemma jacobi (hψ : Standing L c V E ψ ψ') (hV : Mild L V) {p q : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hq : q ≤ L) (zp : ψ p = 0) (zq : ψ q = 0) (ne : ∀ u ∈ Ioo p q, ψ u ≠ 0) {φ g : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn φ (Icc p q))
    (hs : ∀ u ∈ Ioo p q, HasDerivWithinAt φ (g u) (Ioi u) u) (lip : ∀ u v, |φ u - φ v| ≤ C * |u - v|)
    (φp : φ p = 0) (φq : φ q = 0) (i2 : IntervalIntegrable (fun u => g u ^ 2) volume p q) :
    0 ≤ ∫ u in p..q, (g u ^ 2 + (V u - E) / c * φ u ^ 2) := by
  have hsub : Icc p q ⊆ Icc 0 L := Icc_subset_Icc hp hq
  have simple : ∀ x ∈ Icc p q, ψ x = 0 → ψ' x ≠ 0 := fun x hx h0 h1 =>
    ne ((p + q) / 2) ⟨by linarith, by linarith⟩ (hψ.unique hV (hsub hx) h0 h1 _ (hsub ⟨by linarith, by linarith⟩))
  have dψ : ∀ u ∈ Icc p q, HasDerivWithinAt ψ (ψ' u) (Icc p q) u := fun u hu => (hψ.slope u (hsub hu)).mono hsub
  have cψ := hψ.cont.mono hsub
  have cψ' := hψ.cont'.mono hsub
  have cF : ContinuousOn (fun u => φ u ^ 2 * ψ' u / ψ u) (Icc p q) := by
    intro u hu
    rcases hu.1.eq_or_lt with rfl | h1
    · exact touch hu (dψ _ hu) cψ' zp (simple _ hu zp) fun v _ => by simpa [φp] using lip v p
    rcases hu.2.eq_or_lt with rfl | h2
    · exact touch hu (dψ _ hu) cψ' zq (simple _ hu zq) fun v _ => by simpa [φq] using lip v u
    exact (((hc u hu).pow 2).mul (cψ' u hu)).div (cψ u hu) (ne u ⟨h1, h2⟩)
  have hus : uIcc p q ⊆ uIcc 0 L := by rw [uIcc_of_le hpq.le, uIcc_of_le (hp.trans (hpq.le.trans hq))]; exact hsub
  have cw : IntervalIntegrable (fun u => (V u - E) / c * φ u ^ 2) volume p q :=
    (((hV.int.mono_set hus).sub intervalIntegrable_const).div_const c).mul_continuousOn (by rw [uIcc_of_le hpq.le]; exact hc.fun_pow 2)
  have hi : IntervalIntegrable (fun u => g u ^ 2 + (V u - E) / c * φ u ^ 2) volume p q := i2.add cw
  have := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hpq.le cF
    (g' := fun u => ((2 * φ u * g u) * ψ' u + φ u ^ 2 * ((V u - E) / c * ψ u)) / ψ u - φ u ^ 2 * ψ' u ^ 2 / ψ u ^ 2)
    (φ := fun u => g u ^ 2 + (V u - E) / c * φ u ^ 2) (fun u hu => ?_)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hpq.le).mp hi) fun u hu => ?_
  · simpa [zp, zq] using this
  · have hn : Icc 0 L ∈ nhds u := Icc_mem_nhds (hp.trans_lt hu.1) (hu.2.trans_le hq)
    have h1 := (hψ.slope u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt hn
    have h2 := hψ.curve u ⟨hp.trans hu.1.le, hu.2.trans_le hq⟩
    have h0 := ne u hu
    exact ((((hs u hu).pow 2).mul h2).div h1.hasDerivWithinAt h0).congr_deriv (by
      simp only [Pi.mul_apply, Pi.pow_apply]; push_cast; field_simp)
  · have h0 := ne u hu
    have h1 := sq_nonneg (g u - φ u * ψ' u / ψ u)
    have h2 : (g u - φ u * ψ' u / ψ u) ^ 2 = g u ^ 2 - 2 * φ u * g u * ψ' u / ψ u + φ u ^ 2 * ψ' u ^ 2 / ψ u ^ 2 := by field_simp; ring
    have h3 : ((2 * φ u * g u) * ψ' u + φ u ^ 2 * ((V u - E) / c * ψ u)) / ψ u = 2 * φ u * g u * ψ' u / ψ u + (V u - E) / c * φ u ^ 2 := by
      field_simp
    rw [h3]; linarith

/-- The same between the walls, for a wave that is 0 wherever the state is. -/
lemma jacobi_all (hψ : Standing L c V E ψ ψ') (hz : Zeros L ψ m z) (hV : Mild L V) {φ g : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn φ (Icc 0 L))
    (hs : ∀ u ∈ Ico 0 L, HasDerivWithinAt φ (g u) (Ioi u) u) (lip : ∀ u v, |φ u - φ v| ≤ C * |u - v|) (at0 : ∀ k ≤ m + 1, φ (z k) = 0)
    (i2 : IntervalIntegrable (fun u => g u ^ 2) volume 0 L) : 0 ≤ ∫ u in 0..L, (g u ^ 2 + (V u - E) / c * φ u ^ 2) := by
  have hL := hz.pos.le
  have iJ : IntervalIntegrable (fun u => g u ^ 2 + (V u - E) / c * φ u ^ 2) volume 0 L :=
    i2.add (((hV.int.sub intervalIntegrable_const).div_const c).mul_continuousOn (by rw [uIcc_of_le hL]; exact hc.fun_pow 2))
  have hsub : ∀ k ≤ m, Icc (z k) (z (k + 1)) ⊆ Icc 0 L := fun k hk => Icc_subset_Icc (hz.mem (by omega)).1 (hz.mem (by omega)).2
  have hus : ∀ k ≤ m, uIcc (z k) (z (k + 1)) ⊆ uIcc 0 L := fun k hk => by rw [uIcc_of_le (hz.lt k hk).le, uIcc_of_le hL]; exact hsub k hk
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (a := z) (n := m + 1) (μ := volume)
    (f := fun u => g u ^ 2 + (V u - E) / c * φ u ^ 2) fun k hk => iJ.mono_set (hus k (by omega))
  rw [hz.first, hz.last] at h2
  rw [← h2]
  refine Finset.sum_nonneg fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk1 : k ≤ m := by omega
  exact jacobi hψ hV (hz.mem (by omega)).1 (hz.lt k hk1) (hz.mem (by omega)).2 (hz.zero k (by omega)) (hz.zero (k + 1) (by omega)) (hz.ne k hk1)
    (hc.mono (hsub k hk1)) (fun u hu => hs u ⟨(hz.mem (by omega)).1.trans hu.1.le, hu.2.trans_le (hz.mem (show k + 1 ≤ m + 1 by omega)).2⟩)
    lip (at0 k (by omega)) (at0 (k + 1) (by omega)) (i2.mono_set (hus k hk1))

end true

/-! ### The grid's levels are not too low -/

section lower
variable {h : ℝ} (hh : 0 < h) {n : ℕ}

/-- The slope of the straight lines, to the right of `u`. -/
noncomputable def steep (h : ℝ) (y : ℕ → ℝ) (u : ℝ) : ℝ := (y (⌊u / h⌋₊ + 1) - y ⌊u / h⌋₊) / h

include hh

lemma steep_cell (y : ℕ → ℝ) {j : ℕ} {u : ℝ} (hu : u ∈ Ico (j * h) ((j + 1 : ℕ) * h)) : steep h y u = (y (j + 1) - y j) / h := by
  obtain ⟨h1, -⟩ := in_cell hh ⟨hu.1, hu.2.le⟩
  have h2 : u / h < (j + 1 : ℕ) := by rw [div_lt_iff₀ hh]; exact hu.2
  have : ⌊u / h⌋₊ = j := by
    rw [Nat.floor_eq_iff (le_trans j.cast_nonneg h1)]
    exact ⟨h1, by push_cast at h2; exact h2⟩
  rw [steep, this]

lemma steep_slope {N : ℕ} (y : ℕ → ℝ) {u : ℝ} (hu : u ∈ Ico 0 (N * h)) : HasDerivWithinAt (joined h N y) (steep h y u) (Ioi u) u := by
  obtain ⟨j, hj, hc⟩ := find_cell hh hu
  rw [steep_cell hh y hc]
  have h1 : HasDerivAt (fun u => y j * (j + 1 - u / h) + y (j + 1) * (u / h - j)) ((y (j + 1) - y j) / h) u := by
    have h2 := (hasDerivAt_id u).div_const h
    exact (((h2.const_sub ((j : ℝ) + 1)).const_mul (y j)).add ((h2.sub_const (j : ℝ)).const_mul (y (j + 1)))).congr_deriv (by ring)
  refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (joined_cell hh hj y ⟨hc.1, hc.2.le⟩)
  filter_upwards [Ioo_mem_nhdsGT hc.2] with v hv
  exact joined_cell hh hj y ⟨hc.1.trans hv.1.le, hv.2.le⟩

lemma steep_sq (N : ℕ) (y : ℕ → ℝ) : IntervalIntegrable (fun u => steep h y u ^ 2) volume 0 (N * h) ∧
    ∫ u in 0..(N * h), steep h y u ^ 2 = (∑ j ∈ Finset.range N, (y (j + 1) - y j) ^ 2) / h := by
  have h1 : ∀ j : ℕ, Set.EqOn (fun _ => ((y (j + 1) - y j) / h) ^ 2) (fun u => steep h y u ^ 2) (Ioo ((j : ℝ) * h) ((j + 1 : ℕ) * h)) := fun j u hu => by
    simp only [steep_cell hh y ⟨hu.1.le, hu.2⟩]
  have h2 : ∀ j < N, IntervalIntegrable (fun u => steep h y u ^ 2) volume (j * h) ((j + 1 : ℕ) * h) := fun j _ =>
    (intervalIntegrable_const (c := ((y (j + 1) - y j) / h) ^ 2)).congr_uIoo (by rw [uIoo_of_le (cell_le hh j)]; exact h1 j)
  refine ⟨integrable_cells h2, ?_⟩
  rw [← integral_cells h2, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_congr_Ioo_of_le (cell_le hh j) (h1 j), intervalIntegral.integral_const, smul_eq_mul]
  push_cast; field_simp; ring

lemma hat_lip (j : ℕ) (u v : ℝ) : |hat h j u - hat h j v| ≤ 1 / h * |u - v| := by
  have h1 : |hat h j u - hat h j v| ≤ |(1 - |u / h - j|) - (1 - |v / h - j|)| := by
    unfold hat
    exact abs_max_sub_max_le_abs _ _ _ |>.trans_eq' (by rw [max_comm 0, max_comm 0])
  refine h1.trans ?_
  rw [show (1 - |u / h - j|) - (1 - |v / h - j|) = |v / h - j| - |u / h - j| by ring]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
  rw [show v / h - j - (u / h - j) = 1 / h * (v - u) by ring, abs_mul, abs_of_pos (by positivity : 0 < 1 / h), abs_sub_comm]

lemma joined_lip (N : ℕ) (y : ℕ → ℝ) (u v : ℝ) : |joined h N y u - joined h N y v| ≤ (∑ k ∈ Finset.range (N + 1), |y k|) / h * |u - v| := by
  rw [joined, joined, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hat_lip hh k u v) (abs_nonneg _)).trans_eq (by ring)

/-- The energy of the straight lines, against the sums over the grid. -/
lemma line_energy {V : ℝ → ℝ} {v E : ℝ} (hV : Mild ((n + 1 : ℕ) * h) V) (hv : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), v ≤ V u)
    {y : ℕ → ℝ} (y0 : y 0 = 0) (y1 : y (n + 1) = 0) :
    ∫ u in 0..((n + 1 : ℕ) * h), (V u - E) * joined h (n + 1) y u ^ 2
      ≤ (∑ j ∈ Finset.range n, y (j + 1) ^ 2 * ((∫ u in 0..((n + 1 : ℕ) * h), V u * hat h (j + 1) u) - h * E))
        + (E - v) * h / 6 * ∑ j ∈ Finset.range (n + 1), (y (j + 1) - y j) ^ 2 := by
  have hL : (0 : ℝ) ≤ (n + 1 : ℕ) * h := by positivity
  have hus : ∀ j < n + 1, uIcc ((j : ℝ) * h) ((j + 1 : ℕ) * h) ⊆ uIcc 0 ((n + 1 : ℕ) * h) := fun j hj => by
    rw [uIcc_of_le (cell_le hh j), uIcc_of_le hL]; exact cell_sub hh hj
  have cW : IntervalIntegrable (fun u => V u - E) volume 0 ((n + 1 : ℕ) * h) := hV.int.sub intervalIntegrable_const
  have c1 : IntervalIntegrable (fun u => (V u - E) * joined h (n + 1) y u ^ 2) volume 0 ((n + 1 : ℕ) * h) :=
    cW.mul_continuousOn ((joined_cont _ _ _).fun_pow 2).continuousOn
  have c2 : IntervalIntegrable (fun u => (V u - E) * joined h (n + 1) (fun j => y j ^ 2) u) volume 0 ((n + 1 : ℕ) * h) :=
    cW.mul_continuousOn (joined_cont _ _ _).continuousOn
  have i1 := fun j (hj : j < n + 1) => c1.mono_set (hus j hj)
  have i2 := fun j (hj : j < n + 1) => c2.mono_set (hus j hj)
  have cell : ∀ j ∈ Finset.range (n + 1), ∫ u in (j * h)..((j + 1 : ℕ) * h), (V u - E) * joined h (n + 1) y u ^ 2
      ≤ (∫ u in (j * h)..((j + 1 : ℕ) * h), (V u - E) * joined h (n + 1) (fun j => y j ^ 2) u) + (E - v) * h / 6 * (y (j + 1) - y j) ^ 2 := by
    intro j hj
    rw [Finset.mem_range] at hj
    set d := (y (j + 1) - y j) ^ 2 with hd
    have h1 : (E - v) * h / 6 * d = ∫ u in (j * h)..((j + 1 : ℕ) * h),
        ((E - v) * d * (-(j * (j + 1))) + (E - v) * d * ((2 * j + 1) / h) * u + -((E - v) * d / h ^ 2) * u ^ 2) := by
      rw [integral_quad]; push_cast; field_simp; ring
    rw [h1, ← intervalIntegral.integral_add (i2 j hj) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_mono_on (cell_le hh j) (i1 j hj) ((i2 j hj).add (Continuous.intervalIntegrable (by fun_prop) _ _)) fun u hu => ?_
    obtain ⟨h2, h3⟩ := in_cell hh hu
    have h4 := hv u (cell_sub hh hj hu)
    rw [joined_cell hh hj y hu, joined_cell hh hj (fun j => y j ^ 2) hu]
    have h5 : (V u - E) * (y j * (j + 1 - u / h) + y (j + 1) * (u / h - j)) ^ 2
        = (V u - E) * (y j ^ 2 * (j + 1 - u / h) + y (j + 1) ^ 2 * (u / h - j)) - (V u - E) * (((u / h - j) * (j + 1 - u / h)) * d) := by rw [hd]; ring
    have h6 : 0 ≤ ((u / h - j) * (j + 1 - u / h)) * d := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have h7 : (E - v) * d * (-(j * (j + 1))) + (E - v) * d * ((2 * j + 1) / h) * u + -((E - v) * d / h ^ 2) * u ^ 2
        = (E - v) * (((u / h - j) * (j + 1 - u / h)) * d) := by field_simp; ring
    rw [h5, h7]
    nlinarith
  have h1 := Finset.sum_le_sum cell
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, integral_cells i1, integral_cells i2,
    integral_joined hh cW (y := fun j => y j ^ 2) (by simp [y0]) (by simp [y1])] at h1
  refine h1.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 1
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (hV.int.mul_continuousOn (hat_cont _ _).continuousOn) (((hat_cont _ _).intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, hat_mass hh (by omega)]
  ring

end lower

/-- A grid level is a true one or above it, but for the grid: with `K = E - v` it is at least `v + (K - a) / (1 + K h² / 6c)`. `U` is what the
grid is given for `V` at its points, and `a` is by how much `V`, averaged under the hats, can be above that. This has to hold for grid vectors
of an energy up to `E` only, if `a ≥ 0`. -/
theorem level_ge_of {h c E v a : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {V U ψ ψ' : ℝ → ℝ} {m : ℕ} {z : ℕ → ℝ} (hψ : Standing ((n + 1 : ℕ) * h) c V E ψ ψ')
    (hz : Zeros ((n + 1 : ℕ) * h) ψ m z) (hE : v ≤ E) (hV : Mild ((n + 1 : ℕ) * h) V) (hv : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), v ≤ V u)
    (hU : ∀ j < n, v ≤ U ((j + 1 : ℕ) * h))
    (ha : ∀ y : ℕ → ℝ, y 0 = 0 → y (n + 1) = 0 →
      (0 ≤ a → c / h ^ 2 * ∑ j ∈ Finset.range (n + 1), (y (j + 1) - y j) ^ 2 ≤ (E - v) * ∑ j ∈ Finset.range n, y (j + 1) ^ 2) →
      ∑ j ∈ Finset.range n, y (j + 1) ^ 2 * ∫ u in 0..((n + 1 : ℕ) * h), V u * hat h (j + 1) u
        ≤ h * (∑ j ∈ Finset.range n, U ((j + 1 : ℕ) * h) * y (j + 1) ^ 2 + a * ∑ j ∈ Finset.range n, y (j + 1) ^ 2)) (hm : m < n) :
    v + (E - v - a) / (1 + (E - v) * h ^ 2 / (6 * c)) ≤ level (grid_symm U c h n) ⟨m, hm⟩ := by
  set N := (n + 1 : ℕ) with hN
  have hL : (0 : ℝ) ≤ (N : ℝ) * h := by positivity
  set κ := (E - v) * h ^ 2 / (6 * c) with hκ
  have hκ0 : 0 ≤ κ := by have := sub_nonneg.mpr hE; positivity
  rw [← below_le_iff]
  let values : (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ :=
    { toFun := fun x k => joined h N (wall x) (z (k + 1))
      map_add' := fun x y => by
        ext k
        simp only [joined, Pi.add_apply, ← Finset.sum_add_distrib, ← add_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        cases j with
        | zero => simp [wall]
        | succ j => simp only [wall, pad]; split_ifs <;> simp
      map_smul' := fun r x => by
        ext k
        simp only [joined, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, ← mul_assoc]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        cases j with
        | zero => simp [wall]
        | succ j => simp only [wall, pad]; split_ifs <;> simp }
  change below _ _ ≤ m
  refine below_le_of_vanish _ values fun x hx => ?_
  set y := wall x with hy
  have y0 : y 0 = 0 := rfl
  have y1 : y N = 0 := wall_end x
  have at0 : ∀ k ≤ m + 1, joined h N y (z k) = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hz.first]
      have := joined_cell hh (show 0 < N by omega) y (u := 0) ⟨by simp, by positivity⟩
      rw [this, y0]; simp
    rcases hk.eq_or_lt with rfl | hk1
    · rw [hz.last]
      have := joined_cell hh (show n < N by omega) y (u := N * h) ⟨by rw [hN]; exact cell_le hh n, le_rfl⟩
      rw [this, show y (n + 1) = 0 from y1]
      have : (N : ℝ) * h / h = N := by field_simp
      rw [this, hN]; push_cast; ring
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact congrFun hx ⟨k, by omega⟩
  obtain ⟨iq, eq⟩ := steep_sq hh N y
  have cJ : IntervalIntegrable (fun u => (V u - E) / c * joined h N y u ^ 2) volume 0 (N * h) :=
    ((hV.int.sub intervalIntegrable_const).div_const c).mul_continuousOn ((joined_cont _ _ _).fun_pow 2).continuousOn
  have h1 : 0 ≤ ∫ u in 0..(N * h), (steep h y u ^ 2 + (V u - E) / c * joined h N y u ^ 2) :=
    jacobi_all hψ hz hV (joined_cont _ _ _).continuousOn (fun u hu => steep_slope hh y hu) (joined_lip hh N y) at0 iq
  rw [intervalIntegral.integral_add iq cJ, eq] at h1
  have h2 : ∫ u in 0..(N * h), (V u - E) / c * joined h N y u ^ 2 = (∫ u in 0..(N * h), (V u - E) * joined h N y u ^ 2) / c := by
    rw [← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr fun u _ => by ring
  have h3 := line_energy (E := E) hh hV hv y0 y1
  rw [h2] at h1
  rw [grid_form, dot_wall]
  have h5 : v * ∑ j ∈ Finset.range n, y (j + 1) ^ 2 ≤ ∑ j ∈ Finset.range n, U ((j + 1 : ℕ) * h) * y (j + 1) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hU j (Finset.mem_range.mp hj)) (sq_nonneg _)
  have h4 := ha y y0 y1
  have h40 : ∑ j ∈ Finset.range n, y (j + 1) ^ 2 * ((∫ u in 0..(N * h), V u * hat h (j + 1) u) - h * E)
      = (∑ j ∈ Finset.range n, y (j + 1) ^ 2 * ∫ u in 0..(N * h), V u * hat h (j + 1) u) - h * E * ∑ j ∈ Finset.range n, y (j + 1) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h40] at h3
  set S := ∑ j ∈ Finset.range (n + 1), (y (j + 1) - y j) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set P := ∑ j ∈ Finset.range n, U ((j + 1 : ℕ) * h) * y (j + 1) ^ 2
  set Q := ∑ j ∈ Finset.range n, y (j + 1) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h8 : 0 < 1 + κ := by linarith
  suffices h9 : (E - v - a) * Q ≤ (1 + κ) * (c / h ^ 2 * S + P - v * Q) by
    have h10 : (E - v - a) / (1 + κ) * Q ≤ c / h ^ 2 * S + P - v * Q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h8]; linarith
    linarith
  by_cases hcase : 0 ≤ a → c / h ^ 2 * S ≤ (E - v) * Q
  · replace h4 := h4 hcase
    -- all of it once more, for one point
    have h6 : 0 ≤ c / h ^ 2 * S + P + (a - E) * Q + κ * (c / h ^ 2 * S) := by
      have h7 : 0 ≤ c * S / h + (h * (P + (a - E) * Q) + (E - v) * h / 6 * S) := by
        have h8 := mul_nonneg hc.le h1
        have h9 : c * (S / h + (∫ u in 0..(N * h), (V u - E) * joined h N y u ^ 2) / c) = c * S / h + ∫ u in 0..(N * h), (V u - E) * joined h N y u ^ 2 := by
          field_simp
        rw [h9] at h8; linarith
      have h10 : c / h ^ 2 * S + P + (a - E) * Q + κ * (c / h ^ 2 * S)
          = (c * S / h + (h * (P + (a - E) * Q) + (E - v) * h / 6 * S)) / h := by rw [hκ]; field_simp; ring
      rw [h10]; exact div_nonneg h7 hh.le
    have h7 : κ * (c / h ^ 2 * S) ≤ κ * (c / h ^ 2 * S + P - v * Q) := mul_le_mul_of_nonneg_left (by linarith) hκ0
    nlinarith
  · push Not at hcase
    have h6 : 0 ≤ κ * (c / h ^ 2 * S + P - v * Q) := mul_nonneg hκ0 (by have : 0 ≤ c / h ^ 2 * S := by positivity
                                                                        linarith)
    nlinarith [mul_nonneg hcase.1 hQ0]

/-- The same for a `V` that is given to the grid as it is, and whose `V''` is nowhere above `M`. -/
theorem level_ge {h c E v M : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {V ψ ψ' : ℝ → ℝ} {m : ℕ} {z : ℕ → ℝ} (hψ : Standing ((n + 1 : ℕ) * h) c V E ψ ψ')
    (hz : Zeros ((n + 1 : ℕ) * h) ψ m z) (hE : v ≤ E) (hV : ContinuousOn V (Icc 0 ((n + 1 : ℕ) * h))) (hv : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), v ≤ V u)
    (hM : ConcaveOn ℝ (Icc 0 ((n + 1 : ℕ) * h)) fun u => V u - M / 2 * u ^ 2) (hm : m < n) :
    v + (E - v - M * h ^ 2 / 12) / (1 + (E - v) * h ^ 2 / (6 * c)) ≤ level (grid_symm V c h n) ⟨m, hm⟩ := by
  refine level_ge_of hh hc hψ hz hE (.of_cont (by positivity) hV) hv (fun j hj => hv _ (point_mem hh (by omega))) (fun y _ _ _ => ?_) hm
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact (mul_le_mul_of_nonneg_left (hat_potential hh hV hM (show j + 1 < n + 1 by omega)) (sq_nonneg _)).trans_eq (by ring)

/-! ### The grid's levels are not too high -/

/-- The square of a sum of things of which no two are there at once. -/
lemma sq_sum {ι : Type*} [Fintype ι] (a f : ι → ℝ) (h : ∀ j k, j ≠ k → f j * f k = 0) : (∑ k, a k * f k) ^ 2 = ∑ k, a k ^ 2 * f k ^ 2 := by
  classical
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by have := h j k hk.symm; linear_combination a j * a k * this) (by simp)]
  ring

section upper
variable {L c E : ℝ} {V ψ ψ' : ℝ → ℝ} {m : ℕ} {z : ℕ → ℝ}

/-- The state between its zeros `k` and `k + 1`, and 0 elsewhere. -/
noncomputable def piece (ψ : ℝ → ℝ) (z : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℝ := ψ (max (z k) (min u (z (k + 1))))

/-- Its slope. -/
noncomputable def pieceSlope (ψ' : ℝ → ℝ) (z : ℕ → ℝ) (k : ℕ) : ℝ → ℝ := (Ico (z k) (z (k + 1))).indicator ψ'

variable (hz : Zeros L ψ m z)
include hz

omit hz in
lemma piece_in {k : ℕ} {u : ℝ} (hu : u ∈ Icc (z k) (z (k + 1))) : piece ψ z k u = ψ u := by
  rw [piece, min_eq_left hu.2, max_eq_right hu.1]

lemma piece_before {k : ℕ} (hk : k ≤ m) {u : ℝ} (hu : u ≤ z k) : piece ψ z k u = 0 := by
  rw [piece, min_eq_left (hu.trans (hz.lt k hk).le), max_eq_left hu, hz.zero k (by omega)]

lemma piece_after {k : ℕ} (hk : k ≤ m) {u : ℝ} (hu : z (k + 1) ≤ u) : piece ψ z k u = 0 := by
  rw [piece, min_eq_right hu, max_eq_right (hz.lt k hk).le, hz.zero (k + 1) (by omega)]

lemma pieces_apart {j k : ℕ} (hj : j ≤ m) (hk : k ≤ m) (hjk : j ≠ k) (u : ℝ) :
    piece ψ z j u * piece ψ z k u = 0 ∧ pieceSlope ψ' z j u * pieceSlope ψ' z k u = 0 := by
  wlog hlt : j < k generalizing j k
  · have := this hk hj hjk.symm (by omega)
    rwa [mul_comm (piece ψ z j u), mul_comm (pieceSlope ψ' z j u)]
  have hle := hz.mono (show j + 1 ≤ k by omega) (by omega)
  rcases le_total u (z k) with h | h
  · refine ⟨by rw [piece_before hz hk h, mul_zero], ?_⟩
    rcases h.eq_or_lt with rfl | h
    · rw [pieceSlope, indicator_of_notMem fun hu : z k ∈ Ico (z j) (z (j + 1)) => absurd hu.2 (not_lt.mpr hle), zero_mul]
    · rw [pieceSlope, pieceSlope, indicator_of_notMem (s := Ico (z k) _) fun hu => absurd hu.1 (not_le.mpr h), mul_zero]
  · refine ⟨by rw [piece_after hz hj (hle.trans h), zero_mul], ?_⟩
    rw [pieceSlope, indicator_of_notMem fun hu : u ∈ Ico (z j) (z (j + 1)) => absurd hu.2 (not_lt.mpr (hle.trans h)), zero_mul]

variable (hψ : Standing L c V E ψ ψ')
include hψ

lemma piece_cont {k : ℕ} (hk : k ≤ m) : Continuous (piece ψ z k) := by
  have h : ∀ u, max (z k) (min u (z (k + 1))) ∈ Icc 0 L := fun u =>
    ⟨(hz.mem (by omega)).1.trans (le_max_left _ _), max_le (hz.mem (by omega)).2 ((min_le_right _ _).trans (hz.mem (show k + 1 ≤ m + 1 by omega)).2)⟩
  exact hψ.cont.comp_continuous (by fun_prop) h

lemma piece_wave {k : ℕ} (hk : k ≤ m) : Wave L (piece ψ z k) (pieceSlope ψ' z k) := by
  have hL := hz.pos.le
  have hint : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 L) → IntervalIntegrable ((Ico (z k) (z (k + 1))).indicator f) volume 0 L := fun f hf => by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL]
    exact hf.integrableOn_Icc.indicator measurableSet_Ico
  refine ⟨(piece_cont hz hψ hk).continuousOn, fun u hu => ?_, piece_before hz hk (hz.mem (by omega)).1,
    piece_after hz hk (hz.mem (by omega)).2, hint _ hψ.cont', ?_⟩
  · rcases lt_or_ge u (z k) with h | h
    · rw [pieceSlope, indicator_of_notMem fun hu : u ∈ Ico (z k) (z (k + 1)) => absurd hu.1 (not_le.mpr h)]
      refine (hasDerivWithinAt_const u (Ioi u) (0 : ℝ)).congr_of_eventuallyEq ?_ (piece_before hz hk h.le)
      filter_upwards [Ioo_mem_nhdsGT h] with v hv
      exact piece_before hz hk hv.2.le
    rcases lt_or_ge u (z (k + 1)) with h' | h'
    · rw [pieceSlope, indicator_of_mem (show u ∈ Ico (z k) (z (k + 1)) from ⟨h, h'⟩)]
      have h1 : HasDerivWithinAt ψ (ψ' u) (Ioi u) u :=
        (hψ.slope u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ioo_mem_nhdsGT hu.2) fun v hv => ⟨hu.1.trans hv.1.le, hv.2.le⟩)
      refine h1.congr_of_eventuallyEq ?_ (piece_in ⟨h, h'.le⟩)
      filter_upwards [Ioo_mem_nhdsGT h'] with v hv
      exact piece_in ⟨h.trans hv.1.le, hv.2.le⟩
    · rw [pieceSlope, indicator_of_notMem fun hu : u ∈ Ico (z k) (z (k + 1)) => absurd hu.2 (not_lt.mpr h')]
      refine (hasDerivWithinAt_const u (Ioi u) (0 : ℝ)).congr_of_eventuallyEq ?_ (piece_after hz hk h')
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact piece_after hz hk (h'.trans (le_of_lt hv))
  · have : (fun u => pieceSlope ψ' z k u ^ 2) = (Ico (z k) (z (k + 1))).indicator fun u => ψ' u ^ 2 := by
      ext u; unfold pieceSlope; by_cases h : u ∈ Ico (z k) (z (k + 1)) <;> simp [h]
    rw [this]; exact hint _ (hψ.cont'.fun_pow 2)

/-- Every piece has the energy of the state. -/
lemma piece_energy (hc : c ≠ 0) (hV : Mild L V) {k : ℕ} (hk : k ≤ m) :
    c * (∫ u in 0..L, pieceSlope ψ' z k u ^ 2) + ∫ u in 0..L, V u * piece ψ z k u ^ 2 = E * ∫ u in 0..L, piece ψ z k u ^ 2 := by
  have hw := piece_wave hz hψ hk
  have hL := hz.pos.le
  have a := hz.mem (show k ≤ m + 1 by omega)
  have b := hz.mem (show k + 1 ≤ m + 1 by omega)
  have hlt := hz.lt k hk
  have hsub : Icc (z k) (z (k + 1)) ⊆ Icc 0 L := Icc_subset_Icc a.1 b.2
  have j1 : IntervalIntegrable (fun u => c * pieceSlope ψ' z k u ^ 2) volume 0 L := hw.sq.const_mul c
  have j2 : IntervalIntegrable (fun u => V u * piece ψ z k u ^ 2) volume 0 L := hV.mul hL (hw.cont.fun_pow 2)
  have j3 : IntervalIntegrable (fun u => E * piece ψ z k u ^ 2) volume 0 L := ((hw.cont.fun_pow 2).intervalIntegrable_of_Icc hL).const_mul E
  have j := (j1.add j2).sub j3
  have hus : ∀ {p q}, p ≤ q → 0 ≤ p → q ≤ L → uIcc p q ⊆ uIcc 0 L := fun hpq hp hq => by
    rw [uIcc_of_le hpq, uIcc_of_le hL]; exact Icc_subset_Icc hp hq
  have h0 : ∫ u in 0..L, (c * pieceSlope ψ' z k u ^ 2 + V u * piece ψ z k u ^ 2 - E * piece ψ z k u ^ 2) = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (j.mono_set (hus a.1 le_rfl a.2)) (j.mono_set (hus a.2 a.1 le_rfl)),
      ← intervalIntegral.integral_add_adjacent_intervals (j.mono_set (hus hlt.le a.1 b.2)) (j.mono_set (hus b.2 b.1 le_rfl))]
    have h1 : ∫ u in 0..z k, (c * pieceSlope ψ' z k u ^ 2 + V u * piece ψ z k u ^ 2 - E * piece ψ z k u ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) a.1 fun u hu => ?_, intervalIntegral.integral_zero]
      simp only [piece_before hz hk hu.2.le, pieceSlope, indicator_of_notMem fun h : u ∈ Ico (z k) (z (k + 1)) => absurd h.1 (not_le.mpr hu.2)]
      ring
    have h2 : ∫ u in z (k + 1)..L, (c * pieceSlope ψ' z k u ^ 2 + V u * piece ψ z k u ^ 2 - E * piece ψ z k u ^ 2) = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => 0) b.2 fun u hu => ?_, intervalIntegral.integral_zero]
      simp only [piece_after hz hk hu.1.le, pieceSlope, indicator_of_notMem fun h : u ∈ Ico (z k) (z (k + 1)) => absurd h.2 (not_lt.mpr hu.1.le)]
      ring
    have h3 : ∫ u in z k..z (k + 1), (c * pieceSlope ψ' z k u ^ 2 + V u * piece ψ z k u ^ 2 - E * piece ψ z k u ^ 2) = 0 := by
      have cd : IntervalIntegrable (fun u => c * (ψ' u * ψ' u + ψ u * ((V u - E) / c * ψ u))) volume 0 L := by
        have a1 : IntervalIntegrable (fun u => ψ' u * ψ' u) volume 0 L := (hψ.cont'.mul hψ.cont').intervalIntegrable_of_Icc hL
        have a2 := ((hV.int.sub (intervalIntegrable_const (c := E))).div_const c).mul_continuousOn (g := fun u => ψ u * ψ u)
          (by rw [uIcc_of_le hL]; exact hψ.cont.mul hψ.cont)
        exact ((a1.add a2).const_mul c).congr fun u _ => by simp only [Pi.sub_apply]; ring
      rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun u => c * (ψ' u * ψ' u + ψ u * ((V u - E) / c * ψ u))) hlt.le fun u hu => ?_]
      · rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun u => c * (ψ u * ψ' u)) hlt.le
          ((continuousOn_const.fun_mul (hψ.cont.mul hψ.cont')).mono hsub) (fun u hu => ?_) (cd.mono_set (hus hlt.le a.1 b.2)),
          hz.zero k (by omega), hz.zero (k + 1) (by omega)]
        · ring
        · have hn : Icc 0 L ∈ nhds u := Icc_mem_nhds (a.1.trans_lt hu.1) (hu.2.trans_le b.2)
          have hu' := hsub (Ioo_subset_Icc_self hu)
          exact ((((hψ.slope u hu').hasDerivAt hn).hasDerivWithinAt).mul (hψ.curve u ⟨hu'.1, hu.2.trans_le b.2⟩)).const_mul c
      · simp only [piece_in ⟨hu.1.le, hu.2.le⟩, pieceSlope, indicator_of_mem (show u ∈ Ico (z k) (z (k + 1)) from ⟨hu.1.le, hu.2⟩)]
        field_simp; ring
    rw [h1, h2, h3]; ring
  rw [intervalIntegral.integral_sub (j1.add j2) j3, intervalIntegral.integral_add j1 j2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
  linarith

lemma piece_pos {k : ℕ} (hk : k ≤ m) : 0 < ∫ u in 0..L, piece ψ z k u ^ 2 := by
  have hlt := hz.lt k hk
  have hmid : (z k + z (k + 1)) / 2 ∈ Ioo (z k) (z (k + 1)) := ⟨by linarith, by linarith⟩
  refine intervalIntegral.integral_pos hz.pos ((piece_cont hz hψ hk).fun_pow 2).continuousOn (fun _ _ => sq_nonneg _)
    ⟨(z k + z (k + 1)) / 2, ⟨(hz.mem (by omega)).1.trans hmid.1.le, hmid.2.le.trans (hz.mem (show k + 1 ≤ m + 1 by omega)).2⟩, ?_⟩
  rw [piece_in (Ioo_subset_Icc_self hmid)]
  exact pow_two_pos_of_ne_zero (hz.ne k hk _ hmid)

/-- The pieces, each with a factor of its own. -/
lemma pieces_wave (a : Fin (m + 1) → ℝ) :
    Wave L (fun u => ∑ k, a k * piece ψ z k u) (fun u => ∑ k, a k * pieceSlope ψ' z k u) := by
  have hk : ∀ k : Fin (m + 1), (k : ℕ) ≤ m := fun k => by omega
  have hw := fun k : Fin (m + 1) => piece_wave hz hψ (hk k)
  refine ⟨?_, fun u hu => ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_finsetSum _ fun k _ => continuous_const.mul (piece_cont hz hψ (hk k))).continuousOn
  · exact HasDerivWithinAt.fun_sum fun k _ => ((hw k).slope u hu).const_mul (a k)
  · exact Finset.sum_eq_zero fun k _ => by rw [(hw k).left, mul_zero]
  · exact Finset.sum_eq_zero fun k _ => by rw [(hw k).right, mul_zero]
  · have := IntervalIntegrable.sum Finset.univ fun (k : Fin (m + 1)) _ => (hw k).int.const_mul (a k)
    simpa [Finset.sum_fn] using this
  · have h1 : (fun u => (∑ k, a k * pieceSlope ψ' z k u) ^ 2) = ∑ k : Fin (m + 1), fun u => a k ^ 2 * pieceSlope ψ' z k u ^ 2 := by
      ext u
      rw [Finset.sum_apply]
      exact sq_sum a _ fun j k hjk => (pieces_apart hz (hk j) (hk k) (fun h => hjk (Fin.ext h)) u).2
    rw [h1]
    exact IntervalIntegrable.sum Finset.univ fun k _ => (hw k).sq.const_mul _

omit hψ in
lemma pieces_norm' (f : Fin (m + 1) → ℝ → ℝ) (a : Fin (m + 1) → ℝ) (hf : ∀ j k, j ≠ k → ∀ u, f j u * f k u = 0)
    (hi : ∀ k, IntervalIntegrable (fun u => f k u ^ 2) volume 0 L) : ∫ u in 0..L, (∑ k, a k * f k u) ^ 2 = ∑ k, a k ^ 2 * ∫ u in 0..L, f k u ^ 2 := by
  rw [intervalIntegral.integral_congr fun u _ => sq_sum a (fun k => f k u) fun j k hjk => hf j k hjk u,
    intervalIntegral.integral_finsetSum fun k _ => (hi k).const_mul _]
  exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _

lemma pieces_norm (a : Fin (m + 1) → ℝ) : ∫ u in 0..L, (∑ k, a k * piece ψ z k u) ^ 2 = ∑ k, a k ^ 2 * ∫ u in 0..L, piece ψ z k u ^ 2 :=
  pieces_norm' (fun k : Fin (m + 1) => piece ψ z k) a
    (fun j k hjk u => (pieces_apart (ψ' := ψ') hz (show (j : ℕ) ≤ m by omega) (show (k : ℕ) ≤ m by omega) (fun h => hjk (Fin.ext h)) u).1)
    fun k => ((piece_cont hz hψ (show (k : ℕ) ≤ m by omega)).fun_pow 2).intervalIntegrable _ _

lemma pieces_pos {a : Fin (m + 1) → ℝ} (ha : a ≠ 0) : 0 < ∫ u in 0..L, (∑ k, a k * piece ψ z k u) ^ 2 := by
  obtain ⟨k, hak⟩ := Function.ne_iff.mp ha
  rw [pieces_norm hz hψ]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (sq_nonneg _) (piece_pos hz hψ (show (k : ℕ) ≤ m by omega)).le)
    ⟨k, Finset.mem_univ k, mul_pos (pow_two_pos_of_ne_zero hak) (piece_pos hz hψ (show (k : ℕ) ≤ m by omega))⟩

/-- Together they have the energy of the state too, whatever the factors. -/
lemma pieces_energy (hc : c ≠ 0) (hV : Mild L V) (a : Fin (m + 1) → ℝ) :
    c * (∫ u in 0..L, (∑ k, a k * pieceSlope ψ' z k u) ^ 2) + ∫ u in 0..L, V u * (∑ k, a k * piece ψ z k u) ^ 2
      = E * ∫ u in 0..L, (∑ k, a k * piece ψ z k u) ^ 2 := by
  have hk : ∀ k : Fin (m + 1), (k : ℕ) ≤ m := fun k => by omega
  have eV : ∫ u in 0..L, V u * (∑ k, a k * piece ψ z k u) ^ 2 = ∑ k, a k ^ 2 * ∫ u in 0..L, V u * piece ψ z k u ^ 2 := by
    have h1 : ∀ u, V u * (∑ k, a k * piece ψ z k u) ^ 2 = ∑ k : Fin (m + 1), a k ^ 2 * (V u * piece ψ z k u ^ 2) := fun u => by
      rw [sq_sum a (fun k : Fin (m + 1) => piece ψ z k u) fun j k hjk => (pieces_apart (ψ' := ψ') hz (hk j) (hk k) (fun h => hjk (Fin.ext h)) u).1,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [h1]
    rw [intervalIntegral.integral_finsetSum fun k _ => (hV.mul hz.pos.le ((piece_cont hz hψ (hk k)).fun_pow 2).continuousOn).const_mul _]
    exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_const_mul _ _
  rw [pieces_norm hz hψ, eV, pieces_norm' hz (fun k : Fin (m + 1) => pieceSlope ψ' z k) a
    (fun j k hjk u => (pieces_apart (ψ := ψ) hz (hk j) (hk k) (fun h => hjk (Fin.ext h)) u).2) (fun k => (piece_wave hz hψ (hk k)).sq),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination a k ^ 2 * piece_energy hz hψ hc hV (hk k)

/-- A piece is no steeper than the state. -/
lemma piece_lip : ∃ C, 0 ≤ C ∧ ∀ k ≤ m, ∀ u w, |piece ψ z k u - piece ψ z k w| ≤ C * |u - w| := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.cont'
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hz.pos.le⟩)
  refine ⟨C, hC0, fun k hk u w => ?_⟩
  have h : ∀ u, max (z k) (min u (z (k + 1))) ∈ Icc 0 L := fun u =>
    ⟨(hz.mem (by omega)).1.trans (le_max_left _ _), max_le (hz.mem (by omega)).2 ((min_le_right _ _).trans (hz.mem (show k + 1 ≤ m + 1 by omega)).2)⟩
  have h1 := (convex_Icc 0 L).norm_image_sub_le_of_norm_hasDerivWithin_le hψ.slope hC (h w) (h u)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have h2 := abs_max_sub_max_le_abs (min u (z (k + 1))) (min w (z (k + 1))) (z k)
  rw [max_comm (z k), max_comm (z k)]
  refine h2.trans ?_
  have h3 := abs_min_sub_min_le_max u (z (k + 1)) w (z (k + 1))
  simpa using h3

end upper

/-- A grid level is a true one or below it, but for the grid: with `K = E - v` it is at most `v + (K + b) / (1 - K h² / 6c)`,
on any grid so fine that `K h² < 6c`. `U` is what the grid is given for `V`, and `b` is by how much the waves of an energy up to `E` can see its
values, joined by straight lines, above `V`. -/
theorem level_le_of {h c E v b : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {V U ψ ψ' : ℝ → ℝ} {m : ℕ} {z : ℕ → ℝ} (hψ : Standing ((n + 1 : ℕ) * h) c V E ψ ψ')
    (hz : Zeros ((n + 1 : ℕ) * h) ψ m z) (hE : v ≤ E) (hV : Mild ((n + 1 : ℕ) * h) V) (hv : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), v ≤ V u)
    (hU : ∀ j ≤ n + 1, v ≤ U ((j : ℕ) * h)) (hb0 : 0 ≤ b)
    (hb : ∀ φ g : ℝ → ℝ, Wave ((n + 1 : ℕ) * h) φ g → c * (∫ u in 0..((n + 1 : ℕ) * h), g u ^ 2) ≤ (E - v) * ∫ u in 0..((n + 1 : ℕ) * h), φ u ^ 2 →
      ∫ u in 0..((n + 1 : ℕ) * h), φ u ^ 2 * joined h (n + 1) (fun j => U (j * h)) u
        ≤ (∫ u in 0..((n + 1 : ℕ) * h), V u * φ u ^ 2) + b * ∫ u in 0..((n + 1 : ℕ) * h), φ u ^ 2) (hm : m < n) (hfine : (E - v) * h ^ 2 / (6 * c) < 1) :
    level (grid_symm U c h n) ⟨m, hm⟩ ≤ v + (E - v + b) / (1 - (E - v) * h ^ 2 / (6 * c)) := by
  have hL : (0 : ℝ) ≤ (n + 1 : ℕ) * h := by positivity
  set κ := (E - v) * h ^ 2 / (6 * c) with hκ
  have h1κ : 0 < 1 - κ := by linarith
  have hk : ∀ k : Fin (m + 1), (k : ℕ) ≤ m := fun k => by omega
  let φ : (Fin (m + 1) → ℝ) → ℝ → ℝ := fun a u => ∑ k, a k * piece ψ z k u
  let g : (Fin (m + 1) → ℝ) → ℝ → ℝ := fun a u => ∑ k, a k * pieceSlope ψ' z k u
  have hw : ∀ a, Wave ((n + 1 : ℕ) * h) (φ a) (g a) := pieces_wave hz hψ
  -- the averages of a sum are the sums of the averages
  have hmean : ∀ a j, mean h n (φ a) j = ∑ k, a k * mean h n (piece ψ z k) j := by
    intro a j
    by_cases hj : j = 0 ∨ n < j
    · simp [mean, hj]
    simp only [mean, ite_eq_right hj, φ, Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum fun (k : Fin (m + 1)) _ => (show Continuous fun u => a k * piece ψ z k u * hat h j u from
        (continuous_const.mul (piece_cont hz hψ (hk k))).mul (hat_cont _ _)).intervalIntegrable _ _,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_assoc]
    rw [intervalIntegral.integral_const_mul]; ring
  let vec : (Fin (m + 1) → ℝ) →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun a j => ∑ k, a k * mean h n (piece ψ z k) (j + 1)
      map_add' := fun a b => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by ext j; simp [Finset.mul_sum, mul_assoc] }
  have hvec : ∀ a j, j ≤ n + 1 → wall (vec a) j = mean h n (φ a) j := by
    intro a j hj
    cases j with
    | zero => simp [wall, mean]
    | succ j =>
      by_cases h' : j < n
      · rw [hmean]; simp [wall, pad, h', vec]
      · have : j = n := by omega
        subst this
        rw [wall_end]; simp [mean]
  -- the energy of the pieces together
  have energy : ∀ a, c * (∫ u in 0..((n + 1 : ℕ) * h), g a u ^ 2) + ∫ u in 0..((n + 1 : ℕ) * h), V u * φ a u ^ 2
      = E * ∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2 := pieces_energy hz hψ hc.ne' hV
  have main : ∀ a, h * (vec a ⬝ᵥ grid U c h n *ᵥ vec a - v * (vec a ⬝ᵥ vec a))
        ≤ (E - v + b) * ∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2 ∧
      (1 - κ) * (∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2) ≤ h * (vec a ⬝ᵥ vec a) := by
    intro a
    have cφ := (hw a).cont
    have i1 := hV.mul hL (cφ.fun_pow 2)
    have i2 : IntervalIntegrable (fun u => φ a u ^ 2) volume 0 ((n + 1 : ℕ) * h) := (cφ.fun_pow 2).intervalIntegrable_of_Icc hL
    have h1 := mean_steps hh (hw a)
    have h2 := mean_norm hh (hw a)
    have h3 := mean_potential hh (hw a) (U := fun j => U ((j : ℕ) * h) - v) fun j hj => sub_nonneg.mpr (hU j hj)
    have h4 : 0 ≤ ∫ u in 0..((n + 1 : ℕ) * h), (V u - v) * φ a u ^ 2 :=
      intervalIntegral.integral_nonneg hL fun u hu => mul_nonneg (sub_nonneg.mpr (hv u hu)) (sq_nonneg _)
    have h5 := energy a
    have s1 : ∑ j ∈ Finset.range (n + 1), (wall (vec a) (j + 1) - wall (vec a) j) ^ 2
        = ∑ j ∈ Finset.range (n + 1), (mean h n (φ a) (j + 1) - mean h n (φ a) j) ^ 2 :=
      Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; rw [hvec a _ (by omega), hvec a _ (by omega)]
    have s2 : ∀ W : ℕ → ℝ, ∑ j ∈ Finset.range n, W j * wall (vec a) (j + 1) ^ 2 = ∑ j ∈ Finset.range n, W j * mean h n (φ a) (j + 1) ^ 2 := fun W =>
      Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; rw [hvec a _ (by omega)]
    have s3 := s2 fun _ => 1
    simp only [one_mul] at s3
    rw [grid_form, dot_wall, s1, s2, s3]
    simp only [sub_mul] at h3 h4
    rw [intervalIntegral.integral_sub i1 (i2.const_mul v), intervalIntegral.integral_const_mul] at h4
    have h30 : ∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2 * joined h (n + 1) (fun j => U ((j : ℕ) * h) - v) u
        = (∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2 * joined h (n + 1) (fun j => U ((j : ℕ) * h)) u) - v * ∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2 := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (((cφ.fun_pow 2).fun_mul (joined_cont _ _ _).continuousOn).intervalIntegrable_of_Icc hL) (i2.const_mul v)]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [uIcc_of_le hL] at hu
      obtain ⟨j, hj, huj⟩ := in_some_cell hh hu
      simp only [joined_cell hh hj _ huj]; ring
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h30] at h3
    have h31 := hb _ _ (hw a) (by linarith [energy a])
    set S := ∑ j ∈ Finset.range (n + 1), (mean h n (φ a) (j + 1) - mean h n (φ a) j) ^ 2
    set Q := ∑ j ∈ Finset.range n, mean h n (φ a) (j + 1) ^ 2
    set P := ∑ j ∈ Finset.range n, U ((j + 1 : ℕ) * h) * mean h n (φ a) (j + 1) ^ 2
    set G := ∫ u in 0..((n + 1 : ℕ) * h), g a u ^ 2
    set F := ∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2
    constructor
    · have h6 : h * (c / h ^ 2 * S) ≤ c * G := by
        rw [show h * (c / h ^ 2 * S) = c * (S / h) by field_simp]
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        rw [div_le_iff₀ hh]; linarith
      linarith
    · have h6 : h ^ 2 / 6 * G ≤ κ * F := by
        have h7 : c * G ≤ (E - v) * F := by linarith
        rw [show h ^ 2 / 6 * G = h ^ 2 / (6 * c) * (c * G) by field_simp, show κ * F = h ^ 2 / (6 * c) * ((E - v) * F) by rw [hκ]; ring]
        exact mul_le_mul_of_nonneg_left h7 (by positivity)
      linarith
  have hF0 : ∀ a, 0 ≤ ∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2 := fun a => intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _
  have hR : 0 ≤ (E - v + b) / (1 - κ) := div_nonneg (by have := sub_nonneg.mpr hE; positivity) h1κ.le
  refine level_le_of_space _ hm vec (fun a ha h0 => ?_) fun a => ?_
  · have h1 : 0 < ∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2 := pieces_pos hz hψ ha
    have h2 := (main a).2
    rw [h0] at h2
    simp only [dotProduct_zero, mul_zero] at h2
    exact absurd h2 (not_le.mpr (mul_pos h1κ h1))
  · obtain ⟨h1, h2⟩ := main a
    have h3 : (E - v + b) * (∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2) ≤ (E - v + b) / (1 - κ) * (h * (vec a ⬝ᵥ vec a)) := by
      rw [show (E - v + b) * (∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2)
        = (E - v + b) / (1 - κ) * ((1 - κ) * ∫ u in 0..((n + 1 : ℕ) * h), φ a u ^ 2) by field_simp]
      exact mul_le_mul_of_nonneg_left h2 hR
    have h4 := h1.trans h3
    have h5 : h * (vec a ⬝ᵥ grid U c h n *ᵥ vec a - v * (vec a ⬝ᵥ vec a)) ≤ h * ((E - v + b) / (1 - κ) * (vec a ⬝ᵥ vec a)) := by linarith
    have := le_of_mul_le_mul_left h5 hh
    linarith

/-- The same for a `V` that is given to the grid as it is, and whose `V''` is nowhere above `M`. -/
theorem level_le {h c E v M : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {V ψ ψ' : ℝ → ℝ} {m : ℕ} {z : ℕ → ℝ} (hψ : Standing ((n + 1 : ℕ) * h) c V E ψ ψ')
    (hz : Zeros ((n + 1 : ℕ) * h) ψ m z) (hE : v ≤ E) (hV : ContinuousOn V (Icc 0 ((n + 1 : ℕ) * h))) (hv : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), v ≤ V u)
    (hM0 : 0 ≤ M) (hM : ConcaveOn ℝ (Icc 0 ((n + 1 : ℕ) * h)) fun u => V u - M / 2 * u ^ 2) (hm : m < n) (hfine : (E - v) * h ^ 2 / (6 * c) < 1) :
    level (grid_symm V c h n) ⟨m, hm⟩ ≤ v + (E - v + M * h ^ 2 / 8) / (1 - (E - v) * h ^ 2 / (6 * c)) := by
  have hL : (0 : ℝ) ≤ (n + 1 : ℕ) * h := by positivity
  refine level_le_of hh hc hψ hz hE (.of_cont hL hV) hv (fun j hj => hv _ (point_mem hh hj)) (by positivity) (fun φ g hφ _ => ?_) hm hfine
  have c2 := hφ.cont.fun_pow 2
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add ((hV.fun_mul c2).intervalIntegrable_of_Icc hL) ((c2.intervalIntegrable_of_Icc hL).const_mul _)]
  refine intervalIntegral.integral_mono_on hL ((c2.fun_mul (joined_cont _ _ _).continuousOn).intervalIntegrable_of_Icc hL)
    (((hV.fun_mul c2).intervalIntegrable_of_Icc hL).add ((c2.intervalIntegrable_of_Icc hL).const_mul _)) fun u hu => ?_
  have := mul_le_mul_of_nonneg_left (joined_le hh hM0 hM hu) (sq_nonneg (φ u))
  linarith

/-! ### Both together -/

/-- No state lies below the potential's lowest value. -/
lemma floor_le {L c E v : ℝ} (hc : 0 < c) {V ψ ψ' : ℝ → ℝ} {m : ℕ} {z : ℕ → ℝ} (hψ : Standing L c V E ψ ψ') (hz : Zeros L ψ m z)
    (hV : Mild L V) (hv : ∀ u ∈ Icc 0 L, v ≤ V u) : v ≤ E := by
  have h1 := piece_energy hz hψ hc.ne' hV (Nat.zero_le m)
  have h2 := piece_pos hz hψ (Nat.zero_le m)
  have hw := piece_wave hz hψ (Nat.zero_le m)
  have h3 : 0 ≤ ∫ u in 0..L, pieceSlope ψ' z 0 u ^ 2 := intervalIntegral.integral_nonneg hz.pos.le fun _ _ => sq_nonneg _
  have h4 : v * (∫ u in 0..L, piece ψ z 0 u ^ 2) ≤ ∫ u in 0..L, V u * piece ψ z 0 u ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hz.pos.le (((hw.cont.pow 2).intervalIntegrable_of_Icc hz.pos.le).const_mul v)
      (hV.mul hz.pos.le (hw.cont.fun_pow 2)) fun u hu => mul_le_mul_of_nonneg_right (hv u hu) (sq_nonneg _)
  have h5 : v * (∫ u in 0..L, piece ψ z 0 u ^ 2) ≤ E * ∫ u in 0..L, piece ψ z 0 u ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right h5 h2

/-- **How far the grid puts a level.** `ψ` is a true state with the energy `E` and with the zeros `s` between the walls, `V` is nowhere below `v`,
and `V''` nowhere above `M`. Then the level of the grid with as many levels below it as `ψ` has zeros is too low by at most
`h² ((E - v)² / 6c + M / 12)`, and too high by at most `h² ((E - v)² / 6c + M / 8)` over `1 - (E - v) h² / 6c`. -/
theorem grid_error {h c E v M : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {V ψ ψ' : ℝ → ℝ} (hψ : Standing ((n + 1 : ℕ) * h) c V E ψ ψ')
    (s : Finset ℝ) (hs : ∀ u, u ∈ s ↔ u ∈ Ioo 0 ((n + 1 : ℕ) * h) ∧ ψ u = 0) (hV : ContinuousOn V (Icc 0 ((n + 1 : ℕ) * h)))
    (hv : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), v ≤ V u) (hM0 : 0 ≤ M) (hM : ConcaveOn ℝ (Icc 0 ((n + 1 : ℕ) * h)) fun u => V u - M / 2 * u ^ 2) (hn : s.card < n) :
    E - h ^ 2 * ((E - v) ^ 2 / (6 * c) + M / 12) ≤ level (grid_symm V c h n) ⟨s.card, hn⟩ ∧
      ((E - v) * h ^ 2 / (6 * c) < 1 →
        level (grid_symm V c h n) ⟨s.card, hn⟩ ≤ E + h ^ 2 * ((E - v) ^ 2 / (6 * c) + M / 8) / (1 - (E - v) * h ^ 2 / (6 * c))) := by
  obtain ⟨z, hz⟩ := exists_zeros (by positivity) hψ.left hψ.right s hs
  have hE := floor_le hc hψ hz (.of_cont (by positivity) hV) hv
  constructor
  · refine le_trans ?_ (level_ge hh hc hψ hz hE hV hv hM hn)
    set κ := (E - v) * h ^ 2 / (6 * c) with hκ
    have hκ0 : 0 ≤ κ := by have := sub_nonneg.mpr hE; positivity
    have h1 : h ^ 2 * ((E - v) ^ 2 / (6 * c) + M / 12) = κ * (E - v) + M * h ^ 2 / 12 := by rw [hκ]; ring
    have h2 : E - v - (κ * (E - v) + M * h ^ 2 / 12) ≤ (E - v - M * h ^ 2 / 12) / (1 + κ) := by
      rw [le_div_iff₀ (by linarith)]
      have : 0 ≤ κ * (κ * (E - v)) := mul_nonneg hκ0 (mul_nonneg hκ0 (sub_nonneg.mpr hE))
      have : 0 ≤ κ * (M * h ^ 2 / 12) := by positivity
      nlinarith
    rw [h1]; linarith
  · intro hfine
    refine (level_le hh hc hψ hz hE hV hv hM0 hM hn hfine).trans_eq ?_
    set κ := (E - v) * h ^ 2 / (6 * c) with hκ
    have h1 : h ^ 2 * ((E - v) ^ 2 / (6 * c) + M / 8) = κ * (E - v) + M * h ^ 2 / 8 := by rw [hκ]; ring
    have h2 : 1 - κ ≠ 0 := by linarith
    rw [h1]; field_simp; ring

/-- What `grid_error` asks of `V` where it has a second derivative. -/
lemma concave_of_bounded {L M : ℝ} {V V' V'' : ℝ → ℝ} (h1 : ∀ u, HasDerivAt V (V' u) u) (h2 : ∀ u, HasDerivAt V' (V'' u) u) (hM : ∀ u ∈ Icc 0 L, V'' u ≤ M) :
    ConcaveOn ℝ (Icc 0 L) fun u => V u - M / 2 * u ^ 2 := by
  have d1 : ∀ u, HasDerivAt (fun u => V u - M / 2 * u ^ 2) (V' u - M * u) u := fun u =>
    ((h1 u).sub ((hasDerivAt_pow 2 u).const_mul (M / 2))).congr_deriv (by push_cast; ring)
  have d2 : ∀ u, HasDerivAt (fun u => V' u - M * u) (V'' u - M) u := fun u =>
    ((h2 u).sub ((hasDerivAt_id u).const_mul M)).congr_deriv (by ring)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 L) (fun u _ => (d1 u).continuousAt.continuousWithinAt)
    (fun u _ => (d1 u).hasDerivWithinAt) (fun u _ => (d2 u).hasDerivWithinAt) fun u hu => ?_
  have := hM u (interior_subset hu)
  linarith

/-- **More zeros, no less energy.** So states with equally many zeros have one energy, and the `i`-th level is that of the states with `i` zeros.
The potential may jump. -/
theorem more_zeros {L c E E' : ℝ} (hL : 0 < L) (hc : 0 < c) {V ψ ψ' χ χ' : ℝ → ℝ} (hψ : Standing L c V E ψ ψ') (hχ : Standing L c V E' χ χ')
    (s r : Finset ℝ) (hs : ∀ u, u ∈ s ↔ u ∈ Ioo 0 L ∧ ψ u = 0) (hr : ∀ u, u ∈ r ↔ u ∈ Ioo 0 L ∧ χ u = 0) (hV : Mild L V)
    (hsr : s.card ≤ r.card) : E ≤ E' := by
  obtain ⟨z, hz⟩ := exists_zeros hL hψ.left hψ.right s hs
  obtain ⟨w, hw⟩ := exists_zeros hL hχ.left hχ.right r hr
  -- cut `χ` at its zeros; some mixture of the pieces is 0 wherever `ψ` is
  let at' : (Fin (r.card + 1) → ℝ) →ₗ[ℝ] Fin s.card → ℝ :=
    { toFun := fun a j => ∑ k, a k * piece χ w k (z (j + 1))
      map_add' := fun a b => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun q a => by ext j; simp [Finset.mul_sum, mul_assoc] }
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := at')
    (by rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_fin]; omega))
  rw [LinearMap.mem_ker] at ha
  have hφ := pieces_wave hw hχ a
  obtain ⟨C, hC0, hC⟩ := piece_lip hw hχ
  have lip : ∀ u v, |(∑ k, a k * piece χ w k u) - ∑ k, a k * piece χ w k v| ≤ (∑ k, |a k| * C) * |u - v| := fun u v => by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC k (by omega) u v) (abs_nonneg _)
  have at0 : ∀ k ≤ s.card + 1, (∑ j, a j * piece χ w j (z k)) = 0 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [hz.first]; exact hφ.left
    rcases hk.eq_or_lt with rfl | hk1
    · rw [hz.last]; exact hφ.right
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact congrFun ha ⟨k, by omega⟩
  have h1 := jacobi_all hψ hz hV hφ.cont hφ.slope lip at0 hφ.sq
  have h2 := pieces_energy hw hχ hc.ne' hV a
  have h3 := pieces_pos hw hχ ha0
  have i1 := hV.mul hL.le (hφ.cont.fun_pow 2)
  have i2 := (hφ.cont.fun_pow 2).intervalIntegrable_of_Icc (μ := volume) hL.le
  have h4 : ∫ u in 0..L, ((∑ k, a k * pieceSlope χ' w k u) ^ 2 + (V u - E) / c * (∑ k, a k * piece χ w k u) ^ 2)
      = (E' - E) / c * ∫ u in 0..L, (∑ k, a k * piece χ w k u) ^ 2 := by
    have h5 : ∀ u, (∑ k, a k * pieceSlope χ' w k u) ^ 2 + (V u - E) / c * (∑ k, a k * piece χ w k u) ^ 2
        = (∑ k, a k * pieceSlope χ' w k u) ^ 2 + (1 / c * (V u * (∑ k, a k * piece χ w k u) ^ 2) - E / c * (∑ k, a k * piece χ w k u) ^ 2) := fun u => by ring
    simp only [h5]
    rw [intervalIntegral.integral_add hφ.sq ((i1.const_mul _).sub (i2.const_mul _)), intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    field_simp
    linarith
  rw [h4] at h1
  have h5 := (mul_nonneg_iff_of_pos_right h3).mp h1
  have := (div_nonneg_iff_of_pos_right hc).mp h5
  linarith

/-! ### The empty box, exactly -/

/-- If numbers that grow are all levels, they are the levels. -/
lemma level_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {e : Fin n → ℝ} (he : StrictMono e) (x : Fin n → Fin n → ℝ)
    (hx : ∀ i, x i ≠ 0) (h : ∀ i, A *ᵥ x i = e i • x i) : level hA = e := by
  have h1 : ∀ i, ∃ k, level hA k = e i := by
    intro i
    obtain ⟨j, hj⟩ := Function.ne_iff.mp fun h0 => hx i (along_injective hA (h0.trans (map_zero _).symm))
    have h2 : (hA.eigenvalues j - e i) * along hA (x i) j = 0 := by
      have hT : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
      have h3 : along hA (A *ᵥ x i) j = hA.eigenvalues j * along hA (x i) j := by
        rw [along_apply, along_apply, dotProduct_mulVec, ← mulVec_transpose, hT, hA.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul]
      rw [h i, map_smul, Pi.smul_apply, smul_eq_mul] at h3
      linarith
    have h3 : hA.eigenvalues j = e i := by linarith [(mul_eq_zero.mp h2).resolve_right hj]
    refine ⟨Fin.rev (Fin.cast (Fintype.card_fin n) ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j)), ?_⟩
    rw [← h3]
    simp [level, Matrix.IsHermitian.eigenvalues]
  choose τ hτ using h1
  have mono : StrictMono τ := fun i j hij => by
    by_contra! hle
    exact absurd (level_mono hA hle) (not_le.mpr (by rw [hτ, hτ]; exact he hij))
  have : τ = id := mono.range_inj_of_wellFoundedLT strictMono_id |>.mp (by rw [(Finite.surjective_of_injective mono.injective).range_eq, Set.range_id])
  ext i
  rw [← hτ i, this, id]

lemma grid_mulVec (V : ℝ → ℝ) (c h : ℝ) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : (grid V c h n *ᵥ x) i
    = c / h ^ 2 * (2 * wall x (i + 1) - wall x i - wall x (i + 2)) + V ((i + 1 : ℕ) * h) * wall x (i + 1) := by
  have h1 : ∀ f : ℕ → ℝ, ∑ j : Fin n, f j * x j = ∑ j ∈ Finset.range n, f j * pad x j := fun f => by
    rw [← Fin.sum_univ_eq_sum_range (fun j => f j * pad x j)]; simp
  have hi := i.2
  rw [mulVec, dotProduct, grid]
  unfold chain
  rw [h1 fun j => (if (i : ℕ) = j then V ((i + 1 : ℕ) * h) + 2 * (c / h ^ 2) else 0) + (if (i : ℕ) + 1 = j then -(c / h ^ 2) else 0)
    + (if j + 1 = (i : ℕ) then -(c / h ^ 2) else 0)]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range, hi, ite_true]
  have h2 : (if (i : ℕ) + 1 < n then -(c / h ^ 2) * pad x (i + 1) else 0) = -(c / h ^ 2) * pad x (i + 1) := by
    split_ifs with h
    · rfl
    · simp [pad, h]
  have h3 : ∑ j ∈ Finset.range n, (if j + 1 = (i : ℕ) then -(c / h ^ 2) * pad x j else 0) = -(c / h ^ 2) * wall x i := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
    · rw [h0]; simp [wall]
    · obtain ⟨k, hk⟩ : ∃ k, (i : ℕ) = k + 1 := ⟨i - 1, by omega⟩
      rw [hk]
      simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range, show k < n by omega, ite_true, wall]
  rw [h2, h3]
  simp only [wall]; ring

/-- The angle of a level: half the phase that the wave turns by from one point to the next. -/
noncomputable def angle (n i : ℕ) : ℝ := (i + 1) * Real.pi / (2 * (n + 1 : ℕ))

lemma angle_mem {n i : ℕ} (hi : i < n) : 0 < angle n i ∧ angle n i < Real.pi / 2 := by
  have hπ := Real.pi_pos
  have h1 : (i : ℝ) + 1 < (n + 1 : ℕ) := by exact_mod_cast (show i + 1 < n + 1 by omega)
  refine ⟨by unfold angle; positivity, ?_⟩
  unfold angle
  rw [div_lt_div_iff₀ (by positivity) two_pos]
  nlinarith

/-- **In an empty box the levels are `(4c/h²) sin²` of their angle**, where the true ones have the square of the angle itself. -/
theorem box_level {c h : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} (i : Fin n) :
    level (grid_symm (fun _ => 0) c h n) i = 4 * c / h ^ 2 * Real.sin (angle n i) ^ 2 := by
  have hN : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine congrFun (level_eq _ (e := fun i : Fin n => 4 * c / h ^ 2 * Real.sin (angle n i) ^ 2) (fun i j hij => ?_)
    (fun i k => Real.sin (2 * angle n i * (k + 1 : ℕ))) (fun i => ?_) fun i => ?_) i
  · obtain ⟨a1, -⟩ := angle_mem i.2
    obtain ⟨-, b2⟩ := angle_mem j.2
    have h1 : angle n i < angle n j := by
      unfold angle
      have : (i : ℝ) < j := by exact_mod_cast hij
      have := Real.pi_pos
      gcongr
    have h2 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) b2.le h1
    have h3 := Real.sin_pos_of_pos_of_lt_pi a1 (by linarith [Real.pi_pos])
    simp only
    gcongr
  · obtain ⟨a1, a2⟩ := angle_mem i.2
    refine Function.ne_iff.mpr ⟨⟨0, i.pos⟩, ?_⟩
    simp only [zero_add, Nat.cast_one, mul_one, Pi.zero_apply]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · have hw : ∀ k ≤ n + 1, wall (fun k : Fin n => Real.sin (2 * angle n i * ((k : ℕ) + 1 : ℕ))) k = Real.sin (2 * angle n i * k) := by
      intro k hk
      cases k with
      | zero => simp [wall]
      | succ k =>
        by_cases h' : k < n
        · simp [wall, pad, h']
        · have : k = n := by omega
          subst this
          rw [wall_end, show 2 * angle k i * (k + 1 : ℕ) = (i + 1 : ℕ) * Real.pi by unfold angle; field_simp; push_cast; ring, Real.sin_nat_mul_pi]
    ext k
    have hk := k.2
    rw [grid_mulVec, hw _ (by omega), hw _ (by omega), hw _ (by omega), Pi.smul_apply, smul_eq_mul]
    set θ := angle n i
    have h1 : Real.sin (2 * θ * (k : ℕ)) = Real.sin (2 * θ * ((k : ℕ) + 1 : ℕ)) * Real.cos (2 * θ) - Real.cos (2 * θ * ((k : ℕ) + 1 : ℕ)) * Real.sin (2 * θ) := by
      rw [← Real.sin_sub]; congr 1; push_cast; ring
    have h2 : Real.sin (2 * θ * ((k : ℕ) + 2 : ℕ)) = Real.sin (2 * θ * ((k : ℕ) + 1 : ℕ)) * Real.cos (2 * θ) + Real.cos (2 * θ * ((k : ℕ) + 1 : ℕ)) * Real.sin (2 * θ) := by
      rw [← Real.sin_add]; congr 1; push_cast; ring
    have h3 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by rw [Real.cos_two_mul, Real.cos_sq']; ring
    rw [h1, h2, h3]; ring

/-- What does not fall from 0 on is not below its value at 0. -/
lemma climb {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hf : ∀ x, HasDerivAt f (f' x) x) (h' : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).differentiableAt.differentiableWithinAt) (fun x hx => by
      rw [interior_Ici] at hx; rw [(hf x).deriv]; exact h' x (le_of_lt hx)) (mem_Ici.mpr le_rfl) hx hx
  rwa [h0] at this

lemma sin_sq_near {θ : ℝ} (hθ : 0 ≤ θ) : θ ^ 2 * (θ ^ 2 / 3 * (1 - 2 * θ ^ 2 / 15)) ≤ θ ^ 2 - Real.sin θ ^ 2 ∧ θ ^ 2 - Real.sin θ ^ 2 ≤ θ ^ 2 * (θ ^ 2 / 3) := by
  have p : ∀ (k : ℕ) (x : ℝ), HasDerivAt (fun x : ℝ => x ^ k) (k * x ^ (k - 1)) x := fun k x => hasDerivAt_pow k x
  have s3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - (x - x ^ 3 / 6) := fun x => climb (f' := fun x => Real.cos x - (1 - x ^ 2 / 2)) (by simp)
    (fun x => ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).sub ((p 3 x).div_const 6))).congr_deriv (by push_cast; ring))
    (fun x _ => by linarith [Real.one_sub_sq_div_two_le_cos (x := x)])
  have c4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x := fun x => climb (f' := fun x => Real.sin x - (x - x ^ 3 / 6)) (by simp)
    (fun x => ((((hasDerivAt_const x (1 : ℝ)).sub ((p 2 x).div_const 2)).add ((p 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv (by push_cast; ring)) s3
  have s5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x := fun x => climb (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) (by simp)
    (fun x => ((((hasDerivAt_id x).sub ((p 3 x).div_const 6)).add ((p 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)).congr_deriv (by push_cast; ring)) c4
  have c6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) := fun x => climb (f' := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x) (by simp)
    (fun x => ((Real.hasDerivAt_cos x).sub ((((hasDerivAt_const x (1 : ℝ)).sub ((p 2 x).div_const 2)).add ((p 4 x).div_const 24)).sub
      ((p 6 x).div_const 720))).congr_deriv (by push_cast; ring)) s5
  have h1 := c4 (2 * θ) (by linarith)
  have h2 := c6 (2 * θ) (by linarith)
  have h3 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by rw [Real.cos_two_mul, Real.cos_sq']; ring
  rw [h3] at h1 h2
  constructor <;> nlinarith

/-- **An empty box on the grid**: every level is too low, by a share of `θ²/3` at most and not much less, `θ = (i + 1) π / 2(n + 1)`.
`c ((i + 1) π / L)²` is the true level. -/
theorem box_error {c h : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} (i : Fin n) :
    let E := c * ((i + 1) * Real.pi / ((n + 1 : ℕ) * h)) ^ 2
    E * (angle n i ^ 2 / 3 * (1 - 2 * angle n i ^ 2 / 15)) ≤ E - level (grid_symm (fun _ => 0) c h n) i ∧
      E - level (grid_symm (fun _ => 0) c h n) i ≤ E * (angle n i ^ 2 / 3) := by
  intro E
  have hE : E = 4 * c / h ^ 2 * angle n i ^ 2 := by simp only [E, angle]; field_simp; ring
  obtain ⟨h1, h2⟩ := sin_sq_near (angle_mem i.2).1.le
  have h3 : 0 ≤ 4 * c / h ^ 2 := by positivity
  rw [box_level hh hc, hE, ← mul_sub, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h3⟩

/-- The true states of the empty box, whose energies `box_error` compares with: `sin ((i + 1) π u / L)`, with `i` zeros between the walls. -/
theorem box_state {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (i : ℕ) :
    Standing L c (fun _ => 0) (c * ((i + 1) * Real.pi / L) ^ 2) (fun u => Real.sin ((i + 1) * Real.pi / L * u))
        (fun u => (i + 1) * Real.pi / L * Real.cos ((i + 1) * Real.pi / L * u)) ∧
      ∃ s : Finset ℝ, s.card = i ∧ ∀ u, u ∈ s ↔ u ∈ Ioo 0 L ∧ Real.sin ((i + 1) * Real.pi / L * u) = 0 := by
  have hπ := Real.pi_pos
  constructor
  · set k := ((i : ℝ) + 1) * Real.pi / L with hk
    have d : ∀ u : ℝ, HasDerivAt (fun u => k * u) k u := fun u => ((hasDerivAt_id u).const_mul k).congr_deriv (mul_one k)
    refine ⟨fun u _ => (((d u).sin).congr_deriv (by ring)).hasDerivWithinAt, by fun_prop, fun u _ => ((((d u).cos).const_mul k).congr_deriv ?_).hasDerivWithinAt,
      by simp, ?_⟩
    · field_simp; ring
    · rw [hk, show ((i : ℝ) + 1) * Real.pi / L * L = (i + 1 : ℕ) * Real.pi by push_cast; field_simp]
      exact Real.sin_nat_mul_pi _
  · refine ⟨(Finset.range i).image fun j : ℕ => ((j : ℝ) + 1) * L / (i + 1), ?_, fun u => ?_⟩
    · rw [Finset.card_image_of_injective, Finset.card_range]
      intro a b hab
      have : ((a : ℝ) + 1) * L / (i + 1) = (b + 1) * L / (i + 1) := hab
      field_simp at this
      exact_mod_cast (by linarith : (a : ℝ) = b)
    · rw [Finset.mem_image, Real.sin_eq_zero_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have : (j : ℝ) + 1 < i + 1 := by exact_mod_cast (show j + 1 < i + 1 by have := Finset.mem_range.mp hj; omega)
        refine ⟨⟨by positivity, ?_⟩, (j : ℤ) + 1, by push_cast; field_simp⟩
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      · rintro ⟨⟨h0, h1⟩, m, hm⟩
        have hu : u = m * L / (i + 1) := by field_simp at hm ⊢; linarith
        have m0 : (0 : ℝ) < m := by
          by_contra! h; exact absurd h0 (not_lt.mpr (by rw [hu]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hL.le) (by positivity)))
        have m1 : (m : ℝ) < i + 1 := by
          rw [hu, div_lt_iff₀ (by positivity)] at h1
          nlinarith
        have m0' : 0 < m := by exact_mod_cast m0
        have m1' : m < i + 1 := by exact_mod_cast m1
        refine ⟨(m - 1).toNat, Finset.mem_range.mpr (by omega), ?_⟩
        have : (((m - 1).toNat : ℕ) : ℝ) = m - 1 := by
          have := Int.toNat_of_nonneg (show 0 ≤ m - 1 by omega)
          exact_mod_cast congrArg (Int.cast (R := ℝ)) this
        rw [hu, this]; ring

end QMKitChecks.GridError
