/-
Sums on a grid: `integrate`, `norm`, `normalize`, `overlap`, `moments` and `moments_k` of `python/qmkit/grid.py`, the same in two dimensions in `grid2d.py`,
and the edge of `evolve2d.py`.
-/
import QMKitChecks.Grid
import QMKitChecks.Edges
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sums that stand for integrals

* `integrate_exact` : on a periodic grid `integrate` is the integral, without error, of any sum of waves of which none turns `n` times or more over the
  length. `integrate_misses` : a wave that turns `n` times is taken for a constant.
* `overlap_exact`, `norm_exact` : `overlap` and `norm` are exact for all waves that the grid keeps, although their products turn faster than any of these.
* `trapezoid` : on a grid between walls `integrate` is the trapezoid rule, for whatever is 0 at the walls.
* `normalize_norm`, `overlap_le`, `overlap_swap` : `normalize` gives norm 1, and `overlap` obeys what the product of two states must.
* `mean_between`, `spread_eq`, `spread_least`, `moments_scale` : what `moments` gives: the mean lies on the axis, `sigma²` is the mean of the squares less the
  square of the mean, no other point has less spread round it, and a factor on `ψ` changes only the norm.
* `norm_both`, `mean_momentum` : `moments_k` has the norm of `moments`, and its mean is that of `−i∂/∂x`.
* `product_whole`, `norm_two`, `integrate_two` : two dimensions are one after the other, and both marginals have the whole norm. `mask_two` : the edge of
  `evolve2d`.
-/

namespace QMKitChecks.Sums

open Complex Finset MeasureTheory
open scoped ComplexConjugate

variable (g : Grid)

/-! ### `integrate` -/

/-- `integrate(f)`. -/
noncomputable def integrate (f : Fin g.n → ℂ) : ℂ := (∑ j, f j) * (g.dx : ℂ)

/-- A wave that turns `m` times over the length of the grid. -/
noncomputable def wave (m : ℤ) (x : ℝ) : ℂ := exp (I * (m * g.dk : ℝ) * x)

lemma wave_at (m : ℤ) (j : Fin g.n) : wave g m (g.x j) = wave g m g.x₀ * exp (2 * Real.pi * I * (j : ℕ) * m / g.n) := by
  have hn : (g.n : ℂ) ≠ 0 := by exact_mod_cast g.n_pos.ne'
  have hL : (g.L : ℂ) ≠ 0 := by exact_mod_cast g.L_pos.ne'
  rw [wave, wave, ← exp_add]; congr 1
  simp only [Grid.x, Grid.dx, Grid.dk]; push_cast; field_simp

lemma integrate_wave (m : ℤ) : integrate g (fun j => wave g m (g.x j)) = if (g.n : ℤ) ∣ m then wave g m g.x₀ * g.L else 0 := by
  have hn : (g.n : ℂ) ≠ 0 := by exact_mod_cast g.n_pos.ne'
  simp only [integrate, wave_at, ← mul_sum]
  rw [sum_roots g.n_pos.ne']
  split_ifs
  · rw [Grid.dx]; push_cast; field_simp
  · ring

lemma integral_wave (m : ℤ) : ∫ x in g.x₀..g.x₀ + g.L, wave g m x = if m = 0 then (g.L : ℂ) else 0 := by
  have hL : (g.L : ℂ) ≠ 0 := by exact_mod_cast g.L_pos.ne'
  by_cases h : m = 0
  · subst h; simp [wave]
  · have hc : I * ((m * g.dk : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero I_ne_zero ?_
      exact_mod_cast mul_ne_zero (by exact_mod_cast h) g.dk_pos.ne'
    simp only [wave]
    have : I * ((m * g.dk : ℝ) : ℂ) * ((g.x₀ + g.L : ℝ) : ℂ) = I * ((m * g.dk : ℝ) : ℂ) * (g.x₀ : ℂ) + m * (2 * Real.pi * I) := by
      simp only [Grid.dk]; push_cast; field_simp
    rw [integral_exp_mul_complex hc, ite_eq_right h, this, exp_add, exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- **`integrate` is exact** for every sum of waves that turn less than `n` times over the length of the grid: the sum over the points is the integral over
the length. -/
theorem integrate_exact (S : Finset ℤ) (c : ℤ → ℂ) (hS : ∀ m ∈ S, |m| < g.n) :
    integrate g (fun j => ∑ m ∈ S, c m * wave g m (g.x j)) = ∫ x in g.x₀..g.x₀ + g.L, ∑ m ∈ S, c m * wave g m x := by
  have hi : ∀ m, IntervalIntegrable (wave g m) volume g.x₀ (g.x₀ + g.L) := fun m => Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _
  rw [intervalIntegral.integral_finsetSum fun m _ => (hi m).const_mul _]
  have : integrate g (fun j => ∑ m ∈ S, c m * wave g m (g.x j)) = ∑ m ∈ S, c m * integrate g fun j => wave g m (g.x j) := by
    simp only [integrate]
    rw [sum_comm, sum_mul]; exact sum_congr rfl fun m _ => by rw [← mul_sum]; ring
  rw [this]
  refine sum_congr rfl fun m hm => ?_
  rw [intervalIntegral.integral_const_mul, integral_wave, integrate_wave]
  congr 1
  by_cases h : m = 0
  · subst h; simp [wave]
  · rw [ite_eq_right h, ite_eq_right fun hd => h (Int.eq_zero_of_abs_lt_dvd hd (hS m hm))]

/-- No more can be asked for: a wave that turns `n` times is the same at all points, and `integrate` takes it for a constant, where the integral is 0. -/
theorem integrate_misses : integrate g (fun j => wave g g.n (g.x j)) = wave g g.n g.x₀ * g.L ∧ ∫ x in g.x₀..g.x₀ + g.L, wave g g.n x = 0 := by
  refine ⟨by rw [integrate_wave, ite_eq_left (dvd_refl _)], ?_⟩
  rw [integral_wave, ite_eq_right]; exact_mod_cast g.n_pos.ne'

/-- What the grid keeps: sums of the waves from `−⌊n/2⌋` up, `n` of them, which are those of `k`. -/
noncomputable def kept (c : Fin g.n → ℂ) (x : ℝ) : ℂ := ∑ m, c m * wave g ((m : ℕ) - (g.n / 2 : ℕ) : ℤ) x

/-- `overlap(a, b)`. -/
noncomputable def overlap (a b : Fin g.n → ℂ) : ℂ := (∑ j, conj (a j) * b j) * (g.dx : ℂ)

/-- **`overlap` is exact** for all waves that the grid keeps: it is `∫ a* b dx` over the length, with no error from the points. -/
theorem overlap_exact (a b : Fin g.n → ℂ) :
    overlap g (fun j => kept g a (g.x j)) (fun j => kept g b (g.x j)) = ∫ x in g.x₀..g.x₀ + g.L, conj (kept g a x) * kept g b x := by
  have e : ∀ x : ℝ, conj (kept g a x) * kept g b x = ∑ p : Fin g.n, ∑ q : Fin g.n, conj (a p) * b q * wave g (((q : ℕ) : ℤ) - ((p : ℕ) : ℤ)) x := fun x => by
    rw [kept, kept, map_sum, sum_mul_sum]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    have : wave g (((q : ℕ) : ℤ) - ((p : ℕ) : ℤ)) x = conj (wave g ((p : ℕ) - (g.n / 2 : ℕ) : ℤ) x) * wave g ((q : ℕ) - (g.n / 2 : ℕ) : ℤ) x := by
      simp only [wave]; rw [← exp_conj, ← exp_add]; congr 1
      simp only [map_mul, conj_I, conj_ofReal]; push_cast; ring
    rw [this, map_mul]; ring
  have hi : ∀ m, IntervalIntegrable (wave g m) volume g.x₀ (g.x₀ + g.L) := fun m => Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _
  have one : ∀ p q : Fin g.n, integrate g (fun j => wave g (((q : ℕ) : ℤ) - ((p : ℕ) : ℤ)) (g.x j)) = ∫ x in g.x₀..g.x₀ + g.L, wave g (((q : ℕ) : ℤ) - ((p : ℕ) : ℤ)) x := fun p q => by
    have := integrate_exact g {((q : ℕ) : ℤ) - ((p : ℕ) : ℤ)} (fun _ => 1) fun m hm => by
      rw [mem_singleton.1 hm, abs_lt]; have := p.isLt; have := q.isLt; omega
    simpa using this
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun p _ => ?_]
  · simp only [overlap, e]
    rw [sum_comm, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finsetSum fun q _ => (hi _).const_mul _, sum_comm, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [intervalIntegral.integral_const_mul, ← one, integrate, ← mul_sum]; ring
  · exact Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _

/-- `norm(psi)`. -/
noncomputable def norm (ψ : Fin g.n → ℂ) : ℝ := √((∑ j, ‖ψ j‖ ^ 2) * g.dx)

lemma norm_sq (ψ : Fin g.n → ℂ) : norm g ψ ^ 2 = (∑ j, ‖ψ j‖ ^ 2) * g.dx :=
  Real.sq_sqrt (mul_nonneg (sum_nonneg fun _ _ => sq_nonneg _) g.dx_pos.le)

/-- `overlap(psi, psi)` is the square of the norm. -/
theorem overlap_self (ψ : Fin g.n → ℂ) : overlap g ψ ψ = (norm g ψ ^ 2 : ℝ) := by
  rw [norm_sq, overlap]; push_cast
  congr 1; exact sum_congr rfl fun j _ => by rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]; push_cast; rfl

/-- So `norm` is exact for these waves as well. -/
theorem norm_exact (c : Fin g.n → ℂ) : norm g (fun j => kept g c (g.x j)) ^ 2 = ∫ x in g.x₀..g.x₀ + g.L, ‖kept g c x‖ ^ 2 := by
  have h := (overlap_self g fun j => kept g c (g.x j)).symm.trans (overlap_exact g c c)
  have e : ∀ x, conj (kept g c x) * kept g c x = ((‖kept g c x‖ ^ 2 : ℝ) : ℂ) := fun x => by rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
  simp only [e] at h
  rw [intervalIntegral.integral_ofReal] at h
  exact ofReal_injective h

/-! ### Between walls -/

/-- **Between walls** `integrate` is the trapezoid rule on the points and both walls, for whatever is 0 at the walls. `f j` is the value `j` steps from the
left wall. -/
theorem trapezoid (n : ℕ) (dx : ℝ) (f : ℕ → ℝ) (h0 : f 0 = 0) (h1 : f (n + 1) = 0) :
    (∑ j ∈ range n, f (j + 1)) * dx = ∑ j ∈ range (n + 1), dx * (f j + f (j + 1)) / 2 := by
  have e : ∑ j ∈ range (n + 1), dx * (f j + f (j + 1)) / 2 = dx / 2 * (∑ j ∈ range (n + 1), f j + ∑ j ∈ range (n + 1), f (j + 1)) := by
    rw [← sum_add_distrib, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e, sum_range_succ', sum_range_succ (fun j => f (j + 1)), h0, h1]; ring

/-! ### `normalize` and `overlap` -/

/-- `normalize(psi)`. -/
noncomputable def normalize (ψ : Fin g.n → ℂ) (j : Fin g.n) : ℂ := ψ j / (norm g ψ : ℂ)

lemma norm_scale (c : ℂ) (ψ : Fin g.n → ℂ) : norm g (fun j => c * ψ j) = ‖c‖ * norm g ψ := by
  simp only [norm, norm_mul, mul_pow]
  rw [← mul_sum, mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- `normalize` gives the norm 1 to every state but 0. -/
theorem normalize_norm {ψ : Fin g.n → ℂ} (h : norm g ψ ≠ 0) : norm g (normalize g ψ) = 1 := by
  have e : normalize g ψ = fun j => ((norm g ψ : ℂ))⁻¹ * ψ j := by funext j; rw [normalize]; ring
  rw [e, norm_scale, norm_inv, norm_real, Real.norm_of_nonneg (show 0 ≤ norm g ψ from Real.sqrt_nonneg _), inv_mul_cancel₀ h]

/-- The other way round `overlap` is the conjugate. -/
theorem overlap_swap (a b : Fin g.n → ℂ) : overlap g b a = conj (overlap g a b) := by
  simp only [overlap, map_mul, map_sum, conj_conj, conj_ofReal]; congr 1; exact sum_congr rfl fun j _ => by ring

/-- No two states overlap by more than their norms, so that `|overlap|²` of two states of norm 1 is a chance. -/
theorem overlap_le (a b : Fin g.n → ℂ) : ‖overlap g a b‖ ≤ norm g a * norm g b := by
  have hd := g.dx_pos
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 a : EuclideanSpace ℂ (Fin g.n)) (WithLp.toLp 2 b)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  have e : inner ℂ (WithLp.toLp 2 a : EuclideanSpace ℂ (Fin g.n)) (WithLp.toLp 2 b) = ∑ j, conj (a j) * b j := by
    simp [PiLp.inner_apply, mul_comm]
  rw [e] at h
  rw [overlap, norm_mul, norm_real, Real.norm_of_nonneg hd.le, norm, norm, Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _),
    mul_mul_mul_comm, Real.mul_self_sqrt hd.le]
  exact mul_le_mul_of_nonneg_right h hd.le

/-! ### `moments` -/

section Moments
variable {n : ℕ} (axis density : Fin n → ℝ) (step : ℝ)

/-- `total`, `mean` and `var` in `_moments`. The code gives `√total`, `mean` and `√var`. -/
noncomputable def total : ℝ := (∑ j, density j) * step
noncomputable def mean : ℝ := (∑ j, axis j * density j) * step / total density step
noncomputable def var : ℝ := (∑ j, (axis j - mean axis density step) ^ 2 * density j) * step / total density step

variable {density step} (hd : ∀ j, 0 ≤ density j) (ht : 0 < total density step)
include ht

/-- `sigma²` is the mean of the squares less the square of the mean, -/
theorem spread_eq : var axis density step = (∑ j, axis j ^ 2 * density j) * step / total density step - mean axis density step ^ 2 := by
  have e : ∑ j, (axis j - mean axis density step) ^ 2 * density j
      = ∑ j, axis j ^ 2 * density j - 2 * mean axis density step * ∑ j, axis j * density j + mean axis density step ^ 2 * ∑ j, density j := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have h1 : (∑ j, axis j * density j) * step = mean axis density step * total density step := by rw [mean, div_mul_cancel₀ _ ht.ne']
  have h2 : (∑ j, density j) * step = total density step := rfl
  rw [var, e, eq_sub_iff_add_eq, div_add' _ _ _ ht.ne', div_left_inj₀ ht.ne']
  linear_combination (-2 * mean axis density step) * h1 + mean axis density step ^ 2 * h2

/-- and round any other point there is more spread, by the square of the distance. -/
theorem spread_least (c : ℝ) : (∑ j, (axis j - c) ^ 2 * density j) * step / total density step = var axis density step + (mean axis density step - c) ^ 2 := by
  have e : ∑ j, (axis j - c) ^ 2 * density j = ∑ j, axis j ^ 2 * density j - 2 * c * ∑ j, axis j * density j + c ^ 2 * ∑ j, density j := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have h1 : (∑ j, axis j * density j) * step = mean axis density step * total density step := by rw [mean, div_mul_cancel₀ _ ht.ne']
  have h2 : (∑ j, density j) * step = total density step := rfl
  rw [spread_eq axis ht, e]
  generalize mean axis density step = M at *
  generalize total density step = T at *
  field_simp
  linear_combination (-2 * c) * h1 + c ^ 2 * h2

include hd in
/-- **The mean lies between the ends of the axis**, wherever it is. -/
theorem mean_between (hs : 0 < step) {lo hi : ℝ} (h1 : ∀ j, lo ≤ axis j) (h2 : ∀ j, axis j ≤ hi) : lo ≤ mean axis density step ∧ mean axis density step ≤ hi := by
  rw [mean, le_div_iff₀ ht, div_le_iff₀ ht, total, ← mul_assoc, ← mul_assoc, mul_sum, mul_sum]
  exact ⟨mul_le_mul_of_nonneg_right (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h1 j) (hd j)) hs.le,
    mul_le_mul_of_nonneg_right (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h2 j) (hd j)) hs.le⟩

omit ht in
/-- A factor on the density changes neither the mean nor the spread. -/
theorem moments_scale {s : ℝ} (hs : s ≠ 0) : mean axis (fun j => s * density j) step = mean axis density step ∧ var axis
    (fun j => s * density j) step = var axis density step := by
  have e : ∀ f : Fin n → ℝ, ∑ j, f j * (s * density j) = s * ∑ j, f j * density j := fun f => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have t : total (fun j => s * density j) step = s * total density step := by simp only [total]; rw [← mul_sum, mul_assoc]
  have m : mean axis (fun j => s * density j) step = mean axis density step := by rw [mean, e, t, mean, mul_assoc, mul_div_mul_left _ _ hs]
  exact ⟨m, by rw [var, m, e fun j => (axis j - mean axis density step) ^ 2, t, var, mul_assoc, mul_div_mul_left _ _ hs]⟩

end Moments

/-- **Both have one norm**: `norm` of `moments(psi)`, of `moments_k(to_k(psi))` and `norm(psi)` are the same number. -/
theorem norm_both (ψ : Fin g.n → ℂ) : √(total (fun j => ‖ψ j‖ ^ 2) g.dx) = norm g ψ ∧ √(total (fun m => ‖g.toK ψ m‖ ^ 2) g.dk) = norm g ψ := by
  refine ⟨rfl, ?_⟩
  have h := g.toK_parseval ψ
  simp only [sumSq, normSq_eq_norm_sq] at h
  rw [total, h, norm]

/-- `from_k` as a sum: `ψ_j = (dk/√2π) Σ_m φ_m e^{ik_m x_j}`. -/
theorem fromK_eq (φ : Fin g.n → ℂ) (j : Fin g.n) : g.fromK φ j = (g.dk / √(2 * Real.pi) : ℝ) * ∑ m, φ m * exp (I * g.k m * g.x j) := by
  have hn : (g.n : ℂ) ≠ 0 := by exact_mod_cast g.n_pos.ne'
  rw [Grid.fromK, idft, ← Equiv.sum_comp (srcEquiv g.n)]
  simp only [Equiv.symm_apply_apply, g.exp_kx, mul_sum, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [srcEquiv_apply]
  push_cast; field_simp

/-- `overlap` in momenta: what `psi` has in common with `from_k(chi)` is what `to_k(psi)` has with `chi`. -/
theorem overlap_momenta (ψ χ : Fin g.n → ℂ) : overlap g ψ (g.fromK χ) = (∑ m, conj (g.toK ψ m) * χ m) * (g.dk : ℂ) := by
  simp only [overlap, fromK_eq, g.toK_eq, map_mul, map_sum, conj_ofReal, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun j _ => ?_
  have : conj (exp (-(I * (g.k m : ℂ) * (g.x j : ℂ)))) = exp (I * g.k m * g.x j) := by
    rw [← exp_conj]; congr 1; simp
  rw [this]; push_cast; ring

/-- `−i∂ψ/∂x` of the wave through the points of `ψ` that the grid keeps: each momentum times its `k`. -/
noncomputable def slope (ψ : Fin g.n → ℂ) : Fin g.n → ℂ := g.fromK fun m => g.k m * g.toK ψ m

/-- **The mean of `moments_k`** is the mean of `−i∂/∂x` in the state. -/
theorem mean_momentum (ψ : Fin g.n → ℂ) :
    ((mean g.k (fun m => ‖g.toK ψ m‖ ^ 2) g.dk : ℝ) : ℂ) = overlap g ψ (slope g ψ) / (norm g ψ ^ 2 : ℝ) := by
  have t : total (fun m => ‖g.toK ψ m‖ ^ 2) g.dk = norm g ψ ^ 2 := by
    have := g.toK_parseval ψ
    simp only [sumSq, normSq_eq_norm_sq] at this
    rw [total, this, norm_sq]
  rw [mean, t, ofReal_div, slope, overlap_momenta]
  congr 1; push_cast; congr 1
  refine sum_congr rfl fun m _ => ?_
  have : ((‖g.toK ψ m‖ : ℝ) : ℂ) ^ 2 = conj (g.toK ψ m) * g.toK ψ m := by rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]; push_cast; rfl
  rw [this]; ring

/-! ### Two dimensions -/

section Two
variable (gx gy : Grid)

/-- `integrate(f)` in two dimensions, with `dA = dx·dy`. -/
noncomputable def integrate2 (f : Fin gx.n → Fin gy.n → ℂ) : ℂ := (∑ i, ∑ j, f i j) * ((gx.dx * gy.dx : ℝ) : ℂ)

/-- It is one after the other, so what each axis takes exactly is exact here too. -/
theorem integrate_two (f : Fin gx.n → Fin gy.n → ℂ) : integrate2 gx gy f = integrate gx fun i => integrate gy (f i) := by
  simp only [integrate2, integrate, ← sum_mul]; push_cast; ring

/-- The integral of `product(fx, fy)` is the product of the two. -/
theorem product_whole (f : Fin gx.n → ℂ) (h : Fin gy.n → ℂ) : integrate2 gx gy (fun i j => f i * h j) = integrate gx f * integrate gy h := by
  simp only [integrate2, integrate, ← mul_sum]; push_cast; rw [← sum_mul]; ring

/-- `marginals(psi)`. -/
noncomputable def marginalX (ψ : Fin gx.n → Fin gy.n → ℂ) (i : Fin gx.n) : ℝ := (∑ j, ‖ψ i j‖ ^ 2) * gy.dx
noncomputable def marginalY (ψ : Fin gx.n → Fin gy.n → ℂ) (j : Fin gy.n) : ℝ := (∑ i, ‖ψ i j‖ ^ 2) * gx.dx

/-- `norm(psi)` in two dimensions. -/
noncomputable def norm2 (ψ : Fin gx.n → Fin gy.n → ℂ) : ℝ := √((∑ i, ∑ j, ‖ψ i j‖ ^ 2) * (gx.dx * gy.dx))

/-- **Each marginal has the whole norm**, so it does not matter that `moments` takes its `norm` from the one along x. -/
theorem norm_two (ψ : Fin gx.n → Fin gy.n → ℂ) :
    √(total (marginalX gx gy ψ) gx.dx) = norm2 gx gy ψ ∧ √(total (marginalY gx gy ψ) gy.dx) = norm2 gx gy ψ := by
  simp only [total, marginalX, marginalY, norm2, ← sum_mul]
  refine ⟨by ring_nf, ?_⟩
  rw [sum_comm]; ring_nf

/-- The mean of x alone is the mean over the plane. -/
theorem mean_two (ψ : Fin gx.n → Fin gy.n → ℂ) (axis : Fin gx.n → ℝ) :
    mean axis (marginalX gx gy ψ) gx.dx = (∑ i, ∑ j, axis i * ‖ψ i j‖ ^ 2) * (gx.dx * gy.dx) / total (marginalX gx gy ψ) gx.dx := by
  rw [mean]; congr 1
  rw [← mul_assoc, mul_right_comm]; simp only [marginalX, ← mul_sum]; congr 1; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring

/-- `absorbing_mask` in two dimensions, at the place `x`, `y`: the product of the edges of the two axes. -/
noncomputable def mask2 (left right width left' right' width' x y : ℝ) : ℝ := Edges.mask left right width x * Edges.mask left' right' width' y

/-- It only takes away, is 1 at a distance from the edges, and is no larger than either edge, so that a corner takes at least as much as each side. -/
theorem mask_two {left right width left' right' width' : ℝ} (hw : 0 < width) (hw' : 0 < width') (x y : ℝ) :
    0 ≤ mask2 left right width left' right' width' x y ∧ mask2 left right width left' right' width' x y ≤ min (Edges.mask left right width x) (Edges.mask left' right' width' y) ∧
      min (Edges.mask left right width x) (Edges.mask left' right' width' y) ≤ 1 ∧
      (left + width ≤ x → x + width ≤ right → left' + width' ≤ y → y + width' ≤ right' → mask2 left right width left' right' width' x y = 1) := by
  obtain ⟨a0, a1⟩ := Edges.mask_mem left right width x
  obtain ⟨b0, b1⟩ := Edges.mask_mem left' right' width' y
  refine ⟨mul_nonneg a0 b0, le_min (mul_le_of_le_one_right a0 b1) (mul_le_of_le_one_left b0 a1), min_le_of_left_le a1, fun h1 h2 h3 h4 => ?_⟩
  rw [mask2, Edges.mask_inside hw h1 h2, Edges.mask_inside hw' h3 h4, one_mul]

end Two

end QMKitChecks.Sums
