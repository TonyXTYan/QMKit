/-
The exchange of quanta between atoms and light, and the grid on which the light's waves are added up, as `demos/parts/meter.js` has them.
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# An exchange of quanta, and sums on a grid

* `swap_counts`, `swap_keeps` : `H = J₊b + J₋b†`, as the lab has it on a cut list of levels, moves nothing between states with different `Jz + b†b`, and so neither does `e^{-iφH}`.
* `swap_bound` : no eigenvalue of it is beyond `bound`, so Chebyshev's polynomials are used where they are good.
* `grid_gauss` : a sum in steps of `h` over a Gaussian `exp (-(q - c)²/w)` is its integral, up to a share of `2r/(1 - r)` with `r = exp (-π² w/h²)`, wherever its middle is.
-/

namespace QMKitChecks.MeterSwap

open Matrix Finset Real

variable {N L : ℕ}

/-- `act` in `Exchange`: row `i` has `Jz = N/2 - i`, and `k` counts photons. `up i = ⟨i - 1|J₊|i⟩`. -/
noncomputable def swap (up : ℕ → ℝ) : Matrix (Fin (N + 1) × Fin L) (Fin (N + 1) × Fin L) ℂ := fun x y =>
  if (x.1 : ℕ) = y.1 + 1 ∧ (x.2 : ℕ) = y.2 + 1 then (up x.1 * √(x.2 : ℕ) : ℝ)
  else if (y.1 : ℕ) = x.1 + 1 ∧ (y.2 : ℕ) = x.2 + 1 then (up y.1 * √(y.2 : ℕ) : ℝ) else 0

/-- `Jz + b†b`, up to `N/2`. -/
def count (x : Fin (N + 1) × Fin L) : ℂ := (x.2 : ℕ) - (x.1 : ℕ)

theorem swap_counts (up : ℕ → ℝ) : Commute (diagonal (count (N := N) (L := L))) (swap up) := by
  ext x y
  rw [diagonal_mul, mul_diagonal, mul_comm]
  unfold swap count
  split_ifs with h h'
  · rw [h.1, h.2]; push_cast; ring
  · rw [h'.1, h'.2]; push_cast; ring
  · simp

/-- **An exchange keeps `Jz + b†b`**: whatever the time, nothing goes between states in which it differs. -/
theorem swap_keeps (up : ℕ → ℝ) (c : ℂ) {x y : Fin (N + 1) × Fin L} (h : count x ≠ count y) : NormedSpace.exp (c • swap up) x y = 0 := by
  have hc : Commute (diagonal (count (N := N) (L := L))) (NormedSpace.exp (c • swap up)) := ((swap_counts up).smul_right c).exp_right
  have := congrFun (congrFun hc.eq x) y
  rw [diagonal_mul, mul_diagonal, mul_comm] at this
  have : NormedSpace.exp (c • swap up) x y * (count x - count y) = 0 := by rw [mul_sub, this, sub_self]
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h)

/-- **No eigenvalue is beyond `2 max(up) √L`**, by which the lab divides. -/
theorem swap_bound {up : ℕ → ℝ} {top : ℝ} (h0 : ∀ i, 0 ≤ up i) (h1 : ∀ i, up i ≤ top) {l : ℂ} (hl : Module.End.HasEigenvalue (toLin' (swap (N := N) (L := L) up)) l) :
    ‖l‖ ≤ 2 * top * √L := by
  obtain ⟨x, hx⟩ := eigenvalue_mem_ball hl
  have d : swap up x x = 0 := by unfold swap; split_ifs <;> first | omega | rfl
  rw [d, mem_closedBall_zero_iff] at hx
  refine hx.trans ?_
  have t0 : 0 ≤ top := (h0 0).trans (h1 0)
  -- one term down and one up, and no more
  have each : ∀ y ∈ univ.erase x, ‖swap up x y‖ ≤ (if (x.1 : ℕ) = y.1 + 1 ∧ (x.2 : ℕ) = y.2 + 1 then top * √L else 0)
      + (if (y.1 : ℕ) = x.1 + 1 ∧ (y.2 : ℕ) = x.2 + 1 then top * √L else 0) := by
    intro y _
    have small : ∀ i (k : Fin L), ‖((up i * √(k : ℕ) : ℝ) : ℂ)‖ ≤ top * √L := fun i k => by
      rw [Complex.norm_real, norm_eq_abs, abs_of_nonneg (mul_nonneg (h0 i) (sqrt_nonneg _))]
      exact mul_le_mul (h1 i) (sqrt_le_sqrt (by exact_mod_cast k.2.le)) (sqrt_nonneg _) t0
    have p0 : 0 ≤ top * √L := by positivity
    unfold swap
    split_ifs with a b
    · linarith [small x.1 x.2]
    · linarith [small x.1 x.2]
    · linarith [small y.1 y.2]
    · simp
  have lone : ∀ q : Fin (N + 1) × Fin L → Prop, [DecidablePred q] → (∀ y z, q y → q z → y = z) → ∑ y ∈ univ.erase x, (if q y then top * √L else 0) ≤ top * √L := by
    intro q _ hq
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have : #{y ∈ univ.erase x | q y} ≤ 1 := card_le_one.2 fun y hy z hz => hq y z (mem_filter.1 hy).2 (mem_filter.1 hz).2
    calc _ ≤ ((1 : ℕ) : ℝ) * (top * √L) := by gcongr
      _ = _ := by simp
  calc _ ≤ _ := sum_le_sum each
    _ = _ := sum_add_distrib
    _ ≤ top * √L + top * √L := add_le_add
        (lone _ fun y z a b => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))) (lone _ fun y z a b => Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    _ = _ := by ring

/-! ### Sums on a grid -/

/-- What turns and shrinks in the sum over the waves of the grid. -/
theorem ripples_near {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {f : ℤ → ℂ} (f0 : f 0 = 1) (hf : ∀ n, ‖f n‖ ≤ r ^ n.natAbs) : ‖∑' n, f n - 1‖ ≤ 2 * r / (1 - r) := by
  have g : HasSum (fun n : ℕ => r ^ (n + 1)) (r / (1 - r)) := by
    simpa [pow_succ, div_eq_mul_inv, mul_comm] using (hasSum_geometric_of_lt_one h0 h1).mul_right r
  have b1 : ∀ n : ℕ, ‖f ((n + 1 : ℕ) : ℤ)‖ ≤ r ^ (n + 1) := fun n => hf ((n + 1 : ℕ) : ℤ)
  have b2 : ∀ n : ℕ, ‖f (-((n : ℤ) + 1))‖ ≤ r ^ (n + 1) := fun n => by
    have := hf (-((n : ℤ) + 1))
    rwa [Int.natAbs_neg, show ((n : ℤ) + 1).natAbs = n + 1 by omega] at this
  have s1 : Summable fun n : ℕ => f ((n + 1 : ℕ) : ℤ) := .of_norm_bounded g.summable b1
  have s0 : Summable fun n : ℕ => f (n : ℤ) := (summable_nat_add_iff 1).1 s1
  have s2 : Summable fun n : ℕ => f (-((n : ℤ) + 1)) := .of_norm_bounded g.summable b2
  rw [tsum_of_nat_of_neg_add_one s0 s2, s0.tsum_eq_zero_add]
  have e : f ((0 : ℕ) : ℤ) = 1 := by simpa using f0
  rw [e]
  calc _ = ‖∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) + ∑' n : ℕ, f (-((n : ℤ) + 1))‖ := by congr 1; ring
    _ ≤ r / (1 - r) + r / (1 - r) := (norm_add_le _ _).trans (add_le_add (tsum_of_norm_bounded g b1) (tsum_of_norm_bounded g b2))
    _ = _ := by ring

/-- One wave of the grid: it goes round `n` times in a step. -/
noncomputable def ripple (h w c : ℝ) (n : ℤ) : ℂ := Complex.exp (-(π ^ 2 * w / h ^ 2) * n ^ 2 - 2 * π * n * c / h * Complex.I)

/-- Poisson's sum. -/
theorem grid_ripples {h w : ℝ} (hh : 0 < h) (hw : 0 < w) (c : ℝ) :
    (∑' n : ℤ, Complex.exp (-((h * n - c) ^ 2 / w))) = 1 / ((h ^ 2 / (π * w) : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ∑' n, ripple h w c n := by
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have t := Complex.tsum_exp_neg_quadratic (a := ((h ^ 2 / (π * w) : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; positivity) (h * c / (π * w))
  have l : ∀ n : ℤ, Complex.exp (-((h * n - c) ^ 2 / w))
      = Complex.exp (-(c ^ 2 / w)) * Complex.exp (-π * ((h ^ 2 / (π * w) : ℝ) : ℂ) * n ^ 2 + 2 * π * (h * c / (π * w)) * n) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have r : ∀ n : ℤ, ripple h w c n = Complex.exp (-(c ^ 2 / w)) * Complex.exp (-π / ((h ^ 2 / (π * w) : ℝ) : ℂ) * (n + Complex.I * (h * c / (π * w))) ^ 2) := by
    intro n
    rw [ripple, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [tsum_congr l, tsum_congr r, tsum_mul_left, tsum_mul_left, t]
  ring

theorem ripple_small {h w : ℝ} (hw : 0 < w) (c : ℝ) (n : ℤ) : ‖ripple h w c n‖ ≤ exp (-(π ^ 2 * w / h ^ 2)) ^ n.natAbs := by
  have e : -((π : ℂ) ^ 2 * w / h ^ 2) * (n : ℂ) ^ 2 - 2 * π * n * c / h * Complex.I
      = ((-(π ^ 2 * w / h ^ 2) * n ^ 2 : ℝ) : ℂ) + ((-(2 * π * n * c / h) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [ripple, e, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, ← exp_nat_mul]
  refine exp_le_exp.2 ?_
  have a : ((n.natAbs : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : ((n.natAbs : ℤ) : ℝ) ≤ ((n ^ 2 : ℤ) : ℝ) := Int.cast_le.2 (by rw [← Int.natAbs_sq n]; exact Int.le_self_sq _)
    simpa only [Int.cast_natCast, Int.cast_pow] using this
  have : 0 ≤ π ^ 2 * w / h ^ 2 := by positivity
  nlinarith

/-- **A sum in steps of `h` over a Gaussian is its integral**, wherever the middle `c` is, up to a share of `2r/(1 - r)` with `r = exp (-π² w/h²)`. For the vacuum, `w = 1`,
and the lab's step of 0.05 that is less than `10^{-1700}`. -/
theorem grid_gauss {h w : ℝ} (hh : 0 < h) (hw : 0 < w) (c : ℝ) :
    |h * ∑' n : ℤ, exp (-((h * n - c) ^ 2 / w)) - √(π * w)| ≤ √(π * w) * (2 * exp (-(π ^ 2 * w / h ^ 2)) / (1 - exp (-(π ^ 2 * w / h ^ 2)))) := by
  have pA : 0 < h ^ 2 / (π * w) := by positivity
  have r1 : exp (-(π ^ 2 * w / h ^ 2)) < 1 := by rw [exp_lt_one_iff]; exact neg_lt_zero.2 (by positivity)
  have near := ripples_near (exp_nonneg (-(π ^ 2 * w / h ^ 2))) r1 (f := ripple h w c) (by simp [ripple]) (ripple_small hw c)
  have root : h * (1 / √(h ^ 2 / (π * w))) = √(π * w) := by
    rw [sqrt_div (sq_nonneg h), sqrt_sq hh.le]; field_simp
  have key : ((h * ∑' n : ℤ, exp (-((h * n - c) ^ 2 / w)) - √(π * w) : ℝ) : ℂ) = (√(π * w) : ℝ) * (∑' n, ripple h w c n - 1) := by
    have t := grid_ripples hh hw c
    rw [show ((h ^ 2 / (π * w) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(h ^ 2 / (π * w)) : ℝ) : ℂ) by rw [sqrt_eq_rpow, Complex.ofReal_cpow pA.le]; norm_num] at t
    push_cast at t ⊢
    rw [t, ← mul_assoc]
    have e := congrArg (fun x : ℝ => (x : ℂ)) root
    push_cast at e
    rw [e]
    ring
  rw [← norm_eq_abs, ← Complex.norm_real, key, norm_mul, Complex.norm_real, norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left near (sqrt_nonneg _)

end QMKitChecks.MeterSwap
