/-
Three things that were left over in the library: `lattice.zener`, `fisher` in `spin.squeezing`, and the whole of `eraser.Slits.total`.
-/
import QMKitChecks.SpinTwist
import QMKitChecks.PathTail
import QMKitChecks.Records
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The share that crosses a gap, the best direction of a spin, and all of a screen

* `two_waves` : at the edge of the zone two plane waves of a lattice have the same kinetic energy. Near there the lattice of the code joins them by `depth/4`,
  their two levels are `√(D² + (depth/2)²)` apart, where `D` is the difference of their kinetic energies, and the least distance is `depth/2`.
* `lines_part` : under a constant force `D` grows as `2πħ|F|/(md) · t`, exactly evenly.
* `zener_eq` : so `zener` is Landau and Zener's `e^{−2πa²/ħv}` for that pace `v`, and for a coupling `a` of half of `gap`.
* `weak_coupling` : `2πa²/ħv` is what the Schrödinger equation gives, to the first order in the share that leaves its line: the square of `(a/ħ) ∫ e^{ivt²/2ħ}
  dt` over all times.
* `fisher_most`, `fisher_reached` : `fisher` is the largest of `4 Var(J_d)/n` over all directions `d`, and one of them has it.
* `total_adds` : `total` adds up to 1 over the whole screen, and so does `joint` over the screen and the two answers of the partner (`joint_adds`).

Not here: that the share is `e^{−2πa²/ħv}` for a coupling of any strength. That is Landau and Zener's own result. It needs the parabolic cylinder functions,
or the equation continued to complex times, and Mathlib has neither. In the code `gap` is that of 25 waves and not of two, so that `zener` is the formula for
two straight lines with the true gap between them. How good that is in a deep lattice is not said here.
-/

namespace QMKitChecks.Zener

open Real MeasureTheory Filter Topology
open scoped FourierTransform

/-! ### Two waves at the edge of the zone -/

/-- `zener(force)`. -/
noncomputable def zener (gap m d ħ F : ℝ) : ℝ := exp (-gap ^ 2 * m * d / (4 * ħ ^ 2 * |F|))

/-- The kinetic energy of the wave `q`, as `_solve` has it on its diagonal. -/
noncomputable def kinetic (m ħ q : ℝ) : ℝ := (ħ * q) ^ 2 / (2 * m)

/-- What of the matrix in `_solve` belongs to the waves `k` and `k − 2π/d`. -/
noncomputable def two (depth d m ħ k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![kinetic m ħ k + depth / 2, -(depth / 4); -(depth / 4), kinetic m ħ (k - 2 * π / d) + depth / 2]

/-- How far apart the kinetic energies of the two are. -/
noncomputable def split (d m ħ k : ℝ) : ℝ := kinetic m ħ k - kinetic m ħ (k - 2 * π / d)

/-- The levels of the two waves: their middle, and as far above and below it. -/
noncomputable def levels (depth d m ħ k : ℝ) (side : ℝ) : ℝ :=
  (kinetic m ħ k + kinetic m ħ (k - 2 * π / d)) / 2 + depth / 2 + side * √(split d m ħ k ^ 2 + (depth / 2) ^ 2) / 2

/-- **The two levels near the edge of the zone** are the zeros of the characteristic polynomial. They are `√(D² + (depth/2)²)` apart: `depth/2` at `k = π/d`,
where the two waves run equally fast, and nowhere less. -/
theorem two_waves {depth : ℝ} (hV : 0 ≤ depth) (d m ħ k E : ℝ) :
    ((two depth d m ħ k - Matrix.diagonal fun _ => E).det = 0 ↔ E = levels depth d m ħ k 1 ∨ E = levels depth d m ħ k (-1)) ∧
      levels depth d m ħ (π / d) 1 - levels depth d m ħ (π / d) (-1) = depth / 2 ∧ depth / 2 ≤ levels depth d m ħ k 1 - levels depth d m ħ k (-1) := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ split d m ħ k ^ 2 + (depth / 2) ^ 2)
  refine ⟨?_, ?_, ?_⟩
  · have e : (two depth d m ħ k - Matrix.diagonal fun _ => E).det = (E - levels depth d m ħ k 1) * (E - levels depth d m ħ k (-1)) := by
      rw [Matrix.det_fin_two]
      simp only [two, levels, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide), Matrix.diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide)]
      have : split d m ħ k = kinetic m ħ k - kinetic m ħ (k - 2 * π / d) := rfl
      rw [this] at hs ⊢
      linear_combination hs / 4
    rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  · have h0 : split d m ħ (π / d) = 0 := by rw [split, kinetic, kinetic, show π / d - 2 * π / d = -(π / d) by ring]; ring
    simp only [levels, h0]
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by positivity)]; ring
  · have h : depth / 2 ≤ √(split d m ħ k ^ 2 + (depth / 2) ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (split d m ħ k)])
    simp only [levels]; linarith

/-- Under the force `F` the crystal momentum is `π/d + Ft/ħ`, `t` after the edge. **The two straight lines part evenly**, at the pace `2πħF/(md)`, and without
a term in `t²`, however strong the force is. -/
theorem lines_part {d m ħ : ℝ} (hd : d ≠ 0) (hm : m ≠ 0) (hħ : ħ ≠ 0) (F t : ℝ) : split d m ħ (π / d + F * t / ħ) = 2 * π * ħ * F / (m * d) * t := by
  simp only [split, kinetic]; field_simp; ring

/-- Landau and Zener's share that stays on its line, for two lines that part at the pace `v` and are joined by `a`. -/
noncomputable def landauZener (a v ħ : ℝ) : ℝ := exp (-(2 * π * a ^ 2 / (ħ * v)))

/-- **`zener` is Landau and Zener's formula** for lines that part at the pace of `lines_part`, with half of `gap` for what joins them, as in `two_waves`. -/
theorem zener_eq {m d ħ F : ℝ} (hm : 0 < m) (hd : 0 < d) (hħ : 0 < ħ) (hF : F ≠ 0) (gap : ℝ) :
    zener gap m d ħ F = landauZener (gap / 2) (2 * π * ħ * |F| / (m * d)) ħ := by
  have := abs_pos.2 hF
  rw [zener, landauZener]; congr 1; field_simp; ring

/-- It is a chance, and a harder push makes it larger. -/
theorem zener_grows {gap m d ħ F F' : ℝ} (hm : 0 < m) (hd : 0 < d) (hħ : 0 < ħ) (hF : 0 < |F|) (h : |F| ≤ |F'|) :
    0 < zener gap m d ħ F ∧ zener gap m d ħ F ≤ zener gap m d ħ F' ∧ zener gap m d ħ F' ≤ 1 := by
  have hF' := hF.trans_le h
  refine ⟨exp_pos _, exp_le_exp.2 ?_, exp_le_one_iff.2 ?_⟩
  · rw [neg_mul, neg_mul, neg_div, neg_div, neg_le_neg_iff]; gcongr
  · rw [neg_mul, neg_mul, neg_div, Left.neg_nonpos_iff]; positivity

/-- **The exponent at weak coupling.** The state that starts on one line gets the amplitude `(a/ħ) ∫ e^{ivt²/2ħ} dt` on the other one, to the first order in
`a`. From `−T` to `T` its square tends to `2πa²/ħv`, by which `landauZener` leaves 1. -/
theorem weak_coupling {v ħ : ℝ} (hv : 0 < v) (hħ : 0 < ħ) (a : ℝ) :
    Tendsto (fun T : ℝ => ‖(a / ħ : ℝ) * (2 * ∫ t in (0 : ℝ)..T, Paths.osc (-((v / (2 * ħ) : ℝ) * Complex.I)) t)‖ ^ 2) atTop (𝓝 (2 * π * a ^ 2 / (ħ * v))) := by
  have hc : 0 < v / (2 * ħ) := by positivity
  have h1 : Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, Paths.osc (-((v / (2 * ħ) : ℝ) * Complex.I)) t) atTop
      (𝓝 ((π / (-((v / (2 * ħ) : ℝ) * Complex.I))) ^ (1 / 2 : ℂ) / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ((eventually_gt_atTop 0).mono fun T hT => Paths.fresnel hc hT) ?_
    exact tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hc)
  refine (((h1.const_mul 2).const_mul ((a / ħ : ℝ) : ℂ)).norm.pow 2).congr' .rfl |>.trans (le_of_eq ?_)
  congr 1
  rw [Paths.root_eq hc, norm_mul, norm_mul, norm_div, norm_mul, show (π : ℂ) / 4 * Complex.I = ((π / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), Complex.norm_ofNat, mul_one,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
  field_simp

/-! ### The best direction of a spin -/

section Fisher
open Matrix

/-- `fisher`: the largest eigenvalue of a symmetric matrix of three rows. -/
noncomputable def fisher {V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V.IsHermitian) : ℝ := Finset.univ.sup' Finset.univ_nonempty hV.eigenvalues

/-- Along no direction is a symmetric matrix larger than its largest eigenvalue, and along one it is as large. -/
theorem fisher_top {V : Matrix (Fin 3) (Fin 3) ℝ} (hV : V.IsHermitian) :
    (∀ d : Fin 3 → ℝ, d ⬝ᵥ d = 1 → d ⬝ᵥ V *ᵥ d ≤ fisher hV) ∧ ∃ d : Fin 3 → ℝ, d ⬝ᵥ d = 1 ∧ d ⬝ᵥ V *ᵥ d = fisher hV := by
  constructor
  · intro d hd
    set U : Matrix (Fin 3) (Fin 3) ℝ := (hV.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
    have hU : U * Uᵀ = 1 := Unitary.coe_mul_star_self hV.eigenvectorUnitary
    have hs : V = U * diagonal hV.eigenvalues * Uᵀ := by
      have := hV.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    set y := Uᵀ *ᵥ d
    have h1 : y ⬝ᵥ y = 1 := by
      rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hU, one_mulVec, hd]
    have h2 : d ⬝ᵥ V *ᵥ d = ∑ i, hV.eigenvalues i * (y i * y i) := by
      conv_lhs => rw [hs]
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
    rw [h2, ← mul_one (fisher hV), ← h1, dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (Finset.le_sup' _ hi) (mul_self_nonneg _)
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hV.eigenvalues
    have h1 : (hV.eigenvectorBasis i).ofLp ⬝ᵥ (hV.eigenvectorBasis i).ofLp = 1 := by
      have := hV.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at this
      rw [← this, dotProduct]; exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    refine ⟨_, h1, ?_⟩
    rw [hV.mulVec_eigenvectorBasis, dotProduct_smul, h1, smul_eq_mul, mul_one]; exact hi.symm

/-- `spread` is symmetric. -/
theorem spread_symmetric (n : ℕ) (ψ : ℕ → ℂ) : (of (Twist.momentsSpread n ψ)).IsHermitian := by
  ext i j; simp only [conjTranspose_apply, of_apply, star_trivial, Twist.momentsSpread]; ring

/-- The spin along a direction. -/
noncomputable def along (n : ℕ) (d : Fin 3 → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ∑ i, (d i : ℂ) • Twist.J n i

/-- The variance of a matrix in a state. -/
noncomputable def variance {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : ℝ := (star v ⬝ᵥ (A * A) *ᵥ v).re - (star v ⬝ᵥ A *ᵥ v).re ^ 2

/-- What `spread` has along a direction is the variance of the spin along it, over `n/4`. -/
theorem spread_along (n : ℕ) (ψ : ℕ → ℂ) (h : ∑ k ∈ Finset.range (n + 1), ‖ψ k‖ ^ 2 ≠ 0) (d : Fin 3 → ℝ) :
    d ⬝ᵥ of (Twist.momentsSpread n ψ) *ᵥ d = 4 * variance (along n d) (Twist.vec n (Twist.normed n ψ)) / n := by
  set v := Twist.vec n (Twist.normed n ψ)
  let ev : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun M => (star v ⬝ᵥ M *ᵥ v).re
      map_add' := fun M N => by rw [add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := fun r M => by rw [smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]; rfl }
  have e : ∀ i j, Twist.momentsSpread n ψ i j = ((ev (Twist.J n i * Twist.J n j) + ev (Twist.J n j * Twist.J n i)) / 2 - ev (Twist.J n i) * ev (Twist.J n j)) / (n / 4) := by
    intro i j
    rw [← map_add]; exact (Twist.moments_eq n ψ h i j).2
  have h1 : along n d = ∑ i, d i • Twist.J n i := Finset.sum_congr rfl fun i _ => by ext; simp
  have h2 : variance (along n d) v = ev (along n d * along n d) - ev (along n d) ^ 2 := rfl
  rw [h2, h1, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, map_add, map_smul, smul_eq_mul, dotProduct, mulVec, of_apply, e, Fin.sum_univ_three]
  ring

/-- **`fisher` is the largest of `4 Var(J_d)/n` over all directions `d`**, which is the quantum Fisher information of a pure state about the angle of a turn
round `d`, over `n`. -/
theorem fisher_most (n : ℕ) (ψ : ℕ → ℂ) (h : ∑ k ∈ Finset.range (n + 1), ‖ψ k‖ ^ 2 ≠ 0) {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    4 * variance (along n d) (Twist.vec n (Twist.normed n ψ)) / n ≤ fisher (spread_symmetric n ψ) := by
  rw [← spread_along n ψ h]; exact (fisher_top _).1 d hd

/-- And some direction has it. -/
theorem fisher_reached (n : ℕ) (ψ : ℕ → ℂ) (h : ∑ k ∈ Finset.range (n + 1), ‖ψ k‖ ^ 2 ≠ 0) :
    ∃ d : Fin 3 → ℝ, d ⬝ᵥ d = 1 ∧ 4 * variance (along n d) (Twist.vec n (Twist.normed n ψ)) / n = fisher (spread_symmetric n ψ) := by
  obtain ⟨d, h1, h2⟩ := (fisher_top (spread_symmetric n ψ)).2
  exact ⟨d, h1, by rw [← spread_along n ψ h]; exact h2⟩

end Fisher

/-! ### All of a screen -/

section Screen
open Complex (I)

/-- A triangle from −1 to 1 of height 1. Its Fourier transform is the square of a sinc. -/
noncomputable def tent (x : ℝ) : ℂ := (max 0 (1 - |x|) : ℝ)

lemma tent_continuous : Continuous tent := by unfold tent; fun_prop

lemma tent_zero {x : ℝ} (h : x ∉ Set.Ioc (-1 : ℝ) 1) : tent x = 0 := by
  have : 1 ≤ |x| := by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at h
    rcases h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [tent, max_eq_left (by linarith), Complex.ofReal_zero]

lemma tent_integrable : Integrable tent := by
  refine (tent_continuous.integrable_of_hasCompactSupport ?_)
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => tent_zero fun h => hx (Set.Ioc_subset_Icc_self h)

lemma tent_transform {y : ℝ} (hy : y ≠ 0) : 𝓕 tent y = (Real.sinc (π * y) ^ 2 : ℝ) := by
  set c : ℂ := -(2 * π * y : ℝ) * I
  have hc : c ≠ 0 := by simp [c, hy, pi_ne_zero]
  have hE : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (c * x)) (Complex.exp (c * x) * c) x := fun x => by
    have := (((hasDerivAt_id x).ofReal_comp).const_mul c).cexp
    simpa using this
  have h1 : ∫ x in (0 : ℝ)..1, (1 - (x : ℂ)) * Complex.exp (c * x) = Complex.exp c / c ^ 2 - 1 / c - 1 / c ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => ((1 - (x : ℂ)) / c + 1 / c ^ 2) * Complex.exp (c * x))]
    · simp; field_simp; ring
    · intro x _
      refine (((((hasDerivAt_id x).ofReal_comp).const_sub 1).div_const c |>.add_const (1 / c ^ 2)).mul (hE x)).congr_deriv ?_
      simp; field_simp; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h2 : ∫ x in (-1 : ℝ)..0, (1 + (x : ℂ)) * Complex.exp (c * x) = 1 / c - 1 / c ^ 2 + Complex.exp (-c) / c ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => ((1 + (x : ℂ)) / c - 1 / c ^ 2) * Complex.exp (c * x))]
    · simp; field_simp
    · intro x _
      refine (((((hasDerivAt_id x).ofReal_comp).const_add 1).div_const c |>.sub_const (1 / c ^ 2)).mul (hE x)).congr_deriv ?_
      simp; field_simp; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h3 : 𝓕 tent y = ∫ x in (-1 : ℝ)..1, tent x * Complex.exp (c * x) := by
    rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le (by norm_num),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1 : ℝ) 1)]
    · refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
      simp only [smul_eq_mul, c]; rw [mul_comm]; congr 2; push_cast; ring
    · intro x hx; rw [tent_zero hx, smul_zero]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => tent x * Complex.exp (c * x)) volume a b := fun a b =>
    Continuous.intervalIntegrable (tent_continuous.mul (by fun_prop)) _ _
  rw [h3, ← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0) (hi 0 1)]
  have e1 : ∫ x in (-1 : ℝ)..0, tent x * Complex.exp (c * x) = ∫ x in (-1 : ℝ)..0, (1 + (x : ℂ)) * Complex.exp (c * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [tent]; rw [abs_of_nonpos hx.2, max_eq_right (by linarith [hx.1])]; push_cast; ring
  have e2 : ∫ x in (0 : ℝ)..1, tent x * Complex.exp (c * x) = ∫ x in (0 : ℝ)..1, (1 - (x : ℂ)) * Complex.exp (c * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    simp only [tent]; rw [abs_of_nonneg hx.1, max_eq_right (by linarith [hx.2])]; push_cast; ring
  rw [e1, e2, h1, h2]
  have h4 : Complex.exp c + Complex.exp (-c) = ((2 * Real.cos (2 * (π * y)) : ℝ) : ℂ) := by
    have := Complex.two_cos ((2 * (π * y) : ℝ) : ℂ)
    push_cast; push_cast at this; rw [this, add_comm]; congr 2 <;> simp only [c] <;> push_cast <;> ring
  have h5 : c ^ 2 = ((-(2 * (π * y)) ^ 2 : ℝ) : ℂ) := by
    simp only [c]; rw [mul_pow, Complex.I_sq]; push_cast; ring
  have hy' : π * y ≠ 0 := mul_ne_zero pi_ne_zero hy
  calc _ = (Complex.exp c + Complex.exp (-c) - 2) / c ^ 2 := by ring
    _ = _ := by
      rw [h4, h5, Real.sinc_of_ne_zero hy', ← Complex.ofReal_ofNat, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_inj, Real.cos_two_mul,
          div_pow, Real.sin_sq]
      field_simp; ring

lemma sinc_sq_integrable : Integrable fun y : ℝ => Real.sinc (π * y) ^ 2 := by
  have h : Integrable fun y : ℝ => Real.sinc y ^ 2 := by
    refine (integrable_inv_one_add_sq.const_mul 2).mono' (Real.continuous_sinc.pow 2).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have h1 : Real.sinc y ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sinc_le_one y
    have h2 : (y * Real.sinc y) ^ 2 ≤ 1 := by
      by_cases hy : y = 0
      · simp [hy]
      · rw [Real.sinc_of_ne_zero hy, mul_div_cancel₀ _ hy]; exact Real.sin_sq_le_one y
    nlinarith
  exact h.comp_mul_left' pi_ne_zero

/-- **All of a squared sinc is 1.** -/
theorem sinc_sq_whole : ∫ y : ℝ, Real.sinc (π * y) ^ 2 = 1 := by
  have ae : 𝓕 tent =ᵐ[volume] fun y => ((Real.sinc (π * y) ^ 2 : ℝ) : ℂ) := by
    filter_upwards [(measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ)) : ∀ᵐ y ∂volume, y ∉ ({0} : Set ℝ))] with y hy
    exact tent_transform hy
  have h := tent_integrable.fourierInv_fourier_eq (sinc_sq_integrable.ofReal.congr ae.symm) (v := 0) tent_continuous.continuousAt
  rw [Real.fourierInv_eq', integral_congr_ae (g := fun y => ((Real.sinc (π * y) ^ 2 : ℝ) : ℂ))] at h
  · rw [integral_complex_ofReal] at h
    have : tent 0 = ((1 : ℝ) : ℂ) := by simp [tent]
    rw [this] at h; exact Complex.ofReal_injective h
  · filter_upwards [ae] with y hy
    rw [hy]; simp

/-- **`total` adds up to 1 over the whole screen.** -/
theorem total_adds {width wavelength distance : ℝ} (hw : 0 < width) (hl : 0 < wavelength) (hd : 0 < distance) :
    ∫ x : ℝ, Records.total width wavelength distance x = 1 := by
  have hs : 0 < width / (wavelength * distance) := by positivity
  simp only [Records.total]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y => Real.sinc (π * y) ^ 2), sinc_sq_whole, abs_of_pos (inv_pos.2 hs), smul_eq_mul, mul_one,
      mul_inv_cancel₀ hs.ne']

/-- So the chances of `joint`, over the screen and both answers of the partner, add up to 1 as well. -/
theorem joint_adds {separation width wavelength distance : ℝ} (hw : 0 < width) (hl : 0 < wavelength) (hd : 0 < distance) (theta phase coherence : ℝ) :
    ∫ x : ℝ, ((Records.joint separation width wavelength distance x theta phase coherence).1
      + (Records.joint separation width wavelength distance x theta phase coherence).2) = 1 := by
  rw [← total_adds hw hl hd]
  congr 1; funext x; simp only [Records.joint]; ring

end Screen

end QMKitChecks.Zener
