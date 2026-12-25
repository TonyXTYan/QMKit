/-
QMKit's `evolve1d` against the Schrödinger equation on a ring, not only against the grid's own.
-/
import QMKitChecks.StepError
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The time step against the Schrödinger equation

A grid is periodic, so what it stands for is a ring of length `L`. A wave on it is a Fourier series, `ψ(t, x) = Σ_k c_k(t) e^{ik dk x}` over all whole `k` (`wave`).
The grid keeps `n` of these waves, those from `-n/2` up to `n/2`, and takes every other one for the one of them that looks the same at its points (`seen`).

* `grid_kinetic` : for the waves it keeps, the kinetic energy of the grid is right, without error. What it gets wrong at a point is at most
  `ħ²dk²/2m Σ k² |c_k|` over the waves that it does not keep.
* `samples_error` : so the exact motion of the grid stays with a solution of the Schrödinger equation, but for `T ħdk²/2m · ε √n` in the length `√Σ|ψ|²`, if that sum is at
  most `ε` all along. For a smooth wave that falls faster than any power of `dx`.
* `evolve1d_continuum` : and the loop of the code is off by that and by the error of its time step.
* `wave_curve` : the series with `ħ²k²dk²/2m` is `-ħ²ψ''/2m`, as it should be.

That the Schrödinger equation has a solution whose Fourier series falls off like that is taken for granted. It does in a smooth potential, from a smooth start.
-/

namespace QMKitChecks

open Complex Finset Matrix
open scoped Real Matrix.Norms.L2Operator

attribute [local instance] matrixReal matrixRat matrixComplete

namespace Grid

variable (g : Grid)

/-- The wave number `k` as the grid sees it. -/
def seen (n : ℕ) (k : ℤ) : ℤ := freq n (k % n).toNat

lemma seen_eq {n : ℕ} (hn : 0 < n) (k : ℤ) : (n : ℤ) ∣ k - seen n k ∧ |seen n k| ≤ |k| ∧ (-((n / 2 : ℕ) : ℤ) ≤ k → k < n - (n / 2 : ℕ) → seen n k = k) := by
  have hn' : (n : ℤ) ≠ 0 := by omega
  have h0 := Int.emod_nonneg k hn'
  have h1 := Int.emod_lt_of_pos k (b := n) (by omega)
  have hlt : (k % n).toNat < n := by omega
  have hd : (n : ℤ) ∣ k - seen n k := by
    have h2 : (n : ℤ) ∣ k - k % n := Int.dvd_self_sub_emod
    unfold seen freq
    split_ifs with h
    · rwa [Int.toNat_of_nonneg h0]
    · rw [Int.toNat_of_nonneg h0, show k - (k % n - n) = k - k % n + n by ring]; exact dvd_add h2 (dvd_refl _)
  obtain ⟨hl, hu⟩ := freq_mem hlt
  change -((n / 2 : ℕ) : ℤ) ≤ seen n k at hl
  change seen n k < _ at hu
  obtain ⟨q, hq⟩ := hd
  have hq' : k = seen n k + n * q := by linarith
  refine ⟨⟨q, hq⟩, ?_, fun h2 h3 => ?_⟩
  · rcases lt_trichotomy q 0 with h | h | h
    · have : (n : ℤ) * q ≤ -n := by nlinarith
      rw [abs_le]; constructor <;> cases abs_cases k <;> omega
    · rw [h, mul_zero, add_zero] at hq'; rw [← hq']
    · have : (n : ℤ) ≤ n * q := by nlinarith
      rw [abs_le]; constructor <;> cases abs_cases k <;> omega
  · rcases lt_trichotomy q 0 with h | h | h
    · have : (n : ℤ) * q ≤ -n := by nlinarith
      omega
    · rw [h, mul_zero, add_zero] at hq'; exact hq'.symm
    · have : (n : ℤ) ≤ n * q := by nlinarith
      omega

/-- `e^{ik dk x}`. -/
noncomputable def mode (k : ℤ) (x : ℝ) : ℂ := exp (I * ((k * g.dk : ℝ) : ℂ) * x)

lemma mode_norm (k : ℤ) (x : ℝ) : ‖g.mode k x‖ = 1 := by
  rw [mode, show I * ((k * g.dk : ℝ) : ℂ) * x = ((k * g.dk * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

/-- The grid's kinetic energy of a wave is that of the wave it takes it for. -/
lemma kinetic_mode (w : Fin g.n → ℝ) (k : ℤ) (E : ℝ) (hE : ∀ b : Fin g.n, (b : ℤ) = k % g.n → w b = E) :
    (idftM g.n * diagonal (fun b => (w b : ℂ)) * dftM g.n) *ᵥ (fun j => g.mode k (g.x j)) = fun j => (E : ℂ) * g.mode k (g.x j) := by
  have hn := g.n_pos.ne'
  have hn' : (g.n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hL : (g.L : ℂ) ≠ 0 := by exact_mod_cast g.L_pos.ne'
  have hnz : (g.n : ℤ) ≠ 0 := by exact_mod_cast hn
  let b0 : Fin g.n := ⟨(k % g.n).toNat, by have h0 := Int.emod_nonneg k hnz; have h1 := Int.emod_lt_of_pos k (b := g.n) (by have := g.n_pos; omega); omega⟩
  have hb0 : ((b0 : ℕ) : ℤ) = k % g.n := Int.toNat_of_nonneg (Int.emod_nonneg k hnz)
  have split : ∀ j : Fin g.n, g.mode k (g.x j) = g.mode k g.x₀ * exp (2 * π * I * (j : ℕ) * (b0 : ℕ) / g.n) := fun j => by
    have e : g.mode k (g.x j) = g.mode k g.x₀ * exp (2 * π * I * ((j : ℕ) * k : ℤ) / g.n) := by
      rw [mode, mode, ← exp_add]; congr 1
      simp only [x, dx, dk]; push_cast; field_simp
    have hd : (g.n : ℤ) ∣ ((j : ℕ) : ℤ) * k - ((j : ℕ) : ℤ) * ((b0 : ℕ) : ℤ) := by
      rw [← mul_sub, hb0]; exact Dvd.dvd.mul_left Int.dvd_self_sub_emod _
    rw [e, exp_two_pi_congr hn hd]; congr 2; push_cast; ring
  have ht : ∀ b, dft (fun j => g.mode k (g.x j)) b = if b0 = b then g.n * g.mode k g.x₀ else 0 := fun b => by
    simp only [dft, split, mul_assoc (g.mode k g.x₀)]
    rw [← Finset.mul_sum, sum_rows hn]
    split_ifs <;> ring
  rw [← mulVec_mulVec, ← mulVec_mulVec, dftM_mulVec, idftM_mulVec]
  funext j
  simp only [idft, mulVec_diagonal, ht, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hE b0 hb0, split]
  field_simp

/-! ### Fourier series -/

/-- The wave with the coefficients `c`. -/
noncomputable def wave (c : ℤ → ℂ) (x : ℝ) : ℂ := ∑' k, c k * g.mode k x

/-- Its kinetic energy density, `-ħ²ψ''/2m`: see `wave_curve`. -/
noncomputable def kin (m ħ : ℝ) (c : ℤ → ℂ) (x : ℝ) : ℂ := ∑' k : ℤ, ((ħ ^ 2 * (k * g.dk) ^ 2 / (2 * m) : ℝ) : ℂ) * (c k * g.mode k x)

/-- What the waves add up to that the grid does not keep: `k² |c_k|` outside `-n/2 ≤ k < n/2`. -/
noncomputable def lost (n : ℕ) (c : ℤ → ℂ) (k : ℤ) : ℝ := if -((n / 2 : ℕ) : ℤ) ≤ k ∧ k < n - (n / 2 : ℕ) then 0 else (k : ℝ) ^ 2 * ‖c k‖

lemma lost_nonneg (n : ℕ) (c : ℤ → ℂ) (k : ℤ) : 0 ≤ lost n c k := by rw [lost]; split_ifs <;> positivity

lemma lost_le (n : ℕ) (c : ℤ → ℂ) (k : ℤ) : lost n c k ≤ (k : ℝ) ^ 2 * ‖c k‖ := by rw [lost]; split_ifs; exacts [by positivity, le_rfl]

variable {c : ℤ → ℂ} (hc : Summable fun k : ℤ => (k : ℝ) ^ 2 * ‖c k‖)
include hc

lemma summable_plain : Summable fun k : ℤ => ‖c k‖ := by
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => (k : ℝ) ^ 2 * ‖c k‖) hc ?_
  have : ({0} : Set ℤ)ᶜ ∈ Filter.cofinite := (Set.finite_singleton _).compl_mem_cofinite
  filter_upwards [this] with k hk
  rw [norm_norm]
  have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : 1 ≤ k ^ 2 := by have := sq_nonneg k; have : k ^ 2 ≠ 0 := pow_ne_zero _ hk; omega
    exact_mod_cast this
  exact le_mul_of_one_le_left (norm_nonneg _) h1

lemma summable_wave (x : ℝ) : Summable fun k : ℤ => c k * g.mode k x :=
  Summable.of_norm (by simpa only [norm_mul, mode_norm, mul_one] using summable_plain hc)

lemma summable_weight {w : ℤ → ℝ} {C : ℝ} (hw : ∀ k, |w k| ≤ C * (k : ℝ) ^ 2) (x : ℝ) : Summable fun k : ℤ => (w k : ℂ) * (c k * g.mode k x) := by
  refine Summable.of_norm_bounded (g := fun k : ℤ => C * ((k : ℝ) ^ 2 * ‖c k‖)) (hc.mul_left C) fun k => ?_
  rw [norm_mul, norm_mul, mode_norm, mul_one, norm_real, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw k) (norm_nonneg _)

/-- **`kin` is `-ħ²ψ''/2m`**: the wave has a slope everywhere, and that has one too. -/
theorem wave_curve {m ħ : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) :
    ∃ s : ℝ → ℂ, ∀ x, HasDerivAt (g.wave c) (s x) x ∧ HasDerivAt s (-(2 * m / ħ ^ 2 : ℝ) * g.kin m ħ c x) x := by
  have d0 : ∀ (k : ℤ) (x : ℝ), HasDerivAt (g.mode k) (I * ((k * g.dk : ℝ) : ℂ) * g.mode k x) x := fun k x => by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x := by have := HasDerivAt.ofReal_comp (hasDerivAt_id' x); rwa [ofReal_one] at this
    have h2 := h1.const_mul (I * ((k * g.dk : ℝ) : ℂ))
    rw [mul_one] at h2
    have h3 := HasDerivAt.comp (h := fun u : ℝ => I * ((k * g.dk : ℝ) : ℂ) * (u : ℂ)) (h₂ := Complex.exp) x (Complex.hasDerivAt_exp _) h2
    refine h3.congr_deriv ?_
    rw [mode]; ring
  have n1 : ∀ k : ℤ, ‖(I * ((k * g.dk : ℝ) : ℂ))‖ = |(k : ℝ)| * g.dk := fun k => by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos g.dk_pos]
  have up : ∀ k : ℤ, |(k : ℝ)| ≤ (k : ℝ) ^ 2 := fun k => by
    have : |k| ≤ k ^ 2 := by
      rcases eq_or_ne k 0 with h | h
      · simp [h]
      · rw [← sq_abs]; have := Int.one_le_abs h; nlinarith
    exact_mod_cast this
  let s : ℝ → ℂ := fun x => ∑' k : ℤ, c k * (I * ((k * g.dk : ℝ) : ℂ) * g.mode k x)
  refine ⟨s, fun x => ⟨?_, ?_⟩⟩
  · refine hasDerivAt_tsum (u := fun k : ℤ => g.dk * ((k : ℝ) ^ 2 * ‖c k‖)) (hc.mul_left _) (fun k y => (d0 k y).const_mul (c k)) (fun k y => ?_) (g.summable_wave hc 0) x
    rw [norm_mul, norm_mul, n1, mode_norm, mul_one]
    have := up k
    have h2 := mul_le_mul_of_nonneg_right this (mul_nonneg g.dk_pos.le (norm_nonneg (c k)))
    linarith
  · have h := hasDerivAt_tsum (u := fun k : ℤ => g.dk ^ 2 * ((k : ℝ) ^ 2 * ‖c k‖)) (hc.mul_left _)
      (fun k y => ((d0 k y).const_mul (I * ((k * g.dk : ℝ) : ℂ))).const_mul (c k)) (fun k y => ?_) (y₀ := 0) ?_ x
    · refine h.congr_deriv ?_
      rw [kin, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have h1 : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have h2 : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
      push_cast
      field_simp
      linear_combination (c k * k ^ 2 * g.dk ^ 2 * g.mode k x) * I_sq
    · rw [norm_mul, norm_mul, n1, norm_mul, n1, mode_norm, mul_one]
      refine le_of_eq ?_
      rw [← sq_abs (k : ℝ)]; ring
    · refine Summable.of_norm_bounded (g := fun k : ℤ => g.dk * ((k : ℝ) ^ 2 * ‖c k‖)) (hc.mul_left _) fun k => ?_
      rw [norm_mul, norm_mul, n1, mode_norm, mul_one]
      have h2 := mul_le_mul_of_nonneg_right (up k) (mul_nonneg g.dk_pos.le (norm_nonneg (c k)))
      linarith

/-- **What the grid's kinetic energy gets wrong** comes from the waves that it does not keep. -/
theorem grid_kinetic {m : ℝ} (hm : 0 < m) (ħ : ℝ) (j : Fin g.n) :
    ‖((idftM g.n * diagonal (fun b : Fin g.n => ((ħ ^ 2 * (freq g.n b * g.dk) ^ 2 / (2 * m) : ℝ) : ℂ)) * dftM g.n) *ᵥ fun j => g.wave c (g.x j)) j - g.kin m ħ c (g.x j)‖
      ≤ ħ ^ 2 * g.dk ^ 2 / (2 * m) * ∑' k, lost g.n c k := by
  set M := idftM g.n * diagonal (fun b : Fin g.n => ((ħ ^ 2 * (freq g.n b * g.dk) ^ 2 / (2 * m) : ℝ) : ℂ)) * dftM g.n with hM
  let E : ℤ → ℝ := fun k => ħ ^ 2 * (k * g.dk) ^ 2 / (2 * m)
  have one : ∀ k : ℤ, ∑ i, M j i * g.mode k (g.x i) = (E (seen g.n k) : ℂ) * g.mode k (g.x j) := fun k => by
    have := congrFun (g.kinetic_mode (fun b : Fin g.n => ħ ^ 2 * (freq g.n b * g.dk) ^ 2 / (2 * m)) k (E (seen g.n k)) fun b hb => by
      simp only [E, seen]; rw [← hb, Int.toNat_natCast]) j
    exact this
  have hCw : ∀ k : ℤ, |E (seen g.n k)| ≤ ħ ^ 2 * g.dk ^ 2 / (2 * m) * (k : ℝ) ^ 2 := fun k => by
    have h1 : ((seen g.n k : ℤ) : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have := sq_le_sq.mpr (seen_eq g.n_pos k).2.1
      exact_mod_cast this
    have h2 : 0 ≤ ħ ^ 2 * g.dk ^ 2 / (2 * m) := by positivity
    rw [abs_of_nonneg (by simp only [E]; positivity)]
    calc E (seen g.n k) = ħ ^ 2 * g.dk ^ 2 / (2 * m) * ((seen g.n k : ℤ) : ℝ) ^ 2 := by simp only [E]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
  have hCk : ∀ k : ℤ, |E k| ≤ ħ ^ 2 * g.dk ^ 2 / (2 * m) * (k : ℝ) ^ 2 := fun k => by
    rw [abs_of_nonneg (by simp only [E]; positivity)]; simp only [E]; exact le_of_eq (by ring)
  have s1 := g.summable_weight hc hCw (g.x j)
  have s2 := g.summable_weight hc hCk (g.x j)
  have e : (M *ᵥ fun j => g.wave c (g.x j)) j = ∑' k : ℤ, (E (seen g.n k) : ℂ) * (c k * g.mode k (g.x j)) := by
    simp only [mulVec, dotProduct, wave]
    have : ∀ i, M j i * ∑' k, c k * g.mode k (g.x i) = ∑' k, M j i * (c k * g.mode k (g.x i)) := fun i => tsum_mul_left.symm
    simp only [this]
    rw [← Summable.tsum_finsetSum fun i _ => (g.summable_wave hc (g.x i)).mul_left _]
    refine tsum_congr fun k => ?_
    rw [show (E (seen g.n k) : ℂ) * (c k * g.mode k (g.x j)) = c k * ((E (seen g.n k) : ℂ) * g.mode k (g.x j)) by ring, ← one k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hl : Summable fun k => lost g.n c k := Summable.of_nonneg_of_le (lost_nonneg _ _) (lost_le _ _) hc
  rw [e, kin, ← s1.tsum_sub s2, ← tsum_mul_left]
  refine tsum_of_norm_bounded (hl.mul_left _).hasSum fun k => ?_
  rw [← sub_mul, norm_mul, norm_mul, mode_norm, mul_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, lost]
  split_ifs with h
  · rw [(seen_eq g.n_pos k).2.2 h.1 h.2, sub_self, abs_zero, zero_mul, mul_zero]
  · have h1 := hCw k
    have h3 : 0 ≤ E (seen g.n k) := by simp only [E]; positivity
    have h4 : 0 ≤ E k := by simp only [E]; positivity
    have h5 := hCk k
    rw [abs_of_nonneg h3] at h1
    rw [abs_of_nonneg h4] at h5
    have : |E (seen g.n k) - E k| ≤ ħ ^ 2 * g.dk ^ 2 / (2 * m) * (k : ℝ) ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ ħ ^ 2 * g.dk ^ 2 / (2 * m) * (k : ℝ) ^ 2 * ‖c k‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by ring

end Grid

/-! ### In time -/

section time
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A path that nearly follows `u' = Lu`** stays near `e^{tL}u(0)`: the errors of the slope add up, and no faster, if `e^{tL}` never lengthens anything. -/
theorem drift {L : Matrix ι ι ℂ} (hL : Strang.Contractive L) {u r : ℝ → ι → ℂ} {T ε : ℝ} (hT : 0 ≤ T)
    (hu : ∀ t, 0 ≤ t → t ≤ T → ∀ j, HasDerivAt (fun t => u t j) ((L *ᵥ u t) j + r t j) t) (hr : ∀ t, 0 ≤ t → t ≤ T → len (r t) ≤ ε) :
    len (u T - NormedSpace.exp (T • L) *ᵥ u 0) ≤ T * ε := by
  let W : ℝ → EuclideanSpace ℂ ι := fun s => WithLp.toLp 2 (NormedSpace.exp ((T - s) • L) *ᵥ u s)
  let W' : ℝ → EuclideanSpace ℂ ι := fun s => WithLp.toLp 2 (NormedSpace.exp ((T - s) • L) *ᵥ r s)
  have hW : ∀ s, 0 ≤ s → s ≤ T → HasDerivAt W (W' s) s := fun s h0 h1 => by
    have entry : ∀ i j, HasDerivAt (fun s : ℝ => NormedSpace.exp ((T - s) • L) i j) (-((NormedSpace.exp ((T - s) • L) * L) i j)) s := fun i j => by
      have e := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L (T - s)).scomp s ((hasDerivAt_id s).const_sub T)
      let at' : Matrix ι ι ℂ →ₗ[ℝ] ℂ := { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have := (LinearMap.toContinuousLinearMap at').hasFDerivAt.comp_hasDerivAt s e
      refine this.congr_deriv ?_
      simp only [LinearMap.coe_toContinuousLinearMap', neg_smul, one_smul]
      rfl
    have hp : HasDerivAt (fun s => NormedSpace.exp ((T - s) • L) *ᵥ u s) (NormedSpace.exp ((T - s) • L) *ᵥ r s) s := by
      rw [hasDerivAt_pi]
      intro i
      have := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (entry i j).mul (hu s h0 h1 j)
      refine this.congr_deriv ?_
      have a1 : ∑ j, (NormedSpace.exp ((T - s) • L) * L) i j * u s j = ∑ j, NormedSpace.exp ((T - s) • L) i j * (L *ᵥ u s) j :=
        congrFun (mulVec_mulVec (u s) (NormedSpace.exp ((T - s) • L)) L).symm i
      simp only [mul_add, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      rw [a1, neg_add_cancel_left]; rfl
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι => ℂ).symm.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt s hp
  have hb : ∀ s ∈ Set.Icc 0 T, ‖W' s‖ ≤ ε := fun s hs => by
    rw [← len_eq_norm]
    refine (len_mulVec_le _ _).trans ?_
    calc _ ≤ 1 * len (r s) := mul_le_mul_of_nonneg_right (hL _ (by linarith [hs.2])) (Real.sqrt_nonneg _)
      _ ≤ ε := by rw [one_mul]; exact hr s hs.1 hs.2
  have := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := W) (f' := W') (C := ε)
    (fun s (hs : s ∈ Set.Icc 0 T) => (hW s hs.1 hs.2).hasDerivWithinAt) hb ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩
  rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg hT, mul_comm] at this
  rw [len_eq_norm]
  refine (le_of_eq ?_).trans this
  congr 1
  simp only [W, sub_self, zero_smul, NormedSpace.exp_zero, one_mulVec, sub_zero]
  rfl

end time

namespace Grid
variable (g : Grid)

/-- A solution of the Schrödinger equation on the ring, up to the time `T`: its Fourier coefficients fall off fast enough, and at every point of the grid
`iħ ∂ψ/∂t = -ħ²ψ''/2m + Vψ`. -/
structure Solves (V : Fin g.n → ℝ) (m ħ T : ℝ) (c : ℝ → ℤ → ℂ) : Prop where
  falls : ∀ t, 0 ≤ t → t ≤ T → Summable fun k : ℤ => (k : ℝ) ^ 2 * ‖c t k‖
  moves : ∀ t, 0 ≤ t → t ≤ T → ∀ j, HasDerivAt (fun t => g.wave (c t) (g.x j)) (-(I / ħ) * (g.kin m ħ (c t) (g.x j) + V j * g.wave (c t) (g.x j))) t

variable {g} {V : Fin g.n → ℝ} {m ħ T ε : ℝ} {c : ℝ → ℤ → ℂ}

/-- **The grid's own motion against the Schrödinger equation.** -/
theorem samples_error (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 ≤ T) (h : g.Solves V m ħ T c) (hε : ∀ t, 0 ≤ t → t ≤ T → ∑' k, lost g.n (c t) k ≤ ε) :
    len ((fun j => g.wave (c T) (g.x j)) - NormedSpace.exp (T • ((-(I / ħ)) • g.hamiltonian V m ħ)) *ᵥ fun j => g.wave (c 0) (g.x j))
      ≤ T * (√g.n * (ħ * g.dk ^ 2 / (2 * m) * ε)) := by
  have hskew : star ((-(I / ħ)) • g.hamiltonian V m ħ) = -((-(I / ħ)) • g.hamiltonian V m ħ) := by
    rw [← g.generators_add V m hħ.ne', star_add, star_genX, star_genK, neg_add]
  set M := idftM g.n * diagonal (fun b : Fin g.n => ((ħ ^ 2 * (freq g.n b * g.dk) ^ 2 / (2 * m) : ℝ) : ℂ)) * dftM g.n with hM
  let u : ℝ → Fin g.n → ℂ := fun t j => g.wave (c t) (g.x j)
  refine drift (Strang.contractive_of_skewAdjoint hskew) (u := u) (r := fun t j => (I / ħ) * ((M *ᵥ u t) j - g.kin m ħ (c t) (g.x j))) hT (fun t h0 h1 j => ?_) fun t h0 h1 => ?_
  · refine (h.moves t h0 h1 j).congr_deriv ?_
    rw [smul_mulVec, Pi.smul_apply, hamiltonian, add_mulVec, Pi.add_apply, mulVec_diagonal, smul_eq_mul]
    simp only [u, hM]; ring
  · have hb : ∀ j, ‖(I / ħ) * ((M *ᵥ u t) j - g.kin m ħ (c t) (g.x j))‖ ≤ ħ * g.dk ^ 2 / (2 * m) * ε := fun j => by
      have e1 := g.grid_kinetic (h.falls t h0 h1) hm ħ j
      have e2 := hε t h0 h1
      rw [norm_mul, norm_div, norm_I, norm_real, Real.norm_eq_abs, abs_of_pos hħ]
      calc _ ≤ 1 / ħ * (ħ ^ 2 * g.dk ^ 2 / (2 * m) * ε) := by
            refine mul_le_mul_of_nonneg_left (e1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))) (by positivity)
        _ = _ := by field_simp
    have h0' : 0 ≤ ħ * g.dk ^ 2 / (2 * m) * ε := (norm_nonneg _).trans (hb ⟨0, g.n_pos⟩)
    rw [len, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sumSq]
    calc _ ≤ ∑ _j : Fin g.n, (ħ * g.dk ^ 2 / (2 * m) * ε) ^ 2 := Finset.sum_le_sum fun j _ => by rw [normSq_eq_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (hb j) 2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The loop of the code against the Schrödinger equation**, after `N` steps of `dt`: the error of the time step, and that of the grid. -/
theorem evolve1d_continuum (hm : 0 < m) (hħ : 0 < ħ) {dt : ℝ} (hdt : 0 ≤ dt) (N : ℕ) (h : g.Solves V m ħ (N * dt) c)
    (hε : ∀ t, 0 ≤ t → t ≤ N * dt → ∑' k, lost g.n (c t) k ≤ ε) :
    let A := genX fun j => V j / ħ
    let B := genK fun b : Fin g.n => ħ * (freq g.n b * g.dk) ^ 2 / (2 * m)
    let ψ : ℝ → Fin g.n → ℂ := fun t j => g.wave (c t) (g.x j)
    len ((g.evolve1dStep V m ħ dt)^[N] (ψ 0) - ψ (N * dt))
      ≤ (N * dt) * dt ^ 2 * (‖A * (A * B - B * A) - (A * B - B * A) * A‖ / 24
          + ‖B * (A * B - B * A) - (A * B - B * A) * B‖ / 12) * len (ψ 0) + N * dt * (√g.n * (ħ * g.dk ^ 2 / (2 * m) * ε)) := by
  intro A B ψ
  have e1 := g.evolve1d_error V m hħ.ne' hdt N (ψ 0)
  have e2 := samples_error hm hħ (by positivity) h hε
  rw [len_eq_norm] at e2
  rw [len_eq_norm] at e1 ⊢
  rw [← norm_neg] at e2
  refine (le_of_eq ?_).trans ((norm_add_le _ _).trans (add_le_add e1 e2))
  congr 1
  rw [← WithLp.toLp_neg, ← WithLp.toLp_add]
  congr 1
  simp only [ψ]; abel

end Grid

end QMKitChecks
