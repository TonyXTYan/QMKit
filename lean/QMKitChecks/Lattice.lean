/-
A particle in a sine-squared lattice, `lattice.py` and `lattice` in `js/qmkit.js`: the matrix, what its cut-off costs, the velocity, and the shares of the bands.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import QMKitChecks.GridState

/-!
# Bands from plane waves

In the lattice `V₀ sin²(πx/d)` a state of the crystal momentum `k` is made of the plane waves `k + Gj` with `G = 2π/d`. The code keeps those with `|j| ≤ W`, `W =
12`, and
finds the levels of a matrix with `c(k + Gj)² + 2β` on the diagonal and `−β` beside it, where `c = ħ²/2m` and `β = V₀/4`.

* `on_waves` : on the kept waves that matrix is `−ħ²ψ''/2m + V₀ sin²(πx/d)·ψ` exactly, but for two waves just past the cut-off, of the size `β` times the last
amplitudes.
* `energy_periodic`, `energy_even` : the bands repeat with `G`, and `k` and `−k` have the same energies, at the edges too.
* `more_waves_le` : more waves never raise a level. `cut_off_coarse` : and they lower the level `E` by at most `β²/(cG²(W + ½)² − E)`.

`LatticeBands.lean` has a far smaller bound on the cut-off, the velocity, and what `packet` and `populations` do.
-/

namespace QMKitChecks.Lattice

open Finset Matrix Levels GridError Filter Topology

/-! ### The matrix -/

/-- `_solve`: the diagonal in the order of the code, `j = i − W`. -/
def diagonal (c G β k : ℝ) (W i : ℕ) : ℝ := c * (k + G * ((i : ℝ) - W)) ^ 2 + 2 * β

/-- The matrix whose levels the code finds, for `k` already folded. -/
def ladder (c G β k : ℝ) (W : ℕ) : Matrix (Fin (2 * W + 1)) (Fin (2 * W + 1)) ℝ := chain (diagonal c G β k W) (fun _ => -β) (2 * W + 1)

lemma ladder_symm (c G β k : ℝ) (W : ℕ) : (ladder c G β k W).IsHermitian := chain_symm _ _ _

/-- The energies, lowest band first. -/
noncomputable def energy (c G β k : ℝ) (W : ℕ) (n : Fin (2 * W + 1)) : ℝ := level (ladder_symm c G β k W) n

lemma chain_mulVec (d e : ℕ → ℝ) {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    (chain d e n *ᵥ x) i = d i * x i + e i * pad x (i + 1) + if (i : ℕ) = 0 then 0 else e (i - 1) * pad x (i - 1) := by
  have h : (chain d e n *ᵥ x) i = ∑ j ∈ range n, ((if (i : ℕ) = j then d i else 0) + (if (i : ℕ) + 1 = j then e i else 0) + (if j + 1 = i then e j else 0)) * pad x j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((if (i : ℕ) = j then d i else 0) + (if (i : ℕ) + 1 = j then e i else 0) + (if j + 1 = i then e j else 0)) * pad x j),
      mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by rw [pad_val]; rfl
  have hi := i.isLt
  rw [h]
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · congr 1
    · rw [Finset.sum_ite_eq, ite_eq_left (mem_range.2 hi), pad_val]
    · rw [Finset.sum_ite_eq]
      split_ifs with h1
      · rfl
      · have : (i : ℕ) + 1 = n := by rw [mem_range] at h1; omega
        rw [this, pad_end, mul_zero]
  · split_ifs with h0
    · refine Finset.sum_eq_zero fun j _ => ?_
      rw [ite_eq_right (by omega)]
    · rw [Finset.sum_eq_single_of_mem ((i : ℕ) - 1) (mem_range.2 (by omega)) fun j _ hj => ite_eq_right (by omega), ite_eq_left (by omega)]

/-! ### It is the lattice's Hamiltonian -/

section Waves

open Complex

/-- A sum of the kept waves. -/
noncomputable def field (G k : ℝ) (W : ℕ) (a : Fin (2 * W + 1) → ℝ) (x : ℝ) : ℂ := ∑ i, (a i : ℂ) * cexp (((k + G * ((i : ℕ) - W) : ℝ) * x : ℝ) * I)

private lemma wave_curve (a q x : ℝ) : deriv (deriv fun x : ℝ => (a : ℂ) * cexp ((q * x : ℝ) * I)) x = -((q ^ 2 : ℝ) : ℂ) * (a * cexp ((q * x : ℝ) * I)) := by
  have h : ∀ x : ℝ, HasDerivAt (fun x : ℝ => cexp ((q * x : ℝ) * I)) (q * I * cexp ((q * x : ℝ) * I)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => ((q * x : ℝ) : ℂ) * I) (q * I) x := by
      have : HasDerivAt (fun x : ℝ => q * x) q x := by simpa using (hasDerivAt_id x).const_mul q
      exact this.ofReal_comp.mul_const I
    exact h1.cexp.congr_deriv (mul_comm _ _)
  have h1 : (deriv fun x : ℝ => (a : ℂ) * cexp ((q * x : ℝ) * I)) = fun x : ℝ => (a : ℂ) * (q * I * cexp ((q * x : ℝ) * I)) := by
    funext x; exact ((h x).const_mul _).deriv
  rw [h1, (((h x).const_mul _).const_mul _).deriv]
  push_cast
  linear_combination ((a : ℂ) * q ^ 2 * cexp (q * x * I)) * I_sq

private lemma waves_deriv {n : ℕ} (a q : Fin n → ℝ) (x : ℝ) :
    deriv (deriv fun x : ℝ => ∑ i, (a i : ℂ) * cexp ((q i * x : ℝ) * I)) x = ∑ i, -((q i ^ 2 : ℝ) : ℂ) * (a i * cexp ((q i * x : ℝ) * I)) := by
  have hd : ∀ (b : Fin n → ℂ) (x : ℝ), HasDerivAt (fun x : ℝ => ∑ i, b i * cexp ((q i * x : ℝ) * I)) (∑ i,
      b i * (q i * I) * cexp ((q i * x : ℝ) * I)) x := fun b x => by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun x : ℝ => ((q i * x : ℝ) : ℂ) * I) (q i * I) x := by
      have : HasDerivAt (fun x : ℝ => q i * x) (q i) x := by simpa using (hasDerivAt_id x).const_mul (q i)
      exact this.ofReal_comp.mul_const I
    exact (h1.cexp.const_mul (b i)).congr_deriv (by ring)
  have h1 : (deriv fun x : ℝ => ∑ i, (a i : ℂ) * cexp ((q i * x : ℝ) * I)) = fun x : ℝ => ∑ i, a i * (q i * I) * cexp ((q i * x : ℝ) * I) := by
    funext x; exact (hd _ x).deriv
  rw [h1, (hd _ x).deriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  linear_combination ((a i : ℂ) * q i ^ 2 * cexp (q i * x * I)) * I_sq

/-- The two sums over neighbours, each moved by one place. -/
private lemma neighbours (W : ℕ) (a : Fin (2 * W + 1) → ℝ) (w : ℤ → ℂ) :
    ∑ i ∈ range (2 * W + 1), (pad a i : ℂ) * w ((i : ℤ) - W + 1)
      = ∑ i ∈ range (2 * W + 1), ((if i = 0 then 0 else pad a (i - 1) : ℝ) : ℂ) * w ((i : ℤ) - W) + a (Fin.last _) * w (W + 1) ∧
    ∑ i ∈ range (2 * W + 1), (pad a i : ℂ) * w ((i : ℤ) - W - 1)
      = ∑ i ∈ range (2 * W + 1), (pad a (i + 1) : ℂ) * w ((i : ℤ) - W) + a 0 * w (-(W + 1)) := by
  constructor
  · have h1 := Finset.sum_range_succ (fun i : ℕ => ((if i = 0 then 0 else pad a (i - 1) : ℝ) : ℂ) * w ((i : ℤ) - W)) (2 * W + 1)
    rw [Finset.sum_range_succ'] at h1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel, ite_true, ofReal_zero, zero_mul, add_zero] at h1
    have h2 : pad a (2 * W) = a (Fin.last _) := pad_val a (Fin.last _)
    have h3 : (((2 * W + 1 : ℕ) : ℤ) - W) = W + 1 := by push_cast; ring
    rw [h2, h3] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [show (((i + 1 : ℕ) : ℤ) - W) = (i : ℤ) - W + 1 by push_cast; ring]
  · have h1 := Finset.sum_range_succ' (fun i : ℕ => (pad a i : ℂ) * w ((i : ℤ) - W - 1)) (2 * W + 1)
    rw [Finset.sum_range_succ, pad_end, ofReal_zero, zero_mul, add_zero] at h1
    have h2 : pad a 0 = a 0 := pad_val a 0
    have h3 : (((0 : ℕ) : ℤ) - W - 1) = -(W + 1) := by push_cast; ring
    rw [h2, h3] at h1
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [show (((i + 1 : ℕ) : ℤ) - W - 1) = (i : ℤ) - W by push_cast; ring]

/-- **The matrix is the Hamiltonian** `−(ħ²/2m)ψ'' + V₀ sin²(πx/d)·ψ` on the kept waves. What it leaves out is two waves, one past each end, of the size `β = V₀/4`
times
the last amplitude there. -/
theorem on_waves (d c β k : ℝ) (W : ℕ) (a : Fin (2 * W + 1) → ℝ) (x : ℝ) :
    -(c : ℂ) * deriv (deriv (field (2 * Real.pi / d) k W a)) x + (4 * β * Real.sin (Real.pi * x / d) ^ 2 : ℝ) * field (2 * Real.pi / d) k W a x
      = field (2 * Real.pi / d) k W (ladder c (2 * Real.pi / d) β k W *ᵥ a) x
        - β * (a (Fin.last _) * cexp (((k + 2 * Real.pi / d * (W + 1) : ℝ) * x : ℝ) * I) + a 0 * cexp (((k - 2 * Real.pi / d * (W + 1) : ℝ) * x : ℝ) * I)) := by
  set G := 2 * Real.pi / d with hG
  let w : ℤ → ℂ := fun j => cexp (((k + G * j : ℝ) * x : ℝ) * I)
  have hw : ∀ i : ℕ, cexp (((k + G * ((i : ℝ) - W) : ℝ) * x : ℝ) * I) = w ((i : ℤ) - W) := fun i => by simp only [w]; push_cast; rfl
  -- the potential moves each wave one step both ways
  have hsin : ∀ j : ℤ, ((4 * β * Real.sin (Real.pi * x / d) ^ 2 : ℝ) : ℂ) * w j = 2 * β * w j - β * (w (j + 1) + w (j - 1)) := fun j => by
    have h1 : Real.sin (Real.pi * x / d) ^ 2 = (1 - Real.cos (G * x)) / 2 := by
      rw [Real.sin_sq_eq_half_sub, show 2 * (Real.pi * x / d) = G * x by rw [hG]; ring]; ring
    have h2 : w (j + 1) + w (j - 1) = 2 * Real.cos (G * x) * w j := by
      have e1 : w (j + 1) = w j * cexp ((G * x : ℝ) * I) := by simp only [w]; rw [← exp_add]; congr 1; push_cast; ring
      have e2 : w (j - 1) = w j * cexp (-(G * x : ℝ) * I) := by simp only [w]; rw [← exp_add]; congr 1; push_cast; ring
      rw [e1, e2, ofReal_cos, Complex.cos]; ring
    rw [h1, h2]; push_cast; ring
  have hf : ∀ b : Fin (2 * W + 1) → ℝ, field G k W b x = ∑ i ∈ range (2 * W + 1), (pad b i : ℂ) * w ((i : ℤ) - W) := fun b => by
    rw [← Fin.sum_univ_eq_sum_range (fun i => (pad b i : ℂ) * w ((i : ℤ) - W)), field]
    exact Finset.sum_congr rfl fun i _ => by rw [pad_val, hw]
  have hk : -(c : ℂ) * deriv (deriv (field G k W a)) x = ∑ i ∈ range (2 * W + 1), (c * (k + G * ((i : ℝ) - W)) ^ 2 : ℝ) * (pad a i * w ((i : ℤ) - W)) := by
    have := waves_deriv a (fun i : Fin (2 * W + 1) => k + G * (((i : ℕ) : ℝ) - W)) x
    unfold field
    rw [this, ← Fin.sum_univ_eq_sum_range (fun i : ℕ => ((c * (k + G * ((i : ℝ) - W)) ^ 2 : ℝ) : ℂ) * (pad a i * w ((i : ℤ) - W))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pad_val, hw]; push_cast; ring
  have hM : field G k W (ladder c G β k W *ᵥ a) x = ∑ i ∈ range (2 * W + 1),
      (diagonal c G β k W i * pad a i - β * pad a (i + 1) - β * (if i = 0 then 0 else pad a (i - 1)) : ℝ) * w ((i : ℤ) - W) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => ((diagonal c G β k W i * pad a i - β * pad a (i + 1) - β * (if i = 0 then 0 else pad a (i - 1)) : ℝ)
        : ℂ) * w ((i : ℤ) - W)), field]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, ladder, chain_mulVec, pad_val]
    congr 2
    split_ifs <;> ring
  obtain ⟨up, down⟩ := neighbours W a w
  have hV : ((4 * β * Real.sin (Real.pi * x / d) ^ 2 : ℝ) : ℂ) * field G k W a x
      = ∑ i ∈ range (2 * W + 1), 2 * β * (pad a i * w ((i : ℤ) - W)) - β * (∑ i ∈ range (2 * W + 1), (pad a i : ℂ) * w ((i : ℤ) - W + 1)
        + ∑ i ∈ range (2 * W + 1), (pad a i : ℂ) * w ((i : ℤ) - W - 1)) := by
    rw [hf, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by linear_combination (pad a i : ℂ) * hsin ((i : ℤ) - W)
  have e1 : cexp (((k + G * (W + 1) : ℝ) * x : ℝ) * I) = w (W + 1) := by simp only [w]; push_cast; rfl
  have e2 : cexp (((k - G * (W + 1) : ℝ) * x : ℝ) * I) = w (-(W + 1)) := by simp only [w]; congr 1; push_cast; ring
  rw [hk, hV, up, down, hM, e1, e2]
  have e3 : ∀ i : ℕ, ((diagonal c G β k W i * pad a i - β * pad a (i + 1) - β * (if i = 0 then 0 else pad a (i - 1)) : ℝ) : ℂ) * w ((i : ℤ) - W)
      = (c * (k + G * ((i : ℝ) - W)) ^ 2 : ℝ) * (pad a i * w ((i : ℤ) - W)) + 2 * β * (pad a i * w ((i : ℤ) - W))
        - β * (pad a (i + 1) * w ((i : ℤ) - W)) - β * (((if i = 0 then 0 else pad a (i - 1) : ℝ) : ℂ) * w ((i : ℤ) - W)) := fun i => by
    unfold diagonal; push_cast; ring
  have e4 : ∑ i ∈ range (2 * W + 1), ((diagonal c G β k W i * pad a i - β * pad a (i + 1) - β * (if i = 0 then 0 else pad a (i - 1)) : ℝ) : ℂ) * w ((i : ℤ) - W)
      = ∑ i ∈ range (2 * W + 1), (c * (k + G * ((i : ℝ) - W)) ^ 2 : ℝ) * (pad a i * w ((i : ℤ) - W)) + ∑ i ∈ range (2 * W + 1), 2 * β * (pad a i * w ((i : ℤ) - W))
        - β * ∑ i ∈ range (2 * W + 1), pad a (i + 1) * w ((i : ℤ) - W)
        - β * ∑ i ∈ range (2 * W + 1), ((if i = 0 then 0 else pad a (i - 1) : ℝ) : ℂ) * w ((i : ℤ) - W) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => e3 i
  rw [e4]
  ring

end Waves

/-! ### Which level is which -/

/-- If `A'` on `Jx` has no more energy above `μ` than `A` on `x` above `ν`, as many levels of `A'` lie below `μ` as of `A` below `ν`, or more. -/
lemma below_le_below {m n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {A' : Matrix (Fin m) (Fin m) ℝ} (hA' : A'.IsHermitian) {μ ν : ℝ}
    (J : (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ) (h : ∀ x, J x ⬝ᵥ A' *ᵥ J x - μ * (J x ⬝ᵥ J x) ≤ x ⬝ᵥ A *ᵥ x - ν * (x ⬝ᵥ x)) : below hA ν ≤ below hA' μ := by
  rw [below_def', below_def']
  refine neg_le_neg _ _ ((along hA').comp J) (along hA) (along_injective hA) (by simp) fun x => ?_
  have h1 := h x
  rw [← by_levels hA', ← by_levels hA] at h1
  exact h1

/-- A matrix that has nowhere more energy than another, but for `δ`, has no level more than `δ` above the other's. -/
lemma level_le_level {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) {δ : ℝ} (J : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)
    (hJ : ∀ x, J x ⬝ᵥ J x = x ⬝ᵥ x) (h : ∀ x, J x ⬝ᵥ A *ᵥ J x ≤ x ⬝ᵥ B *ᵥ x + δ * (x ⬝ᵥ x)) (i : Fin n) : level hA i ≤ level hB i + δ := by
  by_contra! hlt
  have h1 := (lt_below_iff hB (level hA i - δ) i).2 (by linarith)
  have h2 := below_le_below hB hA (μ := level hA i) (ν := level hA i - δ) J fun x => by rw [hJ]; linarith [h x]
  exact lt_irrefl _ ((lt_below_iff hA (level hA i) i).1 (h1.trans_le h2))

/-- The states end for end: with `−k` for `k` the waves come in the other order. -/
theorem energy_flip (c G β k : ℝ) (W : ℕ) (n : Fin (2 * W + 1)) : energy c G β (-k) W n = energy c G β k W n := by
  let J : (Fin (2 * W + 1) → ℝ) →ₗ[ℝ] Fin (2 * W + 1) → ℝ := LinearMap.funLeft ℝ ℝ Fin.rev
  have hself : ∀ x, J x ⬝ᵥ J x = x ⬝ᵥ x := fun x => Equiv.sum_comp Fin.revPerm fun i => x i * x i
  have hM : ∀ (k : ℝ) x, J x ⬝ᵥ ladder c G β (-k) W *ᵥ J x = x ⬝ᵥ ladder c G β k W *ᵥ x := fun k x => by
    have h1 : ∀ i j : Fin (2 * W + 1), ladder c G β (-k) W i.rev j.rev = ladder c G β k W i j := fun i j => by
      have hi := i.isLt
      have hj := j.isLt
      have hc : ((i.rev : ℕ) : ℝ) = 2 * W - (i : ℕ) := by
        rw [Fin.val_rev, show 2 * W + 1 - ((i : ℕ) + 1) = 2 * W - i by omega, Nat.cast_sub (by omega)]; push_cast; ring
      have hd : diagonal c G β (-k) W i.rev = diagonal c G β k W i := by unfold diagonal; rw [hc]; ring
      rw [Fin.val_rev] at hd
      simp only [ladder, chain, Fin.val_rev]
      rcases lt_trichotomy (i : ℕ) j with h | h | h
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (show ¬ (i : ℕ) = j by omega), ite_eq_right (show ¬ (j : ℕ) + 1 = i by omega)]
        by_cases h2 : (i : ℕ) + 1 = j
        · rw [ite_eq_left (by omega), ite_eq_left h2]; ring
        · rw [ite_eq_right (by omega), ite_eq_right h2]
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega), hd]
      · rw [ite_eq_right (by omega), ite_eq_right (show ¬ 2 * W + 1 - ((j : ℕ) + 1) + 1 = 2 * W + 1 - ((i : ℕ) + 1) by omega),
          ite_eq_right (show ¬ (i : ℕ) = j by omega),
          ite_eq_right (show ¬ (i : ℕ) + 1 = j by omega)]
        by_cases h2 : (j : ℕ) + 1 = i
        · rw [ite_eq_left (by omega), ite_eq_left h2]; ring
        · rw [ite_eq_right (by omega), ite_eq_right h2]
    have h2 : ∀ y : Fin (2 * W + 1) → ℝ, y ⬝ᵥ ladder c G β (-k) W *ᵥ y = ∑ i, ∑ j, y i * (ladder c G β (-k) W i j * y j) := fun y => by
      simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [h2, ← Equiv.sum_comp Fin.revPerm]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [J, LinearMap.funLeft_apply, Fin.revPerm_apply, Fin.rev_rev, h1]
  refine le_antisymm ?_ ?_
  · have := level_le_level (ladder_symm c G β (-k) W) (ladder_symm c G β k W) (δ := 0) J hself (fun x => by rw [hM, zero_mul, add_zero]) n
    rwa [add_zero] at this
  · have := level_le_level (ladder_symm c G β k W) (ladder_symm c G β (-k) W) (δ := 0) J hself (fun x => by
      have := hM (-k) x; rw [neg_neg] at this; rw [this, zero_mul, add_zero]) n
    rwa [add_zero] at this

/-- `k` folded into `−G/2 ≤ k < G/2`, as `_solve` does it. -/
noncomputable def fold (G k : ℝ) : ℝ := k - G * ⌊k / G + 1 / 2⌋

lemma fold_mem {G : ℝ} (hG : 0 < G) (k : ℝ) : -(G / 2) ≤ fold G k ∧ fold G k < G / 2 := by
  have h1 := Int.floor_le (k / G + 1 / 2)
  have h2 := Int.lt_floor_add_one (k / G + 1 / 2)
  have h3 : G * (k / G) = k := by field_simp
  unfold fold
  constructor <;> nlinarith

/-- What `energy(k, band)` gives. -/
noncomputable def bandEnergy (c G β : ℝ) (W : ℕ) (n : Fin (2 * W + 1)) (k : ℝ) : ℝ := energy c G β (fold G k) W n

/-- **The bands repeat** with `G`. -/
theorem energy_periodic {G : ℝ} (hG : 0 < G) (c β : ℝ) (W : ℕ) (n : Fin (2 * W + 1)) (k : ℝ) (j : ℤ)
    : bandEnergy c G β W n (k + G * j) = bandEnergy c G β W n k := by
  have : fold G (k + G * j) = fold G k := by
    unfold fold
    rw [show (k + G * j) / G + 1 / 2 = k / G + 1 / 2 + j by field_simp; ring, Int.floor_add_intCast]
    push_cast; ring
  rw [bandEnergy, this, bandEnergy]

/-- **And they are even**, at the edge `k = G/2` too, although the waves that are kept there are not placed evenly. -/
theorem energy_even {G : ℝ} (hG : 0 < G) (c β : ℝ) (W : ℕ) (n : Fin (2 * W + 1)) (k : ℝ) : bandEnergy c G β W n (-k) = bandEnergy c G β W n k := by
  obtain ⟨h1, h2⟩ := fold_mem hG k
  rcases h1.eq_or_lt with h | h
  · -- at the edge both fold to the same place
    have : fold G (-k) = fold G k := by
      have e : k / G + 1 / 2 = ⌊k / G + 1 / 2⌋ := by
        have : k = G * ⌊k / G + 1 / 2⌋ - G / 2 := by unfold fold at h; linarith
        have h3 : k / G = ⌊k / G + 1 / 2⌋ - 1 / 2 := by rw [div_eq_iff hG.ne']; linarith
        linarith
      have e2 : -k / G + 1 / 2 = ((1 - ⌊k / G + 1 / 2⌋ : ℤ) : ℝ) := by rw [neg_div]; push_cast; linarith
      have e3 : ⌊-k / G + 1 / 2⌋ = 1 - ⌊k / G + 1 / 2⌋ := by rw [e2, Int.floor_intCast]
      unfold fold at h ⊢
      rw [e3]; push_cast; linarith
    rw [bandEnergy, this, bandEnergy]
  · have : fold G (-k) = -fold G k := by
      have e3 : ⌊-k / G + 1 / 2⌋ = -⌊k / G + 1 / 2⌋ := by
        rw [Int.floor_eq_iff]
        have h3 : G * (k / G) = k := by field_simp
        unfold fold at h h2
        have a : (⌊k / G + 1 / 2⌋ : ℝ) - 1 / 2 < k / G := by
          by_contra hn; push Not at hn; nlinarith
        have b : k / G < ⌊k / G + 1 / 2⌋ + 1 / 2 := by
          by_contra hn; push Not at hn; nlinarith
        rw [neg_div]; push_cast
        constructor <;> linarith
      unfold fold; rw [e3]; push_cast; ring
    rw [bandEnergy, this, energy_flip, bandEnergy]

/-! ### More waves -/

/-- The energy of a state as a sum over places. -/
lemma ladder_form (c G β k : ℝ) (W : ℕ) (x : Fin (2 * W + 1) → ℝ) :
    x ⬝ᵥ ladder c G β k W *ᵥ x = ∑ i ∈ range (2 * W + 1), (diagonal c G β k W i * pad x i ^ 2 - 2 * β * (pad x i * pad x (i + 1))) := by
  rw [ladder, dot_chain]; exact Finset.sum_congr rfl fun i _ => by ring

/-- With `s` more waves on both sides, those kept before stand `s` places further on. -/
lemma diagonal_more (c G β k : ℝ) (W s i : ℕ) : diagonal c G β k (W + s) (s + i) = diagonal c G β k W i := by unfold diagonal; push_cast; ring

/-- The same state among more waves. -/
def among (W s : ℕ) : (Fin (2 * W + 1) → ℝ) →ₗ[ℝ] Fin (2 * (W + s) + 1) → ℝ where
  toFun x i := if s ≤ (i : ℕ) then pad x (i - s) else 0
  map_add' x y := by funext i; simp only [Pi.add_apply]; split_ifs; · unfold pad; split_ifs <;> simp
                     · simp
  map_smul' r x := by funext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs; · unfold pad; split_ifs <;> simp
                      · simp

/-- What a state among more waves has on the old ones. -/
def oldPart (W s : ℕ) : (Fin (2 * (W + s) + 1) → ℝ) →ₗ[ℝ] Fin (2 * W + 1) → ℝ where
  toFun x i := pad x (s + i)
  map_add' x y := by funext i; simp only [Pi.add_apply]; unfold pad; split_ifs <;> simp
  map_smul' r x := by funext i; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; unfold pad; split_ifs <;> simp

lemma pad_beyond {n : ℕ} (x : Fin n → ℝ) {i : ℕ} (h : n ≤ i) : pad x i = 0 := by unfold pad; rw [dite_eq_right (by omega)]

lemma pad_among (W s : ℕ) (x : Fin (2 * W + 1) → ℝ) (i : ℕ) : pad (among W s x) i = if s ≤ i then pad x (i - s) else 0 := by
  by_cases h : i < 2 * (W + s) + 1
  · rw [show pad (among W s x) i = among W s x ⟨i, h⟩ from dite_eq_left h]; rfl
  · rw [pad_beyond _ (by omega), ite_eq_left (by omega), pad_beyond _ (by omega)]

lemma pad_old (W s : ℕ) (x : Fin (2 * (W + s) + 1) → ℝ) {i : ℕ} (h : i < 2 * W + 1) : pad (oldPart W s x) i = pad x (s + i) := by
  rw [show pad (oldPart W s x) i = oldPart W s x ⟨i, h⟩ from dite_eq_left h]; rfl

private lemma split_range (W s : ℕ) (f : ℕ → ℝ) : ∑ i ∈ range (2 * (W + s) + 1), f i
    = ∑ i ∈ range s, f i + ∑ i ∈ range (2 * W + 1), f (s + i) + ∑ i ∈ range s, f (s + (2 * W + 1) + i) := by
  rw [show 2 * (W + s) + 1 = s + (2 * W + 1) + s by ring, Finset.sum_range_add, Finset.sum_range_add]

private lemma among_sum (W s : ℕ) (x : Fin (2 * W + 1) → ℝ) (f : ℕ → ℝ → ℝ → ℝ) (h0 : ∀ i b, f i 0 b = 0) :
    ∑ i ∈ range (2 * (W + s) + 1), f i (pad (among W s x) i) (pad (among W s x) (i + 1)) = ∑ i ∈ range (2 * W + 1), f (s + i) (pad x i) (pad x (i + 1)) := by
  rw [split_range, Finset.sum_eq_zero, Finset.sum_eq_zero (s := range s) (f := fun i => f (s + (2 * W + 1) + i) _ _), zero_add, add_zero]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [pad_among, pad_among, ite_eq_left (by omega), ite_eq_left (by omega), show s + i - s = i by omega, show s + i + 1 - s = i + 1 by omega]
  · intro i _
    rw [pad_among, ite_eq_left (by omega), pad_beyond x (by omega), h0]
  · intro i hi
    rw [mem_range] at hi
    rw [pad_among, ite_eq_right (by omega), h0]

lemma among_dot (W s : ℕ) (x : Fin (2 * W + 1) → ℝ) : among W s x ⬝ᵥ among W s x = x ⬝ᵥ x := by
  rw [dot_self, dot_self]; exact among_sum W s x (fun _ a _ => a ^ 2) (by simp)

lemma among_form (c G β k : ℝ) (W s : ℕ) (x : Fin (2 * W + 1) → ℝ) :
    among W s x ⬝ᵥ ladder c G β k (W + s) *ᵥ among W s x = x ⬝ᵥ ladder c G β k W *ᵥ x := by
  rw [ladder_form, ladder_form, among_sum W s x (fun i a b => diagonal c G β k (W + s) i * a ^ 2 - 2 * β * (a * b)) (by simp)]
  exact Finset.sum_congr rfl fun i _ => by rw [diagonal_more]

/-- **More waves never raise a level.** So no level of the code is below the true one. -/
theorem more_waves_le (c G β k : ℝ) (W s : ℕ) (n : Fin (2 * W + 1)) :
    energy c G β k (W + s) ⟨n, by have := n.isLt; omega⟩ ≤ energy c G β k W n := by
  by_contra! hlt
  set ν := energy c G β k (W + s) ⟨n, by have := n.isLt; omega⟩
  have h1 := (lt_below_iff (ladder_symm c G β k W) ν n).2 hlt
  have h2 := below_le_below (ladder_symm c G β k W) (ladder_symm c G β k (W + s)) (μ := ν) (ν := ν) (among W s) fun x => by rw [among_dot, among_form]
  exact lt_irrefl _ ((lt_below_iff (ladder_symm c G β k (W + s)) ν ⟨n, by have := n.isLt; omega⟩).1 (h1.trans_le h2))

private lemma telescope (Y : ℕ → ℝ) (m : ℕ) : ∑ i ∈ range m, (2 * Y i ^ 2 - 2 * (Y i * Y (i + 1))) = Y 0 ^ 2 - Y m ^ 2 + ∑ i ∈ range m, (Y i - Y (i + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

/-- The kinetic energy of a wave that was left out, at least. -/
lemma kinetic_ge {c G k : ℝ} (hc : 0 ≤ c) (hG : 0 < G) (hk : |k| ≤ G / 2) {W : ℕ} {j : ℝ} (hj : (W : ℝ) + 1 ≤ |j|)
    : c * (G * (W + 1 / 2)) ^ 2 ≤ c * (k + G * j) ^ 2 := by
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← sq_abs (k + G * j)]
  have h1 : G * (W + 1 / 2) ≤ |k + G * j| := by
    have h2 : |G * j| ≤ |k + G * j| + |k| := by
      have := abs_sub (k + G * j) k; simpa using this
    rw [abs_mul, abs_of_pos hG] at h2
    nlinarith
  have h0 : 0 ≤ G * (W + 1 / 2) := by positivity
  exact pow_le_pow_left₀ h0 h1 2

/-- **What more waves can do at most.** All waves that were left out have a kinetic energy of `cG²(W + ½)²` or more, and only `β` joins them to the others. -/
theorem cut_off_coarse {c G β k : ℝ} (hc : 0 ≤ c) (hG : 0 < G) (hβ : 0 < β) (hk : |k| ≤ G / 2) {W : ℕ} (hW : 1 ≤ W) (s : ℕ) (n : Fin (2 * W + 1))
    (hE : energy c G β k W n < c * (G * (W + 1 / 2)) ^ 2) :
    energy c G β k W n - β ^ 2 / (c * (G * (W + 1 / 2)) ^ 2 - energy c G β k W n) ≤ energy c G β k (W + s) ⟨n, by have := n.isLt; omega⟩ := by
  set E := energy c G β k W n
  set D := c * (G * (W + 1 / 2)) ^ 2
  set t := β ^ 2 / (D - E) with ht
  have hDE : 0 < D - E := by linarith
  have ht0 : 0 < t := by positivity
  have htD : β ^ 2 / t = D - E := by rw [ht]; field_simp
  -- a product of neighbours across the cut
  have cross : ∀ a b : ℝ, 2 * β * (a * b) ≤ t * a ^ 2 + (D - E) * b ^ 2 := fun a b => by
    have h1 : t * (D - E) = β ^ 2 := by rw [ht]; field_simp
    have h2 : 0 ≤ (t * a - β * b) ^ 2 := sq_nonneg _
    have h3 : t * (t * a ^ 2 + (D - E) * b ^ 2 - 2 * β * (a * b)) = (t * a - β * b) ^ 2 := by linear_combination b ^ 2 * h1
    rw [← h3] at h2
    linarith [(mul_nonneg_iff_of_pos_left ht0).1 h2]
  refine (below_le_iff (ladder_symm c G β k (W + s)) _ _).1 ?_
  refine (below_le_below (ladder_symm c G β k (W + s)) (ladder_symm c G β k W) (μ := E) (ν := E - t) (oldPart W s) fun x => ?_).trans
    ((below_le_iff (ladder_symm c G β k W) E n).2 le_rfl)
  set X := pad x
  have hX : ∀ i, 2 * (W + s) + 1 ≤ i → X i = 0 := fun i hi => pad_beyond x hi
  rw [ladder_form, ladder_form, dot_self, dot_self, split_range, split_range]
  -- the old waves, and the join to the first one past them
  have mid : ∑ i ∈ range (2 * W + 1), (diagonal c G β k W i * pad (oldPart W s x) i ^ 2 - 2 * β * (pad (oldPart W s x) i * pad (oldPart W s x) (i + 1)))
      = ∑ i ∈ range (2 * W + 1), (diagonal c G β k (W + s) (s + i) * X (s + i) ^ 2 - 2 * β * (X (s + i) * X (s + i + 1)))
        + 2 * β * (X (s + 2 * W) * X (s + (2 * W + 1))) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ (2 * W), pad_end, pad_old W s x (by omega), diagonal_more]
    have : ∀ i ∈ range (2 * W), diagonal c G β k W i * pad (oldPart W s x) i ^ 2 - 2 * β * (pad (oldPart W s x) i * pad (oldPart W s x) (i + 1))
        = diagonal c G β k (W + s) (s + i) * X (s + i) ^ 2 - 2 * β * (X (s + i) * X (s + i + 1)) := fun i hi => by
      rw [mem_range] at hi
      rw [pad_old W s x (by omega), pad_old W s x (by omega), diagonal_more, add_assoc]
    rw [Finset.sum_congr rfl this, add_assoc s (2 * W) 1]
    ring
  have mids : ∑ i ∈ range (2 * W + 1), pad (oldPart W s x) i ^ 2 = ∑ i ∈ range (2 * W + 1), X (s + i) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [pad_old W s x (mem_range.1 hi)]
  rw [mid, mids]
  -- the waves on the left and on the right
  have left : ∑ i ∈ range s, (diagonal c G β k (W + s) i * X i ^ 2 - 2 * β * (X i * X (i + 1))) ≥ E * ∑ i ∈ range s, X i ^ 2 - t * X s ^ 2 := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; simp; positivity
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    have hd : ∀ i ∈ range (m + 1), D * X i ^ 2 + β * (2 * X i ^ 2 - 2 * (X i * X (i + 1))) ≤ diagonal c G β k (W + (m + 1)) i * X i ^ 2 - 2 * β * (X i * X (i + 1))
        := fun i hi => by
      have hi' : (i : ℝ) + 1 ≤ m + 1 := by exact_mod_cast mem_range.1 hi
      have hj : (W : ℝ) + 1 ≤ |(i : ℝ) - (W + (m + 1) : ℕ)| := by rw [abs_of_nonpos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) W])]; push_cast; linarith
      have := mul_le_mul_of_nonneg_right (kinetic_ge hc hG hk hj) (sq_nonneg (X i))
      change D * X i ^ 2 ≤ _ at this
      unfold diagonal; linarith
    have h1 := Finset.sum_le_sum hd
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_range_succ (fun i => 2 * X i ^ 2 - 2 * (X i * X (i + 1))), telescope] at h1
    have h2 : 0 ≤ ∑ i ∈ range m, (X i - X (i + 1)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 := cross (X (m + 1)) (X m)
    have h4 : X m ^ 2 ≤ ∑ i ∈ range (m + 1), X i ^ 2 := Finset.single_le_sum (f := fun i => X i ^ 2) (fun _ _ => sq_nonneg _) (self_mem_range_succ m)
    have h5 := mul_le_mul_of_nonneg_left h4 hDE.le
    nlinarith [mul_nonneg hβ.le h2, mul_nonneg hβ.le (sq_nonneg (X 0)), mul_nonneg hβ.le (sq_nonneg (X m))]
  have right : ∑ i ∈ range s, (diagonal c G β k (W + s) (s + (2 * W + 1) + i) * X (s + (2 * W + 1) + i) ^ 2
      - 2 * β * (X (s + (2 * W + 1) + i) * X (s + (2 * W + 1) + i + 1))) ≥ D * ∑ i ∈ range s, X (s + (2 * W + 1) + i) ^ 2 := by
    have hd : ∀ i ∈ range s, D * X (s + (2 * W + 1) + i) ^ 2 + β * (2 * X (s + (2 * W + 1) + i) ^ 2 - 2 * (X (s + (2 * W + 1) + i) * X (s + (2 * W + 1) + (i + 1))))
        ≤ diagonal c G β k (W + s) (s + (2 * W + 1) + i) * X (s + (2 * W + 1) + i) ^ 2 - 2 * β * (X (s + (2 * W + 1) + i) * X (s + (2 * W + 1) + i + 1))
            := fun i _ => by
      have hj : (W : ℝ) + 1 ≤ |((s + (2 * W + 1) + i : ℕ) : ℝ) - (W + s : ℕ)| := by
        have := Nat.cast_nonneg (α := ℝ) i
        rw [abs_of_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) W])]; push_cast; linarith
      have := mul_le_mul_of_nonneg_right (kinetic_ge hc hG hk hj) (sq_nonneg (X (s + (2 * W + 1) + i)))
      change D * X (s + (2 * W + 1) + i) ^ 2 ≤ _ at this
      rw [add_assoc (s + (2 * W + 1)) i 1]
      unfold diagonal; linarith
    have h1 := Finset.sum_le_sum hd
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, telescope fun i => X (s + (2 * W + 1) + i)] at h1
    have h2 : 0 ≤ ∑ i ∈ range s, (X (s + (2 * W + 1) + i) - X (s + (2 * W + 1) + (i + 1))) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 : X (s + (2 * W + 1) + s) = 0 := hX _ (by omega)
    rw [h3] at h1
    nlinarith [mul_nonneg hβ.le h2, mul_nonneg hβ.le (sq_nonneg (X (s + (2 * W + 1) + 0)))]
  have join : 2 * β * (X (s + 2 * W) * X (s + (2 * W + 1))) ≤ t * X (s + 2 * W) ^ 2 + (D - E) * ∑ i ∈ range s, X (s + (2 * W + 1) + i) ^ 2 := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0; rw [hX (0 + (2 * W + 1)) (by omega)]; simp; positivity
    have h1 := cross (X (s + 2 * W)) (X (s + (2 * W + 1)))
    have h4 : X (s + (2 * W + 1)) ^ 2 ≤ ∑ i ∈ range s, X (s + (2 * W + 1) + i) ^ 2 :=
      Finset.single_le_sum (f := fun i => X (s + (2 * W + 1) + i) ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 h0)
    have h5 := mul_le_mul_of_nonneg_left h4 hDE.le
    linarith
  have two : X s ^ 2 + X (s + 2 * W) ^ 2 ≤ ∑ i ∈ range (2 * W + 1), X (s + i) ^ 2 := by
    rw [Finset.sum_range_succ]
    have : X (s + 0) ^ 2 ≤ ∑ i ∈ range (2 * W), X (s + i) ^ 2 := Finset.single_le_sum (f := fun i => X (s + i) ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 (by omega))
    rw [add_zero] at this
    linarith
  have h6 : 0 ≤ ∑ i ∈ range s, X i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h7 : 0 ≤ ∑ i ∈ range s, X (s + (2 * W + 1) + i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left two ht0.le, mul_nonneg ht0.le h6, mul_nonneg ht0.le h7]

end QMKitChecks.Lattice
