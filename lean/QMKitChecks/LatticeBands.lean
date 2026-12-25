/-
More on `lattice.py`: how small its cut-off is, the velocity of a band, and how much of a state lies in each band.
-/
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import QMKitChecks.Lattice

/-!
# The cut-off, the velocity and the bands of a packet

* `last_waves` : the amplitudes of the last waves of a state of the code fall as a product of `β/(cG²(j − ½)² + β − E)` over `j`.
* `cut_off` : so however many waves are added, a level comes down by at most `√2·β` times that product, if the next one is further off than that. With 12 waves each
way that is
  below `10⁻¹⁸` recoil energies for the lowest band at `V₀ = 10 E_R`, and below `10⁻⁷` at `100 E_R`.
* `velocity_eq`, `band_velocity` : `velocity` is `dE/ħdk`, for every band, if the lattice has any depth.
* `swings` : so a constant force carries a packet by `ΔE/F`, whence `swing`. `bloch_period_eq` : after `bloch_period` it is back where it was in the band.
* `cells_once`, `cells_all`, `shares_add` : `populations` counts no momentum of the grid twice, and all bands together have all that lies on the kept waves.
* `packet_in_band` : a `packet` whose waves are all on the grid has nothing in any other band.

The true levels are taken here as what the levels of the matrix come down to with more and more waves. That these are all energies of the equation on the line is
not proved.
The arithmetic is exact here. In floating point `_solve` folds with a slack of `10⁻⁹` of the zone, so that rounding can't put the lowest crystal momentum of an even number of cells, `−π/d`, at `+π/d`, one wave off from where
`place` has it.
`swings` is about the centre of a packet that keeps to its band, by the velocity of the band. `zener` is in `Zener.lean`.
-/

namespace QMKitChecks.Lattice

open Finset Matrix Levels GridError Filter Topology

/-! ### How small the cut-off is -/

/-- Amplitudes `y` that obey `a_j y_j = β(y_{j−1} + y_{j+1})` and end after `M` fall by `β/(a_j − β)` at least with each step, from where `a_j ≥ 2β` on. -/
lemma falls {β : ℝ} (hβ : 0 < β) {a y : ℕ → ℝ} {J M : ℕ} (hJ : 1 ≤ J) (hJM : J ≤ M + 1) (ha : ∀ j, J ≤ j → j ≤ M → 2 * β ≤ a j)
    (h : ∀ j, J ≤ j → j ≤ M → a j * y j = β * (y (j - 1) + y (j + 1))) (hend : y (M + 1) = 0) :
    |y M| ≤ (∏ j ∈ Ico J (M + 1), β / (a j - β)) * |y (J - 1)| := by
  -- from the end back: no amplitude is larger than the one before
  have down : ∀ m j, j + m = M + 1 → J ≤ j → |y j| ≤ |y (j - 1)| ∧ (j ≤ M → |y j| ≤ β / (a j - β) * |y (j - 1)|) := by
    intro m
    induction m with
    | zero => intro j hj _; rw [show j = M + 1 by omega, hend, abs_zero]; exact ⟨abs_nonneg _, fun h => by omega⟩
    | succ m ih =>
      intro j hj hJj
      have h1 := (ih (j + 1) (by omega) (by omega)).1
      rw [Nat.add_sub_cancel] at h1
      have h2 := ha j hJj (by omega)
      have h3 : a j * |y j| ≤ β * (|y (j - 1)| + |y (j + 1)|) := by
        rw [← abs_of_nonneg (show 0 ≤ a j by linarith), ← abs_mul, h j hJj (by omega), abs_mul, abs_of_pos hβ]
        gcongr; exact abs_add_le _ _
      have h4 : (a j - β) * |y j| ≤ β * |y (j - 1)| := by nlinarith
      have h5 : 0 < a j - β := by linarith
      have h6 : |y j| ≤ β / (a j - β) * |y (j - 1)| := by rw [div_mul_eq_mul_div, le_div_iff₀ h5]; linarith
      refine ⟨h6.trans ?_, fun _ => h6⟩
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rw [div_le_one h5]; linarith
  have up : ∀ i, J - 1 + i ≤ M → |y (J - 1 + i)| ≤ (∏ j ∈ Ico J (J + i), β / (a j - β)) * |y (J - 1)| := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := (down (M + 1 - (J + i)) (J + i) (by omega) (by omega)).2 (by omega)
      have h2 := ha (J + i) (by omega) (by omega)
      rw [show J + i - 1 = J - 1 + i by omega] at h1
      rw [show J - 1 + (i + 1) = J + i by omega, ← add_assoc, Finset.prod_Ico_succ_top (by omega), mul_comm (∏ j ∈ _, _), mul_assoc]
      exact h1.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (div_nonneg hβ.le (by linarith)))
  have := up (M + 1 - J) (by omega)
  rwa [show J - 1 + (M + 1 - J) = M by omega, show J + (M + 1 - J) = M + 1 by omega] at this

/-- The product by which the last amplitude is smaller than one, from the wave `J` on. -/
noncomputable def tiny (c G β E : ℝ) (J W : ℕ) : ℝ := ∏ j ∈ Ico J (W + 1), β / (c * (G * ((j : ℝ) - 1 / 2)) ^ 2 + β - E)

private lemma entry_le {n : ℕ} {x : Fin n → ℝ} (h : x ⬝ᵥ x = 1) (i : ℕ) : |pad x i| ≤ 1 := by
  by_cases hi : i < n
  · have h1 : pad x i ^ 2 ≤ ∑ i ∈ range n, pad x i ^ 2 := Finset.single_le_sum (f := fun i => pad x i ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hi)
    rw [← dot_self, h] at h1
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  · rw [pad_beyond x (by omega)]; simp

private lemma kinetic_ge' {c G k : ℝ} (hc : 0 ≤ c) (hG : 0 < G) (hk : |k| ≤ G / 2) {i : ℝ} {j : ℕ} (hj1 : 1 ≤ j) (hj : |i| = j) :
    c * (G * ((j : ℝ) - 1 / 2)) ^ 2 ≤ c * (k + G * i) ^ 2 := by
  have h := kinetic_ge hc hG hk (W := j - 1) (j := i) (by rw [hj, Nat.cast_sub hj1]; simp)
  rw [Nat.cast_sub hj1] at h
  convert h using 4
  push_cast; ring

/-- **The last waves of a state of the code are tiny.** Each amplitude is at most `β/(cG²(j − ½)² + β − E)` times the one before, from the wave `J` on at which the
kinetic
energy is above `E`. -/
theorem last_waves {c G β k E : ℝ} (hc : 0 ≤ c) (hG : 0 < G) (hβ : 0 < β) (hk : |k| ≤ G / 2) {W J : ℕ} (hJ : 1 ≤ J) (hJW : J ≤ W + 1)
    (hE : E ≤ c * (G * ((J : ℝ) - 1 / 2)) ^ 2) {x : Fin (2 * W + 1) → ℝ} (hx : ladder c G β k W *ᵥ x = E • x) (h1 : x ⬝ᵥ x = 1) :
    |x (Fin.last _)| ≤ tiny c G β E J W ∧ |x 0| ≤ tiny c G β E J W := by
  -- one row of the matrix
  have row : ∀ i, i < 2 * W + 1 → (diagonal c G β k W i - E) * pad x i = β * ((if i = 0 then 0 else pad x (i - 1)) + pad x (i + 1)) := fun i hi => by
    have h2 := congrFun hx ⟨i, hi⟩
    rw [ladder, chain_mulVec, Pi.smul_apply, smul_eq_mul] at h2
    have h3 : pad x i = x ⟨i, hi⟩ := dite_eq_left hi
    rw [h3]
    simp only at h2
    split_ifs at h2 ⊢ <;> linarith
  have base : ∀ j : ℕ, J ≤ j → 0 < c * (G * ((j : ℝ) - 1 / 2)) ^ 2 + β - E := fun j hj => by
    have h2 : (J : ℝ) ≤ j := by exact_mod_cast hj
    have h3 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have h4 : c * (G * ((J : ℝ) - 1 / 2)) ^ 2 ≤ c * (G * ((j : ℝ) - 1 / 2)) ^ 2 := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hG.le (by linarith)) (by nlinarith) 2) hc
    linarith
  -- the same for both ends: `i` is the place of the wave `±j`
  have side : ∀ place : ℕ → ℕ, (∀ j, J ≤ j → j ≤ W → |(place j : ℝ) - W| = j) → (∀ j, J ≤ j → j ≤ W → place j < 2 * W + 1) →
      ∀ y : ℕ → ℝ, (∀ j, j ≤ W → y j = pad x (place j)) → y (W + 1) = 0 →
      (∀ j, J ≤ j → j ≤ W → (diagonal c G β k W (place j) - E) * y j = β * (y (j - 1) + y (j + 1))) → |y W| ≤ tiny c G β E J W := by
    intro place hp hp' y hy hend hrow
    have hd : ∀ j, J ≤ j → j ≤ W → c * (G * ((j : ℝ) - 1 / 2)) ^ 2 + 2 * β ≤ diagonal c G β k W (place j) := fun j h2 h3 => by
      have := kinetic_ge' hc hG hk (by omega) (hp j h2 h3); unfold diagonal; linarith
    have h2 := falls hβ (a := fun j => diagonal c G β k W (place j) - E) (y := y) hJ hJW (fun j h3 h4 => by
      have h5 := hd j h3 h4; have h6 := base j h3
      have h7 : (J : ℝ) ≤ j := by exact_mod_cast h3
      have h8 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
      have h9 : c * (G * ((J : ℝ) - 1 / 2)) ^ 2 ≤ c * (G * ((j : ℝ) - 1 / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hG.le (by linarith)) (by nlinarith) 2) hc
      linarith) hrow hend
    refine h2.trans ?_
    have h3 : |y (J - 1)| ≤ 1 := by rw [hy _ (by omega)]; exact entry_le h1 _
    have h4 : ∏ j ∈ Ico J (W + 1), β / (diagonal c G β k W (place j) - E - β) ≤ tiny c G β E J W := by
      refine Finset.prod_le_prod₀ (fun j hj => ?_) fun j hj => ?_
      all_goals
        rw [mem_Ico] at hj
        have h5 := hd j hj.1 (by omega)
        have h6 := base j hj.1
      · exact div_nonneg hβ.le (by linarith)
      · exact div_le_div_of_nonneg_left hβ.le h6 (by linarith)
    have h0 : 0 ≤ tiny c G β E J W := Finset.prod_nonneg fun j hj => div_nonneg hβ.le (base j (mem_Ico.1 hj).1).le
    exact (mul_le_mul h4 h3 (abs_nonneg _) h0).trans (by rw [mul_one])
  constructor
  · have h2 := side (fun j => W + j) (fun j _ _ => by push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]) (fun j _ _ => by omega)
      (fun j => pad x (W + j)) (fun _ _ => rfl) (pad_beyond x (by omega)) (fun j h3 _ => by
        have := row (W + j) (by omega)
        rw [ite_eq_right (by omega), show W + j - 1 = W + (j - 1) by omega] at this
        exact this)
    rw [show W + W = ((Fin.last (2 * W) : Fin (2 * W + 1)) : ℕ) by rw [Fin.val_last]; ring, pad_val] at h2
    exact h2
  · have h2 := side (fun j => W - j) (fun j _ h => by rw [Nat.cast_sub h, sub_sub_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]) (fun j _ _ => by omega)
      (fun j => if j ≤ W then pad x (W - j) else 0) (fun j h => ite_eq_left h) (ite_eq_right (by omega)) (fun j h3 h4 => by
        have := row (W - j) (by omega)
        rw [ite_eq_left h4, ite_eq_left (by omega), this, show W - (j - 1) = W - j + 1 by omega]
        by_cases h5 : j = W
        · rw [ite_eq_left (by omega), ite_eq_right (by omega)]; ring
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), show W - (j + 1) = W - j - 1 by omega]; ring)
    rw [ite_eq_left le_rfl, Nat.sub_self, show (0 : ℕ) = ((0 : Fin (2 * W + 1)) : ℕ) from rfl, pad_val] at h2
    exact h2

/-- Among more waves, a state of the code misses the equation at the two places just past the old ends only. -/
lemma among_residual {c G β k E : ℝ} (W : ℕ) {s : ℕ} (hs : 1 ≤ s) {x : Fin (2 * W + 1) → ℝ} (hx : ladder c G β k W *ᵥ x = E • x) :
    let r := ladder c G β k (W + s) *ᵥ among W s x - E • among W s x
    r ⬝ᵥ r = β ^ 2 * (x 0 ^ 2 + x (Fin.last _) ^ 2) := by
  intro r
  have hr : ∀ i, i < 2 * (W + s) + 1 → pad r i = if i + 1 = s then -β * x 0 else if i = s + (2 * W + 1) then -β * x (Fin.last _) else 0 := fun i hi => by
    have h1 : pad r i = (ladder c G β k (W + s) *ᵥ among W s x) ⟨i, hi⟩ - E * among W s x ⟨i, hi⟩ := dite_eq_left hi
    have h2 : among W s x ⟨i, hi⟩ = pad (among W s x) i := by unfold pad; rw [dite_eq_left hi]
    rw [h1, ladder, chain_mulVec, h2, pad_among, pad_among]
    simp only
    have h0 : pad x 0 = x 0 := pad_val x 0
    have hl : pad x (2 * W) = x (Fin.last _) := pad_val x (Fin.last _)
    rcases lt_trichotomy (i + 1) s with h | h | h
    · rw [ite_eq_right (show ¬ s ≤ i by omega), ite_eq_right (show ¬ s ≤ i + 1 by omega), ite_eq_right (show ¬ i + 1 = s by omega),
        ite_eq_right (show ¬ i = s + (2 * W + 1) by omega)]
      split_ifs with h3
      · ring
      · rw [pad_among, ite_eq_right (by omega)]; ring
    · rw [ite_eq_right (show ¬ s ≤ i by omega), ite_eq_left (show s ≤ i + 1 by omega), ite_eq_left h, show i + 1 - s = 0 by omega, h0]
      split_ifs with h3
      · ring
      · rw [pad_among, ite_eq_right (by omega)]; ring
    · obtain ⟨m, rfl⟩ : ∃ m, i = s + m := ⟨i - s, by omega⟩
      rw [ite_eq_left (show s ≤ s + m by omega), ite_eq_left (show s ≤ s + m + 1 by omega), ite_eq_right (show ¬ s + m + 1 = s by omega), diagonal_more,
        ite_eq_right (show ¬ s + m = 0 by omega), pad_among, show s + m - s = m by omega, show s + m + 1 - s = m + 1 by omega]
      rcases lt_trichotomy m (2 * W + 1) with h3 | h3 | h3
      · have h4 := congrFun hx ⟨m, h3⟩
        have h5 : x ⟨m, h3⟩ = pad x m := by unfold pad; rw [dite_eq_left h3]
        rw [ladder, chain_mulVec, Pi.smul_apply, smul_eq_mul, h5] at h4
        simp only at h4
        rw [ite_eq_right (show ¬ s + m = s + (2 * W + 1) by omega)]
        by_cases h6 : m = 0
        · subst h6; rw [ite_eq_right (by omega)]; rw [ite_eq_left rfl] at h4; linarith
        · rw [ite_eq_left (by omega), show s + m - 1 - s = m - 1 by omega]; rw [ite_eq_right h6] at h4; linarith
      · rw [h3, ite_eq_left rfl, ite_eq_left (by omega), pad_end, pad_beyond x (by omega), show s + (2 * W + 1) - 1 - s = 2 * W by omega, hl]; ring
      · rw [ite_eq_right (show ¬ s + m = s + (2 * W + 1) by omega), ite_eq_left (show s ≤ s + m - 1 by omega), pad_beyond x (show 2 * W + 1 ≤ m by omega),
          pad_beyond x (show 2 * W + 1 ≤ m + 1 by omega), pad_beyond x (show 2 * W + 1 ≤ s + m - 1 - s by omega)]; ring
  rw [dot_self, Finset.sum_congr rfl fun i hi => by rw [hr i (mem_range.1 hi)]]
  have e : ∀ i, (if i + 1 = s then -β * x 0 else if i = s + (2 * W + 1) then -β * x (Fin.last _) else 0) ^ 2
      = (if i = s - 1 then β ^ 2 * x 0 ^ 2 else 0) + if i = s + (2 * W + 1) then β ^ 2 * x (Fin.last _) ^ 2 else 0 := fun i => by
    by_cases h1 : i + 1 = s
    · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_right (by omega)]; ring
    · rw [ite_eq_right h1, ite_eq_right (show ¬ i = s - 1 by omega)]; split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [ite_eq_left (mem_range.2 (by omega)), ite_eq_left (mem_range.2 (by omega))]
  ring

/-- **The cut-off of the code**: however many waves are added to its own, the level moves by at most `√2·β` times the product `tiny`. The next level has to be
further
up than that, and than what `cut_off_coarse` allows it to come down. -/
theorem cut_off {c G β k : ℝ} (hc : 0 ≤ c) (hG : 0 < G) (hβ : 0 < β) (hk : |k| ≤ G / 2) {W J : ℕ} (hW : 1 ≤ W) (hJ : 1 ≤ J) (hJW : J ≤ W + 1) (s : ℕ)
    (n : Fin (2 * W + 1)) (hE : energy c G β k W n ≤ c * (G * ((J : ℝ) - 1 / 2)) ^ 2) {q : ℝ} (hq : √2 * β * tiny c G β (energy c G β k W n) J W ≤ q)
    (hn : (n : ℕ) + 1 < 2 * W + 1) (hnext : energy c G β k W ⟨n + 1, hn⟩ < c * (G * (W + 1 / 2)) ^ 2)
    (hgap : energy c G β k W n + q < energy c G β k W ⟨n + 1, hn⟩ - β ^ 2 / (c * (G * (W + 1 / 2)) ^ 2 - energy c G β k W ⟨n + 1, hn⟩)) :
    energy c G β k W n - q ≤ energy c G β k (W + s) ⟨n, by have := n.isLt; omega⟩ ∧ energy c G β k (W + s) ⟨n, by have := n.isLt; omega⟩ ≤ energy c G β k W n := by
  refine ⟨?_, more_waves_le c G β k W s n⟩
  set E := energy c G β k W n
  obtain ⟨x, hx, h1⟩ := exists_unit (ladder_symm c G β k W) n
  obtain ⟨t1, t2⟩ := last_waves hc hG hβ hk hJ hJW hE hx h1
  have ht : 0 ≤ tiny c G β E J W := (abs_nonneg _).trans t1
  have hq0 : 0 ≤ q := le_trans (by positivity) hq
  rcases Nat.eq_zero_or_pos s with h0 | hs
  · subst h0; change E - q ≤ E; linarith
  have hr := among_residual (c := c) (G := G) (β := β) (k := k) W hs hx
  set A := ladder_symm c G β k (W + s)
  -- some level is near
  obtain ⟨j, hj⟩ : ∃ j, |energy c G β k (W + s) j - E| ≤ q := by
    by_contra! hfar
    have h2 : ∑ j, share A (ladder c G β k (W + s) *ᵥ among W s x - E • among W s x) j * share A (ladder c G β k (W + s) *ᵥ among W s x - E • among W s x) j
        = ∑ j, (energy c G β k (W + s) j - E) ^ 2 * (share A (among W s x) j * share A (among W s x) j) :=
      Finset.sum_congr rfl fun j _ => by rw [share_sub, share_mulVec, share_smul]; change _ = (level A j - E) ^ 2 * _; ring
    have h3 : ∑ j, share A (among W s x) j * share A (among W s x) j = 1 := by rw [sum_share, among_dot, h1]
    have h4 : q ^ 2 * 1 < ∑ j, (energy c G β k (W + s) j - E) ^ 2 * (share A (among W s x) j * share A (among W s x) j) := by
      rw [← h3, Finset.mul_sum]
      have hlt : ∀ j, q ^ 2 < (energy c G β k (W + s) j - E) ^ 2 := fun j => by rw [← sq_abs (energy c G β k (W + s) j - E)]; exact pow_lt_pow_left₀ (hfar j) hq0 two_ne_zero
      refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (hlt j).le (mul_self_nonneg _)) ?_
      by_contra! hno
      have : ∑ j, share A (among W s x) j * share A (among W s x) j = 0 := Finset.sum_eq_zero fun j _ => by
        have h5 := hno j (mem_univ j)
        have h6 := mul_self_nonneg (share A (among W s x) j)
        have h7 := hlt j
        nlinarith
      rw [this] at h3; exact zero_ne_one h3
    simp only at hr
    rw [← h2, sum_share] at h4
    change _ < _ at h4
    have hr' := hr
    change (ladder c G β k (W + s) *ᵥ (among W s) x - E • (among W s) x) ⬝ᵥ (ladder c G β k (W + s) *ᵥ (among W s) x - E • (among W s) x) = _ at hr'
    rw [hr'] at h4
    have h5 : x 0 ^ 2 ≤ tiny c G β E J W ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) t2 2
    have h6 : x (Fin.last _) ^ 2 ≤ tiny c G β E J W ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) t1 2
    have h7 : (√2 * β * tiny c G β E J W) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)] at h7
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h5 h6) (sq_nonneg β)]
  -- and it can only be the level of the same number
  have h2 := abs_le.1 hj
  by_contra! hlt
  have hnj : (n : ℕ) < j := by
    by_contra! hle
    have := level_mono A (show j ≤ ⟨(n : ℕ), by have := n.isLt; omega⟩ from hle)
    change energy c G β k (W + s) j ≤ energy c G β k (W + s) _ at this
    linarith
  have h3 := level_mono A (show (⟨(n : ℕ) + 1, by omega⟩ : Fin (2 * (W + s) + 1)) ≤ j from hnj)
  change energy c G β k (W + s) _ ≤ energy c G β k (W + s) j at h3
  have h6 := cut_off_coarse hc hG hβ hk hW s ⟨(n : ℕ) + 1, hn⟩ hnext
  linarith

/-! ### The velocity -/

private lemma ladder_diff (c G β k k' : ℝ) (W : ℕ) (y : Fin (2 * W + 1) → ℝ) (i : Fin (2 * W + 1)) :
    (ladder c G β k' W *ᵥ y) i - (ladder c G β k W *ᵥ y) i = c * (k' - k) * (2 * (k + G * ((i : ℕ) - W)) + (k' - k)) * y i := by
  rw [ladder, ladder, chain_mulVec, chain_mulVec]; unfold diagonal; ring

/-- A level moves by no more than the matrix does. -/
lemma energy_near {c : ℝ} (hc : 0 ≤ c) (G β k k' : ℝ) (W : ℕ) (n : Fin (2 * W + 1)) :
    |energy c G β k' W n - energy c G β k W n| ≤ c * |k' - k| * (2 * (|k| + |G| * W) + |k' - k|) := by
  set δ := c * |k' - k| * (2 * (|k| + |G| * W) + |k' - k|)
  have hd : ∀ x : Fin (2 * W + 1) → ℝ, |x ⬝ᵥ ladder c G β k' W *ᵥ x - x ⬝ᵥ ladder c G β k W *ᵥ x| ≤ δ * (x ⬝ᵥ x) := fun x => by
    simp only [dotProduct]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, ladder_diff, show x i * (c * (k' - k) * (2 * (k + G * ((i : ℕ) - W)) + (k' - k)) * x i)
      = c * (k' - k) * (2 * (k + G * ((i : ℕ) - W)) + (k' - k)) * (x i * x i) by ring, abs_mul, abs_of_nonneg (mul_self_nonneg (x i)), abs_mul, abs_mul,
          abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_self_nonneg _)
    have hi : |((i : ℕ) : ℝ) - W| ≤ W := by
      have : ((i : ℕ) : ℝ) ≤ 2 * W := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
      rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    calc |2 * (k + G * ((i : ℕ) - W)) + (k' - k)| ≤ |2 * (k + G * ((i : ℕ) - W))| + |k' - k| := abs_add_le _ _
      _ ≤ 2 * (|k| + |G| * W) + |k' - k| := by
        rw [abs_mul, abs_two]
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul]; gcongr
  let J : (Fin (2 * W + 1) → ℝ) →ₗ[ℝ] Fin (2 * W + 1) → ℝ := LinearMap.id
  have hJ : ∀ x, J x ⬝ᵥ J x = x ⬝ᵥ x := fun _ => rfl
  rw [abs_le]
  constructor
  · have := level_le_level (ladder_symm c G β k W) (ladder_symm c G β k' W) (δ := δ) J hJ (fun x => by
      have := (abs_le.1 (hd x)).1; simp only [J, LinearMap.id_apply]; linarith) n
    unfold energy; linarith
  · have := level_le_level (ladder_symm c G β k' W) (ladder_symm c G β k W) (δ := δ) J hJ (fun x => by
      have := (abs_le.1 (hd x)).2; simp only [J, LinearMap.id_apply]; linarith) n
    unfold energy; linarith

/-- The state of a level, wave by wave from the first, which is set to 1. -/
noncomputable def climbing (d : ℕ → ℝ) (β E : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => (d 0 - E) / β
  | i + 2 => (d (i + 1) - E) / β * climbing d β E (i + 1) - climbing d β E i

private lemma state_climbs {c G β k E : ℝ} (hβ : β ≠ 0) {W : ℕ} {x : Fin (2 * W + 1) → ℝ} (hx : ladder c G β k W *ᵥ x = E • x) :
    ∀ i, i ≤ 2 * W → pad x i = pad x 0 * climbing (diagonal c G β k W) β E i ∧ (i + 1 ≤ 2 * W → pad x (i + 1) = pad x 0 * climbing (diagonal c G β k W) β E (i + 1)) := by
  have row : ∀ i, i ≤ 2 * W → (diagonal c G β k W i - E) * pad x i = β * ((if i = 0 then 0 else pad x (i - 1)) + pad x (i + 1)) := fun i hi => by
    have h2 := congrFun hx ⟨i, by omega⟩
    rw [ladder, chain_mulVec, Pi.smul_apply, smul_eq_mul] at h2
    have h3 : pad x i = x ⟨i, by omega⟩ := dite_eq_left (by omega)
    rw [h3]
    simp only at h2
    split_ifs at h2 ⊢ <;> linarith
  intro i
  induction i with
  | zero =>
    refine fun _ => ⟨by simp [climbing], fun _ => ?_⟩
    have := row 0 (by omega)
    rw [ite_eq_left rfl] at this
    rw [climbing, mul_div_assoc', eq_div_iff hβ]; linarith
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2 hi, fun h3 => ?_⟩
    have := row (i + 1) hi
    rw [ite_eq_right (by omega), Nat.add_sub_cancel, h1, h2 hi] at this
    rw [climbing]
    field_simp
    linarith

private lemma climbing_state {c G β k : ℝ} (hβ : β ≠ 0) (W : ℕ) (n : Fin (2 * W + 1)) :
    let u : Fin (2 * W + 1) → ℝ := fun i => climbing (diagonal c G β k W) β (energy c G β k W n) i
    ladder c G β k W *ᵥ u = energy c G β k W n • u := by
  intro u
  obtain ⟨x, hx, h1⟩ := exists_unit (ladder_symm c G β k W) n
  have hs : x = pad x 0 • u := by
    funext i
    have := (state_climbs hβ hx i (Nat.lt_succ_iff.1 i.isLt)).1
    rw [pad_val] at this
    exact this
  have h0 : pad x 0 ≠ 0 := fun h0 => by rw [h0, zero_smul] at hs; rw [hs] at h1; simp at h1
  rw [hs, mulVec_smul, smul_comm] at hx
  exact smul_right_injective _ h0 hx

/-- What `velocity` adds up, times `ħ`: the mean of `ħ²q/m` in the state `x`. -/
noncomputable def drift (c G k : ℝ) (W : ℕ) (x : Fin (2 * W + 1) → ℝ) : ℝ := ∑ i : Fin (2 * W + 1), 2 * c * (k + G * ((i : ℕ) - W)) * x i ^ 2

/-- **The velocity is the slope of the band**: `dE/dk` is the mean of `2cq = ħ²q/m` in the normalised state, for every band, if the lattice has any depth. Then no
two levels
are ever the same, so that the state is one but for its sign. -/
theorem velocity_eq {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (G k : ℝ) (W : ℕ) (n : Fin (2 * W + 1)) {x : Fin (2 * W + 1) → ℝ}
    (hx : ladder c G β k W *ᵥ x = energy c G β k W n • x) (h1 : x ⬝ᵥ x = 1) : HasDerivAt (fun k => energy c G β k W n) (drift c G k W x) k := by
  set E : ℝ → ℝ := fun k => energy c G β k W n with hEdef
  have hE : Tendsto E (𝓝 k) (𝓝 (E k)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k' => c * |k' - k| * (2 * (|k| + |G| * W) + |k' - k|)) (fun _ => dist_nonneg)
        (fun k' => by rw [Real.dist_eq]; exact energy_near hc G β k k' W n) ?_
    have : Tendsto (fun k' => c * |k' - k| * (2 * (|k| + |G| * W) + |k' - k|)) (𝓝 k) (𝓝 (c * |k - k| * (2 * (|k| + |G| * W) + |k - k|))) :=
      Continuous.tendsto (by fun_prop) k
    simpa using this
  let u : ℝ → ℕ → ℝ := fun k' => climbing (diagonal c G β k' W) β (E k')
  have hu : ∀ i, Tendsto (fun k' => u k' i) (𝓝 k) (𝓝 (u k i)) := by
    have hd : ∀ i, Tendsto (fun k' => diagonal c G β k' W i) (𝓝 k) (𝓝 (diagonal c G β k W i)) := fun i => Continuous.tendsto (by unfold diagonal; fun_prop) k
    have both : ∀ i, Tendsto (fun k' => u k' i) (𝓝 k) (𝓝 (u k i)) ∧ Tendsto (fun k' => u k' (i + 1)) (𝓝 k) (𝓝 (u k (i + 1))) := by
      intro i
      induction i with
      | zero => exact ⟨tendsto_const_nhds, ((hd 0).sub hE).div_const β⟩
      | succ i ih => exact ⟨ih.2, ((((hd (i + 1)).sub hE).div_const β).mul ih.2).sub ih.1⟩
    exact fun i => (both i).1
  have hsum : Tendsto (fun k' => ∑ i : Fin (2 * W + 1), u k i * u k' i) (𝓝 k) (𝓝 (∑ i : Fin (2 * W + 1), u k i * u k i)) :=
    tendsto_finsetSum _ fun i _ => (hu i).const_mul _
  -- the state that is known both ways
  have hs : ∀ i : Fin (2 * W + 1), x i = pad x 0 * u k i := fun i => by
    have := (state_climbs hβ.ne' hx i (Nat.lt_succ_iff.1 i.isLt)).1; rwa [pad_val] at this
  have hself : pad x 0 ^ 2 * ∑ i : Fin (2 * W + 1), u k i * u k i = 1 := by
    rw [← h1, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hs]; ring
  have hN : ∑ i : Fin (2 * W + 1), u k i * u k i ≠ 0 := fun h => by rw [h, mul_zero] at hself; exact zero_ne_one hself
  have hlim : Tendsto (fun k' => (∑ i : Fin (2 * W + 1), c * (2 * (k + G * ((i : ℕ) - W)) + (k' - k)) * (u k i * u k' i)) / ∑ i : Fin (2 * W + 1), u k i * u k' i)
      (𝓝 k) (𝓝 (drift c G k W x)) := by
    have hd : drift c G k W x = (∑ i : Fin (2 * W + 1), c * (2 * (k + G * ((i : ℕ) - W)) + (k - k)) * (u k i * u k i)) / ∑ i : Fin (2 * W + 1), u k i * u k i := by
      rw [eq_div_iff hN, drift, Finset.sum_congr rfl fun i _ => by rw [hs, mul_pow, show 2 * c * (k + G * ((i : ℕ) - W)) * (pad x 0 ^ 2 * u k i ^ 2)
        = pad x 0 ^ 2 * (c * (2 * (k + G * ((i : ℕ) - W)) + (k - k)) * (u k i * u k i)) by ring], ← Finset.mul_sum]
      linear_combination (∑ i : Fin (2 * W + 1), c * (2 * (k + G * ((i : ℕ) - W)) + (k - k)) * (u k i * u k i)) * hself
    rw [hd]
    refine Tendsto.div ?_ ?_ hN
    · refine tendsto_finsetSum _ fun i _ => ?_
      exact (Continuous.tendsto (f := fun k' => c * (2 * (k + G * ((i : ℕ) - W)) + (k' - k))) (by fun_prop) k).mul ((hu i).const_mul _)
    · exact hsum
  have hne : ∀ᶠ k' in 𝓝 k, ∑ i : Fin (2 * W + 1), u k i * u k' i ≠ 0 := hsum.eventually_ne hN
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with k' h2 h3
  have h4 : k' - k ≠ 0 := sub_ne_zero.2 h3
  -- `u·H'u' − u·Hu'`, both ways
  have e1 := climbing_state (c := c) (G := G) (β := β) (k := k') hβ.ne' W n
  have e2 := climbing_state (c := c) (G := G) (β := β) (k := k) hβ.ne' W n
  simp only at e1 e2
  set v : Fin (2 * W + 1) → ℝ := fun i => u k i
  set v' : Fin (2 * W + 1) → ℝ := fun i => u k' i
  change ladder c G β k' W *ᵥ v' = E k' • v' at e1
  change ladder c G β k W *ᵥ v = E k • v at e2
  have hT : (ladder c G β k W)ᵀ = ladder c G β k W := by simpa [conjTranspose_eq_transpose_of_trivial] using (ladder_symm c G β k W).eq
  have e3 : v ⬝ᵥ ladder c G β k W *ᵥ v' = E k * (v ⬝ᵥ v') := by rw [dotProduct_mulVec, ← mulVec_transpose, hT, e2, smul_dotProduct, smul_eq_mul]
  have e4 : v ⬝ᵥ ladder c G β k' W *ᵥ v' = E k' * (v ⬝ᵥ v') := by rw [e1, dotProduct_smul, smul_eq_mul]
  have e5 : v ⬝ᵥ ladder c G β k' W *ᵥ v' - v ⬝ᵥ ladder c G β k W *ᵥ v' = (k' - k) * ∑ i : Fin (2 * W + 1),
      c * (2 * (k + G * ((i : ℕ) - W)) + (k' - k)) * (u k i * u k' i) := by
    simp only [dotProduct]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, ladder_diff]; ring
  rw [e3, e4, ← sub_mul] at e5
  rw [slope_def_field, div_eq_div_iff h2 h4]
  change _ = (E k' - E k) * (v ⬝ᵥ v')
  rw [e5]; ring

/-- At the edges of the folded band too: the slope of what `energy` gives is `ħ` times what `velocity` gives, wherever `k` is not folded to the edge itself. -/
theorem band_velocity {c β G : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hG : 0 < G) (W : ℕ) (n : Fin (2 * W + 1)) {k : ℝ} (hk : -(G / 2) < fold G k) {x : Fin (2 * W + 1) → ℝ}
    (hx : ladder c G β (fold G k) W *ᵥ x = energy c G β (fold G k) W n • x) (h1 : x ⬝ᵥ x = 1) : HasDerivAt (bandEnergy c G β W n) (drift c G (fold G k) W x) k := by
  have h := velocity_eq hc hβ G (fold G k) W n hx h1
  have h2 := (fold_mem hG k).2
  set j := ⌊k / G + 1 / 2⌋
  have near : ∀ᶠ k' in 𝓝 k, fold G k' = k' - G * j := by
    have hk1 : k ∈ Set.Ioo (G * j - G / 2) (G * j + G / 2) := by unfold fold at hk h2; constructor <;> linarith
    filter_upwards [Ioo_mem_nhds hk1.1 hk1.2] with k' hk'
    have : ⌊k' / G + 1 / 2⌋ = j := by
      rw [Int.floor_eq_iff]
      have h3 : G * (k' / G) = k' := by field_simp
      obtain ⟨a, b⟩ := hk'
      constructor <;> nlinarith
    rw [fold, this]
  have h3 : HasDerivAt (fun k' : ℝ => k' - G * j) 1 k := (hasDerivAt_id k).sub_const _
  have h4 : HasDerivAt (fun k' => energy c G β (k' - G * j) W n) (drift c G (fold G k) W x * 1) k := HasDerivAt.comp k (h₂ := fun k => energy c G β k W n) h h3
  rw [mul_one] at h4
  exact h4.congr_of_eventuallyEq (near.mono fun k' hk' => by rw [bandEnergy, hk'])

/-- **How far a force carries a packet**: with `k = k₀ + Ft/ħ` and the velocity of the band, it has gone `(E(k) − E(k₀))/F` at any time. From the bottom of the band
to its
edge that is `swing`. -/
theorem swings {c β F ħ : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hF : F ≠ 0) (hħ : ħ ≠ 0) (G k₀ : ℝ) (W : ℕ) (n : Fin (2 * W + 1)) {X : ℝ → ℝ}
    (hX : ∀ t, HasDerivAt X (deriv (fun k => energy c G β k W n) (k₀ + F * t / ħ) / ħ) t) (t : ℝ) :
    X t - X 0 = (energy c G β (k₀ + F * t / ħ) W n - energy c G β k₀ W n) / F := by
  have hd : ∀ t, HasDerivAt (fun t => X t - energy c G β (k₀ + F * t / ħ) W n / F) 0 t := fun t => by
    obtain ⟨x, hx, h1⟩ := exists_unit (ladder_symm c G β (k₀ + F * t / ħ) W) n
    have h2 := velocity_eq hc hβ G (k₀ + F * t / ħ) W n hx h1
    have h3 : HasDerivAt (fun t => k₀ + F * t / ħ) (F / ħ) t := by simpa using (((hasDerivAt_id t).const_mul F).div_const ħ).const_add k₀
    have h4 := (HasDerivAt.comp t (h₂ := fun k => energy c G β k W n) h2 h3).div_const F
    have h5 := (hX t).fun_sub h4
    rw [h2.deriv] at h5
    refine h5.congr_deriv ?_
    field_simp
    ring
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [mul_zero, zero_div, add_zero] at this
  rw [sub_div]; linarith

/-- After `bloch_period`, `2πħ/(Fd)`, the force has brought `k` back to the same place in the band. -/
theorem bloch_period_eq {d F ħ : ℝ} (hd : 0 < d) (hF : F ≠ 0) (hħ : ħ ≠ 0) (k₀ t : ℝ) :
    fold (2 * Real.pi / d) (k₀ + F * (t + 2 * Real.pi * ħ / (F * d)) / ħ) = fold (2 * Real.pi / d) (k₀ + F * t / ħ) := by
  have hG : 0 < 2 * Real.pi / d := by positivity
  have e : k₀ + F * (t + 2 * Real.pi * ħ / (F * d)) / ħ = (k₀ + F * t / ħ) + 2 * Real.pi / d * ((1 : ℤ) : ℝ) := by push_cast; field_simp; ring
  rw [e]; unfold fold
  rw [show ((k₀ + F * t / ħ) + 2 * Real.pi / d * ((1 : ℤ) : ℝ)) / (2 * Real.pi / d) + 1 / 2 = (k₀ + F * t / ħ) / (2 * Real.pi / d) + 1 / 2 + ((1 : ℤ)
      : ℝ) by field_simp; ring,
    Int.floor_add_intCast]
  push_cast; ring

/-! ### Which band a state is in -/

section Bands

variable {M N W : ℕ}

/-- `_cells`: where on the momenta of the grid the wave `j` of the crystal momentum number `r` sits. The grid holds `M` periods, and `N/2` is its `k = 0`. -/
def place (M N W : ℕ) (r : Fin M) (j : Fin (2 * W + 1)) : ℤ := ((r : ℕ) : ℤ) - (M / 2 : ℕ) + (N / 2 : ℕ) + M * (((j : ℕ) : ℤ) - W)

/-- **No momentum is counted twice.** -/
theorem cells_once : Function.Injective fun p : Fin M × Fin (2 * W + 1) => place M N W p.1 p.2 := by
  rintro ⟨r, j⟩ ⟨r', j'⟩ h
  simp only [place] at h
  have h1 := r.isLt
  have h2 := r'.isLt
  have h3 : (M : ℤ) * (((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ)) = ((r' : ℕ) : ℤ) - (r : ℕ) := by linarith
  have h4 : ((j : ℕ) : ℤ) = ((j' : ℕ) : ℤ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h5 | h5
    · have : (M : ℤ) * (((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ)) ≤ M * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
    · have : (M : ℤ) * 1 ≤ M * (((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega
  rw [h4, sub_self, mul_zero] at h3
  have e1 : r = r' := Fin.ext (by omega)
  have e2 : j = j' := Fin.ext (by omega)
  rw [e1, e2]

/-- **And none is missed** that is `W` whole steps of `G`, or less, away from 0. -/
theorem cells_all (hM : 0 < M) {m : ℤ} (hm : |m - (N / 2 : ℕ)| ≤ M * W) : ∃ (r : Fin M) (j : Fin (2 * W + 1)), place M N W r j = m := by
  set a := m - (N / 2 : ℕ) + (M / 2 : ℕ) with ha
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h1 := Int.emod_nonneg a hM'.ne'
  have h2 := Int.emod_lt_of_pos a hM'
  have h3 := Int.emod_add_mul_ediv a M
  obtain ⟨h4, h5⟩ := abs_le.1 hm
  have h6 : -(W : ℤ) ≤ a / M := by rw [Int.le_ediv_iff_mul_le hM']; nlinarith
  have h7 : a / M ≤ W := by rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hM']; nlinarith [show ((M / 2 : ℕ) : ℤ) < M by omega]
  refine ⟨⟨(a % M).toNat, by omega⟩, ⟨(a / M + W).toNat, by omega⟩, ?_⟩
  simp only [place]
  rw [Int.toNat_of_nonneg h1, Int.toNat_of_nonneg (by omega), add_sub_cancel_right]
  linarith

open Complex

/-- A value on the grid's momenta, and 0 off them. -/
noncomputable def onGrid (φ : Fin N → ℂ) (m : ℤ) : ℂ := if h : 0 ≤ m ∧ m < N then φ ⟨m.toNat, by omega⟩ else 0

/-- `populations`, before the factor `dk`: `U r` has the states at the crystal momentum `r` in its columns, lowest first. -/
noncomputable def population (U : Fin M → Matrix (Fin (2 * W + 1)) (Fin (2 * W + 1)) ℝ) (φ : Fin N → ℂ) (n : Fin (2 * W + 1)) : ℝ :=
  ∑ r, normSq (∑ j, (U r j n : ℂ) * onGrid φ (place M N W r j))

private lemma parseval {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1) (z : Fin n → ℂ) : ∑ b, normSq (∑ j, (U j b : ℂ) * z j) = ∑ j, normSq (z j) := by
  have h : ∀ y : Fin n → ℝ, ∑ b, (∑ j, U j b * y j) ^ 2 = ∑ j, y j ^ 2 := fun y => by
    have h1 : ∑ b, (∑ j, U j b * y j) ^ 2 = (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ y) := by simp only [dotProduct, mulVec, transpose_apply, sq]
    have h2 : (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ y) = y ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hU, one_mulVec]
    rw [h1, h2]; simp only [dotProduct, sq]
  have hre : ∀ b, normSq (∑ j, (U j b : ℂ) * z j) = (∑ j, U j b * (z j).re) ^ 2 + (∑ j, U j b * (z j).im) ^ 2 := fun b => by
    rw [normSq_apply, re_sum, im_sum]; simp; ring
  simp only [hre, Finset.sum_add_distrib, h, normSq_apply, ← sq]

/-- **All bands together** have exactly what lies on the momenta that some cell reaches. -/
theorem shares_add {U : Fin M → Matrix (Fin (2 * W + 1)) (Fin (2 * W + 1)) ℝ} (hU : ∀ r, U r * (U r)ᵀ = 1) (φ : Fin N → ℂ) :
    ∑ n, population U φ n = ∑ m ∈ univ.filter (fun m : Fin N => ∃ p : Fin M × Fin (2 * W + 1), place M N W p.1 p.2 = ((m : ℕ) : ℤ)), normSq (φ m) := by
  classical
  simp only [population]
  rw [Finset.sum_comm]
  simp only [parseval (hU _)]
  rw [← Fintype.sum_prod_type (f := fun p : Fin M × Fin (2 * W + 1) => normSq (onGrid φ (place M N W p.1 p.2)))]
  have h1 : ∑ p : Fin M × Fin (2 * W + 1), normSq (onGrid φ (place M N W p.1 p.2))
      = ∑ p : Fin M × Fin (2 * W + 1) with 0 ≤ place M N W p.1 p.2 ∧ place M N W p.1 p.2 < N, normSq (onGrid φ (place M N W p.1 p.2)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · rw [onGrid, dite_eq_right h, map_zero]
  rw [h1]
  refine Finset.sum_bij (fun p hp => ⟨(place M N W p.1 p.2).toNat, by rw [Finset.mem_filter] at hp; omega⟩) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨mem_univ _, p, (Int.toNat_of_nonneg hp.2.1).symm⟩
  · intro p hp q hq h
    rw [Finset.mem_filter] at hp hq
    refine cells_once (N := N) ?_
    have := congrArg Fin.val h
    simp only at this ⊢
    omega
  · intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨p, hp⟩ := hm.2
    have := m.isLt
    exact ⟨p, by rw [Finset.mem_filter]; exact ⟨mem_univ _, by omega, by omega⟩, Fin.ext (by simp only; omega)⟩
  · intro p hp
    rw [Finset.mem_filter] at hp
    rw [onGrid, dite_eq_left hp.2]

/-- **A packet lies in its band alone**, if all of its waves are on the grid: `w r` is its weight at the crystal momentum `r`. -/
theorem packet_in_band {U : Fin M → Matrix (Fin (2 * W + 1)) (Fin (2 * W + 1)) ℝ} (hU : ∀ r, (U r)ᵀ * U r = 1) (w : Fin M → ℂ) (n₀ : Fin (2 * W + 1)) {φ : Fin N → ℂ}
    (hφ : ∀ r j, onGrid φ (place M N W r j) = w r * U r j n₀) (n : Fin (2 * W + 1)) :
    population U φ n = if n = n₀ then ∑ r, normSq (w r) else 0 := by
  have h : ∀ r, ∑ j, (U r j n : ℂ) * onGrid φ (place M N W r j) = if n = n₀ then w r else 0 := fun r => by
    have h1 := congrFun (congrFun (hU r) n) n₀
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    simp only [transpose_apply] at h1
    have h2 : ∑ j, (U r j n : ℂ) * onGrid φ (place M N W r j) = w r * ((∑ j, U r j n * U r j n₀ : ℝ) : ℂ) := by
      rw [ofReal_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hφ]; push_cast; ring
    rw [h2, h1]; split_ifs <;> simp
  simp only [population, h]
  split_ifs <;> simp

end Bands

end QMKitChecks.Lattice
