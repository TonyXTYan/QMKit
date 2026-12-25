/-
Numerov's rule in `solve1d.shoot`: what it solves, and how good its levels are.
-/
import QMKitChecks.GridState

/-!
# Numerov's rule

`solve1d.shoot` starts at the left wall with 0 and `h` and goes from point to point by Numerov's rule. A level is an `E` at which it arrives at the right
wall with 0 (`mismatch`).

* `mismatch_zero` : these `E` are the levels of a symmetric matrix, `V` plus `(c / h²) T (1 - T / 12)⁻¹` where `solve1d.eigen` has `V + (c / h²) T`. So they are `n`
  real numbers, one below the other.
* `numerov_near` : there is one of them within `(7 / 480) c K h⁴` times the length of `ψ` of every true level. `K` bounds the fourth derivative of `ψ''`. On
  the same points the levels of `solve1d.eigen` are good to `h²`.
* `numerov_level` : it is the one with as many levels below it as the state has zeros, if the true levels are far enough apart.
* `walls_do_not_count` : the values of `V` at the walls, which the code makes up, change `mismatch` by a factor and no level.
-/

namespace QMKitChecks.GridError

open Matrix Set QMKitChecks.Levels

/-- `ψ` at the points `0, h, 2h, …` as `shoot` works it out; `g j` stands for `h² (V j - E) / 12 c`. -/
noncomputable def shoot (h : ℝ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => h
  | j + 2 => (2 * (1 + 5 * g (j + 1)) * shoot h g (j + 1) - (1 - g j) * shoot h g j) / (1 - g (j + 2))

/-- What it is without the division: `φ = (1 - g) ψ` is bent by `12 g ψ`. -/
lemma shoot_bend {h : ℝ} {g : ℕ → ℝ} {j : ℕ} (hg : 1 - g (j + 2) ≠ 0) :
    (1 - g (j + 2)) * shoot h g (j + 2) - 2 * ((1 - g (j + 1)) * shoot h g (j + 1)) + (1 - g j) * shoot h g j = 12 * g (j + 1) * shoot h g (j + 1) := by
  rw [shoot, mul_div_cancel₀ _ hg]; ring

/-- The value of `V` at the left wall does not matter, and that at the right one is a factor in `mismatch` alone. -/
theorem walls_do_not_count {h : ℝ} {g g' : ℕ → ℝ} {n : ℕ} (hgg : ∀ j, 1 ≤ j → j ≤ n → g j = g' j) :
    (∀ j ≤ n, shoot h g j = shoot h g' j) ∧ (1 - g (n + 1) ≠ 0 → 1 - g' (n + 1) ≠ 0 → (1 - g (n + 1)) * shoot h g (n + 1) = (1 - g' (n + 1)) * shoot h g' (n + 1) ∨ n = 0) := by
  have h1 : ∀ j ≤ n, shoot h g j = shoot h g' j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      match j with
      | 0 => rfl
      | 1 => rfl
      | j + 2 =>
        rw [shoot, shoot, ih (j + 1) (by omega) (by omega), ih j (by omega) (by omega), hgg (j + 1) (by omega) (by omega), hgg (j + 2) (by omega) hj]
        rcases Nat.eq_zero_or_pos j with rfl | h0
        · simp [shoot]
        · rw [hgg j h0 (by omega)]
  refine ⟨h1, fun a b => ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact .inr h0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  left
  have e1 := shoot_bend (h := h) (j := m) a
  have e2 := shoot_bend (h := h) (j := m) b
  rw [← h1 (m + 1) le_rfl, ← h1 m (by omega), ← hgg (m + 1) (by omega) le_rfl] at e2
  have e3 : (1 - g m) * shoot h g m = (1 - g' m) * shoot h g m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [shoot]
    · rw [hgg m hm (by omega)]
  linarith

/-! ### The matrix of Numerov's rule -/

section matrix
variable (n : ℕ)

/-- `2` on the diagonal and `-1` beside it: minus the second difference, with 0 at the walls. -/
def bend : Matrix (Fin n) (Fin n) ℝ := chain (fun _ => 2) (fun _ => -1) n

/-- Numerov's mean of a point and its neighbours, `(y₋ + 10 y + y₊) / 12`. -/
noncomputable def blend : Matrix (Fin n) (Fin n) ℝ := 1 - (1 / 12 : ℝ) • bend n

variable {n}

lemma bend_symm : (bend n)ᵀ = bend n := by
  have := (chain_symm (fun _ => 2) (fun _ => -1) n).eq
  simpa [bend, conjTranspose_eq_transpose_of_trivial] using this

lemma bend_mulVec (x : Fin n → ℝ) (i : Fin n) : (bend n *ᵥ x) i = 2 * wall x (i + 1) - wall x i - wall x (i + 2) := by
  have h1 : bend n = grid (fun _ => 0) 1 1 n := by simp [bend, grid]
  rw [h1, grid_mulVec]; ring

lemma blend_mulVec (x : Fin n → ℝ) (i : Fin n) : (blend n *ᵥ x) i = (wall x i + 10 * wall x (i + 1) + wall x (i + 2)) / 12 := by
  rw [blend, sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, bend_mulVec, smul_eq_mul]
  have : wall x (i + 1) = x i := by simp [wall, pad]
  rw [this]; ring

/-- The mean takes away a third at most. -/
lemma blend_form (x : Fin n → ℝ) : 2 / 3 * (x ⬝ᵥ x) ≤ x ⬝ᵥ blend n *ᵥ x := by
  have h1 : x ⬝ᵥ bend n *ᵥ x = ∑ j ∈ Finset.range (n + 1), (wall x (j + 1) - wall x j) ^ 2 := by
    have := grid_form (fun _ => 0) 1 1 x
    simp only [zero_mul, Finset.sum_const_zero, add_zero, one_pow, div_one, one_mul] at this
    rw [← this]; congr 1; simp [bend, grid]
  have h2 : ∑ j ∈ Finset.range (n + 1), (wall x (j + 1) - wall x j) ^ 2 ≤ 4 * (x ⬝ᵥ x) := by
    rw [dot_wall]
    refine (Finset.sum_le_sum (g := fun j => 2 * wall x (j + 1) ^ 2 + 2 * wall x j ^ 2) fun j _ => by nlinarith [sq_nonneg (wall x (j + 1) + wall x j)]).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_range_succ, wall_end, Finset.sum_range_succ' (fun j => 2 * wall x j ^ 2), show wall x 0 = 0 from rfl, ← Finset.mul_sum]
    ring
  rw [blend, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, h1, smul_eq_mul]
  linarith

/-- So it can be undone, and that makes nothing longer than by a half. -/
lemma blend_long (x : Fin n → ℝ) : 4 / 9 * (x ⬝ᵥ x) ≤ (blend n *ᵥ x) ⬝ᵥ (blend n *ᵥ x) := by
  have h1 := blend_form x
  have h2 : 0 ≤ (blend n *ᵥ x - (2 / 3 : ℝ) • x) ⬝ᵥ (blend n *ᵥ x - (2 / 3 : ℝ) • x) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h2
  rw [dotProduct_comm (blend n *ᵥ x) x] at h2
  linarith

lemma blend_unit : IsUnit (blend n).det := by
  rw [isUnit_iff_ne_zero]
  intro h
  obtain ⟨x, hx, h0⟩ := exists_mulVec_eq_zero_iff.mpr h
  have := blend_long x
  rw [h0, dotProduct_zero] at this
  have h1 : x ⬝ᵥ x = 0 := le_antisymm (by linarith) (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  exact hx (dotProduct_self_eq_zero.mp h1)

lemma blend_symm : (blend n)ᵀ = blend n := by rw [blend, transpose_sub, transpose_one, transpose_smul, bend_symm]

lemma bend_blend : bend n * blend n = blend n * bend n := by rw [blend, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]

lemma bend_inv : bend n * (blend n)⁻¹ = (blend n)⁻¹ * bend n := by
  have h1 := nonsing_inv_mul _ (blend_unit (n := n))
  have h2 := mul_nonsing_inv _ (blend_unit (n := n))
  calc bend n * (blend n)⁻¹ = (blend n)⁻¹ * (blend n * bend n) * (blend n)⁻¹ := by rw [← mul_assoc, h1, one_mul]
    _ = (blend n)⁻¹ * bend n := by rw [← bend_blend, mul_assoc, mul_assoc, h2, mul_one]

/-- The matrix whose levels `shoot` finds. `v` are the values of the potential at the points. -/
noncomputable def numerov (v : Fin n → ℝ) (c h : ℝ) : Matrix (Fin n) (Fin n) ℝ := (c / h ^ 2) • (bend n * (blend n)⁻¹) + diagonal v

lemma numerov_symm (v : Fin n → ℝ) (c h : ℝ) : (numerov v c h).IsHermitian := by
  have : (numerov v c h)ᵀ = numerov v c h := by
    rw [numerov, transpose_add, transpose_smul, transpose_mul, diagonal_transpose, transpose_nonsing_inv, blend_symm, bend_symm, bend_inv]
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, this]

/-- The mean of the equation: with no inverse in it. -/
lemma numerov_blend (v : Fin n → ℝ) (c h E : ℝ) (y : Fin n → ℝ) :
    blend n *ᵥ (numerov v c h *ᵥ y - E • y) = (c / h ^ 2) • (bend n *ᵥ y) + blend n *ᵥ (fun i => (v i - E) * y i) := by
  have h2 := mul_nonsing_inv _ (blend_unit (n := n))
  have h1 : numerov v c h *ᵥ y - E • y = (c / h ^ 2) • ((blend n)⁻¹ *ᵥ (bend n *ᵥ y)) + fun i => (v i - E) * y i := by
    ext i
    rw [numerov, bend_inv, add_mulVec, smul_mulVec, ← mulVec_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_diagonal]; ring
  rw [h1, mulVec_add, mulVec_smul, mulVec_mulVec, h2, one_mulVec]

end matrix

/-! ### What `shoot` finds -/

/-- **`mismatch` is 0 exactly at the levels of that matrix**, on any grid on which no `1 - h² (V - E) / 12 c` is 0. -/
theorem mismatch_zero {h c E : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} (v : ℕ → ℝ) (hg : ∀ j, 1 - h ^ 2 * (v j - E) / (12 * c) ≠ 0) :
    shoot h (fun j => h ^ 2 * (v j - E) / (12 * c)) (n + 1) = 0 ↔ ∃ x : Fin n → ℝ, x ≠ 0 ∧ numerov (fun i => v (i + 1)) c h *ᵥ x = E • x := by
  set g : ℕ → ℝ := fun j => h ^ 2 * (v j - E) / (12 * c) with hgdef
  have hgv : ∀ j, (v j - E) = 12 * c / h ^ 2 * g j := fun j => by rw [hgdef]; field_simp
  -- the equation of the matrix, point by point
  have eq : ∀ x : Fin n → ℝ, numerov (fun i => v (i + 1)) c h *ᵥ x = E • x ↔ ∀ i : Fin n,
      (1 - g (i + 2)) * wall x (i + 2) - 2 * ((1 - g (i + 1)) * wall x (i + 1)) + (1 - g i) * wall x i = 12 * g (i + 1) * wall x (i + 1) := by
    intro x
    have h1 : numerov (fun i => v (i + 1)) c h *ᵥ x = E • x ↔ blend n *ᵥ (numerov (fun i => v (i + 1)) c h *ᵥ x - E • x) = 0 := by
      constructor
      · intro h; rw [h, sub_self, mulVec_zero]
      · intro h
        have h3 := congrArg (fun z => (blend n)⁻¹ *ᵥ z) h
        simp only [mulVec_mulVec, nonsing_inv_mul _ (blend_unit (n := n)), one_mulVec, mulVec_zero] at h3
        exact sub_eq_zero.mp h3
    rw [h1, numerov_blend, funext_iff]
    refine forall_congr' fun i => ?_
    have hw : ∀ k, wall (fun i : Fin n => (v (i + 1) - E) * x i) k = (v k - E) * wall x k := fun k => by
      cases k with
      | zero => simp [wall]
      | succ k => by_cases hk : k < n <;> simp [wall, pad, hk]
    rw [Pi.add_apply, Pi.smul_apply, bend_mulVec, blend_mulVec, hw, hw, hw, hgv, hgv, hgv, smul_eq_mul, Pi.zero_apply]
    have e : c / h ^ 2 * (2 * wall x (i + 1) - wall x i - wall x (i + 2)) + (12 * c / h ^ 2 * g i * wall x i + 10 * (12 * c / h ^ 2 * g (i + 1) * wall x (i + 1))
        + 12 * c / h ^ 2 * g (i + 2) * wall x (i + 2)) / 12
        = -(c / h ^ 2) * ((1 - g (i + 2)) * wall x (i + 2) - 2 * ((1 - g (i + 1)) * wall x (i + 1)) + (1 - g i) * wall x i - 12 * g (i + 1) * wall x (i + 1)) := by ring
    rw [e, mul_eq_zero, sub_eq_zero]
    have : -(c / h ^ 2) ≠ 0 := neg_ne_zero.mpr (by positivity)
    simp only [this, false_or]
  constructor
  · intro h0
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [shoot] at h0; exact absurd h0 hh.ne'
      · exact hn
    refine ⟨fun i => shoot h g (i + 1), fun h2 => ?_, (eq _).mpr fun i => ?_⟩
    · have := congrFun h2 ⟨0, hn⟩
      simp only [shoot, Pi.zero_apply] at this
      exact hh.ne' this
    · have hw : ∀ k ≤ n + 1, wall (fun i : Fin n => shoot h g (i + 1)) k = shoot h g k := fun k hk => by
        cases k with
        | zero => simp [wall, shoot]
        | succ k =>
          by_cases h' : k < n
          · simp [wall, pad, h']
          · obtain rfl : k = n := by omega
            rw [wall_end, h0]
      have hi := i.2
      rw [hw _ (by omega), hw _ (by omega), hw _ (by omega)]
      exact shoot_bend (hg _)
  · rintro ⟨x, hx, h1⟩
    rw [eq] at h1
    -- the state is `shoot` but for a factor
    have hx1 : ∀ k ≤ n + 1, h * wall x k = wall x 1 * shoot h g k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        match k with
        | 0 => simp [wall, shoot]
        | 1 => rw [shoot]; ring
        | k + 2 =>
          have a1 := ih (k + 1) (by omega) (by omega)
          have a2 := ih k (by omega) (by omega)
          have a3 := h1 ⟨k, by omega⟩
          have a4 := shoot_bend (h := h) (g := g) (j := k) (hg _)
          simp only at a3
          have h5 : (1 - g (k + 2)) * (h * wall x (k + 2)) = (1 - g (k + 2)) * (wall x 1 * shoot h g (k + 2)) := by
            linear_combination h * a3 - wall x 1 * a4 + (2 * (1 - g (k + 1)) + 12 * g (k + 1)) * a1 - (1 - g k) * a2
          exact mul_left_cancel₀ (hg _) h5
    have h2 : wall x 1 ≠ 0 := fun h0 => hx (by
      ext i
      have := hx1 (i + 1) (by omega)
      rw [h0, zero_mul] at this
      have h3 := (mul_eq_zero.mp this).resolve_left hh.ne'
      simpa [wall, pad] using h3)
    have := hx1 (n + 1) le_rfl
    rw [wall_end, mul_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left h2

/-! ### How good the levels are -/

/-- What a true state leaves over in Numerov's rule. `K` bounds the fourth derivative of `q = ψ''`. -/
lemma numerov_residual {h c E K : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {V ψ ψ' q' q'' q₃ q₄ : ℝ → ℝ} (hψ : Standing ((n + 1 : ℕ) * h) c V E ψ ψ')
    (hV : ContinuousOn V (Icc 0 ((n + 1 : ℕ) * h)))
    (d1 : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), HasDerivWithinAt (fun u => (V u - E) / c * ψ u) (q' u) (Icc 0 ((n + 1 : ℕ) * h)) u)
    (d2 : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), HasDerivWithinAt q' (q'' u) (Icc 0 ((n + 1 : ℕ) * h)) u)
    (d3 : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), HasDerivWithinAt q'' (q₃ u) (Icc 0 ((n + 1 : ℕ) * h)) u)
    (d4 : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), HasDerivWithinAt q₃ (q₄ u) (Icc 0 ((n + 1 : ℕ) * h)) u) (hK : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), |q₄ u| ≤ K) (i : Fin n) :
    |(blend n *ᵥ (numerov (fun i : Fin n => V ((i + 1 : ℕ) * h)) c h *ᵥ (fun j : Fin n => ψ ((j + 1 : ℕ) * h)) - E • fun j : Fin n => ψ ((j + 1 : ℕ) * h))) i|
      ≤ 7 / 720 * (c * K * h ^ 4) := by
  have hw : ∀ (f : ℝ → ℝ), f 0 = 0 → f ((n + 1 : ℕ) * h) = 0 → ∀ k ≤ n + 1, wall (fun j : Fin n => f ((j + 1 : ℕ) * h)) k = f (k * h) := by
    intro f f0 f1 k hk
    cases k with
    | zero => simp [wall, f0]
    | succ k =>
      by_cases h' : k < n
      · simp [wall, pad, h']
      · obtain rfl : k = n := by omega
        rw [wall_end, f1]
  have hi := i.2
  have x0 : 0 ≤ ((i + 1 : ℕ) : ℝ) * h - h := by push_cast; nlinarith [show (0 : ℝ) ≤ (i : ℕ) from Nat.cast_nonneg _]
  have x1 : ((i + 1 : ℕ) : ℝ) * h + h ≤ (n + 1 : ℕ) * h := by
    have : ((i + 2 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show (i : ℕ) + 2 ≤ n + 1 by omega)
    push_cast at this ⊢; nlinarith
  have steps : ∀ s ∈ Icc 0 h, |(V ((i + 1 : ℕ) * h + s) - E) / c * ψ ((i + 1 : ℕ) * h + s) + (V ((i + 1 : ℕ) * h - s) - E) / c * ψ ((i + 1 : ℕ) * h - s)
      - 2 * ((V ((i + 1 : ℕ) * h) - E) / c * ψ ((i + 1 : ℕ) * h)) - q'' ((i + 1 : ℕ) * h) * s ^ 2| ≤ K / 12 * s ^ 4 := fun s hs =>
    two_steps' d1 d2 d3 d4 hK hs.1 (by linarith [hs.2]) (by linarith [hs.2])
  have key := second_difference (a := q'' ((i + 1 : ℕ) * h)) (b := 2 * ((V ((i + 1 : ℕ) * h) - E) / c * ψ ((i + 1 : ℕ) * h))) (m := 4) hh.le x0 x1 hψ.slope
    (hψ.curve_both (by positivity) hV) steps
  have ends := steps h ⟨hh.le, le_rfl⟩
  have e1 : ((i + 1 : ℕ) : ℝ) * h - h = (i : ℕ) * h := by push_cast; ring
  have e2 : ((i + 1 : ℕ) : ℝ) * h + h = ((i : ℕ) + 2 : ℕ) * h := by push_cast; ring
  rw [e1, e2] at key ends
  rw [numerov_blend, Pi.add_apply, Pi.smul_apply, bend_mulVec, blend_mulVec, hw ψ hψ.left hψ.right _ (by omega), hw ψ hψ.left hψ.right _ (by omega),
    hw ψ hψ.left hψ.right _ (by omega), hw (fun u => (V u - E) * ψ u) (by simp [hψ.left]) (by simp only [hψ.right, mul_zero]) _ (by omega),
    hw (fun u => (V u - E) * ψ u) (by simp [hψ.left]) (by simp only [hψ.right, mul_zero]) _ (by omega),
    hw (fun u => (V u - E) * ψ u) (by simp [hψ.left]) (by simp only [hψ.right, mul_zero]) _ (by omega), smul_eq_mul]
  have t0 : ∀ u, (V u - E) * ψ u = c * ((V u - E) / c * ψ u) := fun u => by field_simp
  rw [t0, t0, t0]
  set q0 := (V ((i : ℕ) * h) - E) / c * ψ ((i : ℕ) * h)
  set q1 := (V ((i + 1 : ℕ) * h) - E) / c * ψ ((i + 1 : ℕ) * h)
  set q2 := (V (((i : ℕ) + 2 : ℕ) * h) - E) / c * ψ (((i : ℕ) + 2 : ℕ) * h)
  set y0 := ψ ((i : ℕ) * h)
  set y1 := ψ ((i + 1 : ℕ) * h)
  set y2 := ψ (((i : ℕ) + 2 : ℕ) * h)
  set a := q'' ((i + 1 : ℕ) * h)
  have e : c / h ^ 2 * (2 * y1 - y0 - y2) + (c * q0 + 10 * (c * q1) + c * q2) / 12
      = c / h ^ 2 * (h ^ 2 / 12 * (q2 + q0 - 2 * q1 - a * h ^ 2)) - c / h ^ 2 * (y2 + y0 - 2 * y1 - 2 * q1 * h ^ 2 / 2 - a * h ^ 4 / 12) := by field_simp; ring
  rw [e]
  have p : 0 ≤ c / h ^ 2 := by positivity
  refine (abs_sub _ _).trans ((add_le_add (b := c / h ^ 2 * (h ^ 2 / 12 * (K / 12 * h ^ 4))) (d := c / h ^ 2 * (K / 12 * h ^ (4 + 2) / ((4 + 1) * (4 + 2)))) ?_ ?_).trans_eq ?_)
  · rw [abs_mul, abs_mul, abs_of_nonneg p, abs_of_nonneg (show 0 ≤ h ^ 2 / 12 by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ends (by positivity)) p
  · rw [abs_mul, abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast key) p
  · field_simp; ring

/-- **Numerov's levels are good to `h⁴`.** Near every true level `E` there is one, as near as `(7 / 480) c K h⁴` times the length of `ψ` (which is `√L` where every value is 1). -/
theorem numerov_near {h c E K : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {V ψ ψ' q' q'' q₃ q₄ : ℝ → ℝ} (hψ : Standing ((n + 1 : ℕ) * h) c V E ψ ψ')
    (hV : ContinuousOn V (Icc 0 ((n + 1 : ℕ) * h)))
    (d1 : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), HasDerivWithinAt (fun u => (V u - E) / c * ψ u) (q' u) (Icc 0 ((n + 1 : ℕ) * h)) u)
    (d2 : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), HasDerivWithinAt q' (q'' u) (Icc 0 ((n + 1 : ℕ) * h)) u)
    (d3 : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), HasDerivWithinAt q'' (q₃ u) (Icc 0 ((n + 1 : ℕ) * h)) u)
    (d4 : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), HasDerivWithinAt q₃ (q₄ u) (Icc 0 ((n + 1 : ℕ) * h)) u) (hK : ∀ u ∈ Icc 0 ((n + 1 : ℕ) * h), |q₄ u| ≤ K)
    (h0 : 0 < h * ∑ j : Fin n, ψ ((j + 1 : ℕ) * h) ^ 2) :
    ∃ i : Fin n, (h * ∑ j : Fin n, ψ ((j + 1 : ℕ) * h) ^ 2) * (level (numerov_symm (fun i : Fin n => V ((i + 1 : ℕ) * h)) c h) i - E) ^ 2
      ≤ (n + 1 : ℕ) * h * (7 / 480 * (c * K * h ^ 4)) ^ 2 := by
  set hA := numerov_symm (fun i : Fin n => V ((i + 1 : ℕ) * h)) c h
  set y : Fin n → ℝ := fun j => ψ ((j + 1 : ℕ) * h) with hy
  have hr := numerov_residual hh hc hψ hV d1 d2 d3 d4 hK
  set r := numerov (fun i : Fin n => V ((i + 1 : ℕ) * h)) c h *ᵥ y - E • y with hrdef
  have hyy : y ⬝ᵥ y = ∑ j : Fin n, ψ ((j + 1 : ℕ) * h) ^ 2 := Finset.sum_congr rfl fun j _ => by simp only [hy]; ring
  have a1 : r ⬝ᵥ r ≤ n * (7 / 480 * (c * K * h ^ 4)) ^ 2 := by
    have h1 := blend_long r
    have h2 : (blend n *ᵥ r) ⬝ᵥ (blend n *ᵥ r) ≤ n * (7 / 720 * (c * K * h ^ 4)) ^ 2 := by
      simp only [dotProduct]
      refine (Finset.sum_le_sum (g := fun _ => (7 / 720 * (c * K * h ^ 4)) ^ 2) fun j _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have := pow_le_pow_left₀ (abs_nonneg _) (hr j) 2
      rw [sq_abs, sq] at this
      exact this
    nlinarith
  by_contra! far
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h0
    · exact hn
  have y0 : 0 < y ⬝ᵥ y := by rw [hyy]; exact pos_of_mul_pos_right h0 hh.le
  -- then `r` would be longer than it is
  have a2 : r ⬝ᵥ r = ∑ i, (level hA i - E) ^ 2 * share hA y i ^ 2 := by
    rw [← sum_share hA]
    exact Finset.sum_congr rfl fun i _ => by rw [hrdef, share_sub, share_mulVec, share_smul]; ring
  have a3 : (y ⬝ᵥ y) = ∑ i, share hA y i ^ 2 := by rw [← sum_share hA]; exact Finset.sum_congr rfl fun i _ => by ring
  set B := (n + 1 : ℕ) * h * (7 / 480 * (c * K * h ^ 4)) ^ 2 with hB
  have a4 : B * (y ⬝ᵥ y) ≤ h * (y ⬝ᵥ y) * (r ⬝ᵥ r) := by
    rw [a2]
    nth_rw 1 [a3]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := far i
    rw [← hyy] at this
    nlinarith [sq_nonneg (share hA y i)]
  have a5 : B ≤ h * (r ⬝ᵥ r) := le_of_mul_le_mul_right (by linarith) y0
  have a6 : h * (r ⬝ᵥ r) ≤ h * (n * (7 / 480 * (c * K * h ^ 4)) ^ 2) := mul_le_mul_of_nonneg_left a1 hh.le
  -- equality only if `K` is 0, and then `r` is 0 too
  have a7 : h * (7 / 480 * (c * K * h ^ 4)) ^ 2 ≤ 0 := by rw [hB] at a5; push_cast at a5; nlinarith
  have a8 : (7 / 480 * (c * K * h ^ 4)) ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right a7 hh) (sq_nonneg _)
  rw [a8, mul_zero] at a1
  have a9 : ∑ i, (level hA i - E) ^ 2 * share hA y i ^ 2 ≤ 0 := a2 ▸ a1
  have b1 : ∀ i, share hA y i = 0 := fun i => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mp (le_antisymm a9 (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg (level hA i - E)) (sq_nonneg _))) i (Finset.mem_univ i)
    have h2 := far i
    rw [hB, a8, mul_zero] at h2
    have h3 : (level hA i - E) ^ 2 ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl _ h2
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp h1).resolve_left h3)
  rw [a3, Finset.sum_eq_zero fun i _ => by rw [b1 i]; ring] at y0
  exact lt_irrefl _ y0

/-- No level of Numerov's matrix is below the same level of `solve1d.eigen`. -/
theorem numerov_ge {h c : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} (V : ℝ → ℝ) (i : Fin n) :
    level (grid_symm V c h n) i ≤ level (numerov_symm (fun i : Fin n => V ((i + 1 : ℕ) * h)) c h) i := by
  rw [← below_le_iff]
  have h1 : ∀ x : Fin n → ℝ, x ⬝ᵥ grid V c h n *ᵥ x ≤ x ⬝ᵥ numerov (fun i : Fin n => V ((i + 1 : ℕ) * h)) c h *ᵥ x := fun x => by
    -- `T (1 - T / 12)⁻¹ - T = T (T / 12) (1 - T / 12)⁻¹`, and with `x = (1 - T / 12) z` that is a sum of squares
    have h2 := mul_nonsing_inv _ (blend_unit (n := n))
    obtain ⟨z, hz⟩ : ∃ z, blend n *ᵥ z = x := ⟨(blend n)⁻¹ *ᵥ x, by rw [mulVec_mulVec, h2, one_mulVec]⟩
    have e1 : x ⬝ᵥ (bend n * (blend n)⁻¹) *ᵥ x = x ⬝ᵥ bend n *ᵥ z := by
      rw [← mulVec_mulVec, ← hz, mulVec_mulVec z, nonsing_inv_mul _ (blend_unit (n := n)), one_mulVec]
    have e2 : x = z - (1 / 12 : ℝ) • (bend n *ᵥ z) := by rw [← hz, blend, sub_mulVec, one_mulVec, smul_mulVec]
    have e3 : ∀ a b : Fin n → ℝ, a ⬝ᵥ bend n *ᵥ b = (bend n *ᵥ a) ⬝ᵥ b := fun a b => by rw [dotProduct_mulVec, ← mulVec_transpose, bend_symm]
    have e4 : x ⬝ᵥ bend n *ᵥ x = x ⬝ᵥ bend n *ᵥ z - 1 / 12 * (x ⬝ᵥ bend n *ᵥ (bend n *ᵥ z)) := by
      nth_rw 2 [e2]; rw [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have e5 : 0 ≤ x ⬝ᵥ bend n *ᵥ (bend n *ᵥ z) := by
      set w := bend n *ᵥ z
      have : x ⬝ᵥ bend n *ᵥ w = w ⬝ᵥ blend n *ᵥ w := by
        rw [e2, sub_dotProduct, e3 z w, smul_dotProduct, blend, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]
      rw [this]
      exact le_trans (mul_nonneg (by norm_num) (by simp only [dotProduct]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) (blend_form w)
    have e6 : grid V c h n = (c / h ^ 2) • bend n + diagonal fun i : Fin n => V ((i + 1 : ℕ) * h) := by
      ext i j
      simp only [grid, bend, chain, Matrix.add_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul, Fin.ext_iff]
      split_ifs <;> ring
    rw [e6, numerov, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul, dotProduct_smul, e1, smul_eq_mul, smul_eq_mul]
    have : 0 ≤ c / h ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left (show x ⬝ᵥ bend n *ᵥ x ≤ x ⬝ᵥ bend n *ᵥ z by linarith) this
    linarith
  set μ := level (grid_symm V c h n) i with hμ
  have h2 : below (grid_symm V c h n) μ ≤ i := (below_le_iff _ _ _).mpr le_rfl
  refine le_trans ?_ h2
  rw [below_def', below_def']
  refine Levels.neg_le_neg _ _ (along (grid_symm V c h n)) (along (numerov_symm (fun i : Fin n => V ((i + 1 : ℕ) * h)) c h)) (along_injective _) (by simp) fun x => ?_
  rw [by_levels, by_levels]
  linarith [h1 x]

/-- **Which level it is.** `δ` is what `numerov_near` allows. If the level of Numerov's matrix below `i` is below `E - δ` and the one above `i` is above `E + δ`, which
`numerov_ge` and `grid_error` can show, the one that is near `E` is the level `i`. -/
theorem numerov_level {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {E δ : ℝ} {i : Fin n} (near : ∃ j, |level hA j - E| ≤ δ)
    (low : ∀ j < i, level hA j < E - δ) (high : ∀ j > i, E + δ < level hA j) : |level hA i - E| ≤ δ := by
  obtain ⟨j, hj⟩ := near
  obtain ⟨a, b⟩ := abs_le.mp hj
  rcases lt_trichotomy j i with h | rfl | h
  · linarith [low j h]
  · exact hj
  · linarith [high j h]

end QMKitChecks.GridError
