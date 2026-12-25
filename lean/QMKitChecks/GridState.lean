/-
The states of `solve1d.eigen`: how near they are to the true ones, and what the inverse iteration that finds them does.
-/
import QMKitChecks.Sturm

/-!
# The waves that go with the levels

* `state_near` : a wave that nearly solves the equation of a symmetric matrix, with an energy that only one level is near, is nearly the state of that level.
  What it lacks is `|r| / g`, where `r` is what is left over in the equation and `g` how far the other levels are away.
* `second_difference` : how far the second difference of a wave is from its second derivative.
* `grid_state` : so the state of the grid is, up to a factor, within `√L · c D h² / 12 g` of the true one, in the norm in which both are normalised.
  `D` bounds the second derivative of `ψ''`, and `curve_twice` gives one from `V`, `V'` and `V''`.
* `inverse_iteration` : in `lowest`, each round makes the shares of all other states smaller by `a / g` against that of the wanted one, where `a` is
  how far the shift is from the level and `g` how far it is from any other that has not been taken out (exact arithmetic).
-/

namespace QMKitChecks.GridError

open Matrix Set MeasureTheory QMKitChecks.Levels

/-! ### Shares of the states -/

section shares
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)

/-- The order in which Mathlib keeps a matrix's directions. -/
noncomputable def places (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)

/-- Where the level `i` stands among the matrix's own directions. -/
noncomputable def slot (n : ℕ) : Fin n ≃ Fin n := (Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)).trans (places n)

lemma eigenvalues_slot (i : Fin n) : hA.eigenvalues (slot n i) = level hA i := by
  have h1 : ∀ k, hA.eigenvalues k = hA.eigenvalues₀ ((places n).symm k) := fun k => by unfold Matrix.IsHermitian.eigenvalues places; with_reducible rfl
  have h2 : slot n i = places n (Fin.cast (Fintype.card_fin n).symm i.rev) := by simp only [slot, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply]
  rw [h1, h2, Equiv.symm_apply_apply, level]

/-- How much of the state `i` is in `x`. -/
noncomputable def share (x : Fin n → ℝ) (i : Fin n) : ℝ := along hA x (slot n i)

lemma sum_share (x y : Fin n → ℝ) : ∑ i, share hA x i * share hA y i = x ⬝ᵥ y :=
  (Equiv.sum_comp (slot n) fun i => along hA x i * along hA y i).trans (sum_along hA x y)

lemma share_sub (x y : Fin n → ℝ) (i : Fin n) : share hA (x - y) i = share hA x i - share hA y i := by simp [share, map_sub]
lemma share_smul (r : ℝ) (x : Fin n → ℝ) (i : Fin n) : share hA (r • x) i = r * share hA x i := by simp [share, map_smul]

lemma share_mulVec (x : Fin n → ℝ) (i : Fin n) : share hA (A *ᵥ x) i = level hA i * share hA x i := by
  have hT : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [share, share, along_apply, along_apply, dotProduct_mulVec, ← mulVec_transpose, hT, hA.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul, eigenvalues_slot]

/-- Every level has a state of the length 1. -/
lemma exists_unit (i : Fin n) : ∃ x : Fin n → ℝ, A *ᵥ x = level hA i • x ∧ x ⬝ᵥ x = 1 := by
  refine ⟨hA.eigenvectorBasis (slot n i), by rw [hA.mulVec_eigenvectorBasis, eigenvalues_slot], ?_⟩
  have := hA.eigenvectorBasis.orthonormal.1 (slot n i)
  have h1 := EuclideanSpace.real_norm_sq_eq (hA.eigenvectorBasis (slot n i))
  rw [this] at h1
  simp only [dotProduct]
  rw [one_pow] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Nearly a solution, nearly a state.** `y` misses the equation for the energy `E` by `r`, and all levels but `i` are `g` or more away from `E`.
Then `y` less its share of the state `x` of that level is no longer than `|r| / g`. -/
theorem state_near {y r : Fin n → ℝ} {E g : ℝ} (hr : A *ᵥ y - E • y = r) {i : Fin n} (hgap : ∀ j ≠ i, g ≤ |level hA j - E|)
    (hi : |level hA i - E| < g) {x : Fin n → ℝ} (hx : A *ᵥ x = level hA i • x) (h1 : x ⬝ᵥ x = 1) :
    g ^ 2 * ((y - (x ⬝ᵥ y) • x) ⬝ᵥ (y - (x ⬝ᵥ y) • x)) ≤ r ⬝ᵥ r := by
  classical
  have hg : 0 < g := (abs_nonneg _).trans_lt hi
  have x0 : ∀ j ≠ i, share hA x j = 0 := fun j hj => by
    have h2 := congrArg (fun v => share hA v j) hx
    simp only [share_mulVec, share_smul] at h2
    have h3 : level hA j ≠ level hA i := fun h => absurd (hgap j hj) (not_le.mpr (h ▸ hi))
    exact (mul_eq_mul_right_iff.mp h2).resolve_left h3
  have x1 : share hA x i * share hA x i = 1 := by
    rw [← h1, ← sum_share hA, Finset.sum_eq_single i (fun j _ hj => by rw [x0 j hj, mul_zero]) (by simp)]
  have xy : x ⬝ᵥ y = share hA x i * share hA y i := by
    rw [← sum_share hA, Finset.sum_eq_single i (fun j _ hj => by rw [x0 j hj, zero_mul]) (by simp)]
  rw [← sum_share hA, ← sum_share hA r r, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← hr, share_sub, share_sub, share_smul, share_smul, share_mulVec]
  by_cases hj : j = i
  · subst hj
    have : share hA y j - x ⬝ᵥ y * share hA x j = 0 := by rw [xy]; linear_combination -share hA y j * x1
    rw [this, zero_mul, mul_zero]; exact mul_self_nonneg _
  · rw [x0 j hj, mul_zero, sub_zero, ← sub_mul]
    have := pow_le_pow_left₀ hg.le (hgap j hj) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (share hA y j)]

/-! ### Inverse iteration -/

/-- One turn of the loop in `lowest` that finds a state: solve with the matrix less `μ`, take out the states `near`, and multiply by some number. -/
def Round (μ : ℝ) (near : Finset (Fin n)) (v v' : Fin n → ℝ) : Prop :=
  ∃ w : Fin n → ℝ, ∃ s ≠ 0, A *ᵥ w - μ • w = v ∧ ∀ j, share hA v' j = if j ∈ near then 0 else s * share hA w j

/-- **Each round leaves less of the others.** `a` is how far the shift `μ` is from the level `i`, and `g` how far it is from every other that is not
taken out. After `k` rounds the share of any other state, against that of `i`, is what it was at the start times `(a / g)^k` at most. -/
theorem inverse_iteration {μ a g : ℝ} {near : Finset (Fin n)} {i : Fin n} (hi : i ∉ near) (ha : |level hA i - μ| ≤ a) (hg : 0 < g)
    (hgap : ∀ j ∉ near, j ≠ i → g ≤ |level hA j - μ|) {v : ℕ → Fin n → ℝ} (h : ∀ k, Round hA μ near (v k) (v (k + 1))) (k : ℕ) {j : Fin n} (hj : j ≠ i) :
    g ^ k * (|share hA (v k) j| * |share hA (v 0) i|) ≤ a ^ k * (|share hA (v 0) j| * |share hA (v k) i|) := by
  have ha0 : 0 ≤ a := (abs_nonneg _).trans ha
  -- one round
  have one : ∀ k, g * (|share hA (v (k + 1)) j| * |share hA (v k) i|) ≤ a * (|share hA (v k) j| * |share hA (v (k + 1)) i|) ∧
      (share hA (v k) i ≠ 0 → share hA (v (k + 1)) i ≠ 0) := fun k => by
    obtain ⟨w, s, hs, hw, hv⟩ := h k
    have solve : ∀ l, share hA (v k) l = (level hA l - μ) * share hA w l := fun l => by rw [← hw, share_sub, share_mulVec, share_smul]; ring
    rw [hv i, ite_eq_right hi]
    constructor
    · by_cases hjn : j ∈ near
      · rw [hv j, ite_eq_left hjn, abs_zero, zero_mul, mul_zero]; positivity
      · rw [hv j, ite_eq_right hjn, solve i, solve j, abs_mul, abs_mul, abs_mul, abs_mul]
        have h1 := mul_le_mul_of_nonneg_left ha (show 0 ≤ |s| * |share hA w j| * |share hA w i| by positivity)
        have h2 := mul_le_mul_of_nonneg_left (hgap j hjn hj) (show 0 ≤ |s| * |share hA w j| * |share hA w i| * a by positivity)
        have h3 := mul_le_mul_of_nonneg_left h1 hg.le
        linarith
    · intro h0
      rw [solve i] at h0
      exact mul_ne_zero hs (right_ne_zero_of_mul h0)
  by_cases h0 : share hA (v 0) i = 0
  · rw [h0, abs_zero, mul_zero, mul_zero]; positivity
  have ne : ∀ k, share hA (v k) i ≠ 0 := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => exact (one k).2 ih
  induction k with
  | zero => simp
  | succ k ih =>
    have p := abs_pos.mpr (ne k)
    have h1 := mul_le_mul_of_nonneg_left (one k).1 (show 0 ≤ g ^ k * |share hA (v 0) i| by positivity)
    have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ a * |share hA (v (k + 1)) i| by positivity)
    refine le_of_mul_le_mul_right ?_ p
    calc g ^ (k + 1) * (|share hA (v (k + 1)) j| * |share hA (v 0) i|) * |share hA (v k) i|
        = g ^ k * |share hA (v 0) i| * (g * (|share hA (v (k + 1)) j| * |share hA (v k) i|)) := by ring
      _ ≤ g ^ k * |share hA (v 0) i| * (a * (|share hA (v k) j| * |share hA (v (k + 1)) i|)) := h1
      _ = a * |share hA (v (k + 1)) i| * (g ^ k * (|share hA (v k) j| * |share hA (v 0) i|)) := by ring
      _ ≤ a * |share hA (v (k + 1)) i| * (a ^ k * (|share hA (v 0) j| * |share hA (v k) i|)) := h2
      _ = a ^ (k + 1) * (|share hA (v 0) j| * |share hA (v (k + 1)) i|) * |share hA (v k) i| := by ring

end shares

/-! ### Second differences -/

set_option maxHeartbeats 1000000 in
/-- **How far a second difference is from the second derivative** `q`. If the two values of `q` a step `s` to either side add up to `b + a s²`, up to
`D s^m`, then `ψ(x + h) + ψ(x - h) - 2 ψ(x)` is `b h² / 2 + a h⁴ / 12` up to `D h^(m + 2) / (m + 1)(m + 2)`. Mostly `b` is `2 q(x)`. -/
lemma second_difference {L x h a b D : ℝ} {m : ℕ} (hh : 0 ≤ h) (h0 : 0 ≤ x - h) (h1 : x + h ≤ L) {ψ ψ' q : ℝ → ℝ}
    (d1 : ∀ u ∈ Icc 0 L, HasDerivWithinAt ψ (ψ' u) (Icc 0 L) u) (d2 : ∀ u ∈ Icc 0 L, HasDerivWithinAt ψ' (q u) (Icc 0 L) u)
    (hq : ∀ s ∈ Icc 0 h, |q (x + s) + q (x - s) - b - a * s ^ 2| ≤ D * s ^ m) :
    |ψ (x + h) + ψ (x - h) - 2 * ψ x - b * h ^ 2 / 2 - a * h ^ 4 / 12| ≤ D * h ^ (m + 2) / ((m + 1) * (m + 2)) := by
  have right : ∀ {f f' : ℝ → ℝ} (_ : ∀ u ∈ Icc 0 L, HasDerivWithinAt f (f' u) (Icc 0 L) u), ∀ s ∈ Ico 0 h,
      HasDerivWithinAt (fun s => f (x + s)) (f' (x + s)) (Ici s) s := fun {f f'} hf s hs => by
    have hm : x + s ∈ Icc 0 L := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 : HasDerivWithinAt (fun s => x + s) 1 (Icc 0 h) s := ((hasDerivAt_id s).const_add x).hasDerivWithinAt
    have h3 := (hf _ hm).comp s h2 fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [mul_one] at h3
    exact h3.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) fun v hv => ⟨hs.1.trans hv.1, hv.2⟩)
  have left : ∀ {f f' : ℝ → ℝ} (_ : ∀ u ∈ Icc 0 L, HasDerivWithinAt f (f' u) (Icc 0 L) u), ∀ s ∈ Ico 0 h,
      HasDerivWithinAt (fun s => f (x - s)) (-f' (x - s)) (Ici s) s := fun {f f'} hf s hs => by
    have hm : x - s ∈ Icc 0 L := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : HasDerivWithinAt (fun s => x - s) (-1) (Icc 0 h) s := ((hasDerivAt_id s).const_sub x).hasDerivWithinAt
    have h3 := (hf _ hm).comp s h2 fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [mul_neg_one] at h3
    exact h3.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) fun v hv => ⟨hs.1.trans hv.1, hv.2⟩)
  have cont : ∀ {f f' : ℝ → ℝ} (_ : ∀ u ∈ Icc 0 L, HasDerivWithinAt f (f' u) (Icc 0 L) u),
      ContinuousOn (fun s => f (x + s)) (Icc 0 h) ∧ ContinuousOn (fun s => f (x - s)) (Icc 0 h) := fun {f f'} hf => by
    have : ContinuousOn f (Icc 0 L) := fun u hu => (hf u hu).continuousWithinAt
    exact ⟨this.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩, this.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  have pow' : ∀ (k : ℕ) (s : ℝ), HasDerivAt (fun s : ℝ => s ^ (k + 1)) ((k + 1) * s ^ k) s := fun k s => by simpa using hasDerivAt_pow (k + 1) s
  have m1 : (0 : ℝ) < m + 1 := by positivity
  have m2 : (0 : ℝ) < m + 2 := by positivity
  -- the slope of the difference first
  have first : ∀ s ∈ Icc 0 h, ‖ψ' (x + s) - ψ' (x - s) - b * s - a * s ^ 3 / 3‖ ≤ D * s ^ (m + 1) / (m + 1) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f' := fun s => q (x + s) + q (x - s) - b - a * s ^ 2) (B' := fun s => D * s ^ m)
      ((((cont d2).1.sub (cont d2).2).sub (by fun_prop)).sub (by fun_prop)) (fun s hs => ?_) (by simp) (by fun_prop) (fun s _ => ?_)
      fun s hs => (Real.norm_eq_abs _).trans_le (hq s ⟨hs.1, hs.2.le⟩)
    · exact ((((right d2 s hs).sub (left d2 s hs)).sub ((((hasDerivAt_id s).const_mul b)).hasDerivWithinAt)).sub
        (((pow' 2 s).const_mul a).div_const 3).hasDerivWithinAt).congr_deriv (by push_cast; ring)
    · exact ((((pow' m s).const_mul D).div_const _).congr_deriv (by field_simp)).hasDerivWithinAt
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := h) (f := fun s => ψ (x + s) + ψ (x - s) - 2 * ψ x - b * s ^ 2 / 2 - a * s ^ 4 / 12)
    (f' := fun s => ψ' (x + s) - ψ' (x - s) - b * s - a * s ^ 3 / 3) (B := fun s => D * s ^ (m + 2) / ((m + 1) * (m + 2))) (B' := fun s => D * s ^ (m + 1) / (m + 1))
    ((((((cont d1).1.add (cont d1).2).sub continuousOn_const).sub (by fun_prop)).sub (by fun_prop))) (fun s hs => ?_) ?_ (by fun_prop) (fun s _ => ?_)
    (fun s hs => first s ⟨hs.1, hs.2.le⟩) ⟨hh, le_rfl⟩
  · exact (Real.norm_eq_abs _).symm.trans_le this
  · exact (((((right d1 s hs).add (left d1 s hs)).sub_const (2 * ψ x)).sub ((((pow' 1 s).const_mul b).div_const 2).hasDerivWithinAt)).sub
      (((pow' 3 s).const_mul a).div_const 12).hasDerivWithinAt).congr_deriv (by push_cast; ring)
  · simp; ring_nf
  · exact ((((pow' (m + 1) s).const_mul D).div_const _).congr_deriv (by push_cast; field_simp; ring)).hasDerivWithinAt

/-- Where a function has a second derivative of the size `K` at most, two steps `s` to either side move the mean by `K s²` at most, counted twice. -/
lemma two_steps {L K : ℝ} {q q' q'' : ℝ → ℝ} (d1 : ∀ u ∈ Icc 0 L, HasDerivWithinAt q (q' u) (Icc 0 L) u) (d2 : ∀ u ∈ Icc 0 L, HasDerivWithinAt q' (q'' u) (Icc 0 L) u)
    (hK : ∀ u ∈ Icc 0 L, |q'' u| ≤ K) {x s : ℝ} (hs : 0 ≤ s) (h0 : 0 ≤ x - s) (h1 : x + s ≤ L) : |q (x + s) + q (x - s) - 2 * q x| ≤ K * s ^ 2 := by
  have h2 := second_difference (a := 0) (b := 0) (D := 2 * K) (m := 0) hs h0 h1 d1 d2 fun t ht => by
    have a1 := hK (x + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have a2 := hK (x - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [sub_zero, zero_mul, sub_zero, pow_zero, mul_one]
    exact (abs_add_le _ _).trans (by linarith)
  norm_num at h2
  linarith

/-- And against the second derivative itself, if that changes smoothly too. -/
lemma two_steps' {L K : ℝ} {q q' q'' q₃ q₄ : ℝ → ℝ} (d1 : ∀ u ∈ Icc 0 L, HasDerivWithinAt q (q' u) (Icc 0 L) u)
    (d2 : ∀ u ∈ Icc 0 L, HasDerivWithinAt q' (q'' u) (Icc 0 L) u) (d3 : ∀ u ∈ Icc 0 L, HasDerivWithinAt q'' (q₃ u) (Icc 0 L) u)
    (d4 : ∀ u ∈ Icc 0 L, HasDerivWithinAt q₃ (q₄ u) (Icc 0 L) u) (hK : ∀ u ∈ Icc 0 L, |q₄ u| ≤ K) {x s : ℝ} (hs : 0 ≤ s) (h0 : 0 ≤ x - s) (h1 : x + s ≤ L) :
    |q (x + s) + q (x - s) - 2 * q x - q'' x * s ^ 2| ≤ K / 12 * s ^ 4 := by
  have h2 := second_difference (a := 0) (b := 2 * q'' x) (D := K) (m := 2) hs h0 h1 d1 d2 fun t ht => by
    have := two_steps d3 d4 hK ht.1 (x := x) (by linarith [ht.2]) (by linarith [ht.2])
    simpa using this
  norm_num at h2
  rw [show 2 * q'' x * s ^ 2 / 2 = q'' x * s ^ 2 by ring] at h2
  linarith

/-! ### The states of the grid -/

/-- The slope of the slope of a state, on both sides, where `V` has no jump. -/
lemma Standing.curve_both {L c E : ℝ} {V ψ ψ' : ℝ → ℝ} (hL : 0 ≤ L) (hψ : Standing L c V E ψ ψ') (hV : ContinuousOn V (Icc 0 L)) :
    ∀ u ∈ Icc 0 L, HasDerivWithinAt ψ' ((V u - E) / c * ψ u) (Icc 0 L) u :=
  slope_of_right hL hψ.cont' (((hV.sub continuousOn_const).div_const c).mul hψ.cont) fun u hu => hψ.curve u ⟨hu.1.le, hu.2⟩

/-- **How much `ψ''` curves**, from bounds on `ψ`, `ψ'`, `V - E`, `V'` and `V''`. -/
lemma curve_twice {L c E B₀ B₁ B₂ P₀ P₁ : ℝ} (hL : 0 ≤ L) (hc : 0 < c) {V V' V'' ψ ψ' : ℝ → ℝ} (hψ : Standing L c V E ψ ψ')
    (v1 : ∀ u ∈ Icc 0 L, HasDerivWithinAt V (V' u) (Icc 0 L) u) (v2 : ∀ u ∈ Icc 0 L, HasDerivWithinAt V' (V'' u) (Icc 0 L) u)
    (b0 : ∀ u ∈ Icc 0 L, |V u - E| ≤ B₀) (b1 : ∀ u ∈ Icc 0 L, |V' u| ≤ B₁) (b2 : ∀ u ∈ Icc 0 L, |V'' u| ≤ B₂)
    (p0 : ∀ u ∈ Icc 0 L, |ψ u| ≤ P₀) (p1 : ∀ u ∈ Icc 0 L, |ψ' u| ≤ P₁) {x s : ℝ} (hs : 0 ≤ s) (h0 : 0 ≤ x - s) (h1 : x + s ≤ L) :
    |(V (x + s) - E) / c * ψ (x + s) + (V (x - s) - E) / c * ψ (x - s) - 2 * ((V x - E) / c * ψ x)|
      ≤ (B₂ * P₀ + 2 * (B₁ * P₁) + B₀ ^ 2 * P₀ / c) / c * s ^ 2 := by
  have cV : ContinuousOn V (Icc 0 L) := fun u hu => (v1 u hu).continuousWithinAt
  have curve := hψ.curve_both hL cV
  refine two_steps (q := fun u => (V u - E) / c * ψ u) (q' := fun u => V' u / c * ψ u + (V u - E) / c * ψ' u)
    (q'' := fun u => V'' u / c * ψ u + 2 * (V' u / c * ψ' u) + (V u - E) / c * ((V u - E) / c * ψ u)) (fun u hu => ?_) (fun u hu => ?_) (fun u hu => ?_) hs h0 h1
  · exact (((v1 u hu).sub_const E).div_const c).mul (hψ.slope u hu)
  · exact ((((v2 u hu).div_const c).mul (hψ.slope u hu)).add ((((v1 u hu).sub_const E).div_const c).mul (curve u hu))).congr_deriv (by ring)
  · have n0 := abs_nonneg (V u - E)
    have a1 : |V'' u * ψ u| ≤ B₂ * P₀ := by rw [abs_mul]; exact mul_le_mul (b2 u hu) (p0 u hu) (abs_nonneg _) ((abs_nonneg _).trans (b2 u hu))
    have a2 : |V' u * ψ' u| ≤ B₁ * P₁ := by rw [abs_mul]; exact mul_le_mul (b1 u hu) (p1 u hu) (abs_nonneg _) ((abs_nonneg _).trans (b1 u hu))
    have a3 : |(V u - E) ^ 2 * ψ u| ≤ B₀ ^ 2 * P₀ := by
      rw [abs_mul, abs_pow]; exact mul_le_mul (pow_le_pow_left₀ n0 (b0 u hu) 2) (p0 u hu) (abs_nonneg _) (sq_nonneg _)
    rw [show V'' u / c * ψ u + 2 * (V' u / c * ψ' u) + (V u - E) / c * ((V u - E) / c * ψ u)
      = (V'' u * ψ u + 2 * (V' u * ψ' u) + (V u - E) ^ 2 * ψ u / c) / c by field_simp, abs_div, abs_of_pos hc]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a1 ?_)) ?_)) hc.le
    · rw [abs_mul, abs_two]; linarith
    · rw [abs_div, abs_of_pos hc]; exact div_le_div_of_nonneg_right a3 hc.le

/-- What a true state leaves over in the equation of the grid. -/
lemma grid_residual {h c E D : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {V ψ ψ' : ℝ → ℝ} (hψ : Standing ((n + 1 : ℕ) * h) c V E ψ ψ')
    (hV : ContinuousOn V (Icc 0 ((n + 1 : ℕ) * h))) (hD : ∀ x s, 0 ≤ s → 0 ≤ x - s → x + s ≤ (n + 1 : ℕ) * h →
      |(V (x + s) - E) / c * ψ (x + s) + (V (x - s) - E) / c * ψ (x - s) - 2 * ((V x - E) / c * ψ x)| ≤ D * s ^ 2) (i : Fin n) :
    |(grid V c h n *ᵥ (fun j : Fin n => ψ ((j + 1 : ℕ) * h)) - E • fun j : Fin n => ψ ((j + 1 : ℕ) * h)) i| ≤ c * D * h ^ 2 / 12 := by
  have hw : ∀ k ≤ n + 1, wall (fun j : Fin n => ψ ((j + 1 : ℕ) * h)) k = ψ (k * h) := by
    intro k hk
    cases k with
    | zero => simp [wall, hψ.left]
    | succ k =>
      by_cases h' : k < n
      · simp [wall, pad, h']
      · obtain rfl : k = n := by omega
        rw [wall_end, hψ.right]
  have hi := i.2
  have x0 : 0 ≤ ((i + 1 : ℕ) : ℝ) * h - h := by push_cast; nlinarith [show (0 : ℝ) ≤ (i : ℕ) from Nat.cast_nonneg _]
  have x1 : ((i + 1 : ℕ) : ℝ) * h + h ≤ (n + 1 : ℕ) * h := by
    have : ((i + 2 : ℕ) : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show (i : ℕ) + 2 ≤ n + 1 by omega)
    push_cast at this ⊢; nlinarith
  have key := second_difference (a := 0) (b := 2 * ((V ((i + 1 : ℕ) * h) - E) / c * ψ ((i + 1 : ℕ) * h))) (m := 2) hh.le x0 x1 hψ.slope
    (hψ.curve_both (by positivity) hV) fun s hs => by
      have := hD ((i + 1 : ℕ) * h) s hs.1 (by linarith [hs.2]) (by linarith [hs.2])
      simpa using this
  have e1 : ((i + 1 : ℕ) : ℝ) * h - h = (i : ℕ) * h := by push_cast; ring
  have e2 : ((i + 1 : ℕ) : ℝ) * h + h = ((i : ℕ) + 2 : ℕ) * h := by push_cast; ring
  rw [e1, e2] at key
  rw [Pi.sub_apply, grid_mulVec, hw _ (by omega), hw _ (by omega), hw _ (by omega), Pi.smul_apply, smul_eq_mul]
  set y0 := ψ ((i : ℕ) * h)
  set y1 := ψ ((i + 1 : ℕ) * h)
  set y2 := ψ (((i : ℕ) + 2 : ℕ) * h)
  set W := V ((i + 1 : ℕ) * h)
  rw [show c / h ^ 2 * (2 * y1 - y0 - y2) + W * y1 - E * y1 = -(c / h ^ 2 * (y2 + y0 - 2 * y1 - 2 * ((W - E) / c * y1) * h ^ 2 / 2 - 0 * h ^ 4 / 12)) by
    field_simp; ring, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ c / h ^ 2 by positivity)]
  exact (mul_le_mul_of_nonneg_left key (by positivity)).trans_eq (by norm_num; field_simp)

/-- **How far the grid's state is from the true one.** `ψ` is a true state with the energy `E`, `D` bounds how `ψ''` curves, and every level of the
grid but `i` is `g` or more away from `E`. Then the state `x` of the level `i`, normalised as the code does it, is `ψ` at the points of the grid up to a factor `a` and
an error of the length `√L · c D h² / 12 g`. `grid_error` tells how large `g` is, from the true energies on either side. -/
theorem grid_state {h c E D g : ℝ} (hh : 0 < h) (hc : 0 < c) {n : ℕ} {V ψ ψ' : ℝ → ℝ} (hψ : Standing ((n + 1 : ℕ) * h) c V E ψ ψ')
    (hV : ContinuousOn V (Icc 0 ((n + 1 : ℕ) * h))) (hD : ∀ x s, 0 ≤ s → 0 ≤ x - s → x + s ≤ (n + 1 : ℕ) * h →
      |(V (x + s) - E) / c * ψ (x + s) + (V (x - s) - E) / c * ψ (x - s) - 2 * ((V x - E) / c * ψ x)| ≤ D * s ^ 2)
    {i : Fin n} (low : ∀ j < i, level (grid_symm V c h n) j ≤ E - g) (high : ∀ j > i, E + g ≤ level (grid_symm V c h n) j)
    (hi : |level (grid_symm V c h n) i - E| < g) {x : Fin n → ℝ} (hx : grid V c h n *ᵥ x = level (grid_symm V c h n) i • x) (h1 : h * (x ⬝ᵥ x) = 1) :
    ∃ a : ℝ, h * ∑ j : Fin n, (ψ ((j + 1 : ℕ) * h) - a * x j) ^ 2 ≤ ((n + 1 : ℕ) * h) * (c * D * h ^ 2 / (12 * g)) ^ 2 := by
  have hg : 0 < g := (abs_nonneg _).trans_lt hi
  set y : Fin n → ℝ := fun j => ψ ((j + 1 : ℕ) * h) with hy
  have hr := grid_residual hh hc hψ hV hD
  set r := grid V c h n *ᵥ y - E • y with hrdef
  have hgap : ∀ j ≠ i, g ≤ |level (grid_symm V c h n) j - E| := fun j hj => by
    rcases lt_or_gt_of_ne hj with h2 | h2
    · exact le_trans (by linarith [low j h2]) (neg_le_abs _)
    · exact le_trans (by linarith [high j h2]) (le_abs_self _)
  have hs : √h * √h = h := Real.mul_self_sqrt hh.le
  have near := state_near (grid_symm V c h n) (y := y) (r := r) hrdef.symm hgap hi (x := √h • x)
    (by rw [mulVec_smul, hx, smul_comm]) (by rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs, h1])
  refine ⟨(√h • x) ⬝ᵥ y * √h, ?_⟩
  have e1 : ∑ j : Fin n, (ψ ((j + 1 : ℕ) * h) - (√h • x) ⬝ᵥ y * √h * x j) ^ 2 = (y - ((√h • x) ⬝ᵥ y) • √h • x) ⬝ᵥ (y - ((√h • x) ⬝ᵥ y) • √h • x) := by
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hy]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  set d := (y - ((√h • x) ⬝ᵥ y) • √h • x) ⬝ᵥ (y - ((√h • x) ⬝ᵥ y) • √h • x)
  have e2 : r ⬝ᵥ r ≤ n * (c * D * h ^ 2 / 12) ^ 2 := by
    simp only [dotProduct]
    refine (Finset.sum_le_sum (g := fun _ => (c * D * h ^ 2 / 12) ^ 2) fun j _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have := pow_le_pow_left₀ (abs_nonneg _) (hr j) 2
    rw [sq_abs, sq] at this
    exact this
  have e3 : d ≤ n * (c * D * h ^ 2 / (12 * g)) ^ 2 := by
    have : g ^ 2 * d ≤ g ^ 2 * (n * (c * D * h ^ 2 / (12 * g)) ^ 2) := (near.trans e2).trans_eq (by field_simp)
    exact le_of_mul_le_mul_left this (by positivity)
  calc h * d ≤ h * (n * (c * D * h ^ 2 / (12 * g)) ^ 2) := mul_le_mul_of_nonneg_left e3 hh.le
    _ ≤ ((n + 1 : ℕ) * h) * (c * D * h ^ 2 / (12 * g)) ^ 2 := by push_cast; nlinarith [mul_nonneg hh.le (sq_nonneg (c * D * h ^ 2 / (12 * g)))]

end QMKitChecks.GridError
