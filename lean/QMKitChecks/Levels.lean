/-
The lowest levels of a tridiagonal matrix, counted and halved: that none is skipped, rounding included.
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Levels by counting and halving

`lowest` in `js/qmkit.js` and in the Rust track finds the levels of the matrix with `d` on its diagonal and
`-t` beside it. For `solve1d.eigen` that is a particle on a grid, for `lattice.optical` a crystal. For the
`i`-th level it halves an interval, and `sturmCount` says on which side to go on: it works out the pivots of the
matrix less `λ` and counts the negative ones. If that count were wrong anywhere, a level would be left out, and the
list would look as good as before.

* `count_eq_below` : for any tridiagonal matrix, as many pivots are negative as there are levels below `λ`.
* `guarded_count` : a pivot that is 0 becomes `tiny` in the code. In exact arithmetic the count is then still between
  the number of levels below `λ - tiny` and the number below `λ`.
* `sturmCount_between` : the same for the code with **every operation rounded**, and with pivots so large that they
  overflow. The count is between the number of levels below `λ - δ` and below `λ + δ`, `δ` as in `slack`.
* `energies_close` : so the `i`-th number of the list is within `δ + (i + 1) w` of the `i`-th level, `w` the width at which
  the halving ends, whether the count grows with `λ` or, by rounding, not quite.
* `lowest_exact`, `lowest_rounded` : the two put together, without rounding and with it.

What is left as an assumption is `Rounds`, that an operation has a small relative error, plus a small absolute one where
numbers underflow, and gives `±∞` only beyond some `Ω`. Floating point as in IEEE 754 is like that, with `u = 2⁻⁵³`,
`η = 2⁻¹⁰⁷⁵` and `Ω` just above `1.79 · 10³⁰⁸`. The states that go with the levels are not covered.
-/

namespace QMKitChecks.Levels

open Finset Matrix

/-! ### Two ways to write one sum of squares -/

/-- **The one with the smaller values has at least as many negative terms.** Both are sums of as many squares as there
are dimensions, or the first of any number. Used twice it is Sylvester's law, used once it moves levels by no more than the matrix. -/
theorem neg_le_neg {E ι κ : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (c : E →ₗ[ℝ] ι → ℝ) (c' : E →ₗ[ℝ] κ → ℝ) (hc : Function.Injective c')
    (hκ : Fintype.card κ = Module.finrank ℝ E)
    (h : ∀ x, ∑ i, a i * c x i ^ 2 ≤ ∑ j, b j * c' x j ^ 2) :
    #{j | b j < 0} ≤ #{i | a i < 0} := by
  classical
  by_contra! hlt
  -- one place at which the first sum has no negative term and the second no other
  let L : E →ₗ[ℝ] ({i // a i < 0} → ℝ) × ({j // ¬ b j < 0} → ℝ) :=
    ((LinearMap.funLeft ℝ ℝ (Subtype.val : {i // a i < 0} → ι)).comp c).prod
      ((LinearMap.funLeft ℝ ℝ (Subtype.val : {j // ¬ b j < 0} → κ)).comp c')
  have hdim : Module.finrank ℝ (({i // a i < 0} → ℝ) × ({j // ¬ b j < 0} → ℝ)) < Module.finrank ℝ E := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, ← hκ,
      Fintype.card_subtype, Fintype.card_subtype]
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset κ)) (fun j => b j < 0)
    rw [Finset.card_univ] at this
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  rw [LinearMap.mem_ker, Prod.ext_iff] at hx
  have h1 : ∀ i, a i < 0 → c x i = 0 := fun i hi => congrFun hx.1 ⟨i, hi⟩
  have h2 : ∀ j, ¬ b j < 0 → c' x j = 0 := fun j hj => congrFun hx.2 ⟨j, hj⟩
  have hpos : 0 ≤ ∑ i, a i * c x i ^ 2 := by
    refine Finset.sum_nonneg fun i _ => ?_
    by_cases hi : a i < 0
    · simp [h1 i hi]
    · exact mul_nonneg (not_lt.mp hi) (sq_nonneg _)
  have hne : c' x ≠ 0 := fun h0 => hx0 (hc (by rw [h0, map_zero]))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hneg : ∑ j, b j * c' x j ^ 2 < 0 := by
    refine Finset.sum_neg' (fun j _ => ?_) ⟨j, mem_univ j, ?_⟩
    · by_cases hj : b j < 0
      · exact mul_nonpos_of_nonpos_of_nonneg hj.le (sq_nonneg _)
      · simp [h2 j hj]
    · have hb : b j < 0 := by
        by_contra hb
        exact hj (h2 j hb)
      exact mul_neg_of_neg_of_pos hb (pow_pos (lt_of_le_of_ne (abs_nonneg _) (abs_ne_zero.mpr hj).symm) 2 |>.trans_eq (sq_abs _))
  exact absurd (h x) (not_le.mpr (hneg.trans_le hpos))

/-! ### Levels of a symmetric matrix, lowest first -/

section levels
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)

/-- How many levels lie below `μ`, each as often as it occurs. -/
noncomputable def below (μ : ℝ) : ℕ := #{i | hA.eigenvalues i < μ}

/-- The levels, lowest first: `level 0 ≤ level 1 ≤ …`. -/
noncomputable def level (i : Fin n) : ℝ := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)

lemma level_mono : Monotone (level hA) := fun i j hij =>
  hA.eigenvalues₀_antitone (by
    change (j.rev : ℕ) ≤ (i.rev : ℕ)
    have := Fin.le_def.mp hij
    rw [Fin.val_rev, Fin.val_rev]
    omega)

lemma below_eq (μ : ℝ) : below hA μ = #{i | level hA i < μ} := by
  let e : Fin n ≃ Fin n :=
    (Fin.revPerm.trans (finCongr (Fintype.card_fin n).symm)).trans
      (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card (Fin n)) ≃ Fin n)
  refine (Finset.card_equiv e fun i => ?_).symm
  rw [Finset.mem_filter, Finset.mem_filter]
  simp [e, level, Matrix.IsHermitian.eigenvalues]

/-- **The `i`-th level is where the number of levels below goes past `i`.** -/
theorem lt_below_iff (μ : ℝ) (i : Fin n) : (i : ℕ) < below hA μ ↔ level hA i < μ := by
  rw [below_eq]
  constructor
  · intro h
    by_contra! hi
    have hs : ({j | level hA j < μ} : Finset (Fin n)) ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_Iio]
      by_contra! hij
      exact absurd (hi.trans (level_mono hA hij)) (not_le.mpr hj.2)
    have := Finset.card_le_card hs
    rw [Fin.card_Iio] at this
    omega
  · intro h
    have hs : Finset.Iic i ⊆ ({j | level hA j < μ} : Finset (Fin n)) := by
      intro j hj
      rw [Finset.mem_filter]
      exact ⟨mem_univ _, (level_mono hA (Finset.mem_Iic.mp hj)).trans_lt h⟩
    have := Finset.card_le_card hs
    rw [Fin.card_Iic] at this
    omega

lemma below_le_iff (μ : ℝ) (i : Fin n) : below hA μ ≤ i ↔ μ ≤ level hA i := by
  rw [← not_lt, lt_below_iff, not_lt]

lemma below_mono {μ ν : ℝ} (h : μ ≤ ν) : below hA μ ≤ below hA ν :=
  Finset.card_le_card fun i hi => by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans_le h⟩

/-- The coordinates of `x` along the matrix's own directions. -/
noncomputable def along : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ :=
  ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.comp hA.eigenvectorBasis.repr.toLinearEquiv.toLinearMap).comp
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

lemma along_apply (x : Fin n → ℝ) (i : Fin n) : along hA x i = ⇑(hA.eigenvectorBasis i) ⬝ᵥ x := by
  change hA.eigenvectorBasis.repr (WithLp.toLp 2 x) i = _
  rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

lemma sum_along (x y : Fin n → ℝ) : ∑ i, along hA x i * along hA y i = x ⬝ᵥ y := by
  have := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
  rw [dotProduct_comm x y, ← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [along_apply, along_apply, dotProduct_comm y]

lemma along_injective : Function.Injective (along hA) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← dotProduct_self_eq_zero, ← sum_along hA, hx]
  simp

/-- `x · A x - μ x · x`, by levels. -/
theorem by_levels (μ : ℝ) (x : Fin n → ℝ) :
    ∑ i, (hA.eigenvalues i - μ) * along hA x i ^ 2 = x ⬝ᵥ A *ᵥ x - μ * (x ⬝ᵥ x) := by
  have h : ∀ i, along hA (A *ᵥ x) i = hA.eigenvalues i * along hA x i := by
    intro i
    have hT : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
    rw [along_apply, along_apply, dotProduct_mulVec, ← mulVec_transpose, hT, hA.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul]
  rw [← sum_along hA x (A *ᵥ x), ← sum_along hA x x, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h]; ring

lemma below_def' (μ : ℝ) : below hA μ = #{i | hA.eigenvalues i - μ < 0} := by
  simp [below, sub_neg]

end levels

/-! ### A tridiagonal matrix and its pivots -/

/-- `d` on the diagonal, `e` beside it. The code has `e i = -t`. -/
def chain (d e : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  (if (i : ℕ) = j then d i else 0) + (if (i : ℕ) + 1 = j then e i else 0) + (if (j : ℕ) + 1 = i then e j else 0)

lemma chain_symm (d e : ℕ → ℝ) (n : ℕ) : (chain d e n).IsHermitian := by
  ext i j
  rw [conjTranspose_apply, star_trivial, chain, chain]
  by_cases h : (i : ℕ) = j
  · simp [h]
  · simp [h, Ne.symm h]; ring

/-- `x`, and 0 beyond its end. -/
def pad {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ := if h : i < n then x ⟨i, h⟩ else 0

@[simp] lemma pad_val {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : pad x i = x i := by simp [pad]
@[simp] lemma pad_end {n : ℕ} (x : Fin n → ℝ) : pad x n = 0 := by simp [pad]

lemma dot_self {n : ℕ} (x : Fin n → ℝ) : x ⬝ᵥ x = ∑ i ∈ range n, pad x i ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => pad x i ^ 2), dotProduct]
  simp [sq]

lemma dot_chain (d e : ℕ → ℝ) {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ chain d e n *ᵥ x = ∑ i ∈ range n, (d i * pad x i ^ 2 + 2 * e i * pad x i * pad x (i + 1)) := by
  have next : ∀ i ∈ range n, (if i + 1 ∈ range n then e i * pad x (i + 1) else 0) = e i * pad x (i + 1) := by
    intro i hi
    split_ifs with h
    · rfl
    · have : i + 1 = n := by simp only [mem_range] at hi h; omega
      rw [this, pad_end, mul_zero]
  have h1 : x ⬝ᵥ chain d e n *ᵥ x = ∑ i ∈ range n, ∑ j ∈ range n, pad x i *
      (((if i = j then d i else 0) + (if i + 1 = j then e i else 0) + (if j + 1 = i then e j else 0)) * pad x j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, pad x i *
      (((if i = j then d i else 0) + (if i + 1 = j then e i else 0) + (if j + 1 = i then e j else 0)) * pad x j)), dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => pad x i *
      (((if (i : ℕ) = j then d i else 0) + (if (i : ℕ) + 1 = j then e i else 0) + (if j + 1 = i then e j else 0)) * pad x j)),
      mulVec, dotProduct, Finset.mul_sum]
    simp [chain]
  have h2 : ∑ i ∈ range n, ∑ j ∈ range n, pad x i * ((if j + 1 = i then e j else 0) * pad x j)
      = ∑ i ∈ range n, e i * pad x i * pad x (i + 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := next j hj
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq]
    split_ifs with h
    · ring
    · rw [ite_eq_right h] at this
      linear_combination pad x j * this
  have h3 : ∑ i ∈ range n, ∑ j ∈ range n, pad x i * ((if i + 1 = j then e i else 0) * pad x j)
      = ∑ i ∈ range n, e i * pad x i * pad x (i + 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := next i hi
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq]
    split_ifs with h
    · ring
    · rw [ite_eq_right h] at this
      linear_combination pad x i * this
  have h4 : ∑ i ∈ range n, ∑ j ∈ range n, pad x i * ((if i = j then d i else 0) * pad x j)
      = ∑ i ∈ range n, d i * pad x i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, ite_eq_left hi]
    ring
  rw [h1]
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  rw [h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- What the elimination squares: `x i + (e i / p i) x (i + 1)`. -/
noncomputable def folded (p e : ℕ → ℝ) (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ where
  toFun x i := pad x i + e i / p i * pad x (i + 1)
  map_add' x y := by
    ext i
    have h : ∀ k, pad (x + y) k = pad x k + pad y k := fun k => by unfold pad; split_ifs <;> simp
    simp only [h, Pi.add_apply]; ring
  map_smul' r x := by
    ext i
    have h : ∀ k, pad (r • x) k = r * pad x k := fun k => by unfold pad; split_ifs <;> simp
    simp only [h, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma folded_injective (p e : ℕ → ℝ) (n : ℕ) : Function.Injective (folded p e n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : ∀ k ≤ n, pad x (n - k) = 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 : pad x (n - (k + 1)) + e (n - (k + 1)) / p (n - (k + 1)) * pad x (n - (k + 1) + 1) = 0 :=
        congrFun hx ⟨n - (k + 1), by omega⟩
      rwa [show n - (k + 1) + 1 = n - k by omega, ih (by omega), mul_zero, add_zero] at h1
  ext i
  have := h (n - i) (by omega)
  rwa [show n - (n - (i : ℕ)) = i by omega, pad_val] at this

/-- `p` are the pivots of `chain a e`. -/
def Pivots (a e p : ℕ → ℝ) : Prop := p 0 = a 0 ∧ ∀ i, p (i + 1) = a (i + 1) - e i ^ 2 / p i

/-- **The matrix as a sum of squares**, one for each pivot. -/
theorem by_pivots {a e p : ℕ → ℝ} (h : Pivots a e p) (hp : ∀ i, p i ≠ 0) {n : ℕ} (x : Fin n → ℝ) :
    ∑ i : Fin n, p i * folded p e n x i ^ 2 = x ⬝ᵥ chain a e n *ᵥ x := by
  rw [dot_chain]
  have key : ∀ (X : ℕ → ℝ) (m : ℕ), ∑ i ∈ range (m + 1), p i * (X i + e i / p i * X (i + 1)) ^ 2
      = ∑ i ∈ range (m + 1), (a i * X i ^ 2 + 2 * e i * X i * X (i + 1)) + e m ^ 2 / p m * X (m + 1) ^ 2 := by
    intro X m
    induction m with
    | zero =>
      have := hp 0
      simp only [zero_add, Finset.sum_range_one, ← h.1]
      field_simp; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (m + 1)]
      have h1 := hp (m + 1)
      have h2 : a (m + 1) = p (m + 1) + e m ^ 2 / p m := by rw [h.2]; ring
      rw [h2]
      generalize e m ^ 2 / p m = z
      field_simp; ring
  rcases n with _ | m
  · simp
  · have := key (pad x) m
    rw [pad_end] at this
    rw [show ∑ i : Fin (m + 1), p i * folded p e (m + 1) x i ^ 2 = ∑ i ∈ range (m + 1), p i * (pad x i + e i / p i * pad x (i + 1)) ^ 2 from
      Fin.sum_univ_eq_sum_range (fun i => p i * (pad x i + e i / p i * pad x (i + 1)) ^ 2) (m + 1), this]
    ring

/-- How many of the first `n` are negative. -/
noncomputable def negative (p : ℕ → ℝ) (n : ℕ) : ℕ := #{i ∈ range n | p i < 0}

lemma negative_eq (p : ℕ → ℝ) (n : ℕ) : negative p n = #{i : Fin n | p i < 0} := by
  rw [negative, Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if p i < 0 then 1 else 0)]

section counting
variable {a e p : ℕ → ℝ} (h : Pivots a e p) (hp : ∀ i, p i ≠ 0) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {μ : ℝ}
include h hp

lemma negative_le (hx : ∀ x, x ⬝ᵥ A *ᵥ x - μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ chain a e n *ᵥ x) : negative p n ≤ below hA μ := by
  rw [negative_eq, below_def']
  exact neg_le_neg _ (fun j : Fin n => p j) (along hA) (folded p e n) (folded_injective p e n) (by simp)
    fun x => by rw [by_levels, by_pivots h hp]; exact hx x

lemma le_negative (hx : ∀ x, x ⬝ᵥ chain a e n *ᵥ x ≤ x ⬝ᵥ A *ᵥ x - μ * (x ⬝ᵥ x)) : below hA μ ≤ negative p n := by
  rw [negative_eq, below_def']
  exact neg_le_neg (fun j : Fin n => p j) _ (folded p e n) (along hA) (along_injective hA) (by simp)
    fun x => by rw [by_levels, by_pivots h hp]; exact hx x

end counting

lemma chain_shift (d e : ℕ → ℝ) (μ : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    x ⬝ᵥ chain (fun i => d i - μ) e n *ᵥ x = x ⬝ᵥ chain d e n *ᵥ x - μ * (x ⬝ᵥ x) := by
  rw [dot_chain, dot_chain, dot_self, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **As many negative pivots as levels below `μ`**, in any tridiagonal matrix in which no pivot is 0. -/
theorem count_eq_below {d e p : ℕ → ℝ} {μ : ℝ} (h : Pivots (fun i => d i - μ) e p) (hp : ∀ i, p i ≠ 0) (n : ℕ) :
    negative p n = below (chain_symm d e n) μ :=
  le_antisymm (negative_le h hp _ fun x => (chain_shift d e μ x).ge) (le_negative h hp _ fun x => (chain_shift d e μ x).le)

/-- Moving the diagonal by `δ₁` at most and what stands beside it by `δ₂` moves `x · A x` by `(δ₁ + 2 δ₂) x · x` at most. -/
lemma chain_near {a e a' e' : ℕ → ℝ} {δ₁ δ₂ : ℝ} {n : ℕ} (h₁ : ∀ i < n, |a' i - a i| ≤ δ₁) (h₂ : ∀ i, |e' i - e i| ≤ δ₂)
    (x : Fin n → ℝ) : |x ⬝ᵥ chain a' e' n *ᵥ x - x ⬝ᵥ chain a e n *ᵥ x| ≤ (δ₁ + 2 * δ₂) * (x ⬝ᵥ x) := by
  have hδ : 0 ≤ δ₂ := (abs_nonneg _).trans (h₂ 0)
  rw [dot_chain, dot_chain, dot_self, ← Finset.sum_sub_distrib]
  have hs : ∑ i ∈ range n, pad x (i + 1) ^ 2 ≤ ∑ i ∈ range n, pad x i ^ 2 := by
    have := Finset.sum_range_succ' (fun i => pad x i ^ 2) n
    rw [Finset.sum_range_succ, pad_end] at this
    nlinarith [sq_nonneg (pad x 0)]
  calc _ ≤ ∑ i ∈ range n, |a' i * pad x i ^ 2 + 2 * e' i * pad x i * pad x (i + 1)
          - (a i * pad x i ^ 2 + 2 * e i * pad x i * pad x (i + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range n, ((δ₁ + δ₂) * pad x i ^ 2 + δ₂ * pad x (i + 1) ^ 2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have e1 := abs_le.mp (h₁ i (mem_range.mp hi))
      have e2 := h₂ i
      have e3 : |2 * (e' i - e i) * (pad x i * pad x (i + 1))| ≤ δ₂ * (pad x i ^ 2 + pad x (i + 1) ^ 2) := by
        rw [abs_mul, abs_mul, abs_two]
        have : 2 * |pad x i * pad x (i + 1)| ≤ pad x i ^ 2 + pad x (i + 1) ^ 2 := by
          rw [abs_mul, ← sq_abs (pad x i), ← sq_abs (pad x (i + 1))]
          nlinarith [sq_nonneg (|pad x i| - |pad x (i + 1)|)]
        nlinarith [abs_nonneg (pad x i * pad x (i + 1)), abs_nonneg (e' i - e i), sq_nonneg (pad x i), sq_nonneg (pad x (i + 1))]
      rw [abs_le] at e3 ⊢
      constructor <;> nlinarith [sq_nonneg (pad x i)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith

/-! ### `sturmCount` without rounding -/

/-- The pivots as the code works them out, with a pivot that is 0 replaced by `tiny` in the next one. -/
noncomputable def exactPivot (tiny : ℝ) (d : ℕ → ℝ) (t lam : ℝ) : ℕ → ℝ
  | 0 => d 0 - lam
  | i + 1 => d (i + 1) - lam - t ^ 2 / (if exactPivot tiny d t lam i = 0 then tiny else exactPivot tiny d t lam i)

/-- **The guard for a pivot of 0 costs at most `tiny`**: the count never goes past the levels below `λ`, and leaves out
none that is more than `tiny` below. -/
theorem guarded_count {tiny : ℝ} (ht : 0 < tiny) (d : ℕ → ℝ) (t lam : ℝ) (n : ℕ) :
    below (chain_symm d (fun _ => -t) n) (lam - tiny) ≤ negative (exactPivot tiny d t lam) n ∧
      negative (exactPivot tiny d t lam) n ≤ below (chain_symm d (fun _ => -t) n) lam := by
  set q := exactPivot tiny d t lam with hq
  let p : ℕ → ℝ := fun i => if q i = 0 then tiny else q i
  let a : ℕ → ℝ := fun i => d i - lam + if q i = 0 then tiny else 0
  have hp : ∀ i, p i ≠ 0 := fun i => by
    by_cases h : q i = 0
    · simp [p, h, ht.ne']
    · simp [p, h]
  have hpa : Pivots a (fun _ => -t) p := by
    refine ⟨?_, fun i => ?_⟩
    · have h0 : q 0 = d 0 - lam := rfl
      by_cases h : q 0 = 0
      · simp only [p, a, h, ite_true]; linarith
      · simp only [p, a, h, ite_false]; linarith
    · have h1 : q (i + 1) = d (i + 1) - lam - t ^ 2 / p i := rfl
      by_cases h : q (i + 1) = 0
      · simp only [p, a, h, ite_true, neg_sq]; linarith
      · simp only [p, a, h, ite_false, neg_sq]; linarith
  have hneg : negative q n = negative p n := by
    unfold negative
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    by_cases h : q i = 0
    · simp [p, h, ht.le]
    · simp [p, h]
  have hform : ∀ x : Fin n → ℝ, x ⬝ᵥ chain a (fun _ => -t) n *ᵥ x
      = x ⬝ᵥ chain (fun i => d i - lam) (fun _ => -t) n *ᵥ x + ∑ i ∈ range n, (if q i = 0 then tiny else 0) * pad x i ^ 2 := by
    intro x
    rw [dot_chain, dot_chain, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [a]; ring
  rw [hneg]
  constructor
  · refine le_negative hpa hp _ fun x => ?_
    rw [hform, chain_shift]
    have : ∑ i ∈ range n, (if q i = 0 then tiny else 0) * pad x i ^ 2 ≤ tiny * (x ⬝ᵥ x) := by
      rw [dot_self, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      split_ifs <;> linarith
    linarith
  · refine negative_le hpa hp _ fun x => ?_
    rw [hform, chain_shift]
    have : 0 ≤ ∑ i ∈ range n, (if q i = 0 then tiny else 0) * pad x i ^ 2 := by
      refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ (sq_nonneg _)
      split_ifs <;> linarith
    linarith

/-! ### `sturmCount` with every operation rounded -/

/-- What an operation does to its exact result `x`. -/
structure Rounds (u η Ω : ℝ) (fl : ℝ → EReal) : Prop where
  near : ∀ x y : ℝ, fl x = y → |y - x| ≤ u * |x| + η
  top : ∀ x, fl x = ⊤ → Ω ≤ x
  bot : ∀ x, fl x = ⊥ → x ≤ -Ω

/-- No rounding at all is allowed too. -/
lemma rounds_exact (Ω : ℝ) : Rounds 0 0 Ω (fun x => (x : EReal)) where
  near x y h := by simp [EReal.coe_eq_coe_iff.mp h]
  top x h := absurd h (EReal.coe_ne_top x)
  bot x h := absurd h (EReal.coe_ne_bot x)

/-- `t2 / (q === 0 ? tiny : q)`; a number divided by `±∞` is 0. -/
noncomputable def quotient (fl : ℝ → EReal) (tiny t2 : ℝ) : EReal → EReal
  | ⊥ => 0
  | ⊤ => 0
  | (q : ℝ) => fl (t2 / if q = 0 then tiny else q)

lemma quotient_coe (fl : ℝ → EReal) (tiny t2 q : ℝ) : quotient fl tiny t2 (q : EReal) = fl (t2 / if q = 0 then tiny else q) := rfl

/-- `a - r`, where `r` may have overflowed. -/
noncomputable def minus (fl : ℝ → EReal) (a : ℝ) : EReal → EReal
  | ⊥ => ⊤
  | ⊤ => ⊥
  | (r : ℝ) => fl (a - r)

/-- `q` in `sturmCount(d, t, lam)`, after `i` turns of its loop. `t2` is the rounded `t * t`. -/
noncomputable def pivot (fl : ℝ → EReal) (tiny : ℝ) (d : ℕ → ℝ) (t2 lam : ℝ) : ℕ → EReal
  | 0 => fl (d 0 - lam)
  | i + 1 => minus fl (fl (d (i + 1) - lam)).toReal (quotient fl tiny t2 (pivot fl tiny d t2 lam i))

/-- `sturmCount(d, t, lam)`. -/
noncomputable def sturmCount (fl : ℝ → EReal) (tiny : ℝ) (d : ℕ → ℝ) (t2 : ℝ) (n : ℕ) (lam : ℝ) : ℕ :=
  #{i ∈ range n | pivot fl tiny d t2 lam i < 0}

/-- By how much rounding can move a level as `sturmCount` sees it: `S` bounds `|d i - λ|`, and pivots larger than `M`
may have overflowed. The first term and the last matter: in double precision they are about `10⁻¹⁶` of the matrix. -/
noncomputable def slack (u η tiny S M t2 t : ℝ) : ℝ := u * S + 4 * η + tiny + t2 / M + 4 * u * t

section rounding
variable {u η Ω tiny S M t2 : ℝ} {fl : ℝ → EReal}

/-- The pivot `q` of the code has the sign of `p`, which is what it is without the last rounding, and never 0. -/
def Stands (u tiny M : ℝ) (q : EReal) (p : ℝ) : Prop :=
  (∃ y : ℝ, q = y ∧ ((y ≠ 0 ∧ ∃ s, |s| ≤ u ∧ y = (1 + s) * p) ∨ (y = 0 ∧ p = tiny))) ∨ (q = ⊥ ∧ p ≤ -M) ∨ (q = ⊤ ∧ M ≤ p)

lemma Stands.ne_zero {q : EReal} {p : ℝ} (ht : 0 < tiny) (hM : 0 < M) (h : Stands u tiny M q p) : p ≠ 0 := by
  rcases h with ⟨y, -, ⟨hy, s, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact right_ne_zero_of_mul hy
  · exact ht.ne'
  · linarith
  · linarith

lemma Stands.neg_iff {q : EReal} {p : ℝ} (hu : u < 1) (ht : 0 < tiny) (hM : 0 < M) (h : Stands u tiny M q p) : q < 0 ↔ p < 0 := by
  rcases h with ⟨y, rfl, ⟨hy, s, hs, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have : 0 < 1 + s := by linarith [(abs_le.mp hs).1]
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    constructor
    · intro h; by_contra! hp; exact absurd h (not_lt.mpr (mul_nonneg this.le hp))
    · exact fun h => mul_neg_of_pos_of_neg this h
  · simp [ht.le]
  · simpa using by linarith
  · simpa using by linarith

/-- An error in two parts, one relative and one absolute, is one of each. -/
lemma split_error {x y : ℝ} (hη : 0 ≤ η) (hu : 0 ≤ u) (h : |y - x| ≤ u * |x| + η) : ∃ k h, |k| ≤ u ∧ |h| ≤ η ∧ y = (1 + k) * x + h := by
  have hx := mul_nonneg hu (abs_nonneg x)
  rw [abs_le] at h
  have key : ∃ r, |r| ≤ u * |x| ∧ |y - x - r| ≤ η := by
    rcases le_or_gt (u * |x|) (y - x) with h1 | h1
    · exact ⟨u * |x|, (abs_of_nonneg hx).le, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rcases le_or_gt (y - x) (-(u * |x|)) with h2 | h2
      · exact ⟨-(u * |x|), by rw [abs_neg, abs_of_nonneg hx], abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · exact ⟨y - x, abs_le.mpr ⟨h2.le, h1.le⟩, by simpa using hη⟩
  obtain ⟨r, h1, h2⟩ := key
  rcases eq_or_ne x 0 with rfl | hx0
  · have : r = 0 := by simpa using h1
    exact ⟨0, y, by simpa using hu, by simpa [this] using h2, by ring⟩
  · refine ⟨r / x, y - x - r, ?_, h2, ?_⟩
    · rw [abs_div, div_le_iff₀ (abs_pos.mpr hx0)]; exact h1
    · field_simp; ring

/-- The last rounding of a pivot leaves its sign alone, but for `tiny` and what underflows. -/
lemma stands_round (hfl : Rounds u η Ω fl) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) (hη : 0 ≤ η) (ht : 0 < tiny) (hM : M ≤ Ω) (z : ℝ) :
    ∃ p, Stands u tiny M (fl z) p ∧ |p - z| ≤ 2 * η + tiny := by
  rcases hq : fl z with _ | _ | y
  · exact ⟨z, Or.inr (Or.inl ⟨rfl, by linarith [hfl.bot z hq]⟩), by simp; linarith⟩
  · exact ⟨z, Or.inr (Or.inr ⟨rfl, by linarith [hfl.top z hq]⟩), by simp; linarith⟩
  · obtain ⟨k, h, hk, hh, hy⟩ := split_error hη hu0 (hfl.near z y hq)
    have hk1 : 3 / 4 ≤ 1 + k := by linarith [(abs_le.mp hk).1]
    have hk0 : (1 + k) ≠ 0 := by linarith
    have hh' : |h / (1 + k)| ≤ 2 * η := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + k), div_le_iff₀ (by linarith)]
      nlinarith
    have hp : y = (1 + k) * (z + h / (1 + k)) := by rw [hy]; field_simp
    by_cases hy0 : y = 0
    · refine ⟨tiny, Or.inl ⟨y, rfl, Or.inr ⟨hy0, rfl⟩⟩, ?_⟩
      have : z = -(h / (1 + k)) := by
        rcases mul_eq_zero.mp (hp ▸ hy0) with h0 | h0
        · exact absurd h0 hk0
        · linarith
      rw [this, sub_neg_eq_add]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos ht]; linarith)
    · exact ⟨z + h / (1 + k), Or.inl ⟨y, rfl, Or.inl ⟨hy0, k, hk, hp⟩⟩, by rw [add_sub_cancel_left]; linarith⟩

/-- **One turn of the loop is exact for a matrix nearby**: the next pivot of the code stands for `D - c / p`, with `D` close to
`d - λ` and `c` to `t2`. -/
lemma stands_next (hfl : Rounds u η Ω fl) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) (hη : 0 ≤ η) (ht : 0 < tiny) (hM : 0 < M) (h2 : 0 ≤ t2)
    {v : ℝ} (hv : |v| ≤ S) (hΩ : (1 + u) * S + η + M ≤ Ω) {q : EReal} {p : ℝ} (hp : Stands u tiny M q p) :
    ∃ p' D c, Stands u tiny M (minus fl (fl v).toReal (quotient fl tiny t2 q)) p' ∧ p' = D - c / p ∧
      |D - v| ≤ u * S + 4 * η + tiny + t2 / M ∧ t2 * (1 - u) ≤ c * (1 + u) ∧ c * (1 - u) ≤ t2 * (1 + u) := by
  have hS : 0 ≤ S := (abs_nonneg v).trans hv
  have h2M : 0 ≤ t2 / M := div_nonneg h2 hM.le
  have huv : u * |v| ≤ u * S := mul_le_mul_of_nonneg_left hv hu0
  have huS : 0 ≤ u * S := mul_nonneg hu0 hS
  -- `d - λ`, rounded
  obtain ⟨a, ha⟩ : ∃ a : ℝ, fl v = a := by
    rcases hq : fl v with _ | _ | a
    · have := hfl.bot v hq; have := (abs_le.mp hv).1; nlinarith
    · have := hfl.top v hq; have := (abs_le.mp hv).2; nlinarith
    · exact ⟨a, rfl⟩
  have hav := hfl.near v a ha
  have haS : |a| ≤ Ω - M := by
    have := abs_sub_abs_le_abs_sub a v
    linarith
  rw [ha, EReal.toReal_coe]
  have hpne := hp.ne_zero ht hM
  have hMΩ : M ≤ Ω := by nlinarith
  rw [abs_le] at haS
  -- the pivot was a number
  have real : ∀ g s : ℝ, |s| ≤ u → g = (1 + s) * p →
      ∃ p' D c, Stands u tiny M (minus fl a (fl (t2 / g))) p' ∧ p' = D - c / p ∧
        |D - v| ≤ u * S + 4 * η + tiny + t2 / M ∧ t2 * (1 - u) ≤ c * (1 + u) ∧ c * (1 - u) ≤ t2 * (1 + u) := by
    intro g s hs hg
    rw [abs_le] at hs
    have hs1 : 0 < 1 + s := by linarith
    have hc0 : t2 / g = t2 / (1 + s) / p := by rw [hg, div_div]
    have hc : ∀ k : ℝ, |k| ≤ u → t2 * (1 - u) ≤ (1 + k) * t2 / (1 + s) * (1 + u) ∧ (1 + k) * t2 / (1 + s) * (1 - u) ≤ t2 * (1 + u) := by
      intro k hk
      rw [abs_le] at hk
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hs1, div_le_iff₀ hs1]
      constructor
      · have : (1 - u) * (1 + s) ≤ (1 + k) * (1 + u) := by nlinarith
        nlinarith
      · have : (1 + k) * (1 - u) ≤ (1 + u) * (1 + s) := by nlinarith
        nlinarith
    rcases hr : fl (t2 / g) with _ | _ | r
    · refine ⟨a - t2 / g, a, (1 + 0) * t2 / (1 + s), Or.inr (Or.inr ⟨rfl, ?_⟩), ?_, by linarith, hc 0 (by simpa using hu0)⟩
      · linarith [hfl.bot _ hr]
      · rw [hc0]; ring
    · refine ⟨a - t2 / g, a, (1 + 0) * t2 / (1 + s), Or.inr (Or.inl ⟨rfl, ?_⟩), ?_, by linarith, hc 0 (by simpa using hu0)⟩
      · linarith [hfl.top _ hr]
      · rw [hc0]; ring
    · obtain ⟨k, h, hk, hh, hy⟩ := split_error hη hu0 (hfl.near _ r hr)
      obtain ⟨p', hp', hnear⟩ := stands_round hfl hu0 hu hη ht hMΩ (a - r)
      refine ⟨p', p' + (1 + k) * t2 / (1 + s) / p, (1 + k) * t2 / (1 + s), hp', by ring, ?_, hc k hk⟩
      have : p' + (1 + k) * t2 / (1 + s) / p - v = (p' - (a - r)) + (a - v) + -h := by
        rw [hy, hc0]; ring
      rw [this]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg]
      linarith
  rcases hp with ⟨y, rfl, ⟨hy, s, hs, hys⟩ | ⟨rfl, rfl⟩⟩ | hinf
  · have := real y s hs hys
    rwa [quotient_coe, ite_eq_right hy]
  · have := real p 0 (by simpa using hu0) (by ring)
    rwa [quotient_coe, ite_eq_left rfl]
  -- the pivot had overflowed
  · have hq : quotient fl tiny t2 q = ((0 : ℝ) : EReal) := by rcases hinf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl
    have hpM : |t2 / p| ≤ t2 / M := by
      rw [abs_div, abs_of_nonneg h2]
      refine div_le_div_of_nonneg_left h2 hM ?_
      rcases hinf with ⟨-, h⟩ | ⟨-, h⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · exact h.trans (le_abs_self p)
    obtain ⟨p', hp', hnear⟩ := stands_round hfl hu0 hu hη ht hMΩ (a - 0)
    refine ⟨p', p' + t2 / p, t2, by rw [hq]; exact hp', by ring, ?_, by nlinarith, by nlinarith⟩
    have : p' + t2 / p - v = (p' - (a - 0)) + (a - v) + t2 / p := by ring
    rw [this]
    refine (abs_add_three _ _ _).trans ?_
    linarith

/-- The root of something within a factor of about `1 ± 3u` of `t²` is within `2 u t` of `t`. -/
lemma sqrt_near (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) {t c : ℝ} (ht : 0 ≤ t) (h2 : |t2 - t ^ 2| ≤ u * t ^ 2)
    (h3 : t2 * (1 - u) ≤ c * (1 + u)) (h4 : c * (1 - u) ≤ t2 * (1 + u)) : |-√c - -t| ≤ 2 * u * t := by
  rw [abs_le] at h2
  have ht2 := sq_nonneg t
  have hc1 : (t * (1 - 2 * u)) ^ 2 ≤ c := by
    have h5 : (t * (1 - 2 * u)) ^ 2 * (1 + u) ≤ t ^ 2 * ((1 - u) * (1 - u)) := by
      have : (1 - 2 * u) ^ 2 * (1 + u) ≤ (1 - u) * (1 - u) := by nlinarith [mul_nonneg hu0 hu0]
      nlinarith
    have h6 : t ^ 2 * ((1 - u) * (1 - u)) ≤ t2 * (1 - u) := by nlinarith
    exact le_of_mul_le_mul_right (h5.trans (h6.trans h3)) (by linarith)
  have hc2 : c ≤ (t * (1 + 2 * u)) ^ 2 := by
    have h5 : t ^ 2 * ((1 + u) * (1 + u)) ≤ (t * (1 + 2 * u)) ^ 2 * (1 - u) := by
      have : (1 + u) * (1 + u) ≤ (1 + 2 * u) ^ 2 * (1 - u) := by nlinarith [mul_nonneg hu0 hu0]
      nlinarith
    have h6 : t2 * (1 + u) ≤ t ^ 2 * ((1 + u) * (1 + u)) := by nlinarith
    exact le_of_mul_le_mul_right (h4.trans (h6.trans h5)) (by linarith)
  have r1 : t * (1 - 2 * u) ≤ √c := Real.le_sqrt_of_sq_le hc1
  have r2 : √c ≤ t * (1 + 2 * u) := (Real.sqrt_le_sqrt hc2).trans_eq (Real.sqrt_sq (by positivity))
  rw [abs_le]
  constructor <;> linarith

/-- **The count of the code, rounding and overflow included, is that of a level moved by at most `slack`.** -/
theorem sturmCount_between (hfl : Rounds u η Ω fl) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) (hη : 0 ≤ η) (ht : 0 < tiny) (hM : 0 < M)
    {t : ℝ} (ht0 : 0 ≤ t) (h2 : |t2 - t ^ 2| ≤ u * t ^ 2) {d : ℕ → ℝ} {lam : ℝ} {n : ℕ} (hS : ∀ i < n, |d i - lam| ≤ S)
    (hΩ : (1 + u) * S + η + M ≤ Ω) :
    below (chain_symm d (fun _ => -t) n) (lam - slack u η tiny S M t2 t) ≤ sturmCount fl tiny d t2 n lam ∧
      sturmCount fl tiny d t2 n lam ≤ below (chain_symm d (fun _ => -t) n) (lam + slack u η tiny S M t2 t) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [below, sturmCount]
  have ht2 : 0 ≤ t2 := by have := (abs_le.mp h2).1; nlinarith [sq_nonneg t]
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 hn)
  -- beyond the end of the matrix the diagonal may as well be λ
  let d' : ℕ → ℝ := fun i => if i < n then d i else lam
  have hd' : ∀ i, |d' i - lam| ≤ S := fun i => by
    by_cases h : i < n
    · simpa [d', h] using hS i h
    · simpa [d', h] using hS0
  have hsame : ∀ i < n, pivot fl tiny d t2 lam i = pivot fl tiny d' t2 lam i := by
    intro i
    induction i with
    | zero => intro h; simp [pivot, d', h]
    | succ i ih => intro h; simp only [pivot, ih (by omega)]; simp [d', h]
  set q := pivot fl tiny d' t2 lam with hq
  have hMΩ : M ≤ Ω := by nlinarith
  obtain ⟨p₀, hp₀, hnear₀⟩ := stands_round hfl hu0 hu hη ht hMΩ (d' 0 - lam)
  choose! next D c hnext using fun (i : ℕ) (p : ℝ) (hp : Stands u tiny M (q i) p) =>
    stands_next hfl hu0 hu hη ht hM ht2 (hd' (i + 1)) hΩ hp
  let p : ℕ → ℝ := fun i => Nat.rec (motive := fun _ => ℝ) p₀ (fun i p => next i p) i
  have hs : ∀ i, Stands u tiny M (q i) (p i) := by
    intro i
    induction i with
    | zero => exact hp₀
    | succ i ih => exact (hnext i (p i) ih).1
  let a : ℕ → ℝ := fun i => Nat.casesOn (motive := fun _ => ℝ) i p₀ fun i => D i (p i)
  let e : ℕ → ℝ := fun i => -√(c i (p i))
  have hc0 : ∀ i, 0 ≤ c i (p i) := fun i => by
    have := (hnext i (p i) (hs i)).2.2.2.1
    have : 0 ≤ c i (p i) * (1 + u) := le_trans (mul_nonneg ht2 (by linarith)) this
    exact nonneg_of_mul_nonneg_left this (by linarith)
  have hpiv : Pivots a e p := by
    refine ⟨rfl, fun i => ?_⟩
    have := (hnext i (p i) (hs i)).2.1
    simp only [e, neg_sq, Real.sq_sqrt (hc0 i)]
    exact this
  have hp : ∀ i, p i ≠ 0 := fun i => (hs i).ne_zero ht hM
  have hcount : sturmCount fl tiny d t2 n lam = negative p n := by
    unfold sturmCount negative
    congr 1
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun hi => ?_
    rw [hsame i (mem_range.mp hi)]
    exact (hs i).neg_iff (by linarith) ht hM
  have hdiag : ∀ i < n, |a i - (d i - lam)| ≤ u * S + 4 * η + tiny + t2 / M := by
    intro i hi
    have hdi : d i = d' i := by simp [d', hi]
    rw [hdi]
    cases i with
    | zero =>
      have : 0 ≤ t2 / M := div_nonneg ht2 hM.le
      have : 0 ≤ u * S := mul_nonneg hu0 hS0
      exact hnear₀.trans (by linarith)
    | succ i => exact (hnext i (p i) (hs i)).2.2.1
  have hoff : ∀ i, |e i - -t| ≤ 2 * u * t := fun i =>
    sqrt_near hu0 hu ht0 h2 (hnext i (p i) (hs i)).2.2.2.1 (hnext i (p i) (hs i)).2.2.2.2
  have hclose := fun x : Fin n → ℝ => abs_le.mp (chain_near (a := fun i => d i - lam) (e := fun _ => -t) hdiag hoff x)
  rw [hcount]
  constructor
  · refine le_negative hpiv hp _ fun x => ?_
    have := (hclose x).2
    rw [chain_shift] at this
    unfold slack
    linarith
  · refine negative_le hpiv hp _ fun x => ?_
    have := (hclose x).1
    rw [chain_shift] at this
    unfold slack
    linarith

end rounding

/-! ### The interval that is halved -/

/-- The loop over `it` in `lowest`: `mid` is `0.5 * (lo + hi)`, and it ends when that is no longer between the two. -/
noncomputable def halve (count : ℝ → ℕ) (mid : ℝ → ℝ → ℝ) (i : ℕ) : ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, b => b
  | N + 1, b =>
    if mid b.1 b.2 ≤ b.1 ∨ b.2 ≤ mid b.1 b.2 then b
    else if i < count (mid b.1 b.2) then halve count mid i N (b.1, mid b.1 b.2)
    else halve count mid i N (mid b.1 b.2, b.2)

/-- `lo` and `hi` at the end of the loop for level `i`, which starts from the level before. -/
noncomputable def bracket (count : ℝ → ℕ) (mid : ℝ → ℝ → ℝ) (lo₀ hi₀ : ℝ) (N : ℕ) : ℕ → ℝ × ℝ
  | 0 => halve count mid 0 N (lo₀, hi₀)
  | i + 1 => halve count mid (i + 1) N
      (mid (bracket count mid lo₀ hi₀ N i).1 (bracket count mid lo₀ hi₀ N i).2, hi₀)

/-- `energies[i]` of `lowest`. -/
noncomputable def energies (count : ℝ → ℕ) (mid : ℝ → ℝ → ℝ) (lo₀ hi₀ : ℝ) (N i : ℕ) : ℝ :=
  mid (bracket count mid lo₀ hi₀ N i).1 (bracket count mid lo₀ hi₀ N i).2

section halving
variable {count : ℝ → ℕ} {mid : ℝ → ℝ → ℝ} {lo₀ hi₀ : ℝ}

lemma halve_within (hmid : ∀ a b, a ≤ b → a ≤ mid a b ∧ mid a b ≤ b) (i N : ℕ) (b : ℝ × ℝ) (hb : b.1 ≤ b.2) :
    b.1 ≤ (halve count mid i N b).1 ∧ (halve count mid i N b).1 ≤ (halve count mid i N b).2 ∧ (halve count mid i N b).2 ≤ b.2 := by
  induction N generalizing b with
  | zero => exact ⟨le_rfl, hb, le_rfl⟩
  | succ N ih =>
    have hm := hmid b.1 b.2 hb
    rw [halve]
    split_ifs with h1 h2
    · exact ⟨le_rfl, hb, le_rfl⟩
    · have := ih (b.1, mid b.1 b.2) hm.1
      exact ⟨this.1, this.2.1, this.2.2.trans hm.2⟩
    · have := ih (mid b.1 b.2, b.2) hm.2
      exact ⟨hm.1.trans this.1, this.2.1, this.2.2⟩

/-- What is known of the level at both ends of the interval stays true, however it is halved. -/
lemma halve_keeps (hmid : ∀ a b, a ≤ b → a ≤ mid a b ∧ mid a b ≤ b) {i : ℕ} {E δ δ' : ℝ} (hδ : δ ≤ δ')
    (hlo : ∀ m, lo₀ ≤ m → m ≤ hi₀ → count m ≤ i → m - δ ≤ E) (hhi : ∀ m, lo₀ ≤ m → m ≤ hi₀ → i < count m → E ≤ m + δ)
    (N : ℕ) (b : ℝ × ℝ) (hb : b.1 ≤ b.2) (h0 : lo₀ ≤ b.1) (h1 : b.2 ≤ hi₀) (hl : b.1 - δ' ≤ E) (hh : E ≤ b.2 + δ) :
    (halve count mid i N b).1 - δ' ≤ E ∧ E ≤ (halve count mid i N b).2 + δ := by
  induction N generalizing b with
  | zero => exact ⟨hl, hh⟩
  | succ N ih =>
    have hm := hmid b.1 b.2 hb
    rw [halve]
    split_ifs with h2 h3
    · exact ⟨hl, hh⟩
    · exact ih _ hm.1 h0 (hm.2.trans h1) hl (hhi _ (h0.trans hm.1) (hm.2.trans h1) h3)
    · exact ih _ hm.2 (h0.trans hm.1) h1 (by have := hlo _ (h0.trans hm.1) (hm.2.trans h1) (not_lt.mp h3); linarith) hh

/-- **No level is skipped, and none is listed twice in place of another**: the `i`-th number of the list belongs to the `i`-th
level, if the count is right to within `δ` in `λ`. The count need not grow with `λ`. Each search starts where the one before ended,
which can add its width `w`. -/
theorem energies_close {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {δ w : ℝ} (hw : 0 ≤ w)
    (hmid : ∀ a b, a ≤ b → a ≤ mid a b ∧ mid a b ≤ b) (h0 : lo₀ ≤ hi₀)
    (hcount : ∀ m, lo₀ ≤ m → m ≤ hi₀ → below hA (m - δ) ≤ count m ∧ count m ≤ below hA (m + δ))
    (hlevels : ∀ i, lo₀ - δ ≤ level hA i ∧ level hA i ≤ hi₀ + δ) (N : ℕ) (i : Fin n)
    (hwidth : ∀ j ≤ (i : ℕ), (bracket count mid lo₀ hi₀ N j).2 - (bracket count mid lo₀ hi₀ N j).1 ≤ w) :
    |energies count mid lo₀ hi₀ N i - level hA i| ≤ δ + (i + 1) * w := by
  have lo : ∀ j : Fin n, ∀ m, lo₀ ≤ m → m ≤ hi₀ → count m ≤ j → m - δ ≤ level hA j := fun j m h1 h2 h3 =>
    (below_le_iff hA _ j).mp ((hcount m h1 h2).1.trans h3)
  have hi : ∀ j : Fin n, ∀ m, lo₀ ≤ m → m ≤ hi₀ → (j : ℕ) < count m → level hA j ≤ m + δ := fun j m h1 h2 h3 =>
    ((lt_below_iff hA _ j).mp (h3.trans_le (hcount m h1 h2).2)).le
  have main : ∀ (k : ℕ) (hk : k < n), k ≤ i → lo₀ ≤ (bracket count mid lo₀ hi₀ N k).1 ∧
      (bracket count mid lo₀ hi₀ N k).1 ≤ (bracket count mid lo₀ hi₀ N k).2 ∧ (bracket count mid lo₀ hi₀ N k).2 ≤ hi₀ ∧
      (bracket count mid lo₀ hi₀ N k).1 - (δ + k * w) ≤ level hA ⟨k, hk⟩ ∧
      level hA ⟨k, hk⟩ ≤ (bracket count mid lo₀ hi₀ N k).2 + δ := by
    intro k
    induction k with
    | zero =>
      intro hk _
      have h1 := halve_within (count := count) hmid 0 N (lo₀, hi₀) h0
      have h2 := halve_keeps (count := count) hmid (δ' := δ + (0 : ℕ) * w) (by simp) (lo ⟨0, hk⟩) (hi ⟨0, hk⟩) N (lo₀, hi₀) h0 le_rfl le_rfl
        (by simpa using (hlevels ⟨0, hk⟩).1) (hlevels ⟨0, hk⟩).2
      exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩
    | succ k ih =>
      intro hk hki
      obtain ⟨g1, g2, g3, g4, -⟩ := ih (by omega) (by omega)
      have hw' := hwidth k (by omega)
      set b := bracket count mid lo₀ hi₀ N k
      have hm := hmid b.1 b.2 g2
      have hstart : mid b.1 b.2 ≤ hi₀ := hm.2.trans g3
      have h1 := halve_within (count := count) hmid (k + 1) N (mid b.1 b.2, hi₀) hstart
      have hmono : level hA ⟨k, by omega⟩ ≤ level hA ⟨k + 1, hk⟩ := level_mono hA (by simp [Fin.le_def])
      have hk0 : (0 : ℝ) ≤ (k + 1 : ℕ) * w := by positivity
      have h2 := halve_keeps (count := count) hmid (δ' := δ + (k + 1 : ℕ) * w) (by linarith) (lo ⟨k + 1, hk⟩) (hi ⟨k + 1, hk⟩) N
        (mid b.1 b.2, hi₀) hstart (g1.trans hm.1) le_rfl (by push_cast; linarith) (hlevels ⟨k + 1, hk⟩).2
      exact ⟨(g1.trans hm.1).trans h1.1, h1.2.1, h1.2.2, h2⟩
  obtain ⟨-, g2, -, g4, g5⟩ := main i i.2 le_rfl
  have hm := hmid _ _ g2
  have hw' := hwidth i le_rfl
  have : (0 : ℝ) ≤ (i : ℕ) * w := by positivity
  rw [energies, abs_le]
  constructor <;> linarith

end halving

/-- Every level is within `2t` of the diagonal: where `lo0` and `hi0` of `lowest` come from. -/
theorem level_bounds {d : ℕ → ℝ} {t lo hi : ℝ} (ht : 0 ≤ t) {n : ℕ} (hd : ∀ i < n, lo ≤ d i - 2 * t ∧ d i + 2 * t ≤ hi) (i : Fin n) :
    lo ≤ level (chain_symm d (fun _ => -t) n) i ∧ level (chain_symm d (fun _ => -t) n) i ≤ hi := by
  set hA := chain_symm d (fun _ => -t) n
  have hx : ∀ x : Fin n → ℝ, lo * (x ⬝ᵥ x) ≤ x ⬝ᵥ chain d (fun _ => -t) n *ᵥ x ∧
      x ⬝ᵥ chain d (fun _ => -t) n *ᵥ x ≤ hi * (x ⬝ᵥ x) := by
    intro x
    have h1 := abs_le.mp (chain_near (a := d) (e := fun _ => 0) (a' := d) (e' := fun _ => -t) (δ₁ := 0) (δ₂ := t) (n := n)
      (by simp) (by simp [abs_of_nonneg ht]) x)
    have h2 : x ⬝ᵥ chain d (fun _ => 0) n *ᵥ x = ∑ i ∈ range n, d i * pad x i ^ 2 := by rw [dot_chain]; simp
    have h3 : (lo + 2 * t) * (x ⬝ᵥ x) ≤ ∑ i ∈ range n, d i * pad x i ^ 2 := by
      rw [dot_self, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (by linarith [(hd i (mem_range.mp hi)).1]) (sq_nonneg _)
    have h4 : ∑ i ∈ range n, d i * pad x i ^ 2 ≤ (hi - 2 * t) * (x ⬝ᵥ x) := by
      rw [dot_self, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (by linarith [(hd i (mem_range.mp hi)).2]) (sq_nonneg _)
    constructor <;> linarith [h1.1, h1.2]
  constructor
  · rw [← below_le_iff, below_def']
    refine le_trans (neg_le_neg (fun _ : Fin n => (0 : ℝ)) _ LinearMap.id (along hA) (along_injective hA) (by simp) fun x => ?_) (by simp)
    rw [by_levels]
    simpa using (hx x).1
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    rw [← lt_below_iff, below_def']
    refine lt_of_lt_of_le ?_ (neg_le_neg _ (fun _ : Fin n => -ε) (along hA) LinearMap.id Function.injective_id (by simp) fun x => ?_)
    · simp [hε]
    · rw [by_levels]
      have : ∑ j : Fin n, -ε * (LinearMap.id (R := ℝ) x : Fin n → ℝ) j ^ 2 = -ε * (x ⬝ᵥ x) := by
        rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [sq]
      rw [this]
      linarith [(hx x).2]

/-! ### Together -/

/-- Halving without rounding halves. -/
lemma halve_width (count : ℝ → ℕ) (i N : ℕ) (b : ℝ × ℝ) (hb : b.1 ≤ b.2) :
    (halve count (fun a b => (a + b) / 2) i N b).2 - (halve count (fun a b => (a + b) / 2) i N b).1 ≤ (b.2 - b.1) / 2 ^ N := by
  induction N generalizing b with
  | zero => simp [halve]
  | succ N ih =>
    rw [halve]
    split_ifs with h1 h2
    · have : b.2 - b.1 = 0 := by rcases h1 with h | h <;> linarith
      rw [this]; simp
    · refine (ih (b.1, (b.1 + b.2) / 2) (by simp only; linarith)).trans_eq ?_
      simp only; rw [pow_succ]; field_simp; ring
    · refine (ih ((b.1 + b.2) / 2, b.2) (by simp only; linarith)).trans_eq ?_
      simp only; rw [pow_succ]; field_simp; ring

/-- **`lowest` in exact arithmetic**: after `N` halvings each number is within `tiny + (i + 1) (hi₀ - lo₀) / 2ᴺ` of its level. -/
theorem lowest_exact {tiny : ℝ} (htiny : 0 < tiny) {d : ℕ → ℝ} {t lo₀ hi₀ : ℝ} (ht : 0 ≤ t) {n : ℕ} (h0 : lo₀ ≤ hi₀)
    (hd : ∀ i < n, lo₀ ≤ d i - 2 * t ∧ d i + 2 * t ≤ hi₀) (N : ℕ) (i : Fin n) :
    |energies (fun lam => negative (exactPivot tiny d t lam) n) (fun a b => (a + b) / 2) lo₀ hi₀ N i - level (chain_symm d (fun _ => -t) n) i|
      ≤ tiny + (i + 1) * ((hi₀ - lo₀) / 2 ^ N) := by
  have hmid : ∀ a b : ℝ, a ≤ b → a ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b := fun a b h => ⟨by linarith, by linarith⟩
  have hin : ∀ j, lo₀ ≤ (bracket (fun lam => negative (exactPivot tiny d t lam) n) (fun a b => (a + b) / 2) lo₀ hi₀ N j).1 ∧
      (bracket (fun lam => negative (exactPivot tiny d t lam) n) (fun a b => (a + b) / 2) lo₀ hi₀ N j).1 ≤
        (bracket (fun lam => negative (exactPivot tiny d t lam) n) (fun a b => (a + b) / 2) lo₀ hi₀ N j).2 ∧
      (bracket (fun lam => negative (exactPivot tiny d t lam) n) (fun a b => (a + b) / 2) lo₀ hi₀ N j).2 ≤ hi₀ := by
    intro j
    induction j with
    | zero => exact halve_within hmid 0 N (lo₀, hi₀) h0
    | succ j ih =>
      have hm := hmid _ _ ih.2.1
      have := halve_within (count := fun lam => negative (exactPivot tiny d t lam) n) hmid (j + 1) N (_, hi₀) (hm.2.trans ih.2.2)
      exact ⟨(ih.1.trans hm.1).trans this.1, this.2⟩
  refine energies_close (chain_symm d (fun _ => -t) n) (by have := sub_nonneg.mpr h0; positivity) hmid h0 (fun m _ _ => ?_)
    (fun j => ?_) N i fun j _ => ?_
  · have := guarded_count htiny d t m n
    exact ⟨this.1, this.2.trans (below_mono _ (by linarith))⟩
  · have := level_bounds ht hd j
    constructor <;> linarith [this.1, this.2]
  · cases j with
    | zero => exact halve_width _ 0 N (lo₀, hi₀) h0
    | succ j =>
      have hj := hin j
      have hm := hmid _ _ hj.2.1
      refine (halve_width _ (j + 1) N (_, hi₀) (hm.2.trans hj.2.2)).trans ?_
      have : lo₀ ≤ _ := hj.1.trans hm.1
      gcongr

/-- **`lowest` with every operation rounded.** `lo₀` and `hi₀` may be off by `r`, and `mid` may round as it likes, if it stays
between its two numbers. In double precision `slack` is about `(S + 4t) / 10¹⁶`, and `w` and `r` are about the last digit of a level. -/
theorem lowest_rounded {u η Ω tiny S M t2 t r : ℝ} {fl : ℝ → EReal} (hfl : Rounds u η Ω fl) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 4) (hη : 0 ≤ η)
    (htiny : 0 < tiny) (hM : 0 < M) (ht : 0 ≤ t) (h2 : |t2 - t ^ 2| ≤ u * t ^ 2) {d : ℕ → ℝ} {n : ℕ} {lo₀ hi₀ w : ℝ} {mid : ℝ → ℝ → ℝ}
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hmid : ∀ a b, a ≤ b → a ≤ mid a b ∧ mid a b ≤ b) (h0 : lo₀ ≤ hi₀)
    (hd : ∀ i < n, lo₀ - r ≤ d i - 2 * t ∧ d i + 2 * t ≤ hi₀ + r)
    (hS : ∀ m, lo₀ ≤ m → m ≤ hi₀ → ∀ i < n, |d i - m| ≤ S) (hΩ : (1 + u) * S + η + M ≤ Ω) (N : ℕ) (i : Fin n)
    (hwidth : ∀ j ≤ (i : ℕ), (bracket (sturmCount fl tiny d t2 n) mid lo₀ hi₀ N j).2
      - (bracket (sturmCount fl tiny d t2 n) mid lo₀ hi₀ N j).1 ≤ w) :
    |energies (sturmCount fl tiny d t2 n) mid lo₀ hi₀ N i - level (chain_symm d (fun _ => -t) n) i|
      ≤ slack u η tiny S M t2 t + r + (i + 1) * w := by
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS lo₀ le_rfl h0 i i.2)
  have ht2 : 0 ≤ t2 := by have := (abs_le.mp h2).1; nlinarith [sq_nonneg t]
  have hδ : 0 ≤ slack u η tiny S M t2 t := by unfold slack; positivity
  refine energies_close (chain_symm d (fun _ => -t) n) hw hmid h0 (fun m h1 h3 => ?_) (fun j => ?_) N i hwidth
  · have := sturmCount_between hfl hu0 hu hη htiny hM ht h2 (hS m h1 h3) hΩ
    exact ⟨(below_mono _ (by linarith)).trans this.1, this.2.trans (below_mono _ (by linarith))⟩
  · have := level_bounds ht hd j
    constructor <;> linarith [this.1, this.2]

end QMKitChecks.Levels
