/-
The search for the lowest levels with a basis that grows by a multiplication each turn: `hubbard.ground`, and `solve2d._lowest` with four vectors at a time on the inverse.
-/
import QMKitChecks.Chain
import QMKitChecks.GridState

/-!
# Lanczos

In exact arithmetic, for any real symmetric matrix:

* `basis_normal`, `basis_seen` : the directions are orthonormal, and on them the matrix is tridiagonal, with `along` on the diagonal and `beside` next to it.
* `stop_rule` : `beside[-1]·|vectors[-1, 0]|` is how far the state is from solving the equation. `energy_near` : so a true level lies as near, and the energy is not below the lowest.
  `state_found` : and the state is near, by the gap to the next level. `energy_falls` : the energy falls from turn to turn.
* `solves_at_end`, `lowest_at_end`, `ground_found` : when a turn leaves nothing or the basis is full, `hubbard.ground` has the ground state of the chain.
* `blocks_normal`, `together_seen`, `stop_rule_blocks` : the same for blocks of four, where `T` has blocks on and beside its diagonal and the rule is `np.linalg.norm(on @ s[-4:])`.
* `energies_of_blocks` : with the rule met to the share `ε = 1e-9`, each energy `shift + 1/w` is within `ε/(1 − ε)` of its height over `shift` of a true level.
  `blocks_never_below` : and the `i`-th on the list is never below the `i`-th true level.

Not here: that a value which stands still early may belong to a higher level than its place on the list says, which the rule can't tell; how fast the values settle; and the rounding,
because of which the directions are taken out twice.
-/


open Finset Matrix QMKitChecks.Levels QMKitChecks.GridError

namespace QMKitChecks.Lanczos

/-! ### A matrix seen on a few directions -/

section seen
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {Q : ι → Fin n → ℝ} {T : Matrix ι ι ℝ}

/-- `np.array(basis).T @ s`: the state with the amplitudes `s` on the basis. -/
def on (Q : ι → Fin n → ℝ) (s : ι → ℝ) : Fin n → ℝ := ∑ i, s i • Q i

/-- The basis is orthonormal. -/
def Normal (Q : ι → Fin n → ℝ) : Prop := ∀ i j, Q i ⬝ᵥ Q j = if i = j then 1 else 0

/-- `T` is what the matrix `A` is on the basis. -/
def Seen (A : Matrix (Fin n) (Fin n) ℝ) (Q : ι → Fin n → ℝ) (T : Matrix ι ι ℝ) : Prop := ∀ i j, Q i ⬝ᵥ A *ᵥ Q j = T i j

omit [DecidableEq ι] in
lemma dot_on (x : Fin n → ℝ) (s : ι → ℝ) : x ⬝ᵥ on Q s = ∑ i, s i * (x ⬝ᵥ Q i) := by
  rw [on, dotProduct_sum]; exact sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]

omit [DecidableEq ι] in
lemma mulVec_on (s : ι → ℝ) : A *ᵥ on Q s = ∑ i, s i • A *ᵥ Q i := by
  rw [on, mulVec_sum]; exact sum_congr rfl fun i _ => by rw [mulVec_smul]

omit [DecidableEq ι] in
lemma dot_mulVec_on (x : Fin n → ℝ) (s : ι → ℝ) : x ⬝ᵥ A *ᵥ on Q s = ∑ i, s i * (x ⬝ᵥ A *ᵥ Q i) := by
  rw [mulVec_on, dotProduct_sum]; exact sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]

/-- The same as a linear map. -/
def onMap (Q : ι → Fin n → ℝ) : (ι → ℝ) →ₗ[ℝ] Fin n → ℝ where
  toFun := on Q
  map_add' s t := by simp [on, add_smul, sum_add_distrib]
  map_smul' c s := by simp only [on, Pi.smul_apply, smul_eq_mul, smul_sum, smul_smul, RingHom.id_apply]

variable (hQ : Normal Q) (hS : Seen A Q T)
include hQ

lemma place_on (s : ι → ℝ) (i : ι) : Q i ⬝ᵥ on Q s = s i := by rw [dot_on]; simp [hQ i]

/-- Lengths stay what they are on the basis. -/
lemma on_dot (s t : ι → ℝ) : on Q s ⬝ᵥ on Q t = s ⬝ᵥ t := by
  rw [dot_on, dotProduct]
  exact sum_congr rfl fun i _ => by rw [dotProduct_comm, place_on hQ]; ring

omit hQ [DecidableEq ι] in
include hS in
lemma on_form (s : ι → ℝ) : on Q s ⬝ᵥ A *ᵥ on Q s = s ⬝ᵥ T *ᵥ s := by
  have h : ∀ i, on Q s ⬝ᵥ A *ᵥ Q i = ∑ j, s j * T j i := fun i => by
    rw [dotProduct_comm, dot_on]; exact sum_congr rfl fun j _ => by rw [dotProduct_comm, hS]
  rw [dot_mulVec_on, sum_congr rfl fun i _ => by rw [h i]]
  simp only [dotProduct, mulVec, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma on_injective : Function.Injective (on Q) := fun s t h => funext fun i => by rw [← place_on hQ s i, h, place_on hQ]

omit hQ in
include hS in
/-- What is left over in the equation stands square on the whole basis. -/
lemma left_square (hQ : Normal Q) {s : ι → ℝ} {θ : ℝ} (hs : T *ᵥ s = θ • s) (i : ι) : Q i ⬝ᵥ (A *ᵥ on Q s - θ • on Q s) = 0 := by
  rw [dotProduct_sub, dotProduct_smul, place_on hQ, dot_mulVec_on]
  have := congrFun hs i
  simp only [mulVec, dotProduct, Pi.smul_apply] at this
  rw [← this, sub_eq_zero]
  exact sum_congr rfl fun j _ => by rw [hS, mul_comm]

omit hQ in
/-- **There is a level as near as the residual is long.** `y` of the length 1 misses the equation for the energy `E` by `r`. Then `E` is within `|r|` of a level. -/
theorem level_near {y r : Fin n → ℝ} {E : ℝ} (hr : A *ᵥ y - E • y = r) (h1 : y ⬝ᵥ y = 1) : ∃ i, |level hA i - E| ≤ √(r ⬝ᵥ r) := by
  by_contra! h
  have e : r ⬝ᵥ r = ∑ i, (level hA i - E) ^ 2 * share hA y i ^ 2 := by
    rw [← sum_share hA r r]
    refine sum_congr rfl fun i _ => ?_
    rw [← hr, share_sub, share_mulVec, share_smul]; ring
  have p : 0 ≤ r ⬝ᵥ r := by rw [e]; positivity
  have h2 : ∑ i, share hA y i ^ 2 = 1 := by rw [← h1, ← sum_share hA y y]; exact sum_congr rfl fun i _ => sq _
  have h3 : ∀ i, r ⬝ᵥ r < (level hA i - E) ^ 2 := fun i => by
    have := pow_lt_pow_left₀ (h i) (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt p, sq_abs] at this
  have h4 : ∑ i, r ⬝ᵥ r * share hA y i ^ 2 < ∑ i, (level hA i - E) ^ 2 * share hA y i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, share hA y i ≠ 0 := by
      by_contra! h0
      simp [h0] at h2
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (h3 i).le (sq_nonneg _)) ⟨i, mem_univ i, mul_lt_mul_of_pos_right (h3 i) (by positivity)⟩
  rw [← mul_sum, h2, mul_one, ← e] at h4
  exact lt_irrefl _ h4

end seen

section few
variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {Q : Fin m → Fin n → ℝ} {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHermitian)
  (hQ : Normal Q) (hS : Seen A Q T)
include hQ

lemma few : m ≤ n := by
  have := LinearMap.finrank_le_finrank_of_injective (f := onMap Q) (on_injective hQ)
  simpa using this

include hS

/-- **Never too low**: the `i`-th level on the basis is no lower than the `i`-th level of the whole matrix. -/
theorem never_below (i : Fin m) (h : (i : ℕ) < n) : level hA ⟨i, h⟩ ≤ level hT i := by
  have b : ∀ μ, below hT μ ≤ below hA μ := fun μ => by
    let c : (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ := (Levels.along hA).comp (onMap Q)
    rw [below_def', below_def']
    refine neg_le_neg (fun i => hA.eigenvalues i - μ) (fun i => hT.eigenvalues i - μ) c (Levels.along hT) (along_injective hT) (by simp) fun x => le_of_eq ?_
    rw [by_levels]
    refine (by_levels hA μ (on Q x)).trans ?_
    rw [on_form hS, on_dot hQ]
  by_contra! h1
  have h2 := (lt_below_iff hT (level hA ⟨i, h⟩) i).2 h1
  have h3 := (lt_below_iff hA (level hA ⟨i, h⟩) ⟨i, h⟩).1 (h2.trans_le (b _))
  exact lt_irrefl _ h3

omit hQ in
/-- **And falling as the basis grows**: with more directions no level on the basis goes up. -/
theorem falls {m' : ℕ} {Q' : Fin m' → Fin n → ℝ} {T' : Matrix (Fin m') (Fin m') ℝ} (hT' : T'.IsHermitian) (hS' : Seen A Q' T') (hm : m ≤ m')
    (hQQ : ∀ i, Q i = Q' (Fin.castLE hm i)) (i : Fin m) : level hT' (Fin.castLE hm i) ≤ level hT i := by
  have g : Normal fun (i : Fin m) (j : Fin m') => if (j : ℕ) = i then (1 : ℝ) else 0 := fun i j => by
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single (Fin.castLE hm j) (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simpa using h))) (by simp)]
    simp [Fin.ext_iff, eq_comm]
  refine never_below hT' hT g (fun i j => ?_) i (i.2.trans_le hm)
  rw [← hS, hQQ, hQQ, hS']
  simp only [dotProduct, mulVec, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single (Fin.castLE hm i) (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simpa using h))) (by simp)]
  rw [ite_eq_left (by simp), sum_eq_single (Fin.castLE hm j) (fun k _ hk => ite_eq_right fun h => hk (Fin.ext (by simpa using h))) (by simp)]
  simp

/-- **A full basis gives the levels themselves**: with as many directions as there are places, nothing is left over in the equation. -/
theorem full_exact (hm : m = n) {s : Fin m → ℝ} {θ : ℝ} (hs : T *ᵥ s = θ • s) : A *ᵥ on Q s = θ • on Q s := by
  subst hm
  obtain ⟨t, ht⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (onMap Q) from on_injective hQ) (A *ᵥ on Q s - θ • on Q s)
  change on Q t = _ at ht
  rw [← sub_eq_zero, ← dotProduct_self_eq_zero]
  conv_lhs => arg 2; rw [← ht]
  rw [dot_on]
  exact sum_eq_zero fun i _ => by rw [dotProduct_comm, left_square hS hQ hs, mul_zero]

end few

/-! ### One vector at a time: `hubbard.ground` -/

section one
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)

/-- `w − basis.T @ (basis @ w)`: what is left of `w` with the first `m` directions taken out. -/
def out (q : ℕ → Fin n → ℝ) (m : ℕ) (w : Fin n → ℝ) : Fin n → ℝ := w - ∑ i ∈ range m, (q i ⬝ᵥ w) • q i

/-- `w` at the end of one turn of the loop: the matrix on the last direction, with all directions so far taken out, twice. -/
def rest (q : ℕ → Fin n → ℝ) (m : ℕ) : Fin n → ℝ := out q (m + 1) (out q (m + 1) (A *ᵥ q m))

/-- `np.linalg.norm`. -/
noncomputable def length (w : Fin n → ℝ) : ℝ := √(w ⬝ᵥ w)

/-- `basis` after `m` turns of the loop. -/
noncomputable def turns : ℕ → ℕ → Fin n → ℝ
  | 0 => fun _ => v
  | m + 1 => fun i => if i = m + 1 then (length (rest A (turns m) m))⁻¹ • rest A (turns m) m else turns m i

/-- The basis, one direction for each turn. -/
noncomputable def basis (i : ℕ) : Fin n → ℝ := turns A v i i

/-- `along`. -/
noncomputable def along (m : ℕ) : ℝ := (A *ᵥ basis A v m) ⬝ᵥ basis A v m

/-- `beside`. -/
noncomputable def beside (m : ℕ) : ℝ := length (rest A (basis A v) m)

variable {A v}

lemma turns_basis {i m : ℕ} (h : i ≤ m) : turns A v m i = basis A v i := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => simp only [turns]; rw [ite_eq_right (by omega), ih]

lemma out_congr {q q' : ℕ → Fin n → ℝ} {m : ℕ} (h : ∀ i < m, q i = q' i) (w : Fin n → ℝ) : out q m w = out q' m w := by
  rw [out, out]; congr 1; exact sum_congr rfl fun i hi => by rw [h i (mem_range.1 hi)]

lemma basis_next (m : ℕ) : basis A v (m + 1) = (beside A v m)⁻¹ • rest A (basis A v) m := by
  have h : rest A (turns A v m) m = rest A (basis A v) m := by
    have e : ∀ i < m + 1, turns A v m i = basis A v i := fun i hi => turns_basis (by omega)
    rw [rest, rest, out_congr e, out_congr e, e m (by omega)]
  rw [basis]; simp only [turns, ite_true]; rw [h, beside]

lemma dot_out {q : ℕ → Fin n → ℝ} {m : ℕ} (hq : ∀ i < m, ∀ j < m, q i ⬝ᵥ q j = if i = j then 1 else 0) (w : Fin n → ℝ) {i : ℕ} (hi : i < m) : q i ⬝ᵥ out q m w = 0 := by
  rw [out, dotProduct_sub, dotProduct_sum, sum_congr rfl fun j hj => by rw [dotProduct_smul, hq i hi j (mem_range.1 hj), smul_eq_mul]]
  simp [hi]

lemma out_twice {q : ℕ → Fin n → ℝ} {m : ℕ} (hq : ∀ i < m, ∀ j < m, q i ⬝ᵥ q j = if i = j then 1 else 0) (w : Fin n → ℝ) : out q m (out q m w) = out q m w := by
  conv_lhs => rw [out]
  rw [sum_eq_zero fun i hi => by rw [dot_out hq w (mem_range.1 hi), zero_smul], sub_zero]

/-- **The directions are orthonormal**, as long as no turn left nothing. -/
theorem basis_normal (hv : v ⬝ᵥ v = 1) {m : ℕ} (h : ∀ k < m, beside A v k ≠ 0) : ∀ i < m + 1, ∀ j < m + 1, basis A v i ⬝ᵥ basis A v j = if i = j then 1 else 0 := by
  induction m with
  | zero =>
    intro i hi j hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simpa [basis, turns] using hv
  | succ m ih =>
    have ih' := ih fun k hk => h k (by omega)
    have h0 : ∀ i < m + 1, basis A v i ⬝ᵥ basis A v (m + 1) = 0 := fun i hi => by
      rw [basis_next, dotProduct_smul, rest, dot_out ih' _ hi, smul_zero]
    have h1 : basis A v (m + 1) ⬝ᵥ basis A v (m + 1) = 1 := by
      have hb := h m (by omega)
      have hs : beside A v m ^ 2 = rest A (basis A v) m ⬝ᵥ rest A (basis A v) m := Real.sq_sqrt (sum_nonneg fun _ _ => mul_self_nonneg _)
      rw [basis_next, dotProduct_smul, smul_dotProduct, ← hs, smul_eq_mul, smul_eq_mul]; field_simp
    intro i hi j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih' i hi j hj
    · rw [h0 i hi, ite_eq_right (by omega)]
    · rw [dotProduct_comm, h0 j hj, ite_eq_right (by omega)]
    · rw [h1, ite_eq_left rfl]

/-- What the matrix makes of a direction: what is left, and the shares on the directions so far. -/
lemma matrix_basis (hv : v ⬝ᵥ v = 1) {m : ℕ} (h : ∀ k < m, beside A v k ≠ 0) :
    A *ᵥ basis A v m = rest A (basis A v) m + ∑ i ∈ range (m + 1), (basis A v i ⬝ᵥ A *ᵥ basis A v m) • basis A v i := by
  rw [rest, out_twice (basis_normal hv h), out, sub_add_cancel]

lemma rest_basis {m : ℕ} (h : beside A v m ≠ 0) : rest A (basis A v) m = beside A v m • basis A v (m + 1) := by
  rw [basis_next, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- **On these directions the matrix is `T`**, with `along` on the diagonal and `beside` next to it, and nothing else. -/
theorem basis_seen (hA : A.IsHermitian) (hv : v ⬝ᵥ v = 1) {m : ℕ} (h : ∀ k < m, beside A v k ≠ 0) :
    Seen A (fun i : Fin (m + 1) => basis A v i) (chain (along A v) (beside A v) (m + 1)) := by
  have hN := basis_normal hv h
  have sym : ∀ x y, x ⬝ᵥ A *ᵥ y = y ⬝ᵥ A *ᵥ x := fun x y => by
    have hT : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have up : ∀ i j, i < j → j < m + 1 → basis A v j ⬝ᵥ A *ᵥ basis A v i = if i + 1 = j then beside A v i else 0 := fun i j hij hj => by
    rw [matrix_basis hv fun k hk => h k (by omega), rest_basis (h i (by omega)), dotProduct_add, dotProduct_smul, hN j hj (i + 1) (by omega), dotProduct_sum]
    rw [sum_eq_zero fun l hl => by rw [dotProduct_smul, hN j hj l (by have := mem_range.1 hl; omega), ite_eq_right (by have := mem_range.1 hl; omega), smul_zero], add_zero]
    by_cases hd : i + 1 = j
    · simp [hd]
    · simp [hd, Ne.symm hd]
  intro i j
  have hi := i.2; have hj := j.2
  simp only [chain]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hij
  · rw [sym, up i j hij hj, ite_eq_right hij.ne, ite_eq_right (show ¬(j : ℕ) + 1 = i by omega), zero_add, add_zero]
  · rw [ite_eq_left hij, ite_eq_right (show ¬(i : ℕ) + 1 = j by omega), ite_eq_right (show ¬(j : ℕ) + 1 = i by omega), add_zero, add_zero, ← hij, along, dotProduct_comm]
  · rw [up j i hij hi, ite_eq_right hij.ne', ite_eq_right (show ¬(i : ℕ) + 1 = j by omega), zero_add, zero_add]

/-- The matrix leads out of the basis from its last direction only. -/
lemma leads_out (hv : v ⬝ᵥ v = 1) {m : ℕ} (h : ∀ k < m, beside A v k ≠ 0) (i : Fin (m + 1)) :
    A *ᵥ basis A v i = (if i = Fin.last m then rest A (basis A v) m else 0) + ∑ j : Fin (m + 1), (basis A v j ⬝ᵥ A *ᵥ basis A v i) • basis A v j := by
  have hN := basis_normal hv h
  rw [Fin.sum_univ_eq_sum_range (fun j => (basis A v j ⬝ᵥ A *ᵥ basis A v i) • basis A v j) (m + 1)]
  by_cases hi : i = Fin.last m
  · subst hi; rw [ite_eq_left rfl]; exact matrix_basis hv h
  · have hi' : (i : ℕ) < m := Fin.val_lt_last hi
    rw [ite_eq_right hi, zero_add]
    have a := matrix_basis (A := A) hv (m := i) fun k hk => h k (by omega)
    have : ∀ j < m + 1, basis A v j ⬝ᵥ A *ᵥ basis A v i = if j < i + 1 then basis A v j ⬝ᵥ A *ᵥ basis A v i else if j = i + 1 then beside A v i else 0 := fun j hj => by
      split_ifs with h1 h2
      · rfl
      all_goals
        conv_lhs => rw [a]
        rw [rest_basis (h i hi'), dotProduct_add, dotProduct_smul, hN j hj (i + 1) (by omega), dotProduct_sum,
          sum_eq_zero fun l hl => by rw [dotProduct_smul, hN j hj l (by have := mem_range.1 hl; omega), ite_eq_right (by have := mem_range.1 hl; omega), smul_zero], add_zero]
        simp [h2]
    rw [sum_congr rfl fun j hj => by rw [this j (mem_range.1 hj)]]
    have b := sum_subset (f := fun j => (if j < (i : ℕ) + 1 then basis A v j ⬝ᵥ A *ᵥ basis A v i else if j = i + 1 then beside A v i else 0) • basis A v j)
      (range_mono (show (i : ℕ) + 2 ≤ m + 1 by omega)) fun j _ hj => by
        rw [mem_range] at hj; rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_smul]
    have c := sum_range_succ (fun j => (if j < (i : ℕ) + 1 then basis A v j ⬝ᵥ A *ᵥ basis A v i else if j = i + 1 then beside A v i else 0) • basis A v j) (i + 1)
    simp only [lt_irrefl, ite_false, ite_true] at c
    rw [← b, c, sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.1 hj)]]
    conv_lhs => rw [a, rest_basis (h i hi'), add_comm]

/-- What is left over in the equation: the last amplitude times what the last turn left. -/
theorem left_over (hA : A.IsHermitian) (hv : v ⬝ᵥ v = 1) {m : ℕ} (h : ∀ k < m, beside A v k ≠ 0) {s : Fin (m + 1) → ℝ} {θ : ℝ}
    (hs : chain (along A v) (beside A v) (m + 1) *ᵥ s = θ • s) :
    A *ᵥ on (fun i : Fin (m + 1) => basis A v i) s - θ • on (fun i : Fin (m + 1) => basis A v i) s = s (Fin.last m) • rest A (basis A v) m := by
  have hS := basis_seen hA hv h
  set Q := fun i : Fin (m + 1) => basis A v i with hQ
  rw [mulVec_on]
  have e2 : ∑ i, s i • A *ᵥ Q i = s (Fin.last m) • rest A (basis A v) m + ∑ i, s i • ∑ j, (Q j ⬝ᵥ A *ᵥ Q i) • Q j := by
    rw [sum_congr rfl fun i _ => by rw [show A *ᵥ Q i = _ from leads_out hv h i, smul_add], sum_add_distrib]
    congr 1
    rw [sum_eq_single (Fin.last m) (fun i _ hi => by rw [ite_eq_right hi, smul_zero]) (by simp), ite_eq_left rfl]
  have e3 : ∑ i, s i • ∑ j, (Q j ⬝ᵥ A *ᵥ Q i) • Q j = θ • on Q s := by
    simp only [smul_sum, on, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_smul]
    congr 1
    have := congrFun hs j
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [hS]; ring
  rw [e2, e3, add_sub_cancel_right]

variable {m : ℕ} {s : Fin (m + 1) → ℝ} {θ : ℝ}

lemma dot_nonneg (w : Fin n → ℝ) : 0 ≤ w ⬝ᵥ w := sum_nonneg fun _ _ => mul_self_nonneg _

lemma length_zero {w : Fin n → ℝ} (h : length w = 0) : w = 0 := by
  rwa [length, Real.sqrt_eq_zero (dot_nonneg w), dotProduct_self_eq_zero] at h

lemma length_smul (c : ℝ) (w : Fin n → ℝ) : length (c • w) = |c| * length w := by
  rw [length, length, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- The basis, as many directions as turns were made. -/
noncomputable def found (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (m : ℕ) (i : Fin (m + 1)) : Fin n → ℝ := basis A v i

lemma found_normal (hv : v ⬝ᵥ v = 1) (h : ∀ k < m, beside A v k ≠ 0) : Normal (found A v m) := fun i j => by
  rw [found, found, basis_normal hv h i i.2 j j.2]; simp only [Fin.ext_iff]

/-- **The stop rule measures the error**: `beside[-1]·|vectors[-1, 0]|` is how far the state is from solving the equation, in the norm. -/
theorem stop_rule (hA : A.IsHermitian) (hv : v ⬝ᵥ v = 1) (h : ∀ k < m, beside A v k ≠ 0) (hs : chain (along A v) (beside A v) (m + 1) *ᵥ s = θ • s) :
    length (A *ᵥ on (found A v m) s - θ • on (found A v m) s) = beside A v m * |s (Fin.last m)| := by
  rw [show A *ᵥ on (found A v m) s - θ • on (found A v m) s = s (Fin.last m) • rest A (basis A v) m from left_over hA hv h hs, length_smul, mul_comm]; rfl

/-- **So a true level lies as near**, and the energy that comes out is never below the lowest one. -/
theorem energy_near (hA : A.IsHermitian) (hv : v ⬝ᵥ v = 1) (h : ∀ k < m, beside A v k ≠ 0) (hs : chain (along A v) (beside A v) (m + 1) *ᵥ s = θ • s) (h1 : s ⬝ᵥ s = 1) :
    (∃ i, |level hA i - θ| ≤ beside A v m * |s (Fin.last m)|) ∧ ∀ (h0 : 0 < n), level hA ⟨0, h0⟩ ≤ θ := by
  have hN := found_normal hv h
  have h2 : on (found A v m) s ⬝ᵥ on (found A v m) s = 1 := by rw [on_dot hN, h1]
  constructor
  · rw [← stop_rule hA hv h hs]; exact level_near hA rfl h2
  · intro h0
    have e := on_form (basis_seen hA hv h) s
    rw [hs, dotProduct_smul, h1, smul_eq_mul, mul_one] at e
    have b := by_levels hA (level hA ⟨0, h0⟩) (on (found A v m) s)
    rw [h2, mul_one, show on (found A v m) s ⬝ᵥ A *ᵥ on (found A v m) s = θ from e] at b
    have : 0 ≤ θ - level hA ⟨0, h0⟩ := by
      rw [← b]
      refine sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
      obtain ⟨j, rfl⟩ := (slot n).surjective i
      rw [eigenvalues_slot]
      exact level_mono hA (Fin.mk_le_of_le_val (Nat.zero_le _))
    linarith

/-- **The state is near too.** If the energy is nearer to the level `i` than `g`, and every other level is `g` or more away, then what the state holds besides the true one
is no more than `beside[-1]·|vectors[-1, 0]| / g`. -/
theorem state_found (hA : A.IsHermitian) (hv : v ⬝ᵥ v = 1) (h : ∀ k < m, beside A v k ≠ 0) (hs : chain (along A v) (beside A v) (m + 1) *ᵥ s = θ • s)
    {g : ℝ} {i : Fin n} (hgap : ∀ j ≠ i, g ≤ |level hA j - θ|) (hi : |level hA i - θ| < g) {x : Fin n → ℝ} (hx : A *ᵥ x = level hA i • x) (h1 : x ⬝ᵥ x = 1) :
    g * length (on (found A v m) s - (x ⬝ᵥ on (found A v m) s) • x) ≤ beside A v m * |s (Fin.last m)| := by
  have hg : 0 < g := (abs_nonneg _).trans_lt hi
  have a := state_near hA (y := on (found A v m) s) rfl hgap hi hx h1
  rw [← stop_rule hA hv h hs, length, length]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, Real.sq_sqrt (dot_nonneg _)]
  exact a

/-- The lowest value on the basis falls, or stays, with every turn. -/
theorem energy_falls (hA : A.IsHermitian) (hv : v ⬝ᵥ v = 1) (h : ∀ k < m + 1, beside A v k ≠ 0) :
    level (chain_symm (along A v) (beside A v) (m + 1 + 1)) 0 ≤ level (chain_symm (along A v) (beside A v) (m + 1)) 0 := by
  have h1 : Seen A (found A v m) (chain (along A v) (beside A v) (m + 1)) := basis_seen hA hv fun k hk => h k (by omega)
  have h2 : Seen A (found A v (m + 1)) (chain (along A v) (beside A v) (m + 1 + 1)) := basis_seen hA hv h
  exact falls (chain_symm _ _ _) h1 (chain_symm _ _ _) h2 (Nat.le_succ _) (fun _ => rfl) 0

/-- A basis as long as the list of states leaves nothing. -/
theorem full_nothing (hv : v ⬝ᵥ v = 1) (h : ∀ k < m, beside A v k ≠ 0) (hm : m + 1 = n) : rest A (basis A v) m = 0 := by
  subst hm
  have hN := found_normal hv h
  obtain ⟨t, ht⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (onMap (found A v m)) from on_injective hN) (rest A (basis A v) m)
  change on (found A v m) t = _ at ht
  rw [← dotProduct_self_eq_zero]
  conv_lhs => arg 2; rw [← ht]
  rw [dot_on]
  exact sum_eq_zero fun i _ => by rw [dotProduct_comm, found, rest, dot_out (basis_normal hv h) _ i.2, mul_zero]

/-- **When a turn leaves nothing, or the basis is full, the state solves the equation.** -/
theorem solves_at_end (hA : A.IsHermitian) (hv : v ⬝ᵥ v = 1) (h : ∀ k < m, beside A v k ≠ 0) (hs : chain (along A v) (beside A v) (m + 1) *ᵥ s = θ • s)
    (he : beside A v m = 0 ∨ m + 1 = n) : A *ᵥ on (found A v m) s = θ • on (found A v m) s := by
  have hr : rest A (basis A v) m = 0 := he.elim length_zero (full_nothing hv h)
  have := left_over hA hv h hs
  rw [hr, smul_zero, sub_eq_zero] at this
  exact this

/-- **And it is the ground state.** If the start has something of the ground state `x` in it, as the even start of `ground` has (`Chain.even_start`), then at the end the lowest
value on the basis is the lowest energy. -/
theorem lowest_at_end (hA : A.IsHermitian) (hv : v ⬝ᵥ v = 1) (h : ∀ k < m, beside A v k ≠ 0) (he : beside A v m = 0 ∨ m + 1 = n)
    (hθ : ∀ t, θ * (t ⬝ᵥ t) ≤ t ⬝ᵥ chain (along A v) (beside A v) (m + 1) *ᵥ t) {x : Fin n → ℝ} {E : ℝ} (hx : A *ᵥ x = E • x) (hE : ∀ y, E * (y ⬝ᵥ y) ≤ y ⬝ᵥ A *ᵥ y)
    (h0 : v ⬝ᵥ x ≠ 0) (hs : chain (along A v) (beside A v) (m + 1) *ᵥ s = θ • s) (h1 : s ⬝ᵥ s = 1) : θ = E := by
  have hr : rest A (basis A v) m = 0 := he.elim length_zero (full_nothing hv h)
  have hN := found_normal hv h
  have hS : Seen A (found A v m) (chain (along A v) (beside A v) (m + 1)) := basis_seen hA hv h
  have hT : Aᵀ = A := by simpa [conjTranspose_eq_transpose_of_trivial] using hA.eq
  -- the shares of the ground state on the basis are a state of `T` with its energy
  set t : Fin (m + 1) → ℝ := fun i => found A v m i ⬝ᵥ x with ht
  have e : chain (along A v) (beside A v) (m + 1) *ᵥ t = E • t := by
    funext i
    have a := leads_out hv h i
    rw [hr, ite_self, zero_add] at a
    have b : (A *ᵥ basis A v i) ⬝ᵥ x = E * t i := by
      have c : ∀ y, (A *ᵥ y) ⬝ᵥ x = y ⬝ᵥ A *ᵥ x := fun y => by rw [dotProduct_mulVec, ← mulVec_transpose, hT]
      rw [c, hx, dotProduct_smul]; rfl
    rw [a, sum_dotProduct] at b
    rw [Pi.smul_apply, smul_eq_mul, ← b, mulVec, dotProduct]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_dotProduct, smul_eq_mul]
    have c : basis A v j ⬝ᵥ A *ᵥ basis A v i = chain (along A v) (beside A v) (m + 1) j i := hS j i
    have d := congrFun (congrFun (chain_symm (along A v) (beside A v) (m + 1)) i) j
    rw [conjTranspose_apply, star_trivial] at d
    rw [c, d]; rfl
  have p : 0 < t ⬝ᵥ t := by
    refine (dot_nonneg t).lt_of_ne' fun h2 => h0 ?_
    have := congrFun (dotProduct_self_eq_zero.1 h2) 0
    simpa [ht, found, basis, turns] using this
  have l1 := hθ t
  rw [e, dotProduct_smul, smul_eq_mul] at l1
  have l2 := hE (on (found A v m) s)
  rw [on_form hS, hs, dotProduct_smul, on_dot hN, h1, smul_eq_mul, mul_one, mul_one] at l2
  exact le_antisymm (le_of_mul_le_mul_right l1 p) l2

end one

/-! ### Four vectors at a time, on the inverse: `_lowest` in `solve2d.py` -/

section four
variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}

/-- `W − basis @ (basis.T @ W)`, one column of it: all directions of the first `m` blocks taken out. -/
def outOf (V : ℕ → Fin 4 → Fin n → ℝ) (m : ℕ) (w : Fin n → ℝ) : Fin n → ℝ := w - ∑ k ∈ range m, ∑ c, (V k c ⬝ᵥ w) • V k c

/-- One column of `W` after the turn `k`: the inverse on a direction of the last block, with all blocks so far taken out, twice. -/
def rests (S : Matrix (Fin n) (Fin n) ℝ) (V : ℕ → Fin 4 → Fin n → ℝ) (k : ℕ) (c : Fin 4) : Fin n → ℝ := outOf V (k + 1) (outOf V (k + 1) (S *ᵥ V k c))

/-- What `b + 1` turns of the loop give. `V` are the blocks and `over` the triangles that `np.linalg.qr` gives: `rests = V (k + 1)·over k`, with orthonormal columns in
`V (k + 1)`. A triangle with a 0 on its diagonal would mean that a block brought fewer than four new directions; then the code's basis need not be orthonormal, and `full` leaves
this out. -/
structure Turns (S : Matrix (Fin n) (Fin n) ℝ) (V : ℕ → Fin 4 → Fin n → ℝ) (over : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (b : ℕ) : Prop where
  start : ∀ c d, V 0 c ⬝ᵥ V 0 d = if c = d then 1 else 0
  parts : ∀ k ≤ b, ∀ c, rests S V k c = ∑ r, over k r c • V (k + 1) r
  normal : ∀ k ≤ b, ∀ c d, V (k + 1) c ⬝ᵥ V (k + 1) d = if c = d then 1 else 0
  full : ∀ k < b, IsUnit (over k)

/-- `middle[k]`: a block against the inverse on itself. -/
def middle (S : Matrix (Fin n) (Fin n) ℝ) (V : ℕ → Fin 4 → Fin n → ℝ) (k : ℕ) (c d : Fin 4) : ℝ := V k c ⬝ᵥ S *ᵥ V k d

/-- `T`, the inverse on the basis: the mean of `middle` and its mirror image on the diagonal, `below` and its mirror image beside it. -/
noncomputable def blocks (S : Matrix (Fin n) (Fin n) ℝ) (V : ℕ → Fin 4 → Fin n → ℝ) (over : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (b : ℕ) (p q : Fin (b + 1) × Fin 4) : ℝ :=
  (if (p.1 : ℕ) = q.1 then (middle S V p.1 p.2 q.2 + middle S V p.1 q.2 p.2) / 2 else 0)
    + (if (q.1 : ℕ) + 1 = p.1 then over q.1 p.2 q.2 else 0) + if (p.1 : ℕ) + 1 = q.1 then over p.1 q.2 p.2 else 0

variable {V : ℕ → Fin 4 → Fin n → ℝ} {over : ℕ → Matrix (Fin 4) (Fin 4) ℝ} {b : ℕ}

lemma dot_outOf {m : ℕ} (hq : ∀ k < m, ∀ l < m, ∀ c d, V k c ⬝ᵥ V l d = if k = l ∧ c = d then 1 else 0) (w : Fin n → ℝ) {k : ℕ} (hk : k < m) (c : Fin 4) :
    V k c ⬝ᵥ outOf V m w = 0 := by
  rw [outOf, dotProduct_sub, dotProduct_sum, sum_eq_single k (fun l hl hlk => ?_) (fun h => absurd (mem_range.2 hk) h), dotProduct_sum,
    sum_eq_single c (fun d _ hd => ?_) (by simp)]
  · rw [dotProduct_smul, hq k hk k hk, ite_eq_left ⟨rfl, rfl⟩, smul_eq_mul, mul_one, sub_self]
  · rw [dotProduct_smul, hq k hk k hk, ite_eq_right (fun h => hd h.2.symm), smul_zero]
  · rw [dotProduct_sum]
    exact sum_eq_zero fun d _ => by rw [dotProduct_smul, hq k hk l (mem_range.1 hl), ite_eq_right (fun h => hlk h.1.symm), smul_zero]

lemma outOf_twice {m : ℕ} (hq : ∀ k < m, ∀ l < m, ∀ c d, V k c ⬝ᵥ V l d = if k = l ∧ c = d then 1 else 0) (w : Fin n → ℝ) : outOf V m (outOf V m w) = outOf V m w := by
  conv_lhs => rw [outOf]
  rw [sum_eq_zero fun k hk => sum_eq_zero fun c _ => by rw [dot_outOf hq w (mem_range.1 hk), zero_smul], sub_zero]

/-- **The directions of all blocks are orthonormal.** -/
theorem blocks_normal (h : Turns S V over b) {m : ℕ} (hm : m ≤ b) : ∀ k < m + 1, ∀ l < m + 1, ∀ c d, V k c ⬝ᵥ V l d = if k = l ∧ c = d then 1 else 0 := by
  induction m with
  | zero =>
    intro k hk l hl c d
    obtain rfl : k = 0 := by omega
    obtain rfl : l = 0 := by omega
    simp [h.start]
  | succ m ih =>
    have ih' := ih (by omega)
    -- each direction of the new block is a mixture of what was left, and that stands square on the rest
    have h0 : ∀ k < m + 1, ∀ c d, V k c ⬝ᵥ V (m + 1) d = 0 := fun k hk c d => by
      have a : ∀ e, ∑ r, over m r e * (V k c ⬝ᵥ V (m + 1) r) = 0 := fun e => by
        have := dot_outOf ih' (outOf V (m + 1) (S *ᵥ V m e)) hk c
        rw [show outOf V (m + 1) (outOf V (m + 1) (S *ᵥ V m e)) = _ from h.parts m (by omega) e, dotProduct_sum] at this
        simpa [dotProduct_smul] using this
      have a' : (fun r => V k c ⬝ᵥ V (m + 1) r) ᵥ* over m = 0 := funext fun e => by simp only [vecMul, dotProduct, Pi.zero_apply]; rw [← a e]; exact sum_congr rfl fun r _ => mul_comm _ _
      have u := h.full m (by omega)
      have := vecMul_injective_of_isUnit u (a'.trans (zero_vecMul _).symm)
      exact congrFun this d
    intro k hk l hl c d
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · exact ih' k hk l hl c d
    · rw [h0 k hk, ite_eq_right (fun hh => by omega)]
    · rw [dotProduct_comm, h0 l hl, ite_eq_right (fun hh => by omega)]
    · rw [h.normal m (by omega)]; simp

lemma matrix_block (h : Turns S V over b) {k : ℕ} (hk : k ≤ b) (c : Fin 4) :
    S *ᵥ V k c = ∑ r, over k r c • V (k + 1) r + ∑ l ∈ range (k + 1), ∑ d, (V l d ⬝ᵥ S *ᵥ V k c) • V l d := by
  rw [← h.parts k hk, rests, outOf_twice (blocks_normal h hk), outOf, sub_add_cancel]

/-- The basis of all blocks. -/
def together (V : ℕ → Fin 4 → Fin n → ℝ) (b : ℕ) (p : Fin (b + 1) × Fin 4) : Fin n → ℝ := V p.1 p.2

lemma together_normal (h : Turns S V over b) : Normal (together V b) := fun p q => by
  rw [together, together, blocks_normal h le_rfl p.1 p.1.2 q.1 q.1.2]
  simp only [Prod.ext_iff, Fin.ext_iff]

/-- **On the basis the inverse is `T`**: blocks on the diagonal and beside it, and nothing else. -/
theorem together_seen (hS : S.IsHermitian) (h : Turns S V over b) : Seen S (together V b) (blocks S V over b) := by
  have hN := blocks_normal h le_rfl
  have hT : Sᵀ = S := by simpa [conjTranspose_eq_transpose_of_trivial] using hS.eq
  have sym : ∀ x y, x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := fun x y => by rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]
  have up : ∀ k l, k < l → l < b + 1 → ∀ c d, V l d ⬝ᵥ S *ᵥ V k c = if k + 1 = l then over k d c else 0 := fun k l hkl hl c d => by
    rw [matrix_block h (by omega), dotProduct_add, dotProduct_sum, dotProduct_sum]
    rw [sum_eq_zero (s := range (k + 1)) fun j hj => by
      have := mem_range.1 hj
      rw [dotProduct_sum]
      exact sum_eq_zero fun e _ => by rw [dotProduct_smul, hN l hl j (by omega), ite_eq_right (fun hh => by omega), smul_zero], add_zero]
    by_cases hd : k + 1 = l
    · subst hd
      rw [ite_eq_left rfl, sum_eq_single d (fun e _ he => by rw [dotProduct_smul, hN _ hl _ hl, ite_eq_right (fun hh => he hh.2.symm), smul_zero]) (by simp),
        dotProduct_smul, hN _ hl _ hl, ite_eq_left ⟨rfl, rfl⟩, smul_eq_mul, mul_one]
    · rw [ite_eq_right hd]
      exact sum_eq_zero fun e _ => by rw [dotProduct_smul, hN l hl (k + 1) (by omega), ite_eq_right (fun hh => hd hh.1.symm), smul_zero]
  rintro ⟨k, c⟩ ⟨l, d⟩
  have hk := k.2; have hl := l.2
  simp only [together, blocks]
  rcases lt_trichotomy (k : ℕ) (l : ℕ) with hkl | hkl | hkl
  · rw [sym, up k l hkl hl, ite_eq_right hkl.ne, ite_eq_right (show ¬(l : ℕ) + 1 = k by omega), zero_add, zero_add]
  · rw [ite_eq_left hkl, ite_eq_right (show ¬(k : ℕ) + 1 = l by omega), ite_eq_right (show ¬(l : ℕ) + 1 = k by omega), add_zero, add_zero, ← hkl, middle, middle, sym (V k d)]
    ring
  · rw [up l k hkl hk, ite_eq_right hkl.ne', ite_eq_right (show ¬(k : ℕ) + 1 = l by omega), zero_add, add_zero]

/-- **The stop rule of the blocks**: `np.linalg.norm(on @ s[-4:])` is how far the state is from solving the equation of the inverse. -/
theorem stop_rule_blocks (hS : S.IsHermitian) (h : Turns S V over b) {s : Fin (b + 1) × Fin 4 → ℝ} {w : ℝ}
    (hs : (Matrix.of (blocks S V over b)) *ᵥ s = w • s) :
    length (S *ᵥ on (together V b) s - w • on (together V b) s) = √(∑ r, (∑ c, over b r c * s (Fin.last b, c)) ^ 2) := by
  have hN := together_normal h
  have hs' : Seen S (together V b) (Matrix.of (blocks S V over b)) := together_seen hS h
  have hB := blocks_normal h le_rfl
  -- the residual is what the last block hands on, since the rest is square on the basis
  set y := on (together V b) s with hy
  set z : Fin n → ℝ := ∑ r, (∑ c, over b r c * s (Fin.last b, c)) • V (b + 1) r with hz
  have inside : ∀ p, ∃ t : Fin (b + 1) × Fin 4 → ℝ, S *ᵥ together V b p = (if p.1 = Fin.last b then ∑ r, over b r p.2 • V (b + 1) r else 0) + on (together V b) t := by
    rintro ⟨k, c⟩
    have low : ∀ m ≤ b, ∀ f : ℕ → Fin 4 → ℝ, ∃ t : Fin (b + 1) × Fin 4 → ℝ, ∑ l ∈ range (m + 1), ∑ d, f l d • V l d = on (together V b) t := fun m hm f =>
      ⟨fun p => if (p.1 : ℕ) < m + 1 then f p.1 p.2 else 0, by
        rw [on, Fintype.sum_prod_type]
        simp only [together]
        rw [Fin.sum_univ_eq_sum_range (fun l => ∑ d, (if l < m + 1 then f l d else 0) • V l d) (b + 1)]
        rw [← sum_subset (range_mono (show m + 1 ≤ b + 1 by omega)) fun l _ hl => sum_eq_zero fun d _ => by rw [mem_range] at hl; rw [ite_eq_right hl, zero_smul]]
        exact sum_congr rfl fun l hl => sum_congr rfl fun d _ => by rw [ite_eq_left (mem_range.1 hl)]⟩
    have m := matrix_block h (k := k) (by omega) c
    by_cases hk : k = Fin.last b
    · subst hk
      obtain ⟨t, ht⟩ := low b le_rfl fun l d => V l d ⬝ᵥ S *ᵥ V b c
      exact ⟨t, by rw [ite_eq_left rfl, ← ht]; exact m⟩
    · have hk' : (k : ℕ) < b := Fin.val_lt_last hk
      obtain ⟨t, ht⟩ := low (k + 1) hk' fun l d => if l = k + 1 then over k d c else V l d ⬝ᵥ S *ᵥ V k c
      refine ⟨t, ?_⟩
      rw [ite_eq_right hk, zero_add, ← ht, sum_range_succ, show S *ᵥ together V b (k, c) = _ from m, add_comm]
      congr 1
      · exact sum_congr rfl fun l hl => sum_congr rfl fun d _ => by rw [ite_eq_right (by have := mem_range.1 hl; omega)]
      · exact sum_congr rfl fun d _ => by rw [ite_eq_left rfl]
  choose t ht using inside
  have e1 : S *ᵥ y - w • y = z + on (together V b) (∑ p, s p • t p - w • s) := by
    have a : ∑ p, s p • S *ᵥ together V b p = z + ∑ p, s p • on (together V b) (t p) := by
      rw [sum_congr rfl fun p _ => by rw [ht p, smul_add], sum_add_distrib]
      congr 1
      rw [Fintype.sum_prod_type, sum_eq_single (Fin.last b) (fun k _ hk => sum_eq_zero fun c _ => by rw [ite_eq_right hk, smul_zero]) (by simp), hz]
      simp only [ite_true, smul_sum, sum_smul, smul_smul]
      rw [sum_comm]; exact sum_congr rfl fun r _ => sum_congr rfl fun c _ => by rw [mul_comm]
    have l : on (together V b) (∑ p, s p • t p - w • s) = ∑ p, s p • on (together V b) (t p) - w • y := by
      change onMap _ _ = _
      rw [map_sub, map_sum, map_smul]; congr 1
      exact sum_congr rfl fun p _ => by rw [map_smul]; rfl
    rw [hy, mulVec_on, a, l]; abel
  have out : ∀ p, together V b p ⬝ᵥ z = 0 := by
    rintro ⟨k, c⟩
    have a : ∀ e, V k c ⬝ᵥ rests S V b e = 0 := fun e => dot_outOf hB _ k.2 c
    have e2 : z = ∑ e, s (Fin.last b, e) • rests S V b e := by
      rw [hz]; simp only [h.parts b le_rfl, smul_sum, sum_smul, smul_smul]
      rw [sum_comm]; exact sum_congr rfl fun r _ => sum_congr rfl fun c _ => by rw [mul_comm]
    rw [e2, dotProduct_sum]; exact sum_eq_zero fun e _ => by rw [dotProduct_smul, show together V b (k, c) = V k c from rfl, a, smul_zero]
  have e3 : ∑ p, s p • t p - w • s = 0 := funext fun p => by
    have a := left_square hs' hN hs p
    rwa [← hy, e1, dotProduct_add, out, zero_add, place_on hN] at a
  have e4 := on_dot (Q := V (b + 1)) (h.normal b le_rfl) (fun r => ∑ c, over b r c * s (Fin.last b, c)) fun r => ∑ c, over b r c * s (Fin.last b, c)
  rw [e1, e3, show on (together V b) 0 = 0 by simp [on], add_zero, length, show z ⬝ᵥ z = _ from e4, dotProduct]
  simp only [sq]

/-! ### From the inverse back to the energies -/

variable {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {shift : ℝ}

/-- What `_Inverse` gives (`Shapes.lean`): `S x` solves the equation with the matrix less `shift`. -/
def Inverts (A S : Matrix (Fin n) (Fin n) ℝ) (shift : ℝ) : Prop := ∀ x, A *ᵥ (S *ᵥ x) - shift • (S *ᵥ x) = x

/-- An energy that has a state is one of the levels. -/
lemma is_level {z : Fin n → ℝ} {E : ℝ} (hz : A *ᵥ z = E • z) (h0 : z ≠ 0) : ∃ i, level hA i = E := by
  by_contra! h
  refine h0 (dotProduct_self_eq_zero.1 ?_)
  rw [← sum_share hA]
  refine sum_eq_zero fun i _ => ?_
  have := congrArg (fun v => share hA v i) hz
  simp only [share_mulVec, share_smul] at this
  have h1 : share hA z i = 0 := by
    by_contra h2
    exact h i (mul_right_cancel₀ h2 this)
  rw [h1, zero_mul]

/-- **How near the energies are**: with the stop rule met to a share `ε` of the value `w` on the basis (`1e-9` in the code), `shift + 1/w` is within the share `ε/(1 − ε)` of its height
over `shift` of a true level. -/
theorem energy_from_inverse (hS : S.IsHermitian) (hi : Inverts A S shift) {y : Fin n → ℝ} {w ε : ℝ} (hw : 0 < w) (h1 : y ⬝ᵥ y = 1) (hε : ε < 1)
    (hr : length (S *ᵥ y - w • y) ≤ ε * w) : ∃ i, |level hA i - (shift + 1 / w)| ≤ ε / (1 - ε) * (1 / w) := by
  obtain ⟨j, hj⟩ := level_near hS (y := y) (E := w) rfl h1
  have hj := hj.trans hr
  obtain ⟨z, hz, hz1⟩ := exists_unit hS j
  set σ := level hS j with hσ
  have a : (1 - ε) * w ≤ σ := by have := (abs_le.1 hj).1; linarith
  have b : 0 < (1 - ε) * w := mul_pos (by linarith) hw
  have c : 0 < σ := b.trans_le a
  have hA' : A *ᵥ z = (shift + 1 / σ) • z := by
    have := hi z
    rw [hz, mulVec_smul, smul_smul] at this
    have e : A *ᵥ z = (1 / σ) • (σ • A *ᵥ z) := by rw [smul_smul, one_div_mul_cancel c.ne', one_smul]
    rw [e, ← sub_add_cancel (σ • A *ᵥ z) ((shift * σ) • z), this, smul_add, smul_smul, add_smul, add_comm]
    congr 2; field_simp
  obtain ⟨i, h⟩ := is_level hA hA' fun h0 => by rw [h0] at hz1; simp at hz1
  refine ⟨i, ?_⟩
  have e : shift + 1 / σ - (shift + 1 / w) = (w - σ) / (σ * w) := by field_simp; ring
  rw [h, e, abs_div, abs_of_pos (mul_pos c hw), abs_sub_comm, div_le_iff₀ (mul_pos c hw)]
  have d : 0 < 1 - ε := by linarith
  have e0 : 0 ≤ ε := by
    have := (abs_nonneg _).trans hj
    exact nonneg_of_mul_nonneg_left this hw
  calc |σ - w| ≤ ε * w := hj
    _ = ε / (1 - ε) * ((1 - ε) * w) := by field_simp
    _ ≤ ε / (1 - ε) * σ := mul_le_mul_of_nonneg_left a (div_nonneg e0 d.le)
    _ = ε / (1 - ε) * (1 / w) * (σ * w) := by field_simp

/-- **No energy on the list is too low.** `w i` are the values on the basis, the largest first, as `level` counts those of `−T`. The `i`-th energy `shift + 1/w i` of the list is no
lower than the `i`-th true level, so none that should be there is shifted out by a lower one that is not real. -/
theorem list_never_below {m : ℕ} {Q : Fin m → Fin n → ℝ} {T : Matrix (Fin m) (Fin m) ℝ} (hT : (-T).IsHermitian) (hS : (-S).IsHermitian) (hQ : Normal Q) (hs : Seen S Q T)
    (hi : Inverts A S shift) (i : Fin m) (h : (i : ℕ) < n) {w : ℝ} (hw : 0 < w) (hwi : level hT i = -w) : level hA ⟨i, h⟩ ≤ shift + 1 / w := by
  have hs' : Seen (-S) Q (-T) := fun i j => by rw [neg_mulVec, dotProduct_neg, hs]; rfl
  have h1 := never_below hS hT hQ hs' i h
  by_contra! h2
  set ν := level hA ⟨i, h⟩ - shift with hν
  have hν0 : 1 / w < ν := by linarith
  have hν1 : 0 < ν := (by positivity : (0 : ℝ) < 1 / w).trans hν0
  have h3 : level hS ⟨i, h⟩ < -(1 / ν) := by
    have : 1 / ν < w := by rw [div_lt_iff₀ hν1]; rw [div_lt_iff₀ hw] at hν0; linarith
    rw [hwi] at h1; linarith
  have h4 := (lt_below_iff hS _ ⟨i, h⟩).2 h3
  -- as many values of the inverse above `1/ν` as levels below `shift + ν`, or fewer
  have h5 : below hS (-(1 / ν)) ≤ below hA (shift + ν) := by
    have sub : ({j | hS.eigenvalues j < -(1 / ν)} : Finset (Fin n)) ⊆ ({j | -hS.eigenvalues j * (1 + ν * hS.eigenvalues j) < 0} : Finset (Fin n)) := fun j hj => by
      rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, ?_⟩
      have p : 0 < 1 / ν := by positivity
      have q : ν * hS.eigenvalues j < -1 := by
        have := mul_lt_mul_of_pos_left hj.2 hν1
        rwa [mul_neg, mul_one_div_cancel hν1.ne'] at this
      exact mul_neg_of_pos_of_neg (by linarith [hj.2]) (by linarith)
    rw [below_def' hA]
    refine (card_le_card sub).trans (neg_le_neg (fun j => hA.eigenvalues j - (shift + ν)) (fun j => -hS.eigenvalues j * (1 + ν * hS.eigenvalues j))
      ((Levels.along hA).comp S.mulVecLin) (Levels.along hS) (along_injective hS) (by simp) fun x => le_of_eq ?_)
    refine (by_levels hA (shift + ν) (S *ᵥ x)).trans ?_
    have a1 : A *ᵥ (S *ᵥ x) = x + shift • (S *ᵥ x) := sub_eq_iff_eq_add.1 (hi x)
    have a2 : ∀ j, Levels.along hS ((-S) *ᵥ x) j = hS.eigenvalues j * Levels.along hS x j := fun j => by
      have := share_mulVec hS x ((slot n).symm j)
      simpa [share, ← eigenvalues_slot] using this
    have a3 : ∑ j, -hS.eigenvalues j * (1 + ν * hS.eigenvalues j) * Levels.along hS x j ^ 2
        = -(x ⬝ᵥ (-S) *ᵥ x) - ν * (((-S) *ᵥ x) ⬝ᵥ (-S) *ᵥ x) := by
      rw [← sum_along hS x, ← sum_along hS ((-S) *ᵥ x), ← sum_neg_distrib, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [a2]; ring
    rw [a3, a1]
    simp only [neg_mulVec, dotProduct_neg, neg_dotProduct, neg_neg, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (S *ᵥ x) x]; ring
  have h6 := (lt_below_iff hA _ ⟨i, h⟩).1 (h4.trans_le h5)
  rw [hν, add_sub_cancel] at h6
  exact lt_irrefl _ h6

/-- **What `_lowest` returns**, once `np.linalg.norm(on @ s[-4:]) < ε·w`: every energy is within a share `ε/(1 − ε)` of its height over `shift` of a true level. -/
theorem energies_of_blocks (hS : S.IsHermitian) (hi : Inverts A S shift) (h : Turns S V over b) {s : Fin (b + 1) × Fin 4 → ℝ} {w ε : ℝ} (hw : 0 < w) (hε : ε < 1)
    (hs : (Matrix.of (blocks S V over b)) *ᵥ s = w • s) (h1 : s ⬝ᵥ s = 1) (stop : √(∑ r, (∑ c, over b r c * s (Fin.last b, c)) ^ 2) ≤ ε * w) :
    ∃ i, |level hA i - (shift + 1 / w)| ≤ ε / (1 - ε) * (1 / w) :=
  energy_from_inverse hA hS hi hw (by rw [on_dot (together_normal h), h1]) hε (by rw [stop_rule_blocks hS h hs]; exact stop)

/-- And none of them is too low, with the directions of the blocks counted one after the other as the code does (`4k + c` for the direction `c` of the block `k`). -/
theorem blocks_never_below (hS : S.IsHermitian) (hi : Inverts A S shift) (h : Turns S V over b)
    (hT : (-(Matrix.of (blocks S V over b)).submatrix (finProdFinEquiv (m := b + 1) (n := 4)).symm (finProdFinEquiv (m := b + 1) (n := 4)).symm).IsHermitian)
    (i : Fin ((b + 1) * 4)) (hin : (i : ℕ) < n) {w : ℝ} (hw : 0 < w) (hwi : level hT i = -w) : level hA ⟨i, hin⟩ ≤ shift + 1 / w := by
  have hN := together_normal h
  have hs := together_seen hS h
  refine list_never_below hA (Q := fun j => together V b (finProdFinEquiv.symm j)) hT hS.neg (fun j k => ?_) (fun j k => hs _ _) hi i hin hw hwi
  rw [hN]; simp only [EmbeddingLike.apply_eq_iff_eq]

end four

/-! ### The chain of `hubbard.py` -/

section hubbard
variable {s atoms : ℕ}

lemma lowest_level {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (h0 : 0 < n) (y : Fin n → ℝ) : level hA ⟨0, h0⟩ * (y ⬝ᵥ y) ≤ y ⬝ᵥ A *ᵥ y := by
  have b := by_levels hA (level hA ⟨0, h0⟩) y
  have : 0 ≤ y ⬝ᵥ A *ᵥ y - level hA ⟨0, h0⟩ * (y ⬝ᵥ y) := by
    rw [← b]
    refine sum_nonneg fun i _ => mul_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
    obtain ⟨j, rfl⟩ := (slot n).surjective i
    rw [eigenvalues_slot]
    exact level_mono hA (Fin.mk_le_of_le_val (Nat.zero_le _))
  linarith

/-- The matrix that `_act` multiplies by. -/
noncomputable def bosonMatrix (s atoms : ℕ) (J U : ℝ) (ring : Bool) : Matrix (Fin (Chain.size s atoms)) (Fin (Chain.size s atoms)) ℝ := Matrix.of (Chain.matrix J U ring)

lemma bosonMatrix_symmetric (J U : ℝ) (ring : Bool) : (bosonMatrix s atoms J U ring).IsHermitian := by
  ext k l; rw [conjTranspose_apply, star_trivial]; exact Chain.matrix_symmetric J U ring l k

/-- The even sum of all states, from which `ground` starts. -/
noncomputable def even (s atoms : ℕ) (_ : Fin (Chain.size s atoms)) : ℝ := 1 / √(Chain.size s atoms : ℝ)

lemma even_unit (h : 0 < Chain.size s atoms) : even s atoms ⬝ᵥ even s atoms = 1 := by
  have h' : (0 : ℝ) < Chain.size s atoms := Nat.cast_pos.2 h
  simp only [even, dotProduct, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_mul_div_comm, Real.mul_self_sqrt h'.le]; field_simp

/-- **`ground` finds the ground state** (exact arithmetic, `J > 0`): when a turn leaves nothing or the basis is full, the lowest value `θ` on the basis is the lowest energy of the chain,
no state has less, and the state that goes with it solves the equation and has one sign everywhere. Stopped earlier, it is as near as `energy_near` and `state_found` say. -/
theorem ground_found {J U : ℝ} (hJ : 0 < J) (ring : Bool) {m : ℕ} (h : ∀ k < m, beside (bosonMatrix s atoms J U ring) (even s atoms) k ≠ 0)
    (he : beside (bosonMatrix s atoms J U ring) (even s atoms) m = 0 ∨ m + 1 = Chain.size s atoms) (h0 : 0 < Chain.size s atoms) {t : Fin (m + 1) → ℝ} {θ : ℝ}
    (hθ : ∀ t, θ * (t ⬝ᵥ t) ≤ t ⬝ᵥ chain (along (bosonMatrix s atoms J U ring) (even s atoms)) (beside (bosonMatrix s atoms J U ring) (even s atoms)) (m + 1) *ᵥ t)
    (hs : chain (along (bosonMatrix s atoms J U ring) (even s atoms)) (beside (bosonMatrix s atoms J U ring) (even s atoms)) (m + 1) *ᵥ t = θ • t) (h1 : t ⬝ᵥ t = 1) :
    (∀ y, θ * (y ⬝ᵥ y) ≤ y ⬝ᵥ bosonMatrix s atoms J U ring *ᵥ y) ∧
      bosonMatrix s atoms J U ring *ᵥ on (found (bosonMatrix s atoms J U ring) (even s atoms) m) t = θ • on (found (bosonMatrix s atoms J U ring) (even s atoms) m) t ∧
      ((∀ k, 0 < on (found (bosonMatrix s atoms J U ring) (even s atoms) m) t k) ∨ ∀ k, on (found (bosonMatrix s atoms J U ring) (even s atoms) m) t k < 0) := by
  set A := bosonMatrix s atoms J U ring with hAd
  have hA : A.IsHermitian := bosonMatrix_symmetric J U ring
  have hv := even_unit h0
  obtain ⟨x, hx, hx1⟩ := exists_unit hA ⟨0, h0⟩
  have low := lowest_level hA h0
  have hL : Chain.Lowest (Chain.matrix (s := s) (atoms := atoms) J U ring) (level hA ⟨0, h0⟩) := fun y => by
    have a := low y
    have e1 : y ⬝ᵥ y = ∑ k, y k ^ 2 := by simp only [dotProduct, sq]
    have e2 : y ⬝ᵥ A *ᵥ y = Chain.energy (Chain.matrix J U ring) y := by
      simp only [dotProduct, mulVec, mul_sum, Chain.energy]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => (mul_assoc _ _ _).symm
    rwa [e1, e2] at a
  have hsol : ∀ {y : Fin (Chain.size s atoms) → ℝ} {E : ℝ}, A *ᵥ y = E • y → Chain.Solves (Chain.matrix J U ring) E y := fun {y E} hy k => congrFun hy k
  have x0 : x ≠ 0 := fun h => by rw [h] at hx1; simp at hx1
  have start := (Chain.even_start hJ U ring hL (hsol hx) x0).2.2
  have hvx : even s atoms ⬝ᵥ x ≠ 0 := by
    have : even s atoms ⬝ᵥ x = 1 / √(Chain.size s atoms : ℝ) * ∑ k, x k := by simp only [dotProduct, even, mul_sum]
    rw [this]
    exact mul_ne_zero (by have : (0 : ℝ) < Chain.size s atoms := Nat.cast_pos.2 h0
                          positivity) start
  have hE : θ = level hA ⟨0, h0⟩ := lowest_at_end hA hv h he hθ hx low hvx hs h1
  have sol := solves_at_end hA hv h hs he
  refine ⟨by rw [hE]; exact low, sol, ?_⟩
  have y0 : on (found A (even s atoms) m) t ≠ 0 := fun h2 => by
    have := on_dot (found_normal hv h) t t
    rw [h2, h1] at this; simp at this
  exact (Chain.even_start hJ U ring hL (hE ▸ hsol sol) y0).1

end hubbard

end QMKitChecks.Lanczos
