/-
Density matrices and one part of a state: `python/qmkit/density.py` and the same in `js/qmkit.js`.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Range
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# One part of a system

A system has parts with `dims` states each, and its own states are numbered as NumPy and `js/qmkit.js` do it: the last part's number goes fastest. The kept
parts and the others each get a list of places, and the state with the number `i` of the kept and `o` of the others stands at the sum of both.

* `covers` : these sums go through every state of the whole exactly once, for any number of parts, any of them kept, in any order.
* `reduce_eq`, `trace_kept`, `norm_kept` : `reduce` is `partial_trace` of `pure`, and the trace stays what it was.
* `stays_state` : `partial_trace` of a density matrix has no negative chance in it either.
* `purity_le`, `purity_ge`, `purity_pure` : `purity` is between `1/n` and 1, and 1 for a state. `entropy_nonneg`, `entropy_le` : `entropy` is between 0 and
  `log n`.
* `concurrence_eq` : for two qubits in a pure state `concurrence² = 2(1 − purity of one part)`, whichever part is asked.
-/

namespace QMKitChecks.Density

open Matrix Finset
open scoped ComplexConjugate ComplexOrder

/-! ### Where the states stand -/

/-- How far apart two states of the part `k` stand that are next to each other: the product of the sizes after it. -/
def step (dims : List ℕ) (k : ℕ) : ℕ := (dims.drop (k + 1)).prod

/-- `places` in `split` of `js/qmkit.js`: all sums of a number of each part times its step, the first part slowest. In Python `reshape` and `transpose` give the
same order. -/
def places (dims : List ℕ) : List ℕ → List ℕ
  | [] => [0]
  | k :: ks => (List.range (dims.getD k 1)).flatMap fun i => (places dims ks).map (i * step dims k + ·)

/-- The parts that are not kept, in their own order. -/
def others (dims keep : List ℕ) : List ℕ := (List.range dims.length).filter fun k => k ∉ keep

section
variable {A : Type*} [AddCommMonoid A]

theorem flat_sum (n : ℕ) (g : ℕ → List A) : ((List.range n).flatMap g).sum = ∑ i ∈ range n, (g i).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.sum_append, ih, sum_range_succ]; simp

theorem places_cons (dims : List ℕ) (k : ℕ) (ks : List ℕ) (f : ℕ → A) :
    ((places dims (k :: ks)).map f).sum = ∑ i ∈ range (dims.getD k 1), ((places dims ks).map fun p => f (i * step dims k + p)).sum := by
  rw [places, List.map_flatMap, flat_sum]
  exact sum_congr rfl fun i _ => by rw [List.map_map]; rfl

theorem places_append (dims ks ls : List ℕ) (f : ℕ → A) :
    ((places dims ks).map fun r => ((places dims ls).map fun o => f (r + o)).sum).sum = ((places dims (ks ++ ls)).map f).sum := by
  induction ks generalizing f with
  | nil => simp [places]
  | cons k ks ih =>
    rw [List.cons_append, places_cons, places_cons]
    refine sum_congr rfl fun i _ => ?_
    rw [← ih]; simp only [add_assoc]

theorem places_perm (dims : List ℕ) {ks ls : List ℕ} (h : ks.Perm ls) (f : ℕ → A) : ((places dims ks).map f).sum = ((places dims ls).map f).sum := by
  induction h generalizing f with
  | nil => rfl
  | cons k _ ih => rw [places_cons, places_cons]; exact sum_congr rfl fun i _ => ih _
  | swap k l ks =>
    simp only [places_cons]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [add_left_comm]
  | trans _ _ h1 h2 => rw [h1, h2]

theorem sum_blocks (m p : ℕ) (f : ℕ → A) : ∑ i ∈ range m, ∑ k ∈ range p, f (i * p + k) = ∑ y ∈ range (m * p), f y := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.succ_mul, sum_range_add]

theorem places_all (dims : List ℕ) (j m : ℕ) (h : j + m = dims.length) (f : ℕ → A) :
    ((places dims (List.range' j m)).map f).sum = ∑ p ∈ range (dims.drop j).prod, f p := by
  induction m generalizing j f with
  | zero => rw [List.drop_eq_nil_of_le (by omega)]; simp [places]
  | succ m ih =>
    rw [List.range'_succ, places_cons, List.drop_eq_getElem_cons (show j < dims.length by omega), List.prod_cons, ← sum_blocks,
      List.getD_eq_getElem _ _ (by omega)]
    exact sum_congr rfl fun i _ => ih (j + 1) (by omega) _

/-- **Every state of the whole is met exactly once**: a sum over the places of the kept parts and of the others is one over all states, whatever is summed.
`keep` may name the parts in any order, but each only once. -/
theorem covers {dims keep : List ℕ} (hd : keep.Nodup) (hk : ∀ k ∈ keep, k < dims.length) (f : ℕ → A) :
    ((places dims keep).map fun r => ((places dims (others dims keep)).map fun o => f (r + o)).sum).sum = ∑ p ∈ range dims.prod, f p := by
  have h : (keep ++ others dims keep).Perm (List.range' 0 dims.length) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range').2 fun k => ?_
    · refine List.Nodup.append hd (List.nodup_range.filter _) fun k h1 h2 => ?_
      simp [others] at h2; exact h2.2 h1
    · simp only [others, List.mem_append, List.mem_filter, List.mem_range, List.mem_range', decide_eq_true_eq]
      constructor
      · rintro (h | h)
        · exact ⟨k, hk k h, by ring⟩
        · exact ⟨k, h.1, by ring⟩
      · rintro ⟨i, h, rfl⟩
        by_cases h1 : 0 + 1 * i ∈ keep
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, h1⟩
  rw [places_append, places_perm dims h, places_all dims 0 _ (by omega), List.drop_zero]
end

theorem inside {dims keep : List ℕ} (hd : keep.Nodup) (hk : ∀ k ∈ keep, k < dims.length) {r o : ℕ} (hr : r ∈ places dims keep)
    (ho : o ∈ places dims (others dims keep)) :
    r + o < dims.prod := by
  have h := covers (A := ℕ) hd hk fun p => if p < dims.prod then 0 else 1
  rw [sum_eq_zero fun p hp => by rw [ite_eq_left (mem_range.1 hp)]] at h
  have h1 := List.sum_eq_zero_iff.1 h _ (List.mem_map.2 ⟨r, hr, rfl⟩)
  have h2 := List.sum_eq_zero_iff.1 h1 _ (List.mem_map.2 ⟨o, ho, rfl⟩)
  by_contra h3
  rw [ite_eq_right h3] at h2; exact one_ne_zero h2

/-! ### `reduce` and `partial_trace` -/

/-- `pure(psi)`. -/
def pure (ψ : ℕ → ℂ) (p q : ℕ) : ℂ := ψ p * conj (ψ q)

/-- `partial_trace(rho, dims, keep)`, at the row `i` and the column `j`. -/
def partialTrace (ρ : ℕ → ℕ → ℂ) (dims keep : List ℕ) (i j : ℕ) : ℂ :=
  ((places dims (others dims keep)).map fun o => ρ ((places dims keep).getD i 0 + o) ((places dims keep).getD j 0 + o)).sum

/-- `reduce(psi, dims, keep)`. -/
def reduce (ψ : ℕ → ℂ) (dims keep : List ℕ) (i j : ℕ) : ℂ :=
  ((places dims (others dims keep)).map fun o => ψ ((places dims keep).getD i 0 + o) * conj (ψ ((places dims keep).getD j 0 + o))).sum

/-- How many states the kept parts have. -/
def size (dims keep : List ℕ) : ℕ := (places dims keep).length

/-- `reduce` is `partial_trace` of `pure`. -/
theorem reduce_eq (ψ : ℕ → ℂ) (dims keep : List ℕ) : reduce ψ dims keep = partialTrace (pure ψ) dims keep := rfl

theorem list_sum {A : Type*} [AddCommMonoid A] (L : List ℕ) (f : ℕ → A) : ∑ i ∈ range L.length, f (L.getD i 0) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.length_cons, sum_range_succ', add_comm, List.map_cons, List.sum_cons, ← ih]; simp

/-- **The trace stays what it was.** -/
theorem trace_kept (ρ : ℕ → ℕ → ℂ) {dims keep : List ℕ} (hd : keep.Nodup) (hk : ∀ k ∈ keep, k < dims.length) :
    ∑ i ∈ range (size dims keep), partialTrace ρ dims keep i i = ∑ p ∈ range dims.prod, ρ p p := by
  rw [← covers hd hk fun p => ρ p p]
  exact list_sum (places dims keep) fun r => ((places dims (others dims keep)).map fun o => ρ (r + o) (r + o)).sum

/-- So the trace of `reduce` is the weight of the state, 1 if that is 1. -/
theorem norm_kept (ψ : ℕ → ℂ) {dims keep : List ℕ} (hd : keep.Nodup) (hk : ∀ k ∈ keep, k < dims.length) :
    ∑ i ∈ range (size dims keep), reduce ψ dims keep i i = (∑ p ∈ range dims.prod, ‖ψ p‖ ^ 2 : ℝ) := by
  rw [reduce_eq, trace_kept _ hd hk, Complex.ofReal_sum]
  exact sum_congr rfl fun p _ => by rw [pure, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The first `n` rows and columns as a matrix. -/
def block (n : ℕ) (ρ : ℕ → ℕ → ℂ) : Matrix (Fin n) (Fin n) ℂ := of fun i j => ρ i j

/-- **What is left of a density matrix is one**: it is its own adjoint and gives no chance below 0. -/
theorem stays_state {ρ : ℕ → ℕ → ℂ} {dims keep : List ℕ} (hd : keep.Nodup) (hk : ∀ k ∈ keep, k < dims.length) (h : (block dims.prod ρ).PosSemidef) :
    (block (size dims keep) (partialTrace ρ dims keep)).PosSemidef := by
  have key : ∀ L : List ℕ, (∀ o ∈ L, o ∈ places dims (others dims keep)) → (block (size dims keep) fun i j =>
      (L.map fun o => ρ ((places dims keep).getD i 0 + o) ((places dims keep).getD j 0 + o)).sum).PosSemidef := by
    intro L
    induction L with
    | nil => intro _; convert PosSemidef.zero using 1; ext i j; simp [block]
    | cons o L ih =>
      intro hL
      have hr (i : Fin (size dims keep)) : (places dims keep).getD i 0 + o < dims.prod := by
        refine inside hd hk ?_ (hL o List.mem_cons_self)
        rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem _
      have h1 := (h.submatrix fun i => ⟨_, hr i⟩).add (ih fun o ho => hL o (List.mem_cons_of_mem _ ho))
      convert h1 using 1
      ext i j; simp [block]
  exact key _ fun o ho => ho

theorem pure_state (n : ℕ) (ψ : ℕ → ℂ) : (block n (pure ψ)).PosSemidef := by
  have := posSemidef_vecMulVec_self_star (fun i : Fin n => ψ i)
  convert this using 1
  ext i j; rfl

/-! ### Purity and entropy -/

section
variable {n : ℕ}

/-- `_whole(rho)`: over its trace. -/
noncomputable def whole (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := (1 / ρ.trace.re : ℝ) • ρ

/-- `purity(rho)`. -/
noncomputable def purity (ρ : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, ‖whole ρ i j‖ ^ 2

theorem whole_state {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.PosSemidef) (ht : 0 < ρ.trace.re) : (whole ρ).PosSemidef ∧ (whole ρ).trace = 1 := by
  refine ⟨h.smul (by positivity), ?_⟩
  have him : ρ.trace.im = 0 := (Complex.nonneg_iff.1 h.trace_nonneg).2.symm
  rw [whole, trace_smul]
  apply Complex.ext <;> simp [him, ht.ne']

/-- The chances of the states that the matrix is a mixture of: they are what `eigvalsh` gives, none below 0, and together 1. -/
theorem chances {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.PosSemidef) (ht : 0 < ρ.trace.re) : (∀ i, 0 ≤ (whole_state h ht).1.1.eigenvalues i) ∧
    ∑ i, (whole_state h ht).1.1.eigenvalues i = 1 ∧ purity ρ = ∑ i, (whole_state h ht).1.1.eigenvalues i ^ 2 := by
  obtain ⟨h1, h2⟩ := whole_state h ht
  refine ⟨fun i => h1.eigenvalues_nonneg i, ?_, ?_⟩
  · have := h1.1.trace_eq_sum_eigenvalues
    rw [h2] at this; simpa using (congrArg Complex.re this).symm
  · have e : ((purity ρ : ℝ) : ℂ) = (whole ρ * whole ρ).trace := by
      rw [purity, Complex.ofReal_sum, Matrix.trace]
      refine sum_congr rfl fun i _ => ?_
      rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← h1.1.apply j i, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]; rfl
    apply Complex.ofReal_injective
    rw [e]
    conv_lhs => rw [h1.1.spectral_theorem, ← map_mul, diagonal_mul_diagonal, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
      trace_diagonal]
    push_cast; exact sum_congr rfl fun i _ => by simp [sq]

/-- **No matrix is purer than a state.** -/
theorem purity_le {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.PosSemidef) (ht : 0 < ρ.trace.re) : purity ρ ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := chances h ht
  rw [h2, ← h1]
  refine sum_le_sum fun i _ => ?_
  have : (whole_state h ht).1.1.eigenvalues i ≤ 1 := by rw [← h1]; exact single_le_sum (fun j _ => h0 j) (mem_univ i)
  nlinarith [h0 i]

/-- **Nor less pure than an even mixture** of all `n` states. -/
theorem purity_ge {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.PosSemidef) (ht : 0 < ρ.trace.re) : 1 / (n : ℝ) ≤ purity ρ := by
  obtain ⟨h0, h1, h2⟩ := chances h ht
  have h3 := sq_sum_le_card_mul_sum_sq (s := univ) (f := (whole_state h ht).1.1.eigenvalues)
  rw [h1, card_univ, Fintype.card_fin, ← h2, one_pow] at h3
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h3; linarith
    · exact_mod_cast hn
  rw [div_le_iff₀ hn]; linarith

/-- `entropy(rho, base)`, from the eigenvalues `p` of `_whole(rho)`: the sum goes over those above 0. -/
noncomputable def entropy (p : Fin n → ℝ) (base : ℝ) : ℝ := |∑ i with 0 < p i, p i * Real.log (p i)| / Real.log base

theorem entropy_sum {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (base : ℝ) : entropy p base = (∑ i, Real.negMulLog (p i)) / Real.log base := by
  have hle (i : Fin n) : p i ≤ 1 := by rw [← h1]; exact single_le_sum (fun j _ => h0 j) (mem_univ i)
  have e : ∑ i with 0 < p i, p i * Real.log (p i) = ∑ i, p i * Real.log (p i) := by
    rw [sum_filter]; refine sum_congr rfl fun i _ => ?_
    split
    · rfl
    · rename_i h; rw [le_antisymm (not_lt.1 h) (h0 i)]; simp
  have e2 : ∑ i, Real.negMulLog (p i) = -∑ i, p i * Real.log (p i) := by rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by rw [Real.negMulLog]; ring
  have h2 : 0 ≤ ∑ i, Real.negMulLog (p i) := sum_nonneg fun i _ => Real.negMulLog_nonneg (h0 i) (hle i)
  rw [entropy, e, e2, abs_of_nonpos (by linarith)]

/-- **`entropy` is never below 0**, for a base above 1. -/
theorem entropy_nonneg (p : Fin n → ℝ) {base : ℝ} (hb : 1 < base) : 0 ≤ entropy p base :=
  div_nonneg (abs_nonneg _) (Real.log_pos hb).le

/-- What `n` chances that add up to 1 can have. -/
theorem entropy_most {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) {base : ℝ} (hb : 1 < base) : entropy p base ≤ Real.log n / Real.log base := by
  have hn : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at h1
    · exact_mod_cast hn
  rw [entropy_sum h0 h1]
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos hb).le
  have h := Real.concaveOn_negMulLog.le_map_sum (t := univ) (w := fun _ => 1 / (n : ℝ)) (p := p) (fun _ _ => by positivity) (by simp [hn.ne']) (fun i _ => h0 i)
  simp only [smul_eq_mul, ← mul_sum, h1, mul_one] at h
  have e : Real.negMulLog (1 / n) = Real.log n / n := by rw [Real.negMulLog, one_div, Real.log_inv]; ring
  rw [e, ← mul_le_mul_iff_right₀ hn] at h
  calc _ = (n : ℝ) * (1 / n * ∑ i, Real.negMulLog (p i)) := by field_simp
    _ ≤ (n : ℝ) * (Real.log n / n) := h
    _ = _ := by field_simp

/-- **And for a density matrix of `n` rows at most `log n`**, that of an even mixture of all `n` states. -/
theorem entropy_le {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.PosSemidef) (ht : 0 < ρ.trace.re) {base : ℝ} (hb : 1 < base) :
    entropy (whole_state h ht).1.1.eigenvalues base ≤ Real.log n / Real.log base := entropy_most (chances h ht).1 (chances h ht).2.1 hb
end

/-! ### Two qubits -/

/-- `concurrence(psi)`. -/
noncomputable def concurrence (a b c d : ℂ) : ℝ := 2 * ‖a * d - b * c‖ / (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2)

theorem concurrence_core {R : Matrix (Fin 2) (Fin 2) ℂ} {a b c d : ℂ} (hN : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2)
    (h : R = !![a * conj a + b * conj b, a * conj c + b * conj d; c * conj a + d * conj b, c * conj c + d * conj d]) : concurrence a b c d ^ 2 = 2 *
      (1 - purity R) := by
  set N := ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 with hNd
  have ht : R.trace.re = N := by
    rw [h, trace_fin_two, hNd]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast; ring
  have hp : purity R = (‖R 0 0‖ ^ 2 + ‖R 0 1‖ ^ 2 + (‖R 1 0‖ ^ 2 + ‖R 1 1‖ ^ 2)) / N ^ 2 := by
    simp only [purity, Fin.sum_univ_two, whole, ht, Matrix.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; field_simp
  have key : ‖R 0 0‖ ^ 2 + ‖R 0 1‖ ^ 2 + (‖R 1 0‖ ^ 2 + ‖R 1 1‖ ^ 2) = N ^ 2 - 2 * ‖a * d - b * c‖ ^ 2 := by
    rw [h, hNd]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [hp, key, concurrence, ← hNd]; field_simp; ring

/-- **The concurrence of a pure pair tells how mixed either part is**: `√(2(1 − purity))`, for the part 0 as for the part 1. -/
theorem concurrence_eq (ψ : ℕ → ℂ) (hN : 0 < ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 + ‖ψ 2‖ ^ 2 + ‖ψ 3‖ ^ 2) :
    concurrence (ψ 0) (ψ 1) (ψ 2) (ψ 3) = √(2 * (1 - purity (block 2 (reduce ψ [2, 2] [0])))) ∧
      concurrence (ψ 0) (ψ 1) (ψ 2) (ψ 3) = √(2 * (1 - purity (block 2 (reduce ψ [2, 2] [1])))) := by
  have p0 : places [2, 2] [0] = [0, 2] := by decide
  have p1 : places [2, 2] [1] = [0, 1] := by decide
  have o0 : others [2, 2] [0] = [1] := by decide
  have o1 : others [2, 2] [1] = [0] := by decide
  have h0 : 0 ≤ concurrence (ψ 0) (ψ 1) (ψ 2) (ψ 3) := by rw [concurrence]; positivity
  have h1 : 0 ≤ concurrence (ψ 0) (ψ 2) (ψ 1) (ψ 3) := by rw [concurrence]; positivity
  have e : concurrence (ψ 0) (ψ 1) (ψ 2) (ψ 3) = concurrence (ψ 0) (ψ 2) (ψ 1) (ψ 3) := by rw [concurrence, concurrence, mul_comm (ψ 1)]; congr 1; ring
  constructor
  · rw [← concurrence_core hN (R := block 2 (reduce ψ [2, 2] [0])) ?_, Real.sqrt_sq h0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [block, reduce, p0, p1, o0]
  · rw [e, ← concurrence_core (a := ψ 0) (b := ψ 2) (c := ψ 1) (d := ψ 3) (by linarith) (R := block 2 (reduce ψ [2, 2] [1])) ?_, Real.sqrt_sq h1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [block, reduce, p0, p1, o1]

/-- A state is as pure as can be. -/
theorem purity_pure {n : ℕ} (ψ : ℕ → ℂ) (h : 0 < ∑ i : Fin n, ‖ψ i‖ ^ 2) : purity (block n (pure ψ)) = 1 := by
  have ht : (block n (pure ψ)).trace.re = ∑ i : Fin n, ‖ψ i‖ ^ 2 := by
    rw [Matrix.trace, Complex.re_sum]
    exact sum_congr rfl fun i _ => by simp only [diag_apply, block, of_apply, pure, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have e (i j : Fin n) : ‖whole (block n (pure ψ)) i j‖ ^ 2 = 1 / (∑ i : Fin n, ‖ψ i‖ ^ 2) ^ 2 * (‖ψ i‖ ^ 2 * ‖ψ j‖ ^ 2) := by
    rw [whole, ht, Matrix.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow, block, of_apply, pure, norm_mul, Complex.norm_conj,
      mul_pow]
  simp only [purity, e, ← mul_sum, ← sum_mul]
  field_simp

end QMKitChecks.Density
