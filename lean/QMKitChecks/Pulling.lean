/-
What a hand can do to a density matrix: `room`, `pullAlone`, `pullAll`, `weigh`, `unread` and `concurrence` in `demos/density-matrix.js`.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Pulling at one entry of a density matrix

A density matrix has no negative eigenvalue and trace 1. The lab lets a hand move one entry off the diagonal, and either all others stay or they give way.

* `room_right` : **while all others stay, the entry may be anywhere in a disc and nowhere else**, with the middle and the radius that `room` gives. States that the rest
  of the matrix does not hold are left out, as in the code. `alone_right` : `pullAlone` puts it at the nearest place of the disc.
* `settled_right`, `floor_right` : the two halves of a round of `pullAll`. `pulled_right` : **where its rounds come to rest is the density matrix nearest to the one before**,
  among all with that entry.
* `weighed_right` : a new chance for one state keeps a density matrix one, and `weighed_pure` a pure state pure.
* `unread_right` : leaving out the entries between results is what a measurement does that nobody reads.
* `concurrence_pure` : for a pure state of two qubits the matrix in `concurrence` has one singular value, `2|ψ₀₀ψ₁₁ − ψ₀₁ψ₁₀|`.

Not here: that the rounds of `pullAll` do come to rest, and Wootters' theorem, that the same formula is right for mixed states.
-/

namespace QMKitChecks.Pulling

open Matrix Finset
open scoped ComplexConjugate ComplexOrder

/-! ### One entry alone -/

section room

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The two rows of the entry first, and then the rest `R` of the matrix. `B` has what the two rows hold in the columns of the rest. -/
def whole (a b : ℝ) (z : ℂ) (B : Matrix (Fin 2) κ ℂ) (R : Matrix κ κ ℂ) : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℂ := fromBlocks !![(a : ℂ), z; conj z, b] B Bᴴ R

/-- `s[0]` and `s[1]` in `room`, for the eigenvalues `d` and the eigenvectors in the columns of `V`: `C = B V` has `x` and `y`. -/
noncomputable def left (a : ℝ) (C : κ → ℂ) (d : κ → ℝ) : ℝ := a - ∑ k, if d k = 0 then 0 else ‖C k‖ ^ 2 / d k

/-- `at`: the middle of the disc. -/
noncomputable def middle (C : Matrix (Fin 2) κ ℂ) (d : κ → ℝ) : ℂ := ∑ k, if d k = 0 then 0 else C 0 k * conj (C 1 k) / d k

/-- `r`: its radius. -/
noncomputable def radius (a b : ℝ) (C : Matrix (Fin 2) κ ℂ) (d : κ → ℝ) : ℝ := √(max (left a (C 0) d) 0 * max (left b (C 1) d) 0)

/-- Two by two: no negative eigenvalue. -/
theorem two_right {s t : ℝ} {w : ℂ} : (!![(s : ℂ), w; conj w, t]).PosSemidef ↔ 0 ≤ s ∧ 0 ≤ t ∧ ‖w‖ ^ 2 ≤ s * t := by
  have hw : w * conj w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · intro h
    have h0 := h.diag_nonneg (i := 0); have h1 := h.diag_nonneg (i := 1); have hd := h.det_nonneg
    rw [det_fin_two_of, hw] at hd
    simp only [of_apply, cons_val_zero, cons_val_one] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1, by
      have : (0 : ℂ) ≤ ((s * t - ‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; push_cast at hd; exact hd
      linarith [Complex.zero_le_real.1 this]⟩
  · rintro ⟨hs, ht, h⟩
    rcases hs.eq_or_lt with rfl | hs
    · have : w = 0 := by rw [zero_mul] at h; exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))
      subst this
      rw [show !![((0 : ℝ) : ℂ), 0; conj 0, t] = diagonal ![0, (t : ℂ)] by ext i j; fin_cases i <;> fin_cases j <;> simp]
      exact PosSemidef.diagonal fun i => by fin_cases i <;> simp [ht]
    · have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      have e : !![(s : ℂ), w; conj w, t] = (!![1, w / s; 0, 1])ᴴ * diagonal ![(s : ℂ), ((t - ‖w‖ ^ 2 / s : ℝ) : ℂ)] * !![1, w / s; 0, 1] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, diagonal_apply]
        · field_simp
        · field_simp
        · field_simp; push_cast at hw; linear_combination -hw
      rw [e]
      refine PosSemidef.conjTranspose_mul_mul_same (PosSemidef.diagonal fun i => ?_) _
      fin_cases i
      · simpa using hs.le
      · have : 0 ≤ t - ‖w‖ ^ 2 / s := by rw [sub_nonneg, div_le_iff₀ hs]; linarith
        exact Complex.zero_le_real.2 this

/-- In a matrix without negative eigenvalues a row whose diagonal is 0 is empty. -/
theorem empty_row {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℂ} (h : M.PosSemidef) {i k : ι} (hk : M k k = 0) : M i k = 0 := by
  have h2 := h.submatrix ![i, k]
  have hd := h2.det_nonneg
  rw [det_fin_two] at hd
  simp only [submatrix_apply, cons_val_zero, cons_val_one, hk, mul_zero, zero_sub] at hd
  rw [show M k i = conj (M i k) from (h.1.apply k i).symm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_neg, Complex.zero_le_real] at hd
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

/-- In the eigenvectors of the rest, and with what leans on them taken away, only the two rows are left. -/
theorem whole_iff (a b : ℝ) (z : ℂ) {B : Matrix (Fin 2) κ ℂ} {R V : Matrix κ κ ℂ} {d : κ → ℝ} (hV : V * Vᴴ = 1) (hR : R = V * diagonal (fun k => (d k : ℂ)) * Vᴴ)
    (hC : ∀ i k, d k = 0 → (B * V) i k = 0) :
    (whole a b z B R).PosSemidef ↔ (!![(left a ((B * V) 0) d : ℂ), z - middle (B * V) d; conj (z - middle (B * V) d), (left b ((B * V) 1) d : ℂ)]).PosSemidef ∧ ∀ k, 0 ≤ d k := by
  set C := B * V with hCd
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  set D := diagonal (fun k => (d k : ℂ)) with hD
  set X : Matrix κ (Fin 2) ℂ := of fun k i => if d k = 0 then 0 else -conj (C i k) / d k with hX
  set S := !![(left a (C 0) d : ℂ), z - middle C d; conj (z - middle C d), (left b (C 1) d : ℂ)] with hS
  have hB : C * Vᴴ = B := by rw [hCd, Matrix.mul_assoc, hV, Matrix.mul_one]
  have dx (k : κ) (i : Fin 2) : (d k : ℂ) * X k i = -conj (C i k) := by
    simp only [hX, of_apply]
    split_ifs with h
    · rw [hC i k h]; simp
    · have : (d k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h
      field_simp
  have hDX : D * X = -Cᴴ := by ext k i; rw [hD, diagonal_mul, dx]; simp
  have hDh : Dᴴ = D := by rw [hD, diagonal_conjTranspose]; congr 1
  have hXD : Xᴴ * D = -C := by have := congrArg conjTranspose hDX; rwa [conjTranspose_mul, hDh, conjTranspose_neg, conjTranspose_conjTranspose] at this
  have hCX : !![(a : ℂ), z; conj z, b] + C * X = S := by
    have cx (i j : Fin 2) : (C * X) i j = -∑ k, if d k = 0 then 0 else C i k * conj (C j k) / d k := by
      rw [Matrix.mul_apply, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [hX, of_apply]
      split_ifs with h
      · simp
      · ring
    have same (i : Fin 2) (a : ℝ) : (a : ℂ) + (C * X) i i = (left a (C i) d : ℂ) := by
      rw [cx, left, Complex.ofReal_sub, Complex.ofReal_sum, sub_eq_add_neg]
      congr 2
      refine sum_congr rfl fun k _ => ?_
      split_ifs with h
      · simp
      · rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div]
    have other : (C * X) 1 0 = -conj (middle C d) := by
      rw [cx, middle, map_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      split_ifs with h
      · simp
      · simp only [map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring
    ext i j
    fin_cases i <;> fin_cases j
    · exact same 0 a
    · show z + (C * X) 0 1 = z - middle C d
      rw [cx, middle, sub_eq_add_neg]
    · show conj z + (C * X) 1 0 = conj (z - middle C d)
      rw [other, map_sub, sub_eq_add_neg]
    · exact same 1 b
  have key : (fromBlocks 1 0 (V * X) V)ᴴ * whole a b z B R * fromBlocks 1 0 (V * X) V = fromBlocks S 0 0 D := by
    have t1 : B * (V * X) = C * X := by rw [← Matrix.mul_assoc]
    have t2 : (V * X)ᴴ * Bᴴ = (C * X)ᴴ := by rw [← conjTranspose_mul, t1]
    have t3 : R * V = V * D := by rw [hR, Matrix.mul_assoc, hV', Matrix.mul_one]
    have t4 : (V * X)ᴴ * (R * (V * X)) = -(C * X) := by
      rw [← Matrix.mul_assoc R, t3, conjTranspose_mul, Matrix.mul_assoc Xᴴ, ← Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Vᴴ, hV', Matrix.one_mul, ← Matrix.mul_assoc, hXD, Matrix.neg_mul]
    have t5 : (V * X)ᴴ * (R * V) = -C := by rw [t3, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV', Matrix.one_mul, hXD]
    have t6 : Vᴴ * (R * (V * X)) = -Cᴴ := by rw [← Matrix.mul_assoc R, t3, Matrix.mul_assoc V, ← Matrix.mul_assoc Vᴴ, hV', Matrix.one_mul, hDX]
    have t7 : Vᴴ * Bᴴ = Cᴴ := by rw [hCd, conjTranspose_mul]
    have t8 : (C * X)ᴴ = C * X := by
      rw [conjTranspose_mul, ← neg_neg Cᴴ, ← hDX, Matrix.mul_neg, ← Matrix.mul_assoc, hXD, Matrix.neg_mul, neg_neg]
    rw [whole, fromBlocks_conjTranspose, Matrix.mul_assoc, fromBlocks_multiply, fromBlocks_multiply]
    simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_add]
    rw [t1, t2, t4, t5, t6, t7, t8, ← hCX, t3, ← Matrix.mul_assoc Vᴴ, hV', Matrix.one_mul]
    congr 1 <;> simp [← hCd]
  have back : fromBlocks 1 0 (V * X) V * fromBlocks 1 0 (-X) Vᴴ = (1 : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℂ) := by
    rw [fromBlocks_multiply, ← fromBlocks_one]; congr 1 <;> simp [hV]
  have first : (whole a b z B R).PosSemidef ↔ (fromBlocks S 0 0 D).PosSemidef := by
    rw [← key]
    refine ⟨fun h => h.conjTranspose_mul_mul_same _, fun h => ?_⟩
    have h' := h.conjTranspose_mul_mul_same (fromBlocks 1 0 (-X) Vᴴ)
    have b' := congrArg conjTranspose back
    rw [conjTranspose_mul, conjTranspose_one] at b'
    rwa [Matrix.mul_assoc _ᴴ, Matrix.mul_assoc _ _ (fromBlocks 1 0 (-X) Vᴴ), back, Matrix.mul_one, ← Matrix.mul_assoc, b', Matrix.one_mul] at h'
  rw [first]
  constructor
  · intro h
    refine ⟨?_, fun k => ?_⟩
    · have := h.submatrix (Sum.inl : Fin 2 → Fin 2 ⊕ κ); exact this
    · have := h.diag_nonneg (i := Sum.inr k); simpa [hD] using this
  · rintro ⟨h, hd⟩
    have hd' : D.PosSemidef := PosSemidef.diagonal fun k => Complex.zero_le_real.2 (hd k)
    set P : Matrix (Fin 2) (Fin 2 ⊕ κ) ℂ := of fun i => Sum.elim (fun j => if i = j then 1 else 0) fun _ => 0 with hP
    set Q : Matrix κ (Fin 2 ⊕ κ) ℂ := of fun i => Sum.elim (fun _ => 0) fun j => if i = j then 1 else 0 with hQ
    have e : fromBlocks S 0 0 D = Pᴴ * S * P + Qᴴ * D * Q := by
      ext (i | i) (j | j) <;>
        simp [hP, hQ, Matrix.mul_apply, conjTranspose_apply, apply_ite (starRingEnd ℂ)]
    rw [e]
    exact (h.conjTranspose_mul_mul_same _).add (hd'.conjTranspose_mul_mul_same _)

/-- **Where one entry may be while all others stay**: in the disc that `room` gives, and nowhere else. The matrix as it is, with the entry `z₀`, has no negative eigenvalue,
and `d` and `V` are the eigenvalues and eigenvectors of its rest. -/
theorem room_right {a b : ℝ} {z₀ : ℂ} {B : Matrix (Fin 2) κ ℂ} {R V : Matrix κ κ ℂ} {d : κ → ℝ} (hV : V * Vᴴ = 1) (hR : R = V * diagonal (fun k => (d k : ℂ)) * Vᴴ)
    (h : (whole a b z₀ B R).PosSemidef) (z : ℂ) : (whole a b z B R).PosSemidef ↔ ‖z - middle (B * V) d‖ ≤ radius a b (B * V) d := by
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  have hC : ∀ i k, d k = 0 → (B * V) i k = 0 := by
    intro i k hk
    have h' := h.conjTranspose_mul_mul_same (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 V)
    have e : (fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 V)ᴴ * whole a b z₀ B R * fromBlocks 1 0 0 V = fromBlocks !![(a : ℂ), z₀; conj z₀, b] (B * V) (Vᴴ * Bᴴ) (diagonal (fun k => (d k : ℂ))) := by
      rw [whole, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply, hR]
      simp only [conjTranspose_one, conjTranspose_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
      rw [Matrix.mul_assoc V, ← Matrix.mul_assoc Vᴴ, hV', Matrix.one_mul, Matrix.mul_assoc _ Vᴴ, hV', Matrix.mul_one]
    rw [e] at h'
    have := empty_row h' (i := Sum.inl i) (k := Sum.inr k) (by simp [hk])
    simpa using this
  obtain ⟨h0, hd⟩ := (whole_iff a b z₀ hV hR hC).1 h
  obtain ⟨hs, ht, -⟩ := two_right.1 h0
  rw [whole_iff a b z hV hR hC, two_right, radius, max_eq_left hs, max_eq_left ht]
  exact ⟨fun ⟨⟨_, _, h⟩, _⟩ => Real.le_sqrt_of_sq_le h, fun h => ⟨⟨hs, ht, (Real.le_sqrt (norm_nonneg _) (mul_nonneg hs ht)).1 h⟩, hd⟩⟩

/-- `pullAlone`: the place that the entry gets. -/
noncomputable def alone (m : ℂ) (r : ℝ) (z : ℂ) : ℂ := m + ((if r < ‖z - m‖ then r / ‖z - m‖ else 1 : ℝ) : ℂ) * (z - m)

omit [Fintype κ] [DecidableEq κ] in
/-- **The entry goes where the hand wants it, or as near as it may.** -/
theorem alone_right {m : ℂ} {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : ‖alone m r z - m‖ ≤ r ∧ ∀ w : ℂ, ‖w - m‖ ≤ r → ‖z - alone m r z‖ ≤ ‖z - w‖ := by
  rw [alone]
  split_ifs with h
  · have h0 : 0 < ‖z - m‖ := hr.trans_lt h
    have hk : 0 ≤ r / ‖z - m‖ := by positivity
    have hk1 : r / ‖z - m‖ ≤ 1 := (div_le_one h0).2 h.le
    refine ⟨by rw [add_sub_cancel_left, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg hk, div_mul_cancel₀ _ h0.ne'], fun w hw => ?_⟩
    rw [show z - (m + ((r / ‖z - m‖ : ℝ) : ℂ) * (z - m)) = ((1 - r / ‖z - m‖ : ℝ) : ℂ) * (z - m) by push_cast; ring, Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), sub_mul, div_mul_cancel₀ _ h0.ne', one_mul]
    have := norm_sub_le (z - w) (m - w)
    rw [show z - w - (m - w) = z - m by ring, norm_sub_rev m w] at this
    linarith
  · refine ⟨by simpa using not_lt.1 h, fun w _ => ?_⟩
    simp

end room

/-! ### All others give way -/

section all

variable {n : ℕ}

/-- `Σ Re(a* b)` over all entries. -/
noncomputable def dot (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, (conj (A i j) * B i j).re

/-- The sum of all squared changes. -/
noncomputable def apart (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ i, ∑ j, ‖A i j - B i j‖ ^ 2

/-- What the pulled matrix is asked for: the entry `z` at `(i, j)`, its conjugate across the diagonal, and trace 1. -/
def Held (i j : Fin n) (z : ℂ) (w : Matrix (Fin n) (Fin n) ℂ) : Prop := w i j = z ∧ w j i = conj z ∧ w.trace.re = 1

/-- `y` in `pullAll`: the entry put at `z`, and what is missing from the trace spread over the diagonal. -/
noncomputable def settle (i j : Fin n) (z : ℂ) (x : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun a b => if a = i ∧ b = j then z else if a = j ∧ b = i then conj z else x a b + if a = b then (((1 - x.trace.re) / n : ℝ) : ℂ) else 0

/-- `rebuild` with `max(value, 0)`: `x` is `G` with its negative eigenvalues put at 0. -/
def Floor (G x : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (V : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ), V * Vᴴ = 1 ∧ G = V * diagonal (fun k => (d k : ℂ)) * Vᴴ ∧ x = V * diagonal (fun k => ((max (d k) 0 : ℝ) : ℂ)) * Vᴴ

theorem dot_trace (A B : Matrix (Fin n) (Fin n) ℂ) : dot A B = (Aᴴ * B).trace.re := by
  rw [dot, trace, Complex.re_sum, sum_comm]
  exact sum_congr rfl fun j _ => by rw [diag_apply, Matrix.mul_apply, Complex.re_sum]; rfl

theorem dot_add (A B C : Matrix (Fin n) (Fin n) ℂ) : dot (A + B) C = dot A C + dot B C := by
  simp only [dot_trace, conjTranspose_add, Matrix.add_mul, trace_add, Complex.add_re]

theorem dot_sub (A B C : Matrix (Fin n) (Fin n) ℂ) : dot A (B - C) = dot A B - dot A C := by
  simp only [dot_trace, Matrix.mul_sub, trace_sub, Complex.sub_re]

theorem apart_split (A X W : Matrix (Fin n) (Fin n) ℂ) : apart A W = apart A X + apart X W - 2 * dot (A - X) (W - X) := by
  simp only [apart, dot, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Matrix.sub_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

/-- **The first half of a round goes straight to the matrices that are asked for**: what it changes is square to every step among those. -/
theorem settled_right {i j : Fin n} (hij : i ≠ j) (z : ℂ) (x : Matrix (Fin n) (Fin n) ℂ) :
    Held i j z (settle i j z x) ∧ ∀ w w', Held i j z w → Held i j z w' → dot (x - settle i j z x) (w - w') = 0 := by
  have hn : (n : ℝ) ≠ 0 := by have := i.pos; positivity
  refine ⟨⟨by simp [settle], ?_, ?_⟩, fun w w' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ => ?_⟩
  · rw [settle, of_apply, ite_eq_right (fun h => hij h.2), ite_eq_left (And.intro rfl rfl)]
  · have e (a : Fin n) : settle i j z x a a = x a a + (((1 - x.trace.re) / n : ℝ) : ℂ) := by
      rw [settle, of_apply, ite_eq_right (fun h => hij (h.1.symm.trans h.2)), ite_eq_right (fun h => hij (h.2.symm.trans h.1)), ite_eq_left rfl]
    rw [trace, sum_congr rfl fun a _ => (diag_apply _ a).trans (e a), sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.add_re,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, mul_div_cancel₀ _ hn]
    show x.trace.re + _ = 1
    ring
  · have e (a b : Fin n) : (conj ((x - settle i j z x) a b) * (w - w') a b).re = if a = b then -((1 - x.trace.re) / n) * ((w - w') a a).re else 0 := by
      by_cases h : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h
        rw [Matrix.sub_apply w, h1, h1', sub_self, mul_zero, ite_eq_right hij]; rfl
      by_cases h' : a = j ∧ b = i
      · obtain ⟨rfl, rfl⟩ := h'
        rw [Matrix.sub_apply w, h2, h2', sub_self, mul_zero, ite_eq_right hij.symm]; rfl
      rw [Matrix.sub_apply x, settle, of_apply, ite_eq_right h, ite_eq_right h', sub_add_cancel_left]
      split_ifs with hab
      · subst hab; rw [map_neg, Complex.conj_ofReal, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
      · simp
    simp only [dot, e, sum_ite_eq, mem_univ, ite_true]
    rw [← mul_sum, ← Complex.re_sum]
    have : (∑ a, (w - w') a a) = w.trace - w'.trace := by rw [← trace_sub]; rfl
    rw [this, Complex.sub_re, h3, h3', sub_self, mul_zero]

/-- **The second half goes straight to the matrices without negative eigenvalues**: what is taken away points out of them, away from every one. -/
theorem floor_right {G x : Matrix (Fin n) (Fin n) ℂ} (h : Floor G x) : x.PosSemidef ∧ ∀ w : Matrix (Fin n) (Fin n) ℂ, w.PosSemidef → dot (G - x) (w - x) ≤ 0 := by
  obtain ⟨V, d, hV, rfl, rfl⟩ := h
  have hV' : Vᴴ * V = 1 := mul_eq_one_comm.1 hV
  have pos : (V * diagonal (fun k => ((max (d k) 0 : ℝ) : ℂ)) * Vᴴ).PosSemidef :=
    (PosSemidef.diagonal fun k => Complex.zero_le_real.2 (le_max_right _ _)).mul_mul_conjTranspose_same V
  refine ⟨pos, fun w hw => ?_⟩
  set e : Fin n → ℂ := fun k => ((min (d k) 0 : ℝ) : ℂ) with he
  have hG : V * diagonal (fun k => (d k : ℂ)) * Vᴴ - V * diagonal (fun k => ((max (d k) 0 : ℝ) : ℂ)) * Vᴴ = V * diagonal e * Vᴴ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]
    congr 3; ext k
    rw [he, ← Complex.ofReal_sub, show d k - max (d k) 0 = min (d k) 0 by linarith [min_add_max (d k) 0]]
  have heh : (diagonal e)ᴴ = diagonal e := by rw [diagonal_conjTranspose]; congr 1
  have tr (M : Matrix (Fin n) (Fin n) ℂ) : dot (V * diagonal e * Vᴴ) M = ∑ k, min (d k) 0 * ((Vᴴ * M * V) k k).re := by
    rw [dot_trace, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, heh, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, trace, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [diag_apply, diagonal_mul, he, Complex.re_ofReal_mul]
  rw [hG, dot_sub, tr, tr]
  have zero : ∑ k, min (d k) 0 * ((Vᴴ * (V * diagonal (fun k => ((max (d k) 0 : ℝ) : ℂ)) * Vᴴ) * V) k k).re = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [Matrix.mul_assoc V, ← Matrix.mul_assoc Vᴴ, hV', Matrix.one_mul, Matrix.mul_assoc, hV', Matrix.mul_one, diagonal_apply_eq, Complex.ofReal_re]
    rcases le_total (d k) 0 with h | h
    · rw [max_eq_right h, mul_zero]
    · rw [min_eq_right h, zero_mul]
  rw [zero, sub_zero]
  refine sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _) ?_
  have := (hw.conjTranspose_mul_mul_same V).diag_nonneg (i := k)
  exact (Complex.le_def.1 this).1

/-- The rounds of `pullAll` from `ρ` on: `x` is the matrix, and `taken` what the second half took away, which is given back before it takes again. -/
structure Rounds (i j : Fin n) (z : ℂ) (ρ : Matrix (Fin n) (Fin n) ℂ) (x taken : ℕ → Matrix (Fin n) (Fin n) ℂ) : Prop where
  start : x 0 = ρ
  none : taken 0 = 0
  floor : ∀ k, Floor (settle i j z (x k) + taken k) (x (k + 1))
  keep : ∀ k, taken (k + 1) = settle i j z (x k) + taken k - x (k + 1)

/-- **Where the rounds come to rest is the nearest density matrix with that entry.** The lab stops once the two halves of a round differ by less than `10⁻⁹` in every entry: if they
agree, the matrix has no negative eigenvalue, trace 1 and the entry `z`, and every other such matrix is further from `ρ`. -/
theorem pulled_right {i j : Fin n} (hij : i ≠ j) {z : ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ} {x taken : ℕ → Matrix (Fin n) (Fin n) ℂ} (h : Rounds i j z ρ x taken) {k : ℕ}
    (rest : x (k + 1) = settle i j z (x k)) :
    (x (k + 1)).PosSemidef ∧ Held i j z (x (k + 1)) ∧
      ∀ w : Matrix (Fin n) (Fin n) ℂ, w.PosSemidef → Held i j z w → apart ρ (x (k + 1)) + apart (x (k + 1)) w ≤ apart ρ w := by
  have inv (k : ℕ) : ∃ N, ρ = x k + taken k + N ∧ ∀ w w', Held i j z w → Held i j z w' → dot N (w - w') = 0 := by
    induction k with
    | zero => exact ⟨0, by rw [h.start, h.none, add_zero, add_zero], fun w w' _ _ => by simp [dot]⟩
    | succ k ih =>
      obtain ⟨N, hN, hw⟩ := ih
      refine ⟨N + (x k - settle i j z (x k)), ?_, fun w w' hw1 hw2 => ?_⟩
      · rw [h.keep, hN]; abel
      · rw [dot_add, hw w w' hw1 hw2, (settled_right hij z (x k)).2 w w' hw1 hw2, add_zero]
  obtain ⟨pos, out⟩ := floor_right (h.floor k)
  have held : Held i j z (x (k + 1)) := by rw [rest]; exact (settled_right hij z (x k)).1
  refine ⟨pos, held, fun w hw hw' => ?_⟩
  obtain ⟨N, hN, hs⟩ := inv (k + 1)
  have e : ρ - x (k + 1) = taken (k + 1) + N := by rw [hN]; abel
  have := out w hw
  rw [← h.keep] at this
  rw [apart_split ρ (x (k + 1)) w, e, dot_add, hs w _ hw' held]
  linarith

end all

/-! ### A new chance, and a measurement -/

section weigh

variable {n : ℕ}

/-- `by` in `weigh`. -/
noncomputable def scale (i : Fin n) (was p : ℝ) (k : Fin n) : ℝ := √(if k = i then p / was else (1 - p) / (1 - was))

/-- `weigh`, where there is something both at `i` and elsewhere. -/
noncomputable def weighed (ρ : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (p : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun a b => ρ a b * (scale i (ρ i i).re p a * scale i (ρ i i).re p b : ℝ)

theorem weighed_eq (ρ : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (p : ℝ) :
    weighed ρ i p = (diagonal fun k => (scale i (ρ i i).re p k : ℂ))ᴴ * ρ * diagonal fun k => (scale i (ρ i i).re p k : ℂ) := by
  ext a b
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, weighed, of_apply]
  simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]; push_cast; ring

/-- **A new chance `p` for the state `i`** keeps a density matrix one, and the state gets that chance. -/
theorem weighed_right {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.PosSemidef) (h1 : ρ.trace = 1) {i : Fin n} (h0 : 0 < (ρ i i).re) (h0' : (ρ i i).re < 1) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) : (weighed ρ i p).PosSemidef ∧ (weighed ρ i p).trace = 1 ∧ weighed ρ i p i i = p := by
  have real (k : Fin n) : ρ k k = ((ρ k k).re : ℂ) := by have := h.1.apply k k; rw [Complex.star_def, Complex.conj_eq_iff_re] at this; exact this.symm
  have hd (k : Fin n) : weighed ρ i p k k = (((ρ k k).re * if k = i then p / (ρ i i).re else (1 - p) / (1 - (ρ i i).re) : ℝ) : ℂ) := by
    rw [weighed, of_apply, scale, Real.mul_self_sqrt (by split_ifs; exacts [div_nonneg hp h0.le, div_nonneg (by linarith) (by linarith)]), real k]; push_cast; simp
  have hi : weighed ρ i p i i = p := by rw [hd, ite_eq_left rfl, mul_div_cancel₀ _ h0.ne']
  refine ⟨by rw [weighed_eq]; exact h.conjTranspose_mul_mul_same _, ?_, hi⟩
  have others : ∑ k ∈ univ.erase i, (ρ k k).re = 1 - (ρ i i).re := by
    have := congrArg Complex.re h1
    rw [trace, Complex.re_sum, ← add_sum_erase _ _ (mem_univ i)] at this
    simp only [diag_apply, Complex.one_re] at this; linarith
  rw [trace, ← add_sum_erase _ _ (mem_univ i), diag_apply, hi]
  have : ∑ k ∈ univ.erase i, (weighed ρ i p).diag k = (((1 - (ρ i i).re) * ((1 - p) / (1 - (ρ i i).re)) : ℝ) : ℂ) := by
    rw [← others, sum_mul, Complex.ofReal_sum]
    exact sum_congr rfl fun k hk => by rw [diag_apply, hd, ite_eq_right (ne_of_mem_erase hk), others]
  rw [this, mul_div_cancel₀ _ (by linarith)]; push_cast; ring

/-- **A pure state stays pure.** -/
theorem weighed_pure (ψ : Fin n → ℂ) (i : Fin n) (p : ℝ) : ∃ φ : Fin n → ℂ, weighed (of fun a b => ψ a * conj (ψ b)) i p = of fun a b => φ a * conj (φ b) := by
  refine ⟨fun a => ψ a * (scale i ((of fun a b => ψ a * conj (ψ b)) i i).re p a : ℝ), ?_⟩
  ext a b
  simp only [weighed, of_apply, map_mul, Complex.conj_ofReal]; push_cast; ring

/-- `unread`, for states `a` and `b` that are the same if they give one result. -/
def unread {β : Type*} [DecidableEq β] (result : Fin n → β) (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := of fun a b => if result a = result b then ρ a b else 0

/-- **Leaving out what lies between two results is a measurement that nobody reads**: `Σ P ρ P` over the results, with the projectors `P`. So a density matrix stays one. -/
theorem unread_right {β : Type*} [DecidableEq β] [Fintype β] (result : Fin n → β) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    let P := fun r => diagonal fun a => if result a = r then (1 : ℂ) else 0
    unread result ρ = ∑ r, (P r)ᴴ * ρ * P r ∧ (unread result ρ).trace = ρ.trace ∧ (ρ.PosSemidef → (unread result ρ).PosSemidef) := by
  intro P
  have e : unread result ρ = ∑ r, (P r)ᴴ * ρ * P r := by
    ext a b
    rw [Matrix.sum_apply]
    simp only [P, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply, unread, of_apply, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  refine ⟨e, sum_congr rfl fun a _ => by simp [unread], fun h => ?_⟩
  rw [e]
  exact posSemidef_sum _ fun r _ => h.conjTranspose_mul_mul_same _

end weigh

/-! ### Two qubits -/

/-- `m` in `concurrence`, from the square root of the state: both qubits turned over, with the signs −1, 1, 1 and −1. -/
noncomputable def turnedOver (s : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  of fun a b => ∑ p, ![-1, 1, 1, -1] p * (s p a * s (Fin.rev p) b)

/-- **For a pure state the formula gives `2|ψ₀₀ψ₁₁ − ψ₀₁ψ₁₀|`.** A pure state is its own square root, and `m†m` is this number squared times the projector on one state: so `m` has one
singular value that is not 0, and the code takes the sum of the others from it. -/
theorem concurrence_pure (ψ : Fin 4 → ℂ) (h : ∑ a, ‖ψ a‖ ^ 2 = 1) : let s := of fun a b => ψ a * conj (ψ b); let m := turnedOver s
    s * s = s ∧ mᴴ * m = (((2 * ‖ψ 0 * ψ 3 - ψ 1 * ψ 2‖) ^ 2 : ℝ) : ℂ) • of fun a b => ψ a * conj (ψ b) := by
  intro s m
  have h' : ∑ a, conj (ψ a) * ψ a = 1 := by
    rw [← Complex.ofReal_one, ← h, Complex.ofReal_sum]
    exact sum_congr rfl fun a _ => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set τ := ψ 0 * ψ 3 - ψ 1 * ψ 2 with hτ
  have hm (a b : Fin 4) : m a b = -2 * τ * (conj (ψ a) * conj (ψ b)) := by
    simp only [m, s, turnedOver, of_apply, Fin.sum_univ_four, hτ]
    simp only [show Fin.rev (0 : Fin 4) = 3 from rfl, show Fin.rev (1 : Fin 4) = 2 from rfl, show Fin.rev (2 : Fin 4) = 1 from rfl, show Fin.rev (3 : Fin 4) = 0 from rfl]
    simp; ring
  have hn : conj τ * τ = ((‖τ‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  constructor
  · ext a b
    rw [Matrix.mul_apply, sum_congr rfl fun c _ => show s a c * s c b = ψ a * conj (ψ b) * (conj (ψ c) * ψ c) by simp only [s, of_apply]; ring, ← mul_sum, h', mul_one]; rfl
  · ext a b
    rw [Matrix.mul_apply, sum_congr rfl fun c _ => show mᴴ a c * m c b = 4 * (conj τ * τ) * (ψ a * conj (ψ b)) * (conj (ψ c) * ψ c) by
      rw [conjTranspose_apply, hm, hm]; simp; ring, ← mul_sum, h', hn]
    simp only [Matrix.smul_apply, of_apply, smul_eq_mul]; push_cast; ring

end QMKitChecks.Pulling
