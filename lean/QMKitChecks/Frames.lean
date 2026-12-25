/-
A quantum reference frame, the evolution of a small system through its levels, and Ramsey's two pulses: `python/qmkit/frames.py`, `matrix.py` and `qubit.py`,
and the same in `js/qmkit.js`.
-/
import QMKitChecks.Density
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Seen from a particle, and evolved through the levels

* `seen_from`, `seen_place` : `frames.change` puts the amplitude of `x_A`, `x_B` where `q_C = −x_A` and `q_B = x_B − x_A`, on the ring that the grid is.
* `change_three`, `change_undone` : applied three times it gives the state back, so twice more undoes it. `norm_kept`, `distances_kept` : it loses nothing, and
  every distance between two of the three bodies stays as likely as it was.
* `purity_either`, `purity_between`, `purity_product` : `frames.purity` is the same for both particles, between `1/n` and 1, and 1 for a product.
* `evolve_eq`, `evolve_keeps` : `matrix.evolve` is `e^{−iHt/ħ}`, for any levels and states that make up `H`, and keeps the norm.
* `fixed_eq`, `fixed_same` : `_fix_phase` changes a state by a phase alone, makes the entry that it picks real and positive, and gives the same for a state with
  any phase.
* `ramsey_eq` : `qubit.ramsey` is what `rotate` gives for a pulse, a free turn and a pulse.

Not here: how `eigh` finds the levels, which is LAPACK's work in Python.
-/

namespace QMKitChecks.Frames

open Matrix Finset
open scoped ComplexConjugate

/-! ### Jumping onto a particle -/

section
variable {n : ℕ}

/-- `change(psi)`: the entry `[b, c]` is `psi[(-c) % n, (b - c + n // 2) % n]`. A place on the grid is a number mod `n`, and `place(i) = i − n/2`. -/
def change (ψ : ZMod n → ZMod n → ℂ) (b c : ZMod n) : ℂ := ψ (-c) (b - c + (n / 2 : ℕ))

/-- The position of the grid point `i` in steps, on the ring. -/
def place (i : ZMod n) : ZMod n := i - (n / 2 : ℕ)

/-- Where the state of `x_A`, `x_B` goes. -/
def onto : ZMod n × ZMod n ≃ ZMod n × ZMod n where
  toFun p := (p.2 - p.1 - (n / 2 : ℕ), -p.1)
  invFun p := (-p.2, p.1 - p.2 + (n / 2 : ℕ))
  left_inv p := by ext <;> simp only [] <;> ring
  right_inv p := by ext <;> simp only [] <;> ring

theorem change_onto (ψ : ZMod n → ZMod n → ℂ) (p : ZMod n × ZMod n) : change ψ (onto p).1 (onto p).2 = ψ p.1 p.2 := by
  simp only [change, onto, Equiv.coe_fn_mk]; congr 1 <;> ring

theorem whole_turn (hn : Even n) : ((n / 2 : ℕ) : ZMod n) + (n / 2 : ℕ) = 0 := by
  obtain ⟨k, hk⟩ := hn
  rw [← Nat.cast_add, show n / 2 + n / 2 = n by omega, ZMod.natCast_self]

/-- **What the amplitude is taken from**: B at `q_B` and the laboratory at `q_C`, seen from A, was A at `x_A = −q_C` and B at `x_B = q_B − q_C`. The side has to
be even for that. -/
theorem seen_from (hn : Even n) (ψ : ZMod n → ZMod n → ℂ) (b c : ZMod n) :
    ∃ a b' : ZMod n, change ψ b c = ψ a b' ∧ place a = -place c ∧ place b' = place b - place c := by
  have h := whole_turn hn
  refine ⟨-c, b - c + (n / 2 : ℕ), rfl, ?_, ?_⟩
  · simp only [place]; linear_combination -h
  · simp only [place]; ring

/-- **Where it goes**: the state with A at `x_A` and B at `x_B` becomes the one with B at `x_B − x_A` and the laboratory at `−x_A`. -/
theorem seen_place (hn : Even n) (p : ZMod n × ZMod n) : place (onto p).1 = place p.2 - place p.1 ∧ place (onto p).2 = -place p.1 := by
  have h := whole_turn hn
  constructor
  · simp only [place, onto, Equiv.coe_fn_mk]; linear_combination -h
  · simp only [place, onto, Equiv.coe_fn_mk]; linear_combination -h

/-- **From A to B to C and back**: three jumps give the state again. -/
theorem change_three (ψ : ZMod n → ZMod n → ℂ) : change (change (change ψ)) = ψ := by
  funext b c; simp only [change]; congr 1 <;> ring

/-- So one jump is undone by two more: no two states are taken to the same one, and every state is reached. -/
theorem change_undone : Function.Bijective (change (n := n)) :=
  Function.bijective_iff_has_inverse.2 ⟨fun ψ => change (change ψ), change_three, change_three⟩

variable [NeZero n]

/-- Whatever is summed over the new state may be summed over the old one. -/
theorem sum_seen (ψ : ZMod n → ZMod n → ℂ) (F : ZMod n → ZMod n → ℂ → ℝ) : ∑ b, ∑ c, F b c (change ψ b c) = ∑ a, ∑ b, F (onto (a, b)).1 (onto (a,
    b)).2 (ψ a b) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type' (f := fun a b => F (onto (a, b)).1 (onto (a, b)).2 (ψ a b)), ← Equiv.sum_comp onto]
  exact sum_congr rfl fun p _ => by rw [change_onto]

/-- **Nothing is lost.** -/
theorem norm_kept (ψ : ZMod n → ZMod n → ℂ) : ∑ b, ∑ c, ‖change ψ b c‖ ^ 2 = ∑ a, ∑ b, ‖ψ a b‖ ^ 2 := sum_seen ψ fun _ _ z => ‖z‖ ^ 2

/-- **Every distance is as likely as before**: the mean of anything that depends on the distances from A to B, from A to C and from C to B alone. In the
laboratory's frame C is at 0, in A's frame A is. -/
theorem distances_kept (hn : Even n) (ψ : ZMod n → ZMod n → ℂ) (F : ZMod n → ZMod n → ZMod n → ℝ) :
    ∑ b, ∑ c, ‖change ψ b c‖ ^ 2 * F (place b) (place c) (place b - place c) = ∑ a, ∑ b, ‖ψ a b‖ ^ 2 * F (place b - place a) (-place a) (place b) := by
  rw [sum_seen ψ fun b c z => ‖z‖ ^ 2 * F (place b) (place c) (place b - place c)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  obtain ⟨h1, h2⟩ := seen_place hn (a, b)
  rw [h1, h2]; congr 2; ring
end

/-! ### Purity -/

/-- `purity(psi)`. -/
noncomputable def purity {n : ℕ} (ψ : Matrix (Fin n) (Fin n) ℂ) : ℝ := (∑ i, ∑ j, ‖(ψ * ψᴴ) i j‖ ^ 2) / (∑ i, ∑ j, ‖ψ i j‖ ^ 2) ^ 2

section
open scoped ComplexOrder
variable {n : ℕ}

theorem trace_total (ψ : Matrix (Fin n) (Fin n) ℂ) : (ψ * ψᴴ).trace.re = ∑ i, ∑ j, ‖ψ i j‖ ^ 2 := by
  rw [Matrix.trace, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  exact sum_congr rfl fun j _ => by rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- It is the purity of the density matrix of the first particle. -/
theorem purity_first (ψ : Matrix (Fin n) (Fin n) ℂ) : purity ψ = Density.purity (ψ * ψᴴ) := by
  have e (i j : Fin n) : ‖Density.whole (ψ * ψᴴ) i j‖ ^ 2 = 1 / (∑ i, ∑ j, ‖ψ i j‖ ^ 2) ^ 2 * ‖(ψ * ψᴴ) i j‖ ^ 2 := by
    rw [Density.whole, trace_total, Matrix.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, one_pow]
  simp only [Density.purity, e, ← mul_sum, purity]; ring

theorem squares_trace (ψ : Matrix (Fin n) (Fin n) ℂ) : ((∑ i, ∑ j, ‖(ψ * ψᴴ) i j‖ ^ 2 : ℝ) : ℂ) = (ψ * ψᴴ * (ψ * ψᴴ)).trace := by
  have h : (ψ * ψᴴ)ᴴ = ψ * ψᴴ := by simp
  rw [Matrix.trace, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  have : (ψ * ψᴴ) j i = star ((ψ * ψᴴ) i j) := by rw [← conjTranspose_apply, h]
  rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Either particle is as pure as the other**: the state with its two particles exchanged has the same purity. -/
theorem purity_either (ψ : Matrix (Fin n) (Fin n) ℂ) : purity ψᵀ = purity ψ := by
  have h1 : ∑ i, ∑ j, ‖ψᵀ i j‖ ^ 2 = ∑ i, ∑ j, ‖ψ i j‖ ^ 2 := by rw [sum_comm]; rfl
  have h2 : ∑ i, ∑ j, ‖(ψᵀ * ψᵀᴴ) i j‖ ^ 2 = ∑ i, ∑ j, ‖(ψ * ψᴴ) i j‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [squares_trace, squares_trace]
    have e : ψᵀ * ψᵀᴴ = (ψᴴ * ψ)ᵀ := by rw [Matrix.transpose_mul]; rfl
    rw [e, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [purity, purity, h1, h2]

/-- **Between `1/n` and 1.** -/
theorem purity_between (ψ : Matrix (Fin n) (Fin n) ℂ) (h : 0 < ∑ i, ∑ j, ‖ψ i j‖ ^ 2) : 1 / (n : ℝ) ≤ purity ψ ∧ purity ψ ≤ 1 := by
  have hs := posSemidef_self_mul_conjTranspose ψ
  have ht : 0 < (ψ * ψᴴ).trace.re := by rw [trace_total]; exact h
  rw [purity_first]
  exact ⟨Density.purity_ge hs ht, Density.purity_le hs ht⟩

/-- **1 for a product**, where neither particle knows of the other. -/
theorem purity_product (u v : Fin n → ℂ) (hu : 0 < ∑ i, ‖u i‖ ^ 2) (hv : 0 < ∑ i, ‖v i‖ ^ 2) : purity (of fun i j => u i * v j) = 1 := by
  have h1 : ∑ i, ∑ j, ‖(of fun i j => u i * v j : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 = (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
    rw [sum_mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [of_apply, norm_mul, mul_pow]
  have h2 (i j : Fin n) : ((of fun i j => u i * v j : Matrix (Fin n) (Fin n) ℂ) * (of fun i j => u i * v j)ᴴ) i j = u i * conj (u j) * (∑ k,
    ‖v k‖ ^ 2 : ℝ) := by
    rw [Matrix.mul_apply, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [conjTranspose_apply, of_apply, of_apply, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def, map_mul]; ring
  have h3 : ∑ i, ∑ j, ‖u i * conj (u j) * (∑ k, ‖v k‖ ^ 2 : ℝ)‖ ^ 2 = ((∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2) ^ 2 := by
    have e (i j : Fin n) : ‖u i * conj (u j) * (∑ k, ‖v k‖ ^ 2 : ℝ)‖ ^ 2 = ‖u i‖ ^ 2 * ‖u j‖ ^ 2 * (∑ k, ‖v k‖ ^ 2) ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    simp only [e, ← sum_mul, ← mul_sum]; ring
  rw [purity, h1]; simp only [h2]; rw [h3]
  exact div_self (by positivity)
end

/-! ### Through the levels -/

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `matrix.evolve(H, psi, t, hbar)`, from what `eigh` gives: `(phases * (vectors.conj().T @ psi)) @ vectors.T`. -/
noncomputable def evolve (values : ι → ℝ) (V : Matrix ι ι ℂ) (ψ : ι → ℂ) (t hbar : ℝ) (i : ι) : ℂ :=
  ∑ k, Complex.exp (-(1 * Complex.I) * (t * values k : ℝ) / hbar) * (Vᴴ *ᵥ ψ) k * V i k

/-- **`evolve` is the exponential**: with any levels and any orthonormal states that solve `HV = V·diag(values)`, which is what `eigh` promises. -/
theorem evolve_eq {H V : Matrix ι ι ℂ} {values : ι → ℝ} (hV : Vᴴ * V = 1) (hH : H * V = V * diagonal fun k => (values k : ℂ)) (ψ : ι → ℂ) (t hbar : ℝ) :
    evolve values V ψ t hbar = NormedSpace.exp ((-(Complex.I * t / hbar)) • H) *ᵥ ψ := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have hu : IsUnit V := ⟨⟨V, Vᴴ, hV', hV⟩, rfl⟩
  have hi : V⁻¹ = Vᴴ := inv_eq_left_inv hV
  have e : (-(Complex.I * t / hbar)) • H = V * diagonal (fun k => -(Complex.I * t / hbar) * (values k : ℂ)) * V⁻¹ := by
    have h1 : H = V * (diagonal fun k => (values k : ℂ)) * Vᴴ := by rw [← hH, Matrix.mul_assoc, hV', Matrix.mul_one]
    have h2 : (diagonal fun k => -(Complex.I * t / hbar) * (values k : ℂ)) = (-(Complex.I * t / hbar)) • diagonal fun k => (values k : ℂ) := by
      rw [← diagonal_smul]; rfl
    rw [hi, h2, Matrix.mul_smul, Matrix.smul_mul, ← h1]
  rw [e, exp_conj _ _ hu, exp_diagonal, hi, ← mulVec_mulVec, ← mulVec_mulVec]
  funext i
  rw [evolve, mulVec, dotProduct]
  refine sum_congr rfl fun k _ => ?_
  rw [mulVec_diagonal, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, mul_comm (V i k)]
  congr 3; push_cast; ring

/-- **The norm stays what it was.** -/
theorem evolve_keeps {V : Matrix ι ι ℂ} (values : ι → ℝ) (hV : Vᴴ * V = 1) (ψ : ι → ℂ) (t hbar : ℝ) :
    ∑ i, ‖evolve values V ψ t hbar i‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have iso {W : Matrix ι ι ℂ} (hW : Wᴴ * W = 1) (u : ι → ℂ) : ∑ i, ‖(W *ᵥ u) i‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
    have h (u : ι → ℂ) : ((∑ i, ‖u i‖ ^ 2 : ℝ) : ℂ) = star u ⬝ᵥ u := by
      rw [dotProduct, Complex.ofReal_sum]
      exact sum_congr rfl fun i _ => by rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]; rfl
    apply Complex.ofReal_injective
    rw [h, h, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hW, one_mulVec]
  have e : evolve values V ψ t hbar = V *ᵥ fun k => Complex.exp (((-(t * values k / hbar) : ℝ) : ℂ) * Complex.I) * (Vᴴ *ᵥ ψ) k := by
    funext i
    rw [evolve, mulVec, dotProduct]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_comm (V i k)]; congr 3; push_cast; ring
  rw [e, iso hV]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact iso (by rw [conjTranspose_conjTranspose]; exact hV') ψ
end

/-! ### The phase of an eigenvector -/

section
variable {n : ℕ}

/-- `_fix_phase` for one column, with `lead` for the entry that it picks. -/
noncomputable def turned (v : Fin n → ℂ) (lead : Fin n) (i : Fin n) : ℂ := v i * (conj (v lead) / ‖v lead‖)

/-- The entry `first` is the first whose size is above `1 − alike` of the largest, as `np.argmax` finds it. -/
def Picks (alike : ℝ) (v : Fin n → ℂ) (first : Fin n) : Prop := (∀ j, (1 - alike) * ‖v j‖ < ‖v first‖) ∧ ∀ i < first, ∃ j, ‖v i‖ ≤ (1 - alike) * ‖v j‖

/-- There is one and only one such entry, unless the state is 0. -/
theorem picks_one {alike : ℝ} (h0 : 0 < alike) (h1 : alike < 1) {v : Fin n → ℂ} (hv : v ≠ 0) : ∃! first, Picks alike v first := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  obtain ⟨m, _, hm⟩ := exists_max_image univ (fun i => ‖v i‖) ⟨k, mem_univ k⟩
  have hmp : 0 < ‖v m‖ := (norm_pos_iff.2 hk).trans_le (hm k (mem_univ k))
  have hne : (univ.filter fun i => ∀ j, (1 - alike) * ‖v j‖ < ‖v i‖).Nonempty :=
    ⟨m, mem_filter.2 ⟨mem_univ m, fun j => by nlinarith [hm j (mem_univ j), norm_nonneg (v j)]⟩⟩
  refine ⟨_, ⟨(mem_filter.1 (min'_mem _ hne)).2, fun i hi => ?_⟩, fun f hf => ?_⟩
  · by_contra h
    push Not at h
    exact absurd (min'_le _ i (mem_filter.2 ⟨mem_univ i, h⟩)) (not_le.2 hi)
  · refine le_antisymm (le_of_not_gt fun h => ?_) (min'_le _ f (mem_filter.2 ⟨mem_univ f, hf.1⟩))
    obtain ⟨j, hj⟩ := hf.2 _ h
    exact absurd ((mem_filter.1 (min'_mem _ hne)).2 j) (not_lt.2 hj)

theorem picks_ne {alike : ℝ} (h1 : alike < 1) {v : Fin n → ℂ} {first : Fin n} (h : Picks alike v first) : v first ≠ 0 := by
  have := h.1 first
  have h2 : 0 ≤ (1 - alike) * ‖v first‖ := mul_nonneg (by linarith) (norm_nonneg _)
  exact norm_pos_iff.1 (by linarith)

/-- **Only the phase changes**: the state times one number of the size 1, after which the entry that was picked is real and above 0. -/
theorem fixed_eq {alike : ℝ} (h1 : alike < 1) {v : Fin n → ℂ} {first : Fin n} (h : Picks alike v first) :
    (∃ u : ℂ, ‖u‖ = 1 ∧ turned v first = u • v) ∧ turned v first first = ‖v first‖ ∧ 0 < ‖v first‖ := by
  have h0 := picks_ne h1 h
  have hp : (‖v first‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h0).ne'
  refine ⟨⟨conj (v first) / ‖v first‖, ?_, ?_⟩, ?_, norm_pos_iff.2 h0⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm, div_self (norm_pos_iff.2 h0).ne']
  · funext i; simp only [turned, Pi.smul_apply, smul_eq_mul]; ring
  · rw [turned, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, div_eq_iff hp]; push_cast; ring

/-- **So it does not matter with which phase the state came.** -/
theorem fixed_same (alike : ℝ) (v : Fin n → ℂ) {u : ℂ} (hu : ‖u‖ = 1) (first : Fin n) : (Picks alike (u • v) first ↔ Picks alike v first) ∧
    turned (u • v) first = turned v first := by
  have e (i : Fin n) : ‖(u • v) i‖ = ‖v i‖ := by rw [Pi.smul_apply, norm_smul, hu, one_mul]
  refine ⟨by simp only [Picks, e], ?_⟩
  funext i
  have h : u * conj u = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  simp only [turned, e]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  linear_combination (v i * conj (v first) / ‖v first‖) * h
end

/-! ### Ramsey's two pulses -/

/-- `rotate(v, omega, delta, phase, t)`. -/
noncomputable def rotate (v : ℝ × ℝ × ℝ) (omega delta phase t : ℝ) : ℝ × ℝ × ℝ :=
  let w := √(omega ^ 2 + delta ^ 2)
  if w = 0 then v else
    let ax := omega * Real.cos phase / w
    let ay := omega * Real.sin phase / w
    let az := delta / w
    let c := Real.cos (w * t)
    let s := Real.sin (w * t)
    let d := (ax * v.1 + ay * v.2.1 + az * v.2.2) * (1 - c)
    (v.1 * c + (ay * v.2.2 - az * v.2.1) * s + ax * d, v.2.1 * c + (az * v.1 - ax * v.2.2) * s + ay * d, v.2.2 * c + (ax * v.2.1 - ay * v.1) * s + az * d)

/-- `p1(v)`. -/
noncomputable def p1 (v : ℝ × ℝ × ℝ) : ℝ := (1 - v.2.2) / 2

/-- `ramsey(omega, delta, wait)`. -/
noncomputable def ramsey (omega delta wait : ℝ) : ℝ :=
  let w := √(omega ^ 2 + delta ^ 2)
  let half := w * Real.pi / (4 * omega)
  let turn := delta * wait / 2
  let inner := Real.cos turn * Real.cos half - delta / w * Real.sin turn * Real.sin half
  (2 * omega / w * Real.sin half * inner) ^ 2

/-- With the drive off the arrow turns about z by `delta·t`. -/
theorem free_turn (v : ℝ × ℝ × ℝ) (delta t : ℝ) :
    rotate v 0 delta 0 t = (v.1 * Real.cos (delta * t) - v.2.1 * Real.sin (delta * t), v.2.1 * Real.cos (delta * t) + v.1 * Real.sin (delta * t), v.2.2) := by
  have hw : √((0 : ℝ) ^ 2 + delta ^ 2) = |delta| := by rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  simp only [rotate, hw]
  by_cases h : delta = 0
  · subst h; simp
  · rw [ite_eq_right (abs_ne_zero.2 h)]
    rcases abs_choice delta with e | e <;> rw [e]
    · rw [div_self h]; ext <;> simp <;> ring
    · have e1 : delta / -delta = -1 := by field_simp
      rw [e1, neg_mul, Real.cos_neg, Real.sin_neg]; ext <;> simp <;> ring

/-- **`ramsey`**: a pulse of the length `π/2Ω` about x, a wait with the drive off, and the same pulse again, from the pole on. -/
theorem ramsey_eq {omega : ℝ} (ho : 0 < omega) (delta wait : ℝ) :
    ramsey omega delta wait = p1 (rotate (rotate (rotate (0, 0, 1) omega delta 0 (Real.pi / (2 * omega))) 0 delta 0 wait) omega delta 0 (Real.pi / (2 *
      omega))) := by
  have hw : 0 < √(omega ^ 2 + delta ^ 2) := by positivity
  have hw2 := Real.sq_sqrt (by positivity : 0 ≤ omega ^ 2 + delta ^ 2)
  rw [free_turn]
  simp only [rotate, ramsey, p1]
  set w := √(omega ^ 2 + delta ^ 2)
  rw [show w * (Real.pi / (2 * omega)) = 2 * (w * Real.pi / (4 * omega)) by field_simp; ring, show delta * wait = 2 * (delta * wait / 2) by ring]
  simp only [ite_eq_right hw.ne', Real.cos_zero, Real.sin_zero, mul_one, mul_zero, zero_div, zero_mul, add_zero, zero_add, sub_zero]
  have hpq : (omega / w) ^ 2 + (delta / w) ^ 2 = 1 := by field_simp; linarith
  have hCS := Real.cos_sq_add_sin_sq (w * Real.pi / (4 * omega))
  have hab := Real.cos_sq_add_sin_sq (delta * wait / 2)
  rw [Real.cos_two_mul', Real.sin_two_mul, Real.cos_two_mul', Real.sin_two_mul, show 2 * omega / w = 2 * (omega / w) by ring, show 2 * (delta * wait / 2) /
    2 = delta * wait / 2 by ring]
  generalize omega / w = p at *
  generalize delta / w = q at *
  generalize Real.cos (w * Real.pi / (4 * omega)) = C at *
  generalize Real.sin (w * Real.pi / (4 * omega)) = S at *
  generalize Real.cos (delta * wait / 2) = a at *
  generalize Real.sin (delta * wait / 2) = b at *
  linear_combination (-(-(C^4*a^2*q^2 - C^4*b^2*q^2 - 8*C^3*S*a*b*q - 2*C^2*S^2*a^2*q^2 + 4*C^2*S^2*a^2 + 2*C^2*S^2*b^2*q^2 + 4*C^2*S^2*b^2 - 2*C^2*a^2*q^2 +
    2*C^2*b^2*q^2 - 8*C*S^3*a*b*q + 8*C*S*a*b*q + S^4*a^2*q^2 + 7*S^4*b^2*q^2 + 2*S^2*a^2*q^2 - 2*S^2*b^2*q^2 + a^2*q^2 - b^2*q^2)/2)) * hpq + (-((q - 1)*(q +
    1)*(C^2*a^2*q^2 - C^2*b^2*q^2 - C^2*q^2 + C^2 - 8*C*S*a*b*q - 3*S^2*a^2*q^2 + 4*S^2*a^2 + 3*S^2*b^2*q^2 + 4*S^2*b^2 + 3*S^2*q^2 - 3*S^2 - a^2*q^2 +
    b^2*q^2 + q^2 + 1)/2)) * hCS + (-(2*S^2*(q - 1)*(q + 1)*(S^2*q^2 - S^2 + 1))) * hab

end QMKitChecks.Frames
