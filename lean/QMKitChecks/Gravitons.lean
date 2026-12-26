/-
Gravitons without a mass and with one, a scalar field besides, and how they make bodies pull at each other. For `demos/parts/universe-dark.js` and docs/universe.md.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Gravitons

A faint wave of gravity is a matrix `H` with one index up and one down, `h^μ_ν`, so no metric has to be written. Its wave vector is `q^μ` and, with the index down, `p_μ`; `Q = q p` is the
matrix of both and `a = p · q` the square `E² − k²`. `free` is the Lagrangian of such a wave to second order, with the mass term of Fierz and Pauli. That Einstein's action gives it, and
Brans and Dicke's the term with `s` in `Scalar`, is expanded in `tests/symbolic/universe-dark.py`, not here.

* `free_add` : what has to be 0 for the action to stand still is `push H − ½κ T`. `push_moved` : for a wave without a mass, other coordinates change nothing.
* `heavy_iff`, `five_states`, `two_states` : a graviton with a mass is a wave without trace that has no part along `q`, with `E² − k² = m²`, and has five states. Without a mass it has two.
* `light_pull`, `heavy_pull` : **how two bodies pull at each other**, whatever the coordinates, in any number of dimensions. `newton` : at rest that is `−4πGMM'/k²`, Newton's law, which
  `PlanckLine.yukawa_wave` turns into `−GMM'/r`. `heavy_newton` : with a mass and the same `G` in the action it is 4/3 of that at distances far below `1/m`, however small the mass.
* `fast_same` : what has no trace, as light and all that is nearly as fast, is pulled alike by a graviton with a mass and without. So each copy that extra dimensions bring counts once.
* `scalar_pull`, `scalar_rest`, `scalar_fast` : Brans and Dicke's field makes the pull at rest stronger by `1 + 1/(2ω + 3)`, and does nothing for what is that fast.
-/

namespace QMKitChecks.Gravitons

open Matrix Real Filter Topology

section Waves

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A wave's Lagrangian: `½a(h·h − h²) − (qh)·(qh) + (qhq)h − ½m²(h·h − h²)`, with `h` alone for the trace. -/
noncomputable def free (Q : Matrix ι ι ℝ) (a m2 : ℝ) (H : Matrix ι ι ℝ) : ℝ :=
  a * (trace (H * H) - trace H ^ 2) / 2 - trace (Q * H * H) + trace (Q * H) * trace H - m2 * (trace (H * H) - trace H ^ 2) / 2

/-- What its equation says is there. -/
noncomputable def push (Q : Matrix ι ι ℝ) (a m2 : ℝ) (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (a - m2) • (H - trace H • 1) - (Q * H + H * Q) + trace (Q * H) • 1 + trace H • Q

/-- **The equation belongs to the Lagrangian**: a small change `K` changes it by `tr (push H · K)`, to first order. With `−½κ tr (H T)` for what meets matter, `push H = ½κ T`. -/
theorem free_add (Q : Matrix ι ι ℝ) (a m2 : ℝ) (H K : Matrix ι ι ℝ) :
    free Q a m2 (H + K) = free Q a m2 H + trace (push Q a m2 H * K) + free Q a m2 K := by
  have h1 : trace (K * H) = trace (H * K) := trace_mul_comm K H
  have h2 : trace (Q * K * H) = trace (H * Q * K) := by rw [trace_mul_comm, ← Matrix.mul_assoc]
  simp only [free, push, mul_add, add_mul, sub_mul, smul_mul_assoc, one_mul, trace_add, trace_sub, trace_smul, smul_eq_mul, h1, h2]
  ring

theorem push_symm (Q : Matrix ι ι ℝ) (a m2 : ℝ) (H K : Matrix ι ι ℝ) : trace (push Q a m2 H * K) = trace (H * push Q a m2 K) := by
  have h1 : trace (H * (K * Q)) = trace (Q * H * K) := by rw [← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have h2 : trace (H * (Q * K)) = trace (H * Q * K) := by rw [Matrix.mul_assoc]
  have h3 : trace (H * Q) = trace (Q * H) := trace_mul_comm H Q
  simp only [push, mul_add, add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, trace_add, trace_sub, trace_smul, smul_eq_mul, h1, h2, h3]
  ring

/-- `q^μ q_ν`. -/
def both (q p : ι → ℝ) : Matrix ι ι ℝ := vecMulVec q p

omit [DecidableEq ι] in
lemma both_trace (q p : ι → ℝ) : trace (both q p) = p ⬝ᵥ q := by simp [both, trace_vecMulVec, dotProduct_comm]
omit [DecidableEq ι] in
lemma both_mul (q p : ι → ℝ) (H : Matrix ι ι ℝ) : both q p * H = vecMulVec q (p ᵥ* H) := vecMulVec_mul ..
omit [DecidableEq ι] in
lemma mul_both (q p : ι → ℝ) (H : Matrix ι ι ℝ) : H * both q p = vecMulVec (H *ᵥ q) p := mul_vecMulVec ..
omit [DecidableEq ι] in
lemma vec_both (q p v : ι → ℝ) : v ᵥ* both q p = (v ⬝ᵥ q) • p := by rw [both, vecMul_vecMulVec]
omit [DecidableEq ι] in
lemma both_vec (q p v : ι → ℝ) : both q p *ᵥ v = (p ⬝ᵥ v) • q := by rw [both, vecMulVec_mulVec, op_smul_eq_smul]

/-- What other coordinates add to a wave: `ξ^μ q_ν + q^μ ξ_ν`, with `x` for `ξ` with the index down. -/
def moved (q p ξ x : ι → ℝ) : Matrix ι ι ℝ := vecMulVec ξ p + vecMulVec q x

/-- **Other coordinates change nothing** for a graviton without a mass. -/
theorem push_moved (q p ξ x : ι → ℝ) (h : p ⬝ᵥ ξ = x ⬝ᵥ q) : push (both q p) (p ⬝ᵥ q) 0 (moved q p ξ x) = 0 := by
  have t : trace (moved q p ξ x) = 2 * (x ⬝ᵥ q) := by simp [moved, trace_vecMulVec, dotProduct_comm ξ p, dotProduct_comm q x, h]; ring
  have l : both q p * moved q p ξ x = (x ⬝ᵥ q) • both q p + (p ⬝ᵥ q) • vecMulVec q x := by
    simp only [both, moved, mul_add, vecMulVec_mul_vecMulVec, h, vecMulVec_smul]
  have r : moved q p ξ x * both q p = (p ⬝ᵥ q) • vecMulVec ξ p + (x ⬝ᵥ q) • both q p := by
    simp only [both, moved, add_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have s : trace (both q p * moved q p ξ x) = 2 * ((p ⬝ᵥ q) * (x ⬝ᵥ q)) := by
    rw [l, trace_add, trace_smul, trace_smul, both_trace, trace_vecMulVec, dotProduct_comm q x, smul_eq_mul, smul_eq_mul]; ring
  rw [push, t, s, l, r, moved]
  module

/-- So the Lagrangian doesn't change either. -/
theorem free_moved (q p ξ x : ι → ℝ) (h : p ⬝ᵥ ξ = x ⬝ᵥ q) (H : Matrix ι ι ℝ) : free (both q p) (p ⬝ᵥ q) 0 (H + moved q p ξ x) = free (both q p) (p ⬝ᵥ q) 0 H := by
  have z := push_moved q p ξ x h
  have two : free (both q p) (p ⬝ᵥ q) 0 (moved q p ξ x) = 0 := by
    have e := free_add (both q p) (p ⬝ᵥ q) 0 (moved q p ξ x) (moved q p ξ x)
    rw [z, zero_mul, trace_zero] at e
    have d : free (both q p) (p ⬝ᵥ q) 0 (moved q p ξ x + moved q p ξ x) = 4 * free (both q p) (p ⬝ᵥ q) 0 (moved q p ξ x) := by
      rw [← two_smul ℝ (moved q p ξ x)]
      simp only [free, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]; ring
    linarith
  rw [free_add, push_symm, z, mul_zero, trace_zero, two, add_zero, add_zero]

/-- **What a free graviton with a mass is**: a wave without a trace and with nothing along its way, and `E² − k² = m²`. -/
theorem heavy_iff [Nontrivial ι] (q p : ι → ℝ) {m2 : ℝ} (hm : m2 ≠ 0) (H : Matrix ι ι ℝ) :
    push (both q p) (p ⬝ᵥ q) m2 H = 0 ↔ trace H = 0 ∧ p ᵥ* H = 0 ∧ H *ᵥ q = 0 ∧ (p ⬝ᵥ q - m2) • H = 0 := by
  have tq : trace (both q p * H) = p ᵥ* H ⬝ᵥ q := by rw [both_mul, trace_vecMulVec, dotProduct_comm]
  constructor
  · intro h
    have left : p ᵥ* H = trace H • p := by
      have e : p ᵥ* push (both q p) (p ⬝ᵥ q) m2 H = 0 := by rw [h, vecMul_zero]
      simp only [push, tq, vecMul_add, vecMul_sub, vecMul_smul, vecMul_one, ← vecMul_vecMul, vec_both, smul_vecMul] at e
      have : m2 • (p ᵥ* H - trace H • p) = 0 := by rw [← neg_eq_zero, ← e]; module
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hm)
    have right : H *ᵥ q = trace H • q := by
      have e : push (both q p) (p ⬝ᵥ q) m2 H *ᵥ q = 0 := by rw [h, zero_mulVec]
      simp only [push, tq, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, both_vec, mulVec_smul, dotProduct_mulVec] at e
      have : m2 • (H *ᵥ q - trace H • q) = 0 := by rw [← neg_eq_zero, ← e]; module
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left hm)
    have t : trace H = 0 := by
      have e : trace (push (both q p) (p ⬝ᵥ q) m2 H) = 0 := by rw [h, trace_zero]
      have c : trace (H * both q p) = trace (both q p * H) := trace_mul_comm ..
      simp only [push, trace_add, trace_sub, trace_smul, trace_one, both_trace, smul_eq_mul, c, tq, left, smul_dotProduct] at e
      have n : (Fintype.card ι : ℝ) - 1 ≠ 0 := by
        have := Fintype.one_lt_card (α := ι)
        have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast this
        linarith
      have : trace H * (m2 * ((Fintype.card ι : ℝ) - 1)) = 0 := by linear_combination e
      exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero hm n)
    rw [t, zero_smul] at left right
    refine ⟨t, left, right, ?_⟩
    simpa only [push, both_mul, mul_both, left, right, t, vecMulVec_zero, zero_vecMulVec, trace_zero, zero_smul, sub_zero, add_zero] using h
  · rintro ⟨t, l, r, s⟩
    simp only [push, both_mul, mul_both, l, r, t, vecMulVec_zero, zero_vecMulVec, trace_zero, zero_smul, sub_zero, add_zero, s]

/-! ### How bodies pull -/

/-- What a body has of energy and momentum is kept, so it has no part along `q`. -/
structure Kept (q p : ι → ℝ) (T : Matrix ι ι ℝ) : Prop where
  left : p ᵥ* T = 0
  right : T *ᵥ q = 0

omit [DecidableEq ι] in
lemma Kept.mul {q p : ι → ℝ} {T : Matrix ι ι ℝ} (h : Kept q p T) : both q p * T = 0 ∧ T * both q p = 0 := by
  rw [both_mul, mul_both, h.left, h.right, vecMulVec_zero, zero_vecMulVec]; exact ⟨rfl, rfl⟩

/-- The wave around a body, without a mass, in `D = card ι` dimensions. -/
theorem light_wave {q p : ι → ℝ} {T : Matrix ι ι ℝ} (h : Kept q p T) (D : (Fintype.card ι : ℝ) ≠ 2) :
    push (both q p) (p ⬝ᵥ q) 0 (T - (trace T / (Fintype.card ι - 2)) • 1) = (p ⬝ᵥ q) • T := by
  have hD : (Fintype.card ι : ℝ) - 2 ≠ 0 := sub_ne_zero.2 D
  have c : trace T = trace T / (Fintype.card ι - 2) * (Fintype.card ι - 2) := by field_simp
  set k := trace T / ((Fintype.card ι : ℝ) - 2)
  have t : trace (T - k • (1 : Matrix ι ι ℝ)) = -(2 * k) := by rw [trace_sub, trace_smul, trace_one, smul_eq_mul]; linear_combination c
  rw [push, t, mul_sub, sub_mul, h.mul.1, h.mul.2, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, zero_sub, trace_neg, trace_smul, both_trace, smul_eq_mul]
  module

/-- The same with a mass. -/
theorem heavy_wave {q p : ι → ℝ} {T : Matrix ι ι ℝ} (h : Kept q p T) (D : (Fintype.card ι : ℝ) ≠ 1) {m2 : ℝ} (hm : m2 ≠ 0) :
    push (both q p) (p ⬝ᵥ q) m2 (T - (trace T / (Fintype.card ι - 1)) • (1 - m2⁻¹ • both q p)) = (p ⬝ᵥ q - m2) • T := by
  have hD : (Fintype.card ι : ℝ) - 1 ≠ 0 := sub_ne_zero.2 D
  have c : trace T = trace T / (Fintype.card ι - 1) * (Fintype.card ι - 1) := by field_simp
  set k := trace T / ((Fintype.card ι : ℝ) - 1)
  have t : trace (T - k • (1 - m2⁻¹ • both q p)) = -k + k * m2⁻¹ * (p ⬝ᵥ q) := by
    rw [trace_sub, trace_smul, trace_sub, trace_smul, trace_one, both_trace, smul_eq_mul, smul_eq_mul]; linear_combination c
  have sq : both q p * both q p = (p ⬝ᵥ q) • both q p := by simp only [both, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have l : both q p * (T - k • (1 - m2⁻¹ • both q p)) = (-k + k * m2⁻¹ * (p ⬝ᵥ q)) • both q p := by
    rw [mul_sub, h.mul.1, mul_smul_comm, mul_sub, mul_one, mul_smul_comm, sq]; module
  have r : (T - k • (1 - m2⁻¹ • both q p)) * both q p = (-k + k * m2⁻¹ * (p ⬝ᵥ q)) • both q p := by
    rw [sub_mul, h.mul.2, smul_mul_assoc, sub_mul, one_mul, smul_mul_assoc, sq]; module
  have i : m2 * m2⁻¹ = 1 := mul_inv_cancel₀ hm
  rw [push, t, l, r, trace_smul, both_trace, smul_eq_mul]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination ((k * (p ⬝ᵥ q) * (1 : Matrix ι ι ℝ) x y) - k * both q p x y) * i

/-- **The pull without a mass.** Whatever wave `H` solves the equation around the body `T`, in any coordinates, what it does to the body `S` is this. `κ² = 32πG`. -/
theorem light_pull {q p : ι → ℝ} {T S H : Matrix ι ι ℝ} (hS : Kept q p S) (D : (Fintype.card ι : ℝ) ≠ 2) (ha : p ⬝ᵥ q ≠ 0) {κ : ℝ}
    (hH : push (both q p) (p ⬝ᵥ q) 0 H = (κ / 2) • T) :
    κ / 2 * trace (H * S) = κ ^ 2 / 4 * (trace (T * S) - trace T * trace S / (Fintype.card ι - 2)) / (p ⬝ᵥ q) := by
  have e := push_symm (both q p) (p ⬝ᵥ q) 0 H (S - (trace S / (Fintype.card ι - 2)) • 1)
  rw [light_wave hS D, hH, mul_smul_comm, trace_smul, smul_mul_assoc, trace_smul, mul_sub, trace_sub, mul_smul_comm, mul_one, trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at e
  rw [eq_div_iff ha]
  linear_combination -(κ / 2) * e

/-- **The pull with a mass**, for two bodies that both keep their energy and momentum. -/
theorem heavy_pull {q p : ι → ℝ} {T S H : Matrix ι ι ℝ} (hT : Kept q p T) (hS : Kept q p S) (D : (Fintype.card ι : ℝ) ≠ 1) {m2 : ℝ} (hm : m2 ≠ 0) (ha : p ⬝ᵥ q ≠ m2) {κ : ℝ}
    (hH : push (both q p) (p ⬝ᵥ q) m2 H = (κ / 2) • T) :
    κ / 2 * trace (H * S) = κ ^ 2 / 4 * (trace (T * S) - trace T * trace S / (Fintype.card ι - 1)) / (p ⬝ᵥ q - m2) := by
  have e := push_symm (both q p) (p ⬝ᵥ q) m2 H (S - (trace S / (Fintype.card ι - 1)) • (1 - m2⁻¹ • both q p))
  rw [heavy_wave hS D hm, hH, mul_smul_comm, trace_smul, smul_mul_assoc, trace_smul, mul_sub, trace_sub, mul_smul_comm, mul_sub, mul_one, mul_smul_comm, hT.mul.2, smul_zero, sub_zero, trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul] at e
  rw [eq_div_iff (sub_ne_zero.2 ha)]
  linear_combination -(κ / 2) * e

/-- **What has no trace is pulled alike**, whether the graviton has a mass or not and in however many dimensions, but for the distance that a mass allows. Light is of that kind, and so is, more and more
nearly, what comes near its speed. So each heavy copy of the graviton counts as much as the first. -/
theorem fast_same {q p : ι → ℝ} {T S H K : Matrix ι ι ℝ} (hT : Kept q p T) (hS : Kept q p S) (D : (Fintype.card ι : ℝ) ≠ 1) (D' : (Fintype.card ι : ℝ) ≠ 2) {m2 : ℝ} (hm : m2 ≠ 0)
    (ha : p ⬝ᵥ q ≠ m2) (ha' : p ⬝ᵥ q ≠ 0) {κ : ℝ} (fast : trace S = 0) (hH : push (both q p) (p ⬝ᵥ q) 0 H = (κ / 2) • T) (hK : push (both q p) (p ⬝ᵥ q) m2 K = (κ / 2) • T) :
    κ / 2 * trace (H * S) * (p ⬝ᵥ q) = κ ^ 2 / 4 * trace (T * S) ∧ κ / 2 * trace (K * S) * (p ⬝ᵥ q - m2) = κ ^ 2 / 4 * trace (T * S) := by
  rw [light_pull hS D' ha' hH, heavy_pull hT hS D hm ha hK, fast, div_mul_cancel₀ _ ha', div_mul_cancel₀ _ (sub_ne_zero.2 ha)]
  constructor <;> ring

/-! ### A scalar field besides -/

/-- The two equations of Brans and Dicke's theory for faint waves, with `σ = (1 + s)/G` and `κ² = 32πG`: the scalar meets the wave as `(2/κ) s (qhq − q²h)`, and has `(2ω/κ²) q² s²` of its own. -/
structure Scalar (q p : ι → ℝ) (κ ω : ℝ) (T H : Matrix ι ι ℝ) (s : ℝ) : Prop where
  wave : push (both q p) (p ⬝ᵥ q) 0 H + (2 / κ * s) • (both q p - (p ⬝ᵥ q) • 1) = (κ / 2) • T
  scalar : 2 / κ * (trace (both q p * H) - (p ⬝ᵥ q) * trace H) + 4 * ω / κ ^ 2 * (p ⬝ᵥ q) * s = 0

/-- **The pull with Brans and Dicke's field**, in four dimensions. -/
theorem scalar_pull {q p : ι → ℝ} {T S H : Matrix ι ι ℝ} {s κ ω : ℝ} (hS : Kept q p S) (D : Fintype.card ι = 4) (ha : p ⬝ᵥ q ≠ 0) (hκ : κ ≠ 0) (hω : 2 * ω + 3 ≠ 0)
    (h : Scalar q p κ ω T H s) :
    κ / 2 * trace (H * S) = κ ^ 2 / 4 * (trace (T * S) - (1 - 1 / (2 * ω + 3)) / 2 * (trace T * trace S)) / (p ⬝ᵥ q) := by
  have hD : (Fintype.card ι : ℝ) = 4 := by exact_mod_cast D
  set a := p ⬝ᵥ q with ea
  have e := push_symm (both q p) a 0 H (S - (trace S / (Fintype.card ι - 2)) • 1)
  rw [light_wave hS (by rw [hD]; norm_num), eq_sub_of_add_eq h.wave, hD] at e
  have c : trace (H * both q p) = trace (both q p * H) := trace_mul_comm ..
  have t : trace (push (both q p) a 0 H) = 2 * (trace (both q p * H) - a * trace H) := by
    simp only [push, trace_add, trace_sub, trace_smul, trace_one, both_trace, smul_eq_mul, c, hD, ← ea]; ring
  rw [eq_sub_of_add_eq h.wave] at t
  simp only [trace_sub, trace_smul, both_trace, trace_one, smul_eq_mul, hD, ← ea] at t
  have k := h.scalar
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hS.mul.1, trace_sub, trace_smul, trace_zero, both_trace, trace_one, smul_eq_mul, hD, ← ea] at e
  have big : s * a * (2 * ω + 3) = -(κ ^ 2 / 4) * trace T := by
    have : trace (both q p * H) - a * trace H = -(2 * ω / κ) * a * s := by
      field_simp at k ⊢; linear_combination k / 2
    rw [this] at t
    field_simp at t ⊢
    linear_combination t
  have : s * a = -(κ ^ 2 / 4) * trace T / (2 * ω + 3) := by rw [eq_div_iff hω]; exact big
  rw [eq_div_iff ha]
  have f : 2 / κ * s * a = -(κ / 2) * trace T / (2 * ω + 3) := by rw [mul_assoc, this]; field_simp; ring
  linear_combination -(κ / 2) * e - κ / 4 * trace S * f

end Waves

/-! ### In four dimensions -/

/-- Signs of the metric. -/
def signs : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![1, -1, -1, -1]

/-- A body at rest: `T^0_0 = M` and nothing else. -/
def rest (M : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![M, 0, 0, 0]

/-- A wave that stands still, with the wavelength `2π/k` along z. -/
theorem rest_kept (k M : ℝ) : Kept ![0, 0, 0, k] ![0, 0, 0, -k] (rest M) := by
  constructor <;> ext i <;> fin_cases i <;> simp [rest, vecMul_diagonal, mulVec_diagonal]

lemma still_square (k : ℝ) : ![0, 0, 0, -k] ⬝ᵥ ![0, 0, 0, k] = -k ^ 2 := by simp [dotProduct, Fin.sum_univ_four]; ring
lemma rest_trace (M : ℝ) : trace (rest M) = M := by simp [rest, trace_diagonal, Fin.sum_univ_four]
lemma rest_mul (M m : ℝ) : trace (rest M * rest m) = M * m := by simp [rest, trace_diagonal, Fin.sum_univ_four]

/-- **Newton's law from gravitons**: two masses at rest, `κ² = 32πG`. By `yukawa_wave` with `m = 0`, `−4πGMm/k²` is the wave of `−GMm/r`. -/
theorem newton {k M m κ G : ℝ} (hk : k ≠ 0) (hκ : κ ^ 2 = 32 * π * G) {H : Matrix (Fin 4) (Fin 4) ℝ}
    (hH : push (both ![0, 0, 0, k] ![0, 0, 0, -k]) (![0, 0, 0, -k] ⬝ᵥ ![0, 0, 0, k]) 0 H = (κ / 2) • rest M) :
    κ / 2 * trace (H * rest m) = -(4 * π * G * M * m) / k ^ 2 := by
  rw [light_pull (rest_kept k m) (by norm_num) (by rw [still_square]; simpa using hk) hH, still_square, rest_mul, rest_trace, rest_trace, hκ]
  field_simp
  norm_num
  ring

/-- **With a mass gravity is 4/3 as strong** for the same `G` in the action, up to about the distance `1/m`, beyond which it fades. However small the mass is, the 4/3 stays. -/
theorem heavy_newton {k μ M m κ G : ℝ} (hμ : μ ≠ 0) (hκ : κ ^ 2 = 32 * π * G) {H : Matrix (Fin 4) (Fin 4) ℝ}
    (hH : push (both ![0, 0, 0, k] ![0, 0, 0, -k]) (![0, 0, 0, -k] ⬝ᵥ ![0, 0, 0, k]) (μ ^ 2) H = (κ / 2) • rest M) :
    κ / 2 * trace (H * rest m) = -(4 / 3 * (4 * π * G * M * m)) / (k ^ 2 + μ ^ 2) := by
  have h : k ^ 2 + μ ^ 2 ≠ 0 := by positivity
  have h' : -k ^ 2 - μ ^ 2 ≠ 0 := by rw [← neg_ne_zero]; convert h using 1; ring
  rw [heavy_pull (rest_kept k M) (rest_kept k m) (by norm_num) (pow_ne_zero 2 hμ) (by rw [still_square]; exact sub_ne_zero.1 h') hH, still_square, rest_mul, rest_trace, rest_trace, hκ]
  rw [div_eq_div_iff h' h]
  norm_num
  ring

/-- **At rest** the scalar field makes the pull stronger: `G` as it is measured between two masses is `1 + 1/(2ω + 3)` times the `G` of the gravitons. -/
theorem scalar_rest {k M m κ ω G s : ℝ} (hk : k ≠ 0) (hκ : κ ≠ 0) (hG : κ ^ 2 = 32 * π * G) (hω : 2 * ω + 3 ≠ 0) {H : Matrix (Fin 4) (Fin 4) ℝ}
    (h : Scalar ![0, 0, 0, k] ![0, 0, 0, -k] κ ω (rest M) H s) :
    κ / 2 * trace (H * rest m) = -(4 * π * (G * (1 + 1 / (2 * ω + 3))) * M * m) / k ^ 2 := by
  rw [scalar_pull (rest_kept k m) (by simp) (by rw [still_square]; simpa using hk) hκ hω h, still_square, rest_mul, rest_trace, rest_trace, hG]
  field_simp
  ring

/-- **What is fast doesn't feel it**: without a trace the pull is that of the gravitons alone. So in terms of the measured `G` it is weaker by the factor above, as in `weakness`. -/
theorem scalar_fast {ι : Type*} [Fintype ι] [DecidableEq ι] {q p : ι → ℝ} {T S H : Matrix ι ι ℝ} {s κ ω : ℝ} (hS : Kept q p S) (D : Fintype.card ι = 4) (ha : p ⬝ᵥ q ≠ 0) (hκ : κ ≠ 0)
    (hω : 2 * ω + 3 ≠ 0) (h : Scalar q p κ ω T H s) (fast : trace S = 0) : κ / 2 * trace (H * S) = κ ^ 2 / 4 * trace (T * S) / (p ⬝ᵥ q) := by
  rw [scalar_pull hS D ha hκ hω h, fast]; ring

/-- The shape of a graviton with a mass that is at rest: five numbers. -/
def five (x : Fin 5 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, x 0, x 1, x 2; 0, x 1, x 3, x 4; 0, x 2, x 4, -x 0 - x 3]

/-- **A graviton with a mass has five states**: at rest the waves are those of `five`, each with its own five numbers. `h` has both indices down. -/
theorem five_states {m : ℝ} (hm : m ≠ 0) {h : Matrix (Fin 4) (Fin 4) ℝ} (sym : hᵀ = h) :
    push (both ![m, 0, 0, 0] ![m, 0, 0, 0]) (![m, 0, 0, 0] ⬝ᵥ ![m, 0, 0, 0]) (m ^ 2) (signs * h) = 0 ↔ ∃! x, h = five x := by
  have s (i j) : h j i = h i j := congrFun₂ sym i j
  have a : (![m, 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ ![m, 0, 0, 0] = m ^ 2 := by simp [dotProduct, Fin.sum_univ_four]; ring
  rw [heavy_iff _ _ (pow_ne_zero 2 hm), a, sub_self, zero_smul]
  constructor
  · rintro ⟨t, l, -, -⟩
    have z (j) : h 0 j = 0 := by
      have := congrFun l j
      simpa [signs, vecMul, dotProduct, Fin.sum_univ_four, diagonal_mul, hm] using this
    have t' : h 3 3 = -h 1 1 - h 2 2 := by
      simp [trace, signs, Fin.sum_univ_four, diagonal_mul, z] at t; linarith
    refine ⟨![h 1 1, h 1 2, h 1 3, h 2 2, h 2 3], ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [five, z, t', s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3]
    · intro y hy
      ext i
      fin_cases i <;> simp [hy, five]
  · rintro ⟨x, rfl, -⟩
    refine ⟨?_, ?_, ?_, rfl⟩
    · simp [trace, signs, five, Fin.sum_univ_four, diagonal_mul]
    · ext j; fin_cases j <;> simp [signs, five, vecMul, dotProduct, Fin.sum_univ_four, diagonal_mul]
    · ext j; fin_cases j <;> simp [signs, five, mulVec, dotProduct, Fin.sum_univ_four, diagonal_mul]

/-- The two shapes of a wave of gravity along z, which stretch space across it: upright and turned by 45°. -/
def two (x : ℝ × ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, x.1, x.2, 0; 0, x.2, -x.1, 0; 0, 0, 0, 0]

/-- Other coordinates, with both indices down. -/
def turned (w : ℝ) (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := vecMulVec ![w, 0, 0, -w] v + vecMulVec v ![w, 0, 0, -w]

lemma turned_apply (w : ℝ) (v : Fin 4 → ℝ) (i j : Fin 4) : turned w v i j = ![w, 0, 0, -w] i * v j + v i * ![w, 0, 0, -w] j := rfl

/-- **Without a mass it has two**: along z, every wave is one of `two`, with its own two numbers, but for other coordinates. -/
theorem two_states {w : ℝ} (hw : w ≠ 0) {h : Matrix (Fin 4) (Fin 4) ℝ} (sym : hᵀ = h) :
    push (both ![w, 0, 0, w] ![w, 0, 0, -w]) (![w, 0, 0, -w] ⬝ᵥ ![w, 0, 0, w]) 0 (signs * h) = 0 ↔ ∃! x, ∃ v, h = two x + turned w v := by
  have s (i j) : h j i = h i j := congrFun₂ sym i j
  have a : (![w, 0, 0, -w] : Fin 4 → ℝ) ⬝ᵥ ![w, 0, 0, w] = 0 := by simp [dotProduct, Fin.sum_univ_four]
  constructor
  · intro e
    have c (i j) := congrFun₂ e i j
    have c11 := c 1 1; have c01 := c 0 1; have c02 := c 0 2; have c00 := c 0 0
    simp [push, a, signs, both, trace, Fin.sum_univ_four, Matrix.mul_apply, s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3] at c11 c01 c02 c00
    have w2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
    have k3 : h 3 3 = -h 0 0 - 2 * h 0 3 := by apply mul_left_cancel₀ w2; linear_combination c11
    have k1 : h 1 3 = -h 0 1 := by apply mul_left_cancel₀ w2; linear_combination -c01
    have k2 : h 2 3 = -h 0 2 := by apply mul_left_cancel₀ w2; linear_combination -c02
    have k4 : h 2 2 = -h 1 1 := by apply mul_left_cancel₀ w2; linear_combination -c00
    refine ⟨(h 1 1, h 1 2), ⟨![h 0 0 / (2 * w), h 0 1 / w, h 0 2 / w, h 0 3 / w + h 0 0 / (2 * w)], ?_⟩, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [two, turned_apply, k1, k2, k3, k4, s 0 1, s 0 2, s 0 3, s 1 2, s 1 3, s 2 3] <;> field_simp <;> ring
    · rintro ⟨y, z⟩ ⟨v, hv⟩
      have e1 := congrFun₂ hv 1 1
      have e2 := congrFun₂ hv 1 2
      simp [two, turned_apply] at e1 e2
      rw [e1, e2]
  · rintro ⟨x, ⟨v, rfl⟩, -⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [push, a, two, turned_apply, signs, both, trace, Fin.sum_univ_four, Matrix.mul_apply] <;> ring

end QMKitChecks.Gravitons
