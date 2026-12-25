/-
`representation` in `js/gauge.js`: the index `T` and the cubic index `A` of the representations that most theories are made of.
-/
import QMKitChecks.Anomalies
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The numbers of a representation

`T` and `A` are fixed by `tr X² = T κ(X)` and `tr X³ = A c(X)`. For SU(n), `κ(X) = 2 tr X²` and `c(X) = tr X³` on the n itself, so that the n has `T = 1/2` and `A = 1`.

* `conj_square`, `conj_cube` in `Anomalies` : the conjugate has the same `T` and the opposite `A`.
* `pairs`, `anti`, `sym` : for every `n`, two indices with a minus sign when they swap have `T = (n − 2)/2` and `A = n − 4`, two that swap freely `(n + 2)/2` and `n + 4`. For SU(5) these are
  the 10, with `A = 1`, and the 15, with `A = 9`.
* `adjoint` : the adjoint of SU(n) has `T = n` and `A = 0`.
* `doublet_index`, `doublets` : the representation of SU(2) with `m` states has `T = m(m² − 1)/12`, and `2T` is odd, so that one such fermion alone has Witten's anomaly, exactly if `m` is
  2, 6, 10, …
* `su3_states`, `su3_square`, `su3_cube` : **every representation of SU(3)**, by its labels `p` and `q`, has the `dim`, `T` and `A` that the code gets from Weyl's formula and from `cubes`.
* `spinor_square`, `spinor_cube` : the 16 of SO(10) has `T = 2` and no cube.
* `e6_square`, `e6_cube` : the 27 of E₆ has no cube, and `T = 3`.

That the states of a representation of SU(3) are Gelfand and Tsetlin's patterns, those of the 16 the five signs with an even number of minuses, and that the 27 is made of
three pieces under SU(3)³, is taken from the books, as are the weights of a spin. A diagonal generator is enough there, because every other one can be turned into one.
-/

namespace QMKitChecks.GaugeReps

open Matrix Anomalies
open scoped Kronecker

/-! ## Two indices of SU(n) -/

section pairs

variable {K : Type*} [Field K] [CharZero K] {n : Type} [Fintype n] [DecidableEq n]

/-- Swaps two indices. -/
def swap (n : Type) (K : Type*) [Field K] [DecidableEq n] : Matrix (n × n) (n × n) K := fun a b => if a = b.swap then 1 else 0

theorem swap_mul (M : Matrix (n × n) (n × n) K) (a b : n × n) : (swap n K * M) a b = M a.swap b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a.swap]
  · simp [swap]
  · intro c _ hc
    rw [swap, if_neg, zero_mul]
    rintro rfl; exact hc (Prod.swap_swap c).symm
  · intro h; exact absurd (Finset.mem_univ _) h

theorem mul_swap (M : Matrix (n × n) (n × n) K) (a b : n × n) : (M * swap n K) a b = M a b.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b.swap]
  · simp [swap]
  · intro c _ hc
    rw [swap, if_neg hc, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem swap_swap : swap n K * swap n K = 1 := by
  ext a b
  rw [swap_mul]
  simp [swap, Matrix.one_apply, Prod.swap_inj]

/-- `tr (S (A ⊗ B)) = tr AB`. -/
theorem trace_swap (A B : Matrix n n K) : trace (swap n K * A ⊗ₖ B) = trace (A * B) := by
  simp only [trace, diag_apply, swap_mul, kronecker_apply, Prod.fst_swap, Prod.snd_swap, Fintype.sum_prod_type, Matrix.mul_apply]
  rw [Finset.sum_comm]

/-- A generator on two indices. -/
def two (X : Matrix n n K) : Matrix (n × n) (n × n) K := X ⊗ₖ 1 + 1 ⊗ₖ X

theorem swap_two (X : Matrix n n K) : swap n K * two X = two X * swap n K := by
  ext a b
  rw [swap_mul, mul_swap]
  obtain ⟨i, j⟩ := a
  obtain ⟨k, l⟩ := b
  simp only [two, Prod.swap_prod_mk, Matrix.add_apply, kronecker_apply]
  ring

theorem trace_swap_sq (X : Matrix n n K) : trace (swap n K * (two X * two X)) = 4 * trace (X * X) := by
  simp only [two, add_mul, mul_add, ← mul_kronecker_mul, trace_add, trace_swap, mul_one, one_mul]
  ring

theorem trace_swap_cube (X : Matrix n n K) : trace (swap n K * (two X * two X * two X)) = 8 * trace (X * X * X) := by
  simp only [two, add_mul, mul_add, ← mul_kronecker_mul, trace_add, trace_swap, mul_one, one_mul, ← mul_assoc]
  ring

/-- The part of a representation that a projector `P = E C`, `C E = 1`, cuts out, if the generator respects it: its square and cube are those of the whole, seen by `P`. -/
theorem cut {m N : Type} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N] (M P : Matrix N N K) (E : Matrix N m K) (C : Matrix m N K) (hP : E * C = P) (hC : C * E = 1) (comm : P * M = M * P) :
    trace (C * M * E * (C * M * E)) = trace (P * (M * M)) ∧ trace (C * M * E * (C * M * E) * (C * M * E)) = trace (P * (M * M * M)) := by
  have idem : P * P = P := by rw [← hP, Matrix.mul_assoc, ← Matrix.mul_assoc C, hC, Matrix.one_mul]
  constructor
  · calc trace (C * M * E * (C * M * E)) = trace (C * (M * (E * C) * M * E)) := by simp only [Matrix.mul_assoc]
      _ = trace (M * P * M * (E * C)) := by rw [trace_mul_comm, hP]; simp only [Matrix.mul_assoc, hP]
      _ = trace (P * (M * M)) := by
        rw [hP, ← comm, trace_mul_comm]; simp only [← Matrix.mul_assoc, idem]
  · calc trace (C * M * E * (C * M * E) * (C * M * E)) = trace (C * (M * (E * C) * M * (E * C) * M * E)) := by simp only [Matrix.mul_assoc]
      _ = trace (M * P * M * P * M * (E * C)) := by rw [trace_mul_comm, hP]; simp only [Matrix.mul_assoc, hP]
      _ = trace (P * (M * M * M)) := by
        rw [hP, trace_mul_comm, ← comm]
        have : P * (P * M * M * P * M) = P * (M * M * M) := by
          rw [show P * M * M * P * M = P * (M * (M * P)) * M by simp only [Matrix.mul_assoc], ← comm, ← Matrix.mul_assoc M, ← comm]
          simp only [← Matrix.mul_assoc, idem]
        simpa only [Matrix.mul_assoc] using congrArg trace this

/-- **Two indices, with either sign when they swap**, in any basis: `σ = −1` for the antisymmetric representation, `σ = 1` for the symmetric one. The columns of `E` are the basis, and `C` reads off
the coefficients. -/
theorem pairs {m : Type} [Fintype m] [DecidableEq m] (σ : K) (X : Matrix n n K) (h : trace X = 0) (E : Matrix (n × n) m K) (C : Matrix m (n × n) K)
    (hP : E * C = (1 / 2 : K) • (1 + σ • swap n K)) (hC : C * E = 1) :
    trace (C * two X * E * (C * two X * E)) = (Fintype.card n + 2 * σ) / 2 * (2 * trace (X * X)) ∧
      trace (C * two X * E * (C * two X * E) * (C * two X * E)) = (Fintype.card n + 4 * σ) * trace (X * X * X) := by
  have sq : trace (two X * two X) = 2 * Fintype.card n * trace (X * X) := by
    have := Act.sq_both (K := K) ⟨n, X⟩ ⟨n, X⟩
    simp only [Act.square, Act.both, Act.line, Act.dim, h] at this
    rw [two, this]; ring
  have cu : trace (two X * two X * two X) = 2 * Fintype.card n * trace (X * X * X) := by
    have := Act.cube_both (K := K) ⟨n, X⟩ ⟨n, X⟩
    simp only [Act.cube, Act.square, Act.both, Act.line, Act.dim, h] at this
    rw [two, this]; ring
  have comm : (1 / 2 : K) • (1 + σ • swap n K) * two X = two X * ((1 / 2 : K) • (1 + σ • swap n K)) := by
    rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, swap_two, one_mul, mul_one]
  obtain ⟨a, b⟩ := cut (two X) _ E C hP hC comm
  rw [a, b]
  simp only [smul_mul_assoc, add_mul, one_mul, trace_smul, trace_add, trace_swap_sq, trace_swap_cube, sq, cu, smul_eq_mul]
  constructor <;> ring

end pairs

/-- The adjoint of SU(n) is what a pair of an n and its conjugate has besides one state that nothing acts on: `T = n`, `A = 0`. -/
theorem adjoint {K : Type*} [Field K] [CharZero K] (N : Act K) (h : N.line = 0) : (N.both N.conj).square = N.dim * (2 * N.square) ∧ (N.both N.conj).cube = 0 := by
  have d : N.conj.dim = N.dim := rfl
  constructor
  · rw [Act.sq_both, Act.conj_square, d, h]; ring
  · rw [Act.cube_both, Act.conj_cube, Act.conj_square, Act.conj_line, d, h]; ring

/-! ## SU(2) -/

/-- The `m` states of a spin have `2J_z = m − 1, m − 3, …, 1 − m`, and those of a doublet, with `T = 1/2`, have ±1. So `T` is a quarter of the sum of squares. -/
theorem doublet_index (m : ℕ) : ∑ k ∈ Finset.range m, ((m : ℚ) - 1 - 2 * k) ^ 2 = m * (m ^ 2 - 1) / 12 * 4 := by
  have go (M : ℕ) (a : ℚ) : ∑ k ∈ Finset.range M, (a - 2 * k) ^ 2 = M * a ^ 2 - 2 * a * (M * (M - 1)) + 2 * (M * (M - 1) * (2 * M - 1)) / 3 := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [go]; ring

/-- **Witten's condition.** `2T = m(m² − 1)/6` is a whole number, and odd exactly if `m` leaves 2 when it is divided by 4. -/
theorem doublets (m : ℕ) : ∃ N : ℤ, (N : ℚ) = 2 * (m * (m ^ 2 - 1) / 12) ∧ (N % 2 = 1 ↔ m % 4 = 2) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 4 ∧ m = 4 * k + r := ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 4).symm⟩
  have six (k : ℤ) : ∃ u : ℤ, k * (k - 1) * (k + 1) = 6 * u := by
    obtain ⟨u, hu⟩ : (6 : ℤ) ∣ k * (k - 1) * (k + 1) := by
      apply Int.dvd_of_emod_eq_zero
      have h6 : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
      rcases h6 with h | h | h | h | h | h <;> simp [Int.mul_emod, Int.add_emod, Int.sub_emod, h]
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := six k
  have hu' : (k : ℚ) * (k - 1) * (k + 1) = 6 * u := by exact_mod_cast hu
  obtain ⟨w, hw⟩ : ∃ w : ℤ, w = (k : ℤ) ^ 2 := ⟨_, rfl⟩
  have hw' : (w : ℚ) = (k : ℚ) ^ 2 := by exact_mod_cast hw
  interval_cases r
  · exact ⟨64 * u + 10 * k, by push_cast; linear_combination (-32 / 3 : ℚ) * hu', by omega⟩
  · exact ⟨64 * u + 8 * w + 12 * k, by push_cast; linear_combination (-32 / 3 : ℚ) * hu' + 8 * hw', by omega⟩
  · exact ⟨64 * u + 16 * w + 18 * k + 1, by push_cast; linear_combination (-32 / 3 : ℚ) * hu' + 16 * hw', by omega⟩
  · exact ⟨64 * u + 24 * w + 28 * k + 4, by push_cast; linear_combination (-32 / 3 : ℚ) * hu' + 24 * hw', by omega⟩

/-! ## Every representation of SU(3) -/

section su3

variable {K : Type*} [Field K] [CharZero K]

/-- Three times the hypercharge of a multiplet of isospin `(i + j)/2` in the representation with `q − p = d`. -/
private def high (d : K) (i j : ℕ) : K := (2 * d + 3 * i - 3 * j) / 2

private theorem sum_states (q : ℕ) (d : K) (I : ℕ) : ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range (q + 1), ((i : K) + j + 1) =
    I*(q + 1)*(I + q + 1)/2 := by
  have inner (i J : ℕ) : ∑ j ∈ Finset.range J, ((i : K) + j + 1) =
      J*(J + 2*i + 1)/2 := by
    refine Finset.sum_range_induction _ (fun J : ℕ => _) (by simp) J fun J _ => ?_
    simp only [high]; push_cast; ring
  refine Finset.sum_range_induction _ (fun I : ℕ => _) (by simp) I fun I _ => ?_
  rw [inner]; push_cast; ring

private theorem sum_hyper (q : ℕ) (d : K) (I : ℕ) : ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range (q + 1), ((i : K) + j + 1) * high d i j =
    -I*(q + 1)*(I + q + 1)*(-I - d + q + 1)/2 := by
  have inner (i J : ℕ) : ∑ j ∈ Finset.range J, ((i : K) + j + 1) * high d i j =
      J*(-J^2 + J*d + 2*d*i + d + 3*i^2 + 3*i + 1)/2 := by
    refine Finset.sum_range_induction _ (fun J : ℕ => _) (by simp) J fun J _ => ?_
    simp only [high]; push_cast; ring
  refine Finset.sum_range_induction _ (fun I : ℕ => _) (by simp) I fun I _ => ?_
  rw [inner]; push_cast; ring

private theorem sum_hyper2 (q : ℕ) (d : K) (I : ℕ) : ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range (q + 1), ((i : K) + j + 1) * high d i j ^ 2 =
    I*(q + 1)*(I + q + 1)*(9*I^2 + 16*I*d - 15*I*q - 15*I + 8*d^2 - 16*d*q - 16*d + 9*q^2 + 18*q + 6)/16 := by
  have inner (i J : ℕ) : ∑ j ∈ Finset.range J, ((i : K) + j + 1) * high d i j ^ 2 =
      J*(J*(J*(9*J/16 - d - 3*i/4 - 3/8) + d^2/2 + i*(-9*i/8 - 9/8) - 9/16) + d*(d/2 + 1) + i*(d*(d + 3) + i*(3*d + 9*i/4 + 27/8) + 15/8) + 3/8) := by
    refine Finset.sum_range_induction _ (fun J : ℕ => _) (by simp) J fun J _ => ?_
    simp only [high]; push_cast; ring
  refine Finset.sum_range_induction _ (fun I : ℕ => _) (by simp) I fun I _ => ?_
  rw [inner]; push_cast; ring

private theorem sum_iso2 (q : ℕ) (d : K) (I : ℕ) : ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range (q + 1), ((i : K) + j) * (i + j + 1) * (i + j + 2) / 12 =
    I*(q + 1)*(I + q + 1)*(I^2 + I*q + I + q^2 + 2*q - 2)/48 := by
  have inner (i J : ℕ) : ∑ j ∈ Finset.range J, ((i : K) + j) * (i + j + 1) * (i + j + 2) / 12 =
      J*(J + 2*i + 1)*(J^2 + 2*J*i + J + 2*i^2 + 2*i - 2)/48 := by
    refine Finset.sum_range_induction _ (fun J : ℕ => _) (by simp) J fun J _ => ?_
    simp only [high]; push_cast; ring
  refine Finset.sum_range_induction _ (fun I : ℕ => _) (by simp) I fun I _ => ?_
  rw [inner]; push_cast; ring

private theorem sum_hyper3 (q : ℕ) (d : K) (I : ℕ) : ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range (q + 1), ((i : K) + j + 1) * high d i j ^ 3 =
    -I*(q + 1)*(I + q + 1)*(-108*I^3 - 270*I^2*d + 243*I^2*q + 243*I^2 - 240*I*d^2 + 450*I*d*q + 450*I*d - 243*I*q^2 - 486*I*q - 153*I - 80*d^3 + 240*d^2*q + 240*d^2 - 270*d*q^2 - 540*d*q - 180*d + 108*q^3 + 324*q^2 + 234*q + 18)/160 := by
  have inner (i J : ℕ) : ∑ j ∈ Finset.range J, ((i : K) + j + 1) * high d i j ^ 3 =
      J*(J*(J*(J*(-27*J/40 + 27*d/16 + 27*i/16 + 27/32) - 9*d*i/4 + d*(-3*d/2 - 9/8) + 9/16) + d*(d^2/2 - 27/16) + i*(-27*d/8 + i*(-27*d/8 - 27*i/8 - 81/16) - 27/8) - 27/32) + d*(d*(d/2 + 3/2) + 9/8) + i*(d*(d*(d + 9/2) + 45/8) + i*(d*(9*d/2 + 81/8) + i*(27*d/4 + 27*i/8 + 27/4) + 81/16) + 27/16) + 9/80) := by
    refine Finset.sum_range_induction _ (fun J : ℕ => _) (by simp) J fun J _ => ?_
    simp only [high]; push_cast; ring
  refine Finset.sum_range_induction _ (fun I : ℕ => _) (by simp) I fun I _ => ?_
  rw [inner]; push_cast; ring

private theorem sum_cross (q : ℕ) (d : K) (I : ℕ) : ∑ i ∈ Finset.range I, ∑ j ∈ Finset.range (q + 1), high d i j * (((i : K) + j) * (i + j + 1) * (i + j + 2) / 12) =
    -I*(q + 1)*(I + q + 1)*(-12*I^3 - 10*I^2*d - 3*I^2*q - 3*I^2 - 10*I*d*q - 10*I*d + 3*I*q^2 + 6*I*q + 33*I - 10*d*q^2 - 20*d*q + 20*d + 12*q^3 + 36*q^2 + 6*q - 18)/480 := by
  have inner (i J : ℕ) : ∑ j ∈ Finset.range J, high d i j * (((i : K) + j) * (i + j + 1) * (i + j + 2) / 12) =
      J*(J*(J*(J*(-J/40 + d/48 - i/16 - 1/32) + d*i/12 + d/24 + 1/16) - d/48 + i*(d/8 + i*(d/8 + i/8 + 3/16) + 1/8) + 1/32) - d/24 + i*(-d/24 + i*(d/8 + i*(d/12 + i/8 + 1/4) + 1/16) - 1/16) - 3/80) := by
    refine Finset.sum_range_induction _ (fun J : ℕ => _) (by simp) J fun J _ => ?_
    simp only [high]; push_cast; ring
  refine Finset.sum_range_induction _ (fun I : ℕ => _) (by simp) I fun I _ => ?_
  rw [inner]; push_cast; ring

/-- The states of the representation `(p, q)` are Gelfand and Tsetlin's patterns: rows `p + q ≥ q ≥ 0`, then `q + i` and `q − j`, then `q − j + k` between those. The indices 1, 2 and 3 come
`q − j + k`, `q + i − k` and `p − i + j` times, and this is what a generator with the entries `x`, `y` and `−x − y` gives. -/
def weight (p q i j k : ℕ) (x y : K) : K := ((q : K) - j + k) * x + ((q : K) + i - k) * y + ((p : K) - i + j) * (-x - y)

private theorem weight_eq (p q i j k : ℕ) (x y : K) : weight p q i j k x y = high ((q : K) - p) i j * (x + y) + ((k : K) - (i + j) / 2) * (x - y) := by
  simp only [weight, high]; ring

private theorem over_k (a v : K) (N : ℕ) :
    ∑ _k ∈ Finset.range (N + 1), (1 : K) = N + 1 ∧ ∑ k ∈ Finset.range (N + 1), (a + ((k : K) - N / 2) * v) = (N + 1) * a ∧
      ∑ k ∈ Finset.range (N + 1), (a + ((k : K) - N / 2) * v) ^ 2 = (N + 1) * a ^ 2 + N * (N + 1) * (N + 2) / 12 * v ^ 2 ∧
      ∑ k ∈ Finset.range (N + 1), (a + ((k : K) - N / 2) * v) ^ 3 = (N + 1) * a ^ 3 + 3 * (a * (N * (N + 1) * (N + 2) / 12)) * v ^ 2 := by
  have go (M : ℕ) (c : K) : ∑ k ∈ Finset.range M, (a + ((k : K) - c) * v) = M * (a - c * v) + v * (M * (M - 1) / 2) ∧
      ∑ k ∈ Finset.range M, (a + ((k : K) - c) * v) ^ 2 = M * (a - c * v) ^ 2 + 2 * (a - c * v) * v * (M * (M - 1) / 2) + v ^ 2 * (M * (M - 1) * (2 * M - 1) / 6) ∧
      ∑ k ∈ Finset.range M, (a + ((k : K) - c) * v) ^ 3 = M * (a - c * v) ^ 3 + 3 * (a - c * v) ^ 2 * v * (M * (M - 1) / 2) + 3 * (a - c * v) * v ^ 2 * (M * (M - 1) * (2 * M - 1) / 6) +
        v ^ 3 * (M * (M - 1) / 2) ^ 2 := by
    induction M with
    | zero => simp
    | succ M ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · rw [Finset.sum_range_succ, h1]; push_cast; ring
      · rw [Finset.sum_range_succ, h2]; push_cast; ring
      · rw [Finset.sum_range_succ, h3]; push_cast; ring
  obtain ⟨h1, h2, h3⟩ := go (N + 1) (N / 2)
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [h1]; push_cast; ring
  · rw [h2]; push_cast; ring
  · rw [h3]; push_cast; ring

/-- The sum over all states of the representation `(p, q)`. -/
def states (p q : ℕ) (f : ℕ → ℕ → ℕ → K) : K := ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1), ∑ k ∈ Finset.range (i + j + 1), f i j k

/-- `dim`, by Weyl's formula. -/
def dim3 (p q : ℕ) : K := (p + 1) * (q + 1) * (p + q + 2) / 2

/-- **How many states.** -/
theorem su3_states (p q : ℕ) : states p q (fun _ _ _ => (1 : K)) = dim3 p q := by
  have : states p q (fun _ _ _ => (1 : K)) = ∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1), ((i : K) + j + 1) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [(over_k (0 : K) 0 (i + j)).1]; push_cast; ring
  rw [this, sum_states q (0 : K), dim3]; push_cast; ring

/-- No generator has a trace. -/
theorem su3_line (p q : ℕ) (x y : K) : states p q (fun i j k => weight p q i j k x y) = 0 := by
  have : states p q (fun i j k => weight p q i j k x y) = (∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1), ((i : K) + j + 1) * high ((q : K) - p) i j) * (x + y) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := (over_k (high ((q : K) - p) i j * (x + y)) (x - y) (i + j)).2.1
    push_cast at this
    simp only [weight_eq, this]; ring
  rw [this, sum_hyper]; push_cast; ring

/-- **The index**: `T = dim · C₂/8` with `C₂ = (p² + q² + pq)/3 + p + q`, which is `(λ, λ + 2ρ)/2`. -/
theorem su3_square (p q : ℕ) (x y : K) :
    states p q (fun i j k => weight p q i j k x y ^ 2) = dim3 p q * (((p : K) ^ 2 + q ^ 2 + p * q) / 3 + p + q) / 8 * (2 * (x ^ 2 + y ^ 2 + (-x - y) ^ 2)) := by
  have : states p q (fun i j k => weight p q i j k x y ^ 2) =
      (∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1), ((i : K) + j + 1) * high ((q : K) - p) i j ^ 2) * (x + y) ^ 2 +
        (∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1), ((i : K) + j) * (i + j + 1) * (i + j + 2) / 12) * (x - y) ^ 2 := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := (over_k (high ((q : K) - p) i j * (x + y)) (x - y) (i + j)).2.2.1
    push_cast at this
    simp only [weight_eq, this]; ring
  rw [this, sum_hyper2, sum_iso2 q (0 : K), dim3]; push_cast; ring

/-- What `cubes` in the code gives for SU(3): the sum of `(l − mean)³` over the rows `p + q + 2`, `q + 1` and 0. -/
def cubes (p q : K) : K := (p + q + 2 - (p + 2 * q + 3) / 3) ^ 3 + (q + 1 - (p + 2 * q + 3) / 3) ^ 3 + (0 - (p + 2 * q + 3) / 3) ^ 3

/-- **The cubic index**: `A = dim · cubes(p, q)/(3 cubes(1, 0))`, as in the code. That is `dim (p − q)(2p + q + 3)(p + 2q + 3)/60`. -/
theorem su3_cube (p q : ℕ) (x y : K) :
    states p q (fun i j k => weight p q i j k x y ^ 3) = dim3 p q * cubes p q / (3 * cubes (1 : K) 0) * (x ^ 3 + y ^ 3 + (-x - y) ^ 3) := by
  have : states p q (fun i j k => weight p q i j k x y ^ 3) =
      (∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1), ((i : K) + j + 1) * high ((q : K) - p) i j ^ 3) * (x + y) ^ 3 +
        (∑ i ∈ Finset.range (p + 1), ∑ j ∈ Finset.range (q + 1), high ((q : K) - p) i j * (((i : K) + j) * (i + j + 1) * (i + j + 2) / 12)) * (3 * (x + y) * (x - y) ^ 2) := by
    simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have := (over_k (high ((q : K) - p) i j * (x + y)) (x - y) (i + j)).2.2.2
    push_cast at this
    simp only [weight_eq, this]; ring
  have twenty : (3 : K) * cubes (1 : K) 0 = 20 / 3 := by simp only [cubes]; norm_num
  rw [this, sum_hyper3, sum_cross, twenty, dim3, cubes]; push_cast; ring

end su3

/-! ## SO(10) and E₆ -/

section larger

variable {K : Type*} [Field K] [CharZero K]

/-- The 16 of SO(10): every choice of five signs, the last one such that the number of minuses is even. -/
def sixteen (f : K → K) (a b c d e : K) : K :=
  ∑ s ∈ ({1, -1} : Finset ℤ), ∑ t ∈ ({1, -1} : Finset ℤ), ∑ u ∈ ({1, -1} : Finset ℤ), ∑ v ∈ ({1, -1} : Finset ℤ),
    f (((s : K) * a + (t : K) * b + (u : K) * c + (v : K) * d + ((s * t * u * v : ℤ) : K) * e) / 2)

/-- On the 10 the same generator has the entries ±a, …, ±e, and `T = 1`. So the 16 has `T = 2`. -/
theorem spinor_square (a b c d e : K) : sixteen (· ^ 2) a b c d e = 2 * (2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2)) := by
  simp [sixteen]; ring

/-- The 16 has no cube, though it is not equivalent to its conjugate. So SO(10) is free of anomalies by itself. -/
theorem spinor_cube (a b c d e : K) : sixteen (· ^ 3) a b c d e = 0 := by
  simp [sixteen]; ring

/-- The 27 of E₆ under SU(3)³ is (3, 3̄, 1) + (1, 3, 3̄) + (3̄, 1, 3). It has no cube. -/
theorem e6_cube (A B C : Act K) (a : A.line = 0) (b : B.line = 0) (c : C.line = 0) (hA : A.dim = 3) (hB : B.dim = 3) (hC : C.dim = 3) :
    (A.both B.conj).cube + (B.both C.conj).cube + (C.both A.conj).cube = 0 := by
  simp only [Act.cube_both, Act.conj_cube, Act.conj_square, Act.conj_line, a, b, c, hA, show A.conj.dim = 3 from hA, hB, show B.conj.dim = 3 from hB, hC, show C.conj.dim = 3 from hC]
  ring

/-- And each SU(3) in it finds six triplets or antitriplets, so `T = 3`. -/
theorem e6_square (A B C : Act K) (a : A.line = 0) (b : B.line = 0) (c : C.line = 0) (hA : A.dim = 3) (hB : B.dim = 3) (hC : C.dim = 3) :
    (A.both B.conj).square + (B.both C.conj).square + (C.both A.conj).square = 3 * (2 * A.square) + 3 * (2 * B.square) + 3 * (2 * C.square) := by
  simp only [Act.sq_both, Act.conj_square, Act.conj_line, a, b, c, hA, show A.conj.dim = 3 from hA, hB, show B.conj.dim = 3 from hB, hC, show C.conj.dim = 3 from hC]
  ring

end larger

end QMKitChecks.GaugeReps
