/-
The waves of electrons and quarks in `demos/parts/feynman.js`: `along`, the fermion part of `wave`, and that of `travel`.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import QMKitChecks.Minkowski

/-!
# Spinors, their sums, and a fermion's propagator

Written from the code: `along`, `u`, `v`, `row`, `outer`, `travelColumn` and `travelRow`. `p⃗` may have any direction, and may be 0.

* `along_eigen`, `along_unit` : the two states of `along` have length 1, nothing in common, and `σ⃗·p⃗ χ = ±|p⃗| χ` with `+` for `h > 0`.
* `u_dirac`, `v_dirac`, `outer_dirac` : `(p̸ − m) u = 0` and `(p̸ + m) v = 0` on the mass shell. With the momentum along the arrow this is one equation, `(q̸ − m) ψ = 0`, for all four kinds of outer line.
* `row_eq`, `row_mulVec` : the row that the code writes is `ψ† γ⁰`, and the row of `Γψ` is `ψ̄ Γ̄` with `Γ̄ = γ⁰Γ†γ⁰`.
* `u_bar_u`, `v_bar_v`, `u_bar_v`, `u_star_u`, `v_star_v` : `ū u = 2m`, `v̄ v = −2m`, `ū v = 0`, `u†u = v†v = 2E`, and 0 between two helicities.
* `u_sum`, `v_sum` : `Σ u ū = p̸ + m` and `Σ v v̄ = p̸ − m`.
* `left_sum`, `right_sum`, `left_out` : without a mass one helicity gives `P_L p̸` and the other `P_R p̸`. The helicity that the code leaves out for a neutrino gives nothing at a left-handed vertex.
* `prop_inverse`, `travel_inverse` : what `travel` does to a fermion is `i (q̸ − m)⁻¹`, with `q` along the arrow, for a column and for a row. `share_eq` has the width in it.
* `either_end` : a fermion line gives the same number from whichever end it is followed.
* `dirac_operator` : `(q̸ − m)` is what the free Dirac equation `(iγ·∂ − m) ψ = 0` is for a wave `e^{−iq·x}`.

Numbers are exact here. The code takes a direction within `1e-14` of the z axis for the axis itself, see `guard`.
-/

namespace QMKitChecks.Spinors

open Matrix Minkowski
open Complex hiding eta
open scoped ComplexConjugate

/-! ### A spin along the flight -/

/-- A real four-vector, such as a momentum: energy first. -/
abbrev Real4 := Fin 4 → ℝ

/-- The same as a `Vec`. -/
def vec (p : Real4) : Vec := fun μ => (p μ : ℂ)

/-- `size` in the code: `|p⃗|`. -/
noncomputable def size (p : Real4) : ℝ := √(p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)

/-- `t` in the code: how far `p⃗` is from the z axis. -/
noncomputable def across (p : Real4) : ℝ := √(p 1 ^ 2 + p 2 ^ 2)

/-- `ex` and `ey` in `along`, `cp` and `sp` in `wave`: cosine and sine of the angle around z. On the axis the code takes that of x. -/
noncomputable def ex (p : Real4) : ℝ := if across p = 0 then 1 else p 1 / across p
noncomputable def ey (p : Real4) : ℝ := if across p = 0 then 0 else p 2 / across p

/-- `c` and `s` in `along`: cosine and sine of half the angle between `p⃗` and z. The root of Lean is 0 below 0, as `sqrt(max(0, …))` is. At rest the code takes the z axis. -/
noncomputable def ch (p : Real4) : ℝ := if size p = 0 then 1 else √((1 + p 3 / size p) / 2)
noncomputable def sh (p : Real4) : ℝ := if size p = 0 then 0 else √((1 - p 3 / size p) / 2)

/-- `along` in the code. `true` is `h > 0`. -/
noncomputable def along (p : Real4) : Bool → Fin 2 → ℂ
  | true => ![ch p, sh p * (ex p + I * ey p)]
  | false => ![-(sh p * (ex p - I * ey p)), ch p]

theorem size_nonneg (p : Real4) : 0 ≤ size p := Real.sqrt_nonneg _
theorem size_sq (p : Real4) : size p ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := Real.sq_sqrt (by positivity)
theorem across_sq (p : Real4) : across p ^ 2 = p 1 ^ 2 + p 2 ^ 2 := Real.sq_sqrt (by positivity)

/-- The code asks for `t > 1e-14 size` and not for `t ≠ 0`, against rounding. Outside of that thin cone, and on its axis, this is the same. -/
theorem guard (p : Real4) (h : across p = 0 ∨ 1e-14 * size p < across p) :
    (if 1e-14 * size p < across p then (p 1 / across p, p 2 / across p) else (1, 0)) = (ex p, ey p) := by
  have n := size_nonneg p
  rcases h with h | h
  · have : ¬ 1e-14 * size p < across p := by rw [h, not_lt]; positivity
    rw [ite_eq_right this]
    simp [ex, ey, h]
  · have : across p ≠ 0 := (lt_of_le_of_lt (by positivity) h).ne'
    simp [ex, ey, h, this]

theorem ex_ey (p : Real4) : ex p ^ 2 + ey p ^ 2 = 1 := by
  unfold ex ey
  split_ifs with h
  · norm_num
  · rw [div_pow, div_pow, ← add_div, ← across_sq, div_self (pow_ne_zero 2 h)]

theorem across_ex (p : Real4) : across p * ex p = p 1 ∧ across p * ey p = p 2 := by
  unfold ex ey
  split_ifs with h
  · have := across_sq p
    rw [h] at this
    constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  · constructor <;> field_simp

theorem ch_sh (p : Real4) : ch p ^ 2 + sh p ^ 2 = 1 ∧ size p * (ch p ^ 2 - sh p ^ 2) = p 3 ∧ 2 * size p * ch p * sh p = across p := by
  have z := size_sq p
  unfold ch sh
  split_ifs with h
  · rw [h] at z ⊢
    have a := across_sq p
    refine ⟨by norm_num, by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)], ?_⟩
    have : across p ^ 2 = 0 := by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    simpa using (pow_eq_zero_iff two_ne_zero |>.mp this).symm
  · have pos := lt_of_le_of_ne (size_nonneg p) (Ne.symm h)
    have b := abs_le_of_sq_le_sq' (show p 3 ^ 2 ≤ size p ^ 2 by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]) pos.le
    have hi : p 3 / size p ≤ 1 := (div_le_one pos).mpr b.2
    have lo : -1 ≤ p 3 / size p := by rw [le_div_iff₀ pos]; linarith [b.1]
    have c := Real.sq_sqrt (show 0 ≤ (1 + p 3 / size p) / 2 by linarith)
    have s := Real.sq_sqrt (show 0 ≤ (1 - p 3 / size p) / 2 by linarith)
    refine ⟨by rw [c, s]; ring, by rw [c, s]; field_simp; ring, ?_⟩
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    change _ = across p ^ 2
    rw [across_sq, mul_pow, mul_pow, c, s]
    field_simp
    linear_combination z

/-- What `along` and `wave` make of a momentum. -/
theorem frame (p : Real4) : p 1 = 2 * size p * ch p * sh p * ex p ∧ p 2 = 2 * size p * ch p * sh p * ey p ∧ p 3 = size p * (ch p ^ 2 - sh p ^ 2) := by
  obtain ⟨-, z, t⟩ := ch_sh p
  obtain ⟨x, y⟩ := across_ex p
  rw [t, x, y, z]
  exact ⟨rfl, rfl, rfl⟩

/-- `p⃗·σ⃗`, twice the spin along `p⃗` times `|p⃗|`. -/
def spin (p : Real4) : Matrix (Fin 2) (Fin 2) ℂ := !![(p 3 : ℂ), p 1 - I * p 2; p 1 + I * p 2, -p 3]

theorem sig_vec (p : Real4) : sig (vec p) = (p 0 : ℂ) • 1 - spin p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sig, spin, vec]
theorem bar_vec (p : Real4) : bar (vec p) = (p 0 : ℂ) • 1 + spin p := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bar, spin, vec, sub_eq_add_neg]

/-- `+1` or `−1`. -/
def sgn (h : Bool) : ℝ := if h then 1 else -1

/-- The two states of `along` have length 1 and nothing in common. -/
theorem along_unit (p : Real4) (h k : Bool) : star (along p h) ⬝ᵥ along p k = if h = k then 1 else 0 := by
  have a : (ex p : ℂ) ^ 2 + (ey p : ℂ) ^ 2 = 1 := by exact_mod_cast ex_ey p
  have b : (ch p : ℂ) ^ 2 + (sh p : ℂ) ^ 2 = 1 := by exact_mod_cast (ch_sh p).1
  cases h <;> cases k <;> simp [along, dotProduct, Fin.sum_univ_two, conj_ofReal]
  · linear_combination b + (sh p : ℂ) ^ 2 * a - (sh p : ℂ) ^ 2 * (ey p : ℂ) ^ 2 * I_mul_I
  · ring
  · ring
  · linear_combination b + (sh p : ℂ) ^ 2 * a - (sh p : ℂ) ^ 2 * (ey p : ℂ) ^ 2 * I_mul_I

/-- Their spin is along the flight for `h > 0` and against it for `h < 0`: `σ⃗·p⃗ χ = ±|p⃗| χ`. -/
theorem along_eigen (p : Real4) (h : Bool) : spin p *ᵥ along p h = ((sgn h * size p : ℝ) : ℂ) • along p h := by
  have a : (ex p : ℂ) ^ 2 + (ey p : ℂ) ^ 2 = 1 := by exact_mod_cast ex_ey p
  have b : (ch p : ℂ) ^ 2 + (sh p : ℂ) ^ 2 = 1 := by exact_mod_cast (ch_sh p).1
  obtain ⟨x, y, z⟩ := frame p
  rw [spin, x, y, z]
  ext i
  cases h <;> fin_cases i <;> simp [along, sgn, mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination (size p * sh p * (ex p - I * ey p) : ℂ) * b
  · linear_combination -(size p * ch p : ℂ) * b - 2 * (size p * ch p * sh p ^ 2 : ℂ) * a + 2 * (size p * ch p * sh p ^ 2 * ey p ^ 2 : ℂ) * I_mul_I
  · linear_combination (size p * ch p : ℂ) * b + 2 * (size p * ch p * sh p ^ 2 : ℂ) * a - 2 * (size p * ch p * sh p ^ 2 * ey p ^ 2 : ℂ) * I_mul_I
  · linear_combination (size p * sh p * (ex p + I * ey p) : ℂ) * b

/-- `χ χ†` for one of the two states. -/
noncomputable def ray (p : Real4) (h : Bool) : Matrix (Fin 2) (Fin 2) ℂ := vecMulVec (along p h) (star (along p h))

/-- The two together are everything. -/
theorem ray_add (p : Real4) : ray p true + ray p false = 1 := by
  have a : (ex p : ℂ) ^ 2 + (ey p : ℂ) ^ 2 = 1 := by exact_mod_cast ex_ey p
  have b : (ch p : ℂ) ^ 2 + (sh p : ℂ) ^ 2 = 1 := by exact_mod_cast (ch_sh p).1
  ext i j
  rw [Matrix.add_apply, ray, ray, vecMulVec_apply, vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp [along, conj_ofReal]
  · linear_combination b + (sh p : ℂ) ^ 2 * a - (sh p : ℂ) ^ 2 * (ey p : ℂ) ^ 2 * I_mul_I
  · ring
  · ring
  · linear_combination b + (sh p : ℂ) ^ 2 * a - (sh p : ℂ) ^ 2 * (ey p : ℂ) ^ 2 * I_mul_I

/-- And their difference is the spin. -/
theorem ray_sub (p : Real4) : (size p : ℂ) • (ray p true - ray p false) = spin p := by
  have e : ∀ h, spin p * ray p h = ((sgn h * size p : ℝ) : ℂ) • ray p h := by
    intro h
    rw [ray, mul_vecMulVec, along_eigen, smul_vecMulVec]
  have t := e true
  have f := e false
  calc (size p : ℂ) • (ray p true - ray p false) = spin p * (ray p true + ray p false) := by
        rw [mul_add, t, f]; simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; push_cast; module
    _ = spin p := by rw [ray_add, mul_one]

/-! ### The waves -/

/-- The particle is real: its energy is above 0 and `E² = |p⃗|² + m²`. -/
structure OnShell (p : Real4) (m : ℝ) : Prop where
  pos : 0 < p 0
  shell : p 0 ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + m ^ 2

theorem OnShell.dot {p : Real4} {m : ℝ} (o : OnShell p m) : dot (vec p) (vec p) = (m : ℂ) ^ 2 := by
  have : ((p 0 ^ 2 : ℝ) : ℂ) = ((p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 + m ^ 2 : ℝ) : ℂ) := by rw [o.shell]
  push_cast at this
  simp only [Minkowski.dot, vec]
  linear_combination this

/-- `plus` and `minus` in the code. -/
noncomputable def plus (p : Real4) : ℝ := √(p 0 + size p)
noncomputable def minus (p : Real4) (m : ℝ) : ℝ := if m = 0 then 0 else m / plus p

theorem plus_sq {p : Real4} {m : ℝ} (o : OnShell p m) : plus p ^ 2 = p 0 + size p := Real.sq_sqrt (by linarith [o.pos, size_nonneg p])
theorem plus_minus {p : Real4} {m : ℝ} (o : OnShell p m) : plus p * minus p m = m := by
  have : plus p ≠ 0 := (Real.sqrt_pos.mpr (by linarith [o.pos, size_nonneg p])).ne'
  unfold minus
  split_ifs with h
  · simp [h]
  · field_simp
/-- `m/√(E + |p⃗|)` is `√(E − |p⃗|)`. -/
theorem minus_sq {p : Real4} {m : ℝ} (o : OnShell p m) : minus p m ^ 2 = p 0 - size p := by
  have h : plus p ^ 2 ≠ 0 := by rw [plus_sq o]; linarith [o.pos, size_nonneg p]
  apply mul_left_cancel₀ h
  rw [← mul_pow, plus_minus o, plus_sq o]
  linear_combination -o.shell + size_sq p

/-- A left-handed and a right-handed half made of one spin: `v[i] = left χ[i]`, `v[4 + i] = right χ[i]`. -/
def halves (l r : ℝ) (χ : Fin 2 → ℂ) : Spin → ℂ := Sum.elim ((l : ℂ) • χ) ((r : ℂ) • χ)

/-- The wave of a particle, `particle` in the code: `(√(p·σ) χ, √(p·σ̄) χ)`. -/
noncomputable def u (p : Real4) (m : ℝ) : Bool → Spin → ℂ
  | true => halves (minus p m) (plus p) (along p true)
  | false => halves (plus p) (minus p m) (along p false)

/-- The wave of an antiparticle, with the spin state of the other sign. -/
noncomputable def v (p : Real4) (m : ℝ) : Bool → Spin → ℂ
  | true => halves (plus p) (-minus p m) (along p false)
  | false => halves (minus p m) (-plus p) (along p true)

/-- What the code returns for a line whose arrow leaves: its own numbers 4 to 7 and then 0 to 3, conjugated. -/
def row (w : Spin → ℂ) : Spin → ℂ := Sum.elim (fun i => conj (w (.inr i))) (fun i => conj (w (.inl i)))

/-- `γ⁰`. -/
theorem gam_zero : gam 0 = fromBlocks 0 1 1 0 := by
  have a : sig (Pi.single 0 1) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sig]
  have b : bar (Pi.single 0 1) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [bar]
  simp [gam, eta, slash, a, b]

/-- That row is `ψ† γ⁰`. -/
theorem row_eq (w : Spin → ℂ) : row w = star w ᵥ* gam 0 := by
  rw [gam_zero]
  ext i
  rcases i with i | i <;> simp [row, vecMul, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]

/-- `V̸` on a column, and on a row. -/
theorem slash_halves (p : Real4) (l r : ℝ) (h : Bool) :
    slash (vec p) *ᵥ halves l r (along p h) = halves ((p 0 - sgn h * size p) * r) ((p 0 + sgn h * size p) * l) (along p h) := by
  have e := along_eigen p h
  have a : sig (vec p) *ᵥ along p h = ((p 0 - sgn h * size p : ℝ) : ℂ) • along p h := by
    rw [sig_vec, sub_mulVec, smul_mulVec, one_mulVec, e]; push_cast; module
  have b : bar (vec p) *ᵥ along p h = ((p 0 + sgn h * size p : ℝ) : ℂ) • along p h := by
    rw [bar_vec, add_mulVec, smul_mulVec, one_mulVec, e]; push_cast; module
  rw [slash, halves, fromBlocks_mulVec, halves]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, mulVec_smul, a, b, smul_smul]
  congr 1 <;> push_cast <;> module

theorem smul_halves (c l r : ℝ) (χ : Fin 2 → ℂ) : (c : ℂ) • halves l r χ = halves (c * l) (c * r) χ := by
  ext i; rcases i with i | i <;> simp [halves, mul_assoc]

/-- Dirac's equation for `u`: `(p̸ − m) u = 0`. -/
theorem u_dirac {p : Real4} {m : ℝ} (o : OnShell p m) (h : Bool) : (slash (vec p) - (m : ℂ) • 1) *ᵥ u p m h = 0 := by
  have a := plus_sq o; have b := minus_sq o; have c := plus_minus o
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  cases h <;> rw [u, slash_halves, smul_halves] <;> congr 1 <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  · linear_combination -minus p m * a + plus p * c
  · linear_combination -plus p * b + minus p m * c
  · linear_combination -plus p * b + minus p m * c
  · linear_combination -minus p m * a + plus p * c

/-- And for `v`: `(p̸ + m) v = 0`. -/
theorem v_dirac {p : Real4} {m : ℝ} (o : OnShell p m) (h : Bool) : (slash (vec p) + (m : ℂ) • 1) *ᵥ v p m h = 0 := by
  have a := plus_sq o; have b := minus_sq o; have c := plus_minus o
  rw [add_mulVec, smul_mulVec, one_mulVec, ← eq_neg_iff_add_eq_zero, ← neg_smul, ← ofReal_neg]
  cases h <;> rw [v, slash_halves, smul_halves] <;> congr 1 <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  · linear_combination plus p * b - minus p m * c
  · linear_combination -minus p m * a + plus p * c
  · linear_combination minus p m * a - plus p * c
  · linear_combination -plus p * b + minus p m * c

/-- The bar of a matrix: `Γ̄ = γ⁰ Γ† γ⁰`. -/
def adj (Γ : Matrix Spin Spin ℂ) : Matrix Spin Spin ℂ := gam 0 * Γᴴ * gam 0

theorem gam_zero_sq : gam 0 * gam 0 = 1 := by simp [gam_zero, fromBlocks_multiply]
theorem gam_zero_star : (gam 0)ᴴ = gam 0 := by simp [gam_zero, fromBlocks_conjTranspose]

/-- The row of `Γ ψ` is `ψ̄ Γ̄`. -/
theorem row_mulVec (Γ : Matrix Spin Spin ℂ) (w : Spin → ℂ) : row (Γ *ᵥ w) = row w ᵥ* adj Γ := by
  rw [row_eq, row_eq, adj, star_mulVec, vecMul_vecMul, vecMul_vecMul, ← mul_assoc, ← mul_assoc, gam_zero_sq, one_mul]

/-- For any vector `V`, `V̸` becomes the slash of the conjugate one: `γ̄^μ = γ^μ`. -/
theorem adj_slash (V : Vec) : adj (slash V) = slash (star V) := by
  have a : (sig V)ᴴ = sig (star V) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sig, conjTranspose_apply] <;> ring
  have b : (bar V)ᴴ = bar (star V) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bar, conjTranspose_apply, sub_eq_add_neg]
  simp [adj, gam_zero, slash, fromBlocks_conjTranspose, fromBlocks_multiply, a, b]

theorem star_vec (p : Real4) : star (vec p) = vec p := by ext μ; simp [vec, conj_ofReal]
theorem adj_add (A B : Matrix Spin Spin ℂ) : adj (A + B) = adj A + adj B := by simp [adj, mul_add, add_mul]
theorem adj_smul (c : ℂ) (A : Matrix Spin Spin ℂ) : adj (c • A) = conj c • adj A := by
  rw [adj, conjTranspose_smul, mul_smul_comm, smul_mul_assoc, starRingEnd_apply, adj]
theorem adj_one : adj 1 = 1 := by simp [adj, gam_zero_sq]
theorem adj_mul (A B : Matrix Spin Spin ℂ) : adj (A * B) = adj B * adj A := by
  simp only [adj, conjTranspose_mul]
  rw [show gam 0 * Bᴴ * gam 0 * (gam 0 * Aᴴ * gam 0) = gam 0 * Bᴴ * (gam 0 * gam 0) * Aᴴ * gam 0 by simp only [mul_assoc], gam_zero_sq, mul_one]
  simp only [mul_assoc]
theorem adj_PL : adj PL = PR := by simp [adj, gam_zero, PL, PR, fromBlocks_conjTranspose, fromBlocks_multiply]
theorem adj_PR : adj PR = PL := by simp [adj, gam_zero, PL, PR, fromBlocks_conjTranspose, fromBlocks_multiply]

/-- `ū (p̸ − m) = 0` for the row of a particle that goes out. -/
theorem u_row_dirac {p : Real4} {m : ℝ} (o : OnShell p m) (h : Bool) : row (u p m h) ᵥ* (slash (vec p) - (m : ℂ) • 1) = 0 := by
  have e : adj (slash (vec p) - (m : ℂ) • 1) = slash (vec p) - (m : ℂ) • 1 := by
    rw [sub_eq_add_neg, ← neg_smul, adj_add, adj_smul, adj_slash, star_vec, adj_one]; simp [conj_ofReal]
  rw [← e, ← row_mulVec, u_dirac o]
  ext i; rcases i with i | i <;> simp [row]

/-- `v̄ (p̸ + m) = 0` for the row of an antiparticle that comes in. -/
theorem v_row_dirac {p : Real4} {m : ℝ} (o : OnShell p m) (h : Bool) : row (v p m h) ᵥ* (slash (vec p) + (m : ℂ) • 1) = 0 := by
  have e : adj (slash (vec p) + (m : ℂ) • 1) = slash (vec p) + (m : ℂ) • 1 := by
    rw [adj_add, adj_smul, adj_slash, star_vec, adj_one]; simp [conj_ofReal]
  rw [← e, ← row_mulVec, v_dirac o]
  ext i; rcases i with i | i <;> simp [row]

/-- `into` in the code: the momentum that an outer line brings to its vertex. -/
def into (p : Real4) (out : Bool) : Vec := if out then -vec p else vec p

/-- The fermion part of `wave` in the code: `u` or `v`, as it is if the arrow of the line enters the diagram, else as a row. -/
noncomputable def outer (p : Real4) (m : ℝ) (anti out h : Bool) : Spin → ℂ :=
  if anti = out then (if anti then v p m h else u p m h) else row (if anti then v p m h else u p m h)

/-- For all four kinds of outer line, with `q` the momentum along the arrow: `(q̸ − m) ψ = 0` for a column, where `q` is `into`, and `ψ̄ (q̸ − m) = 0` for a row, where it is `−into`. -/
theorem outer_dirac {p : Real4} {m : ℝ} (o : OnShell p m) (anti out h : Bool) :
    if anti = out then (slash (into p out) - (m : ℂ) • 1) *ᵥ outer p m anti out h = 0 else outer p m anti out h ᵥ* (slash (-into p out) - (m : ℂ) • 1) = 0 := by
  have e : slash (-vec p) - (m : ℂ) • (1 : Matrix Spin Spin ℂ) = -(slash (vec p) + (m : ℂ) • 1) := by rw [slash_neg]; module
  cases anti <;> cases out <;> simp only [outer, into, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, neg_neg]
  · exact u_dirac o h
  · exact u_row_dirac o h
  · rw [e, vecMul_neg, v_row_dirac o, neg_zero]
  · rw [e, neg_mulVec, v_dirac o, neg_zero]

/-! ### Lengths, and sums over helicities -/

theorem row_halves (l r l' r' : ℝ) (p : Real4) (h k : Bool) :
    row (halves l r (along p h)) ⬝ᵥ halves l' r' (along p k) = if h = k then ((r * l' + l * r' : ℝ) : ℂ) else 0 := by
  have e := along_unit p h k
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply] at e
  simp only [row, halves, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, map_mul, conj_ofReal]
  simp only [← starRingEnd_apply] at e
  trans ((r * l' + l * r' : ℝ) : ℂ) * (conj (along p h 0) * along p k 0 + conj (along p h 1) * along p k 1)
  · push_cast; ring
  · rw [e]; split_ifs <;> simp

theorem star_halves (l r l' r' : ℝ) (p : Real4) (h k : Bool) :
    star (halves l r (along p h)) ⬝ᵥ halves l' r' (along p k) = if h = k then ((l * l' + r * r' : ℝ) : ℂ) else 0 := by
  have e := along_unit p h k
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, ← starRingEnd_apply] at e
  simp only [halves, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.star_apply, ← starRingEnd_apply, map_mul,
    conj_ofReal]
  trans ((l * l' + r * r' : ℝ) : ℂ) * (conj (along p h 0) * along p k 0 + conj (along p h 1) * along p k 1)
  · push_cast; ring
  · rw [e]; split_ifs <;> simp

/-- `ū u = 2m`, and nothing between the two helicities. -/
theorem u_bar_u {p : Real4} {m : ℝ} (o : OnShell p m) (h k : Bool) : row (u p m h) ⬝ᵥ u p m k = if h = k then ((2 * m : ℝ) : ℂ) else 0 := by
  have c : (plus p : ℂ) * minus p m = m := by exact_mod_cast plus_minus o
  cases h <;> cases k <;> simp only [u, row_halves] <;> simp <;> linear_combination 2 * c

/-- `v̄ v = −2m`. -/
theorem v_bar_v {p : Real4} {m : ℝ} (o : OnShell p m) (h k : Bool) : row (v p m h) ⬝ᵥ v p m k = if h = k then ((-(2 * m) : ℝ) : ℂ) else 0 := by
  have c : (plus p : ℂ) * minus p m = m := by exact_mod_cast plus_minus o
  cases h <;> cases k <;> simp only [v, row_halves] <;> simp <;> linear_combination -2 * c

/-- `ū v = 0`. -/
theorem u_bar_v (p : Real4) (m : ℝ) (h k : Bool) : row (u p m h) ⬝ᵥ v p m k = 0 := by
  cases h <;> cases k <;> simp only [u, v, row_halves] <;> simp <;> ring

/-- `u† u = 2E`, the norm that the formulas for rates count on. -/
theorem u_star_u {p : Real4} {m : ℝ} (o : OnShell p m) (h k : Bool) : star (u p m h) ⬝ᵥ u p m k = if h = k then ((2 * p 0 : ℝ) : ℂ) else 0 := by
  have a : (plus p : ℂ) ^ 2 = p 0 + size p := by exact_mod_cast plus_sq o
  have b : (minus p m : ℂ) ^ 2 = p 0 - size p := by exact_mod_cast minus_sq o
  cases h <;> cases k <;> simp only [u, star_halves] <;> simp <;> linear_combination a + b

/-- `v† v = 2E`. -/
theorem v_star_v {p : Real4} {m : ℝ} (o : OnShell p m) (h k : Bool) : star (v p m h) ⬝ᵥ v p m k = if h = k then ((2 * p 0 : ℝ) : ℂ) else 0 := by
  have a : (plus p : ℂ) ^ 2 = p 0 + size p := by exact_mod_cast plus_sq o
  have b : (minus p m : ℂ) ^ 2 = p 0 - size p := by exact_mod_cast minus_sq o
  cases h <;> cases k <;> simp only [v, star_halves] <;> simp <;> linear_combination a + b

theorem halves_row (l r : ℝ) (p : Real4) (h : Bool) :
    vecMulVec (halves l r (along p h)) (row (halves l r (along p h)))
      = fromBlocks (((l * r : ℝ) : ℂ) • ray p h) (((l ^ 2 : ℝ) : ℂ) • ray p h) (((r ^ 2 : ℝ) : ℂ) • ray p h) (((l * r : ℝ) : ℂ) • ray p h) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [vecMulVec_apply, halves, row, ray, conj_ofReal] <;> ring

/-- `Σ u ū = p̸ + m`. -/
theorem u_sum {p : Real4} {m : ℝ} (o : OnShell p m) : ∑ h, vecMulVec (u p m h) (row (u p m h)) = slash (vec p) + (m : ℂ) • 1 := by
  have a := plus_sq o; have b := minus_sq o; have c := plus_minus o
  rw [Fintype.sum_bool, u, u, halves_row, halves_row, fromBlocks_add, slash, sig_vec, bar_vec, ← ray_sub, ← ray_add p, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add,
    ← ray_add p, mul_comm (minus p m), c, a, b]
  congr 1 <;> push_cast <;> module

/-- `Σ v v̄ = p̸ − m`. -/
theorem v_sum {p : Real4} {m : ℝ} (o : OnShell p m) : ∑ h, vecMulVec (v p m h) (row (v p m h)) = slash (vec p) - (m : ℂ) • 1 := by
  have a := plus_sq o; have b := minus_sq o; have c := plus_minus o
  rw [Fintype.sum_bool, v, v, halves_row, halves_row, fromBlocks_add, slash, sig_vec, bar_vec, ← ray_sub, ← ray_add p, ← fromBlocks_one, fromBlocks_smul,
    sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, ← ray_add p, mul_neg, mul_neg, mul_comm (minus p m), c, neg_sq, neg_sq, a, b]
  congr 1 <;> push_cast <;> module

/-- Without a mass each helicity by itself is one half of `p̸`. This is what the code uses for a neutrino, which has `u` with `h = −1` only, and its antiparticle, with `h = +1` only. -/
theorem left_sum {p : Real4} (o : OnShell p 0) :
    vecMulVec (u p 0 false) (row (u p 0 false)) = PL * slash (vec p) ∧ vecMulVec (v p 0 true) (row (v p 0 true)) = PL * slash (vec p) := by
  have a := plus_sq o
  have e : p 0 = size p := by
    have := o.shell; have := size_sq p; have := size_nonneg p; have := o.pos
    nlinarith
  have z : minus p 0 = 0 := by simp [minus]
  have t : sig (vec p) = ((2 * size p : ℝ) : ℂ) • ray p false := by
    rw [sig_vec, ← ray_sub, ← ray_add p, e]; push_cast; module
  have q : p 0 + size p = 2 * size p := by linarith
  constructor
  · rw [u, halves_row, z, a, q, slash, PL, fromBlocks_multiply, t]; simp
  · rw [v, halves_row, z, a, q, slash, PL, fromBlocks_multiply, t]; simp

/-- The other helicity is the other half. -/
theorem right_sum {p : Real4} (o : OnShell p 0) :
    vecMulVec (u p 0 true) (row (u p 0 true)) = PR * slash (vec p) ∧ vecMulVec (v p 0 false) (row (v p 0 false)) = PR * slash (vec p) := by
  have a := u_sum o
  have b := v_sum o
  rw [Fintype.sum_bool, (left_sum o).1] at a
  rw [Fintype.sum_bool, (left_sum o).2] at b
  have c : slash (vec p) = PL * slash (vec p) + PR * slash (vec p) := by rw [← add_mul, PL_add_PR, one_mul]
  constructor
  · apply add_right_cancel (b := PL * slash (vec p)); rw [a]; conv_lhs => rw [c]
    simp [add_comm]
  · apply add_left_cancel (a := PL * slash (vec p)); rw [b]; conv_lhs => rw [c]
    simp

/-- A vertex with `P_L`, such as those of a neutrino, gives nothing for the helicity that is left out. -/
theorem left_out (p : Real4) : PL *ᵥ u p 0 true = 0 ∧ PL *ᵥ v p 0 false = 0 := by
  constructor <;> ext i <;> rcases i with i | i <;> simp [PL, u, v, halves, minus, fromBlocks_mulVec]

/-! ### A line inside a diagram -/

/-- `slash` in the code: `V·σ̄` for `up = 1` and `V·σ` for `up = −1`, times two components. -/
def slashed (up : ℂ) (V : Vec) (s : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(V 0 + up * V 3) * s 0 + up * (V 1 - I * V 2) * s 1, up * (V 1 + I * V 2) * s 0 + (V 0 - up * V 3) * s 1]

/-- `hsals` in the code: the same for a row on the left. -/
def hsals (up : ℂ) (V : Vec) (s : Fin 2 → ℂ) : Fin 2 → ℂ :=
  ![(V 0 + up * V 3) * s 0 + up * (V 1 + I * V 2) * s 1, up * (V 1 - I * V 2) * s 0 + (V 0 - up * V 3) * s 1]

/-- `[dr, di]` in `travel`, from `a = q² − m²` and `b = mΓ`, which is 0 where the code leaves widths out. -/
noncomputable def share (a b : ℝ) : ℂ := (a / (a ^ 2 + b ^ 2) : ℝ) + I * (-b / (a ^ 2 + b ^ 2) : ℝ)

/-- It is `1/(q² − m² + i m Γ)`. -/
theorem share_eq (a b : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : share a b = 1 / (a + I * b) := by
  have n : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
    have : a ^ 2 + b ^ 2 ≠ 0 := by rcases h with h | h <;> positivity
    exact_mod_cast this
  have f : ((a : ℂ) + I * b) * (a - I * b) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by linear_combination -(b : ℂ) ^ 2 * I_mul_I
  have d : (a : ℂ) + I * b ≠ 0 := fun z => n (by rw [← f, z, zero_mul])
  rw [share, eq_div_iff d]
  push_cast
  field_simp
  linear_combination -(b : ℂ) ^ 2 * I_mul_I

/-- `travel` for a fermion whose arrow goes with the line, a column. `d` is `share`, and `p` the momentum along the line. -/
noncomputable def travelColumn (d : ℂ) (p : Vec) (m : ℝ) (ψ : Spin → ℂ) : Spin → ℂ :=
  Sum.elim (fun i => I * d * (slashed (-1) p (ψ ∘ .inr) i + m * ψ (.inl i))) (fun i => I * d * (slashed 1 p (ψ ∘ .inl) i + m * ψ (.inr i)))

/-- And for one whose arrow goes against it, a row, with `q = arrow·p = −p`. -/
noncomputable def travelRow (d : ℂ) (p : Vec) (m : ℝ) (ψ : Spin → ℂ) : Spin → ℂ :=
  Sum.elim (fun i => I * d * (hsals 1 (-p) (ψ ∘ .inr) i + m * ψ (.inl i))) (fun i => I * d * (hsals (-1) (-p) (ψ ∘ .inl) i + m * ψ (.inr i)))

/-- The column gets `i (p̸ + m) d` on its left. -/
theorem travel_column (d : ℂ) (p : Vec) (m : ℝ) (ψ : Spin → ℂ) : travelColumn d p m ψ = ((I * d) • (slash p + (m : ℂ) • 1)) *ᵥ ψ := by
  ext i
  rw [smul_mulVec, add_mulVec, smul_mulVec, one_mulVec, slash, fromBlocks_mulVec]
  rcases i with i | i <;> fin_cases i <;>
    simp only [travelColumn, slashed, sig, bar, mulVec, dotProduct, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply,
      zero_mulVec, Pi.zero_apply, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one] <;> ring

/-- The row gets `i (q̸ + m) d` on its right, with `q = −p` along the arrow. -/
theorem travel_row (d : ℂ) (p : Vec) (m : ℝ) (ψ : Spin → ℂ) : travelRow d p m ψ = ψ ᵥ* ((I * d) • (slash (-p) + (m : ℂ) • 1)) := by
  ext i
  rw [vecMul_smul, vecMul_add, vecMul_smul, vecMul_one, slash, vecMul_fromBlocks]
  rcases i with i | i <;> fin_cases i <;>
    simp only [travelRow, hsals, sig, bar, vecMul, dotProduct, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply,
      Pi.neg_apply, Matrix.of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Matrix.zero_apply] <;> ring

/-- `i (q̸ + m)/(q² − m²)`. -/
noncomputable def prop (q : Vec) (m : ℝ) : Matrix Spin Spin ℂ := (I * (1 / (dot q q - (m : ℂ) ^ 2))) • (slash q + (m : ℂ) • 1)

/-- The free Dirac field has the equation `(q̸ − m) ψ = 0` for a wave with momentum `q`, and `prop` is `i` times the inverse of what stands there, on either side. -/
theorem prop_inverse {q : Vec} {m : ℝ} (h : dot q q ≠ (m : ℂ) ^ 2) :
    (slash q - (m : ℂ) • 1) * prop q m = I • 1 ∧ prop q m * (slash q - (m : ℂ) • 1) = I • 1 := by
  have n : dot q q - (m : ℂ) ^ 2 ≠ 0 := sub_ne_zero.mpr h
  have a : (slash q - (m : ℂ) • 1) * (slash q + (m : ℂ) • 1) = (dot q q - (m : ℂ) ^ 2) • 1 := by
    simp only [sub_mul, mul_add, slash_sq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  have b : (slash q + (m : ℂ) • 1) * (slash q - (m : ℂ) • 1) = (dot q q - (m : ℂ) ^ 2) • 1 := by
    simp only [add_mul, mul_sub, slash_sq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  constructor
  · rw [prop, mul_smul_comm, a, smul_smul]; congr 1; field_simp
  · rw [prop, smul_mul_assoc, b, smul_smul]; congr 1; field_simp

theorem prop_eq_inv {q : Vec} {m : ℝ} (h : dot q q ≠ (m : ℂ) ^ 2) : prop q m = I • (slash q - (m : ℂ) • 1)⁻¹ := by
  have a := (prop_inverse h).1
  have : (slash q - (m : ℂ) • 1) * ((-I) • prop q m) = 1 := by
    rw [mul_smul_comm, a, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]
  rw [inv_eq_right_inv this, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]

/-- So what `travel` does, without a width and off the mass shell, is `i (q̸ − m)⁻¹` with `q` along the arrow, for a column and for a row. -/
theorem travel_inverse (p : Real4) (m : ℝ) (ψ : Spin → ℂ) (h : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m ≠ 0) :
    travelColumn (share (p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m) 0) (vec p) m ψ = (I • (slash (vec p) - (m : ℂ) • 1)⁻¹) *ᵥ ψ
      ∧ travelRow (share (p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m) 0) (vec p) m ψ = ψ ᵥ* (I • (slash (-vec p) - (m : ℂ) • 1)⁻¹) := by
  have e : dot (vec p) (vec p) - (m : ℂ) ^ 2 = ((p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 - m * m : ℝ) : ℂ) := by
    simp only [dot, vec]; push_cast; ring
  have n : dot (vec p) (vec p) ≠ (m : ℂ) ^ 2 := by
    rw [← sub_ne_zero, e]; exact_mod_cast h
  have n' : dot (-vec p) (-vec p) ≠ (m : ℂ) ^ 2 := by rwa [dot_neg_left, dot_neg_right, neg_neg]
  constructor
  · rw [travel_column, ← prop_eq_inv n, prop, e, share_eq _ _ (.inl h)]; simp
  · rw [travel_row, ← prop_eq_inv n', prop, dot_neg_left, dot_neg_right, neg_neg, e, share_eq _ _ (.inl h)]; simp

/-- A fermion line gives the same number from whichever end it is followed. -/
theorem either_end (d : ℂ) (q : Vec) (m : ℝ) (η ψ : Spin → ℂ) : travelRow d (-q) m η ⬝ᵥ ψ = η ⬝ᵥ travelColumn d q m ψ := by
  rw [travel_row, travel_column, neg_neg, dotProduct_mulVec]

/-- Where `(q̸ − m)` comes from: `i γ^μ ∂_μ` on the wave `ψ e^{−iq·x}`, whose slopes `∂^μ` are `−i q^μ ψ`, is `q̸ ψ`. -/
theorem dirac_operator (q : Vec) (ψ : Spin → ℂ) : ∑ μ, (I * eta μ) • (gam μ *ᵥ ((-I * q μ) • ψ)) = slash q *ᵥ ψ := by
  rw [slash_eq_sum, sum_mulVec]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [mulVec_smul, smul_smul, smul_mulVec]
  congr 1
  linear_combination -(eta μ * q μ) * I_mul_I

end QMKitChecks.Spinors
