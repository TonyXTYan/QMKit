/-
# A spin of any size, and how it is turned

`spin.matrices`, `spin.rotation` and the step `grow` that it is made of, in `python/qmkit/spin.py` and in `js/qmkit.js`, for a spin `j = n/2` whose states run
from `m = j`, place 0, down to `m = −j`, place `n`.

* `x_y`, `y_z`, `z_x` : the three matrices of `spin.matrices` obey `[Jx, Jy] = i Jz` and the two after it.
* `hermitian`, `whole_spin` : each is its own adjoint, and their squares add up to `j(j+1)`.
* `turn_zero`, `turn_derivative` : the matrix that `spin.rotation` makes by adding one spin of a half after the other is 1 for no angle, and its rate is
  `−i Jy` times itself.
* `turn_eq`, `rotation_eq` : so it is `e^{−i·angle·Jy}` for every size and every angle.
* `more_up`, `more_down` : the larger matrix is the smaller one with one more half that has turned as well, each of the two ways on its own; the code takes
  both and weighs them.
* `turn_add`, `turn_orthogonal` : turns about one axis add up, and each keeps the length of every state, so that the squares in a column are chances.

Not here: `spin.kernel` and `spin.evolve`, and rounding.
-/
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.NoncommRing

open Real Matrix

namespace QMKitChecks.Spin

/-! ### The three matrices -/

/-- `beside` in `spin.matrices`: half of `√(j(j+1) − m(m+1))` between the places `i` and `i + 1`. -/
noncomputable def beside (n i : ℕ) : ℝ := √((i + 1) * (n - i)) / 2

/-- `np.diag(beside, 1)`: the numbers above the diagonal. -/
noncomputable def up (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := of fun a b => if (b : ℕ) = a + 1 then beside n a else 0

/-- `np.diag(beside, -1)`: the same numbers below it. -/
noncomputable def down (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := of fun a b => if (a : ℕ) = b + 1 then beside n b else 0

/-- `np.diag(n / 2 - np.arange(n + 1))`. -/
noncomputable def level (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := diagonal fun a => (n : ℝ) / 2 - (a : ℕ)

/-- A real matrix as a complex one. -/
noncomputable abbrev cplx {ι : Type*} (M : Matrix ι ι ℝ) : Matrix ι ι ℂ := M.map Complex.ofReal

/-- `matrices(j)["x"]`. -/
noncomputable def Jx (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := cplx (up n + down n)

/-- `matrices(j)["y"]`. -/
noncomputable def Jy (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Complex.I • cplx (down n - up n)

/-- `matrices(j)["z"]`. -/
noncomputable def Jz (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := cplx (level n)

/-- A list of `n + 1` numbers, 0 past its end. -/
def pad {n : ℕ} (v : Fin (n + 1) → ℝ) (i : ℕ) : ℝ := if h : i < n + 1 then v ⟨i, h⟩ else 0

theorem beside_end (n : ℕ) : beside n n = 0 := by simp [beside]

theorem beside_sq {n i : ℕ} (h : i ≤ n) : beside n i ^ 2 = (i + 1) * (n - i) / 4 := by
  have : (0 : ℝ) ≤ n - i := sub_nonneg.2 (by exact_mod_cast h)
  rw [beside, div_pow, sq_sqrt (by positivity)]
  norm_num

theorem up_mul {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (a b : Fin (n + 1)) :
    (up n * M) a b = beside n a * pad (fun x => M x b) (a + 1) := by
  rw [Matrix.mul_apply, pad]
  split
  · rename_i h
    rw [Finset.sum_eq_single ⟨(a : ℕ) + 1, h⟩]
    · simp [up]
    · intro c _ hc
      have : (c : ℕ) ≠ a + 1 := fun e => hc (Fin.ext e)
      simp [up, this]
    · simp
  · rename_i h
    refine (Finset.sum_eq_zero fun c _ => ?_).trans (by simp)
    have : (c : ℕ) ≠ a + 1 := by omega
    simp [up, this]

theorem down_mul {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (a b : Fin (n + 1)) :
    (down n * M) a b = if (a : ℕ) = 0 then 0 else beside n (a - 1) * pad (fun x => M x b) (a - 1) := by
  rw [Matrix.mul_apply]
  split
  · refine Finset.sum_eq_zero fun c _ => ?_
    have : (a : ℕ) ≠ c + 1 := by omega
    simp [down, this]
  · have ha : (a : ℕ) - 1 < n + 1 := by omega
    rw [pad, dite_eq_left ha, Finset.sum_eq_single ⟨(a : ℕ) - 1, ha⟩]
    · have : (a : ℕ) = a - 1 + 1 := by omega
      simp [down, ← this]
    · intro c _ hc
      have : (a : ℕ) ≠ c + 1 := fun e => hc (Fin.ext (by simp [e]))
      simp [down, this]
    · simp

/-- The two halves of `Jx`: `[J₊, J₋] = 2 Jz`, a quarter of it. -/
theorem up_down (n : ℕ) : up n * down n - down n * up n = (1 / 2 : ℝ) • level n := by
  ext a b
  rw [Matrix.sub_apply, up_mul, down_mul, Matrix.smul_apply, level, Matrix.diagonal_apply]
  have ha := a.2
  have hb := b.2
  by_cases hab : a = b
  · subst hab
    have h1 : beside n a * pad (fun x => down n x a) (a + 1) = beside n a ^ 2 := by
      unfold pad
      split
      · simp [down, sq]
      · have : (a : ℕ) = n := by omega
        rw [this, beside_end]; simp
    rw [h1, beside_sq (by omega)]
    by_cases h0 : (a : ℕ) = 0
    · simp [h0]; ring
    · have e : (a : ℕ) = a - 1 + 1 := by omega
      have h2 : beside n (a - 1) * pad (fun x => up n x a) (a - 1) = beside n (a - 1) ^ 2 := by
        rw [pad, dite_eq_left (by omega)]
        simp [up, ← e, sq]
      have e' : (((a : ℕ) - 1 : ℕ) : ℝ) = (a : ℕ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [ite_eq_right h0, h2, beside_sq (by omega), e']
      simp; ring
  · have hv : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
    have h1 : pad (fun x => down n x b) (a + 1) = 0 := by unfold pad; split <;> simp [down, hv]
    have h2 : (if (a : ℕ) = 0 then (0 : ℝ) else beside n (a - 1) * pad (fun x => up n x b) (a - 1)) = 0 := by
      split
      · rfl
      · have : (b : ℕ) ≠ a - 1 + 1 := by omega
        unfold pad; split <;> simp [up, this]
    rw [h1, h2]; simp [hab]

theorem level_up (n : ℕ) : level n * up n - up n * level n = up n := by
  ext a b
  rw [Matrix.sub_apply, level, diagonal_mul, mul_diagonal]
  by_cases h : (b : ℕ) = a + 1
  · simp only [up, of_apply, h, ite_true]; push_cast; ring
  · simp [up, h]

theorem level_down (n : ℕ) : level n * down n - down n * level n = -down n := by
  ext a b
  rw [Matrix.sub_apply, level, diagonal_mul, mul_diagonal, Matrix.neg_apply]
  by_cases h : (a : ℕ) = b + 1
  · simp only [down, of_apply, h, ite_true]; push_cast; ring
  · simp [down, h]

theorem squares (n : ℕ) : 2 • (up n * down n) + 2 • (down n * up n) + level n * level n = ((n : ℝ) / 2 * (n / 2 + 1)) • 1 := by
  have h : down n * up n = up n * down n - (1 / 2 : ℝ) • level n := by rw [← up_down]; abel
  rw [h]
  ext a b
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, up_mul, Matrix.smul_apply, Matrix.smul_apply, level,
    diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    have h1 : beside n a * pad (fun x => down n x a) (a + 1) = beside n a ^ 2 := by
      unfold pad
      split
      · simp [down, sq]
      · have : (a : ℕ) = n := by omega
        rw [this, beside_end]; simp
    rw [h1, beside_sq (by omega)]
    simp; ring
  · have hv : (a : ℕ) ≠ b := fun e => hab (Fin.ext e)
    have h1 : pad (fun x => down n x b) (a + 1) = 0 := by unfold pad; split <;> simp [down, hv]
    rw [h1]; simp [hab]

theorem cplx_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : cplx (A * B) = cplx A * cplx B := Matrix.map_mul (f := Complex.ofRealHom)

theorem cplx_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : cplx (A + B) = cplx A + cplx B := by ext; simp

theorem cplx_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : cplx (A - B) = cplx A - cplx B := by ext; simp

theorem cplx_smul {n : ℕ} (r : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : cplx (r • A) = (r : ℂ) • cplx A := by ext; simp

/-- **`[Jx, Jy] = i Jz`** for the matrices of `spin.matrices`, whatever the size of the spin. -/
theorem x_y (n : ℕ) : Jx n * Jy n - Jy n * Jx n = Complex.I • Jz n := by
  have h : (up n + down n) * (down n - up n) - (down n - up n) * (up n + down n) = level n := by
    have := up_down n
    calc _ = (2 : ℝ) • (up n * down n - down n * up n) := by rw [two_smul]; noncomm_ring
      _ = _ := by rw [this, smul_smul]; norm_num
  rw [Jx, Jy, Jz, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← cplx_mul, ← cplx_mul, ← cplx_sub, h]

/-- **`[Jy, Jz] = i Jx`.** -/
theorem y_z (n : ℕ) : Jy n * Jz n - Jz n * Jy n = Complex.I • Jx n := by
  have h : (down n - up n) * level n - level n * (down n - up n) = up n + down n := by
    calc _ = (level n * up n - up n * level n) - (level n * down n - down n * level n) := by noncomm_ring
      _ = _ := by rw [level_up, level_down, sub_neg_eq_add]
  rw [Jx, Jy, Jz, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← cplx_mul, ← cplx_mul, ← cplx_sub, h]

/-- **`[Jz, Jx] = i Jy`.** -/
theorem z_x (n : ℕ) : Jz n * Jx n - Jx n * Jz n = Complex.I • Jy n := by
  have h : level n * (up n + down n) - (up n + down n) * level n = up n - down n := by
    calc _ = (level n * up n - up n * level n) + (level n * down n - down n * level n) := by noncomm_ring
      _ = _ := by rw [level_up, level_down, sub_eq_add_neg]
  rw [Jx, Jy, Jz, ← cplx_mul, ← cplx_mul, ← cplx_sub, h, smul_smul, Complex.I_mul_I, cplx_sub, cplx_sub, neg_one_smul, neg_sub]

/-- **`Jx² + Jy² + Jz² = j(j+1)`**, with `j = n/2`. -/
theorem whole_spin (n : ℕ) : Jx n * Jx n + Jy n * Jy n + Jz n * Jz n = ((n : ℂ) / 2 * (n / 2 + 1)) • 1 := by
  have h : (up n + down n) * (up n + down n) - (down n - up n) * (down n - up n) + level n * level n = ((n : ℝ) / 2 * (n / 2 + 1)) • 1 := by
    rw [← squares]; noncomm_ring
  rw [Jx, Jy, Jz, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, ← sub_eq_add_neg,
    ← cplx_mul, ← cplx_mul, ← cplx_mul, ← cplx_sub, ← cplx_add, h]
  ext a b
  by_cases hab : a = b <;> simp [hab]

theorem up_transpose (n : ℕ) : (up n)ᵀ = down n := by
  ext a b; simp [up, down]

theorem down_transpose (n : ℕ) : (down n)ᵀ = up n := by rw [← up_transpose, transpose_transpose]

/-- **The three are Hermitian.** -/
theorem hermitian (n : ℕ) : (Jx n).IsHermitian ∧ (Jy n).IsHermitian ∧ (Jz n).IsHermitian := by
  have h1 (a b : Fin (n + 1)) : up n a b = down n b a := by rw [← up_transpose, transpose_apply]
  refine ⟨?_, ?_, ?_⟩ <;> ext a b
  · simp [Jx, conjTranspose_apply, h1, add_comm]
  · simp only [Jy, conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.sub_apply, h1, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    push_cast; ring
  · by_cases hab : a = b
    · simp [Jz, level, conjTranspose_apply, hab]
    · simp [Jz, level, conjTranspose_apply, hab, Ne.symm hab]

/-! ### Growing the turn -/

/-- `grow(d, c, s)`: from the matrix `d` for a spin with `k` states to one with `k + 1`, block by block as the code adds them. A matrix is a function of the
places here, 0 outside. -/
noncomputable def grow (k : ℕ) (d : ℕ → ℕ → ℝ) (c s : ℝ) (a b : ℕ) : ℝ :=
  ((if a < k ∧ b < k then c * (√(k - a) * √(k - b)) * d a b else 0)
    + (if (1 ≤ a ∧ a ≤ k) ∧ b < k then s * (√a * √(k - b)) * d (a - 1) b else 0)
    - (if a < k ∧ 1 ≤ b ∧ b ≤ k then s * (√(k - a) * √b) * d a (b - 1) else 0)
    + (if (1 ≤ a ∧ a ≤ k) ∧ 1 ≤ b ∧ b ≤ k then c * (√a * √b) * d (a - 1) (b - 1) else 0)) / k

/-- The loop: from the 1 × 1 matrix 1, `n` steps with the same `c` and `s`. -/
noncomputable def grown (c s : ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => fun a b => if a = 0 ∧ b = 0 then 1 else 0
  | n + 1 => grow (n + 1) (grown c s n) c s

/-- `rotation(j, angle)` for `n = 2j`, with `c` and `s` the cosine and the sine of half the angle. -/
noncomputable def turn (n : ℕ) (θ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := of fun a b => grown (cos (θ / 2)) (sin (θ / 2)) n a b

theorem grown_outside (c s : ℝ) (n a b : ℕ) (h : n < a ∨ n < b) : grown c s n a b = 0 := by
  cases n with
  | zero => simp only [grown]; exact ite_eq_right (by omega)
  | succ n =>
    simp only [grown, grow]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    simp

/-- The four blocks need no borders: outside them either a root or the smaller matrix is 0. -/
theorem grown_succ (c s : ℝ) (n a b : ℕ) (ha : a ≤ n + 1) (hb : b ≤ n + 1) : grown c s (n + 1) a b
    = (√(n + 1 - b) * (c * (√(n + 1 - a) * grown c s n a b) + s * (√a * grown c s n (a - 1) b))
      + √b * (c * (√a * grown c s n (a - 1) (b - 1)) - s * (√(n + 1 - a) * grown c s n a (b - 1)))) / (n + 1) := by
  have h1 : (if a < n + 1 ∧ b < n + 1 then c * (√(((n + 1 : ℕ) : ℝ) - a) * √(((n + 1 : ℕ) : ℝ) - b)) * grown c s n a b else 0)
      = c * (√(n + 1 - a) * √(n + 1 - b)) * grown c s n a b := by
    split
    · push_cast; rfl
    · rw [grown_outside c s n a b (by omega), mul_zero]
  have h2 : (if (1 ≤ a ∧ a ≤ n + 1) ∧ b < n + 1 then s * (√a * √(((n + 1 : ℕ) : ℝ) - b)) * grown c s n (a - 1) b else 0)
      = s * (√a * √(n + 1 - b)) * grown c s n (a - 1) b := by
    split
    · push_cast; rfl
    · by_cases h : a = 0
      · simp [h]
      · rw [grown_outside c s n _ b (by omega), mul_zero]
  have h3 : (if a < n + 1 ∧ 1 ≤ b ∧ b ≤ n + 1 then s * (√(((n + 1 : ℕ) : ℝ) - a) * √b) * grown c s n a (b - 1) else 0)
      = s * (√(n + 1 - a) * √b) * grown c s n a (b - 1) := by
    split
    · push_cast; rfl
    · by_cases h : b = 0
      · simp [h]
      · rw [grown_outside c s n a _ (by omega), mul_zero]
  have h4 : (if (1 ≤ a ∧ a ≤ n + 1) ∧ 1 ≤ b ∧ b ≤ n + 1 then c * (√a * √b) * grown c s n (a - 1) (b - 1) else 0)
      = c * (√a * √b) * grown c s n (a - 1) (b - 1) := by
    split
    · rfl
    · have : a = 0 ∨ b = 0 := by omega
      rcases this with h | h <;> simp [h]
  rw [grown, grow, h1, h2, h3, h4]
  push_cast
  ring

/-- For no angle nothing is turned. -/
theorem grown_one (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) : grown 1 0 n a b = if a = b then 1 else 0 := by
  induction n generalizing a b with
  | zero => simp only [grown]; congr 1; simp; omega
  | succ n ih =>
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have ha' : (0 : ℝ) ≤ n + 1 - a := sub_nonneg.2 (by exact_mod_cast ha)
    have first : √(n + 1 - b) * (√(n + 1 - a) * grown 1 0 n a b) = if a = b then (n + 1 - a : ℝ) else 0 := by
      by_cases h : a ≤ n ∧ b ≤ n
      · rw [ih a b h.1 h.2]
        split
        · rename_i e; subst e; rw [mul_one, mul_self_sqrt ha']
        · simp
      · rw [grown_outside 1 0 n a b (by omega)]
        split
        · rename_i e; subst e
          have : a = n + 1 := by omega
          rw [this]; push_cast; ring
        · simp
    have second : √b * (√a * grown 1 0 n (a - 1) (b - 1)) = if a = b then (a : ℝ) else 0 := by
      by_cases h0 : a = 0 ∨ b = 0
      · split
        · rename_i e; subst e
          have : a = 0 := by omega
          simp [this]
        · rcases h0 with h | h <;> simp [h]
      · rw [ih _ _ (by omega) (by omega)]
        by_cases e : a = b
        · subst e; simp
        · rw [ite_eq_right (by omega), ite_eq_right e]; simp
    rw [grown_succ _ _ _ _ _ ha hb]
    simp only [one_mul, zero_mul, add_zero, sub_zero]
    rw [first, second]
    split
    · field_simp; ring
    · simp

/-- What `down − up`, which is `−i Jy`, makes of a column `p`, at the place `a`. -/
noncomputable def rate (n : ℕ) (p : ℕ → ℝ) (a : ℕ) : ℝ := (if a = 0 then 0 else beside n (a - 1) * p (a - 1)) - beside n a * p (a + 1)

/-- The larger spin's matrix on a column with one more half up: the smaller one's, and half of the column with it down. -/
theorem rate_up (n a : ℕ) (ha : a ≤ n + 1) (p : ℕ → ℝ) :
    rate (n + 1) (fun x => √(n + 1 - x) * p x) a = √(n + 1 - a) * (if a ≤ n then rate n p a else 0) + √a * p (a - 1) / 2 := by
  have hx : (0 : ℝ) ≤ n + 1 - a := sub_nonneg.2 (by exact_mod_cast ha)
  have key : beside (n + 1) a * (√(n + 1 - ((a + 1 : ℕ) : ℝ)) * p (a + 1)) = √(n + 1 - a) * (if a ≤ n then beside n a * p (a + 1) else 0) := by
    split
    · have hy : (0 : ℝ) ≤ n - a := sub_nonneg.2 (by exact_mod_cast ‹a ≤ n›)
      simp only [beside]
      push_cast
      rw [sqrt_mul (by positivity), sqrt_mul (by positivity), show (n : ℝ) + 1 - (a + 1) = n - a by ring]
      ring
    · have : a = n + 1 := by omega
      rw [this, beside_end]; simp
  unfold rate
  rw [key]
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp
  · obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    have hi : (0 : ℝ) ≤ n - i := by push_cast at hx; linarith
    have e1 : beside (n + 1) i = √(i + 1) * √(n + 1 - i) / 2 := by rw [beside, sqrt_mul (by positivity)]; push_cast; rfl
    have e2 : beside n i = √(i + 1) * √(n - i) / 2 := by rw [beside, sqrt_mul (by positivity)]
    have s1 : √((n : ℝ) + 1 - i) ^ 2 = n + 1 - i := sq_sqrt (by linarith)
    have s2 : √((n : ℝ) - i) ^ 2 = n - i := sq_sqrt hi
    have e3 : √((n : ℝ) + 1 - ((i + 1 : ℕ) : ℝ)) = √(n - i) := by congr 1; push_cast; ring
    rw [e3, e1]
    split
    · rw [e2]; push_cast
      linear_combination (√((i : ℝ) + 1) * p i / 2) * s1 - (√((i : ℝ) + 1) * p i / 2) * s2
    · obtain rfl : i = n := by omega
      push_cast
      linear_combination (√((i : ℝ) + 1) * p i / 2) * s1

/-- And on a column with one more half down: the smaller one's, less half of the column with it up. -/
theorem rate_down (n a : ℕ) (ha : a ≤ n + 1) (p : ℕ → ℝ) :
    rate (n + 1) (fun x => √x * p (x - 1)) a = √a * rate n p (a - 1) - √(n + 1 - a) * p a / 2 := by
  have hx : (0 : ℝ) ≤ n + 1 - a := sub_nonneg.2 (by exact_mod_cast ha)
  have e0 : beside (n + 1) a = √(a + 1) * √(n + 1 - a) / 2 := by rw [beside, sqrt_mul (by positivity)]; push_cast; rfl
  have t0 : √((a : ℝ) + 1) ^ 2 = a + 1 := sq_sqrt (by positivity)
  unfold rate
  rw [e0]
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp; ring
  · obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    have hi : (0 : ℝ) ≤ n - i := by push_cast at hx; linarith
    have t1 : √((i : ℝ) + 1) ^ 2 = i + 1 := sq_sqrt (by positivity)
    have e2 : beside n i = √(i + 1) * √(n - i) / 2 := by rw [beside, sqrt_mul (by positivity)]
    have e3 : √((n : ℝ) + 1 - ((i + 1 : ℕ) : ℝ)) = √(n - i) := by congr 1; push_cast; ring
    have e4 : beside (n + 1) i * √(i : ℝ) = √((i : ℝ) + 1) * (if i = 0 then 0 else beside n (i - 1)) := by
      split
      · rename_i h; simp [h]
      · rename_i h
        have ei : (((i - 1 : ℕ) : ℝ)) = i - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [beside, beside, ei, sqrt_mul (by positivity), show (i : ℝ) - 1 + 1 = i by ring, sqrt_mul (by positivity)]
        push_cast
        rw [show (n : ℝ) + 1 - i = n - (i - 1) by ring]
        ring
    simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
    rw [e3, e2]
    push_cast at t0 ⊢
    have e5 : (if i = 0 then (0 : ℝ) else beside n (i - 1) * p (i - 1)) = (if i = 0 then 0 else beside n (i - 1)) * p (i - 1) := by split <;> simp
    rw [e5]
    linear_combination p (i - 1) * e4 - (√((n : ℝ) - i) * p (i + 1) / 2) * t0 + (√((n : ℝ) - i) * p (i + 1) / 2) * t1

theorem cos_half (θ : ℝ) : HasDerivAt (fun θ => cos (θ / 2)) (-sin (θ / 2) / 2) θ := by
  convert ((hasDerivAt_id' θ).div_const 2).cos using 1; ring

theorem sin_half (θ : ℝ) : HasDerivAt (fun θ => sin (θ / 2)) (cos (θ / 2) / 2) θ := by
  convert ((hasDerivAt_id' θ).div_const 2).sin using 1; ring

/-- What a column hands on with one more half up, with the root that is 0 where there is nothing to hand on. -/
theorem up_part_of {n : ℕ} {θ : ℝ} (ih : ∀ a b : ℕ, a ≤ n → b ≤ n → HasDerivAt (fun θ => grown (cos (θ / 2)) (sin (θ / 2)) n a b)
      (rate n (fun x => grown (cos (θ / 2)) (sin (θ / 2)) n x b) a) θ) (a : ℕ) (ha : a ≤ n + 1) (x : ℕ) :
    HasDerivAt (fun θ => √(n + 1 - a) * grown (cos (θ / 2)) (sin (θ / 2)) n a x)
      (√(n + 1 - a) * (if a ≤ n then rate n (fun y => grown (cos (θ / 2)) (sin (θ / 2)) n y x) a else 0)) θ := by
  by_cases h : a ≤ n
  · by_cases hx : x ≤ n
    · rw [ite_eq_left h]; exact (ih a x h hx).const_mul _
    · have z (θ : ℝ) (y : ℕ) : grown (cos (θ / 2)) (sin (θ / 2)) n y x = 0 := grown_outside _ _ _ _ _ (by omega)
      simpa [z, rate] using hasDerivAt_const θ (0 : ℝ)
  · have : a = n + 1 := by omega
    subst this
    simpa using hasDerivAt_const θ (0 : ℝ)

/-- And with one more half down. -/
theorem down_part_of {n : ℕ} {θ : ℝ} (ih : ∀ a b : ℕ, a ≤ n → b ≤ n → HasDerivAt (fun θ => grown (cos (θ / 2)) (sin (θ / 2)) n a b)
      (rate n (fun x => grown (cos (θ / 2)) (sin (θ / 2)) n x b) a) θ) (a : ℕ) (ha : a ≤ n + 1) (x : ℕ) :
    HasDerivAt (fun θ => √a * grown (cos (θ / 2)) (sin (θ / 2)) n (a - 1) x) (√a * rate n (fun y => grown (cos (θ / 2)) (sin (θ / 2)) n y x) (a - 1)) θ := by
  by_cases h : a = 0
  · subst h; simpa using hasDerivAt_const θ (0 : ℝ)
  · by_cases hx : x ≤ n
    · exact (ih (a - 1) x (by omega) hx).const_mul _
    · have z (θ : ℝ) (y : ℕ) : grown (cos (θ / 2)) (sin (θ / 2)) n y x = 0 := grown_outside _ _ _ _ _ (by omega)
      simpa [z, rate] using hasDerivAt_const θ (0 : ℝ)

/-- The rate of the grown matrix is `down − up` on its columns. -/
theorem grown_derivative (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) (θ : ℝ) :
    HasDerivAt (fun θ => grown (cos (θ / 2)) (sin (θ / 2)) n a b) (rate n (fun x => grown (cos (θ / 2)) (sin (θ / 2)) n x b) a) θ := by
  induction n generalizing a b with
  | zero =>
    obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simpa [grown, rate] using hasDerivAt_const θ (1 : ℝ)
  | succ n ih =>
    have hc := cos_half θ
    have hs := sin_half θ
    set d : ℝ → ℕ → ℕ → ℝ := fun θ => grown (cos (θ / 2)) (sin (θ / 2)) n with hd
    have h1 (x : ℕ) := up_part_of ih a ha x
    have h2 (x : ℕ) := down_part_of ih a ha x
    have whole := ((((hc.mul (h1 b)).add (hs.mul (h2 b))).const_mul √(n + 1 - b)).add
      (((hc.mul (h2 (b - 1))).sub (hs.mul (h1 (b - 1)))).const_mul √b)).div_const ((n : ℝ) + 1)
    have e : (fun θ => grown (cos (θ / 2)) (sin (θ / 2)) (n + 1) a b) = fun θ =>
        (√(n + 1 - b) * (cos (θ / 2) * (√(n + 1 - a) * d θ a b) + sin (θ / 2) * (√a * d θ (a - 1) b))
          + √b * (cos (θ / 2) * (√a * d θ (a - 1) (b - 1)) - sin (θ / 2) * (√(n + 1 - a) * d θ a (b - 1)))) / (n + 1) := by
      funext θ; rw [grown_succ _ _ _ _ _ ha hb]
    rw [e]
    refine whole.congr_deriv ?_
    have u1 := rate_up n a ha (fun y => d θ y b)
    have u2 := rate_up n a ha (fun y => d θ y (b - 1))
    have w1 := rate_down n a ha (fun y => d θ y b)
    have w2 := rate_down n a ha (fun y => d θ y (b - 1))
    -- The larger column, put together from the four that it is made of.
    have lin : rate (n + 1) (fun x => grown (cos (θ / 2)) (sin (θ / 2)) (n + 1) x b) a
        = (√(n + 1 - b) * (cos (θ / 2) * rate (n + 1) (fun x => √(n + 1 - x) * d θ x b) a + sin (θ / 2) * rate (n + 1) (fun x => √x * d θ (x - 1) b) a)
          + √b * (cos (θ / 2) * rate (n + 1) (fun x => √x * d θ (x - 1) (b - 1)) a - sin (θ / 2) * rate (n + 1) (fun x => √(n + 1 - x) * d θ x (b - 1)) a))
            / (n + 1) := by
      have g (x : ℕ) (hx : x ≤ n + 1) := grown_succ (cos (θ / 2)) (sin (θ / 2)) n x b hx hb
      unfold rate
      have g1 : beside (n + 1) a * grown (cos (θ / 2)) (sin (θ / 2)) (n + 1) (a + 1) b = beside (n + 1) a *
          ((√(n + 1 - b) * (cos (θ / 2) * (√(n + 1 - ((a + 1 : ℕ) : ℝ)) * d θ (a + 1) b) + sin (θ / 2) * (√((a + 1 : ℕ) : ℝ) * d θ (a + 1 - 1) b))
          + √b * (cos (θ / 2) * (√((a + 1 : ℕ) : ℝ) * d θ (a + 1 - 1) (b - 1))
            - sin (θ / 2) * (√(n + 1 - ((a + 1 : ℕ) : ℝ)) * d θ (a + 1) (b - 1)))) / (n + 1)) := by
        by_cases h : a = n + 1
        · rw [h, beside_end]; simp
        · rw [g (a + 1) (by omega)]
      rw [g1]
      split
      · ring
      · beta_reduce; rw [g (a - 1) (by omega)]; ring
    rw [lin, u1, u2, w1, w2]
    ring

/-- `down − up` on a matrix, column by column. -/
theorem down_up_mul {n : ℕ} (f : ℕ → ℕ → ℝ) (hf : ∀ b, f (n + 1) b = 0) (a b : Fin (n + 1)) :
    ((down n - up n) * of fun a b : Fin (n + 1) => f a b) a b = rate n (fun x => f x b) a := by
  have ha := a.2
  rw [Matrix.sub_mul, Matrix.sub_apply, up_mul, down_mul, rate]
  congr 1
  · split
    · rfl
    · rw [pad, dite_eq_left (by omega)]; rfl
  · rw [pad]
    split
    · rfl
    · have : (a : ℕ) = n := by omega
      rw [this, hf]

/-- **No angle, no turn.** -/
theorem turn_zero (n : ℕ) : turn n 0 = 1 := by
  ext a b
  rw [turn, of_apply, Matrix.one_apply, zero_div, cos_zero, sin_zero, grown_one _ _ _ (by omega) (by omega)]
  simp [Fin.ext_iff]

open scoped Matrix.Norms.Operator

/-- **The rate of the turn** is `−i Jy = down − up` times itself. -/
theorem turn_derivative (n : ℕ) (θ : ℝ) : HasDerivAt (turn n) ((down n - up n) * turn n θ) θ := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  have := down_up_mul (n := n) (grown (cos (θ / 2)) (sin (θ / 2)) n) (fun b => grown_outside _ _ _ _ _ (by omega)) a b
  rw [turn, this]
  exact grown_derivative n a b (by omega) (by omega) θ

/-- Whatever changes at the rate `down − up` times itself is what it was at the angle 0, turned. -/
theorem solves {n : ℕ} {W : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hW : ∀ θ, HasDerivAt W ((down n - up n) * W θ) θ) (θ : ℝ) :
    W θ = NormedSpace.exp (θ • (down n - up n)) * W 0 := by
  set G := down n - up n
  have h (θ : ℝ) : HasDerivAt (fun θ : ℝ => NormedSpace.exp (θ • -G) * W θ) 0 θ := by
    refine ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-G) θ).mul (hW θ)).congr_deriv ?_
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; exact neg_add_cancel _
  have c := is_const_of_deriv_eq_zero (fun θ => (h θ).differentiableAt) (fun θ => (h θ).deriv) θ 0
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at c
  have i : NormedSpace.exp (θ • G) * NormedSpace.exp (θ • -G) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (by rw [smul_neg]; exact (Commute.refl _).neg_right), ← smul_add]; simp
  calc W θ = (NormedSpace.exp (θ • G) * NormedSpace.exp (θ • -G)) * W θ := by rw [i, one_mul]
    _ = _ := by rw [Matrix.mul_assoc, c]

/-- **The matrix that is grown is the exponential** of the angle times `down − up`, in real numbers. -/
theorem turn_eq (n : ℕ) (θ : ℝ) : turn n θ = NormedSpace.exp (θ • (down n - up n)) := by
  rw [solves (turn_derivative n) θ, turn_zero, mul_one]

/-- **`spin.rotation` is `e^{−i·angle·Jy}`**, with the `Jy` of `spin.matrices`, for every size of the spin and every angle. -/
theorem rotation_eq (n : ℕ) (θ : ℝ) : cplx (turn n θ) = NormedSpace.exp ((-(Complex.I * θ)) • Jy n) := by
  have e : (-(Complex.I * θ)) • Jy n = cplx (θ • (down n - up n)) := by
    rw [Jy, smul_smul, cplx_smul]; congr 1; linear_combination (-(θ : ℂ)) * Complex.I_mul_I
  rw [e, turn_eq]
  exact NormedSpace.map_exp (Complex.ofRealHom.mapMatrix (m := Fin (n + 1))) (by
    exact continuous_id.matrix_map Complex.continuous_ofReal) _

/-- **Turns about one axis add up.** -/
theorem turn_add (n : ℕ) (θ φ : ℝ) : turn n (θ + φ) = turn n θ * turn n φ := by
  rw [turn_eq, turn_eq, turn_eq, add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl _).smul_left θ).smul_right φ

/-- The turn back is the transpose. -/
theorem turn_transpose (n : ℕ) (θ : ℝ) : (turn n θ)ᵀ = turn n (-θ) := by
  rw [turn_eq, turn_eq, ← Matrix.exp_transpose, transpose_smul, transpose_sub, up_transpose, down_transpose, neg_smul, ← smul_neg, neg_sub]

/-- **A turn keeps every length**: the grown matrix is orthogonal. -/
theorem turn_orthogonal (n : ℕ) (θ : ℝ) : (turn n θ)ᵀ * turn n θ = 1 ∧ turn n θ * (turn n θ)ᵀ = 1 := by
  rw [turn_transpose, ← turn_add, ← turn_add]
  simp [turn_zero]

/-- The squares of a column, the chances of the values of `m` along a tilted axis, add up to 1. -/
theorem chances (n : ℕ) (θ : ℝ) (b : Fin (n + 1)) : ∑ a, turn n θ a b ^ 2 = 1 := by
  have := congrFun (congrFun (turn_orthogonal n θ).1 b) b
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
  simpa [sq] using this

/-! ### One more half -/

theorem rate_combine (n a : ℕ) (c s : ℝ) (p q : ℕ → ℝ) : rate n (fun x => c * p x + s * q x) a = c * rate n p a + s * rate n q a := by
  unfold rate; split <;> ring

/-- A column that changes at the rate `down − up` and starts as a multiple `r` of the state `b` alone is `r` times the column `b` of the turn. -/
theorem column {n b : ℕ} (hb : b ≤ n) {r : ℝ} {w : ℝ → ℕ → ℝ} (hw : ∀ θ, ∀ a ≤ n, HasDerivAt (fun θ => w θ a) (rate n (w θ) a) θ)
    (h0 : ∀ θ, w θ (n + 1) = 0) (start : ∀ a ≤ n, w 0 a = if a = b then r else 0) (θ : ℝ) {a : ℕ} (ha : a ≤ n) :
    w θ a = r * grown (cos (θ / 2)) (sin (θ / 2)) n a b := by
  have h := solves (n := n) (W := fun θ => of fun a _ : Fin (n + 1) => w θ a) (fun θ => by
    refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
    rw [down_up_mul (fun a _ => w θ a) (fun _ => h0 θ) a b]
    exact hw θ a (by omega)) θ
  have h' := congrFun (congrFun h ⟨a, by omega⟩) 0
  rw [← turn_eq, Matrix.mul_apply, Finset.sum_eq_single ⟨b, by omega⟩] at h'
  · simp only [of_apply, turn] at h'
    rw [h', start b hb, ite_eq_left rfl, mul_comm]
  · intro c _ hc
    have : (c : ℕ) ≠ b := fun e => hc (Fin.ext e)
    simp only [of_apply]; rw [start c (by omega), ite_eq_right this, mul_zero]
  · simp

/-- **One more half up, turned**: `√(n+1−b)` times the column `b` of the larger spin is the column of the smaller one with a half that has turned with it,
`cos` of the way still up and `sin` of it down. The code averages this and the next one, weighted by how many halves are up and how many down. -/
theorem more_up (n : ℕ) (θ : ℝ) {a b : ℕ} (ha : a ≤ n + 1) (hb : b ≤ n) :
    cos (θ / 2) * (√(n + 1 - a) * grown (cos (θ / 2)) (sin (θ / 2)) n a b) + sin (θ / 2) * (√a * grown (cos (θ / 2)) (sin (θ / 2)) n (a - 1) b)
      = √(n + 1 - b) * grown (cos (θ / 2)) (sin (θ / 2)) (n + 1) a b := by
  refine column (w := fun θ a => cos (θ / 2) * (√(n + 1 - a) * grown (cos (θ / 2)) (sin (θ / 2)) n a b)
    + sin (θ / 2) * (√a * grown (cos (θ / 2)) (sin (θ / 2)) n (a - 1) b)) (by omega) (fun θ a ha => ?_) (fun θ => ?_) (fun a ha => ?_) θ ha
  · rw [rate_combine, rate_up n a ha (fun y => grown (cos (θ / 2)) (sin (θ / 2)) n y b), rate_down n a ha (fun y => grown (cos (θ / 2)) (sin (θ / 2)) n y b)]
    have g (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) := grown_derivative n a b ha hb θ
    exact (((cos_half θ).mul (up_part_of g a ha b)).add ((sin_half θ).mul (down_part_of g a ha b))).congr_deriv (by ring)
  · rw [grown_outside _ _ _ _ _ (by omega), grown_outside _ _ _ _ _ (by omega)]; simp
  · simp only [zero_div, cos_zero, sin_zero, one_mul, zero_mul, add_zero]
    by_cases h : a ≤ n
    · rw [grown_one n a b h hb]; split
      · rename_i e; rw [e, mul_one]
      · simp
    · rw [grown_outside _ _ _ _ _ (by omega), ite_eq_right (by omega), mul_zero]

/-- **One more half down, turned.** -/
theorem more_down (n : ℕ) (θ : ℝ) {a b : ℕ} (ha : a ≤ n + 1) (hb : b ≤ n) :
    cos (θ / 2) * (√a * grown (cos (θ / 2)) (sin (θ / 2)) n (a - 1) b) + -sin (θ / 2) * (√(n + 1 - a) * grown (cos (θ / 2)) (sin (θ / 2)) n a b)
      = √((b + 1 : ℕ) : ℝ) * grown (cos (θ / 2)) (sin (θ / 2)) (n + 1) a (b + 1) := by
  refine column (w := fun θ a => cos (θ / 2) * (√a * grown (cos (θ / 2)) (sin (θ / 2)) n (a - 1) b)
    + -sin (θ / 2) * (√(n + 1 - a) * grown (cos (θ / 2)) (sin (θ / 2)) n a b)) (by omega) (fun θ a ha => ?_) (fun θ => ?_) (fun a ha => ?_) θ ha
  · rw [rate_combine, rate_up n a ha (fun y => grown (cos (θ / 2)) (sin (θ / 2)) n y b), rate_down n a ha (fun y => grown (cos (θ / 2)) (sin (θ / 2)) n y b)]
    have g (a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) := grown_derivative n a b ha hb θ
    exact (((cos_half θ).mul (down_part_of g a ha b)).add ((sin_half θ).neg.mul (up_part_of g a ha b))).congr_deriv (by simp only [Pi.neg_apply]; ring)
  · rw [grown_outside _ _ _ _ _ (by omega), grown_outside _ _ _ _ _ (by omega)]; simp
  · simp only [zero_div, cos_zero, sin_zero, one_mul, neg_zero, zero_mul, add_zero]
    by_cases h : a = 0
    · subst h; simp
    · rw [grown_one n (a - 1) b (by omega) hb]
      by_cases e : a = b + 1
      · subst e; simp
      · rw [ite_eq_right (by omega), ite_eq_right e, mul_zero]

end QMKitChecks.Spin
