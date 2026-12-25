/-
A state as one hill in the plane of place and momentum: `momentsOf`, `turnedBy` and `hill` in `demos/feedback-cooling.js`. And the two times of a qubit in
`demos/qubit-decoherence.js`.
-/
import QMKitChecks.DecayLab
import QMKitChecks.Ghost
import Mathlib.MeasureTheory.Integral.Prod

/-!
# From a density matrix to a hill, and round the trap

The lab follows a cat or a number state by its density matrix until it is one round hill, and from there by five numbers: two means and three variances. `ħ = m = ω = 1`.

* `moments_right` : **the sums of `momentsOf` are the means of `x`, `p`, `x²`, `p²` and `(xp + px)/2`** in the lab's own matrices, if the last level it keeps is empty.
* `turned_right`, `turned_moves` : `turnedBy` turns the means and the variances by the matrix that solves `ẋ = p`, `ṗ = −x`, and `turned_keeps` : the energy and the area stay.
* `hill_whole`, `hill_top` : what is drawn as `πħW` is a normal density with these variances, and its top is the purity.
* `qubit_times` : `T₁` and `T₂` of the fading qubit are those of its jumps, warmth and random turns included.
-/

namespace QMKitChecks.Hills

open Matrix Finset ComplexConjugate

variable {n : ℕ}

/-! ### Means and variances -/

/-- One quantum fewer, on the levels that are kept. -/
noncomputable def lower (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := of fun i j => if (j : ℕ) = i + 1 then ((√(j : ℝ) : ℝ) : ℂ) else 0

/-- `ladder(n).x`: `√(i/2)` between `i − 1` and `i`. -/
noncomputable def place (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => if (j : ℕ) = i + 1 then ((√((j : ℝ) / 2) : ℝ) : ℂ) else if (i : ℕ) = j + 1 then ((√((i : ℝ) / 2) : ℝ) : ℂ) else 0

/-- `ladder(n).p`: `−i√(i/2)` above the diagonal and `i√(i/2)` below. -/
noncomputable def push (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  of fun i j => if (j : ℕ) = i + 1 then -Complex.I * ((√((j : ℝ) / 2) : ℝ) : ℂ) else if (i : ℕ) = j + 1 then Complex.I * ((√((i : ℝ) / 2) : ℝ) : ℂ) else 0

/-- `of(s, 1)` in `momentsOf`, with `root(i, s) = √((i + 1)…(i + s))`: here for `s = 1` and `s = 2`. -/
noncomputable def one (ρ : ℕ → ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n - 1), ((√(1 * ((i : ℝ) + 1)) : ℝ) : ℂ) * ρ (i + 1) i
@[inherit_doc one] noncomputable def two (ρ : ℕ → ℕ → ℂ) (n : ℕ) : ℂ := ∑ i ∈ range (n - 2), ((√(1 * ((i : ℝ) + 1) * ((i : ℝ) + 2)) : ℝ) : ℂ) * ρ (i + 2) i
/-- `N`. -/
noncomputable def count (ρ : ℕ → ℕ → ℂ) (n : ℕ) : ℝ := ∑ i ∈ range n, (i : ℝ) * (ρ i i).re

/-- A density matrix as a list of numbers, 0 past its end. -/
def full (ρ : Matrix (Fin n) (Fin n) ℂ) (i j : ℕ) : ℂ := if h : i < n ∧ j < n then ρ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

theorem half_root (x : ℝ) : ((√(x / 2) : ℝ) : ℂ) = ((√x : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.sqrt_div' x (by norm_num)]; congr 1; ring

theorem place_eq : place n = ((1 / √2 : ℝ) : ℂ) • (lower n + (lower n)ᴴ) := by
  ext i j
  simp only [place, lower, of_apply, Matrix.smul_apply, Matrix.add_apply, conjTranspose_apply, smul_eq_mul, apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal]
  split_ifs with h1 h2 <;> first | omega | (rw [half_root]; ring) | ring

theorem push_eq : push n = (-Complex.I * ((1 / √2 : ℝ) : ℂ)) • (lower n - (lower n)ᴴ) := by
  ext i j
  simp only [push, lower, of_apply, Matrix.smul_apply, Matrix.sub_apply, conjTranspose_apply, smul_eq_mul, apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal]
  split_ifs with h1 h2 <;> first | omega | (rw [half_root]; ring) | ring

theorem trace_lower (ρ : Matrix (Fin n) (Fin n) ℂ) : (ρ * lower n).trace = one (full ρ) n := by
  have e (a : Fin n) : (ρ * lower n) a a = if h : (a : ℕ) = 0 then 0 else ((√(1 * ((a : ℕ) : ℝ)) : ℝ) : ℂ) * full ρ a (a - 1) := by
    rw [Matrix.mul_apply]
    split_ifs with h
    · exact sum_eq_zero fun c _ => by rw [lower, of_apply, ite_eq_right (by omega), mul_zero]
    · have ha := a.2
      rw [sum_eq_single ⟨a - 1, by omega⟩, lower, of_apply, ite_eq_left (by simp; omega), full, dite_eq_left ⟨ha, by omega⟩]
      · rw [one_mul, mul_comm]
      · intro c _ hc
        have : (c : ℕ) ≠ a - 1 := fun h => hc (Fin.ext h)
        rw [lower, of_apply, ite_eq_right (by omega), mul_zero]
      · simp
  rw [trace, sum_congr rfl fun a _ => (diag_apply _ a).trans (e a),
    Fin.sum_univ_eq_sum_range (fun a => if h : a = 0 then (0 : ℂ) else ((√(1 * (a : ℝ)) : ℝ) : ℂ) * full ρ a (a - 1)) n, one]
  cases n with
  | zero => simp
  | succ n => rw [sum_range_succ']; simp

theorem trace_lower_sq (ρ : Matrix (Fin n) (Fin n) ℂ) : (ρ * (lower n * lower n)).trace = two (full ρ) n := by
  have q (i j : Fin n) : (lower n * lower n) i j = if (j : ℕ) = i + 2 then ((√(1 * ((i : ℕ) + 1 : ℝ) * ((i : ℕ) + 2)) : ℝ) : ℂ) else 0 := by
    rw [Matrix.mul_apply]
    split_ifs with h
    · have hj := j.2
      rw [sum_eq_single ⟨i + 1, by omega⟩, lower, of_apply, of_apply, ite_eq_left rfl, ite_eq_left (by simp; omega), ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), h]
      · push_cast; congr 3; ring
      · intro c _ hc
        have : (c : ℕ) ≠ i + 1 := fun h => hc (Fin.ext h)
        rw [lower, of_apply, ite_eq_right (by omega), zero_mul]
      · simp
    · refine sum_eq_zero fun c _ => ?_
      rw [lower, of_apply, of_apply]
      by_cases h1 : (c : ℕ) = i + 1
      · rw [ite_eq_right (by omega : ¬(j : ℕ) = c + 1), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have e (a : Fin n) : (ρ * (lower n * lower n)) a a = if h : (a : ℕ) < 2 then 0 else ((√(1 * (((a : ℕ) - 2 : ℕ) + 1 : ℝ) * (((a : ℕ) - 2 : ℕ) + 2)) : ℝ) : ℂ) * full ρ a (a - 2) := by
    rw [Matrix.mul_apply]
    split_ifs with h
    · exact sum_eq_zero fun c _ => by rw [q, ite_eq_right (by omega), mul_zero]
    · have ha := a.2
      rw [sum_eq_single ⟨a - 2, by omega⟩, q, ite_eq_left (by simp; omega), full, dite_eq_left ⟨ha, by omega⟩, mul_comm]
      · intro c _ hc
        have : (c : ℕ) ≠ a - 2 := fun h => hc (Fin.ext h)
        rw [q, ite_eq_right (by omega), mul_zero]
      · simp
  rw [trace, sum_congr rfl fun a _ => (diag_apply _ a).trans (e a),
    Fin.sum_univ_eq_sum_range (fun a => if h : a < 2 then (0 : ℂ) else ((√(1 * ((a - 2 : ℕ) + 1 : ℝ) * ((a - 2 : ℕ) + 2)) : ℝ) : ℂ) * full ρ a (a - 2)) n, two]
  generalize full ρ = f
  clear e q ρ
  obtain h | h := lt_or_ge n 2
  · rw [show n - 2 = 0 by omega, sum_range_zero]
    exact sum_eq_zero fun i hi => dite_eq_left (by have := mem_range.1 hi; omega)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_range_add, sum_range_succ, sum_range_one, show 2 + n - 2 = n by omega]
    simp only [show (0 : ℕ) < 2 by norm_num, show (1 : ℕ) < 2 by norm_num, dite_true, zero_add]
    refine sum_congr rfl fun i _ => ?_
    rw [dite_eq_right (by omega), show 2 + i - 2 = i by omega, show 2 + i = i + 2 by ring]

/-- What the two orders of up and down leave on the levels but the last: `i` and `i + 1`. -/
theorem ups_downs (i j : Fin n) (hi : (i : ℕ) + 1 < n) : ((lower n)ᴴ * lower n) i j = (if i = j then ((i : ℕ) : ℂ) else 0) ∧
    (lower n * (lower n)ᴴ) i j = if i = j then ((i : ℕ) : ℂ) + 1 else 0 := by
  have sq (x : ℕ) : ((√(x : ℝ) : ℝ) : ℂ) * ((√(x : ℝ) : ℝ) : ℂ) = x := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg x)]; push_cast; rfl
  constructor
  · rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, lower, of_apply, apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal]
    by_cases h0 : (i : ℕ) = 0
    · rw [sum_eq_zero fun c _ => by rw [ite_eq_right (by omega), zero_mul]]; simp [h0]
    · rw [sum_eq_single ⟨i - 1, by omega⟩]
      · by_cases h : i = j
        · subst h; rw [ite_eq_left (by simp; omega), ite_eq_left rfl, sq]
        · have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
          rw [ite_eq_left (by simp; omega), ite_eq_right (by simp; omega), ite_eq_right h, mul_zero]
      · intro c _ hc
        have : (c : ℕ) ≠ i - 1 := fun h => hc (Fin.ext h)
        rw [ite_eq_right (by omega), zero_mul]
      · simp
  · rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, lower, of_apply, apply_ite star, star_zero, Complex.star_def, Complex.conj_ofReal]
    rw [sum_eq_single ⟨i + 1, hi⟩]
    · by_cases h : i = j
      · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, sq]; push_cast; ring
      · have : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
        rw [ite_eq_left rfl, ite_eq_right (by simp; omega), ite_eq_right h, mul_zero]
    · intro c _ hc
      have : (c : ℕ) ≠ i + 1 := fun h => hc (Fin.ext h)
      rw [ite_eq_right (by omega), zero_mul]
    · simp

theorem trace_star {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.IsHermitian) (A : Matrix (Fin n) (Fin n) ℂ) : (ρ * Aᴴ).trace = conj (ρ * A).trace := by
  rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, h, trace_mul_comm]

/-- **The five numbers are the means of the state**: `x`, `p`, and with the squares of these added `⟨x²⟩`, `⟨p²⟩` and `⟨xp + px⟩/2`, in the matrices from which the lab makes
its Hamiltonian and its jumps. The last level has to be empty: `x²` needs the one above it. -/
theorem moments_right {ρ : Matrix (Fin n) (Fin n) ℂ} (h : ρ.IsHermitian) (h1 : ρ.trace = 1) (last : ∀ i j : Fin n, (j : ℕ) + 1 = n → ρ i j = 0) :
    let a := one (full ρ) n; let c := two (full ρ) n; let N := count (full ρ) n
    (ρ * place n).trace = ((√2 * a.re : ℝ) : ℂ) ∧ (ρ * push n).trace = ((√2 * a.im : ℝ) : ℂ) ∧
      (ρ * (place n * place n)).trace = ((N + 0.5 + c.re : ℝ) : ℂ) ∧ (ρ * (push n * push n)).trace = ((N + 0.5 - c.re : ℝ) : ℂ) ∧
      (ρ * (place n * push n + push n * place n)).trace / 2 = ((c.im : ℝ) : ℂ) := by
  intro a c N
  have r0 : (√2 : ℝ) ≠ 0 := by positivity
  have r1 : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have r2 : ((1 / √2 : ℝ) : ℂ) * 2 = ((√2 : ℝ) : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]; congr 1
    rw [one_div_mul_eq_div, div_eq_iff r0, Real.mul_self_sqrt (by norm_num)]
  have hA : (ρ * lower n).trace = a := trace_lower ρ
  have hA2 : (ρ * (lower n * lower n)).trace = c := trace_lower_sq ρ
  have hB : (ρ * (lower n)ᴴ).trace = conj a := by rw [trace_star h, hA]
  have hB2 : (ρ * ((lower n)ᴴ * (lower n)ᴴ)).trace = conj c := by rw [← conjTranspose_mul, trace_star h, hA2]
  have last' : ∀ i j : Fin n, (i : ℕ) + 1 = n → ρ i j = 0 := fun i j hi => by rw [← h.apply, last j i hi, star_zero]
  have diagonal_part (M : Matrix (Fin n) (Fin n) ℂ) (g : ℕ → ℂ) (hM : ∀ i j : Fin n, (i : ℕ) + 1 < n → M i j = if i = j then g i else 0) :
      (ρ * M).trace = ∑ i : Fin n, g i * ρ i i := by
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply, sum_eq_single i]
    · by_cases hi : (i : ℕ) + 1 < n
      · rw [hM i i hi, ite_eq_left rfl, mul_comm]
      · rw [last i i (by omega)]; ring
    · intro k _ hk
      by_cases hk1 : (k : ℕ) + 1 < n
      · rw [hM k i hk1, ite_eq_right hk, mul_zero]
      · rw [last i k (by omega), zero_mul]
    · simp
  have real (i : Fin n) : ρ i i = ((ρ i i).re : ℂ) := by
    have := h.apply i i; rw [Complex.star_def, Complex.conj_eq_iff_re] at this; exact this.symm
  have hN : ∑ i : Fin n, ((i : ℕ) : ℂ) * ρ i i = (N : ℂ) := by
    have e : N = ∑ i : Fin n, ((i : ℕ) : ℝ) * (ρ i i).re := by
      show ∑ i ∈ range n, (i : ℝ) * (full ρ i i).re = _
      rw [← Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) * (full ρ i i).re)]
      exact sum_congr rfl fun i _ => by rw [full, dite_eq_left ⟨i.2, i.2⟩]
    rw [e]; push_cast; exact sum_congr rfl fun i _ => by rw [← real i]
  have hD : (ρ * ((lower n)ᴴ * lower n)).trace = N := by
    rw [diagonal_part _ (fun i => (i : ℂ)) fun i j hi => (ups_downs i j hi).1, hN]
  have hU : (ρ * (lower n * (lower n)ᴴ)).trace = N + 1 := by
    rw [diagonal_part _ (fun i => (i : ℂ) + 1) fun i j hi => (ups_downs i j hi).2]
    simp only [add_mul, one_mul, sum_add_distrib, hN]
    exact congrArg _ h1
  have add_re (z : ℂ) : z + conj z = 2 * (z.re : ℂ) := by rw [Complex.add_conj]; push_cast; ring
  have sub_im (z : ℂ) : z - conj z = 2 * (z.im : ℂ) * Complex.I := by rw [Complex.sub_conj]; push_cast; ring
  have hI := Complex.I_sq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [place_eq, mul_smul_comm, trace_smul, Matrix.mul_add, trace_add, hA, hB, add_re, smul_eq_mul, Complex.ofReal_mul]
    linear_combination (a.re : ℂ) * r2
  · rw [push_eq, mul_smul_comm, trace_smul, Matrix.mul_sub, trace_sub, hA, hB, sub_im, smul_eq_mul, Complex.ofReal_mul]
    linear_combination (-(((1 / √2 : ℝ) : ℂ) * 2 * a.im)) * hI + (a.im : ℂ) * r2
  · rw [place_eq, smul_mul_smul_comm, mul_smul_comm, trace_smul, smul_eq_mul, r1]
    simp only [Matrix.add_mul, Matrix.mul_add, trace_add, hA2, hB2, hD, hU]; push_cast
    linear_combination (1 / 2 : ℂ) * add_re c
  · rw [push_eq, smul_mul_smul_comm, mul_smul_comm, trace_smul, smul_eq_mul,
      show -Complex.I * ((1 / √2 : ℝ) : ℂ) * (-Complex.I * ((1 / √2 : ℝ) : ℂ)) = -(1 / 2) by linear_combination Complex.I ^ 2 * r1 + (1 / 2 : ℂ) * hI]
    simp only [Matrix.sub_mul, Matrix.mul_sub, trace_sub, hA2, hB2, hD, hU]; push_cast
    linear_combination (-1 / 2 : ℂ) * add_re c
  · have e : place n * push n + push n * place n = (-Complex.I) • (lower n * lower n - (lower n)ᴴ * (lower n)ᴴ) := by
      have r3 : ((1 / √2 : ℝ) : ℂ) * (-Complex.I * ((1 / √2 : ℝ) : ℂ)) = -Complex.I / 2 := by linear_combination -Complex.I * r1
      have r4 : -Complex.I * ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = -Complex.I / 2 := by linear_combination -Complex.I * r1
      rw [place_eq, push_eq, smul_mul_smul_comm, smul_mul_smul_comm, r3, r4, ← smul_add]
      rw [show (lower n + (lower n)ᴴ) * (lower n - (lower n)ᴴ) + (lower n - (lower n)ᴴ) * (lower n + (lower n)ᴴ) =
        (2 : ℂ) • (lower n * lower n - (lower n)ᴴ * (lower n)ᴴ) by rw [two_smul]; noncomm_ring, smul_smul]
      congr 1; ring
    rw [e, mul_smul_comm, trace_smul, Matrix.mul_sub, trace_sub, hA2, hB2, sub_im, smul_eq_mul]
    linear_combination (-(c.im : ℂ)) * hI

/-! ### Round the trap -/

/-- The five numbers of a hill. -/
structure Hill where
  x : ℝ
  p : ℝ
  xx : ℝ
  pp : ℝ
  xp : ℝ

/-- `turnedBy`. -/
noncomputable def turnedBy (h : Hill) (θ : ℝ) : Hill :=
  let c := Real.cos θ; let s := Real.sin θ
  ⟨c * h.x + s * h.p, c * h.p - s * h.x, c * c * h.xx + 2 * c * s * h.xp + s * s * h.pp, s * s * h.xx - 2 * c * s * h.xp + c * c * h.pp,
    c * s * (h.pp - h.xx) + (c * c - s * s) * h.xp⟩

/-- The turn as a matrix, for a trap with the frequency 1. -/
noncomputable def turning (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

/-- **The means turn by the matrix and the variances by it on both sides.** -/
theorem turned_right (h : Hill) (θ : ℝ) : turning θ *ᵥ ![h.x, h.p] = ![(turnedBy h θ).x, (turnedBy h θ).p] ∧
    turning θ * !![h.xx, h.xp; h.xp, h.pp] * (turning θ)ᵀ = !![(turnedBy h θ).xx, (turnedBy h θ).xp; (turnedBy h θ).xp, (turnedBy h θ).pp] := by
  constructor
  · ext i; fin_cases i <;> simp [turning, turnedBy, mulVec, dotProduct, Fin.sum_univ_two]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [turning, turnedBy, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **And this is how the trap moves an atom**: `ẋ = p` and `ṗ = −x`. -/
theorem turned_moves (h : Hill) (θ : ℝ) : HasDerivAt (fun θ => (turnedBy h θ).x) (turnedBy h θ).p θ ∧ HasDerivAt (fun θ => (turnedBy h θ).p) (-(turnedBy h θ).x) θ := by
  have hc := Real.hasDerivAt_cos θ; have hs := Real.hasDerivAt_sin θ
  constructor
  · exact ((hc.mul_const h.x).add (hs.mul_const h.p)).congr_deriv (by simp only [turnedBy]; ring)
  · exact ((hc.mul_const h.p).sub (hs.mul_const h.x)).congr_deriv (by simp only [turnedBy]; ring)

/-- **The energy stays, and so does the area of the hill**, with which its purity goes. -/
theorem turned_keeps (h : Hill) (θ : ℝ) : let k := turnedBy h θ
    (k.x ^ 2 + k.p ^ 2 + k.xx + k.pp) / 2 = (h.x ^ 2 + h.p ^ 2 + h.xx + h.pp) / 2 ∧ k.xx * k.pp - k.xp ^ 2 = h.xx * h.pp - h.xp ^ 2 := by
  have e := Real.sin_sq_add_cos_sq θ
  simp only [turnedBy]
  generalize Real.sin θ = s at *; generalize Real.cos θ = c at *
  constructor
  · linear_combination (h.x ^ 2 + h.p ^ 2 + h.xx + h.pp) / 2 * e
  · linear_combination (h.xx * h.pp - h.xp ^ 2) * (s ^ 2 + c ^ 2 + 1) * e

/-- `hill`: what is drawn at a place, `πħW`. -/
noncomputable def drawn (h : Hill) (x p : ℝ) : ℝ :=
  1 / (2 * √(h.xx * h.pp - h.xp * h.xp)) *
    Real.exp (-(h.pp * (x - h.x) * (x - h.x) - 2 * h.xp * (x - h.x) * (p - h.p) + h.xx * (p - h.p) * (p - h.p)) / (2 * (h.xx * h.pp - h.xp * h.xp)))

/-- **The hill holds the whole state**: over all momenta it gives `π` times the normal density of the places, with the variance `xx`, and over both it gives `π`. -/
theorem hill_whole (h : Hill) (hx : 0 < h.xx) (hd : 0 < h.xx * h.pp - h.xp * h.xp) :
    (∀ x, ∫ p, drawn h x p = Real.pi * Ghost.gauss (x - h.x) h.xx) ∧ ∫ x, ∫ p, drawn h x p = Real.pi := by
  set D := h.xx * h.pp - h.xp * h.xp with hD
  have hv : 0 < D / h.xx := div_pos hd hx
  have line (x : ℝ) : ∫ p, drawn h x p = Real.pi * Ghost.gauss (x - h.x) h.xx := by
    have e (p : ℝ) : drawn h x p = Real.pi * Ghost.gauss (x - h.x) h.xx * Ghost.gauss (p - (h.p + h.xp / h.xx * (x - h.x))) (D / h.xx) := by
      have s1 : √(2 * Real.pi * h.xx) * √(2 * Real.pi * (D / h.xx)) = 2 * Real.pi * √D := by
        rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * h.xx * (2 * Real.pi * (D / h.xx)) = (2 * Real.pi) ^ 2 * D by field_simp, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
      have s0 : √D ≠ 0 := (Real.sqrt_pos.2 hd).ne'
      have g (a b c d : ℝ) : Real.pi * (a / b) * (c / d) = Real.pi * (a * c) / (b * d) := by rw [mul_assoc, div_mul_div_comm, mul_div_assoc']
      rw [drawn, ← hD, Ghost.gauss, Ghost.gauss, g, s1, ← Real.exp_add,
        show -(h.pp * (x - h.x) * (x - h.x) - 2 * h.xp * (x - h.x) * (p - h.p) + h.xx * (p - h.p) * (p - h.p)) / (2 * D) =
          -(x - h.x) ^ 2 / (2 * h.xx) + -(p - (h.p + h.xp / h.xx * (x - h.x))) ^ 2 / (2 * (D / h.xx)) by field_simp; rw [hD]; ring]
      field_simp
    simp only [e]
    rw [MeasureTheory.integral_const_mul, (Ghost.gauss_one hv _).2, mul_one]
  refine ⟨line, ?_⟩
  simp only [line]
  rw [MeasureTheory.integral_const_mul, (Ghost.gauss_one hx _).2, mul_one]

/-- **Its top is the purity** `1/(2√(xx·pp − xp²))`, which the lab holds against the sum of all `|ρ|²` to tell a hill from anything else. No place is higher. -/
theorem hill_top (h : Hill) (hx : 0 < h.xx) (hd : 0 < h.xx * h.pp - h.xp * h.xp) :
    drawn h h.x h.p = 1 / (2 * √(h.xx * h.pp - h.xp * h.xp)) ∧ ∀ x p, drawn h x p ≤ drawn h h.x h.p := by
  have top : drawn h h.x h.p = 1 / (2 * √(h.xx * h.pp - h.xp * h.xp)) := by simp [drawn]
  refine ⟨top, fun x p => ?_⟩
  rw [top, drawn]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ?_) (by linarith)
  set u := x - h.x; set v := p - h.p
  have e : h.xx * (h.pp * u * u - 2 * h.xp * u * v + h.xx * v * v) = (h.xx * h.pp - h.xp * h.xp) * u ^ 2 + (h.xp * u - h.xx * v) ^ 2 := by ring
  have : 0 ≤ h.xx * (h.pp * u * u - 2 * h.xp * u * v + h.xx * v * v) := by rw [e]; positivity
  exact nonneg_of_mul_nonneg_right this hx

/-! ### The two times of a qubit -/

open DecayLab in
/-- **The times that the lab gives for one qubit are those of its jumps.** The part between 0 and 1 falls at `1/T₂ = phase/2 + relax(1 + 2 warmth)/2 + turns`, and the
height of the arrow goes at `1/T₁ = relax(1 + 2 warmth) + turns` to its rest. The turning with `ω` is left out here: it goes round the axis and changes no length. -/
theorem qubit_times {phase relax warmth turns : ℝ} (hp : 0 ≤ phase) (hr : 0 ≤ relax) (hw : 0 ≤ warmth) (ht : 0 ≤ turns) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    let after := Master.gen 0 ((qubitJumps 1 phase relax warmth turns).map (Jump.op 2)) 1 ρ
    let both := relax * (1 + 2 * warmth)
    after 0 1 = -((phase / 2 + both / 2 + turns : ℝ) : ℂ) * ρ 0 1 ∧
      after 0 0 - after 1 1 = -((both + turns : ℝ) : ℂ) * (ρ 0 0 - ρ 1 1) + (relax : ℂ) * ρ.trace := by
  intro after both
  have hR : raise 1 = !![0, 1; 0, 0] := by
    rw [raise_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Spin.cplx, Spin.up, Spin.beside]
  have hS : sink 1 = !![0, 0; 1, 0] := by
    rw [sink_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Spin.cplx, Spin.down, Spin.beside]
  have hZ : Spin.Jz 1 = !![1 / 2, 0; 0, -1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Spin.Jz, Spin.level]; norm_num
  have flat : part (Spin.Jx 1) ρ + part (Spin.Jy 1) ρ = (1 / 2 : ℂ) • (part (raise 1) ρ + part (sink 1) ρ) := by rw [flat_axes, smul_smul]; norm_num
  have e : after = _ := qubit_jumps 1 hp hr hw ht ρ
  have hR' : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 0; 1, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hS' : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![0, 1; 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp
  have hZ' : (!![1 / 2, 0; 0, -1 / 2] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = !![1 / 2, 0; 0, -1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e, flat, hR, hS, hZ]
  simp only [part, hR', hS', hZ', trace, Fin.sum_univ_two, diag_apply]
  rw [ρ.eta_fin_two]
  constructor
  · simp [both]; ring
  · simp [both]; ring

end QMKitChecks.Hills
