/-
Grover's search as `python/qmkit/grover.py` and `js/qmkit.js` work it out, held against the algorithm itself on all its places.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Searching for the right places

A state here is one complex amplitude for each of `N` places, and `W` is the set of those that are right, `M` of them. The code never writes down such a state:
it follows two numbers, one along the even sum of the right places and one along that of the others. The theorems say that this gives what the algorithm gives,
place by place.

* `run_eq` : after `k` steps, each of which turns the right places over and then mirrors every amplitude at the mean, a right place has `sin((2k + 1)θ)/√M` and
  any other `cos((2k + 1)θ)/√(N − M)`.
* `amplitudes_eq` : `amplitudes(steps)` is the state between the steps too, for any real number of steps, and `success_eq` : `success(steps)` is the chance to
  find a right place in it.
* `best_nearest`, `best_first` : no whole number of steps brings the state nearer to the top of its first rise than `best`, and of two that tie it is the
  smaller, but for the `1e-9` that the code takes off for rounding, which can cost `4e-9·θ`.
* `best_success` : so within the first rise and fall no number of steps has a better chance.
* `classical_eq` : `classical(looks)` is the share of all ways to open so many places that have a right one among them.
-/

namespace QMKitChecks.Search

open Finset Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The algorithm on all places -/

/-- The even sum over all places, which a search starts from. -/
noncomputable def start (i : ι) : ℂ := (fun _ => (1 / √(Fintype.card ι : ℝ) : ℝ)) i

/-- The mean of all amplitudes. -/
noncomputable def mean (ψ : ι → ℂ) : ℂ := (∑ i, ψ i) / Fintype.card ι

/-- One step: the test turns the right amplitudes over, and then each is mirrored at the mean of all. -/
noncomputable def step (W : Finset ι) (ψ : ι → ℂ) : ι → ℂ :=
  let turned := fun i => if i ∈ W then -ψ i else ψ i
  fun i => 2 * mean turned - turned i

/-- The first half of a step on its way: `e^{iφP}`, with `P` onto the right places. -/
noncomputable def test (W : Finset ι) (φ : ℝ) (ψ : ι → ℂ) (i : ι) : ℂ := if i ∈ W then exp (φ * I) * ψ i else ψ i

/-- The second half on its way: `e^{−iφ(1 − |s⟩⟨s|)}`, with `s` the even sum, so that `|s⟩⟨s|` puts the mean at every place. -/
noncomputable def mirror (φ : ℝ) (ψ : ι → ℂ) (i : ι) : ℂ := mean ψ + exp (-φ * I) * (ψ i - mean ψ)

/-- The state after `steps`, a real number: the whole steps, and then the halves of the next one as far as they have come. -/
noncomputable def state (W : Finset ι) (steps : ℝ) : ι → ℂ :=
  let part := steps - ⌊steps⌋₊
  mirror (2 * Real.pi * max (part - 1 / 2) 0) (test W (2 * Real.pi * min part (1 / 2)) ((step W)^[⌊steps⌋₊] start))

/-! ### What the code does -/

/-- `Search.angle`. -/
noncomputable def angle (N M : ℕ) : ℝ := Real.arcsin √((M : ℝ) / N)

/-- `Search.amplitudes(steps)` before the division by the roots: along the even sum of the others, and along that of the right ones. -/
noncomputable def along (θ steps : ℝ) : ℂ × ℂ :=
  let part := steps - ⌊steps⌋₊
  let a := (2 * ⌊steps⌋₊ + 1) * θ
  let rest : ℂ := Real.cos a
  let marked : ℂ := Real.sin a * exp (2 * I * Real.pi * (min part (1 / 2) : ℝ))
  if part > 1 / 2 then
    let sum := Real.cos θ * rest + Real.sin θ * marked
    let turn := exp (-2 * I * Real.pi * (part - 1 / 2 : ℝ))
    (sum * Real.cos θ + turn * (rest - sum * Real.cos θ), sum * Real.sin θ + turn * (marked - sum * Real.sin θ))
  else (rest, marked)

/-- `Search.amplitudes(steps)["marked"]`. -/
noncomputable def marked (N M : ℕ) (steps : ℝ) : ℂ := (along (angle N M) steps).2 / √(M : ℝ)

/-- `Search.amplitudes(steps)["rest"]`. -/
noncomputable def rest (N M : ℕ) (steps : ℝ) : ℂ := if N - M = 0 then 0 else (along (angle N M) steps).1 / √((N - M : ℕ) : ℝ)

/-- `Search.success(steps)`. -/
noncomputable def success (N M : ℕ) (steps : ℝ) : ℝ := M * ‖marked N M steps‖ ^ 2

/-- `Search.best`, with `slack` for the `1e-9` in it. -/
noncomputable def best (θ slack : ℝ) : ℕ := (max 0 ⌈Real.pi / (4 * θ) - 1 - slack⌉).toNat

/-- `Search.classical(looks)`: the loop that multiplies the chances to miss, and stops at 0. -/
noncomputable def missed (N M : ℕ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => if missed N M i = 0 then 0 else missed N M i * ((max ((N : ℤ) - M - i) 0 : ℤ) / (N - i))

/-! ### Two numbers are enough -/

/-- The state with `u` along the even sum of the others and `v` along that of the right places. -/
noncomputable def plane (W : Finset ι) (u v : ℂ) (i : ι) : ℂ := if i ∈ W then v / √(#W : ℝ) else u / √((Fintype.card ι - #W : ℕ) : ℝ)

section
variable {W : Finset ι}

theorem angle_sin (N M : ℕ) (h : M ≤ N) : Real.sin (angle N M) = √M / √N := by
  rw [angle, Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((M : ℝ) / N)]), Real.sqrt_div (Nat.cast_nonneg _)]
  exact Real.sqrt_le_one.2 (div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _))

theorem angle_cos (N M : ℕ) (hN : 0 < N) (h : M ≤ N) : Real.cos (angle N M) = √((N - M : ℕ) : ℝ) / √N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [angle, Real.cos_arcsin, Real.sq_sqrt (by positivity), ← Real.sqrt_div (Nat.cast_nonneg _), Nat.cast_sub h]
  congr 1; field_simp

theorem angle_pos {N M : ℕ} (hM : 0 < M) (h : M ≤ N) : 0 < angle N M :=
  Real.arcsin_pos.2 (Real.sqrt_pos.2 (div_pos (by exact_mod_cast hM) (by exact_mod_cast hM.trans_le h)))

theorem mean_plane (hW : W.Nonempty) (u v : ℂ) :
    mean (plane W u v) = (Real.cos (angle (Fintype.card ι) #W) * u + Real.sin (angle (Fintype.card ι) #W) * v) / √(Fintype.card ι : ℝ) := by
  have hle : #W ≤ Fintype.card ι := card_le_univ W
  have hM : 0 < #W := hW.card_pos
  have hN : 0 < Fintype.card ι := hM.trans_le hle
  have e (x : ℕ) (z : ℂ) : (x : ℂ) * (z / √(x : ℝ)) = √(x : ℝ) * z := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have h1 : (√(x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hx)).ne'
      have h2 : (x : ℂ) = √(x : ℝ) * √(x : ℝ) := by rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
      field_simp; rw [h2]; ring
  have h1 : (√(Fintype.card ι : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  have h2 : (Fintype.card ι : ℂ) = √(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ) := by rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
  have h3 : ∑ i, plane W u v i = √(#W : ℝ) * v + √((Fintype.card ι - #W : ℕ) : ℝ) * u := by
    rw [← e, ← e]
    simp only [plane]
    rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, filter_mem_eq_inter, univ_inter, ← card_compl]
    congr 4; ext; simp
  rw [mean, h3, h2, angle_sin _ _ hle, angle_cos _ _ hN hle]
  push_cast; field_simp; ring

theorem start_plane (hW : W.Nonempty) : (start : ι → ℂ) = plane W (Real.cos (angle (Fintype.card ι) #W)) (Real.sin (angle (Fintype.card ι) #W)) := by
  have hle : #W ≤ Fintype.card ι := card_le_univ W
  have hM : 0 < #W := hW.card_pos
  have hN : 0 < Fintype.card ι := hM.trans_le hle
  funext i
  rw [start, plane, angle_sin _ _ hle, angle_cos _ _ hN hle]
  have h1 : √(Fintype.card ι : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hN)).ne'
  split
  · have h2 : √(#W : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hM)).ne'
    norm_cast; field_simp
  · rename_i hi
    have : #W < Fintype.card ι := card_lt_univ_of_notMem hi
    have h2 : √((Fintype.card ι - #W : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast Nat.sub_pos_of_lt this)).ne'
    norm_cast; field_simp

theorem test_plane (φ : ℝ) (u v : ℂ) : test W φ (plane W u v) = plane W u (v * exp (φ * I)) := by
  funext i; simp only [test, plane]; split <;> ring

/-- Mirrored on its way at the even sum, the state stays in the plane. -/
theorem mirror_plane (hW : W.Nonempty) (φ : ℝ) (u v : ℂ) {θ : ℝ} (hθ : θ = angle (Fintype.card ι) #W) :
    mirror φ (plane W u v) = plane W
      ((Real.cos θ * u + Real.sin θ * v) * Real.cos θ + exp (-φ * I) * (u - (Real.cos θ * u + Real.sin θ * v) * Real.cos θ))
      ((Real.cos θ * u + Real.sin θ * v) * Real.sin θ + exp (-φ * I) * (v - (Real.cos θ * u + Real.sin θ * v) * Real.sin θ)) := by
  subst hθ
  funext i
  have hs := congrFun (start_plane hW) i
  simp only [mirror, mean_plane hW]
  simp only [start, plane] at hs ⊢
  rw [ofReal_div, ofReal_one] at hs
  split at hs <;> rename_i hi
  · simp only [ite_eq_left hi]
    linear_combination (1 - exp (-φ * I)) * (Real.cos (angle (Fintype.card ι) #W) * u + Real.sin (angle (Fintype.card ι) #W) * v) * hs
  · simp only [ite_eq_right hi]
    linear_combination (1 - exp (-φ * I)) * (Real.cos (angle (Fintype.card ι) #W) * u + Real.sin (angle (Fintype.card ι) #W) * v) * hs

theorem step_halves (ψ : ι → ℂ) : step W ψ = mirror Real.pi (test W Real.pi ψ) := by
  have h : test W Real.pi ψ = fun i => if i ∈ W then -ψ i else ψ i := by funext i; simp [test, exp_pi_mul_I]
  funext i
  simp only [step, mirror, h]
  rw [neg_mul, exp_neg, exp_pi_mul_I]; ring

/-- Two mirrors with the angle `θ` between them make a turn by `2θ`. -/
theorem two_mirrors (θ a : ℝ) : 2 * (Real.cos θ * Real.cos a - Real.sin θ * Real.sin a) * Real.cos θ - Real.cos a = Real.cos (a + 2 * θ) ∧
    2 * (Real.cos θ * Real.cos a - Real.sin θ * Real.sin a) * Real.sin θ + Real.sin a = Real.sin (a + 2 * θ) := by
  have := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
  constructor
  · ring
  · linear_combination -2 * Real.sin a * this

/-- **After `k` steps**: `sin((2k + 1)θ)/√M` at each right place and `cos((2k + 1)θ)/√(N − M)` at any other, for any number of places and of right ones. -/
theorem run_eq (hW : W.Nonempty) (k : ℕ) : (step W)^[k] start = plane W (Real.cos ((2 * k + 1) * angle (Fintype.card ι) #W))
    (Real.sin ((2 * k + 1) * angle (Fintype.card ι) #W)) := by
  set θ := angle (Fintype.card ι) #W with hθ
  induction k with
  | zero => simp [start_plane hW, ← hθ]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, step_halves, test_plane, mirror_plane hW _ _ _ hθ, exp_pi_mul_I, neg_mul, exp_neg, exp_pi_mul_I]
    have e : (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * k + 1) * θ + 2 * θ := by push_cast; ring
    obtain ⟨h1, h2⟩ := two_mirrors θ ((2 * k + 1) * θ)
    rw [e, ← h1, ← h2]
    push_cast
    congr 1 <;> ring

theorem state_plane (hW : W.Nonempty) (steps : ℝ) :
    state W steps = plane W (along (angle (Fintype.card ι) #W) steps).1 (along (angle (Fintype.card ι) #W) steps).2 := by
  simp only [state, run_eq hW, test_plane, mirror_plane hW _ _ _ rfl, along]
  have e (x : ℝ) : ((2 * Real.pi * x : ℝ) : ℂ) * I = 2 * I * Real.pi * x := by push_cast; ring
  rw [e]
  split
  · rename_i h
    rw [max_eq_left (by linarith), neg_mul, e, show -(2 * I * Real.pi * ((steps - ⌊steps⌋₊ - 1 / 2 : ℝ) : ℂ)) = -2 * I * Real.pi * ((steps - ⌊steps⌋₊ - 1 /
      2 : ℝ) : ℂ) by ring]
  · rename_i h
    rw [max_eq_right (by linarith)]
    simp

/-- **`amplitudes(steps)` is the state**, at every place and for any number of steps, whole or not: `marked` at the right places and `rest` at the others. -/
theorem amplitudes_eq (hW : W.Nonempty) (steps : ℝ) (i : ι) :
    state W steps i = if i ∈ W then marked (Fintype.card ι) #W steps else rest (Fintype.card ι) #W steps := by
  rw [state_plane hW, plane, marked, rest]
  split
  · rfl
  · rename_i hi
    have : #W < Fintype.card ι := card_lt_univ_of_notMem hi
    rw [ite_eq_right (by omega)]

/-- **`success(steps)` is the chance that a look finds a right place.** -/
theorem success_eq (hW : W.Nonempty) (steps : ℝ) : success (Fintype.card ι) #W steps = ∑ i ∈ W, ‖state W steps i‖ ^ 2 := by
  rw [sum_congr rfl fun i hi => by rw [amplitudes_eq hW, ite_eq_left hi], sum_const, nsmul_eq_mul, success]
end

/-- After whole steps the chance is `sin²((2k + 1)θ)`. -/
theorem success_whole {N M : ℕ} (hM : 0 < M) (k : ℕ) : success N M k = Real.sin ((2 * k + 1) * angle N M) ^ 2 := by
  have h : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (along (angle N M) k).2 = Real.sin ((2 * k + 1) * angle N M) := by simp [along, show ¬(2 : ℝ) < 0 by norm_num]
  rw [success, marked, h1, norm_div, div_pow, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.sq_sqrt h.le]
  field_simp

/-! ### The best number of steps -/

/-- How far the state is from the top of its first rise after `k` steps. -/
noncomputable def off (θ : ℝ) (k : ℕ) : ℝ := |(2 * k + 1) * θ - Real.pi / 2|

theorem best_between (θ slack : ℝ) :
    Real.pi / (4 * θ) - 1 - slack ≤ best θ slack ∧ (best θ slack = 0 ∨ (best θ slack : ℝ) < Real.pi / (4 * θ) - slack) := by
  rw [best]
  set x := Real.pi / (4 * θ) - 1 - slack with hx
  rcases le_total ⌈x⌉ 0 with h | h
  · rw [max_eq_left h]
    exact ⟨by simpa using (Int.ceil_le.1 (show ⌈x⌉ ≤ (0 : ℤ) from h)), by simp⟩
  · rw [max_eq_right h]
    have e : ((⌈x⌉.toNat : ℕ) : ℝ) = ⌈x⌉ := by exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h)
    rw [e]
    exact ⟨Int.le_ceil x, Or.inr (by have := Int.ceil_lt_add_one x; linarith)⟩

/-- **No number of steps brings the state nearer to the top of its first rise than `best`**, but for what the slack against rounding can cost: `4θ` times
`1e-9`. -/
theorem best_nearest {θ slack : ℝ} (hθ : 0 < θ) (h0 : 0 ≤ slack) (j : ℕ) : off θ (best θ slack) ≤ off θ j + 4 * θ * slack := by
  obtain ⟨h2, h3⟩ := best_between θ slack
  set k := best θ slack
  have e : Real.pi / (4 * θ) * (4 * θ) = Real.pi := by field_simp
  have h2' := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 4 * θ)
  have hs : 0 ≤ θ * slack := by positivity
  rcases lt_trichotomy j k with h | h | h
  · have h4 := mul_lt_mul_of_pos_right (h3.resolve_left (by omega)) (by positivity : (0 : ℝ) < 4 * θ)
    have h5 : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
    have h6 := mul_le_mul_of_nonneg_right h5 hθ.le
    have h7 := neg_abs_le ((2 * (j : ℝ) + 1) * θ - Real.pi / 2)
    rw [off, off, abs_le]
    constructor <;> nlinarith
  · rw [h]; nlinarith
  · have h5 : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
    have h6 := mul_le_mul_of_nonneg_right h5 hθ.le
    have h7 := le_abs_self ((2 * (j : ℝ) + 1) * θ - Real.pi / 2)
    rw [off, off, abs_le]
    constructor <;> nlinarith

/-- Fewer steps than `best` leave the state further off: of two numbers that tie, it is the smaller. -/
theorem best_first {θ slack : ℝ} (hθ : 0 < θ) (h0 : 0 ≤ slack) {j : ℕ} (hj : j < best θ slack) : off θ (best θ slack) < off θ j := by
  obtain ⟨h2, h3⟩ := best_between θ slack
  set k := best θ slack
  have e : Real.pi / (4 * θ) * (4 * θ) = Real.pi := by field_simp
  have hs : 0 ≤ θ * slack := by positivity
  have h4 := mul_lt_mul_of_pos_right (h3.resolve_left (by omega)) (by positivity : (0 : ℝ) < 4 * θ)
  have h5 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have h6 := mul_le_mul_of_nonneg_right h5 hθ.le
  have h7 := neg_abs_le ((2 * (j : ℝ) + 1) * θ - Real.pi / 2)
  rw [off, off, abs_lt]
  constructor <;> nlinarith

/-- **Up to the end of the first rise and fall no number of steps has a better chance** than `best`, the slack left out. Later humps can come nearer to 1. -/
theorem best_success {N M : ℕ} (hM : 0 < M) (h : M ≤ N) {j : ℕ} (hj : (2 * j + 1) * angle N M ≤ Real.pi) : success N M j ≤
    success N M (best (angle N M) 0) := by
  have hθ := angle_pos hM h
  have h2 := best_nearest hθ le_rfl j
  rw [mul_zero, add_zero, off, off] at h2
  rw [success_whole hM, success_whole hM]
  have e (x : ℝ) : Real.sin x = Real.cos |x - Real.pi / 2| := by rw [Real.cos_abs, Real.cos_sub_pi_div_two]
  have h3 : |(2 * (j : ℝ) + 1) * angle N M - Real.pi / 2| ≤ Real.pi / 2 := by rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j]
  rw [e, e]
  exact pow_le_pow_left₀ (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [abs_nonneg ((2 * (j : ℝ) + 1) * angle N M - Real.pi / 2), Real.pi_pos]) h3)
    (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h2) 2

/-! ### Opening places one by one -/

theorem missed_choose {N M : ℕ} (hM : 0 < M) (h : M ≤ N) (looks : ℕ) : missed N M looks * N.choose looks = (N - M).choose looks ∧ (looks ≤
    N - M ∨ missed N M looks = 0) := by
  induction looks with
  | zero => simp [missed]
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [missed]
    by_cases h3 : missed N M i = 0
    · rw [ite_eq_left h3]
      rw [h3, zero_mul] at h1
      have : (N - M).choose i = 0 := by exact_mod_cast h1.symm
      have := Nat.choose_eq_zero_iff.1 this
      have h5 : (N - M).choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      exact ⟨by rw [h5]; simp, Or.inr rfl⟩
    · rw [ite_eq_right h3]
      have h4 : i ≤ N - M := h2.resolve_right h3
      have e : (max ((N : ℤ) - M - i) 0 : ℤ) = ((N - M - i : ℕ) : ℤ) := by omega
      have c1 : (N.choose (i + 1) : ℝ) * (i + 1) = N.choose i * (N - i) := by
        have := Nat.choose_succ_right_eq N i
        have h5 : ((N - i : ℕ) : ℝ) = N - i := by rw [Nat.cast_sub (by omega)]
        rw [← h5]; exact_mod_cast this
      have c2 : ((N - M).choose (i + 1) : ℝ) * (i + 1) = (N - M).choose i * (N - M - i : ℕ) := by exact_mod_cast Nat.choose_succ_right_eq (N - M) i
      have h6 : (0 : ℝ) < N - i := by have : (i : ℝ) < N := by exact_mod_cast (show i < N by omega)
                                      linarith
      have h7 : (0 : ℝ) < i + 1 := by positivity
      rw [e]
      constructor
      · apply mul_right_cancel₀ h7.ne'
        rw [c2, ← h1, mul_assoc, c1]; push_cast; field_simp
      · by_cases h8 : i + 1 ≤ N - M
        · exact Or.inl h8
        · right; rw [show N - M - i = 0 by omega]; simp

/-- **`classical(looks)`**: of all ways to open `looks` different places, the share with a right one among them. -/
theorem classical_eq {W : Finset ι} (hW : W.Nonempty) {looks : ℕ} (hl : looks ≤ Fintype.card ι) :
    1 - missed (Fintype.card ι) #W looks = (#{s ∈ powersetCard looks (univ : Finset ι) | ¬Disjoint s W} : ℝ) / #(powersetCard looks (univ : Finset ι)) := by
  have hle : #W ≤ Fintype.card ι := card_le_univ W
  have h1 := (missed_choose hW.card_pos hle looks).1
  have h2 : (0 : ℝ) < (Fintype.card ι).choose looks := by exact_mod_cast Nat.choose_pos hl
  have h3 : #{s ∈ powersetCard looks (univ : Finset ι) | Disjoint s W} = (Fintype.card ι - #W).choose looks := by
    rw [← card_compl, ← card_powersetCard]
    congr 1; ext s
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_compl_iff_disjoint_right]; tauto
  have h4 := card_filter_add_card_filter_not (s := powersetCard looks (univ : Finset ι)) (fun s => Disjoint s W)
  rw [h3, card_powersetCard, card_univ] at h4
  rw [card_powersetCard, card_univ, eq_div_iff h2.ne', sub_mul, h1, one_mul, ← h4]; push_cast; ring

/-- With more looks than places that are wrong, one of them must find a right one, and the loop never divides by 0. -/
theorem classical_sure {N M : ℕ} (hM : 0 < M) (h : M ≤ N) {looks : ℕ} (hl : N - M < looks) : missed N M looks = 0 :=
  (missed_choose hM h looks).2.resolve_left (by omega)

end QMKitChecks.Search
