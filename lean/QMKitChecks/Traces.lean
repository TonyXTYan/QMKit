/-
Sums of `|ℳ|²` over helicities, from the spinors and polarisations of `demos/parts/feynman.js`: traces of γ matrices, and the textbook formulas that the lab's tests compare with.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import QMKitChecks.Polarisation

/-!
# Traces, and `|ℳ|²` summed over helicities

Written from the code: `current` with `half`, `exchange`, `higgsPair`, `bosonPair`, `photonPair`, `neutralPair`, `muonDecay` and `compton`. Each is `ℳ = −i` times the product of the rules,
with the waves of `Spinors.lean` and `Polarisation.lean`.

* `trace_two`, `trace_four`, `trace_odd`, `trace_hand` : `tr a̸b̸ = 4 a·b`, the one of four, 0 for an odd number, and half of it for one hand.
* `con_one`, `con_slash`, `con_two`, `con_three`, `con_PL` : `Σ γ^μ X γ_μ` is `4`, `−2a̸`, `4 a·b` and `−2c̸b̸a̸` for `X = 1`, `a̸`, `a̸b̸` and `a̸b̸c̸`. A hand passes through and changes.
* `spin_sum`, `square_trace`, `square_trace_pair` : `Σ |ū Γ u′|² = tr[(p̸ + m) Γ (p̸′ + m′) Γ̄]` for any matrix `Γ`, and two different ones for what two diagrams make together.
* `higgs_pair`, `higgs_width` : Higgs into matter, `(m/v)² · 2(M² − 4m²)`, and from it the formula of `toFermions` in `rates.js` for a lepton.
* `boson_pair`, `boson_width` : a Z or W into two fermions of any masses and strengths.
* `photon_square`, `photon_pair` : two lines that a photon joins, and `e⁻e⁺ → μ⁻μ⁺` with both masses.
* `conserved`, `exchange_eq` : a current is conserved between waves of one mass, and a diagram with one boson inside is the product of two currents.
* `fierz`, `left_left`, `right_right`, `left_right` : currents of one hand, for any masses at their ends.
* `neutral_pair` : `e⁻e⁺ → f f̄` through photon and Z together, without the masses. These are the four squares in `pairs` in `rates.js`.
* `muon_decay` : `128 G_F² (p_μ·p_ν̄)(p_e·p_ν)`, for a W so heavy that the momentum it carries does not count.
* `compton_ward`, `compton_square` : light on an electron. A photon's momentum in place of its wave gives 0, and the sum is what Klein and Nishina's formula is made of.

Not here: the integrals over angles, the signs of diagrams with swapped fermions, colour, and the choice of which diagrams there are.
-/

namespace QMKitChecks.Traces

open Matrix hiding row
open Minkowski Spinors Polarisation
open Complex hiding eta
open scoped ComplexConjugate

/-! ### Traces of γ matrices -/

theorem trace_one : trace (1 : Matrix Spin Spin ℂ) = 4 := by
  rw [Matrix.trace_one]; simp

/-- `tr a̸ b̸ = 4 a·b`. -/
theorem trace_two (a b : Vec) : trace (slash a * slash b) = 4 * dot a b := by
  have h := congrArg trace (slash_mul a b)
  rw [trace_add, trace_mul_comm (slash b), trace_smul, trace_one, smul_eq_mul] at h
  linear_combination h / 2

/-- `tr a̸ b̸ c̸ d̸ = 4 [(a·b)(c·d) − (a·c)(b·d) + (a·d)(b·c)]`. -/
theorem trace_four (a b c d : Vec) :
    trace (slash a * slash b * slash c * slash d) = 4 * (dot a b * dot c d - dot a c * dot b d + dot a d * dot b c) := by
  have s : ∀ (x y : Vec) (X Y : Matrix Spin Spin ℂ), trace (X * slash x * slash y * Y) + trace (X * slash y * slash x * Y) = 2 * dot x y * trace (X * Y) := by
    intro x y X Y
    rw [← trace_add, ← add_mul, mul_assoc X, mul_assoc X, ← mul_add, slash_mul, mul_smul_comm, mul_one, smul_mul_assoc, trace_smul, smul_eq_mul]
  have h1 := s a b 1 (slash c * slash d)
  have h2 := s a c (slash b) (slash d)
  have h3 := s a d (slash b * slash c) 1
  have c1 : trace (slash b * slash c * slash d * slash a) = trace (slash a * slash b * slash c * slash d) := by
    rw [trace_mul_comm]; simp only [mul_assoc]
  simp only [one_mul, mul_one, ← mul_assoc, trace_two] at h1 h2 h3
  rw [c1] at h3
  linear_combination (h1 - h2 + h3) / 2

/-- An odd number of them changes the hand, so the trace is 0. -/
theorem trace_odd (l : List Vec) (h : Odd l.length) : trace (l.map slash).prod = 0 ∧ trace (PL * (l.map slash).prod) = 0 ∧ trace (PR * (l.map slash).prod) = 0 := by
  have key : ∀ l : List Vec, (Even l.length → (l.map slash).prod * PL = PL * (l.map slash).prod ∧ (l.map slash).prod * PR = PR * (l.map slash).prod)
      ∧ (Odd l.length → (l.map slash).prod * PL = PR * (l.map slash).prod ∧ (l.map slash).prod * PR = PL * (l.map slash).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.length_cons, List.map_cons, List.prod_cons, Nat.even_add_one, Nat.not_even_iff_odd, Nat.odd_add_one, Nat.not_odd_iff_even]
      have x : ∀ X, slash a * (PL * X) = PR * (slash a * X) := fun X => by rw [← mul_assoc, slash_PL, mul_assoc]
      have y : ∀ X, slash a * (PR * X) = PL * (slash a * X) := fun X => by rw [← mul_assoc, slash_PR, mul_assoc]
      exact ⟨fun o => ⟨by rw [mul_assoc, (ih.2 o).1, y], by rw [mul_assoc, (ih.2 o).2, x]⟩, fun e => ⟨by rw [mul_assoc, (ih.1 e).1, x], by rw [mul_assoc, (ih.1 e).2, y]⟩⟩
  obtain ⟨a, b⟩ := (key l).2 h
  have l0 : trace (PL * (l.map slash).prod) = 0 := by
    rw [← PL_mul_PL, mul_assoc, trace_mul_comm, mul_assoc, a, ← mul_assoc, PL_mul_PR, zero_mul, trace_zero]
  have r0 : trace (PR * (l.map slash).prod) = 0 := by
    rw [← PR_mul_PR, mul_assoc, trace_mul_comm, mul_assoc, b, ← mul_assoc, PR_mul_PL, zero_mul, trace_zero]
  refine ⟨?_, l0, r0⟩
  rw [← one_mul (l.map slash).prod, ← PL_add_PR, add_mul, trace_add, l0, r0, add_zero]

theorem trace_slash (a : Vec) : trace (slash a) = 0 := by simpa using (trace_odd [a] ⟨0, rfl⟩).1
theorem trace_three (a b c : Vec) : trace (slash a * slash b * slash c) = 0 := by simpa [mul_assoc] using (trace_odd [a, b, c] ⟨1, rfl⟩).1

/-- One hand gives half: `tr P_L a̸ b̸ = 2 a·b`. -/
theorem trace_hand (a b : Vec) : trace (PL * slash a * slash b) = 2 * dot a b ∧ trace (PR * slash a * slash b) = 2 * dot a b := by
  constructor <;> simp [PL, PR, slash, fromBlocks_multiply, trace, Fintype.sum_sum_type, Fin.sum_univ_two, sig, bar, dot] <;>
    linear_combination (2 * a 2 * b 2) * I_mul_I

/-- `Σ_μ γ^μ X γ_μ`. -/
def con (X : Matrix Spin Spin ℂ) : Matrix Spin Spin ℂ := ∑ μ, eta μ • (gam μ * X * gam μ)

theorem con_add (X Y : Matrix Spin Spin ℂ) : con (X + Y) = con X + con Y := by
  simp only [con, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
theorem con_smul (c : ℂ) (X : Matrix Spin Spin ℂ) : con (c • X) = c • con X := by
  simp only [con, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ _ => smul_comm _ _ _

/-- `a̸ γ^μ + γ^μ a̸ = 2 a^μ`. -/
theorem slash_gam (a : Vec) (μ : Fin 4) : slash a * gam μ + gam μ * slash a = (2 * a μ) • 1 := by
  rw [gam, mul_smul_comm, smul_mul_assoc, ← smul_add, slash_mul, smul_smul]
  congr 1
  fin_cases μ <;> simp [eta, dot]

theorem gam_sq (μ : Fin 4) : eta μ • (gam μ * gam μ) = 1 := by
  rw [gam, mul_smul_comm, smul_mul_assoc, slash_sq, smul_smul, smul_smul, smul_smul]
  fin_cases μ <;> simp [eta, dot]

theorem con_one : con 1 = (4 : ℂ) • 1 := by
  simp only [con, mul_one, gam_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

/-- Taking `a̸` out of the pair of γ's, from which all the rest follows. -/
theorem con_mul_slash (X : Matrix Spin Spin ℂ) (a : Vec) : con (X * slash a) = (2 : ℂ) • (slash a * X) - con X * slash a := by
  have e : slash a * X = ∑ μ, (eta μ * a μ) • (gam μ * X) := by
    conv_lhs => rw [slash_eq_sum, Finset.sum_mul]
    simp only [smul_mul_assoc]
  rw [e, con, con, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← mul_assoc, mul_assoc _ (slash a), eq_sub_of_add_eq (slash_gam a μ), mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, ← mul_assoc]
  module

/-- `Σ γ^μ a̸ γ_μ = −2 a̸`. -/
theorem con_slash (a : Vec) : con (slash a) = (-2 : ℂ) • slash a := by
  have := con_mul_slash 1 a
  rw [one_mul, mul_one, con_one, smul_mul_assoc, one_mul] at this
  rw [this]; module

/-- `Σ γ^μ a̸ b̸ γ_μ = 4 a·b`. -/
theorem con_two (a b : Vec) : con (slash a * slash b) = (4 * dot a b) • 1 := by
  rw [con_mul_slash, con_slash, smul_mul_assoc, show (2 : ℂ) • (slash b * slash a) - (-2 : ℂ) • (slash a * slash b) = (2 : ℂ) • (slash a * slash b + slash b * slash a) by module,
    slash_mul, smul_smul]
  congr 1; ring

/-- `Σ γ^μ a̸ b̸ c̸ γ_μ = −2 c̸ b̸ a̸`. -/
theorem con_three (a b c : Vec) : con (slash a * slash b * slash c) = (-2 : ℂ) • (slash c * slash b * slash a) := by
  have h := eq_sub_of_add_eq (slash_mul a b)
  rw [con_mul_slash, con_two, h, mul_sub, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, ← mul_assoc]
  module

/-- A hand passes through with its sign changed. -/
theorem con_PL (X : Matrix Spin Spin ℂ) : con (PL * X) = PR * con X ∧ con (PR * X) = PL * con X := by
  have l : ∀ μ, gam μ * PL = PR * gam μ := fun μ => by rw [gam, smul_mul_assoc, slash_PL, mul_smul_comm]
  have r : ∀ μ, gam μ * PR = PL * gam μ := fun μ => by rw [gam, smul_mul_assoc, slash_PR, mul_smul_comm]
  constructor
  · rw [con, con, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← mul_assoc (gam μ), l]; simp only [mul_assoc, mul_smul_comm]
  · rw [con, con, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← mul_assoc (gam μ), r]; simp only [mul_assoc, mul_smul_comm]

/-! ### From spinors to traces -/

theorem conj_row (w ψ : Spin → ℂ) : conj (row w ⬝ᵥ ψ) = row ψ ⬝ᵥ w := by
  simp only [row, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr, map_add, map_mul, conj_conj]
  ring

/-- For any waves at the two ends of a line, two amplitudes `ψ̄ Γ ψ′` and `ψ̄ Δ ψ′`, multiplied and summed, are the trace of the sums of the waves with `Γ` and `Δ̄` between. -/
theorem spin_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (U : ι → Spin → ℂ) (V : κ → Spin → ℂ) (Γ Δ : Matrix Spin Spin ℂ) :
    ∑ i, ∑ j, (row (U i) ⬝ᵥ Γ *ᵥ V j) * conj (row (U i) ⬝ᵥ Δ *ᵥ V j)
      = trace ((∑ i, vecMulVec (U i) (row (U i))) * Γ * (∑ j, vecMulVec (V j) (row (V j))) * adj Δ) := by
  simp only [Finset.sum_mul, Finset.mul_sum, trace_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [conj_row, row_mulVec, mul_assoc _ _ (adj Δ), vecMulVec_mul (V j), vecMulVec_mul (U i), vecMulVec_mul (U i), trace_vecMulVec, vecMul_vecMulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_mulVec, dotProduct_comm (U i)]

theorem norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by rw [mul_conj, normSq_eq_norm_sq]

/-- `Σ |ū Γ u′|² = tr[(p̸ + m) Γ (p̸′ + m′) Γ̄]`, with `Γ̄ = γ⁰Γ†γ⁰`. -/
theorem square_trace {p q : Real4} {m n : ℝ} (o : OnShell p m) (o' : OnShell q n) (Γ : Matrix Spin Spin ℂ) :
    ((∑ s, ∑ t, ‖row (u p m s) ⬝ᵥ Γ *ᵥ u q n t‖ ^ 2 : ℝ) : ℂ) = trace ((slash (vec p) + (m : ℂ) • 1) * Γ * (slash (vec q) + (n : ℂ) • 1) * adj Γ) := by
  push_cast
  simp only [← ofReal_pow, norm_sq]
  rw [spin_sum, u_sum o, u_sum o']

/-- The same for a pair that is made: `Σ |ū Γ v|² = tr[(p̸ + m) Γ (q̸ − n) Γ̄]`. -/
theorem square_trace_pair {p q : Real4} {m n : ℝ} (o : OnShell p m) (o' : OnShell q n) (Γ : Matrix Spin Spin ℂ) :
    ((∑ s, ∑ t, ‖row (u p m s) ⬝ᵥ Γ *ᵥ v q n t‖ ^ 2 : ℝ) : ℂ) = trace ((slash (vec p) + (m : ℂ) • 1) * Γ * (slash (vec q) - (n : ℂ) • 1) * adj Γ) := by
  push_cast
  simp only [← ofReal_pow, norm_sq]
  rw [spin_sum, u_sum o, v_sum o']

/-! ### The Higgs into matter -/

/-- `ℳ` of the code for `H → f f̄`: `−i` times the rule `−i m/v` between the row of `f` and the column of `f̄`. -/
noncomputable def higgsPair (m vev : ℝ) (p k : Real4) (s t : Bool) : ℂ := -I * (I * (-(m / vev) : ℝ) * (row (u p m s) ⬝ᵥ v k m t))

/-- `Σ |ℳ|² = (m/v)² · 2(M² − 4m²)`. -/
theorem higgs_pair {p k : Real4} {m M : ℝ} (vev : ℝ) (o : OnShell p m) (o' : OnShell k m) (h : dot (vec p + vec k) (vec p + vec k) = (M : ℂ) ^ 2) :
    ∑ s, ∑ t, ‖higgsPair m vev p k s t‖ ^ 2 = (m / vev) ^ 2 * (2 * (M ^ 2 - 4 * m ^ 2)) := by
  have e : ∀ s t, ‖higgsPair m vev p k s t‖ ^ 2 = (m / vev) ^ 2 * ‖row (u p m s) ⬝ᵥ 1 *ᵥ v k m t‖ ^ 2 := by
    intro s t
    rw [higgsPair, one_mulVec, norm_mul, norm_mul, norm_mul, norm_neg, norm_I, one_mul, one_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
  simp only [e, ← Finset.mul_sum]
  congr 1
  apply ofReal_injective
  rw [square_trace_pair o o', adj_one, mul_one, mul_one, add_mul, mul_sub, mul_sub, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul, mul_smul_comm, mul_one]
  simp only [trace_add, trace_sub, trace_smul, trace_two, trace_slash, trace_one, smul_eq_mul]
  simp only [dot_add_left, dot_add_right, o.dot, o'.dot, dot_comm (vec k) (vec p)] at h
  push_cast
  linear_combination 2 * h

/-- The rate that comes of it, `|p⃗| Σ|ℳ|²/(8π M²)` with the momentum of `width` in the code, is the formula that `toFermions` in `rates.js` has for a lepton,
`G_F M m² (1 − 4m²/M²)^{3/2}/(4√2 π)`, where `v = 1/√(√2 G_F)`. -/
theorem higgs_width {m M G : ℝ} (hM : 0 < M) (hG : 0 < G) (h : 2 * m < M) (hm : 0 ≤ m) :
    (m / (1 / √(√2 * G))) ^ 2 * (2 * (M ^ 2 - 4 * m ^ 2)) * (√((M ^ 2 - (m + m) ^ 2) * (M ^ 2 - (m - m) ^ 2)) / (2 * M)) / (8 * Real.pi * M ^ 2)
      = G * M * m ^ 2 / (4 * √2 * Real.pi) * (1 - 4 * m ^ 2 / M ^ 2) ^ (3 / 2 : ℝ) := by
  have b : 0 < 1 - 4 * m ^ 2 / M ^ 2 := by
    rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have a : √((M ^ 2 - (m + m) ^ 2) * (M ^ 2 - (m - m) ^ 2)) = M ^ 2 * √(1 - 4 * m ^ 2 / M ^ 2) := by
    rw [show (M ^ 2 - (m + m) ^ 2) * (M ^ 2 - (m - m) ^ 2) = (M ^ 2) ^ 2 * (1 - 4 * m ^ 2 / M ^ 2) by field_simp; ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have c : (1 - 4 * m ^ 2 / M ^ 2) ^ (3 / 2 : ℝ) = (M ^ 2 - 4 * m ^ 2) / M ^ 2 * √(1 - 4 * m ^ 2 / M ^ 2) := by
    rw [show (M ^ 2 - 4 * m ^ 2) / M ^ 2 = 1 - 4 * m ^ 2 / M ^ 2 by field_simp, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add b, Real.rpow_one, Real.sqrt_eq_rpow]
  have d : (m / (1 / √(√2 * G))) ^ 2 = m ^ 2 * (√2 * G) := by rw [div_div_eq_mul_div, div_one, mul_pow, Real.sq_sqrt (by positivity)]
  have q : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [a, c, d]
  generalize √(1 - 4 * m ^ 2 / M ^ 2) = w
  field_simp
  linear_combination 4 * m ^ 2 * w * (M ^ 2 - 4 * m ^ 2) * q

/-! ### A pair at a vertex with a boson -/

/-- `left P_L + right P_R`. -/
def hand (l r : ℝ) : Matrix Spin Spin ℂ := (l : ℂ) • PL + (r : ℂ) • PR

/-- `ψ̄ γ^μ (left P_L + right P_R) ψ`, for a row `χ = ψ̄` as the code has it. -/
def current (l r : ℝ) (χ ψ : Spin → ℂ) : Vec := fun μ => χ ⬝ᵥ (gam μ * hand l r) *ᵥ ψ

/-- One hand of it in the code, with `s = −1` for the left one: `χ₀ψ₀ + χ₁ψ₁`, `s(χ₀ψ₁ + χ₁ψ₀)`, `s(−iχ₀ψ₁ + iχ₁ψ₀)`, `s(χ₀ψ₀ − χ₁ψ₁)`. -/
def half (s : ℂ) (χ ψ : Fin 2 → ℂ) : Vec :=
  ![χ 0 * ψ 0 + χ 1 * ψ 1, s * (χ 0 * ψ 1 + χ 1 * ψ 0), s * (-I * (χ 0 * ψ 1) + I * (χ 1 * ψ 0)), s * (χ 0 * ψ 0 - χ 1 * ψ 1)]

/-- What `meet` in the code writes for matter and a photon, gluon, W or Z, before its last factor `i`. -/
theorem current_eq (l r : ℝ) (χ ψ : Spin → ℂ) :
    current l r χ ψ = (l : ℂ) • half (-1) (χ ∘ .inr) (ψ ∘ .inl) + (r : ℂ) • half 1 (χ ∘ .inl) (ψ ∘ .inr) := by
  ext μ
  fin_cases μ <;>
    simp [current, half, hand, gam, eta, slash, sig, bar, PL, PR, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, fromBlocks_smul, fromBlocks_add,
      Matrix.mul_apply, Matrix.one_apply] <;> ring

/-- With a boson's wave it is `ψ̄ ε̸ (left P_L + right P_R) ψ`. -/
theorem current_dot (l r : ℝ) (χ ψ : Spin → ℂ) (ε : Vec) : dot (current l r χ ψ) ε = χ ⬝ᵥ (slash ε * hand l r) *ᵥ ψ := by
  rw [slash_eq_sum, Finset.sum_mul, sum_mulVec, dotProduct_sum, dot_eq_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_mul_assoc, smul_mulVec, dotProduct_smul, current, smul_eq_mul]; ring

theorem adj_hand (l r : ℝ) (A : Vec) : adj (slash A * hand l r) = hand r l * slash (star A) := by
  rw [adj_mul, adj_slash, hand, adj_add, adj_smul, adj_smul, adj_PL, adj_PR, conj_ofReal, conj_ofReal, hand, add_comm]

theorem hand_mid (l r : ℝ) (c : ℂ) (k : Vec) : hand l r * (slash k + c • 1) * hand r l = hand (l ^ 2) (r ^ 2) * slash k + (l * r * c : ℂ) • 1 := by
  have a : slash k * hand r l = hand l r * slash k := by simp only [hand, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, slash_PL, slash_PR]; abel
  have b : ∀ l r l' r' : ℝ, hand l r * hand l' r' = hand (l * l') (r * r') := by
    intro l r l' r'
    simp only [hand, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, PL_mul_PL, PR_mul_PR, PL_mul_PR, PR_mul_PL, smul_zero, add_zero, zero_add, smul_smul]
    push_cast; module
  have d : hand (l * r) (r * l) = (l * r : ℂ) • 1 := by rw [hand, ← PL_add_PR]; push_cast; module
  rw [mul_assoc, add_mul, a, mul_add, ← mul_assoc, b, smul_mul_assoc, one_mul, mul_smul_comm, b, d, smul_smul]
  congr 2 <;> ring_nf

theorem trace_hand_two (l r : ℝ) (a b : Vec) : trace (hand l r * slash a * slash b) = 2 * (l + r) * dot a b := by
  simp only [hand, add_mul, smul_mul_assoc, trace_add, trace_smul, (trace_hand a b).1, (trace_hand a b).2, smul_eq_mul]; ring

theorem adj_gam (l r : ℝ) (μ : Fin 4) : adj (gam μ * hand l r) = hand r l * gam μ := by
  have e : conj (eta μ) = eta μ := by fin_cases μ <;> simp [eta]
  have f : star (Pi.single μ 1 : Vec) = Pi.single μ 1 := by ext ν; by_cases h : ν = μ <;> simp [h]
  rw [gam, smul_mul_assoc, adj_smul, adj_hand, e, f, mul_smul_comm]

section Sums

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (U : ι → Spin → ℂ) (V : κ → Spin → ℂ) {X Y : Matrix Spin Spin ℂ}

/-- A current with one wave and with another, summed over the waves at its ends. -/
theorem current_sum (hU : ∑ i, vecMulVec (U i) (row (U i)) = X) (hV : ∑ j, vecMulVec (V j) (row (V j)) = Y) (l r : ℝ) (A B : Vec) :
    ∑ i, ∑ j, dot (current l r (row (U i)) (V j)) A * conj (dot (current l r (row (U i)) (V j)) B)
      = trace (slash (star B) * X * slash A * (hand l r * Y * hand r l)) := by
  simp only [current_dot]
  rw [spin_sum, hU, hV, adj_hand, ← mul_assoc, trace_mul_comm]
  simp only [mul_assoc]

/-- The product of a current with its own conjugate, summed in the same way. -/
theorem current_square (hU : ∑ i, vecMulVec (U i) (row (U i)) = X) (hV : ∑ j, vecMulVec (V j) (row (V j)) = Y) (l r : ℝ) :
    ∑ i, ∑ j, dot (current l r (row (U i)) (V j)) (star (current l r (row (U i)) (V j))) = trace (con X * (hand l r * Y * hand r l)) := by
  have e : ∀ μ, ∑ i, ∑ j, current l r (row (U i)) (V j) μ * conj (current l r (row (U i)) (V j) μ) = trace (gam μ * X * gam μ * (hand l r * Y * hand r l)) := by
    intro μ
    simp only [current]
    rw [spin_sum, hU, hV, adj_gam, ← mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  rw [con, Finset.sum_mul, trace_sum, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => dot_eq_sum _ _, Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [smul_mul_assoc, trace_smul, ← e, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

end Sums

/-- `ℳ` of the code for a W or Z into two fermions: `−i` times the rule `iγ^μ(left P_L + right P_R)` between their waves, with the wave of the boson. For a Z
`left = −(g/cos θ)(T₃ − Q sin²θ)` and `right = (g/cos θ) Q sin²θ`, and for a W `left = −gV/√2` and `right = 0`. -/
noncomputable def bosonPair (l r : ℝ) (q p k : Real4) (M m n : ℝ) (h : Option Bool) (s t : Bool) : ℂ :=
  -I * dot (I • current l r (row (u p m s)) (v k n t)) (pol q M false h)

/-- Summed over all three spins of the boson and those of the pair, for any masses:
`Σ |ℳ|² = (left² + right²)[2M² − m² − n² − (m² − n²)²/M²] + 12 left right m n`. -/
theorem boson_pair {q p k : Real4} {M m n : ℝ} (l r : ℝ) (oq : OnShell q M) (o : OnShell p m) (o' : OnShell k n) (hM : M ≠ 0) (hq : vec q = vec p + vec k) :
    ∑ h, ∑ s, ∑ t, ‖bosonPair l r q p k M m n h s t‖ ^ 2
      = (l ^ 2 + r ^ 2) * (2 * M ^ 2 - m ^ 2 - n ^ 2 - (m ^ 2 - n ^ 2) ^ 2 / M ^ 2) + 12 * l * r * m * n := by
  apply ofReal_injective
  have e : ∀ h s t, ((‖bosonPair l r q p k M m n h s t‖ : ℝ) : ℂ) ^ 2
      = dot (current l r (row (u p m s)) (v k n t)) (pol q M false h) * conj (dot (current l r (row (u p m s)) (v k n t)) (pol q M false h)) := by
    intro h s t
    rw [← ofReal_pow, norm_sq, bosonPair, dot_smul_left, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  push_cast
  simp only [e]
  have c := current_square (u p m) (v k n) (u_sum o) (v_sum o') l r
  have d := current_sum (u p m) (v k n) (u_sum o) (v_sum o') l r (vec q) (vec q)
  have y : hand l r * (slash (vec k) - (n : ℂ) • 1) * hand r l = hand (l ^ 2) (r ^ 2) * slash (vec k) + (l * r * -n : ℂ) • 1 := by
    rw [← hand_mid, neg_smul, sub_eq_add_neg]
  have sq : slash (vec q) * (slash (vec p) + (m : ℂ) • 1) * slash (vec q)
      = (2 * dot (vec q) (vec p)) • slash (vec q) - dot (vec q) (vec q) • slash (vec p) + (m * dot (vec q) (vec q)) • 1 := by
    rw [mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, slash_sq, smul_smul, eq_sub_of_add_eq (slash_mul (vec q) (vec p)), sub_mul, mul_assoc (slash (vec p)), slash_sq, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have th : ∀ a : Vec, trace (hand (l ^ 2) (r ^ 2) * slash a) = 0 := by
    intro a
    have := trace_odd [a] ⟨0, rfl⟩
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at this
    simp only [hand, add_mul, smul_mul_assoc, trace_add, trace_smul, this, smul_zero, add_zero]
  have th' : ∀ a : Vec, trace (slash a * (hand (l ^ 2) (r ^ 2) * slash (vec k))) = 2 * (l ^ 2 + r ^ 2) * dot (vec k) a := by
    intro a; rw [trace_mul_comm, trace_hand_two]; push_cast; ring
  rw [y, con_add, con_slash, con_smul, con_one] at c
  rw [y, star_vec, sq] at d
  simp only [add_mul, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, trace_add, trace_sub, trace_smul, trace_slash, trace_one, th, th', smul_eq_mul] at c d
  rw [Finset.sum_comm, Finset.sum_congr rfl fun s _ => Finset.sum_comm]
  simp only [massive_square oq hM, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, c, d]
  have hh := oq.dot
  simp only [hq, dot_add_left, dot_add_right, o.dot, o'.dot, dot_comm (vec k) (vec p)] at hh ⊢
  have x : dot (vec p) (vec k) = ((M : ℂ) ^ 2 - m ^ 2 - n ^ 2) / 2 := by linear_combination hh / 2
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  rw [x]
  field_simp
  ring

/-- With light fermions, such as an electron, the rate `|p⃗| Σ|ℳ|²/(3 · 8π M²)` is `(left² + right²) M/(24π)`. -/
theorem boson_width {l r M : ℝ} (hM : 0 < M) :
    ((l ^ 2 + r ^ 2) * (2 * M ^ 2 - 0 ^ 2 - 0 ^ 2 - (0 ^ 2 - 0 ^ 2) ^ 2 / M ^ 2) + 12 * l * r * 0 * 0) / 3 * (√((M ^ 2 - (0 + 0) ^ 2) * (M ^ 2 - (0 - 0) ^ 2)) / (2 * M)) / (8 * Real.pi * M ^ 2)
      = (l ^ 2 + r ^ 2) * M / (24 * Real.pi) := by
  have : √((M ^ 2 - (0 + 0) ^ 2) * (M ^ 2 - (0 - 0) ^ 2)) = M ^ 2 := by
    rw [show (M ^ 2 - (0 + 0) ^ 2) * (M ^ 2 - (0 - 0) ^ 2) = (M ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [this]
  field_simp
  ring

/-! ### Two pairs and a boson between them -/

/-- A diagram of the code with one boson of mass `M` and momentum `q` inside: a pair with the row `χ` and the column `ψ` makes it, it travels, and the other pair takes it up. -/
noncomputable def exchange (l r l' r' : ℝ) (d : ℂ) (q : Vec) (M : ℝ) (χ ψ χ' ψ' : Spin → ℂ) : ℂ :=
  -I * (χ' ⬝ᵥ (I • (slash (travel d q M (I • current l r χ ψ)) * hand l' r')) *ᵥ ψ')

/-- Where the second current is conserved, or for light, or at rest, it is the product of the two currents, times `d`. -/
theorem exchange_eq (l r l' r' : ℝ) (d : ℂ) (q : Vec) (M : ℝ) (χ ψ χ' ψ' : Spin → ℂ) (h : M = 0 ∨ q = 0 ∨ dot (current l' r' χ' ψ') q = 0) :
    exchange l r l' r' d q M χ ψ χ' ψ' = d * dot (current l r χ ψ) (current l' r' χ' ψ') := by
  have e : dot (travel d q M (I • current l r χ ψ)) (current l' r' χ' ψ') = -I * d * dot (I • current l r χ ψ) (current l' r' χ' ψ') := by
    rcases h with h | h | h
    · rw [travel, ite_eq_left h, dot_smul_left]
    · rw [h, travel_conserved _ _ _ _ (dot_zero_right _), dot_smul_left]
    · exact travel_to_conserved _ _ _ _ _ h
  rw [exchange, smul_mulVec, dotProduct_smul, ← current_dot, dot_comm, e, dot_smul_left, smul_eq_mul]
  linear_combination (d * dot (current l r χ ψ) (current l' r' χ' ψ')) * (I * I - 1) * I_mul_I

/-- A current is conserved between waves of one mass if both hands have one strength, or if there is no mass. `a` and `b` are the momenta along the arrow. -/
theorem conserved {a b : Vec} {m l r : ℝ} {χ ψ : Spin → ℂ} (ha : (slash a - (m : ℂ) • 1) *ᵥ ψ = 0) (hb : χ ᵥ* (slash b - (m : ℂ) • 1) = 0) (h : l = r ∨ m = 0) :
    dot (current l r χ ψ) (a - b) = 0 := by
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at ha
  rw [vecMul_sub, vecMul_smul, vecMul_one, sub_eq_zero] at hb
  have p : slash a * hand l r = hand r l * slash a := by simp only [hand, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, slash_PL, slash_PR]; abel
  rw [current_dot, slash_sub, sub_mul, sub_mulVec, dotProduct_sub, p, ← mulVec_mulVec, ha, ← mulVec_mulVec, dotProduct_mulVec χ (slash b), hb, mulVec_smul, dotProduct_smul,
    smul_dotProduct]
  rcases h with h | h
  · rw [h, sub_self]
  · rw [h]; simp

section Vector

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (U : ι → Spin → ℂ) (V : κ → Spin → ℂ) {a b : Vec} {x y : ℂ}

theorem hand_same (c : ℝ) : hand c c = (c : ℂ) • 1 := by rw [hand, ← smul_add, PL_add_PR]

/-- What a photon's current makes with two vectors. -/
theorem vector_sum (hU : ∑ i, vecMulVec (U i) (row (U i)) = slash a + x • 1) (hV : ∑ j, vecMulVec (V j) (row (V j)) = slash b + y • 1) (c : ℝ) (A B : Vec) :
    ∑ i, ∑ j, dot (current c c (row (U i)) (V j)) A * conj (dot (current c c (row (U i)) (V j)) B)
      = 4 * c ^ 2 * (dot (star B) a * dot A b - dot (star B) A * dot a b + dot (star B) b * dot a A + x * y * dot (star B) A) := by
  rw [current_sum U V hU hV, hand_same]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, trace_add, trace_smul, ← mul_assoc, trace_four, trace_three, trace_two, smul_eq_mul]
  ring

/-- And with itself. -/
theorem vector_square (hU : ∑ i, vecMulVec (U i) (row (U i)) = slash a + x • 1) (hV : ∑ j, vecMulVec (V j) (row (V j)) = slash b + y • 1) (c : ℝ) :
    ∑ i, ∑ j, dot (current c c (row (U i)) (V j)) (star (current c c (row (U i)) (V j))) = c ^ 2 * (16 * x * y - 8 * dot a b) := by
  rw [current_square U V hU hV, hand_same, con_add, con_slash, con_smul, con_one]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, trace_add, trace_smul, trace_two, trace_slash, trace_one, smul_eq_mul]
  ring

end Vector

/-- Two lines that a photon joins, summed over the waves at all four ends. Each line has the momenta `a`, `b` at its ends, and `x`, `y` are `±m`, from `Σ ψ ψ̄ = p̸ ± m`. -/
theorem photon_square {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (U : ι → Spin → ℂ) (V : κ → Spin → ℂ) (U' : ι' → Spin → ℂ) (V' : κ' → Spin → ℂ)
    {a b a' b' : Real4} {x y x' y' : ℂ} (hU : ∑ i, vecMulVec (U i) (row (U i)) = slash (vec a) + x • 1) (hV : ∑ j, vecMulVec (V j) (row (V j)) = slash (vec b) + y • 1)
    (hU' : ∑ i, vecMulVec (U' i) (row (U' i)) = slash (vec a') + x' • 1) (hV' : ∑ j, vecMulVec (V' j) (row (V' j)) = slash (vec b') + y' • 1) (c c' : ℝ) :
    ∑ f, ∑ g, ∑ i, ∑ j, dot (current c c (row (U i)) (V j)) (current c' c' (row (U' f)) (V' g)) * conj (dot (current c c (row (U i)) (V j)) (current c' c' (row (U' f)) (V' g)))
      = 32 * (c * c') ^ 2 * (dot (vec a) (vec a') * dot (vec b) (vec b') + dot (vec a) (vec b') * dot (vec b) (vec a')
        - x' * y' * dot (vec a) (vec b) - x * y * dot (vec a') (vec b') + 2 * (x * y) * (x' * y')) := by
  have S := vector_square _ _ hU' hV' c'
  have T₁ := vector_sum _ _ hU' hV' c' (vec a) (vec b)
  have T₂ := vector_sum _ _ hU' hV' c' (vec b) (vec a)
  simp only [vector_sum _ _ hU hV]
  generalize hJ : (fun f g => current c' c' (row (U' f)) (V' g)) = J
  have hJ' : ∀ f g, current c' c' (row (U' f)) (V' g) = J f g := fun f g => by rw [← hJ]
  simp only [hJ'] at S T₁ T₂ ⊢
  simp only [conj_dot, star_vec] at T₁ T₂
  have e : ∀ f g, 4 * (c : ℂ) ^ 2 * (dot (star (J f g)) (vec a) * dot (J f g) (vec b) - dot (star (J f g)) (J f g) * dot (vec a) (vec b) + dot (star (J f g)) (vec b) * dot (vec a) (J f g)
      + x * y * dot (star (J f g)) (J f g))
      = 4 * (c : ℂ) ^ 2 * (dot (J f g) (vec b) * dot (star (J f g)) (vec a)) + 4 * (c : ℂ) ^ 2 * (dot (J f g) (vec a) * dot (star (J f g)) (vec b))
        + 4 * (c : ℂ) ^ 2 * (x * y - dot (vec a) (vec b)) * dot (J f g) (star (J f g)) := by
    intro f g; rw [dot_comm (vec a) (J f g), dot_comm (star (J f g)) (J f g)]; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, S, T₁, T₂]
  simp only [dot_comm (vec b) (vec a), dot_comm (vec a') (vec a), dot_comm (vec a') (vec b)]
  ring

/-- The products of the momenta of two in, two out, from `s`, `t` and `u`, which is `w` here. -/
theorem products {p₁ p₂ k₁ k₂ : Real4} {m n s t w : ℝ} (o₁ : OnShell p₁ m) (o₂ : OnShell p₂ m) (o₃ : OnShell k₁ n) (o₄ : OnShell k₂ n)
    (keep : vec p₁ + vec p₂ = vec k₁ + vec k₂) (hs : dot (vec p₁ + vec p₂) (vec p₁ + vec p₂) = s) (ht : dot (vec p₁ - vec k₁) (vec p₁ - vec k₁) = t)
    (hu : dot (vec p₁ - vec k₂) (vec p₁ - vec k₂) = w) :
    dot (vec p₁) (vec p₂) = (s - 2 * m ^ 2) / 2 ∧ dot (vec k₁) (vec k₂) = (s - 2 * n ^ 2) / 2 ∧ dot (vec p₁) (vec k₁) = (m ^ 2 + n ^ 2 - t) / 2
      ∧ dot (vec p₁) (vec k₂) = (m ^ 2 + n ^ 2 - w) / 2 ∧ dot (vec p₂) (vec k₁) = dot (vec p₁) (vec k₂) ∧ dot (vec p₂) (vec k₂) = dot (vec p₁) (vec k₁) := by
  have e := congrArg (fun x => dot x x) keep
  have e₁ := congrArg (fun x => dot x (vec p₁)) keep
  have e₂ := congrArg (fun x => dot x (vec k₁)) keep
  have e₃ := congrArg (fun x => dot x (vec k₂)) keep
  simp only [dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, o₁.dot, o₂.dot, o₃.dot, o₄.dot, dot_comm (vec p₂) (vec p₁), dot_comm (vec k₁) (vec p₁), dot_comm (vec k₂) (vec p₁),
    dot_comm (vec k₂) (vec k₁)] at hs ht hu e e₁ e₂ e₃
  have a₁ : dot (vec p₁) (vec p₂) = (s - 2 * m ^ 2) / 2 := by linear_combination hs / 2
  have a₂ : dot (vec k₁) (vec k₂) = (s - 2 * n ^ 2) / 2 := by linear_combination hs / 2 - e / 2
  have a₅ : dot (vec p₁) (vec k₁) + dot (vec p₁) (vec k₂) = s / 2 := by linear_combination a₁ - e₁
  exact ⟨a₁, a₂, by linear_combination -ht / 2, by linear_combination -hu / 2, by linear_combination e₂ + a₂ - a₅, by linear_combination e₃ + a₂ - a₅⟩

/-- A pair into another pair through a photon, `e⁻e⁺ → μ⁻μ⁺`, with both masses kept, as a diagram of the code. `c` and `c'` are `−eQ` of the two. -/
noncomputable def photonPair (c c' : ℝ) (p₁ p₂ k₁ k₂ : Real4) (m n s : ℝ) (i j f g : Bool) : ℂ :=
  exchange c c c' c' (share s 0) (vec p₁ + vec p₂) 0 (row (v p₂ m j)) (u p₁ m i) (row (u k₁ n f)) (v k₂ n g)

/-- `Σ |ℳ|² = 8 (c c')² [(t − m² − n²)² + (u − m² − n²)² + 2s(m² + n²)]/s²`. For electrons and muons `c c' = e²`, and without the masses it is `8e⁴(t² + u²)/s²`. -/
theorem photon_pair {p₁ p₂ k₁ k₂ : Real4} {m n s t w : ℝ} (c c' : ℝ) (o₁ : OnShell p₁ m) (o₂ : OnShell p₂ m) (o₃ : OnShell k₁ n) (o₄ : OnShell k₂ n)
    (keep : vec p₁ + vec p₂ = vec k₁ + vec k₂) (hs : dot (vec p₁ + vec p₂) (vec p₁ + vec p₂) = s) (ht : dot (vec p₁ - vec k₁) (vec p₁ - vec k₁) = t)
    (hu : dot (vec p₁ - vec k₂) (vec p₁ - vec k₂) = w) (h0 : s ≠ 0) :
    ∑ i, ∑ j, ∑ f, ∑ g, ‖photonPair c c' p₁ p₂ k₁ k₂ m n s i j f g‖ ^ 2
      = 8 * (c * c') ^ 2 * ((t - m ^ 2 - n ^ 2) ^ 2 + (w - m ^ 2 - n ^ 2) ^ 2 + 2 * s * (m ^ 2 + n ^ 2)) / s ^ 2 := by
  apply ofReal_injective
  have V₂ : ∑ j, vecMulVec (v p₂ m j) (row (v p₂ m j)) = slash (vec p₂) + (-m : ℂ) • 1 := by rw [v_sum o₂, neg_smul, sub_eq_add_neg]
  have V₄ : ∑ j, vecMulVec (v k₂ n j) (row (v k₂ n j)) = slash (vec k₂) + (-n : ℂ) • 1 := by rw [v_sum o₄, neg_smul, sub_eq_add_neg]
  have e : ∀ i j f g, ((‖photonPair c c' p₁ p₂ k₁ k₂ m n s i j f g‖ : ℝ) : ℂ) ^ 2
      = 1 / (s : ℂ) ^ 2 * (dot (current c c (row (v p₂ m j)) (u p₁ m i)) (current c' c' (row (u k₁ n f)) (v k₂ n g))
        * conj (dot (current c c (row (v p₂ m j)) (u p₁ m i)) (current c' c' (row (u k₁ n f)) (v k₂ n g)))) := by
    intro i j f g
    rw [← ofReal_pow, norm_sq, photonPair, exchange_eq _ _ _ _ _ _ _ _ _ _ _ (.inl rfl), share_eq _ _ (.inl h0), map_mul]
    simp only [ofReal_zero, mul_zero, add_zero, map_div₀, map_one, conj_ofReal]
    ring
  push_cast
  simp only [e, ← Finset.mul_sum]
  have swap : ∀ F : Bool → Bool → Bool → Bool → ℂ, ∑ i, ∑ j, ∑ f, ∑ g, F i j f g = ∑ f, ∑ g, ∑ j, ∑ i, F i j f g := by
    intro F; simp only [Fintype.sum_bool]; ring
  rw [swap, photon_square _ _ _ _ V₂ (u_sum o₁) (u_sum o₃) V₄]
  obtain ⟨a₁, a₂, a₃, a₄, a₆, a₇⟩ := products o₁ o₂ o₃ o₄ keep hs ht hu
  have n0 : (s : ℂ) ≠ 0 := by exact_mod_cast h0
  rw [dot_comm (vec p₂) (vec p₁), a₆, a₇, a₁, a₂, a₃, a₄]
  field_simp
  ring

/-! ### Hands: the Z, the W and the muon's decay -/

/-- Fierz's identities: two currents of one hand multiply to `2 (χ×χ′)(ψ×ψ′)`, and two of different hands to `2 (χ·ψ′)(χ′·ψ)`. -/
theorem fierz (χ ψ χ' ψ' : Fin 2 → ℂ) :
    dot (half (-1) χ ψ) (half (-1) χ' ψ') = 2 * ((χ 0 * χ' 1 - χ 1 * χ' 0) * (ψ 0 * ψ' 1 - ψ 1 * ψ' 0))
      ∧ dot (half 1 χ ψ) (half 1 χ' ψ') = 2 * ((χ 0 * χ' 1 - χ 1 * χ' 0) * (ψ 0 * ψ' 1 - ψ 1 * ψ' 0))
      ∧ dot (half (-1) χ ψ) (half 1 χ' ψ') = 2 * ((χ 0 * ψ' 0 + χ 1 * ψ' 1) * (χ' 0 * ψ 0 + χ' 1 * ψ 1))
      ∧ dot (half 1 χ ψ) (half (-1) χ' ψ') = 2 * ((χ 0 * ψ' 0 + χ 1 * ψ' 1) * (χ' 0 * ψ 0 + χ' 1 * ψ 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [dot, half, cons_val]
  · linear_combination ((χ 0 * ψ 1 - χ 1 * ψ 0) * (χ' 1 * ψ' 0 - χ' 0 * ψ' 1)) * I_mul_I
  · linear_combination ((χ 0 * ψ 1 - χ 1 * ψ 0) * (χ' 1 * ψ' 0 - χ' 0 * ψ' 1)) * I_mul_I
  · linear_combination -((χ 0 * ψ 1 - χ 1 * ψ 0) * (χ' 1 * ψ' 0 - χ' 0 * ψ' 1)) * I_mul_I
  · linear_combination -((χ 0 * ψ 1 - χ 1 * ψ 0) * (χ' 1 * ψ' 0 - χ' 0 * ψ' 1)) * I_mul_I

section Hands

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

theorem sum_wedge {S T : Matrix (Fin 2) (Fin 2) ℂ} (x : ι → Fin 2 → ℂ) (y : κ → Fin 2 → ℂ) (hS : ∀ α β, ∑ i, x i α * conj (x i β) = S α β)
    (hT : ∀ α β, ∑ i, y i α * conj (y i β) = T α β) :
    ∑ i, ∑ k, (x i 0 * y k 1 - x i 1 * y k 0) * conj (x i 0 * y k 1 - x i 1 * y k 0) = S 0 0 * T 1 1 + S 1 1 * T 0 0 - S 0 1 * T 1 0 - S 1 0 * T 0 1 := by
  simp only [← hS, ← hT, Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [map_sub, map_mul]; ring

theorem sum_cross {S T : Matrix (Fin 2) (Fin 2) ℂ} (x : ι → Fin 2 → ℂ) (y : κ → Fin 2 → ℂ) (hS : ∀ α β, ∑ i, x i α * conj (x i β) = S α β)
    (hT : ∀ α β, ∑ i, y i α * conj (y i β) = T α β) :
    ∑ i, ∑ k, (conj (x i 0) * y k 0 + conj (x i 1) * y k 1) * conj (conj (x i 0) * y k 0 + conj (x i 1) * y k 1)
      = S 0 0 * T 0 0 + S 1 1 * T 1 1 + S 1 0 * T 0 1 + S 0 1 * T 1 0 := by
  simp only [← hS, ← hT, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [map_add, map_mul, conj_conj]; ring

theorem sum_four (F : ι → ι' → ℂ) (G : κ → κ' → ℂ) : ∑ i, ∑ j, ∑ f, ∑ g, F i f * G j g = (∑ i, ∑ f, F i f) * ∑ j, ∑ g, G j g := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  exact Finset.sum_congr rfl fun f _ => by simp only [Finset.mul_sum]

theorem sum_four' (F : ι → κ' → ℂ) (G : κ → ι' → ℂ) : ∑ i, ∑ j, ∑ f, ∑ g, F i g * G j f = (∑ i, ∑ g, F i g) * ∑ j, ∑ f, G j f := by
  rw [← sum_four]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm

variable (U : ι → Spin → ℂ) (V : κ → Spin → ℂ) (U' : ι' → Spin → ℂ) (V' : κ' → Spin → ℂ) {a b a' b' : Vec} {x y x' y' : ℂ}

theorem half_sum (hU : ∑ i, vecMulVec (U i) (row (U i)) = slash a + x • 1) :
    (∀ α β, ∑ i, U i (.inl α) * conj (U i (.inl β)) = sig a α β) ∧ ∀ α β, ∑ i, U i (.inr α) * conj (U i (.inr β)) = bar a α β := by
  constructor <;> intro α β
  · simpa [Matrix.sum_apply, vecMulVec_apply, row, slash, Matrix.one_apply] using congrFun (congrFun hU (.inl α)) (.inr β)
  · simpa [Matrix.sum_apply, vecMulVec_apply, row, slash, Matrix.one_apply] using congrFun (congrFun hU (.inr α)) (.inl β)

theorem wedge_sig (a b : Vec) : sig a 0 0 * sig b 1 1 + sig a 1 1 * sig b 0 0 - sig a 0 1 * sig b 1 0 - sig a 1 0 * sig b 0 1 = 2 * dot a b := by
  simp [sig, dot]; linear_combination (2 * a 2 * b 2) * I_mul_I
theorem wedge_bar (a b : Vec) : bar a 0 0 * bar b 1 1 + bar a 1 1 * bar b 0 0 - bar a 0 1 * bar b 1 0 - bar a 1 0 * bar b 0 1 = 2 * dot a b := by
  simp [bar, dot]; linear_combination (2 * a 2 * b 2) * I_mul_I
theorem cross_sig (a b : Vec) : sig a 0 0 * bar b 0 0 + sig a 1 1 * bar b 1 1 + sig a 1 0 * bar b 0 1 + sig a 0 1 * bar b 1 0 = 2 * dot a b := by
  simp [sig, bar, dot]; linear_combination (2 * a 2 * b 2) * I_mul_I

/-- Two left-handed currents, as a W makes them, for any masses at the ends: `Σ |J·J′|² = 16 (a·a′)(b·b′)`, where `a` and `a'` are the momenta of the two rows and `b`, `b'` those of
the columns. -/
theorem left_left (hU : ∑ i, vecMulVec (U i) (row (U i)) = slash a + x • 1) (hV : ∑ j, vecMulVec (V j) (row (V j)) = slash b + y • 1)
    (hU' : ∑ i, vecMulVec (U' i) (row (U' i)) = slash a' + x' • 1) (hV' : ∑ j, vecMulVec (V' j) (row (V' j)) = slash b' + y' • 1) :
    ∑ i, ∑ j, ∑ f, ∑ g, dot (current 1 0 (row (U i)) (V j)) (current 1 0 (row (U' f)) (V' g)) * conj (dot (current 1 0 (row (U i)) (V j)) (current 1 0 (row (U' f)) (V' g)))
      = 16 * (dot a a' * dot b b') := by
  have P := sum_wedge (fun i α => U i (.inl α)) (fun i α => U' i (.inl α)) (half_sum U hU).1 (half_sum U' hU').1
  have Q := sum_wedge (fun i α => V i (.inl α)) (fun i α => V' i (.inl α)) (half_sum V hV).1 (half_sum V' hV').1
  trans 4 * ((∑ i, ∑ f, (U i (.inl 0) * U' f (.inl 1) - U i (.inl 1) * U' f (.inl 0)) * conj (U i (.inl 0) * U' f (.inl 1) - U i (.inl 1) * U' f (.inl 0)))
      * ∑ j, ∑ g, (V j (.inl 0) * V' g (.inl 1) - V j (.inl 1) * V' g (.inl 0)) * conj (V j (.inl 0) * V' g (.inl 1) - V j (.inl 1) * V' g (.inl 0)))
  · rw [← sum_four]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    simp only [current_eq, ofReal_one, ofReal_zero, one_smul, zero_smul, add_zero, (fierz _ _ _ _).1, Function.comp_apply, row, Sum.elim_inr, map_mul, map_sub, conj_conj, map_ofNat]
    ring
  · rw [P, Q, wedge_sig, wedge_sig]; ring

/-- Two right-handed ones give the same. -/
theorem right_right (hU : ∑ i, vecMulVec (U i) (row (U i)) = slash a + x • 1) (hV : ∑ j, vecMulVec (V j) (row (V j)) = slash b + y • 1)
    (hU' : ∑ i, vecMulVec (U' i) (row (U' i)) = slash a' + x' • 1) (hV' : ∑ j, vecMulVec (V' j) (row (V' j)) = slash b' + y' • 1) :
    ∑ i, ∑ j, ∑ f, ∑ g, dot (current 0 1 (row (U i)) (V j)) (current 0 1 (row (U' f)) (V' g)) * conj (dot (current 0 1 (row (U i)) (V j)) (current 0 1 (row (U' f)) (V' g)))
      = 16 * (dot a a' * dot b b') := by
  have P := sum_wedge (fun i α => U i (.inr α)) (fun i α => U' i (.inr α)) (half_sum U hU).2 (half_sum U' hU').2
  have Q := sum_wedge (fun i α => V i (.inr α)) (fun i α => V' i (.inr α)) (half_sum V hV).2 (half_sum V' hV').2
  trans 4 * ((∑ i, ∑ f, (U i (.inr 0) * U' f (.inr 1) - U i (.inr 1) * U' f (.inr 0)) * conj (U i (.inr 0) * U' f (.inr 1) - U i (.inr 1) * U' f (.inr 0)))
      * ∑ j, ∑ g, (V j (.inr 0) * V' g (.inr 1) - V j (.inr 1) * V' g (.inr 0)) * conj (V j (.inr 0) * V' g (.inr 1) - V j (.inr 1) * V' g (.inr 0)))
  · rw [← sum_four]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    simp only [current_eq, ofReal_one, ofReal_zero, one_smul, zero_smul, zero_add, (fierz _ _ _ _).2.1, Function.comp_apply, row, Sum.elim_inl, map_mul, map_sub, conj_conj, map_ofNat]
    ring
  · rw [P, Q, wedge_bar, wedge_bar]; ring

/-- A left-handed and a right-handed one: `Σ |J·J′|² = 16 (a·b′)(b·a′)`. -/
theorem left_right (hU : ∑ i, vecMulVec (U i) (row (U i)) = slash a + x • 1) (hV : ∑ j, vecMulVec (V j) (row (V j)) = slash b + y • 1)
    (hU' : ∑ i, vecMulVec (U' i) (row (U' i)) = slash a' + x' • 1) (hV' : ∑ j, vecMulVec (V' j) (row (V' j)) = slash b' + y' • 1) :
    ∑ i, ∑ j, ∑ f, ∑ g, dot (current 1 0 (row (U i)) (V j)) (current 0 1 (row (U' f)) (V' g)) * conj (dot (current 1 0 (row (U i)) (V j)) (current 0 1 (row (U' f)) (V' g)))
      = 16 * (dot a b' * dot a' b) := by
  have P := sum_cross (fun i α => U i (.inl α)) (fun i α => V' i (.inr α)) (half_sum U hU).1 (half_sum V' hV').2
  have Q := sum_cross (fun i α => V i (.inl α)) (fun i α => U' i (.inr α)) (half_sum V hV).1 (half_sum U' hU').2
  trans 4 * ((∑ i, ∑ g, (conj (U i (.inl 0)) * V' g (.inr 0) + conj (U i (.inl 1)) * V' g (.inr 1)) * conj (conj (U i (.inl 0)) * V' g (.inr 0) + conj (U i (.inl 1)) * V' g (.inr 1)))
      * ∑ j, ∑ f, (conj (V j (.inl 0)) * U' f (.inr 0) + conj (V j (.inl 1)) * U' f (.inr 1)) * conj (conj (V j (.inl 0)) * U' f (.inr 0) + conj (V j (.inl 1)) * U' f (.inr 1)))
  · rw [← sum_four']
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    simp only [current_eq, ofReal_one, ofReal_zero, one_smul, zero_smul, zero_add, add_zero, (fierz _ _ _ _).2.2.1, Function.comp_apply, row, Sum.elim_inl, Sum.elim_inr, map_mul, map_add,
      conj_conj, map_ofNat]
    ring
  · rw [P, Q, cross_sig, cross_sig, dot_comm b a']; ring

end Hands

/-- For matter without mass each helicity has one hand, so one of its two currents is 0. -/
theorem one_hand (χ : Spin → ℂ) (p : Real4) (h : Bool) :
    (current 1 0 χ (u p 0 h) = 0 ∨ current 0 1 χ (u p 0 h) = 0) ∧ (current 1 0 χ (v p 0 h) = 0 ∨ current 0 1 χ (v p 0 h) = 0) := by
  have z : ∀ f : Fin 2 → ℂ, half (-1) f 0 = 0 ∧ half 1 f 0 = 0 := by
    intro f; constructor <;> ext μ <;> fin_cases μ <;> simp [half]
  have e : ∀ a χ, halves a 0 χ ∘ Sum.inr = 0 ∧ halves 0 a χ ∘ Sum.inl = 0 := by
    intro a χ; constructor <;> ext i <;> simp [halves]
  have n : minus p 0 = 0 := by simp [minus]
  cases h
  · exact ⟨.inr (by simp [current_eq, u, n, e, z]), .inl (by simp [current_eq, v, n, e, z])⟩
  · exact ⟨.inl (by simp [current_eq, u, n, e, z]), .inr (by simp [current_eq, v, n, e, z])⟩

theorem current_hands (l r : ℝ) (χ ψ : Spin → ℂ) : current l r χ ψ = (l : ℂ) • current 1 0 χ ψ + (r : ℂ) • current 0 1 χ ψ := by
  simp [current_eq]

/-- `e⁻e⁺ → f f̄` through a photon and a Z together, at an energy where no mass counts: the sum of the two diagrams of the code. The photon has the strengths `c`, `c'` and the Z
`l`, `r` with the first pair and `l'`, `r'` with the second. `d` is what `travel` divides by: `1/s` and `1/(s − m_Z² + i m_Z Γ)`. -/
noncomputable def neutralPair (c c' l r l' r' : ℝ) (d d' : ℂ) (M : ℝ) (p₁ p₂ k₁ k₂ : Real4) (i j f g : Bool) : ℂ :=
  exchange c c c' c' d (vec p₁ + vec p₂) 0 (row (v p₂ 0 j)) (u p₁ 0 i) (row (u k₁ 0 f)) (v k₂ 0 g)
    + exchange l r l' r' d' (vec p₁ + vec p₂) M (row (v p₂ 0 j)) (u p₁ 0 i) (row (u k₁ 0 f)) (v k₂ 0 g)

/-- `Σ |ℳ|² = 4 [(|C_LL|² + |C_RR|²) u² + (|C_LR|² + |C_RL|²) t²]` with `C_LR = c c' d + l r' d'` and so on: four combinations of hands that do not interfere. `pairs` in `rates.js`
adds up the same four. -/
theorem neutral_pair {p₁ p₂ k₁ k₂ : Real4} {s t w : ℝ} (c c' l r l' r' : ℝ) (d d' : ℂ) (M : ℝ) (o₁ : OnShell p₁ 0) (o₂ : OnShell p₂ 0) (o₃ : OnShell k₁ 0) (o₄ : OnShell k₂ 0)
    (keep : vec p₁ + vec p₂ = vec k₁ + vec k₂) (hs : dot (vec p₁ + vec p₂) (vec p₁ + vec p₂) = s) (ht : dot (vec p₁ - vec k₁) (vec p₁ - vec k₁) = t)
    (hu : dot (vec p₁ - vec k₂) (vec p₁ - vec k₂) = w) :
    ∑ i, ∑ j, ∑ f, ∑ g, ‖neutralPair c c' l r l' r' d d' M p₁ p₂ k₁ k₂ i j f g‖ ^ 2
      = 4 * ((‖c * c' * d + l * l' * d'‖ ^ 2 + ‖c * c' * d + r * r' * d'‖ ^ 2) * w ^ 2 + (‖c * c' * d + l * r' * d'‖ ^ 2 + ‖c * c' * d + r * l' * d'‖ ^ 2) * t ^ 2) := by
  apply ofReal_injective
  have U₁ : ∑ i, vecMulVec (u p₁ 0 i) (row (u p₁ 0 i)) = slash (vec p₁) + (0 : ℂ) • 1 := by rw [u_sum o₁]; simp
  have U₃ : ∑ i, vecMulVec (u k₁ 0 i) (row (u k₁ 0 i)) = slash (vec k₁) + (0 : ℂ) • 1 := by rw [u_sum o₃]; simp
  have V₂ : ∑ j, vecMulVec (v p₂ 0 j) (row (v p₂ 0 j)) = slash (vec p₂) + (0 : ℂ) • 1 := by rw [v_sum o₂]; simp
  have V₄ : ∑ j, vecMulVec (v k₂ 0 j) (row (v k₂ 0 j)) = slash (vec k₂) + (0 : ℂ) • 1 := by rw [v_sum o₄]; simp
  have con' : ∀ f g, dot (current l' r' (row (u k₁ 0 f)) (v k₂ 0 g)) (vec p₁ + vec p₂) = 0 := by
    intro f g
    have := conserved (a := -vec k₂) (b := vec k₁) (m := 0) (l := l') (r := r') (by simpa [slash_neg, neg_mulVec] using v_dirac o₄ g) (u_row_dirac o₃ f) (.inr rfl)
    rw [show -vec k₂ - vec k₁ = -(vec p₁ + vec p₂) by rw [keep]; abel, dot_neg_right, neg_eq_zero] at this
    exact this
  have e : ∀ i j f g, ((‖neutralPair c c' l r l' r' d d' M p₁ p₂ k₁ k₂ i j f g‖ : ℝ) : ℂ) ^ 2
      = (‖c * c' * d + l * l' * d'‖ : ℂ) ^ 2 * (dot (current 1 0 (row (v p₂ 0 j)) (u p₁ 0 i)) (current 1 0 (row (u k₁ 0 f)) (v k₂ 0 g))
          * conj (dot (current 1 0 (row (v p₂ 0 j)) (u p₁ 0 i)) (current 1 0 (row (u k₁ 0 f)) (v k₂ 0 g))))
        + (‖c * c' * d + r * r' * d'‖ : ℂ) ^ 2 * (dot (current 0 1 (row (v p₂ 0 j)) (u p₁ 0 i)) (current 0 1 (row (u k₁ 0 f)) (v k₂ 0 g))
          * conj (dot (current 0 1 (row (v p₂ 0 j)) (u p₁ 0 i)) (current 0 1 (row (u k₁ 0 f)) (v k₂ 0 g))))
        + (‖c * c' * d + l * r' * d'‖ : ℂ) ^ 2 * (dot (current 1 0 (row (v p₂ 0 j)) (u p₁ 0 i)) (current 0 1 (row (u k₁ 0 f)) (v k₂ 0 g))
          * conj (dot (current 1 0 (row (v p₂ 0 j)) (u p₁ 0 i)) (current 0 1 (row (u k₁ 0 f)) (v k₂ 0 g))))
        + (‖c * c' * d + r * l' * d'‖ : ℂ) ^ 2 * (dot (current 1 0 (row (u k₁ 0 f)) (v k₂ 0 g)) (current 0 1 (row (v p₂ 0 j)) (u p₁ 0 i))
          * conj (dot (current 1 0 (row (u k₁ 0 f)) (v k₂ 0 g)) (current 0 1 (row (v p₂ 0 j)) (u p₁ 0 i)))) := by
    intro i j f g
    simp only [← ofReal_pow, norm_sq]
    rw [neutralPair, exchange_eq _ _ _ _ _ _ _ _ _ _ _ (.inl rfl), exchange_eq _ _ _ _ _ _ _ _ _ _ _ (.inr (.inr (con' f g))), current_hands c c, current_hands c' c', current_hands l r,
      current_hands l' r']
    rcases (one_hand (row (v p₂ 0 j)) p₁ i).1 with h | h <;> rcases (one_hand (row (u k₁ 0 f)) k₂ g).2 with h' | h' <;>
      simp only [h, h', smul_zero, add_zero, zero_add, dot_smul_left, dot_smul_right, dot_zero_left, dot_zero_right, mul_zero, map_zero, map_mul, map_add, conj_ofReal,
        dot_comm (current 1 0 (row (u k₁ 0 f)) (v k₂ 0 g)) (current 0 1 (row (v p₂ 0 j)) (u p₁ 0 i))] <;> ring
  push_cast
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  have swap : ∀ F : Bool → Bool → Bool → Bool → ℂ, ∑ i, ∑ j, ∑ f, ∑ g, F i j f g = ∑ j, ∑ i, ∑ f, ∑ g, F i j f g := by
    intro F; exact Finset.sum_comm
  have swap' : ∀ F : Bool → Bool → Bool → Bool → ℂ, ∑ i, ∑ j, ∑ f, ∑ g, F i j f g = ∑ f, ∑ g, ∑ j, ∑ i, F i j f g := by
    intro F; simp only [Fintype.sum_bool]; ring
  rw [(swap _).trans (left_left _ _ _ _ V₂ U₁ U₃ V₄), (swap _).trans (right_right _ _ _ _ V₂ U₁ U₃ V₄), (swap _).trans (left_right _ _ _ _ V₂ U₁ U₃ V₄),
    (swap' _).trans (left_right _ _ _ _ U₃ V₄ V₂ U₁)]
  obtain ⟨-, -, a₃, a₄, a₆, a₇⟩ := products o₁ o₂ o₃ o₄ keep hs ht hu
  simp only [dot_comm (vec k₁) (vec p₁), a₆, a₇, a₃, a₄]
  push_cast
  ring

/-- The muon's decay `μ⁻ → ν_μ e⁻ ν̄_e` as a diagram of the code, but with nothing for the momentum of the W, which is far heavier than the muon. Neutrinos have the one helicity that
the code gives them. -/
noncomputable def muonDecay (g W : ℝ) (p k e l : Real4) (m n : ℝ) (i f : Bool) : ℂ :=
  exchange (-g / √2) 0 (-g / √2) 0 (share (0 - W * W) 0) 0 W (row (u k 0 false)) (u p m i) (row (u e n f)) (v l 0 true)

/-- `Σ |ℳ|² = 128 G_F² (p_μ·p_ν̄)(p_e·p_ν)`, with both masses kept and `G_F/√2 = g²/8m_W²`. -/
theorem muon_decay {p k e l : Real4} {g W m n G : ℝ} (o₁ : OnShell p m) (o₂ : OnShell k 0) (o₃ : OnShell e n) (o₄ : OnShell l 0) (hW : W ≠ 0)
    (hG : G / √2 = g ^ 2 / (8 * W ^ 2)) :
    ((∑ i, ∑ f, ‖muonDecay g W p k e l m n i f‖ ^ 2 : ℝ) : ℂ) = 128 * G ^ 2 * (dot (vec p) (vec l) * dot (vec e) (vec k)) := by
  have U₂ : ∑ i, vecMulVec (u k 0 i) (row (u k 0 i)) = slash (vec k) + (0 : ℂ) • 1 := by rw [u_sum o₂]; simp
  have V₄ : ∑ j, vecMulVec (v l 0 j) (row (v l 0 j)) = slash (vec l) + (0 : ℂ) • 1 := by rw [v_sum o₄]; simp
  have q : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have q0 : √2 ≠ 0 := by positivity
  have none : ∀ p, minus p 0 = 0 := by simp [minus]
  have z : ∀ ψ, current 1 0 (row (u k 0 true)) ψ = 0 := by
    intro ψ
    have : row (u k 0 true) ∘ Sum.inr = 0 := by ext i; simp [row, u, halves, none]
    rw [current_eq, this]; ext μ; fin_cases μ <;> simp [half]
  have z' : ∀ χ, current 1 0 χ (v l 0 false) = 0 := by
    intro χ
    have : v l 0 false ∘ Sum.inl = 0 := by ext i; simp [v, halves, none]
    rw [current_eq, this]; ext μ; fin_cases μ <;> simp [half]
  have L := left_left (u k 0) (u p m) (u e n) (v l 0) U₂ (u_sum o₁) (u_sum o₃) V₄
  simp only [Fintype.sum_bool, z, z', dot_zero_left, dot_zero_right, map_zero, mul_zero, add_zero, zero_add] at L
  have c : (-1 / W ^ 2 * (g ^ 2 / 2)) ^ 2 = 8 * G ^ 2 := by
    have h : G ^ 2 = 2 * (G / √2) ^ 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [h, hG]
    field_simp
    ring
  have e : ∀ i f, ((‖muonDecay g W p k e l m n i f‖ : ℝ) : ℂ) ^ 2 = 8 * G ^ 2 * (dot (current 1 0 (row (u k 0 false)) (u p m i)) (current 1 0 (row (u e n f)) (v l 0 true))
      * conj (dot (current 1 0 (row (u k 0 false)) (u p m i)) (current 1 0 (row (u e n f)) (v l 0 true)))) := by
    intro i f
    have s : share (0 - W * W) 0 * (((-g / √2 : ℝ) : ℂ) * ((-g / √2 : ℝ) : ℂ)) = ((-1 / W ^ 2 * (g ^ 2 / 2) : ℝ) : ℂ) := by
      rw [share_eq _ _ (.inl (by simpa using hW)), ← ofReal_mul, div_mul_div_comm, q]
      push_cast
      field_simp
      ring
    rw [← ofReal_pow, norm_sq, muonDecay, exchange_eq _ _ _ _ _ _ _ _ _ _ _ (.inr (.inl rfl)), current_hands (-g / √2) 0, current_hands (-g / √2) 0]
    simp only [ofReal_zero, zero_smul, add_zero, dot_smul_left, dot_smul_right, ← mul_assoc] at s ⊢
    rw [s, map_mul, conj_ofReal]
    have c' : (((-1 / W ^ 2 * (g ^ 2 / 2) : ℝ) : ℂ)) ^ 2 = 8 * (G : ℂ) ^ 2 := by exact_mod_cast c
    linear_combination (dot (current 1 0 (row (u k 0 false)) (u p m i)) (current 1 0 (row (u e n f)) (v l 0 true))
      * conj (dot (current 1 0 (row (u k 0 false)) (u p m i)) (current 1 0 (row (u e n f)) (v l 0 true)))) * c'
  push_cast
  simp only [e, Fintype.sum_bool]
  rw [dot_comm (vec k)] at L
  linear_combination 8 * (G : ℂ) ^ 2 * L

/-! ### Light on an electron -/

/-- `γ_μ`, as the slash of a unit vector. -/
def low (μ : Fin 4) : Matrix Spin Spin ℂ := slash (Pi.single μ 1)

theorem con_eq (X : Matrix Spin Spin ℂ) : con X = ∑ μ, eta μ • (low μ * X * low μ) := by
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [gam, ← low, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  fin_cases μ <;> simp [eta]

theorem dot_single (a : Vec) (μ : Fin 4) : eta μ * dot a (Pi.single μ 1) = a μ := by fin_cases μ <;> simp [eta, dot]

theorem slash_eq_low (a : Vec) : ∑ μ, (eta μ * dot a (Pi.single μ 1)) • low μ = slash a := by
  rw [slash_eq_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [dot_single, gam, smul_smul, low]
  congr 1
  fin_cases μ <;> simp [eta]

/-- Any number that is linear in a photon's wave and is 0 for the wave `k`, squared and summed over the two helicities: `−Σ_μ g_μμ |F(e_μ)|²`. The photon may come or go. -/
theorem light_linear {k : Real4} (o : OnShell k 0) (F : Vec →ₗ[ℂ] ℂ) (h0 : F (vec k) = 0) (out : Bool) :
    ∑ h, F (pol k 0 out (some h)) * conj (F (pol k 0 out (some h))) = -∑ μ, eta μ * (F (Pi.single μ 1) * conj (F (Pi.single μ 1))) := by
  let A : Vec := fun μ => eta μ * F (Pi.single μ 1)
  have e : ∀ a, F a = dot A a := by
    intro a
    conv_lhs => rw [show a = ∑ μ, a μ • (Pi.single μ 1 : Vec) by funext ν; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum, dot_eq_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_smul, smul_eq_mul]
    fin_cases μ <;> simp [A, eta, mul_comm]
  have r : dot A (star A) = ∑ μ, eta μ * (F (Pi.single μ 1) * conj (F (Pi.single μ 1))) := by
    rw [dot_eq_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    fin_cases μ <;> simp [A, eta]
  rw [← r]
  simp only [e] at h0 ⊢
  cases out
  · exact light_square o A A h0 h0
  · have c : ∀ h, dot A (pol k 0 true h) = conj (dot (star A) (pol k 0 false h)) := by intro h; rw [pol_out]; simp [dot]
    simp only [c, conj_conj]
    have h1 : dot (star A) (vec k) = 0 := by rw [← conj_dot, h0, map_zero]
    have := light_square o (star A) (star A) h1 h1
    rw [star_star, dot_comm] at this
    rw [← this]
    exact Finset.sum_congr rfl fun h _ => mul_comm _ _

/-- `ℳ` of the code for `e⁻γ → e⁻γ`, two diagrams. In the first the electron takes the photon `k` up, travels with `p + k`, and gives `k'` off. In the second the line is followed from
its other end: `k` meets the row of the electron that leaves, and that travels with `k − p'` to where `k'` leaves. `s` and `w` are the squares of what travels, `c = −eQ`. -/
noncomputable def compton (c m s w : ℝ) (p k p' k' : Real4) (h h' i f : Bool) : ℂ :=
  -I * dot (I • current c c (row (u p' m f)) (travelColumn (share (s - m * m) 0) (vec p + vec k) m ((I • (slash (pol k 0 false (some h)) * hand c c)) *ᵥ u p m i))) (pol k' 0 true (some h'))
    + -I * dot (I • current c c (travelRow (share (w - m * m) 0) (vec k - vec p') m (row (u p' m f) ᵥ* (I • (slash (pol k 0 false (some h)) * hand c c)))) (u p m i))
        (pol k' 0 true (some h'))

/-- What stands between the two spinors, for any two waves `a` and `b` of the photons. -/
noncomputable def middle (m : ℝ) (D D' : ℂ) (Q R a b : Vec) : Matrix Spin Spin ℂ :=
  D • (slash b * (slash Q + (m : ℂ) • 1) * slash a) + D' • (slash a * (slash R + (m : ℂ) • 1) * slash b)

theorem compton_eq (c m s w : ℝ) (p k p' k' : Real4) (h h' i f : Bool) :
    compton c m s w p k p' k' h h' i f = -c ^ 2 * (row (u p' m f) ⬝ᵥ middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (pol k 0 false (some h))
      (pol k' 0 true (some h')) *ᵥ u p m i) := by
  rw [compton, dot_smul_left, dot_smul_left, current_dot, current_dot, hand_same, travel_column, travel_row, neg_sub, middle]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_mulVec, mulVec_smul, dotProduct_smul, vecMul_smul, smul_dotProduct, add_mulVec, dotProduct_add, smul_eq_mul, mulVec_mulVec,
    ← dotProduct_mulVec, ← mul_assoc]
  generalize row (u p' m f) ⬝ᵥ (slash (pol k' 0 true (some h')) * _ * _) *ᵥ u p m i = α
  generalize row (u p' m f) ⬝ᵥ (slash (pol k 0 false (some h)) * _ * _) *ᵥ u p m i = β
  linear_combination -(c : ℂ) ^ 2 * (share (s - m * m) 0 * α + share (w - m * m) 0 * β) * (I * I - 1) * I_mul_I

/-- An electron that takes a photon up, with the photon's momentum for its wave: what it travels through drops out. -/
theorem ward {p k Q : Vec} {m : ℝ} {ψ : Spin → ℂ} (hQ : Q = p + k) (h : (slash p - (m : ℂ) • 1) *ᵥ ψ = 0) :
    ((slash Q + (m : ℂ) • 1) * slash k) *ᵥ ψ = (dot Q Q - (m : ℂ) ^ 2) • ψ := by
  have e : (slash Q + (m : ℂ) • 1) * slash k = (dot Q Q - (m : ℂ) ^ 2) • 1 - (slash Q + (m : ℂ) • 1) * (slash p - (m : ℂ) • 1) := by
    rw [show k = Q - p by rw [hQ]; abel, slash_sub, eq_sub_iff_add_eq, ← mul_add, show slash Q - slash p + (slash p - (m : ℂ) • 1) = slash Q - (m : ℂ) • (1 : Matrix Spin Spin ℂ) by abel]
    simp only [add_mul, mul_sub, slash_sq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  rw [e, sub_mulVec, ← mulVec_mulVec, h, mulVec_zero, sub_zero, smul_mulVec, one_mulVec]

/-- The same for one that gives it off. -/
theorem ward_row {p k Q : Vec} {m : ℝ} {χ : Spin → ℂ} (hQ : Q = p + k) (h : χ ᵥ* (slash p - (m : ℂ) • 1) = 0) :
    χ ᵥ* (slash k * (slash Q + (m : ℂ) • 1)) = (dot Q Q - (m : ℂ) ^ 2) • χ := by
  have e : slash k * (slash Q + (m : ℂ) • 1) = (dot Q Q - (m : ℂ) ^ 2) • 1 - (slash p - (m : ℂ) • 1) * (slash Q + (m : ℂ) • 1) := by
    rw [show k = Q - p by rw [hQ]; abel, slash_sub, eq_sub_iff_add_eq, ← add_mul, show slash Q - slash p + (slash p - (m : ℂ) • 1) = slash Q - (m : ℂ) • (1 : Matrix Spin Spin ℂ) by abel]
    simp only [sub_mul, mul_add, slash_sq, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  rw [e, vecMul_sub, ← vecMul_vecMul, h, zero_vecMul, sub_zero, vecMul_smul, vecMul_one]

/-- What light's own symmetry asks for: either photon's momentum in place of its wave makes the two diagrams cancel, whatever the other wave is. -/
theorem compton_ward {p k p' k' : Real4} {m s w : ℝ} (o : OnShell p m) (o' : OnShell p' m) (keep : vec p + vec k = vec p' + vec k')
    (hs : dot (vec p + vec k) (vec p + vec k) = s) (hw : dot (vec p' - vec k) (vec p' - vec k) = w) (s0 : s - m * m ≠ 0) (w0 : w - m * m ≠ 0) (i f : Bool) (a : Vec) :
    let G := middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k)
    row (u p' m f) ⬝ᵥ G (vec k) a *ᵥ u p m i = 0 ∧ row (u p' m f) ⬝ᵥ G a (vec k') *ᵥ u p m i = 0 := by
  intro G
  have d : share (s - m * m) 0 * (dot (vec p + vec k) (vec p + vec k) - (m : ℂ) ^ 2) = 1 := by
    have : (s : ℂ) - m * m ≠ 0 := by exact_mod_cast s0
    rw [hs, share_eq _ _ (.inl s0)]; push_cast; rw [mul_zero, add_zero, ← sq] at *; field_simp
  have d' : share (w - m * m) 0 * (dot (vec p' - vec k) (vec p' - vec k) - (m : ℂ) ^ 2) = 1 := by
    have : (w : ℂ) - m * m ≠ 0 := by exact_mod_cast w0
    rw [hw, share_eq _ _ (.inl w0)]; push_cast; rw [mul_zero, add_zero, ← sq] at *; field_simp
  have r : vec p' - vec k = vec p - vec k' := by rw [sub_eq_sub_iff_add_eq_add, ← keep]
  have a₁ := ward (Q := vec p + vec k) rfl (u_dirac o i)
  have a₂ := ward_row (Q := vec p' - vec k) (k := -vec k) (by abel) (u_row_dirac o' f)
  have a₃ := ward_row (Q := vec p + vec k) keep (u_row_dirac o' f)
  have a₄ := ward (Q := vec p' - vec k) (k := -vec k') (by rw [r]; abel) (u_dirac o i)
  rw [slash_neg, neg_mul, vecMul_neg, neg_eq_iff_eq_neg] at a₂
  rw [slash_neg, mul_neg, neg_mulVec, neg_eq_iff_eq_neg] at a₄
  constructor
  · simp only [G, middle, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [mul_assoc (slash a), ← mulVec_mulVec, a₁, ← mulVec_mulVec _ (slash (vec k) * _), dotProduct_mulVec _ (slash (vec k) * _), a₂]
    simp only [mulVec_smul, dotProduct_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination (row (u p' m f) ⬝ᵥ slash a *ᵥ u p m i) * (d - d')
  · simp only [G, middle, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [← mulVec_mulVec _ (slash (vec k') * _), dotProduct_mulVec _ (slash (vec k') * _), a₃, mul_assoc (slash a), ← mulVec_mulVec, a₄]
    simp only [mulVec_neg, mulVec_smul, dotProduct_smul, dotProduct_neg, smul_dotProduct, smul_eq_mul]
    linear_combination (row (u p' m f) ⬝ᵥ slash a *ᵥ u p m i) * (d - d')

theorem con_con (X Y q q' : Matrix Spin Spin ℂ) :
    trace (con X * q * con Y * q') = ∑ μ, eta μ * ∑ ν, eta ν * trace (X * (low ν * q * low μ) * Y * (low μ * q' * low ν)) := by
  simp only [con_eq, Finset.sum_mul, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
  rw [show low ν * X * low ν * q * (low μ * Y * low μ) * q' = low ν * (X * low ν * q * (low μ * Y * low μ) * q') by simp only [mul_assoc], trace_mul_comm (low ν)]
  simp only [mul_assoc]

theorem con_cross (X Y q r : Matrix Spin Spin ℂ) :
    trace (X * ∑ μ, eta μ • (con (q * low μ * Y) * r * low μ)) = ∑ μ, eta μ * ∑ ν, eta ν * trace (X * (low ν * q * low μ) * Y * (low ν * r * low μ)) := by
  simp only [con_eq, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, trace_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, mul_assoc]

/-- The two contractions in the part that the two diagrams make together. -/
theorem cross_eval (Q R p : Vec) (m : ℂ) :
    ∑ μ, eta μ • (con ((slash Q + m • 1) * low μ * (slash p + m • 1)) * (slash R + m • 1) * low μ)
      = (-8 * dot Q R) • slash p + (4 * m) • (slash p * slash Q) + (4 * m) • ((slash R + m • 1) * (slash Q + slash p)) + (4 * m ^ 2) • slash R - (8 * m ^ 3) • 1 := by
  have e : ∀ μ, con ((slash Q + m • 1) * low μ * (slash p + m • 1))
      = (-2 : ℂ) • (slash p * low μ * slash Q) + (4 * m * dot (Q + p) (Pi.single μ 1)) • 1 + (-2 * m ^ 2) • low μ := by
    intro μ
    have x : (slash Q + m • 1) * low μ * (slash p + m • 1) = slash Q * low μ * slash p + m • (slash Q * low μ) + m • (low μ * slash p) + m ^ 2 • low μ := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    rw [x, con_add, con_add, con_add, con_smul, con_smul, con_smul, low, con_three, con_two, con_two, con_slash, dot_add_left, dot_comm _ p]
    module
  have y : ∀ X : Matrix Spin Spin ℂ, ∑ μ, eta μ • (dot (Q + p) (Pi.single μ 1) • (X * low μ)) = X * slash (Q + p) := by
    intro X
    rw [← slash_eq_low, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => by rw [mul_smul_comm, smul_smul]
  have z : ∑ μ, eta μ • (con ((slash Q + m • 1) * low μ * (slash p + m • 1)) * (slash R + m • 1) * low μ)
      = (-2 : ℂ) • (slash p * con (slash Q * (slash R + m • 1))) + (4 * m) • ((slash R + m • 1) * slash (Q + p)) + (-2 * m ^ 2) • con (slash R + m • 1) := by
    rw [← y, con_eq, con_eq, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [e, add_mul, add_mul, add_mul, add_mul]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
    module
  rw [z, mul_add, mul_smul_comm, mul_one, con_add, con_smul, con_two, con_slash, con_add, con_smul, con_slash, con_one, slash_add]
  simp only [mul_add, mul_smul_comm, mul_one]
  module

theorem middle_square (X Y : Matrix Spin Spin ℂ) (m : ℝ) (D D' : ℂ) (Q R : Vec) :
    ∑ μ, eta μ * ∑ ν, eta ν * trace (X * middle m D D' Q R (Pi.single μ 1) (Pi.single ν 1) * Y * middle m D D' Q R (Pi.single ν 1) (Pi.single μ 1))
      = D ^ 2 * trace (con X * (slash Q + (m : ℂ) • 1) * con Y * (slash Q + (m : ℂ) • 1)) + D' ^ 2 * trace (con X * (slash R + (m : ℂ) • 1) * con Y * (slash R + (m : ℂ) • 1))
        + D * D' * (trace (X * ∑ μ, eta μ • (con ((slash Q + (m : ℂ) • 1) * low μ * Y) * (slash R + (m : ℂ) • 1) * low μ))
          + trace (X * ∑ μ, eta μ • (con ((slash R + (m : ℂ) • 1) * low μ * Y) * (slash Q + (m : ℂ) • 1) * low μ))) := by
  have swap : ∀ F : Fin 4 → Fin 4 → ℂ, ∑ μ, eta μ * ∑ ν, eta ν * F μ ν = ∑ μ, eta μ * ∑ ν, eta ν * F ν μ := by
    intro F
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  rw [con_con, con_con, con_cross, con_cross, swap (fun μ ν => trace (X * (low ν * (slash R + (m : ℂ) • 1) * low μ) * Y * (low μ * (slash R + (m : ℂ) • 1) * low ν))),
    swap (fun μ ν => trace (X * (low ν * (slash R + (m : ℂ) • 1) * low μ) * Y * (low ν * (slash Q + (m : ℂ) • 1) * low μ)))]
  have lo : ∀ μ, slash (Pi.single μ 1) = low μ := fun _ => rfl
  simp only [middle, lo]
  generalize slash Q + (m : ℂ) • 1 = q
  generalize slash R + (m : ℂ) • 1 = r
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, trace_add, trace_smul, smul_eq_mul]
  ring

/-- Compton's traces, with the numbers `x = p·k` and `y = p·k'`. -/
theorem compton_trace {p k k' : Vec} {m : ℝ} {x y D D' : ℂ} (hp : dot p p = (m : ℂ) ^ 2) (hk : dot k k = 0) (hk' : dot k' k' = 0) (hx : dot p k = x) (hy : dot p k' = y)
    (hkk : dot k k' = x - y) (x0 : x ≠ 0) (y0 : y ≠ 0) (hD : D = 1 / (2 * x)) (hD' : D' = -1 / (2 * y)) :
    ∑ μ, eta μ * ∑ ν, eta ν * trace ((slash (p + k - k') + (m : ℂ) • 1) * middle m D D' (p + k) (p - k') (Pi.single μ 1) (Pi.single ν 1) * (slash p + (m : ℂ) • 1)
        * middle m D D' (p + k) (p - k') (Pi.single ν 1) (Pi.single μ 1))
      = 8 * (y / x + x / y + 2 * m ^ 2 * (1 / x - 1 / y) + m ^ 4 * (1 / x - 1 / y) ^ 2) := by
  rw [middle_square, cross_eval, cross_eval]
  have h1 := dot_comm k p
  have h2 := dot_comm k' p
  have h3 := dot_comm k' k
  simp only [con_add, con_smul, con_slash, con_one]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, ← mul_assoc, trace_add, trace_sub, trace_smul, trace_four, trace_three, trace_two,
    trace_slash, trace_one, smul_eq_mul, dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, h1, h2, h3, hp, hk, hk', hx, hy, hkk, hD, hD']
  field_simp
  ring

/-- The amplitude is linear in the wave of the photon that comes. -/
noncomputable def coming (χ ψ : Spin → ℂ) (m : ℝ) (D D' : ℂ) (Q R b : Vec) : Vec →ₗ[ℂ] ℂ where
  toFun a := χ ⬝ᵥ middle m D D' Q R a b *ᵥ ψ
  map_add' a a' := by simp only [middle, slash_add, mul_add, add_mul, smul_add, add_mulVec, dotProduct_add]; ring
  map_smul' z a := by
    simp only [middle, slash_smul, mul_smul_comm, smul_mul_assoc, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring

/-- And in that of the one that goes. -/
noncomputable def going (χ ψ : Spin → ℂ) (m : ℝ) (D D' : ℂ) (Q R a : Vec) : Vec →ₗ[ℂ] ℂ where
  toFun b := χ ⬝ᵥ middle m D D' Q R a b *ᵥ ψ
  map_add' b b' := by simp only [middle, slash_add, mul_add, add_mul, smul_add, add_mulVec, dotProduct_add]; ring
  map_smul' z b := by
    simp only [middle, slash_smul, mul_smul_comm, smul_mul_assoc, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, RingHom.id_apply]; ring

theorem adj_middle (m d d' : ℝ) (Q R : Real4) (μ ν : Fin 4) :
    adj (middle m d d' (vec Q) (vec R) (Pi.single μ 1) (Pi.single ν 1)) = middle m d d' (vec Q) (vec R) (Pi.single ν 1) (Pi.single μ 1) := by
  have f : ∀ μ, star (Pi.single μ 1 : Vec) = Pi.single μ 1 := by intro μ; ext ν; by_cases h : ν = μ <;> simp [h]
  simp only [middle, adj_add, adj_smul, adj_mul, adj_slash, f, star_vec, adj_one, conj_ofReal, mul_assoc]

/-- Light on an electron, summed over all helicities, those of the photons with it, for any momenta on the mass shell:
`Σ |ℳ|² = 8c⁴ [p·k'/p·k + p·k/p·k' + 2m²(1/p·k − 1/p·k') + m⁴(1/p·k − 1/p·k')²]`, from which Klein and Nishina's formula comes. `c² = e²`, and a quarter of it is the mean over what comes in. -/
theorem compton_square {p k p' k' : Real4} {m s w x y : ℝ} (c : ℝ) (o : OnShell p m) (ok : OnShell k 0) (o' : OnShell p' m) (ok' : OnShell k' 0)
    (keep : vec p + vec k = vec p' + vec k') (hs : dot (vec p + vec k) (vec p + vec k) = s) (hw : dot (vec p' - vec k) (vec p' - vec k) = w)
    (hx : dot (vec p) (vec k) = x) (hy : dot (vec p) (vec k') = y) (x0 : x ≠ 0) (y0 : y ≠ 0) :
    ∑ h, ∑ h', ∑ i, ∑ f, ‖compton c m s w p k p' k' h h' i f‖ ^ 2
      = 8 * c ^ 4 * (y / x + x / y + 2 * m ^ 2 * (1 / x - 1 / y) + m ^ 4 * (1 / x - 1 / y) ^ 2) := by
  have r : vec p' - vec k = vec p - vec k' := by rw [sub_eq_sub_iff_add_eq_add, ← keep]
  have hs' : s - m * m = 2 * x := by
    apply ofReal_injective
    rw [dot_add_left, dot_add_right, dot_add_right, o.dot, ok.dot, dot_comm (vec k) (vec p), hx] at hs
    push_cast at hs ⊢; linear_combination -hs
  have hw' : w - m * m = -2 * y := by
    apply ofReal_injective
    rw [r, dot_sub_left, dot_sub_right, dot_sub_right, o.dot, ok'.dot, dot_comm (vec k') (vec p), hy] at hw
    push_cast at hw ⊢; linear_combination -hw
  have hkk : dot (vec k) (vec k') = x - y := by
    have q : vec p' = vec p + vec k - vec k' := by rw [keep]; abel
    have := o'.dot
    rw [q] at this
    simp only [dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, o.dot, ok.dot, ok'.dot, dot_comm (vec k) (vec p), dot_comm (vec k') (vec p), dot_comm (vec k') (vec k), hx, hy] at this
    push_cast at this
    linear_combination -this / 2
  have s0 : s - m * m ≠ 0 := by rw [hs']; simpa using x0
  have w0 : w - m * m ≠ 0 := by rw [hw']; simpa using y0
  have D : share (s - m * m) 0 = ((1 / (2 * x) : ℝ) : ℂ) := by rw [share_eq _ _ (.inl s0), hs']; push_cast; simp
  have D' : share (w - m * m) 0 = ((-1 / (2 * y) : ℝ) : ℂ) := by rw [share_eq _ _ (.inl w0), hw']; push_cast; simp [div_eq_mul_inv]
  have W := compton_ward o o' keep hs hw s0 w0
  apply ofReal_injective
  have e : ∀ h h' i f, ((‖compton c m s w p k p' k' h h' i f‖ : ℝ) : ℂ) ^ 2
      = c ^ 4 * (row (u p' m f) ⬝ᵥ middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (pol k 0 false (some h)) (pol k' 0 true (some h')) *ᵥ u p m i
        * conj (row (u p' m f) ⬝ᵥ middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (pol k 0 false (some h)) (pol k' 0 true (some h')) *ᵥ u p m i)) := by
    intro h h' i f
    rw [← ofReal_pow, norm_sq, compton_eq, map_mul, map_neg, map_pow, conj_ofReal]; ring
  push_cast
  simp only [e, ← Finset.mul_sum]
  have q : ∀ i f, ∑ h, ∑ h', (row (u p' m f) ⬝ᵥ middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (pol k 0 false (some h)) (pol k' 0 true (some h')) *ᵥ u p m i
        * conj (row (u p' m f) ⬝ᵥ middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (pol k 0 false (some h)) (pol k' 0 true (some h')) *ᵥ u p m i))
      = ∑ μ, eta μ * ∑ ν, eta ν * (row (u p' m f) ⬝ᵥ middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (Pi.single μ 1) (Pi.single ν 1) *ᵥ u p m i
        * conj (row (u p' m f) ⬝ᵥ middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (Pi.single μ 1) (Pi.single ν 1) *ᵥ u p m i)) := by
    intro i f
    have a₁ := fun h' => light_linear ok (coming (row (u p' m f)) (u p m i) m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (pol k' 0 true (some h')))
      (W i f _).1 false
    have a₂ := fun μ => light_linear ok' (going (row (u p' m f)) (u p m i) m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (Pi.single μ 1))
      (W i f _).2 true
    simp only [coming, going, LinearMap.coe_mk, AddHom.coe_mk] at a₁ a₂
    rw [Finset.sum_comm]
    simp only [a₁, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, a₂, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have t : ∀ μ ν, ∑ i, ∑ f, (row (u p' m f) ⬝ᵥ middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (Pi.single μ 1) (Pi.single ν 1) *ᵥ u p m i
        * conj (row (u p' m f) ⬝ᵥ middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p' - vec k) (Pi.single μ 1) (Pi.single ν 1) *ᵥ u p m i))
      = trace ((slash (vec p + vec k - vec k') + (m : ℂ) • 1) * middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p - vec k') (Pi.single μ 1) (Pi.single ν 1)
        * (slash (vec p) + (m : ℂ) • 1) * middle m (share (s - m * m) 0) (share (w - m * m) 0) (vec p + vec k) (vec p - vec k') (Pi.single ν 1) (Pi.single μ 1)) := by
    intro μ ν
    have g₁ : vec p + vec k = vec (p + k) := by ext; simp [vec]
    have g₂ : vec p - vec k' = vec (p - k') := by ext; simp [vec]
    rw [Finset.sum_comm, spin_sum, u_sum o', u_sum o, r, D, D', g₁, g₂, adj_middle, ← g₁, keep, add_sub_cancel_right]
  have swap : ∀ F : Bool → Bool → Bool → Bool → ℂ, ∑ h, ∑ h', ∑ i, ∑ f, F h h' i f = ∑ i, ∑ f, ∑ h, ∑ h', F h h' i f := by
    intro F; simp only [Fintype.sum_bool]; ring
  have swap' : ∀ F : Bool → Bool → Fin 4 → Fin 4 → ℂ, ∑ i, ∑ f, ∑ μ, eta μ * ∑ ν, eta ν * F i f μ ν = ∑ μ, eta μ * ∑ ν, eta ν * ∑ i, ∑ f, F i f μ ν := by
    intro F
    simp only [Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [← mul_add, ← Finset.sum_add_distrib]
  rw [swap]
  simp only [q]
  rw [swap']
  simp only [t]
  rw [compton_trace o.dot (by simpa using ok.dot) (by simpa using ok'.dot) hx hy hkk (by exact_mod_cast x0) (by exact_mod_cast y0) (by rw [D]; push_cast; rfl) (by rw [D']; push_cast; rfl)]
  ring

end QMKitChecks.Traces
