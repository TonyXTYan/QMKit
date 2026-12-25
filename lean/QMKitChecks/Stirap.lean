/-
The three levels of `js/stirap.js`: its Hamiltonian and the dark state.
-/
import QMKitChecks.Kutta
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stimulated Raman adiabatic passage

The code keeps three complex amplitudes as six real numbers. `P` and `S` are the pump and the Stokes pulse, `Δ` and `δ` the detunings, `Γ` the rate at which
the middle state loses.

* `drive_eq` : `deriv` of the code is `-iH` with the matrix `H` of the docs.
* `dark_null`, `dark_only`, `dark_eq` : `darkState` is `(S, 0, -P)/√(P² + S²)`. `H` makes it 0 for `δ = 0`, whatever `Δ` and `Γ` are, and nothing else but its
  multiples.

What a run does is in `StirapRun.lean`, and what its books are worth in `StirapBooks.lean`.
-/

namespace QMKitChecks.Stirap

open Finset Matrix Adiabatic Kutta
open scoped ContDiff

/-! ### The Hamiltonian -/

lemma each {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (i : Fin 6) : P i := by fin_cases i; exacts [h0, h1, h2, h3, h4, h5]

lemma dot6 (u v : Fin 6 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5 := by simp [dotProduct, Fin.sum_univ_six]

/-- `deriv` of the code: `y` holds the real and the imaginary part of the amplitudes of `|1⟩`, `|e⟩` and `|3⟩` in turn. -/
noncomputable def slope (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  let p := P * 0.5
  let s := S * 0.5
  ![p * v 3, -p * v 2, p * v 1 + Δ * v 3 + s * v 5 - Γ / 2 * v 2, -p * v 0 - Δ * v 2 - s * v 4 - Γ / 2 * v 3, s * v 3 + δ * v 5, -s * v 2 - δ * v 4]

lemma slope_0 (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : slope P S Δ δ Γ v 0 = P * 0.5 * v 3 := rfl
lemma slope_1 (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : slope P S Δ δ Γ v 1 = -(P * 0.5) * v 2 := rfl
lemma slope_2 (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : slope P S Δ δ Γ v 2 = P * 0.5 * v 1 + Δ * v 3 + S * 0.5 * v 5 - Γ / 2 * v 2 := rfl
lemma slope_3 (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : slope P S Δ δ Γ v 3 = -(P * 0.5) * v 0 - Δ * v 2 - S * 0.5 * v 4 - Γ / 2 * v 3 := rfl
lemma slope_4 (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : slope P S Δ δ Γ v 4 = S * 0.5 * v 3 + δ * v 5 := rfl
lemma slope_5 (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : slope P S Δ δ Γ v 5 = -(S * 0.5) * v 2 - δ * v 4 := rfl

/-- `deriv` as a linear map. -/
noncomputable def drive (P S Δ δ Γ : ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] Fin 6 → ℝ where
  toFun := slope P S Δ δ Γ
  map_add' u v := by funext i; induction i using each <;> simp only [slope_0, slope_1, slope_2, slope_3, slope_4, slope_5, Pi.add_apply] <;> ring
  map_smul' r v := by funext i; induction i using each <;> simp only [slope_0, slope_1, slope_2, slope_3, slope_4, slope_5, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply] <;> ring

lemma drive_apply (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : drive P S Δ δ Γ v = slope P S Δ δ Γ v := rfl

/-- The three amplitudes. -/
noncomputable def packed (v : Fin 6 → ℝ) : Fin 3 → ℂ := ![⟨v 0, v 1⟩, ⟨v 2, v 3⟩, ⟨v 4, v 5⟩]

/-- The Hamiltonian of the docs, with `-iΓ/2` at the middle state. -/
noncomputable def ham (P S Δ δ Γ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, P / 2, 0; P / 2, Δ - Complex.I * Γ / 2, S / 2; 0, S / 2, δ]

/-- **The code integrates `i dψ/dt = Hψ`**: its six slopes are the parts of `-iHψ`. -/
theorem drive_eq (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : packed (drive P S Δ δ Γ v) = (-Complex.I) • (ham P S Δ δ Γ *ᵥ packed v) := by
  rw [drive_apply]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [packed, ham, slope_0, slope_1, slope_2, slope_3, slope_4, slope_5, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> ring

/-- What a state loses: `d|ψ|²/dt = -Γ|e|²`. -/
lemma drive_dot (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : drive P S Δ δ Γ v ⬝ᵥ v = -(Γ / 2) * (v 2 ^ 2 + v 3 ^ 2) := by
  rw [drive_apply, dot6, slope_0, slope_1, slope_2, slope_3, slope_4, slope_5]; ring

/-! ### The dark state -/

/-- `darkState`, where the fields are not both 0: `scale`, `p`, `s` and `n` as in the code. -/
noncomputable def dark (P S : ℝ) : Fin 3 → ℝ :=
  let scale := max |P| |S|
  let p := P / scale
  let s := S / scale
  let n := √(p ^ 2 + s ^ 2)
  ![s / n, 0, -p / n]

/-- The division by the greater field, which is there for very small and very large ones, changes nothing. -/
theorem dark_eq {P S : ℝ} (h : P ≠ 0 ∨ S ≠ 0) : dark P S = ![S / √(P ^ 2 + S ^ 2), 0, -P / √(P ^ 2 + S ^ 2)] := by
  have hm : 0 < max |P| |S| := by
    rcases h with h | h
    · exact lt_max_of_lt_left (abs_pos.2 h)
    · exact lt_max_of_lt_right (abs_pos.2 h)
  rw [dark]
  generalize max |P| |S| = m at *
  have e : √((P / m) ^ 2 + (S / m) ^ 2) = √(P ^ 2 + S ^ 2) / m := by
    rw [show (P / m) ^ 2 + (S / m) ^ 2 = (P ^ 2 + S ^ 2) / m ^ 2 by ring, Real.sqrt_div (by positivity), Real.sqrt_sq hm.le]
  simp only [e]
  have h1 : S / m / (√(P ^ 2 + S ^ 2) / m) = S / √(P ^ 2 + S ^ 2) := div_div_div_cancel_right₀ hm.ne' _ _
  have h2 : -(P / m) / (√(P ^ 2 + S ^ 2) / m) = -P / √(P ^ 2 + S ^ 2) := by rw [← neg_div, div_div_div_cancel_right₀ hm.ne']
  rw [h1, h2]

/-- **The Hamiltonian makes the dark state 0**, on two-photon resonance, whatever the relay's own detuning and loss are. It has the norm 1. -/
theorem dark_null {P S : ℝ} (h : P ≠ 0 ∨ S ≠ 0) (Δ Γ : ℝ) :
    ham P S Δ 0 Γ *ᵥ (fun i => (dark P S i : ℂ)) = 0 ∧ dark P S 0 ^ 2 + dark P S 1 ^ 2 + dark P S 2 ^ 2 = 1 := by
  have hW : 0 < P ^ 2 + S ^ 2 := by rcases h with h | h <;> positivity
  rw [dark_eq h]
  constructor
  · funext i
    fin_cases i <;> simp [ham, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have := Real.sq_sqrt hW.le
    simp only [Matrix.cons_val, div_pow, this]; field_simp; ring

/-- **And nothing else**: a state that the Hamiltonian makes 0 on resonance is a multiple of the dark state. -/
theorem dark_only {P S : ℝ} (h : P ≠ 0 ∨ S ≠ 0) {Δ Γ : ℝ} {ψ : Fin 3 → ℂ} (h0 : ham P S Δ 0 Γ *ᵥ ψ = 0) : ∃ c : ℂ, ψ = fun i => c * dark P S i := by
  have hW : 0 < P ^ 2 + S ^ 2 := by rcases h with h | h <;> positivity
  have hs := Real.sq_sqrt hW.le
  have hr : (√(P ^ 2 + S ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hW).ne'
  have hs' : (√(P ^ 2 + S ^ 2) : ℂ) ^ 2 = P ^ 2 + S ^ 2 := by exact_mod_cast hs
  have e0 := congrFun h0 0; have e1 := congrFun h0 1; have e2 := congrFun h0 2
  simp [ham, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e0 e1 e2
  have e : ψ 1 = 0 := by
    rcases h with h | h
    · exact e0.resolve_left h
    · exact e2.resolve_left h
  rw [e, mul_zero, add_zero] at e1
  have e3 : (P : ℂ) * ψ 0 + S * ψ 2 = 0 := by linear_combination 2 * e1
  refine ⟨(S * ψ 0 - P * ψ 2) / (√(P ^ 2 + S ^ 2) : ℝ), ?_⟩
  rw [dark_eq h]
  funext i
  fin_cases i <;> simp
  · field_simp; rw [hs']; linear_combination (P : ℂ) * e3
  · exact e
  · field_simp; rw [hs']; linear_combination (S : ℂ) * e3

end QMKitChecks.Stirap
