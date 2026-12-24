/-
The step of QMKit's quantum fluid, `js/fluid.js`: what it keeps, and how long it may be.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import QMKitChecks.SplitStep

/-!
# A step of the Gross–Pitaevskii equation

In the units of the fluid the equation is `iψ' = (−∇²/2 + V + |ψ|² − 1)ψ`. A step is half a kick by everything but the kinetic
energy, free flight on the grid, and half a kick by what is there then.

* `kick_solves` : a kick is the exact motion without the kinetic energy, although `|ψ|²` stands in it.
* `fluidStep_keeps`, `fluidStep_back` : a step keeps the atoms and can be undone, whatever the potentials and the step.
* `ripple_keeps`, `ripple_calm` : on a fluid at rest, a step leaves a quadratic form of every small wave as it is. The form is positive,
  so that no wave ever grows, exactly while `φ + 2·arctan κ < π`. Here `φ` is the phase by which free flight turns the wave
  in a step, and `κ = g n₀ dt/ħ`.
* `ripple_boils` : past that, some wave grows by a factor above 1 in every step.
* `calm_on_grid` : if the shortest wave of the grid is on the right side of the limit, all are.
* `along_across`, `flow_and_pressure` : the parts in which `spectra` counts the energy add up, at a place where `ψ` is not 0.

That `ripple φ κ` is the step for a small wave is derived with SymPy, in `tests/symbolic/fluid.py`.
-/

namespace QMKitChecks.Fluid

open Complex Finset

variable {ι : Type*}

/-! ### The step -/

/-- `#kick`: a turn by `−s(V + |ψ|² − 1)` at each point. -/
noncomputable def kick (V : ι → ℝ) (s : ℝ) (ψ : ι → ℂ) : ι → ℂ :=
  turn (fun q => -(s * (V q + normSq (ψ q) - 1))) ψ

lemma normSq_kick (V : ι → ℝ) (s : ℝ) (ψ : ι → ℂ) (q : ι) : normSq (kick V s ψ q) = normSq (ψ q) :=
  normSq_turn _ _ _

/-- Two kicks in a row are one, which is why `run` may join the half steps of neighbours. -/
theorem kick_kick (V : ι → ℝ) (s t : ℝ) (ψ : ι → ℂ) : kick V s (kick V t ψ) = kick V (s + t) ψ := by
  have h : kick V s (kick V t ψ) = turn (fun q => -(s * (V q + normSq (ψ q) - 1))) (kick V t ψ) := by
    unfold kick; simp only [normSq_turn]
  rw [h, kick, turn_turn, kick]
  congr 1
  funext q
  simp only [Pi.add_apply]
  ring

lemma kick_zero (V : ι → ℝ) (ψ : ι → ℂ) : kick V 0 ψ = ψ := by
  funext q; simp [kick, turn]

/-- The kick solves the equation without the kinetic energy exactly, for any height of the waves. -/
theorem kick_solves (V : ι → ℝ) (ψ : ι → ℂ) (q : ι) (t : ℝ) :
    HasDerivAt (fun t : ℝ => kick V t ψ q)
      (-I * ((V q + normSq (kick V t ψ q) - 1 : ℝ) * kick V t ψ q)) t := by
  rw [normSq_kick]
  set c : ℝ := V q + normSq (ψ q) - 1
  have h1 : HasDerivAt (fun t : ℝ => ((-(t * c) : ℝ) : ℂ) * I) (((-c : ℝ) : ℂ) * I) t := by
    have h : HasDerivAt (fun t : ℝ => -(t * c)) (-c) t := by simpa using ((hasDerivAt_id t).mul_const c).fun_neg
    exact h.ofReal_comp.mul_const I
  have h2 := h1.cexp.mul_const (ψ q)
  have h3 : kick V t ψ q = cexp (((-(t * c) : ℝ) : ℂ) * I) * ψ q := rfl
  rw [h3]
  refine HasDerivAt.congr_deriv (f := fun t : ℝ => kick V t ψ q) h2 ?_
  push_cast
  ring

/-- One step, from the potential `V` to the potential `V'`, with the kinetic map `K` between. -/
noncomputable def fluidStep (V V' : ι → ℝ) (dt : ℝ) (K : (ι → ℂ) → ι → ℂ) (ψ : ι → ℂ) : ι → ℂ :=
  kick V' (dt / 2) (K (kick V (dt / 2) ψ))

/-- A step keeps the number of atoms: for any potentials, beams and loop included, any strength of the waves and any `dt`. -/
theorem fluidStep_keeps [Fintype ι] (V V' : ι → ℝ) (dt : ℝ) {K : (ι → ℂ) → ι → ℂ} (hK : Keeps K) :
    Keeps (fluidStep V V' dt K) := fun ψ => by
  rw [fluidStep, kick, turn_keeps, hK, kick, turn_keeps]

/-- A step back, with the potentials in the other order, undoes a step. -/
theorem fluidStep_back {a b : ℕ} (V V' : Fin a × Fin b → ℝ) (dt : ℝ) (θ : Fin a → ℝ) (η : Fin b → ℝ) (ψ : Fin a × Fin b → ℂ) :
    fluidStep V' V (-dt) (kinetic2D (-θ) (-η)) (fluidStep V V' dt (kinetic2D θ η) ψ) = ψ := by
  simp only [fluidStep]
  rw [kick_kick, show -dt / 2 + dt / 2 = 0 by ring, kick_zero, kinetic2D_neg, kick_kick,
    show -dt / 2 + dt / 2 = 0 by ring, kick_zero]

/-! ### How long a step may be

A small wave on the fluid at rest is `ψ = 1 + p·cos kx + i·q·cos kx`. Half a kick takes `κp` from `q`, and free flight turns `(p, q)`. -/

open Matrix

noncomputable def ripple (φ κ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; -κ, 1] * !![Real.cos φ, Real.sin φ; -Real.sin φ, Real.cos φ] * !![1, 0; -κ, 1]

lemma ripple_eq (φ κ : ℝ) : ripple φ κ = !![Real.cos φ - κ * Real.sin φ, Real.sin φ;
    -(Real.sin φ + 2 * κ * Real.cos φ - κ ^ 2 * Real.sin φ), Real.cos φ - κ * Real.sin φ] := by
  unfold ripple
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem ripple_det (φ κ : ℝ) : (ripple φ κ).det = 1 := by
  rw [ripple_eq, det_fin_two_of]
  linear_combination Real.cos_sq_add_sin_sq φ

/-- What a step keeps of a small wave: its energy, but for terms with `κ`. -/
noncomputable def pulse (φ κ : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  (Real.sin φ + 2 * κ * Real.cos φ - κ ^ 2 * Real.sin φ) * v 0 ^ 2 + Real.sin φ * v 1 ^ 2

theorem ripple_keeps (φ κ : ℝ) (v : Fin 2 → ℝ) : pulse φ κ (ripple φ κ *ᵥ v) = pulse φ κ v := by
  have h := Real.cos_sq_add_sin_sq φ
  rw [ripple_eq]
  simp only [pulse, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  set s := Real.sin φ
  set c := Real.cos φ
  linear_combination ((s + 2 * κ * c - κ ^ 2 * s) * v 0 ^ 2 + s * v 1 ^ 2) * h

/-- The limit, in the words of the formula: `φ + 2·arctan κ < π`. -/
lemma limit_iff {φ κ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi) :
    0 < 1 + (Real.cos φ - κ * Real.sin φ) ↔ φ + 2 * Real.arctan κ < Real.pi := by
  have hs : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e : 1 + (Real.cos φ - κ * Real.sin φ)
      = 2 * Real.cos (φ / 2) * (Real.cos (φ / 2) - κ * Real.sin (φ / 2)) := by
    have h2 : φ = 2 * (φ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    ring
  have ht : Real.tan (Real.pi / 2 - φ / 2) = Real.cos (φ / 2) / Real.sin (φ / 2) := by
    rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
  have ha : Real.arctan (Real.cos (φ / 2) / Real.sin (φ / 2)) = Real.pi / 2 - φ / 2 := by
    rw [← ht]; exact Real.arctan_tan (by linarith) (by linarith)
  rw [e, mul_pos_iff_of_pos_left (by positivity), sub_pos, ← lt_div_iff₀ hs, ← Real.arctan_strictMono.lt_iff_lt, ha]
  constructor <;> intro h <;> linarith

/-- On the right side of the limit the form that a step keeps is positive in both parts of the wave. So however many steps are made,
neither part gets past what the form allows, and the fluid at rest stays calm. -/
theorem ripple_calm {φ κ : ℝ} (h0 : 0 < φ) (hκ : 0 < κ) (h : φ + 2 * Real.arctan κ < Real.pi) :
    0 < Real.sin φ ∧ 0 < Real.sin φ + 2 * κ * Real.cos φ - κ ^ 2 * Real.sin φ ∧
      ∀ (v : Fin 2 → ℝ) (n : ℕ), pulse φ κ ((ripple φ κ ^ n) *ᵥ v) = pulse φ κ v := by
  have ha : 0 < Real.arctan κ := Real.arctan_pos.2 hκ
  have h1 : φ < Real.pi := by linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  refine ⟨hs, ?_, ?_⟩
  · have hlow := (limit_iff h0 h1).2 h
    have hcs := Real.cos_sq_add_sin_sq φ
    have hc1 : Real.cos φ < 1 := by nlinarith [Real.cos_le_one φ, pow_pos hs 2]
    have hhigh : 0 < 1 - (Real.cos φ - κ * Real.sin φ) := by nlinarith [mul_pos hκ hs]
    have key : Real.sin φ * (Real.sin φ + 2 * κ * Real.cos φ - κ ^ 2 * Real.sin φ)
        = (1 + (Real.cos φ - κ * Real.sin φ)) * (1 - (Real.cos φ - κ * Real.sin φ)) := by
      linear_combination hcs
    have := mul_pos hlow hhigh
    rw [← key] at this
    exact (mul_pos_iff_of_pos_left hs).1 this
  · intro v n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ripple_keeps, ih]

/-- Past the limit there is a wave that every step makes higher and turns over. -/
theorem ripple_boils {φ κ : ℝ} (h0 : 0 < φ) (h1 : φ < Real.pi) (h : Real.pi < φ + 2 * Real.arctan κ) :
    ∃ (r : ℝ) (v : Fin 2 → ℝ), r < -1 ∧ v ≠ 0 ∧ ripple φ κ *ᵥ v = r • v := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  have hcs := Real.cos_sq_add_sin_sq φ
  have h2 : 1 + (Real.cos φ - κ * Real.sin φ) < 0 := by
    have hn : ¬ 0 < 1 + (Real.cos φ - κ * Real.sin φ) := fun hp => by
      have := (limit_iff h0 h1).1 hp; linarith
    refine lt_of_le_of_ne (not_lt.1 hn) fun he => ?_
    -- at the limit itself the two sides are equal
    have hs' : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hc' : 0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have e : 1 + (Real.cos φ - κ * Real.sin φ)
        = 2 * Real.cos (φ / 2) * (Real.cos (φ / 2) - κ * Real.sin (φ / 2)) := by
      have h2 : φ = 2 * (φ / 2) := by ring
      conv_lhs => rw [h2, Real.cos_two_mul, Real.sin_two_mul]
      ring
    rw [e] at he
    have h3 : Real.cos (φ / 2) - κ * Real.sin (φ / 2) = 0 := by
      rcases mul_eq_zero.1 he with h4 | h4
      · exact absurd h4 (by positivity)
      · exact h4
    have h5 : κ = Real.tan (Real.pi / 2 - φ / 2) := by
      rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div, eq_div_iff hs'.ne']
      linarith
    have h6 : Real.arctan κ = Real.pi / 2 - φ / 2 := by
      rw [h5]; exact Real.arctan_tan (by linarith) (by linarith)
    linarith
  set t := Real.cos φ - κ * Real.sin φ with ht
  have hd : 0 < t ^ 2 - 1 := by nlinarith
  refine ⟨t - √(t ^ 2 - 1), ![Real.sin φ, -√(t ^ 2 - 1)], ?_, ?_, ?_⟩
  · have := Real.sqrt_nonneg (t ^ 2 - 1); linarith
  · intro h3
    have := congrFun h3 0
    simp at this
    exact hs.ne' this
  · have hq := Real.sq_sqrt hd.le
    rw [ripple_eq, ← ht]
    ext i
    fin_cases i
    · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
    · simp [mulVec, dotProduct, Fin.sum_univ_two]
      have : t ^ 2 = 1 - Real.sin φ * (Real.sin φ + 2 * κ * Real.cos φ - κ ^ 2 * Real.sin φ) := by
        rw [ht]; linear_combination hcs
      linear_combination (-1 : ℝ) * hq - this

/-- The largest phase that free flight gives to a wave of the grid in one step: `ħ(π²/dx² + π²/dy²)dt/2m`. -/
noncomputable def longest (m ħ dx dy dt : ℝ) : ℝ := ħ * ((Real.pi / dx) ^ 2 + (Real.pi / dy) ^ 2) * dt / (2 * m)

/-- With points `dx` apart both ways, and in the fluid's own units, that is `π²dt/dx²`. -/
lemma longest_square {dx : ℝ} (hx : dx ≠ 0) (dt : ℝ) : longest 1 1 dx dx dt = Real.pi ^ 2 * dt / dx ^ 2 := by
  unfold longest; field_simp; ring

/-- One look at the shortest wave is enough for all of them. `g n₀ dt/ħ` is `dt` in the fluid's own units. -/
theorem calm_on_grid {m ħ dx dy dt gn kx ky : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hdt : 0 < dt) (hg : 0 < gn)
    (hx : |kx| ≤ Real.pi / dx) (hy : |ky| ≤ Real.pi / dy) (hk : 0 < kx ^ 2 + ky ^ 2)
    (h : longest m ħ dx dy dt + 2 * Real.arctan (gn * dt / ħ) < Real.pi) (v : Fin 2 → ℝ) (n : ℕ) :
    let φ := ħ * (kx ^ 2 + ky ^ 2) * dt / (2 * m)
    0 < Real.sin φ ∧ 0 < Real.sin φ + 2 * (gn * dt / ħ) * Real.cos φ - (gn * dt / ħ) ^ 2 * Real.sin φ ∧
      pulse φ (gn * dt / ħ) ((ripple φ (gn * dt / ħ) ^ n) *ᵥ v) = pulse φ (gn * dt / ħ) v := by
  intro φ
  have h1 : φ ≤ longest m ħ dx dy dt := by
    have a := sq_le_sq' (by linarith [neg_abs_le kx]) ((le_abs_self kx).trans hx)
    have b := sq_le_sq' (by linarith [neg_abs_le ky]) ((le_abs_self ky).trans hy)
    unfold longest
    simp only [φ]
    gcongr
  have := ripple_calm (φ := φ) (κ := gn * dt / ħ) (by positivity) (by positivity) (by linarith)
  exact ⟨this.1, this.2.1, this.2.2 v n⟩

/-! ### The parts of the energy -/

/-- A wave `(a, b)` of `√n·v` has its square between its parts along and across the wave vector `(kx, ky)`. -/
theorem along_across (kx ky : ℝ) (a b : ℂ) (hk : 0 < kx ^ 2 + ky ^ 2) :
    normSq (kx * a + ky * b) / (kx ^ 2 + ky ^ 2) + normSq (kx * b - ky * a) / (kx ^ 2 + ky ^ 2) = normSq a + normSq b := by
  rw [← add_div, div_eq_iff hk.ne']
  simp [normSq_apply]
  ring

/-- The square of the slope `d` of `ψ = z` is that of the flow, `(Im ψ*∇ψ/|ψ|)²`, and of the quantum pressure, `(∇|ψ|)² = (Re ψ*∇ψ/|ψ|)²`. -/
theorem flow_and_pressure (z d : ℂ) (hz : z ≠ 0) :
    ((starRingEnd ℂ z * d).im / ‖z‖) ^ 2 + ((starRingEnd ℂ z * d).re / ‖z‖) ^ 2 = normSq d := by
  have h : 0 < ‖z‖ ^ 2 := by positivity
  rw [div_pow, div_pow, ← add_div, div_eq_iff h.ne', ← normSq_eq_norm_sq]
  simp [normSq_apply]
  ring

end QMKitChecks.Fluid
