/-
An atom of two levels in a cavity: `JaynesCummings` in `python/qmkit/cavity.py` and in `js/qmkit.js`.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# An atom and the light in a cavity

The atom's frequency is `ω` and the light's `ω + delta`. `H/ħ = (ω + delta) a†a + ω σ_z/2 + g(a†σ₋ + aσ₊)` joins `|e, n⟩` to `|g, n + 1⟩` and to nothing else.

* `atom_moves` : for light with any amplitudes, the state written here solves the Schrödinger equation with this Hamiltonian, for every number of photons.
* `excited_eq` : what `excited` adds up is the chance to find the atom of that state excited.
* `levels_eq` : `levels(n)` are the two energies of the pair `|e, n⟩`, `|g, n + 1⟩`, counted from their middle, and there are no others.
* `excited_start`, `excited_vacuum` : it starts from all the weight there is, and on resonance in the dark it is `cos²(gt)`.
-/

namespace QMKitChecks.Cavity

open Complex Finset

variable (g delta : ℝ)

/-- `rabi(n)`. -/
noncomputable def rabi (n : ℕ) : ℝ := √(delta ^ 2 + (2 * g * √(n + 1)) ^ 2)

/-- `levels(n)`. -/
noncomputable def levels (hbar : ℝ) (n : ℕ) : ℝ × ℝ := (-(hbar * rabi g delta n / 2), hbar * rabi g delta n / 2)

/-- `excited(amplitudes, t)` for a list of the length `size`. -/
noncomputable def excited (size : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℝ :=
  ∑ n ∈ range size, ‖a n‖ ^ 2 -
    ∑ n ∈ range size, Real.sin (t * √(delta ^ 2 + 4 * g ^ 2 * (n + 1)) / 2) ^ 2 * (‖a n‖ ^ 2 * (4 * g ^ 2 * (n + 1)) / (delta ^ 2 + 4 * g ^ 2 * (n + 1)))

variable {g delta}

theorem rabi_sq (n : ℕ) : rabi g delta n ^ 2 = delta ^ 2 + 4 * g ^ 2 * (n + 1) := by
  rw [rabi, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; ring

theorem rabi_pos (hg : 0 < g) (n : ℕ) : 0 < rabi g delta n := Real.sqrt_pos.2 (by positivity)

/-! ### The state -/

/-- What is left of `|e, n⟩` in the frame of the pair's middle. -/
noncomputable def stay (g delta : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  Real.cos (rabi g delta n * t / 2) + I * (delta / rabi g delta n : ℝ) * Real.sin (rabi g delta n * t / 2)

/-- What has gone over to `|g, n + 1⟩`. -/
noncomputable def leave (g delta : ℝ) (n : ℕ) (t : ℝ) : ℂ := -I * (2 * g * √(n + 1) / rabi g delta n : ℝ) * Real.sin (rabi g delta n * t / 2)

/-- The phase of the pair's middle. -/
noncomputable def middle (ω delta : ℝ) (n : ℕ) (t : ℝ) : ℂ := exp (-(I * ((n + 1 / 2) * (ω + delta) : ℝ) * t))

/-- The amplitude of the excited atom with `n` photons, if the light starts with the amplitudes `a`. -/
noncomputable def up (g delta ω : ℝ) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) : ℂ := a n * middle ω delta n t * stay g delta n t

/-- The amplitude of the atom in its ground state with `n` photons. -/
noncomputable def down (g delta ω : ℝ) (a : ℕ → ℂ) : ℕ → ℝ → ℂ
  | 0, _ => 0
  | n + 1, t => a n * middle ω delta n t * leave g delta n t

theorem half_turn (w t : ℝ) : HasDerivAt (fun t : ℝ => ((Real.cos (w * t / 2) : ℝ) : ℂ)) (-(w / 2 : ℝ) * (Real.sin (w * t / 2) : ℝ)) t ∧
    HasDerivAt (fun t : ℝ => ((Real.sin (w * t / 2) : ℝ) : ℂ)) ((w / 2 : ℝ) * (Real.cos (w * t / 2) : ℝ)) t := by
  have h : HasDerivAt (fun t : ℝ => w * t / 2) (w / 2) t := by simpa using ((hasDerivAt_id t).const_mul w).div_const 2
  constructor
  · exact h.cos.ofReal_comp.congr_deriv (by push_cast; ring)
  · exact h.sin.ofReal_comp.congr_deriv (by push_cast; ring)

theorem middle_deriv (ω delta : ℝ) (n : ℕ) (t : ℝ) : HasDerivAt (middle ω delta n) (-(I * ((n + 1 / 2) * (ω + delta) : ℝ)) * middle ω delta n t) t := by
  have h : HasDerivAt (fun t : ℝ => -(I * ((n + 1 / 2) * (ω + delta) : ℝ) * t)) (-(I * ((n + 1 / 2) * (ω + delta) : ℝ) * 1)) t :=
    ((hasDerivAt_id t).ofReal_comp.const_mul _).neg
  exact h.cexp.congr_deriv (by rw [middle]; ring)

/-- **The state solves the Schrödinger equation** `iψ̇ = (H/ħ)ψ`, in both states of the atom and for every number of photons, and starts with the atom excited
and the light as given. In `down` a photon came from an atom that was excited, so with `n = 0` there is nothing to come from. -/
theorem atom_moves (hg : 0 < g) (ω : ℝ) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    HasDerivAt (up g delta ω a n) (-I * ((n * (ω + delta) + ω / 2 : ℝ) * up g delta ω a n t + (g * √(n + 1) : ℝ) * down g delta ω a (n + 1) t)) t ∧
    HasDerivAt (down g delta ω a (n + 1)) (-I * (((n + 1) * (ω + delta) - ω / 2 : ℝ) * down g delta ω a (n + 1) t + (g * √(n + 1) : ℝ) *
      up g delta ω a n t)) t ∧
    down g delta ω a 0 t = 0 ∧ up g delta ω a n 0 = a n ∧ down g delta ω a n 0 = 0 := by
  have hw := rabi_pos (delta := delta) hg n
  have hw' : (rabi g delta n : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have h2 : (rabi g delta n : ℂ) ^ 2 = delta ^ 2 + 4 * g ^ 2 * (n + 1) := by exact_mod_cast rabi_sq (g := g) (delta := delta) n
  have h3 : ((√((n : ℝ) + 1) : ℝ) : ℂ) ^ 2 = n + 1 := by exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)
  obtain ⟨hc, hs⟩ := half_turn (rabi g delta n) t
  have hm := (middle_deriv ω delta n t).const_mul (a n)
  have hI := I_sq
  refine ⟨?_, ?_, rfl, by simp [up, middle, stay], by cases n <;> simp [down, leave]⟩
  · refine (hm.mul (hc.add (hs.const_mul (I * (delta / rabi g delta n : ℝ))))).congr_deriv ?_
    simp only [Pi.add_apply]
    rw [up, down, stay, leave]
    generalize middle ω delta n t = X, ((Real.cos (rabi g delta n * t / 2) : ℝ) : ℂ) = C, ((Real.sin (rabi g delta n * t / 2) : ℝ) : ℂ) = S, (√((n : ℝ) +
      1)) = q at *
    push_cast
    generalize (rabi g delta n : ℂ) = w at *
    field_simp
    linear_combination (a n * X) * (-((delta ^ 2 + 4 * g ^ 2 * q ^ 2) * S) * hI - S * h2 + 4 * g ^ 2 * S * h3)
  · refine (hm.mul (hs.const_mul (-I * (2 * g * √(n + 1) / rabi g delta n : ℝ)))).congr_deriv ?_
    rw [up, down, stay, leave]
    generalize middle ω delta n t = X, ((Real.cos (rabi g delta n * t / 2) : ℝ) : ℂ) = C, ((Real.sin (rabi g delta n * t / 2) : ℝ) : ℂ) = S, (√((n : ℝ) +
      1)) = q at *
    push_cast
    generalize (rabi g delta n : ℂ) = w at *
    field_simp
    ring

/-- What stays, as a chance. -/
theorem stay_sq (hg : 0 < g) (n : ℕ) (t : ℝ) :
    ‖stay g delta n t‖ ^ 2 = 1 - Real.sin (rabi g delta n * t / 2) ^ 2 * (4 * g ^ 2 * (n + 1) / (delta ^ 2 + 4 * g ^ 2 * (n + 1))) := by
  have hw := rabi_pos (delta := delta) hg n
  have h : stay g delta n t = ⟨Real.cos (rabi g delta n * t / 2), delta / rabi g delta n * Real.sin (rabi g delta n * t / 2)⟩ := by
    rw [stay]; apply Complex.ext <;> simp [-ofReal_cos, -ofReal_sin, -ofReal_div]
  have h2 := rabi_sq (g := g) (delta := delta) n
  have h3 := Real.sin_sq_add_cos_sq (rabi g delta n * t / 2)
  rw [← normSq_eq_norm_sq, h, normSq_mk, ← h2]
  have h4 : 4 * g ^ 2 * (n + 1) = rabi g delta n ^ 2 - delta ^ 2 := by rw [h2]; ring
  rw [h4]; field_simp; linear_combination (rabi g delta n ^ 2) * h3

theorem middle_norm (ω delta : ℝ) (n : ℕ) (t : ℝ) : ‖middle ω delta n t‖ = 1 := by
  rw [middle, show -(I * ((n + 1 / 2) * (ω + delta) : ℝ) * (t : ℂ)) = ((-((n + 1 / 2) * (ω + delta) * t) : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

/-- **`excited` is the chance to find the atom excited**: the weight of `|e, n⟩` in that state, over all numbers of photons that the light has. -/
theorem excited_eq (hg : 0 < g) (ω : ℝ) (size : ℕ) (a : ℕ → ℂ) (t : ℝ) : excited g delta size a t = ∑ n ∈ range size, ‖up g delta ω a n t‖ ^ 2 := by
  rw [excited, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  rw [up, norm_mul, norm_mul, middle_norm, mul_one, mul_pow, stay_sq hg, ← rabi_sq, Real.sqrt_sq (rabi_pos hg n).le, mul_comm t]; ring

theorem excited_start (g delta : ℝ) (size : ℕ) (a : ℕ → ℂ) : excited g delta size a 0 = ∑ n ∈ range size, ‖a n‖ ^ 2 := by simp [excited]

/-- In the dark and on resonance the atom gives its quantum away and takes it back: `cos²(gt)`. -/
theorem excited_vacuum (hg : 0 < g) (t : ℝ) : excited g 0 1 (fun _ => 1) t = Real.cos (g * t) ^ 2 := by
  have h : √(4 * g ^ 2) = 2 * g := by rw [show 4 * g ^ 2 = (2 * g) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h2 : 4 * g ^ 2 / (4 * g ^ 2) = 1 := div_self (by positivity)
  simp [excited, h, h2, Real.cos_sq', show t * (2 * g) / 2 = g * t by ring]

/-- **`levels(n)`**: a pair of amplitudes `x` of `|e, n⟩` and `y` of `|g, n + 1⟩` that `H` only multiplies, by `E` from the pair's middle, is there if and only
if `E` is one of the two. -/
theorem levels_eq (hg : 0 < g) {hbar : ℝ} (hh : 0 < hbar) (n : ℕ) (E : ℝ) :
    (∃ x y : ℝ, (x ≠ 0 ∨ y ≠ 0) ∧ hbar * (-delta / 2 * x + g * √(n + 1) * y) = E * x ∧ hbar * (g * √(n + 1) * x + delta / 2 * y) = E * y) ↔
      E = (levels g delta hbar n).1 ∨ E = (levels g delta hbar n).2 := by
  have h2 := rabi_sq (g := g) (delta := delta) n
  have h3 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n + 1)
  have key : (E = (levels g delta hbar n).1 ∨ E = (levels g delta hbar n).2) ↔ E ^ 2 = hbar ^ 2 * (delta ^ 2 / 4 + g ^ 2 * (n + 1)) := by
    rw [levels, show hbar ^ 2 * (delta ^ 2 / 4 + g ^ 2 * (n + 1)) = (hbar * rabi g delta n / 2) ^ 2 by rw [div_pow, mul_pow, h2]; ring,
      sq_eq_sq_iff_eq_or_eq_neg, or_comm]
  rw [key]
  constructor
  · rintro ⟨x, y, h0, h4, h5⟩
    have hx : (E ^ 2 - hbar ^ 2 * (delta ^ 2 / 4 + g ^ 2 * (n + 1))) * x = 0 := by
      linear_combination (-E + hbar * delta / 2) * h4 - (hbar * g * √(n + 1)) * h5 + hbar ^ 2 * g ^ 2 * x * h3
    have hy : (E ^ 2 - hbar ^ 2 * (delta ^ 2 / 4 + g ^ 2 * (n + 1))) * y = 0 := by
      linear_combination (-E - hbar * delta / 2) * h5 - (hbar * g * √(n + 1)) * h4 + hbar ^ 2 * g ^ 2 * y * h3
    rcases h0 with h | h
    · linarith [(mul_eq_zero.1 hx).resolve_right h]
    · linarith [(mul_eq_zero.1 hy).resolve_right h]
  · intro h
    refine ⟨hbar * (g * √(n + 1)), E + hbar * delta / 2, Or.inl (by positivity), by ring, ?_⟩
    linear_combination (hbar ^ 2 * g ^ 2) * h3 - h

end QMKitChecks.Cavity
