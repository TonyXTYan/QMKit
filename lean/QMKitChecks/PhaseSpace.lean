/-
Wigner functions on a grid and those of a cat state that loses energy, `phase_space.py` and `phaseSpace` in `js/qmkit.js`.
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import QMKitChecks.Dft

/-!
# Phase space

* `row_real` : the sum that `wigner` does at a point is real by itself, so that taking the real part loses nothing. `row_eq` : `js/qmkit.js` adds up half as many
  terms and gets the same.
* `wigner_density`, `wigner_norm` : over evenly spaced momenta that fill the period `πħ/dx` once, the values add up to `|ψ|²` at each point of the grid, exactly,
and over all
  points to the norm.
* `cat_damps` : two coherent states that lose energy at the rate `κ` keep their shape, move by `amplitude`, and keep of what is between them the share `coherence`.
That is a solution of the
  master equation, element by element.
* `cat_wigner`, `cat_density` : the closed forms of `wigner` and `density` are the Wigner function and the density of that state. `density_one`, `wigner_marginal` :
the density adds up to 1
  at all times, and is what is left of the Wigner function when all momenta are added up.
* `mean_n_eq`, `purity_eq` : `mean_n` and `purity` for the same state.

`Fock.lean` has the coherent states by numbers of quanta. That the waves `lump` here are the same states is not proved, only that they are what `a` takes to a
multiple of itself
(`lump_lowered`), and that they overlap as those do (`lump_overlap`).
-/

namespace QMKitChecks.PhaseSpace

open Complex Finset MeasureTheory
open scoped ComplexConjugate

/-! ### On a grid -/

/-- The sum at the point `i`, over the pairs of points `s` to the left and right of it: `np.arange(-reach, reach + 1)`. `θ` is `2p·dx/ħ`, and `ψ` is 0 off the grid.
-/
noncomputable def row (ψ : ℤ → ℂ) (i : ℤ) (reach : ℕ) (θ : ℝ) : ℂ :=
  ∑ k ∈ range (2 * reach + 1), cexp (((θ * ((k : ℤ) - reach : ℤ) : ℝ) : ℂ) * I) * (conj (ψ (i + ((k : ℤ) - reach))) * ψ (i - ((k : ℤ) - reach)))

private lemma both_ways (f : ℤ → ℂ) (r : ℕ) : ∑ k ∈ range (2 * r + 1), f ((k : ℤ) - r) = f 0 + ∑ s ∈ range r, (f ((s : ℤ) + 1) + f (-((s : ℤ) + 1))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ',
        Finset.sum_range_succ (fun s : ℕ => f ((s : ℤ) + 1) + f (-((s : ℤ) + 1)))]
    have e : ∀ k : ℕ, ((k + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = (k : ℤ) - r := fun k => by push_cast; ring
    simp only [e]
    rw [ih]
    have e1 : ((0 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) = -((r : ℤ) + 1) := by push_cast; ring
    have e2 : ((2 * r + 1 : ℕ) : ℤ) - (r : ℤ) = (r : ℤ) + 1 := by push_cast; ring
    rw [e1, e2]; ring

/-- **The sum of `js/qmkit.js`**, over one side only, is the same. -/
theorem row_eq (ψ : ℤ → ℂ) (i : ℤ) (r : ℕ) (θ : ℝ) :
    row ψ i r θ = ((normSq (ψ i) + ∑ s ∈ range r, 2 * (((ψ (i + (s + 1))).re * (ψ (i - (s + 1))).re + (ψ (i + (s + 1))).im * (ψ (i - (s + 1))).im) * Real.cos (θ * (s + 1))
      - ((ψ (i + (s + 1))).re * (ψ (i - (s + 1))).im - (ψ (i + (s + 1))).im * (ψ (i - (s + 1))).re) * Real.sin (θ * (s + 1))) : ℝ) : ℂ) := by
  have h := both_ways (fun s => cexp (((θ * (s : ℝ) : ℝ) : ℂ) * I) * (conj (ψ (i + s)) * ψ (i - s))) r
  rw [row, h, ofReal_add, ofReal_sum]
  congr 1
  · simp [normSq_eq_conj_mul_self]
  · refine Finset.sum_congr rfl fun s _ => ?_
    have e : cexp (((θ * ((-((s : ℤ) + 1) : ℤ) : ℝ) : ℝ) : ℂ) * I) = conj (cexp (((θ * (((s : ℤ) + 1 : ℤ) : ℝ) : ℝ) : ℂ) * I)) := by
      rw [← exp_conj]; congr 1; simp; ring
    rw [e, show i + -((s : ℤ) + 1) = i - (s + 1) by ring, show i - -((s : ℤ) + 1) = i + (s + 1) by ring]
    have e2 : (((s : ℤ) + 1 : ℤ) : ℝ) = s + 1 := by push_cast; rfl
    rw [e2, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    apply Complex.ext <;> simp [-ofReal_cos, -ofReal_sin] <;> ring

/-- So the sum is real. -/
theorem row_real (ψ : ℤ → ℂ) (i : ℤ) (r : ℕ) (θ : ℝ) : (row ψ i r θ).im = 0 := by rw [row_eq, ofReal_im]

/-- `wigner(psi, grid, p)[i]`. -/
noncomputable def wigner (ψ : ℤ → ℂ) (n : ℕ) (dx ħ : ℝ) (i : ℕ) (p : ℝ) : ℝ := (row ψ i (min i (n - 1 - i)) (2 * p * dx / ħ)).re * (dx / (Real.pi * ħ))

/-- **The momenta add up to the density**, exactly: `N` of them, `πħ/(N·dx)` apart from any first one on, with `2N` no fewer than the points of the grid. -/
theorem wigner_density (ψ : ℤ → ℂ) {n N : ℕ} (hN : n ≤ 2 * N) {dx ħ : ℝ} (hdx : 0 < dx) (hħ : 0 < ħ) {i : ℕ} (hi : i < n) (p₀ : ℝ) :
    ∑ l : Fin N, wigner ψ n dx ħ i (p₀ + (l : ℕ) * (Real.pi * ħ / (N * dx))) * (Real.pi * ħ / (N * dx)) = normSq (ψ i) := by
  have hN0 : 0 < N := by omega
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hr : min i (n - 1 - i) < N := by omega
  set r := min i (n - 1 - i)
  have hθ : ∀ l : ℕ, 2 * (p₀ + l * (Real.pi * ħ / (N * dx))) * dx / ħ = 2 * p₀ * dx / ħ + 2 * Real.pi * l / N := fun l => by field_simp
  -- each pair of points goes once or more around
  have turn : ∀ s : ℕ, s < r → ∀ a b : ℝ, ∑ l : Fin N, 2 * (a * Real.cos ((2 * p₀ * dx / ħ + 2 * Real.pi * (l : ℕ) / N) * (s + 1))
      - b * Real.sin ((2 * p₀ * dx / ħ + 2 * Real.pi * (l : ℕ) / N) * (s + 1))) = 0 := fun s hs a b => by
    have h := sum_roots (n := N) hN0.ne' ((s : ℤ) + 1)
    rw [ite_eq_right (fun hd => by have := Int.le_of_dvd (by omega) hd; omega)] at h
    have e : ∀ l : Fin N, 2 * (a * Real.cos ((2 * p₀ * dx / ħ + 2 * Real.pi * (l : ℕ) / N) * (s + 1)) - b * Real.sin ((2 * p₀ * dx / ħ + 2 * Real.pi * (l : ℕ) / N) * (s + 1)))
        = (2 * (a + b * I) * cexp ((2 * p₀ * dx / ħ * (s + 1) : ℝ) * I) * cexp (2 * Real.pi * I * ((l : ℕ) : ℂ) * (((s : ℤ) + 1 : ℤ) : ℂ) / N)).re := fun l => by
      have e1 : cexp ((2 * p₀ * dx / ħ * (s + 1) : ℝ) * I) * cexp (2 * Real.pi * I * ((l : ℕ) : ℂ) * (((s : ℤ) + 1 : ℤ) : ℂ) / N)
          = cexp ((((2 * p₀ * dx / ħ + 2 * Real.pi * (l : ℕ) / N) * (s + 1) : ℝ) : ℂ) * I) := by
        rw [← exp_add]; congr 1; push_cast; ring
      rw [mul_assoc (2 * ((a : ℂ) + b * I)), e1, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      simp [-ofReal_cos, -ofReal_sin]; ring
    rw [Finset.sum_congr rfl fun l _ => e l, ← re_sum, ← Finset.mul_sum, h, mul_zero, zero_re]
  have h1 : ∀ l : Fin N, wigner ψ n dx ħ i (p₀ + (l : ℕ) * (Real.pi * ħ / (N * dx))) * (Real.pi * ħ / (N * dx))
      = (row ψ i r (2 * p₀ * dx / ħ + 2 * Real.pi * (l : ℕ) / N)).re / N := fun l => by
    rw [wigner, hθ]
    change (row ψ i r _).re * _ * _ = _
    generalize (row ψ i r _).re = z
    field_simp
  simp only [h1]
  rw [← Finset.sum_div, div_eq_iff hNr]
  simp only [row_eq, ofReal_re]
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_eq_zero fun s hs => turn s (mem_range.1 hs) _ _]
  simp; ring

/-- And over the whole grid to the norm. -/
theorem wigner_norm (ψ : ℤ → ℂ) {n N : ℕ} (hN : n ≤ 2 * N) {dx ħ : ℝ} (hdx : 0 < dx) (hħ : 0 < ħ) (p₀ : ℝ) :
    ∑ i ∈ range n, ∑ l : Fin N, wigner ψ n dx ħ i (p₀ + (l : ℕ) * (Real.pi * ħ / (N * dx))) * (Real.pi * ħ / (N * dx)) * dx = ∑ i ∈ range n, normSq (ψ i) * dx := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_mul, wigner_density ψ hN hdx hħ (mem_range.1 hi)]

/-! ### A cat that loses energy -/

/-- `alpha`, `phase`, `kappa` and `omega`. -/
structure Cat where
  α : ℂ
  φ : ℝ
  κ : ℝ
  ω : ℝ
  live : 0 < 1 + Real.exp (-2 * ‖α‖ ^ 2) * Real.cos φ

namespace Cat

variable (s : Cat)

noncomputable def amplitude (t : ℝ) : ℂ := s.α * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t) : ℝ) * I)
noncomputable def coherence (t : ℝ) : ℝ := Real.exp (2 * ‖s.α‖ ^ 2 * (Real.exp (-(s.κ * t)) - 1))
/-- `_c`, and `N²`. -/
noncomputable def c : ℝ := Real.exp (-2 * ‖s.α‖ ^ 2) * Real.cos s.φ
noncomputable def weight : ℝ := 1 / (2 * (1 + s.c))

lemma norm_amplitude (t : ℝ) : ‖s.amplitude t‖ ^ 2 = ‖s.α‖ ^ 2 * Real.exp (-(s.κ * t)) := by
  rw [amplitude, norm_mul, norm_exp, mul_pow, ← Real.exp_nat_mul]
  congr 2; simp; ring

/-- What is left between the two parts, with what they overlap by, is what it was at the start: that keeps the norm. -/
lemma coherence_overlap (t : ℝ) : s.coherence t * Real.exp (-2 * ‖s.amplitude t‖ ^ 2) = Real.exp (-2 * ‖s.α‖ ^ 2) := by
  rw [coherence, ← Real.exp_add, norm_amplitude]; congr 1; ring

/-- `⟨m|β⟩⟨γ|n⟩` for two coherent states, by numbers of quanta. -/
noncomputable def dyad (β γ : ℂ) (m n : ℕ) : ℂ :=
  cexp (-(‖β‖ ^ 2 / 2 + ‖γ‖ ^ 2 / 2 : ℝ)) * (β ^ m * conj γ ^ n / (√(m.factorial) * √(n.factorial) : ℝ))

/-- The state at the time `t`: the two parts, and the share `coherence` of what is between them. -/
noncomputable def element (t : ℝ) (m n : ℕ) : ℂ :=
  let β := s.amplitude t
  s.weight * (dyad β β m n + dyad (-β) (-β) m n + s.coherence t * (cexp (s.φ * I) * dyad (-β) β m n + cexp (-s.φ * I) * dyad β (-β) m n))

/-- `−iω[a†a, ρ] + κ(aρa† − {a†a, ρ}/2)`, element by element. -/
noncomputable def loses (κ ω : ℝ) (ρ : ℕ → ℕ → ℂ) (m n : ℕ) : ℂ :=
  -I * ω * (m - n) * ρ m n + κ * ((√(m + 1) * √(n + 1) : ℝ) * ρ (m + 1) (n + 1) - (m + n) / 2 * ρ m n)

/-- One pair of coherent states, `|a⟩⟨b|` at the start, but for a constant factor. -/
private lemma pair_damps (κ ω : ℝ) (a b : ℂ) (m n : ℕ) (t : ℝ) :
    let ρ : ℝ → ℕ → ℕ → ℂ := fun t m n => cexp (a * conj b * (1 - Real.exp (-(κ * t)) : ℝ)) *
      ((a * cexp ((-(κ * t / 2) : ℝ) + (-(ω * t) : ℝ) * I)) ^ m * conj (b * cexp ((-(κ * t / 2) : ℝ) + (-(ω * t) : ℝ) * I)) ^ n / (√(m.factorial) * √(n.factorial)
          : ℝ))
    HasDerivAt (fun t => ρ t m n) (loses κ ω (ρ t) m n) t := by
  intro ρ
  have hlin : ∀ (z : ℂ), HasDerivAt (fun t : ℝ => (t : ℂ) * z) z t := fun z => by simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
  have hE : ∀ t : ℝ, cexp ((-(κ * t / 2) : ℝ) + (-(ω * t) : ℝ) * I) = cexp (t * (-(κ / 2) - ω * I)) := fun t => by congr 1; push_cast; ring
  have hEc : ∀ t : ℝ, conj (cexp (t * (-(κ / 2) - ω * I))) = cexp (t * (-(κ / 2) + ω * I)) := fun t => by
    rw [← exp_conj]; congr 1
    have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
    simp [h2]
  have hEE : cexp (t * (-(κ / 2) - ω * I)) * cexp (t * (-(κ / 2) + ω * I)) = (Real.exp (-(κ * t)) : ℝ) := by
    rw [← exp_add, ofReal_exp]; congr 1; push_cast; ring
  have hρ : ∀ (t : ℝ) (m n : ℕ), ρ t m n = a ^ m * conj b ^ n / (√(m.factorial) * √(n.factorial) : ℝ) * (cexp (a * conj b * (1 - Real.exp (-(κ * t)) : ℝ)) *
      cexp (t * (m * (-(κ / 2) - ω * I) + n * (-(κ / 2) + ω * I)))) := fun t m n => by
    simp only [ρ, hE, map_mul, hEc, mul_pow]
    rw [← exp_nat_mul, ← exp_nat_mul]
    rw [show (t : ℂ) * (m * (-(κ / 2) - ω * I) + n * (-(κ / 2) + ω * I)) = m * (t * (-(κ / 2) - ω * I)) + n * (t * (-(κ / 2) + ω * I)) by ring, exp_add]
    ring
  have hf : (fun t => ρ t m n) = fun t : ℝ => a ^ m * conj b ^ n / (√(m.factorial) * √(n.factorial) : ℝ) * (cexp (a * conj b * (1 - Real.exp (-(κ * t)) : ℝ)) *
      cexp (t * (m * (-(κ / 2) - ω * I) + n * (-(κ / 2) + ω * I)))) := funext fun t => hρ t m n
  have hr : HasDerivAt (fun t : ℝ => 1 - Real.exp (-(κ * t))) (κ * Real.exp (-(κ * t))) t := by
    have h1 : HasDerivAt (fun t : ℝ => -(κ * t)) (-κ) t := by simpa using ((hasDerivAt_id t).const_mul κ).fun_neg
    exact (h1.exp.const_sub 1).congr_deriv (by ring_nf)
  have h1 := ((hr.ofReal_comp.const_mul (a * conj b)).cexp.fun_mul (hlin (m * (-(κ / 2) - ω * I) + n * (-(κ / 2) + ω * I))).cexp).const_mul
    (a ^ m * conj b ^ n / (√(m.factorial) * √(n.factorial) : ℝ))
  rw [hf]
  refine h1.congr_deriv ?_
  -- the element further along both ways is `β γ*` times this one
  have hup : ((√(m + 1) * √(n + 1) : ℝ) : ℂ) * ρ t (m + 1) (n + 1) = a * conj b * (Real.exp (-(κ * t)) : ℝ) * ρ t m n := by
    rw [hρ, hρ, ← hEE]
    have f1 : √((m + 1).factorial : ℝ) = √(m + 1) * √(m.factorial) := by rw [Nat.factorial_succ]; push_cast; rw [Real.sqrt_mul (by positivity)]
    have f2 : √((n + 1).factorial : ℝ) = √(n + 1) * √(n.factorial) := by rw [Nat.factorial_succ]; push_cast; rw [Real.sqrt_mul (by positivity)]
    have g1 : ((√(m + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
    have g2 : ((√(n + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
    have g3 : ((√(m.factorial) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast m.factorial_pos)).ne'
    have g4 : ((√(n.factorial) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast n.factorial_pos)).ne'
    have hs : cexp (t * (((m + 1 : ℕ) : ℂ) * (-(κ / 2) - ω * I) + ((n + 1 : ℕ) : ℂ) * (-(κ / 2) + ω * I)))
        = cexp (t * (-(κ / 2) - ω * I)) * cexp (t * (-(κ / 2) + ω * I)) * cexp (t * (m * (-(κ / 2) - ω * I) + n * (-(κ / 2) + ω * I))) := by
      rw [← exp_add, ← exp_add]; congr 1; push_cast; ring
    rw [hs, f1, f2]
    push_cast
    field_simp
    ring
  rw [loses, mul_sub, mul_sub, hup, hρ]
  push_cast
  ring_nf

private lemma dyad_from (t : ℝ) (e e' : ℂ) (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) (m n : ℕ) :
    dyad (e * s.amplitude t) (e' * s.amplitude t) m n = cexp (-(‖s.α‖ ^ 2 * Real.exp (-(s.κ * t)) : ℝ)) *
      ((e * s.α * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t) : ℝ) * I)) ^ m * conj (e' * s.α * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t) : ℝ) * I)) ^ n
        / (√(m.factorial) * √(n.factorial) : ℝ)) := by
  rw [dyad, norm_mul, norm_mul, he, he', one_mul, norm_amplitude]
  congr 2
  · congr 1; push_cast; ring
  · simp only [amplitude, mul_assoc]

/-- **The cat follows the master equation** `ρ̇ = −iω[a†a, ρ] + κ(aρa† − {a†a, ρ}/2)`: with `amplitude` and `coherence` of the code every element of the state
changes as it should. -/
theorem cat_damps (m n : ℕ) (t : ℝ) : HasDerivAt (fun t => s.element t m n) (loses s.κ s.ω (s.element t) m n) t := by
  set A := ‖s.α‖ ^ 2 with hA
  let F : ℂ → ℂ → ℝ → ℕ → ℕ → ℂ := fun a b t m n => cexp (a * conj b * (1 - Real.exp (-(s.κ * t)) : ℝ)) *
      ((a * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t) : ℝ) * I)) ^ m * conj (b * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t)
          : ℝ) * I)) ^ n / (√(m.factorial) * √(n.factorial) : ℝ))
  have haa : s.α * conj s.α = (A : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have hel : ∀ (t : ℝ) (m n : ℕ), s.element t m n = s.weight * cexp (-(A : ℝ)) * (F s.α s.α t m n + F (-s.α) (-s.α) t m n
      + cexp (s.φ * I) * F (-s.α) s.α t m n + cexp (-s.φ * I) * F s.α (-s.α) t m n) := fun t m n => by
    have same : cexp (-(A * Real.exp (-(s.κ * t)) : ℝ)) = cexp (-(A : ℝ)) * cexp ((A : ℂ) * (1 - Real.exp (-(s.κ * t)) : ℝ)) := by
      rw [← exp_add]; congr 1; push_cast; ring
    have far : (s.coherence t : ℂ) * cexp (-(A * Real.exp (-(s.κ * t)) : ℝ)) = cexp (-(A : ℝ)) * cexp (-(A : ℂ) * (1 - Real.exp (-(s.κ * t)) : ℝ)) := by
      rw [coherence, ← hA, ofReal_exp, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    have d1 := s.dyad_from t 1 1 (by simp) (by simp) m n
    have d2 := s.dyad_from t (-1) (-1) (by simp) (by simp) m n
    have d3 := s.dyad_from t (-1) 1 (by simp) (by simp) m n
    have d4 := s.dyad_from t 1 (-1) (by simp) (by simp) m n
    simp only [one_mul, neg_mul] at d1 d2 d3 d4
    rw [← hA] at d1 d2 d3 d4
    simp only [element, F]
    rw [d1, d2, d3, d4]
    rw [show -s.α * conj (-s.α) = (A : ℂ) by rw [map_neg, neg_mul_neg, haa], show -s.α * conj s.α = -(A : ℂ) by rw [neg_mul, haa],
      show s.α * conj (-s.α) = -(A : ℂ) by rw [map_neg, mul_neg, haa], haa]
    simp only [neg_mul] at *
    linear_combination (s.weight : ℂ) * ((s.α * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t) : ℝ) * I)) ^ m * conj (s.α * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t)
        : ℝ) * I)) ^ n
          / (√(m.factorial) * √(n.factorial) : ℝ)
        + (-(s.α * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t) : ℝ) * I))) ^ m * conj (-(s.α * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t) : ℝ) * I))) ^ n
          / (√(m.factorial) * √(n.factorial) : ℝ)) * same
      + (s.weight : ℂ) * (cexp (s.φ * I) * ((-(s.α * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t) : ℝ) * I))) ^ m * conj (s.α * cexp ((-(s.κ * t / 2)
          : ℝ) + (-(s.ω * t) : ℝ) * I)) ^ n
          / (√(m.factorial) * √(n.factorial) : ℝ))
        + cexp (-(s.φ * I)) * ((s.α * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t) : ℝ) * I)) ^ m * conj (-(s.α * cexp ((-(s.κ * t / 2) : ℝ) + (-(s.ω * t)
            : ℝ) * I))) ^ n
          / (√(m.factorial) * √(n.factorial) : ℝ))) * far
  have hd := (((pair_damps s.κ s.ω s.α s.α m n t).fun_add (pair_damps s.κ s.ω (-s.α) (-s.α) m n t)).fun_add
    ((pair_damps s.κ s.ω (-s.α) s.α m n t).const_mul (cexp (s.φ * I)))).fun_add ((pair_damps s.κ s.ω s.α (-s.α) m n t).const_mul (cexp (-s.φ * I)))
  have hd' := hd.const_mul (s.weight * cexp (-(A : ℝ)))
  have e : (fun t => s.element t m n) = fun t => _ := funext fun t => hel t m n
  rw [e]
  refine hd'.congr_deriv ?_
  simp only [loses, hel, F]
  ring

end Cat

/-! ### Its Wigner function -/

/-- The wave of a coherent state, over `ξ = x/x₀`. -/
noncomputable def lump (β : ℂ) (ξ : ℝ) : ℂ := (Real.pi ^ (-(1 / 4) : ℝ) : ℝ) * cexp (-ξ ^ 2 / 2 + √2 * β * ξ - β ^ 2 / 2 - ‖β‖ ^ 2 / 2)

/-- `a = (ξ + d/dξ)/√2` makes `β` times itself of it. -/
theorem lump_lowered (β : ℂ) (ξ : ℝ) : HasDerivAt (lump β) (√2 * β * lump β ξ - ξ * lump β ξ) ξ := by
  have h1 : HasDerivAt (fun ξ : ℝ => -(ξ : ℂ) ^ 2 / 2 + √2 * β * ξ - β ^ 2 / 2 - ‖β‖ ^ 2 / 2) (-ξ + √2 * β) ξ := by
    have h := (hasDerivAt_id ξ).ofReal_comp
    have h2 := ((((h.fun_pow 2).fun_neg.div_const 2).fun_add (h.const_mul (√2 * β))).sub_const (β ^ 2 / 2)).sub_const ((‖β‖ : ℂ) ^ 2 / 2)
    refine h2.congr_deriv ?_
    simp; ring
  refine (h1.cexp.const_mul ((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)).congr_deriv ?_
  unfold lump; ring

private lemma root_pi : (((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)) * (√Real.pi : ℝ) = 1 := by
  rw [← ofReal_mul, ← ofReal_mul, ← Real.rpow_add Real.pi_pos, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
  norm_num

private lemma gauss (b d : ℂ) : ∫ v : ℝ, cexp (-(v : ℂ) ^ 2 + b * v + d) = (√Real.pi : ℝ) * cexp (d + b ^ 2 / 4) := by
  have h := integral_cexp_quadratic (b := -1) (by simp) b d
  have e : (Real.pi : ℂ) / - -1 = (Real.pi : ℝ) := by simp
  rw [e, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow] at h
  rw [show d + b ^ 2 / 4 = d - b ^ 2 / (4 * -1) by ring, ← h]
  congr 1; funext v; congr 1; ring

private lemma sq2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma conj_lump (γ : ℂ) (ξ : ℝ) : conj (lump γ ξ) = (Real.pi ^ (-(1 / 4) : ℝ) : ℝ) * cexp (-ξ ^ 2 / 2 + √2 * conj γ * ξ - conj γ ^ 2 / 2 - ‖γ‖ ^ 2 / 2) := by
  rw [lump, map_mul, conj_ofReal, ← exp_conj]
  congr 2
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [h2]

/-- The overlap of two: `e^{γ*β}`, but for the norms. -/
theorem lump_overlap (β γ : ℂ) : ∫ ξ, conj (lump γ ξ) * lump β ξ = cexp (conj γ * β - ‖β‖ ^ 2 / 2 - ‖γ‖ ^ 2 / 2) := by
  have e : ∀ ξ : ℝ, conj (lump γ ξ) * lump β ξ = ((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
      * cexp (-(ξ : ℂ) ^ 2 + √2 * (β + conj γ) * ξ + (-β ^ 2 / 2 - conj γ ^ 2 / 2 - ‖β‖ ^ 2 / 2 - ‖γ‖ ^ 2 / 2)) := fun ξ => by
    rw [conj_lump, lump, mul_mul_mul_comm, ← exp_add]; congr 2; ring
  simp only [e]
  rw [integral_const_mul, gauss, ← mul_assoc, root_pi, one_mul]
  congr 1
  linear_combination ((β + conj γ) ^ 2 / 4) * sq2

/-- What `|β⟩⟨γ|` has in the integral of the Wigner function. -/
lemma pair_wigner (β γ : ℂ) (ξ η : ℝ) : ∫ v : ℝ, lump β (ξ - v) * conj (lump γ (ξ + v)) * cexp (2 * η * v * I)
    = cexp (-ξ ^ 2 - η ^ 2 + √2 * ξ * (β + conj γ) + √2 * η * (conj γ - β) * I - conj γ * β - ‖β‖ ^ 2 / 2 - ‖γ‖ ^ 2 / 2) := by
  have e : ∀ v : ℝ, lump β (ξ - v) * conj (lump γ (ξ + v)) * cexp (2 * η * v * I) = ((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)
      * cexp (-(v : ℂ) ^ 2 + (√2 * (conj γ - β) + 2 * η * I) * v
        + (-ξ ^ 2 + √2 * (β + conj γ) * ξ - β ^ 2 / 2 - conj γ ^ 2 / 2 - ‖β‖ ^ 2 / 2 - ‖γ‖ ^ 2 / 2)) := fun v => by
    rw [conj_lump, lump, mul_mul_mul_comm, ← exp_add, mul_assoc, ← exp_add]; congr 2; push_cast; ring
  simp only [e]
  rw [integral_const_mul, gauss, ← mul_assoc, root_pi, one_mul]
  congr 1
  linear_combination ((conj γ - β) ^ 2 / 4) * sq2 + (η : ℂ) ^ 2 * I_sq

private lemma pair_integrable (β γ : ℂ) (ξ η : ℝ) : Integrable fun v : ℝ => lump β (ξ - v) * conj (lump γ (ξ + v)) * cexp (2 * η * v * I) := by
  have h := (integrable_cexp_quadratic (b := 1) (by simp) (√2 * (conj γ - β) + 2 * η * I)
    (-ξ ^ 2 + √2 * (β + conj γ) * ξ - β ^ 2 / 2 - conj γ ^ 2 / 2 - ‖β‖ ^ 2 / 2 - ‖γ‖ ^ 2 / 2)).const_mul
    (((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ))
  refine h.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only
  rw [conj_lump, lump, mul_mul_mul_comm, ← exp_add, mul_assoc _ (cexp _) (cexp _), ← exp_add]; congr 2; push_cast; ring

section Pairs

variable (β : ℂ)

private lemma split_parts : conj β = β.re - β.im * I ∧ β = β.re + β.im * I ∧ ((‖β‖ : ℝ) : ℂ) ^ 2 = β.re ^ 2 + β.im ^ 2 := by
  refine ⟨by apply Complex.ext <;> simp, (re_add_im β).symm, ?_⟩
  have hn : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  exact_mod_cast hn

/-- One coherent state: a round hill at `√2β`. -/
private lemma hill (ξ η : ℝ) : ∫ v : ℝ, lump β (ξ - v) * conj (lump β (ξ + v)) * cexp (2 * η * v * I)
    = (Real.exp (-(ξ - √2 * β.re) ^ 2) * Real.exp (-(η - √2 * β.im) ^ 2) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := split_parts β
  rw [pair_wigner, ← Real.exp_add, ofReal_exp, h3, h1]
  generalize β.re = x at *
  generalize β.im = y at *
  rw [h2]
  congr 1; push_cast
  linear_combination (-2 * √2 * η * y + y ^ 2 : ℂ) * I_sq + (x ^ 2 + y ^ 2 : ℂ) * sq2

/-- And what is between two: ripples in the middle. -/
private lemma ripples (ξ η : ℝ) : ∫ v : ℝ, lump (-β) (ξ - v) * conj (lump β (ξ + v)) * cexp (2 * η * v * I)
    = (Real.exp (-ξ ^ 2) * Real.exp (-η ^ 2) : ℝ) * cexp ((2 * (η * (√2 * β.re) - ξ * (√2 * β.im)) : ℝ) * I) := by
  obtain ⟨h1, h2, h3⟩ := split_parts β
  rw [pair_wigner, ← Real.exp_add, ofReal_exp, ← exp_add, norm_neg, h3, h1]
  generalize β.re = x at *
  generalize β.im = y at *
  rw [h2]
  congr 1; push_cast
  linear_combination (-y ^ 2 : ℂ) * I_sq

private lemma place_product (β γ : ℂ) (ξ : ℝ) : lump β ξ * conj (lump γ ξ)
    = (1 / √Real.pi : ℝ) * cexp (-ξ ^ 2 + √2 * (β + conj γ) * ξ - β ^ 2 / 2 - conj γ ^ 2 / 2 - ‖β‖ ^ 2 / 2 - ‖γ‖ ^ 2 / 2) := by
  have h : (((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ) * ((Real.pi ^ (-(1 / 4) : ℝ) : ℝ) : ℂ)) = (1 / √Real.pi : ℝ) := by
    have h0 : ((√Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    rw [ofReal_div, ofReal_one, eq_div_iff h0]; exact root_pi
  rw [conj_lump, lump, mul_mul_mul_comm, ← exp_add, h]; congr 2; ring

private lemma hill_place (ξ : ℝ) : lump β ξ * conj (lump β ξ) = (1 / √Real.pi * Real.exp (-(ξ - √2 * β.re) ^ 2) : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := split_parts β
  rw [place_product, ofReal_mul, ofReal_exp, h3, h1]
  generalize β.re = x at *
  generalize β.im = y at *
  rw [h2]
  congr 2; push_cast
  linear_combination (-y ^ 2 : ℂ) * I_sq + (x ^ 2 : ℂ) * sq2

private lemma ripples_place (ξ : ℝ) : lump (-β) ξ * conj (lump β ξ)
    = (1 / √Real.pi * Real.exp (-ξ ^ 2 - (√2 * β.re) ^ 2) : ℝ) * cexp ((-(2 * ξ * (√2 * β.im)) : ℝ) * I) := by
  obtain ⟨h1, h2, h3⟩ := split_parts β
  rw [place_product, ofReal_mul, ofReal_exp, mul_assoc _ (cexp _) (cexp _), ← exp_add, norm_neg, h3, h1]
  generalize β.re = x at *
  generalize β.im = y at *
  rw [h2]
  congr 2; push_cast
  linear_combination (-y ^ 2 : ℂ) * I_sq + (x ^ 2 : ℂ) * sq2

private lemma four_integrals {f₁ f₂ f₃ f₄ : ℝ → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) (w C a b : ℂ) :
    ∫ v, w * (f₁ v + f₂ v + C * (a * f₃ v + b * f₄ v)) = w * ((∫ v, f₁ v) + (∫ v, f₂ v) + C * (a * (∫ v, f₃ v) + b * ∫ v, f₄ v)) := by
  rw [integral_const_mul, integral_add (f := fun v => f₁ v + f₂ v) (g := fun v => C * (a * f₃ v + b * f₄ v)) (h₁.add h₂)
      (((h₃.const_mul a).add (h₄.const_mul b)).const_mul C),
    integral_add h₁ h₂, integral_const_mul, integral_add (h₃.const_mul a) (h₄.const_mul b), integral_const_mul, integral_const_mul]

end Pairs

namespace Cat

variable (s : Cat)

/-- The state between two places, `⟨x|ρ|x'⟩`, with `x₀ = √(ħ/mω)`. -/
noncomputable def kernel (x₀ t x x' : ℝ) : ℂ :=
  let β := s.amplitude t
  s.weight / x₀ * (lump β (x / x₀) * conj (lump β (x' / x₀)) + lump (-β) (x / x₀) * conj (lump (-β) (x' / x₀))
    + s.coherence t * (cexp (s.φ * I) * (lump (-β) (x / x₀) * conj (lump β (x' / x₀))) + cexp (-s.φ * I) * (lump β (x / x₀) * conj (lump (-β) (x' / x₀)))))

/-- `cat(...).wigner(x, p, t)`. -/
noncomputable def wigner (x₀ ħ x p t : ℝ) : ℝ :=
  let ξ := x / x₀
  let η := p * x₀ / ħ
  let b := √2 * s.amplitude t
  (Real.exp (-(ξ - b.re) ^ 2) * Real.exp (-(η - b.im) ^ 2) + Real.exp (-(ξ + b.re) ^ 2) * Real.exp (-(η + b.im) ^ 2)
    + 2 * s.coherence t * (Real.exp (-ξ ^ 2) * Real.exp (-η ^ 2) * Real.cos (s.φ + 2 * (η * b.re - ξ * b.im)))) / (2 * (1 + s.c) * Real.pi * ħ)

/-- `cat(...).density(x, t)`. -/
noncomputable def density (x₀ x t : ℝ) : ℝ :=
  let ξ := x / x₀
  let b := √2 * s.amplitude t
  (Real.exp (-(ξ - b.re) ^ 2) + Real.exp (-(ξ + b.re) ^ 2) + 2 * s.coherence t * Real.exp (-ξ ^ 2 - b.re ^ 2) * Real.cos (s.φ - 2 * ξ * b.im))
    / (2 * (1 + s.c) * √Real.pi * x₀)

private lemma b_parts (β : ℂ) : ((√2 : ℝ) * β : ℂ).re = √2 * β.re ∧ ((√2 : ℝ) * β : ℂ).im = √2 * β.im := by simp

private lemma two_cos (φ y : ℝ) (E : ℂ) : cexp (φ * I) * (E * cexp (y * I)) + cexp (-φ * I) * (E * cexp (-(y * I))) = E * (2 * Real.cos (φ + y) : ℝ) := by
  have h : ((2 * Real.cos (φ + y) : ℝ) : ℂ) = cexp ((φ + y : ℝ) * I) + cexp (-(φ + y : ℝ) * I) := by rw [ofReal_mul, ofReal_cos, Complex.cos]; push_cast; ring
  have e1 : cexp ((φ + y : ℝ) * I) = cexp (φ * I) * cexp (y * I) := by rw [← exp_add]; congr 1; push_cast; ring
  have e2 : cexp (-(φ + y : ℝ) * I) = cexp (-φ * I) * cexp (-(y * I)) := by rw [← exp_add]; congr 1; push_cast; ring
  rw [h, e1, e2]; ring

/-- **The closed form of `wigner` is the Wigner function of the damped cat**, `(1/πħ)∫⟨x − y|ρ|x + y⟩ e^{2ipy/ħ} dy`. -/
theorem cat_wigner {x₀ ħ : ℝ} (hx : 0 < x₀) (hħ : 0 < ħ) (x p t : ℝ) :
    1 / (Real.pi * ħ) * ∫ y : ℝ, s.kernel x₀ t (x - y) (x + y) * cexp (2 * p * y / ħ * I) = s.wigner x₀ ħ x p t := by
  set β := s.amplitude t with hβ
  set ξ := x / x₀ with hξ
  set η := p * x₀ / ħ with hη
  have hx' : (x₀ : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  -- in the units of the oscillator
  let g : ℝ → ℂ := fun v => s.weight / x₀ * (lump β (ξ - v) * conj (lump β (ξ + v)) * cexp (2 * η * v * I)
    + lump (-β) (ξ - v) * conj (lump (-β) (ξ + v)) * cexp (2 * η * v * I)
    + s.coherence t * (cexp (s.φ * I) * (lump (-β) (ξ - v) * conj (lump β (ξ + v)) * cexp (2 * η * v * I))
      + cexp (-s.φ * I) * (lump β (ξ - v) * conj (lump (-β) (ξ + v)) * cexp (2 * η * v * I))))
  have e1 : ∀ y : ℝ, s.kernel x₀ t (x - y) (x + y) * cexp (2 * p * y / ħ * I) = g (y / x₀) := fun y => by
    have : cexp (2 * p * y / ħ * I) = cexp (2 * (η : ℝ) * ((y / x₀ : ℝ) : ℂ) * I) := by congr 1; rw [hη]; push_cast; field_simp
    simp only [kernel, g, ← hβ]
    rw [this, sub_div, add_div]; ring
  simp only [e1]
  rw [MeasureTheory.Measure.integral_comp_div, abs_of_pos hx, real_smul]
  simp only [g]
  rw [four_integrals (pair_integrable β β ξ η) (pair_integrable (-β) (-β) ξ η) (pair_integrable (-β) β ξ η) (pair_integrable β (-β) ξ η), hill, hill, ripples]
  have h4 := ripples (-β) ξ η
  rw [neg_neg] at h4
  rw [h4]
  have hc := two_cos s.φ (2 * (η * (√2 * β.re) - ξ * (√2 * β.im))) (Real.exp (-ξ ^ 2) * Real.exp (-η ^ 2) : ℝ)
  have e5 : cexp ((2 * (η * (√2 * (-β).re) - ξ * (√2 * (-β).im)) : ℝ) * I) = cexp (-((2 * (η * (√2 * β.re) - ξ * (√2 * β.im)) : ℝ) * I)) := by
    congr 1; rw [neg_re, neg_im]; push_cast; ring
  rw [e5, hc]
  simp only [wigner, weight, ← hβ, ← hξ, ← hη, (b_parts β).1, (b_parts β).2, neg_re, neg_im, mul_neg, sub_neg_eq_add]
  push_cast
  field_simp

/-- **And that of `density` its density.** -/
theorem cat_density {x₀ : ℝ} (hx : 0 < x₀) (x t : ℝ) : s.kernel x₀ t x x = s.density x₀ x t := by
  set β := s.amplitude t with hβ
  set ξ := x / x₀ with hξ
  have h4 := ripples_place (-β) ξ
  rw [neg_neg] at h4
  have hc := two_cos s.φ (-(2 * ξ * (√2 * β.im))) (1 / √Real.pi * Real.exp (-ξ ^ 2 - (√2 * β.re) ^ 2) : ℝ)
  have e5 : cexp ((-(2 * ξ * (√2 * (-β).im)) : ℝ) * I) = cexp (-((-(2 * ξ * (√2 * β.im)) : ℝ) * I)) := by
    congr 1; rw [neg_im]; push_cast; ring
  have e6 : (√2 * (-β).re) ^ 2 = (√2 * β.re) ^ 2 := by rw [neg_re]; ring
  rw [e5, e6] at h4
  have hπ : (√Real.pi : ℝ) ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  simp only [kernel, ← hβ, ← hξ]
  rw [hill_place, hill_place, ripples_place, h4, hc]
  simp only [density, weight, ← hβ, ← hξ, (b_parts β).1, (b_parts β).2, neg_re, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  push_cast
  have hπ' : ((√Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hπ
  have hx' : (x₀ : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp

private lemma bump (b : ℝ) : Integrable (fun v : ℝ => Real.exp (-(v - b) ^ 2)) ∧ ∫ v : ℝ, Real.exp (-(v - b) ^ 2) = √Real.pi := by
  have h1 := integrable_exp_neg_mul_sq (b := 1) one_pos
  have h2 := integral_gaussian 1
  simp only [neg_one_mul, div_one] at h1 h2
  exact ⟨h1.comp_sub_right b, (integral_sub_right_eq_self (fun v : ℝ => Real.exp (-v ^ 2)) b).trans h2⟩

private lemma wavy (φ k : ℝ) : Integrable (fun v : ℝ => Real.exp (-v ^ 2) * Real.cos (φ + 2 * k * v)) ∧
    ∫ v : ℝ, Real.exp (-v ^ 2) * Real.cos (φ + 2 * k * v) = √Real.pi * (Real.exp (-k ^ 2) * Real.cos φ) := by
  have e : ∀ v : ℝ, Real.exp (-v ^ 2) * Real.cos (φ + 2 * k * v) = (cexp (-(v : ℂ) ^ 2 + 2 * k * I * v + φ * I)).re := fun v => by
    have : cexp (-(v : ℂ) ^ 2 + 2 * k * I * v + φ * I) = (Real.exp (-v ^ 2) : ℝ) * cexp ((φ + 2 * k * v : ℝ) * I) := by
      rw [ofReal_exp, ← exp_add]; congr 1; push_cast; ring
    rw [this, re_ofReal_mul, exp_ofReal_mul_I_re]
  have hi : Integrable fun v : ℝ => cexp (-(v : ℂ) ^ 2 + 2 * k * I * v + φ * I) := by
    have := integrable_cexp_quadratic (b := 1) (by simp) (2 * k * I) (φ * I)
    simpa using this
  simp only [e]
  refine ⟨hi.re, ?_⟩
  have h2 := integral_re hi
  simp only [RCLike.re_to_complex] at h2
  rw [h2, gauss, re_ofReal_mul]
  congr 1
  have : (φ * I + (2 * k * I) ^ 2 / 4 : ℂ) = ((-k ^ 2 : ℝ) : ℂ) + φ * I := by push_cast; linear_combination (k : ℂ) ^ 2 * I_sq
  rw [this, exp_add, ← ofReal_exp, re_ofReal_mul, exp_ofReal_mul_I_re]

/-- **The density adds up to 1** at all times. -/
theorem density_one {x₀ : ℝ} (hx : 0 < x₀) (t : ℝ) : ∫ x, s.density x₀ x t = 1 := by
  set β := s.amplitude t with hβ
  have hπ : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hc : 0 < 1 + s.c := s.live
  let g : ℝ → ℝ := fun ξ => 1 / (2 * (1 + s.c) * √Real.pi * x₀) * (Real.exp (-(ξ - √2 * β.re) ^ 2) + Real.exp (-(ξ - -(√2 * β.re)) ^ 2)
    + 2 * s.coherence t * Real.exp (-(√2 * β.re) ^ 2) * (Real.exp (-ξ ^ 2) * Real.cos (s.φ + 2 * -(√2 * β.im) * ξ)))
  have e : ∀ x, s.density x₀ x t = g (x / x₀) := fun x => by
    simp only [density, g, ← hβ, (b_parts β).1, (b_parts β).2]
    rw [show -(x / x₀) ^ 2 - (√2 * β.re) ^ 2 = -(√2 * β.re) ^ 2 + -(x / x₀) ^ 2 by ring, Real.exp_add,
        show s.φ - 2 * (x / x₀) * (√2 * β.im) = s.φ + 2 * -(√2 * β.im) * (x / x₀) by ring,
      sub_neg_eq_add]
    ring
  simp only [e]
  rw [MeasureTheory.Measure.integral_comp_div, abs_of_pos hx, smul_eq_mul]
  obtain ⟨i1, v1⟩ := bump (√2 * β.re)
  obtain ⟨i2, v2⟩ := bump (-(√2 * β.re))
  obtain ⟨i3, v3⟩ := wavy s.φ (-(√2 * β.im))
  simp only [g]
  rw [integral_const_mul, integral_add (f := fun ξ => Real.exp (-(ξ - √2 * β.re) ^ 2) + Real.exp (-(ξ - -(√2 * β.re)) ^ 2)) (i1.add i2) (i3.const_mul _),
      integral_add i1 i2,
    integral_const_mul, v1, v2, v3]
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := by rw [← normSq_eq_norm_sq, normSq_apply]; ring
  have hE : Real.exp (-(√2 * β.re) ^ 2) * Real.exp (-(-(√2 * β.im)) ^ 2) = Real.exp (-2 * ‖β‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; rw [hn, neg_sq, mul_pow, mul_pow, h2]; ring
  have hO := s.coherence_overlap t
  rw [← hβ, ← hE] at hO
  have hcdef : s.coherence t * (Real.exp (-(√2 * β.re) ^ 2) * Real.exp (-(-(√2 * β.im)) ^ 2)) * Real.cos s.φ = s.c := by rw [hO, c]
  have : x₀ * (1 / (2 * (1 + s.c) * √Real.pi * x₀) * (√Real.pi + √Real.pi + 2 * s.coherence t * Real.exp (-(√2 * β.re) ^ 2) * (√Real.pi * (Real.exp (-(-(√2 * β.im)) ^ 2) * Real.cos s.φ))))
      = (1 + s.coherence t * (Real.exp (-(√2 * β.re) ^ 2) * Real.exp (-(-(√2 * β.im)) ^ 2)) * Real.cos s.φ) / (1 + s.c) := by field_simp; ring
  rw [this, hcdef, div_self hc.ne']

/-- **All momenta of the Wigner function together** are the density. -/
theorem wigner_marginal {x₀ ħ : ℝ} (hx : 0 < x₀) (hħ : 0 < ħ) (x t : ℝ) : ∫ p, s.wigner x₀ ħ x p t = s.density x₀ x t := by
  set β := s.amplitude t with hβ
  set ξ := x / x₀ with hξ
  have hπ : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hs : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  let g : ℝ → ℝ := fun η => 1 / (2 * (1 + s.c) * Real.pi * ħ) * (Real.exp (-(ξ - √2 * β.re) ^ 2) * Real.exp (-(η - √2 * β.im) ^ 2)
    + Real.exp (-(ξ + √2 * β.re) ^ 2) * Real.exp (-(η - -(√2 * β.im)) ^ 2)
    + 2 * s.coherence t * Real.exp (-ξ ^ 2) * (Real.exp (-η ^ 2) * Real.cos (s.φ - 2 * ξ * (√2 * β.im) + 2 * (√2 * β.re) * η)))
  have e : ∀ p, s.wigner x₀ ħ x p t = g (p / (ħ / x₀)) := fun p => by
    have hη : p * x₀ / ħ = p / (ħ / x₀) := by field_simp
    simp only [wigner, g, ← hβ, ← hξ, (b_parts β).1, (b_parts β).2, hη]
    rw [sub_neg_eq_add, show s.φ + 2 * (p / (ħ / x₀) * (√2 * β.re) - ξ * (√2 * β.im)) = s.φ - 2 * ξ * (√2 * β.im) + 2 * (√2 * β.re) * (p / (ħ / x₀)) by ring]
    ring
  simp only [e]
  rw [MeasureTheory.Measure.integral_comp_div, abs_of_pos (div_pos hħ hx), smul_eq_mul]
  obtain ⟨i1, v1⟩ := bump (√2 * β.im)
  obtain ⟨i2, v2⟩ := bump (-(√2 * β.im))
  obtain ⟨i3, v3⟩ := wavy (s.φ - 2 * ξ * (√2 * β.im)) (√2 * β.re)
  simp only [g]
  rw [integral_const_mul, integral_add (f := fun η => Real.exp (-(ξ - √2 * β.re) ^ 2) * Real.exp (-(η - √2 * β.im) ^ 2)
      + Real.exp (-(ξ + √2 * β.re) ^ 2) * Real.exp (-(η - -(√2 * β.im)) ^ 2)) ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
    integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, v1, v2, v3]
  simp only [density, ← hβ, ← hξ, (b_parts β).1, (b_parts β).2]
  rw [show -ξ ^ 2 - (√2 * β.re) ^ 2 = -ξ ^ 2 + -(√2 * β.re) ^ 2 by ring, Real.exp_add]
  have hc : 0 < 1 + s.c := s.live
  nth_rw 1 [← hs]
  field_simp

/-! ### Its mean number and its purity -/

private lemma count_sum (z : ℂ) : HasSum (fun n : ℕ => (n : ℂ) * (z ^ n / (n.factorial : ℂ))) (z * cexp z) := by
  have h := NormedSpace.expSeries_div_hasSum_exp z
  rw [← exp_eq_exp_ℂ] at h
  have h1 := h.mul_left z
  have h2 : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * (z ^ (n + 1) / ((n + 1).factorial : ℂ))) (z * cexp z) := by
    refine h1.congr_fun ?_ |> id
    intro n
    have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h4 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [Nat.factorial_succ]; push_cast; field_simp; ring
  have h5 := (hasSum_nat_add_iff (f := fun n : ℕ => (n : ℂ) * (z ^ n / (n.factorial : ℂ))) 1).1 h2
  simpa using h5

/-- `mean_n(t)`. -/
noncomputable def meanN (t : ℝ) : ℝ := Real.exp (-(s.κ * t)) * ‖s.α‖ ^ 2 * (1 - s.c) / (1 + s.c)

/-- **`mean_n` is the mean of the number of quanta** in the state: the sum of `n·ρ_nn`. -/
theorem mean_n_eq (t : ℝ) : HasSum (fun n : ℕ => (n : ℂ) * s.element t n n) (s.meanN t) := by
  set β := s.amplitude t with hβ
  have hd : ∀ (b g : ℂ), HasSum (fun n : ℕ => (n : ℂ) * dyad b g n n) (cexp (-(‖b‖ ^ 2 / 2 + ‖g‖ ^ 2 / 2 : ℝ)) * (b * conj g * cexp (b * conj g))) := fun b g => by
    refine ((count_sum (b * conj g)).mul_left _).congr_fun ?_ |> id
    intro n
    have h : (((√(n.factorial : ℝ)) * √(n.factorial : ℝ) : ℝ) : ℂ) = (n.factorial : ℂ) := by rw [Real.mul_self_sqrt (by positivity)]; simp
    rw [dyad, h, mul_pow]; ring
  have h := (((hd β β).add (hd (-β) (-β))).add ((((hd (-β) β).mul_left (cexp (s.φ * I))).add ((hd β (-β)).mul_left (cexp (-s.φ * I)))).mul_left (s.coherence t : ℂ))).mul_left (s.weight : ℂ)
  have hbb : β * conj β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have hc : 0 < 1 + s.c := s.live
  convert h using 1
  · funext n; simp only [element, ← hβ]; ring
  · have h1 : cexp (-(‖β‖ ^ 2 / 2 + ‖β‖ ^ 2 / 2 : ℝ)) * cexp ((‖β‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [← exp_add]; push_cast; ring_nf; simp
    have h2 : cexp (-(‖β‖ ^ 2 / 2 + ‖β‖ ^ 2 / 2 : ℝ)) * cexp (-((‖β‖ ^ 2 : ℝ) : ℂ)) = (Real.exp (-2 * ‖β‖ ^ 2) : ℝ) := by
      rw [← exp_add, ofReal_exp]; congr 1; push_cast; ring
    have h3 : cexp (s.φ * I) + cexp (-s.φ * I) = (2 * Real.cos s.φ : ℝ) := by rw [ofReal_mul, ofReal_cos, Complex.cos]; push_cast; ring
    have h4 : (s.coherence t : ℂ) * (Real.exp (-2 * ‖β‖ ^ 2) : ℝ) * (2 * Real.cos s.φ : ℝ) = (2 * s.c : ℝ) := by
      rw [← ofReal_mul, s.coherence_overlap t, ← ofReal_mul, c]; congr 1; ring
    rw [norm_neg, map_neg, neg_mul_neg, neg_mul, mul_neg, hbb]
    have hgoal : (s.meanN t : ℂ) = s.weight * ((‖β‖ ^ 2 : ℝ) * (2 - (2 * s.c : ℝ))) := by
      rw [hβ, norm_amplitude, meanN, weight]
      have : ((1 + s.c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      push_cast at this ⊢
      field_simp
    rw [hgoal, ← h4, ← h3]
    linear_combination (-(s.weight : ℂ) * (‖β‖ ^ 2 : ℝ) * 2) * h1 + ((s.weight : ℂ) * (‖β‖ ^ 2 : ℝ) * s.coherence t * (cexp (s.φ * I) + cexp (-s.φ * I))) * h2

open Matrix in
/-- **`purity` is the trace of the square of the state**: `C` has the weights of the four parts `|±β⟩⟨±β|`, and `O` what these states overlap by. -/
theorem purity_eq (t : ℝ) :
    let β := s.amplitude t
    let g : ℂ := s.coherence t * (Real.cos s.φ + Real.sin s.φ * I)
    let q : ℂ := Real.exp (-2 * ‖β‖ ^ 2)
    let C : Matrix (Fin 2) (Fin 2) ℂ := (s.weight : ℂ) • !![1, conj g; g, 1]
    let O : Matrix (Fin 2) (Fin 2) ℂ := fun i j => ∫ ξ, conj (lump (![β, -β] i) ξ) * lump (![β, -β] j) ξ
    trace (C * O * (C * O)) = ((2 * ((1 + g * q) ^ 2).re + 2 * ‖q + g‖ ^ 2) / (4 * (1 + s.c) ^ 2) : ℝ) := by
  intro β g q C O
  have hbb : conj β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, mul_conj, normSq_eq_norm_sq]
  have hO : O = !![1, q; q, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [O, lump_overlap] <;> simp [q]
    · rw [hbb]; push_cast; ring_nf; simp
    · rw [hbb]; push_cast; ring_nf
    · rw [hbb]; push_cast; ring_nf
    · rw [hbb]; push_cast; ring_nf; simp
  have hq : conj q = q := conj_ofReal _
  have hc : ((1 + s.c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 0 < 1 + s.c from s.live).ne'
  have hre : ((((1 + g * q) ^ 2).re : ℝ) : ℂ) = ((1 + g * q) ^ 2 + (1 + conj g * q) ^ 2) / 2 := by
    rw [re_eq_add_conj, map_pow, map_add, map_mul, hq, map_one]
  have hn : ((‖q + g‖ ^ 2 : ℝ) : ℂ) = (q + g) * (q + conj g) := by rw [← normSq_eq_norm_sq, ← mul_conj, map_add, hq]
  rw [hO]
  have hw : (s.weight : ℂ) ^ 2 = 1 / (4 * (1 + s.c : ℝ) ^ 2) := by rw [weight]; push_cast; field_simp; norm_num
  have htr : trace (C * !![1, q; q, 1] * (C * !![1, q; q, 1])) = (s.weight : ℂ) ^ 2 * ((1 + g * q) ^ 2 + (1 + conj g * q) ^ 2 + 2 * ((q + g) * (q + conj g))) := by
    simp [C, trace_fin_two]; ring
  have hr : ((2 * ((1 + g * q) ^ 2).re + 2 * ‖q + g‖ ^ 2 : ℝ) : ℂ) = (1 + g * q) ^ 2 + (1 + conj g * q) ^ 2 + 2 * ((q + g) * (q + conj g)) := by
    rw [ofReal_add, ofReal_mul, ofReal_mul, hre, hn]; push_cast; ring
  rw [htr, hw, ofReal_div, hr]
  push_cast
  ring

end Cat

end QMKitChecks.PhaseSpace
