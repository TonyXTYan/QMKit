/-
How far the steps of the pump in `js/rice-mele.js` are from the motion itself: the Bloch vectors and the number of particles carried.
-/
import QMKitChecks.RiceMele
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The time step of the pump

`step(h)` turns every Bloch vector by the Hamiltonian of the middle of the step, half before and half after it takes the current. `s` is the motion itself,
`s' = 2 d(k, ωt) × s`.

* `spin_step` : after steps of `h` at most over the time `T` a Bloch vector is off by `h² T (D|ω|G + ω²G/4)` at most, with `D` and `G` the greatest sizes of
  `d` and of `∂d/∂θ`.
* `charge_step` : and `q` is off from the time integral of the mean of `s·∂H/∂k` by `h²` times a constant that is written out too.
* `run_length` : every Bloch vector has the length 1 after any number of steps, so `normError` is 0 but for rounding.

So the scheme is of the second order. The steps need not be equal: the last one of `advance` is shorter, and the lab ends a frame with a part of one.
-/

namespace QMKitChecks.RiceMele

open Finset Matrix Adiabatic

/-! ### Near a point -/

lemma cos_tangent (θ c : ℝ) : |Real.cos θ - Real.cos c - (θ - c) * -Real.sin c| ≤ (θ - c) ^ 2 / 2 := by
  have := near_tangent (f := Real.cos) (f' := fun θ => -Real.sin θ) (L := 1) (c := c) (a := min θ c) (b := max θ c) (fun t _ _ => Real.hasDerivAt_cos t)
      (fun t _ _ => by
    rw [neg_sub_neg, abs_sub_comm, one_mul]; exact Real.abs_sin_sub_sin_le _ _) (min_le_right _ _) (le_max_right _ _) (min_le_left θ c) (le_max_left θ c)
  rwa [one_mul] at this

lemma sin_tangent (θ c : ℝ) : |Real.sin θ - Real.sin c - (θ - c) * Real.cos c| ≤ (θ - c) ^ 2 / 2 := by
  have := near_tangent (f := Real.sin) (f' := Real.cos) (L := 1) (c := c) (a := min θ c) (b := max θ c) (fun t _ _ => Real.hasDerivAt_sin t) (fun t _ _ => by
    rw [one_mul]; exact Real.abs_cos_sub_cos_le _ _) (min_le_right _ _) (le_max_right _ _) (min_le_left θ c) (le_max_left θ c)
  rwa [one_mul] at this

/-! ### Sizes -/

variable (p : Setting)

/-- `∂d/∂θ`. -/
noncomputable def swing (k θ : ℝ) : Fin 3 → ℝ := ![-(p.δ * Real.sin θ) * (1 - Real.cos k), p.δ * Real.sin θ * Real.sin k, p.Δ * Real.cos θ]
/-- `∂²d/∂k∂θ`, the slope of the velocity. -/
noncomputable def whirl (k θ : ℝ) : Fin 3 → ℝ := ![-(p.δ * Real.sin θ) * Real.sin k, p.δ * Real.sin θ * Real.cos k, 0]
/-- The slope of that. -/
noncomputable def whirl' (k θ : ℝ) : Fin 3 → ℝ := ![-(p.δ * Real.cos θ) * Real.sin k, p.δ * Real.cos θ * Real.cos k, 0]

/-- No `d` is longer than `D`. -/
noncomputable def D : ℝ := √(4 * p.J ^ 2 + (p.Δ + |p.b|) ^ 2)
/-- And no `∂d/∂θ` longer than `G`. -/
noncomputable def G : ℝ := √(4 * p.δ ^ 2 + p.Δ ^ 2)

variable {p}

lemma size_vec (x y z : ℝ) : size ![x, y, z] = √(x ^ 2 + y ^ 2 + z ^ 2) := by rw [size, dot3]; simp [sq]

lemma swing_eq (k θ : ℝ) (i : Fin 3) : HasDerivAt (fun θ => field p k θ i) (swing p k θ i) θ := by
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  have ho : HasDerivAt (fun θ => outer p θ) (p.δ * Real.sin θ) θ := ((hc.const_mul p.δ).const_sub p.J).congr_deriv (by ring)
  have hi : HasDerivAt (fun θ => inner p θ) (-(p.δ * Real.sin θ)) θ := ((hc.const_mul p.δ).const_add p.J).congr_deriv (by ring)
  induction i using each
  · exact (hi.fun_add (ho.mul_const (Real.cos k))).congr_deriv (by simp [swing]; ring)
  · exact (ho.mul_const (Real.sin k)).congr_deriv (by simp [swing])
  · exact ((hs.const_mul p.Δ).add_const p.b).congr_deriv (by simp [swing])

lemma whirl_eq (k θ : ℝ) (i : Fin 3) : HasDerivAt (fun θ => speed p k θ i) (whirl p k θ i) θ ∧ HasDerivAt (fun θ => whirl p k θ i) (whirl' p k θ i) θ := by
  have hc := Real.hasDerivAt_cos θ
  have hs := Real.hasDerivAt_sin θ
  have ho : HasDerivAt (fun θ => outer p θ) (p.δ * Real.sin θ) θ := ((hc.const_mul p.δ).const_sub p.J).congr_deriv (by ring)
  induction i using each
  · exact ⟨(ho.fun_neg.mul_const (Real.sin k)).congr_deriv (by simp [whirl]), ((hs.const_mul p.δ).fun_neg.mul_const (Real.sin k)).congr_deriv (by simp [whirl'])⟩
  · exact ⟨(ho.mul_const (Real.cos k)).congr_deriv (by simp [whirl]), ((hs.const_mul p.δ).mul_const (Real.cos k)).congr_deriv (by simp [whirl'])⟩
  · exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩

lemma field_size (hp : p.Good) (k θ : ℝ) : size (field p k θ) ≤ D p := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [field_sq, bowl]
  obtain ⟨h1, h2⟩ := hops_nonneg hp θ
  have h3 := mul_nonneg (mul_nonneg h1 h2) (by linarith [Real.cos_le_one k] : 0 ≤ 1 - Real.cos k)
  have h4 : (p.Δ * Real.sin θ + p.b) ^ 2 ≤ (p.Δ + |p.b|) ^ 2 := by
    refine sq_le_sq' ?_ ?_
    · nlinarith [neg_abs_le p.b, Real.neg_one_le_sin θ, hp.Δ_pos]
    · nlinarith [le_abs_self p.b, Real.sin_le_one θ, hp.Δ_pos]
  have h5 : 4 * p.δ ^ 2 * (1 - Real.sin θ ^ 2) = 4 * p.J ^ 2 - 4 * (inner p θ * outer p θ) := by
    rw [inner, outer]; linear_combination (-4 * p.δ ^ 2) * Real.sin_sq_add_cos_sq θ
  linarith

lemma swing_size (k θ : ℝ) : size (swing p k θ) ≤ G p := by
  rw [swing, size_vec, G]
  refine Real.sqrt_le_sqrt ?_
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq k
  have h3 := Real.neg_one_le_cos k
  have h4 : (-(p.δ * Real.sin θ) * (1 - Real.cos k)) ^ 2 + (p.δ * Real.sin θ * Real.sin k) ^ 2 = (p.δ * Real.sin θ) ^ 2 * (2 - 2 * Real.cos k) :=
      by linear_combination (p.δ * Real.sin θ) ^ 2 * h2
  have h5 : (p.δ * Real.sin θ) ^ 2 * (2 - 2 * Real.cos k) ≤ p.δ ^ 2 * 4 := by
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith [sq_nonneg (Real.cos θ), sq_nonneg (Real.sin θ)]
  have h6 : (p.Δ * Real.cos θ) ^ 2 ≤ p.Δ ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg (p.Δ * Real.sin θ), sq_nonneg p.Δ]
  linarith

lemma speed_size (hp : p.Good) (k θ : ℝ) : size (speed p k θ) ≤ 2 * p.J ∧ size (whirl p k θ) ≤ p.δ ∧ size (whirl' p k θ) ≤ p.δ := by
  have h2 := Real.sin_sq_add_cos_sq k
  have one : ∀ r : ℝ, size ![-r * Real.sin k, r * Real.cos k, 0] = |r| := fun r => by
    rw [size_vec, ← Real.sqrt_sq_eq_abs]; congr 1; linear_combination r ^ 2 * h2
  have hδ := hp.δ_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [speed, one, abs_of_nonneg (hops_nonneg hp θ).2, outer]; nlinarith [Real.neg_one_le_cos θ, hp.δ_le]
  · rw [whirl, one, abs_mul, abs_of_pos hδ]; nlinarith [Real.abs_sin_le_one θ]
  · rw [whirl', one, abs_mul, abs_of_pos hδ]; nlinarith [Real.abs_cos_le_one θ]

/-- `d` is off its tangent in `θ` by `G(θ - c)²/2` at most. -/
lemma field_tangent (k θ c : ℝ) : size (field p k θ - field p k c - (θ - c) • swing p k c) ≤ G p * ((θ - c) ^ 2 / 2) := by
  have h1 := cos_tangent θ c
  have h2 := sin_tangent θ c
  have e : field p k θ - field p k c - (θ - c) • swing p k c = ![p.δ * (Real.cos θ - Real.cos c - (θ - c) * -Real.sin c) * (1 - Real.cos k),
      -(p.δ * (Real.cos θ - Real.cos c - (θ - c) * -Real.sin c)) * Real.sin k, p.Δ * (Real.sin θ - Real.sin c - (θ - c) * Real.cos c)] := by
    funext i; induction i using each <;> simp [swing, inner, outer, tilt] <;> ring
  rw [e, size_vec, G]
  generalize Real.cos θ - Real.cos c - (θ - c) * -Real.sin c = x at *
  generalize Real.sin θ - Real.sin c - (θ - c) * Real.cos c = y at *
  have hq : 0 ≤ (θ - c) ^ 2 / 2 := by positivity
  generalize (θ - c) ^ 2 / 2 = r at *
  rw [← Real.sqrt_sq hq, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hx : x ^ 2 ≤ r ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hy : y ^ 2 ≤ r ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h4 : (p.δ * x * (1 - Real.cos k)) ^ 2 + (-(p.δ * x) * Real.sin k) ^ 2 = p.δ ^ 2 * (x ^ 2 * (2 - 2 * Real.cos k)) := by
    linear_combination (p.δ * x) ^ 2 * Real.sin_sq_add_cos_sq k
  have h5 : x ^ 2 * (2 - 2 * Real.cos k) ≤ r ^ 2 * 4 := mul_le_mul hx (by linarith [Real.neg_one_le_cos k]) (by linarith [Real.cos_le_one k]) (sq_nonneg _)
  have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg p.δ)
  have h7 := mul_le_mul_of_nonneg_left hy (sq_nonneg p.Δ)
  rw [h4]; linarith [mul_pow p.Δ y 2]

/-! ### One step for one momentum -/

lemma pull_size (d u : Fin 3 → ℝ) : size (pull d u) ≤ 2 * size d * size u := by
  have h : pull d u = (2 : ℝ) • cross d u := rfl
  rw [h, size_smul, abs_of_pos two_pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (cross_size d u) two_pos.le

lemma pull_sub (d e u : Fin 3 → ℝ) : pull (d - e) u = pull d u - pull e u := by
  funext i; induction i using each <;> simp [pull_apply] <;> ring

lemma pull_smul (r : ℝ) (d u : Fin 3 → ℝ) : pull (r • d) u = r • pull d u := by
  funext i; induction i using each <;> simp [pull_apply] <;> ring

variable (p) in
/-- What a step adds to the error of a Bloch vector, over the third power of its length. -/
noncomputable def spinRate (ω : ℝ) : ℝ := D p * |ω| * G p + ω ^ 2 * G p / 4

lemma spinRate_nonneg (ω : ℝ) : 0 ≤ spinRate p ω := by
  have h1 : 0 ≤ D p := Real.sqrt_nonneg _
  have h2 : 0 ≤ G p := Real.sqrt_nonneg _
  rw [spinRate]; positivity

/-- One step of `step` for one momentum, from `u` at the time `a`: half a turn, and the whole one. -/
lemma one_step (hp : p.Good) {k ω a h : ℝ} (hh : 0 ≤ h) {s : ℝ → Fin 3 → ℝ} (hs : ∀ t, a ≤ t → t ≤ a + h → ∀ i,
    HasDerivAt (fun t => s t i) (pull (field p k (ω * t)) (s t) i) t)
    (bs : ∀ t, a ≤ t → t ≤ a + h → size (s t) ≤ 1) (u : Fin 3 → ℝ) :
    size (s (a + h) - rotate (rotate u (field p k (ω * (a + h / 2))) (h / 2)) (field p k (ω * (a + h / 2))) (h / 2)) ≤ size (s a - u) + h ^ 3 * spinRate p ω
    ∧ size (s (a + h / 2) - rotate u (field p k (ω * (a + h / 2))) (h / 2)) ≤ size (s a - u) + h ^ 3 * spinRate p ω / 2 + h ^ 2 * |ω| * G p / 4 := by
  have hD : 0 ≤ D p := Real.sqrt_nonneg _
  have hG : 0 ≤ G p := Real.sqrt_nonneg _
  set c := a + h / 2 with hc
  have lo : c - h / 2 = a := by rw [hc]; ring
  have hi : c + h / 2 = a + h := by rw [hc]; ring
  have key : ∀ t, c - h / 2 ≤ t → t ≤ c + h / 2 → _ := fun t h1 h2 => middle_frozen (A := fun t => pull (field p k (ω * t)))
      (D := pull (ω • swing p k (ω * c))) (c := c) (h := h) (b := 2 * D p)
    (d₁ := 2 * |ω| * G p) (d₂ := 2 * ω ^ 2 * G p) (S := 1) (by positivity) (by positivity) (by positivity) zero_le_one (fun u => pull_dot _ u)
    (fun t u => (pull_size _ u).trans (mul_le_mul_of_nonneg_right (by linarith [field_size hp k (ω * t)]) (size_nonneg _)))
    (fun u => (pull_size _ u).trans (mul_le_mul_of_nonneg_right (by
      rw [size_smul]; have := mul_le_mul_of_nonneg_left (swing_size (p := p) k (ω * c)) (abs_nonneg ω); linarith) (size_nonneg _)))
    (fun t u => by
      have e : pull (field p k (ω * t)) u - pull (field p k (ω * c)) u - (t - c) • pull (ω • swing p k (ω * c)) u
          = pull (field p k (ω * t) - field p k (ω * c) - (ω * t - ω * c) • swing p k (ω * c)) u := by
        rw [pull_sub, pull_sub, pull_smul, pull_smul, smul_smul]; congr 2; ring
      rw [e]
      refine (pull_size _ u).trans (mul_le_mul_of_nonneg_right ?_ (size_nonneg _))
      have := field_tangent (p := p) k (ω * t) (ω * c)
      calc 2 * _ ≤ 2 * (G p * ((ω * t - ω * c) ^ 2 / 2)) := by linarith
        _ = _ := by ring)
    (s := s) (u := fun t => rotate u (field p k (ω * c)) (t - a)) (fun t h1 h2 => hs t (by linarith) (by linarith)) (fun t h1 h2 => bs t (by linarith) (by linarith))
    (fun t _ _ i => by
      have := (rotate_moves u (field p k (ω * c)) (t - a) i).comp t ((hasDerivAt_id' t).sub_const a)
      rwa [mul_one] at this) h1 h2
  rw [lo, hi] at key
  simp only [sub_self, rotate_zero] at key
  constructor
  · have := key (a + h) (by linarith) le_rfl
    rw [add_sub_cancel_left] at this
    rw [rotate_add, add_halves]
    refine this.trans (le_of_eq ?_)
    rw [spinRate, hc]; ring
  · have := key c (by linarith) (by linarith)
    rw [show c - a = h / 2 by rw [hc]; ring, show c - c = 0 by ring] at this
    refine this.trans (le_of_eq ?_)
    rw [spinRate]; ring

variable (p) in
/-- The greatest bend of `s·∂H/∂k` in time. -/
noncomputable def flowBend (ω : ℝ) : ℝ := (4 * |ω| * G p + 8 * D p ^ 2) * p.J + 4 * D p * |ω| * p.δ + ω ^ 2 * p.δ

lemma flowBend_nonneg (hp : p.Good) (ω : ℝ) : 0 ≤ flowBend p ω := by
  have h1 : 0 ≤ D p := Real.sqrt_nonneg _
  have h2 : 0 ≤ G p := Real.sqrt_nonneg _
  have := hp.J_pos; have := hp.δ_pos
  rw [flowBend]; positivity

/-- The current of the middle of a step, times the step, against what flows in it. -/
lemma one_flow (hp : p.Good) {k ω a h : ℝ} (hh : 0 ≤ h) {s : ℝ → Fin 3 → ℝ} (hs : ∀ t, a ≤ t → t ≤ a + h → ∀ i,
    HasDerivAt (fun t => s t i) (pull (field p k (ω * t)) (s t) i) t)
    (bs : ∀ t, a ≤ t → t ≤ a + h → size (s t) ≤ 1) :
    |(∫ t in a..(a + h), s t ⬝ᵥ speed p k (ω * t)) - h * (s (a + h / 2) ⬝ᵥ speed p k (ω * (a + h / 2)))| ≤ flowBend p ω * h ^ 3 / 24 := by
  have hD : 0 ≤ D p := Real.sqrt_nonneg _
  have hG : 0 ≤ G p := Real.sqrt_nonneg _
  have hJ := hp.J_pos; have hδ := hp.δ_pos
  have inn : ∀ {f : ℝ → ℝ} {f' t : ℝ}, HasDerivAt f f' (ω * t) → HasDerivAt (fun t => f (ω * t)) (ω * f') t := fun {f f' t} hf => by
    have := hf.comp t ((hasDerivAt_id' t).const_mul ω)
    exact this.congr_deriv (by ring)
  let f' : ℝ → ℝ := fun t => pull (field p k (ω * t)) (s t) ⬝ᵥ speed p k (ω * t) + s t ⬝ᵥ (ω • whirl p k (ω * t))
  have d1 : ∀ t, a ≤ t → t ≤ a + h → HasDerivAt (fun t => s t ⬝ᵥ speed p k (ω * t)) (f' t) t := fun t h1 h2 =>
    dot_deriv (hs t h1 h2) fun i => inn (whirl_eq k (ω * t) i).1
  have dp : ∀ t, a ≤ t → t ≤ a + h → ∀ i, HasDerivAt (fun t => pull (field p k (ω * t)) (s t) i)
      ((pull (ω • swing p k (ω * t)) (s t) + pull (field p k (ω * t)) (pull (field p k (ω * t)) (s t))) i) t :=
    fun t h1 h2 i => by
      have a0 := fun j => inn (swing_eq (p := p) k (ω * t) j)
      have b0 := hs t h1 h2
      simp only [Pi.add_apply, pull_apply] at b0 ⊢
      induction i using each
      · refine ((((a0 1).fun_mul (b0 2)).fun_sub ((a0 2).fun_mul (b0 1))).const_mul 2).congr_deriv ?_
        simp only [cross_0, cross_1, cross_2, Pi.smul_apply, smul_eq_mul, pull_apply]; ring
      · refine ((((a0 2).fun_mul (b0 0)).fun_sub ((a0 0).fun_mul (b0 2))).const_mul 2).congr_deriv ?_
        simp only [cross_0, cross_1, cross_2, Pi.smul_apply, smul_eq_mul, pull_apply]; ring
      · refine ((((a0 0).fun_mul (b0 1)).fun_sub ((a0 1).fun_mul (b0 0))).const_mul 2).congr_deriv ?_
        simp only [cross_0, cross_1, cross_2, Pi.smul_apply, smul_eq_mul, pull_apply]; ring
  let f'' : ℝ → ℝ := fun t => ((pull (ω • swing p k (ω * t)) (s t) + pull (field p k (ω * t)) (pull (field p k (ω * t)) (s t))) ⬝ᵥ speed p k (ω * t)
    + pull (field p k (ω * t)) (s t) ⬝ᵥ (ω • whirl p k (ω * t))) + (pull (field p k (ω * t)) (s t) ⬝ᵥ (ω • whirl p k (ω * t)) + s t ⬝ᵥ (ω • ω • whirl' p k (ω * t)))
  have d2 : ∀ t, a ≤ t → t ≤ a + h → HasDerivAt f' (f'' t) t := fun t h1 h2 =>
    (dot_deriv (dp t h1 h2) fun i => inn (whirl_eq k (ω * t) i).1).fun_add
      (dot_deriv (v := fun t => ω • whirl p k (ω * t)) (v' := ω • ω • whirl' p k (ω * t)) (hs t h1 h2) fun i => (inn (whirl_eq k (ω * t) i).2).const_mul ω)
  have b2 : ∀ t, a ≤ t → t ≤ a + h → |f'' t| ≤ flowBend p ω := fun t h1 h2 => by
    have s0 := bs t h1 h2
    have s0' := size_nonneg (s t)
    obtain ⟨w0, w1, w2⟩ := speed_size hp k (ω * t)
    have fs := field_size hp k (ω * t)
    have p1 : size (pull (field p k (ω * t)) (s t)) ≤ 2 * D p := (pull_size _ _).trans (by
      calc 2 * size (field p k (ω * t)) * size (s t) ≤ 2 * D p * 1 := mul_le_mul (by linarith) s0 s0' (by positivity)
        _ = _ := mul_one _)
    have p2 : size (pull (field p k (ω * t)) (pull (field p k (ω * t)) (s t))) ≤ 4 * D p ^ 2 := (pull_size _ _).trans (by
      calc 2 * size (field p k (ω * t)) * size (pull (field p k (ω * t)) (s t)) ≤ 2 * D p * (2 * D p) := mul_le_mul (by linarith) p1 (size_nonneg _) (by positivity)
        _ = _ := by ring)
    have p3 : size (pull (ω • swing p k (ω * t)) (s t)) ≤ 2 * |ω| * G p := (pull_size _ _).trans (by
      rw [size_smul]
      calc 2 * (|ω| * size (swing p k (ω * t))) * size (s t) ≤ 2 * (|ω| * G p) * 1 :=
            mul_le_mul (by have := mul_le_mul_of_nonneg_left (swing_size (p := p) k (ω * t)) (abs_nonneg ω); linarith) s0 s0' (by positivity)
        _ = _ := by ring)
    have p4 : size (ω • whirl p k (ω * t)) ≤ |ω| * p.δ := by rw [size_smul]; exact mul_le_mul_of_nonneg_left w1 (abs_nonneg _)
    have p5 : size (ω • ω • whirl' p k (ω * t)) ≤ ω ^ 2 * p.δ := by
      rw [smul_smul, size_smul, abs_mul_self, ← sq]; exact mul_le_mul_of_nonneg_left w2 (sq_nonneg _)
    have q1 := (abs_dot_le (pull (ω • swing p k (ω * t)) (s t) + pull (field p k (ω * t)) (pull (field p k (ω * t)) (s t))) (speed p k (ω * t))).trans
      (mul_le_mul ((size_add _ _).trans (add_le_add p3 p2)) w0 (size_nonneg _) (by positivity))
    have q2 := (abs_dot_le (pull (field p k (ω * t)) (s t)) (ω • whirl p k (ω * t))).trans (mul_le_mul p1 p4 (size_nonneg _) (by positivity))
    have q3 := (abs_dot_le (s t) (ω • ω • whirl' p k (ω * t))).trans (mul_le_mul s0 p5 (size_nonneg _) zero_le_one)
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
    rw [flowBend]; linarith
  have L0 := flowBend_nonneg hp ω
  have lip : ∀ t, a ≤ t → t ≤ a + h → |f' t - f' (a + h / 2)| ≤ flowBend p ω * |t - (a + h / 2)| := fun t h1 h2 =>
    (convex_Icc a (a + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (f' := f'')
        (fun x (hx : x ∈ Set.Icc a (a + h)) => (d2 x hx.1 hx.2).hasDerivWithinAt)
      (fun x (hx : x ∈ Set.Icc a (a + h)) => b2 x hx.1 hx.2)
      ⟨by linarith, by linarith⟩ ⟨h1, h2⟩
  have near := fun t (ht : t ∈ Set.Icc a (a + h)) => near_tangent (f := fun t => s t ⬝ᵥ speed p k (ω * t)) d1 lip (by linarith) (by linarith) ht.1 ht.2
  set c := a + h / 2 with hc
  set f : ℝ → ℝ := fun t => s t ⬝ᵥ speed p k (ω * t) with hf
  have cf : ContinuousOn f (Set.uIcc a (a + h)) := by
    rw [Set.uIcc_of_le (by linarith)]; exact fun t ht => (d1 t ht.1 ht.2).continuousAt.continuousWithinAt
  have i1 : IntervalIntegrable f MeasureTheory.volume a (a + h) := cf.intervalIntegrable
  have i2 : IntervalIntegrable (fun t => f c + (t - c) * f' c) MeasureTheory.volume a (a + h) :=
      (by fun_prop : Continuous fun t => f c + (t - c) * f' c).intervalIntegrable _ _
  have e1 : ∫ t in a..(a + h), (f c + (t - c) * f' c) = h * f c := by
    have : ∀ t ∈ Set.uIcc a (a + h), HasDerivAt (fun t => f c * t + (t - c) ^ 2 / 2 * f' c) (f c + (t - c) * f' c) t := fun t _ => by
      have h1 := (hasDerivAt_id' t).const_mul (f c)
      have h2 := ((((hasDerivAt_id' t).sub_const c).pow 2).div_const 2).mul_const (f' c)
      refine (h1.fun_add h2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this i2, hc]; ring
  have e2 : ∫ t in a..(a + h), flowBend p ω * (t - c) ^ 2 / 2 = flowBend p ω * h ^ 3 / 24 := by
    have : ∀ t ∈ Set.uIcc a (a + h), HasDerivAt (fun t => flowBend p ω * (t - c) ^ 3 / 6) (flowBend p ω * (t - c) ^ 2 / 2) t := fun t _ => by
      have h2 := (((hasDerivAt_id' t).sub_const c).pow 3).const_mul (flowBend p ω) |>.div_const 6
      refine h2.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, mul_one]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this ((by fun_prop : Continuous fun t => flowBend p ω * (t - c) ^ 2 / 2).intervalIntegrable _ _), hc]; ring
  rw [← e1, ← intervalIntegral.integral_sub i1 i2, ← e2, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (Filter.Eventually.of_forall fun t ht => ?_)
    ((by fun_prop : Continuous fun t => flowBend p ω * (t - c) ^ 2 / 2).intervalIntegrable _ _)
  rw [Real.norm_eq_abs, ← sub_sub]
  exact near t ⟨ht.1.le, ht.2⟩

/-! ### The loop -/

/-- `ks`: the momenta of the band, evenly spaced from `-π`. -/
noncomputable def momentum (nk : ℕ) (j : Fin nk) : ℝ := -Real.pi + 2 * Real.pi * (j : ℕ) / nk

variable (p) in
/-- `step(h)` from the time `t`, for all momenta: the spins and `q`. `ω` is `direction · 2π/duration`, so `theta(t) = ωt`. -/
noncomputable def stepped (ω : ℝ) {nk : ℕ} (t h : ℝ) (S : (Fin nk → Fin 3 → ℝ) × ℝ) : (Fin nk → Fin 3 → ℝ) × ℝ :=
  (fun j => rotate (rotate (S.1 j) (field p (momentum nk j) (ω * (t + h / 2))) (h / 2)) (field p (momentum nk j) (ω * (t + h / 2))) (h / 2),
    S.2 + h * (∑ j, rotate (S.1 j) (field p (momentum nk j) (ω * (t + h / 2))) (h / 2) ⬝ᵥ speed p (momentum nk j) (ω * (t + h / 2))) / nk)

/-- `t` after `N` steps of the lengths `hs`. -/
def time (hs : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | N + 1 => time hs N + hs N

variable (p) in
/-- The pump after `N` steps of the lengths `hs`, from the lower level. -/
noncomputable def ran (ω : ℝ) (nk : ℕ) (hs : ℕ → ℝ) : ℕ → (Fin nk → Fin 3 → ℝ) × ℝ
  | 0 => (fun j => lowest (field p (momentum nk j) 0), 0)
  | N + 1 => stepped p ω (time hs N) (hs N) (ran ω nk hs N)

variable (p) in
/-- The motion itself for the momentum `k`: it starts in the lower level and obeys `s' = 2 d(k, ωt) × s` up to the time `T`. -/
structure Motion (ω k T : ℝ) (s : ℝ → Fin 3 → ℝ) : Prop where
  start : s 0 = lowest (field p k 0)
  moves : ∀ t, 0 ≤ t → t ≤ T → ∀ i, HasDerivAt (fun t => s t i) (pull (field p k (ω * t)) (s t) i) t

lemma lowest_size (d : Fin 3 → ℝ) : size (lowest d) ≤ 1 := by
  rw [lowest, size_smul, abs_div, abs_neg, abs_one, abs_of_nonneg (size_nonneg d), one_div]
  rcases eq_or_ne (size d) 0 with h | h
  · rw [h, mul_zero]; exact zero_le_one
  · rw [inv_mul_cancel₀ h]

lemma Motion.size_le {ω k T : ℝ} {s : ℝ → Fin 3 → ℝ} (h : Motion p ω k T s) {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ T) : size (s t) ≤ 1 := by
  have := carried (y := s) (z := fun t => pull (field p k (ω * t)) (s t)) (F := 0) le_rfl h1 (fun r r1 r2 => h.moves r r1 (r2.trans h2)) fun r _ _ => by
    rw [zero_mul]; exact pull_dot _ _
  rw [h.start, zero_mul, add_zero] at this
  exact this.trans (lowest_size _)

/-- **`normError` holds only rounding**: every Bloch vector keeps its length through every step. It is 1 where the first `d` is not 0. -/
theorem run_length (ω : ℝ) (nk : ℕ) (hs : ℕ → ℝ) (N : ℕ) (j : Fin nk) (h0 : 1e-12 < size (field p (momentum nk j) 0)) : size ((ran p ω nk hs N).1 j) = 1 := by
  induction N with
  | zero => exact (start_lower h0 0).1
  | succ N ih => rw [ran, stepped, rotate_size, rotate_size, ih]

lemma time_nonneg {hs : ℕ → ℝ} (h0 : ∀ i, 0 ≤ hs i) (N : ℕ) : 0 ≤ time hs N := by
  induction N with
  | zero => exact le_rfl
  | succ N ih => exact add_nonneg ih (h0 N)

/-- **The Bloch vectors after any number of steps**, none longer than `h`: off by `h² T (D|ω|G + ω²G/4)` at most, at the time `T` that has gone by. -/
theorem spin_step (hp : p.Good) {ω h : ℝ} {nk : ℕ} {hs : ℕ → ℝ} (h0 : ∀ i, 0 ≤ hs i) (h1 : ∀ i, hs i ≤ h) (N : ℕ) (j : Fin nk) {s : ℝ → Fin 3 → ℝ}
    (hm : Motion p ω (momentum nk j) (time hs N) s) : size (s (time hs N) - (ran p ω nk hs N).1 j) ≤ h ^ 2 * time hs N * spinRate p ω := by
  induction N with
  | zero => rw [time, ran, hm.start, sub_self, size_zero, mul_zero, zero_mul]
  | succ N ih =>
    have t0 := time_nonneg h0 N
    have hN := h0 N
    have hle : time hs N ≤ time hs (N + 1) := le_add_of_nonneg_right hN
    have ih := ih ⟨hm.start, fun t a b => hm.moves t a (b.trans hle)⟩
    have := (one_step hp (a := time hs N) hN (fun t a b => hm.moves t (t0.trans a) b) (fun t a b => hm.size_le (t0.trans a) b) ((ran p ω nk hs N).1 j)).1
    refine this.trans ((add_le_add_left ih _).trans ?_)
    have e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN (h1 N) 2) hN) (spinRate_nonneg (p := p) ω)
    rw [time]
    calc _ = h ^ 2 * time hs N * spinRate p ω + hs N ^ 2 * hs N * spinRate p ω := by ring
      _ ≤ h ^ 2 * time hs N * spinRate p ω + h ^ 2 * hs N * spinRate p ω := by linarith
      _ = _ := by ring

variable (p) in
/-- The constant of `charge_step`. -/
noncomputable def chargeRate (ω T : ℝ) : ℝ := 2 * p.J * (T * spinRate p ω + |ω| * G p / 4) + flowBend p ω / 24

/-- **What is carried, after any number of steps**, none longer than `h`: `q` is the mean over the momenta of `∫ s·∂H/∂k dt` along the motion itself, but for
`h² T` times `chargeRate`. -/
theorem charge_step (hp : p.Good) {ω h : ℝ} {nk : ℕ} {hs : ℕ → ℝ} (h0 : ∀ i, 0 ≤ hs i) (h1 : ∀ i, hs i ≤ h) (N : ℕ) {s : Fin nk → ℝ → Fin 3 → ℝ}
    (hm : ∀ j, Motion p ω (momentum nk j) (time hs N) (s j)) :
    |(ran p ω nk hs N).2 - (∑ j, ∫ t in (0 : ℝ)..time hs N, s j t ⬝ᵥ speed p (momentum nk j) (ω * t)) / nk| ≤ h ^ 2 * time hs N * chargeRate p ω (time hs N) := by
  have hJ := hp.J_pos
  have hG : 0 ≤ G p := Real.sqrt_nonneg _
  have hE := spinRate_nonneg (p := p) ω
  have hL := flowBend_nonneg hp ω
  suffices H : ∀ n ≤ N, |(ran p ω nk hs n).2 - (∑ j, ∫ t in (0 : ℝ)..time hs n, s j t ⬝ᵥ speed p (momentum nk j) (ω * t)) / nk| ≤ h ^ 2 * time hs n * chargeRate p ω (time hs N) from H N le_rfl
  have mono : ∀ n ≤ N, time hs n ≤ time hs N := fun n hn => by
    induction N, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact (ih fun j => ⟨(hm j).start, fun t a b => (hm j).moves t a (b.trans (le_add_of_nonneg_right (h0 m)))⟩).trans (le_add_of_nonneg_right (h0 m))
  intro n hn
  induction n with
  | zero => simp [ran, time]
  | succ n ih =>
    have ih := ih (by omega)
    have t0 := time_nonneg h0 n
    have hN := h0 n
    have tn := mono (n + 1) hn
    have tn' : time hs n + hs n ≤ time hs N := tn
    have one : ∀ j, |hs n * (rotate ((ran p ω nk hs n).1 j) (field p (momentum nk j) (ω * (time hs n + hs n / 2))) (hs n / 2) ⬝ᵥ speed p (momentum nk j)
        (ω * (time hs n + hs n / 2)))
        - ∫ t in time hs n..(time hs n + hs n), s j t ⬝ᵥ speed p (momentum nk j) (ω * t)| ≤ h ^ 2 * hs n * chargeRate p ω (time hs N) := fun j => by
      have mv := fun t (a : time hs n ≤ t) (b : t ≤ time hs n + hs n) => (hm j).moves t (t0.trans a) (b.trans tn')
      have sz := fun t (a : time hs n ≤ t) (b : t ≤ time hs n + hs n) => (hm j).size_le (t0.trans a) (b.trans tn')
      have a1 := one_flow hp hN mv sz
      have a2 := (one_step hp hN mv sz ((ran p ω nk hs n).1 j)).2
      have a3 := spin_step hp h0 h1 n j ⟨(hm j).start, fun t a b => (hm j).moves t a (b.trans (mono n (by omega)))⟩
      set r := rotate ((ran p ω nk hs n).1 j) (field p (momentum nk j) (ω * (time hs n + hs n / 2))) (hs n / 2)
      set w := speed p (momentum nk j) (ω * (time hs n + hs n / 2)) with hw
      have a4 : |r ⬝ᵥ w - s j (time hs n + hs n / 2) ⬝ᵥ w| ≤ size (s j (time hs n + hs n / 2) - r) * (2 * p.J) := by
        rw [← sub_dotProduct, ← neg_sub, neg_dotProduct, abs_neg]
        exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (speed_size hp _ _).1 (size_nonneg _))
      have g1 : hs n ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hN (h1 n) 2
      have g2 : size (s j (time hs n + hs n / 2) - r) ≤ h ^ 2 * (time hs N * spinRate p ω + |ω| * G p / 4) := by
        have q1 : hs n ^ 3 * spinRate p ω ≤ h ^ 2 * (hs n * spinRate p ω) := by
          have := mul_le_mul_of_nonneg_right g1 (mul_nonneg hN hE); linarith [this, (by ring : hs n ^ 2 * (hs n * spinRate p ω) = hs n ^ 3 * spinRate p ω)]
        have q2 : hs n ^ 2 * |ω| * G p / 4 ≤ h ^ 2 * (|ω| * G p / 4) := by
          have := mul_le_mul_of_nonneg_right g1 (by positivity : 0 ≤ |ω| * G p / 4); linarith
        have q3 : h ^ 2 * (time hs n * spinRate p ω + hs n * spinRate p ω) ≤ h ^ 2 * (time hs N * spinRate p ω) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _); rw [← add_mul]; exact mul_le_mul_of_nonneg_right tn' hE
        have q4 : 0 ≤ h ^ 2 * (hs n * spinRate p ω) := by positivity
        nlinarith
      have g3 : flowBend p ω * hs n ^ 3 / 24 ≤ h ^ 2 * hs n * (flowBend p ω / 24) := by
        have := mul_le_mul_of_nonneg_right g1 (by positivity : 0 ≤ hs n * (flowBend p ω / 24)); linarith
      calc _ = |hs n * (r ⬝ᵥ w - s j (time hs n + hs n / 2) ⬝ᵥ w) - ((∫ t in time hs n..(time hs n + hs n), s j t ⬝ᵥ speed p (momentum nk j) (ω * t)) - hs n
          * (s j (time hs n + hs n / 2) ⬝ᵥ w))| := by
            congr 1; ring
        _ ≤ hs n * (size (s j (time hs n + hs n / 2) - r) * (2 * p.J)) + flowBend p ω * hs n ^ 3 / 24 := by
            refine (abs_sub _ _).trans (add_le_add ?_ a1)
            rw [abs_mul, abs_of_nonneg hN]; exact mul_le_mul_of_nonneg_left a4 hN
        _ ≤ hs n * (h ^ 2 * (time hs N * spinRate p ω + |ω| * G p / 4) * (2 * p.J)) + h ^ 2 * hs n * (flowBend p ω / 24) := by gcongr
        _ = _ := by rw [chargeRate]; ring
    have cut : ∀ j, ∫ t in (0 : ℝ)..time hs (n + 1), s j t ⬝ᵥ speed p (momentum nk j) (ω * t)
        = (∫ t in (0 : ℝ)..time hs n, s j t ⬝ᵥ speed p (momentum nk j) (ω * t)) + ∫ t in time hs n..(time hs n + hs n),
            s j t ⬝ᵥ speed p (momentum nk j) (ω * t) := fun j => by
      have co : ∀ a b, 0 ≤ a → a ≤ b → b ≤ time hs N → IntervalIntegrable (fun t => s j t ⬝ᵥ speed p (momentum nk j) (ω * t)) MeasureTheory.volume a b :=
          fun a b ha hab hb => by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le hab]
        intro t ht
        have h2 : ∀ i, HasDerivAt (fun t => speed p (momentum nk j) (ω * t) i) _ t :=
            fun i => (whirl_eq (momentum nk j) (ω * t) i).1.comp t ((hasDerivAt_id' t).const_mul ω)
        exact (dot_deriv ((hm j).moves t (ha.trans ht.1) (ht.2.trans hb)) h2).continuousAt.continuousWithinAt
      exact (intervalIntegral.integral_add_adjacent_intervals (co _ _ le_rfl t0 (by linarith)) (co _ _ t0 (by linarith) tn')).symm
    rw [ran, stepped]
    simp only [cut, sum_add_distrib]
    have all : |(∑ j, (hs n * (rotate ((ran p ω nk hs n).1 j) (field p (momentum nk j) (ω * (time hs n + hs n / 2))) (hs n / 2) ⬝ᵥ speed p (momentum nk j)
        (ω * (time hs n + hs n / 2)))
        - ∫ t in time hs n..(time hs n + hs n), s j t ⬝ᵥ speed p (momentum nk j) (ω * t))) / nk| ≤ h ^ 2 * hs n * chargeRate p ω (time hs N) := by
      have c0 : 0 ≤ h ^ 2 * hs n * chargeRate p ω (time hs N) := by
        have := time_nonneg h0 N
        rw [chargeRate]; positivity
      rw [abs_div, Nat.abs_cast]
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) c0 ((abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => one j).trans (le_of_eq ?_)))
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    rw [sum_sub_distrib, ← mul_sum] at all
    refine (le_of_eq ?_).trans ((abs_add_le _ _).trans ((add_le_add ih all).trans (le_of_eq ?_)))
    · congr 1; ring
    · rw [time]; ring

end QMKitChecks.RiceMele
