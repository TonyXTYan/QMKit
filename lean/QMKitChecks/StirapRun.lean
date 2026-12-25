/-
`evolve` of `js/stirap.js`: the two pulses, how good the integration is, what is lost, and how well slow pulses keep to the dark state.
-/
import QMKitChecks.Stirap
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A run of the courier

`T` is the duration, `Ω` the greatest coupling, `d` the delay and `w` the width of the pulses as shares of `T`. A run starts in `|1⟩`.

* `books_close` : along the motion, what is left and `Γ` times the time spent in the middle state add up to 1. So `normError` holds only what the steps get
  wrong.
* `evolve_error` : the amplitudes of the code are off by the fourth power of the step at most.
* `stays_dark` : with both pulses stretched over the time `T`, the state stays with the dark state but for what it was off at the start and `K/T`.
* `delivery` : so for `δ = 0` and Stokes first, with `q = e^{-d/2w²}`: the amplitude of the middle state is never more than `q + K/T`, and that of the target
  is at least
  `1/√(1 + q²) - q - K/T` at the end.

`C` and `K` are not worked out: these are statements about how the errors fall, and a run of one length need not be near its limit. Nothing is claimed for the
pump first, nor off two-photon
resonance, where there is no dark state.
-/

namespace QMKitChecks.Stirap

open Finset Matrix Adiabatic Kutta
open scoped ContDiff

/-! ### The pulses -/

/-- `pulse` of the code, the pump: `x` is `t/duration - 0.5`. -/
noncomputable def pump (Ω d w x : ℝ) : ℝ := Ω * Real.exp (-0.5 * ((x - d / 2) / w) ^ 2)
/-- And the Stokes pulse, which comes first for a positive delay `d`. -/
noncomputable def stokes (Ω d w x : ℝ) : ℝ := Ω * Real.exp (-0.5 * ((x + d / 2) / w) ^ 2)

/-- The equation of motion at the time `t` of a run that takes `T`. -/
noncomputable def course (T Ω d w Δ δ Γ t : ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] Fin 6 → ℝ := drive (pump Ω d w (t / T - 0.5)) (stokes Ω d w (t / T - 0.5)) Δ δ Γ

/-- `y` at the start: all in `|1⟩`. -/
def begin_ : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 0]

/-- `y` of `evolve` after `i` of `N` steps. The code takes the pulses at `(i - 1)h`, `(i - 1)h + h/2` and `ih`, with `h = T/N`. -/
noncomputable def evolved (T Ω d w Δ δ Γ : ℝ) (N i : ℕ) : Fin 6 → ℝ := kuttas (course T Ω d w Δ δ Γ) (T / N) begin_ i

lemma drive_parts (P S Δ δ Γ : ℝ) (v : Fin 6 → ℝ) : drive P S Δ δ Γ v = drive 0 0 Δ δ Γ v + P • drive 1 0 0 0 0 v + S • drive 0 1 0 0 0 v := by
  simp only [drive_apply]
  funext i
  induction i using each <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, slope_0, slope_1, slope_2, slope_3, slope_4, slope_5] <;> ring

/-- Every linear map has a bound. -/
lemma map_bound (L : (Fin 6 → ℝ) →ₗ[ℝ] Fin 6 → ℝ) : ∃ c, 0 ≤ c ∧ ∀ v, size (L v) ≤ c * size v := by
  have h : ∀ v, L v = ∑ i, v i • L (Pi.single i 1) := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_smul]; congr 1
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  refine ⟨∑ i, size (L (Pi.single i 1)), sum_nonneg fun _ _ => size_nonneg _, fun v => ?_⟩
  have many : ∀ (s : Finset (Fin 6)) (f : Fin 6 → Fin 6 → ℝ), size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size (f i) := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp [size_zero]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha]; exact (size_add _ _).trans (add_le_add_right ih _)
  rw [h v, sum_mul]
  refine (many _ _).trans (sum_le_sum fun i _ => ?_)
  rw [size_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (size_nonneg _)
  rw [size, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by rw [sq]; exact single_le_sum (f := fun i => v i * v i) (fun _ _ => mul_self_nonneg _) (mem_univ i))

/-- The size of `drive` in terms of its numbers. -/
lemma drive_bound (Δ δ Γ : ℝ) : ∃ c, 0 ≤ c ∧ (∀ P S v, size (drive P S Δ δ Γ v) ≤ c * (1 + |P| + |S|) * size v) ∧ ∀ P S v, size (drive P S 0 0 0 v) ≤ c
    * (|P| + |S|) * size v := by
  obtain ⟨c0, h0, H0⟩ := map_bound (drive 0 0 Δ δ Γ)
  obtain ⟨c1, h1, H1⟩ := map_bound (drive 1 0 0 0 0)
  obtain ⟨c2, h2, H2⟩ := map_bound (drive 0 1 0 0 0)
  refine ⟨c0 + c1 + c2, by positivity, fun P S v => ?_, fun P S v => ?_⟩
  · rw [drive_parts]
    refine (size_add _ _).trans ((add_le_add_left (size_add _ _) _).trans ?_)
    rw [size_smul, size_smul]
    have s := size_nonneg v
    have a1 := mul_le_mul_of_nonneg_left (H1 v) (abs_nonneg P)
    have a2 := mul_le_mul_of_nonneg_left (H2 v) (abs_nonneg S)
    have a0 := H0 v
    have b1 : 0 ≤ (c1 + c2) * size v := by positivity
    have b2 : 0 ≤ (c0 + c2) * |P| * size v := by positivity
    have b3 : 0 ≤ (c0 + c1) * |S| * size v := by positivity
    linarith
  · rw [drive_parts]
    have z : drive 0 0 0 0 0 v = 0 := by rw [drive_apply]; funext i; induction i using each <;> simp only [slope_0, slope_1, slope_2, slope_3, slope_4,
        slope_5, Pi.zero_apply] <;> ring
    rw [z, zero_add]
    refine (size_add _ _).trans ?_
    rw [size_smul, size_smul]
    have s := size_nonneg v
    have a1 := mul_le_mul_of_nonneg_left (H1 v) (abs_nonneg P)
    have a2 := mul_le_mul_of_nonneg_left (H2 v) (abs_nonneg S)
    have b2 : 0 ≤ (c0 + c2) * |P| * size v := by positivity
    have b3 : 0 ≤ (c0 + c1) * |S| * size v := by positivity
    linarith

/-! ### A smooth function near every point -/

lemma smooth_slope {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) ∧ ∀ τ, HasDerivAt f (deriv f τ) τ :=
  ⟨(contDiff_infty_iff_deriv.1 h).2, fun τ => ((contDiff_infty_iff_deriv.1 h).1 τ).hasDerivAt⟩

lemma bound_on {f : ℝ → ℝ} (h : Continuous f) (a b : ℝ) : ∃ K, 0 ≤ K ∧ ∀ t, a ≤ t → t ≤ b → |f t| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨max K 0, le_max_right _ _, fun t h1 h2 => (hK t ⟨h1, h2⟩).trans (le_max_left _ _)⟩

lemma rise {u u' : ℝ → ℝ} {M : ℝ} {n : ℕ} (hM : 0 ≤ M) (h0 : u 0 = 0) (hu : ∀ s, 0 ≤ s → s ≤ 1 → HasDerivAt u (u' s) s)
    (hb : ∀ s, 0 ≤ s → s ≤ 1 → |u' s| ≤ M * s ^ n)
    {s : ℝ} (h1 : 0 ≤ s) (h2 : s ≤ 1) : |u s| ≤ M * s ^ (n + 1) := by
  have := (convex_Icc 0 s).norm_image_sub_le_of_norm_hasDerivWithin_le (f := u) (f' := u') (C := M * s ^ n)
      (fun x (hx : x ∈ Set.Icc 0 s) => (hu x hx.1 (hx.2.trans h2)).hasDerivWithinAt)
    (fun x (hx : x ∈ Set.Icc 0 s) => (hb x hx.1 (hx.2.trans h2)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 n) hM)) ⟨le_rfl, h1⟩ ⟨h1, le_rfl⟩
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1] at this
  exact this.trans (le_of_eq (by ring))

/-- Its polynomial of the third degree, with one bound for all points up to `T`. -/
lemma taylor4 {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (T : ℝ) : ∃ B, 0 ≤ B ∧ ∀ t, 0 ≤ t → t ≤ T →
    |f t| ≤ B ∧ |deriv f t| ≤ B ∧ |deriv (deriv f) t / 2| ≤ B ∧ |deriv (deriv (deriv f)) t / 6| ≤ B
    ∧ ∀ s, 0 ≤ s → s ≤ 1 → |f (t + s) - (f t + s * deriv f t + s ^ 2 * (deriv (deriv f) t / 2) + s ^ 3 * (deriv (deriv (deriv f)) t / 6))| ≤ B * s ^ 4 := by
  obtain ⟨c1, d1⟩ := smooth_slope h
  obtain ⟨c2, d2⟩ := smooth_slope c1
  obtain ⟨c3, d3⟩ := smooth_slope c2
  obtain ⟨c4, d4⟩ := smooth_slope c3
  obtain ⟨K0, k0, H0⟩ := bound_on h.continuous 0 T
  obtain ⟨K1, k1, H1⟩ := bound_on c1.continuous 0 T
  obtain ⟨K2, k2, H2⟩ := bound_on c2.continuous 0 T
  obtain ⟨K3, k3, H3⟩ := bound_on c3.continuous 0 T
  obtain ⟨K4, k4, H4⟩ := bound_on c4.continuous 0 (T + 1)
  refine ⟨K0 + K1 + K2 + K3 + K4, by positivity, fun t t0 t1 => ⟨(H0 t t0 t1).trans (by linarith), (H1 t t0 t1).trans (by linarith), ?_, ?_, fun s s0 s1 => ?_⟩⟩
  · rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; have := H2 t t0 t1; have := abs_nonneg (deriv (deriv f) t); linarith
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; have := H3 t t0 t1; have := abs_nonneg (deriv (deriv (deriv f)) t); linarith
  · have sh : ∀ {g g' : ℝ → ℝ}, (∀ x, HasDerivAt g (g' x) x) → ∀ s, HasDerivAt (fun s => g (t + s)) (g' (t + s)) s := fun {g g'} hg s => by
      have := (hg (t + s)).comp s ((hasDerivAt_id' s).const_add t)
      rwa [mul_one] at this
    have r3 : ∀ s, 0 ≤ s → s ≤ 1 → |deriv (deriv (deriv f)) (t + s) - deriv (deriv (deriv f)) t| ≤ K4 * s ^ 1 := fun s s0 s1 =>
      rise (n := 0) k4 (by simp) (fun s _ _ => (sh d4 s).sub_const _) (fun s a b => by rw [pow_zero, mul_one]; exact H4 _ (by linarith) (by linarith)) s0 s1
    have r2 : ∀ s, 0 ≤ s → s ≤ 1 → |deriv (deriv f) (t + s) - deriv (deriv f) t - s * deriv (deriv (deriv f)) t| ≤ K4 * s ^ 2 := fun s s0 s1 =>
      rise (n := 1) k4 (by simp) (fun s _ _ => (((sh d3 s).sub_const _).fun_sub ((hasDerivAt_id' s).mul_const _)).congr_deriv (by ring)) r3 s0 s1
    have r1 : ∀ s, 0 ≤ s → s ≤ 1 → |deriv f (t + s) - deriv f t - s * deriv (deriv f) t - s ^ 2 / 2 * deriv (deriv (deriv f)) t| ≤ K4 * s ^ 3 := fun s s0 s1 =>
      rise (n := 2) k4 (by simp) (fun s _ _ => ((((sh d2 s).sub_const _).fun_sub ((hasDerivAt_id' s).mul_const _)).fun_sub
          (((hasDerivAt_pow 2 s).div_const 2).mul_const _)).congr_deriv (by push_cast; ring))
        r2 s0 s1
    have r0 := rise (u := fun s => f (t + s) - f t - s * deriv f t - s ^ 2 / 2 * deriv (deriv f) t - s ^ 3 / 6 * deriv (deriv (deriv f)) t) (n := 3) k4 (by simp)
      (fun s _ _ => (((((sh d1 s).sub_const _).fun_sub ((hasDerivAt_id' s).mul_const _)).fun_sub (((hasDerivAt_pow 2 s).div_const 2).mul_const _)).fun_sub
        (((hasDerivAt_pow 3 s).div_const 6).mul_const _)).congr_deriv (by push_cast; ring)) r1 s0 s1
    refine (le_of_eq (congrArg _ (by ring))).trans (r0.trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma pump_smooth (T Ω d w : ℝ) : ContDiff ℝ ∞ (fun t => pump Ω d w (t / T - 0.5)) ∧ ContDiff ℝ ∞ fun t => stokes Ω d w (t / T - 0.5) := by
  constructor <;> simp only [pump, stokes] <;> fun_prop

lemma pump_le (Ω d w x : ℝ) : |pump Ω d w x| ≤ |Ω| ∧ |stokes Ω d w x| ≤ |Ω| := by
  have h : ∀ y : ℝ, |Ω * Real.exp (-0.5 * y ^ 2)| ≤ |Ω| := fun y => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg y]))
  exact ⟨h _, h _⟩

/-- **The equation of motion is smooth enough** for the method of Runge and Kutta. -/
lemma course_smooth (T Ω d w Δ δ Γ : ℝ) : ∃ B a₀ a₁ a₂ a₃, Smooth4 (course T Ω d w Δ δ Γ) T B a₀ a₁ a₂ a₃ := by
  obtain ⟨sP, sS⟩ := pump_smooth T Ω d w
  obtain ⟨c, hc, H, H'⟩ := drive_bound Δ δ Γ
  obtain ⟨b, hb, P⟩ := taylor4 sP T
  obtain ⟨e, he, S⟩ := taylor4 sS T
  set f := fun t => pump Ω d w (t / T - 0.5) with hf
  set g := fun t => stokes Ω d w (t / T - 0.5) with hg
  have big : ∀ {x y : ℝ}, |x| ≤ b → |y| ≤ e → ∀ v, size (drive x y 0 0 0 v) ≤ c * (1 + 2 * |Ω| + b + e) * size v := fun hx hy v => by
    refine (H' _ _ v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (size_nonneg _))
    have := abs_nonneg Ω; linarith
  refine ⟨c * (1 + 2 * |Ω| + b + e), course T Ω d w Δ δ Γ, fun t => drive (deriv f t) (deriv g t) 0 0 0,
      fun t => drive (deriv (deriv f) t / 2) (deriv (deriv g) t / 2) 0 0 0,
    fun t => drive (deriv (deriv (deriv f)) t / 6) (deriv (deriv (deriv g)) t / 6) 0 0 0, by positivity, ?_, ?_, fun t t0 t1 => big (P t t0 t1).2.1 (S t t0 t1).2.1,
    fun t t0 t1 => big (P t t0 t1).2.2.1 (S t t0 t1).2.2.1, fun t t0 t1 => big (P t t0 t1).2.2.2.1 (S t t0 t1).2.2.2.1, fun t t0 t1 h h0 h1 u => ?_⟩
  · intro t u
    refine (H _ _ u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (size_nonneg _))
    have := pump_le Ω d w (t / T - 0.5); linarith [this.1, this.2]
  · intro t _ _ u
    refine (H _ _ u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc) (size_nonneg _))
    have := pump_le Ω d w (t / T - 0.5); linarith [this.1, this.2]
  · have shape : course T Ω d w Δ δ Γ (t + h) u - (course T Ω d w Δ δ Γ t u + h • drive (deriv f t) (deriv g t) 0 0 0 u + h ^ 2 • drive (deriv (deriv f) t / 2)
        (deriv (deriv g) t / 2) 0 0 0 u
        + h ^ 3 • drive (deriv (deriv (deriv f)) t / 6) (deriv (deriv (deriv g)) t / 6) 0 0 0 u)
        = drive (f (t + h) - (f t + h * deriv f t + h ^ 2 * (deriv (deriv f) t / 2) + h ^ 3 * (deriv (deriv (deriv f)) t / 6)))
          (g (t + h) - (g t + h * deriv g t + h ^ 2 * (deriv (deriv g) t / 2) + h ^ 3 * (deriv (deriv (deriv g)) t / 6))) 0 0 0 u := by
      have c0 : ∀ t, course T Ω d w Δ δ Γ t = drive (f t) (g t) Δ δ Γ := fun t => rfl
      rw [c0, c0]
      simp only [drive_apply]
      funext i
      induction i using each <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, slope_0, slope_1, slope_2, slope_3, slope_4, slope_5] <;> ring
    rw [shape]
    refine (H' _ _ u).trans (mul_le_mul_of_nonneg_right ?_ (size_nonneg _))
    have p1 := (P t t0 t1).2.2.2.2 h h0 h1
    have p2 := (S t t0 t1).2.2.2.2 h h0 h1
    calc _ ≤ c * (b * h ^ 4 + e * h ^ 4) := mul_le_mul_of_nonneg_left (add_le_add p1 p2) hc
      _ = c * (b + e) * h ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by have := abs_nonneg Ω; linarith) hc) (by positivity)

/-! ### The motion itself -/

/-- The motion of a run that takes the time `T`: it starts in `|1⟩` and obeys `i dψ/dt = Hψ` all the way. -/
structure Run (T Ω d w Δ δ Γ : ℝ) (ψ : ℝ → Fin 6 → ℝ) : Prop where
  start : ψ 0 = begin_
  moves : ∀ t, 0 ≤ t → t ≤ T → ∀ i, HasDerivAt (fun t => ψ t i) (course T Ω d w Δ δ Γ t (ψ t) i) t

variable {T Ω d w Δ δ Γ : ℝ}

lemma course_dot (hΓ : 0 ≤ Γ) (t : ℝ) (u : Fin 6 → ℝ) : course T Ω d w Δ δ Γ t u ⬝ᵥ u ≤ 0 := by
  rw [course, drive_dot]
  have : 0 ≤ Γ / 2 * (u 2 ^ 2 + u 3 ^ 2) := by positivity
  linarith

/-- There is such a motion. -/
theorem run_exists (hT : 0 ≤ T) (hΓ : 0 ≤ Γ) : ∃ ψ, Run T Ω d w Δ δ Γ ψ := by
  obtain ⟨B, a₀, a₁, a₂, a₃, hA⟩ := course_smooth T Ω d w Δ δ Γ
  obtain ⟨sP, sS⟩ := pump_smooth T Ω d w
  obtain ⟨ψ, h0, h1⟩ := motion (A := course T Ω d w Δ δ Γ) hA.pos (course_dot hΓ) hA.size_le (fun u i => by
    have cP := sP.continuous; have cS := sS.continuous
    simp only [course, drive_apply]
    induction i using each <;> simp only [slope_0, slope_1, slope_2, slope_3, slope_4, slope_5] <;> fun_prop) begin_ hT
  exact ⟨ψ, h0, h1⟩

lemma begin_dot : begin_ ⬝ᵥ begin_ = 1 := by rw [dot6]; simp [begin_]

/-- **The books close**: what is left in the three states and `Γ` times the time spent in the middle one add up to 1, at every time. For `Γ = 0` the norm stays
1. -/
theorem books_close {ψ : ℝ → Fin 6 → ℝ} (h : Run T Ω d w Δ δ Γ ψ) {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ T) :
    ψ t ⬝ᵥ ψ t + Γ * ∫ r in (0 : ℝ)..t, (ψ r 2 ^ 2 + ψ r 3 ^ 2) = 1 := by
  have hd : ∀ r ∈ Set.uIcc 0 t, HasDerivAt (fun r => ψ r ⬝ᵥ ψ r) (-Γ * (ψ r 2 ^ 2 + ψ r 3 ^ 2)) r := fun r hr => by
    rw [Set.uIcc_of_le h1] at hr
    have m := h.moves r hr.1 (hr.2.trans h2)
    refine (dot_deriv m m).congr_deriv ?_
    have e := drive_dot (pump Ω d w (r / T - 0.5)) (stokes Ω d w (r / T - 0.5)) Δ δ Γ (ψ r)
    rw [dotProduct_comm (ψ r)]
    exact (congrArg₂ (· + ·) e e).trans (by ring)
  have c : ContinuousOn (fun r => -Γ * (ψ r 2 ^ 2 + ψ r 3 ^ 2)) (Set.uIcc 0 t) := by
    have y : ∀ i, ContinuousOn (fun r => ψ r i) (Set.uIcc 0 t) := fun i r hr => by
      rw [Set.uIcc_of_le h1] at hr; exact (h.moves r hr.1 (hr.2.trans h2) i).continuousAt.continuousWithinAt
    exact continuousOn_const.mul (((y 2).pow 2).add ((y 3).pow 2))
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd c.intervalIntegrable
  rw [intervalIntegral.integral_const_mul, h.start, begin_dot] at this
  linarith

lemma Run.size_le {ψ : ℝ → Fin 6 → ℝ} (h : Run T Ω d w Δ δ Γ ψ) (hΓ : 0 ≤ Γ) {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ T) : size (ψ t) ≤ 1 := by
  have := carried (y := ψ) (z := fun r => course T Ω d w Δ δ Γ r (ψ r)) (F := 0) le_rfl h1 (fun r r1 r2 => h.moves r r1 (r2.trans h2)) fun r _ _ => by
    rw [zero_mul]; exact course_dot hΓ _ _
  rw [h.start, zero_mul, add_zero] at this
  exact this.trans (by rw [size, begin_dot, Real.sqrt_one])

/-- **The integration is of the fourth order**: with one `C` for the run, the six numbers of the code after any number `i` of its `N` steps are off by
`C (T/N)⁴` at most, if no step is longer than 1. -/
theorem evolve_error (hT : 0 < T) (hΓ : 0 ≤ Γ) {ψ : ℝ → Fin 6 → ℝ} (h : Run T Ω d w Δ δ Γ ψ) :
    ∃ C, 0 ≤ C ∧ ∀ N : ℕ, T ≤ N → ∀ i ≤ N, size (evolved T Ω d w Δ δ Γ N i - ψ (i * (T / N))) ≤ C * (T / N) ^ 4 := by
  obtain ⟨B, a₀, a₁, a₂, a₃, hA⟩ := course_smooth T Ω d w Δ δ Γ
  obtain ⟨C, hC, H⟩ := kutta_error hA (course_dot hΓ) h.moves zero_le_one (fun t h1 h2 => h.size_le hΓ h1 h2) hT.le
  refine ⟨C, hC, fun N hN i hi => ?_⟩
  have hN0 : (0 : ℝ) < N := hT.trans_le hN
  have := H (T / N) (by positivity) ((div_le_one hN0).2 hN) i (by
    rw [mul_div_assoc', div_le_iff₀ hN0, mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hT.le)
  rwa [h.start] at this

/-! ### Slow pulses -/

/-- The dark state as six real numbers. -/
noncomputable def dark6 (P S : ℝ) : Fin 6 → ℝ := ![S / √(P ^ 2 + S ^ 2), 0, 0, 0, -P / √(P ^ 2 + S ^ 2), 0]

/-- What the drive answers with the slope of the dark state: `u` is the rate at which the mixing angle turns. -/
noncomputable def answer (P S Δ Γ W u : ℝ) : Fin 6 → ℝ :=
  ![2 * Γ * u / W ^ 2 * (P / W), 4 * Δ * u / W ^ 2 * (P / W), 0, -2 * u / W, 2 * Γ * u / W ^ 2 * (S / W), 4 * Δ * u / W ^ 2 * (S / W)]

lemma answer_eq {P S W : ℝ} (hW : W ≠ 0) (h : W ^ 2 = P ^ 2 + S ^ 2) (Δ Γ u : ℝ) : slope P S Δ 0 Γ (answer P S Δ Γ W u) = ![-u * P / W, 0, 0, 0, -u * S / W, 0] := by
  funext i
  induction i using each <;> simp only [slope_0, slope_1, slope_2, slope_3, slope_4, slope_5, answer, Matrix.cons_val] <;> field_simp <;> ring_nf
  · rw [show W ^ 2 = P ^ 2 + S ^ 2 from h]; ring
  · rw [show W ^ 2 = P ^ 2 + S ^ 2 from h]; ring

/-- **The state stays with the dark state.** On two-photon resonance, with the shape of both pulses given and stretched over the time `T`, the state of a run
is at every time within `K/T` of the dark
state of that time, but for what `|1⟩` is off from the first one. `K` does not depend on `T`. A detuning or a loss of the middle state only makes `K` larger. -/
theorem stays_dark (hΩ : 0 < Ω) (hΓ : 0 ≤ Γ) : ∃ K, 0 ≤ K ∧ ∀ T, 0 < T → ∀ ψ, Run T Ω d w Δ 0 Γ ψ → ∀ t, 0 ≤ t → t ≤ T →
    size (ψ t - dark6 (pump Ω d w (t / T - 0.5)) (stokes Ω d w (t / T - 0.5)))
      ≤ size (begin_ - dark6 (pump Ω d w (-0.5)) (stokes Ω d w (-0.5))) + K / T := by
  obtain ⟨sP, sS⟩ := pump_smooth 1 Ω d w
  simp only [div_one] at sP sS
  set P := fun τ => pump Ω d w (τ - 0.5) with hP
  set S := fun τ => stokes Ω d w (τ - 0.5) with hS
  have pS : ∀ τ, 0 < S τ := fun τ => mul_pos hΩ (Real.exp_pos _)
  let W : ℝ → ℝ := fun τ => √(P τ ^ 2 + S τ ^ 2)
  have posW : ∀ τ, 0 < P τ ^ 2 + S τ ^ 2 := fun τ => by have := pS τ; positivity
  have hW : ∀ τ, 0 < W τ := fun τ => Real.sqrt_pos.2 (posW τ)
  have W2 : ∀ τ, W τ ^ 2 = P τ ^ 2 + S τ ^ 2 := fun τ => Real.sq_sqrt (posW τ).le
  have sW : ContDiff ℝ ∞ W := ((sP.pow 2).add (sS.pow 2)).sqrt fun τ => (posW τ).ne'
  obtain ⟨sP', dP⟩ := smooth_slope sP
  obtain ⟨sS', dS⟩ := smooth_slope sS
  let u : ℝ → ℝ := fun τ => (deriv P τ * S τ - P τ * deriv S τ) / W τ ^ 2
  have su : ContDiff ℝ ∞ u := ((sP'.mul sS).sub (sP.mul sS')).div (sW.pow 2) fun τ => (pow_pos (hW τ) 2).ne'
  let X : ℝ → Fin 6 → ℝ := fun τ => answer (P τ) (S τ) Δ Γ (W τ) (u τ)
  have nW : ∀ τ, W τ ≠ 0 := fun τ => (hW τ).ne'
  have nW2 : ∀ τ, W τ ^ 2 ≠ 0 := fun τ => (pow_pos (hW τ) 2).ne'
  have sX : ∀ i, ContDiff ℝ ∞ fun τ => X τ i := fun i => by
    induction i using each <;> simp only [X, answer, Matrix.cons_val]
    · exact ((contDiff_const.mul su).div (sW.pow 2) nW2).mul (sP.div sW nW)
    · exact ((contDiff_const.mul su).div (sW.pow 2) nW2).mul (sP.div sW nW)
    · exact contDiff_const
    · exact (contDiff_const.mul su).div sW nW
    · exact ((contDiff_const.mul su).div (sW.pow 2) nW2).mul (sS.div sW nW)
    · exact ((contDiff_const.mul su).div (sW.pow 2) nW2).mul (sS.div sW nW)
  have size_on : ∀ {v : ℝ → Fin 6 → ℝ}, (∀ i, ContDiff ℝ ∞ fun τ => v τ i) → ∃ K, 0 ≤ K ∧ ∀ τ, 0 ≤ τ → τ ≤ 1 → size (v τ) ≤ K := fun {v} hv => by
    have c : Continuous fun τ => size (v τ) := Real.continuous_sqrt.comp (by
      simp only [dotProduct]; exact continuous_finsetSum _ fun i _ => (hv i).continuous.mul (hv i).continuous)
    obtain ⟨K, k0, hK⟩ := bound_on c 0 1
    exact ⟨K, k0, fun τ h1 h2 => (le_abs_self _).trans (hK τ h1 h2)⟩
  obtain ⟨K₀, k0, hK₀⟩ := size_on sX
  obtain ⟨K₁, k1, hK₁⟩ := size_on (v := fun τ i => deriv (fun τ => X τ i) τ) fun i => (smooth_slope (sX i)).1
  refine ⟨2 * K₀ + K₁, by positivity, fun T hT ψ hψ t t0 t1 => ?_⟩
  have dW : ∀ τ, HasDerivAt W ((P τ * deriv P τ + S τ * deriv S τ) / W τ) τ := fun τ => by
    have := (((dP τ).fun_pow 2).fun_add ((dS τ).fun_pow 2)).sqrt (posW τ).ne'
    refine this.congr_deriv ?_
    have := nW τ
    simp only [W] at this ⊢
    field_simp; push_cast; ring
  have key := follows (A := fun τ => drive (P τ) (S τ) Δ 0 Γ) (fun τ v => by
      rw [drive_dot]; have : 0 ≤ Γ / 2 * (v 2 ^ 2 + v 3 ^ 2) := by positivity
      linarith) hT (M := 1) (ψ := fun τ => ψ (T * τ)) (n := fun τ => dark6 (P τ) (S τ)) (X := X) (X' := fun τ i => deriv (fun τ => X τ i) τ) (K₀ := K₀) (K₁ := K₁)
    (fun τ h1 h2 i => ?_) (fun τ _ _ => ?_) (fun τ _ _ i => ?_) (fun τ _ _ i => (smooth_slope (sX i)).2 τ) hK₀ hK₁ (τ := t / T) (by positivity)
        ((div_le_one hT).2 t1)
  · simp only [mul_div_cancel₀ t hT.ne', mul_zero, hψ.start] at key
    refine key.trans ?_
    have e0 : dark6 (P 0) (S 0) = dark6 (pump Ω d w (-0.5)) (stokes Ω d w (-0.5)) := by simp only [hP, hS, zero_sub]
    rw [e0]
    refine add_le_add_right (div_le_div_of_nonneg_right ?_ hT.le) _
    have := mul_le_mul_of_nonneg_left ((div_le_one hT).2 t1) k1
    linarith
  · have h3 := hψ.moves (T * τ) (by positivity) (by have := mul_le_mul_of_nonneg_left h2 hT.le; linarith) i
    have := HasDerivAt.comp (h₂ := fun t => ψ t i) (h := fun τ => T * τ) τ h3 ((hasDerivAt_id' τ).const_mul T)
    refine this.congr_deriv ?_
    rw [course, mul_div_cancel_left₀ τ hT.ne']; ring
  · rw [drive_apply]
    funext i
    induction i using each <;> simp only [slope_0, slope_1, slope_2, slope_3, slope_4, slope_5, dark6, Matrix.cons_val, Pi.zero_apply] <;> ring
  · rw [drive_apply, answer_eq (nW τ) (W2 τ)]
    have h := W2 τ
    have hn := nW τ
    induction i using each <;> simp only [dark6, Matrix.cons_val]
    · refine ((dS τ).fun_div (dW τ) hn).congr_deriv ?_
      simp only [u]; field_simp; rw [h]; ring
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
    · refine ((dP τ).fun_neg.fun_div (dW τ) hn).congr_deriv ?_
      simp only [u]; field_simp; rw [h]; ring
    · exact hasDerivAt_const _ _

/-- At the ends of a run the two pulses differ by `e^{∓d/2w²}`, for any strength. -/
lemma ends (hΩ : 0 < Ω) (hw : w ≠ 0) :
    dark6 (pump Ω d w (-0.5)) (stokes Ω d w (-0.5)) = ![1 / √(1 + Real.exp (-d / (2 * w ^ 2)) ^ 2), 0, 0, 0,
        -Real.exp (-d / (2 * w ^ 2)) / √(1 + Real.exp (-d / (2 * w ^ 2)) ^ 2), 0]
    ∧ dark6 (pump Ω d w 0.5) (stokes Ω d w 0.5) = ![Real.exp (-d / (2 * w ^ 2)) / √(1 + Real.exp (-d / (2 * w ^ 2)) ^ 2), 0, 0, 0,
        -1 / √(1 + Real.exp (-d / (2 * w ^ 2)) ^ 2), 0] := by
  have r1 : pump Ω d w (-0.5) = Real.exp (-d / (2 * w ^ 2)) * stokes Ω d w (-0.5) := by
    rw [pump, stokes, mul_left_comm, ← Real.exp_add]; congr 2; field_simp; ring
  have r2 : stokes Ω d w 0.5 = Real.exp (-d / (2 * w ^ 2)) * pump Ω d w 0.5 := by
    rw [pump, stokes, mul_left_comm, ← Real.exp_add]; congr 2; field_simp; ring
  have h1 : 0 < stokes Ω d w (-0.5) := mul_pos hΩ (Real.exp_pos _)
  have h2 : 0 < pump Ω d w 0.5 := mul_pos hΩ (Real.exp_pos _)
  rw [r1, r2]
  generalize Real.exp (-d / (2 * w ^ 2)) = q
  generalize stokes Ω d w (-0.5) = a at *
  generalize pump Ω d w 0.5 = b at *
  have hq : 0 < √(1 + q ^ 2) := Real.sqrt_pos.2 (by positivity)
  have e1 : √((q * a) ^ 2 + a ^ 2) = a * √(1 + q ^ 2) := by rw [show (q * a) ^ 2 + a ^ 2 = a ^ 2 * (1 + q ^ 2) by ring, Real.sqrt_mul (sq_nonneg a),
      Real.sqrt_sq h1.le]
  have e2 : √(b ^ 2 + (q * b) ^ 2) = b * √(1 + q ^ 2) := by rw [show b ^ 2 + (q * b) ^ 2 = b ^ 2 * (1 + q ^ 2) by ring, Real.sqrt_mul (sq_nonneg b),
      Real.sqrt_sq h2.le]
  rw [dark6, dark6, e1, e2]
  constructor
  · congr 1
    · field_simp
    · congr 4; field_simp
  · congr 1
    · field_simp
    · congr 4; field_simp

/-- **What a delivery is worth.** On two-photon resonance, with the Stokes pulse first and `q = e^{-delay/2width²}`, there is a `K` that does not depend on the
time `T` that the run takes, so that:
the amplitude of the middle state is `q + K/T` at most at every time, and that of the target at the end `1/√(1 + q²) - q - K/T` at least. For the first
contract's pulses, `delay = 0.2` and
`width = 0.12`, `q` is about 0.001. So slow enough pulses that overlap well deliver almost all, and hardly ever fill the relay. -/
theorem delivery (hΩ : 0 < Ω) (hw : w ≠ 0) (hd : 0 ≤ d) (hΓ : 0 ≤ Γ) : ∃ K, 0 ≤ K ∧ ∀ T, 0 < T → ∀ ψ, Run T Ω d w Δ 0 Γ ψ →
    (∀ t, 0 ≤ t → t ≤ T → √(ψ t 2 ^ 2 + ψ t 3 ^ 2) ≤ Real.exp (-d / (2 * w ^ 2)) + K / T)
    ∧ 1 / √(1 + Real.exp (-d / (2 * w ^ 2)) ^ 2) - Real.exp (-d / (2 * w ^ 2)) - K / T ≤ √(ψ T 4 ^ 2 + ψ T 5 ^ 2) := by
  obtain ⟨K, hK, H⟩ := stays_dark (d := d) (w := w) (Δ := Δ) hΩ hΓ
  obtain ⟨e1, e2⟩ := ends (d := d) hΩ hw
  have q0 : 0 < Real.exp (-d / (2 * w ^ 2)) := Real.exp_pos _
  have q1 : Real.exp (-d / (2 * w ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by rw [neg_div, neg_nonpos]; positivity)
  rw [e1] at H
  generalize Real.exp (-d / (2 * w ^ 2)) = q at *
  have hs := Real.sq_sqrt (by positivity : 0 ≤ 1 + q ^ 2)
  have hr : 0 < √(1 + q ^ 2) := Real.sqrt_pos.2 (by positivity)
  have off : size (begin_ - ![1 / √(1 + q ^ 2), 0, 0, 0, -q / √(1 + q ^ 2), 0]) ≤ q := by
    refine Real.sqrt_le_iff.2 ⟨q0.le, ?_⟩
    generalize √(1 + q ^ 2) = r at *
    rw [dot6]
    simp only [begin_, Pi.sub_apply, Matrix.cons_val, sub_zero, mul_zero, add_zero]
    have e : (1 - 1 / r) * (1 - 1 / r) + (0 - -q / r) * (0 - -q / r) = 2 - 2 / r := by
      field_simp; linear_combination -hs
    rw [e]
    have r1 : r ≤ 1 + q ^ 2 / 2 := by nlinarith [sq_nonneg (q ^ 2)]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hr]
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ 2 - q ^ 2) (by linarith : 0 ≤ 1 + q ^ 2 / 2 - r), sq_nonneg (q ^ 2)]
  have pair : ∀ (v : Fin 6 → ℝ), √(v 2 ^ 2 + v 3 ^ 2) ≤ size v ∧ |v 4| ≤ size v := fun v => by
    constructor
    · refine Real.sqrt_le_sqrt ?_; rw [dot6]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 4), sq_nonneg (v 5)]
    · rw [← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_; rw [dot6]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3),
          sq_nonneg (v 5)]
  refine ⟨K, hK, fun T hT ψ hψ => ⟨fun t t0 t1 => ?_, ?_⟩⟩
  · have := (pair _).1.trans ((H T hT ψ hψ t t0 t1).trans (add_le_add_left off _))
    simpa [dark6] using this
  · have := (pair _).2.trans ((H T hT ψ hψ T hT.le le_rfl).trans (add_le_add_left off _))
    rw [div_self hT.ne', show (1 : ℝ) - 0.5 = 0.5 by norm_num, e2] at this
    simp only [Pi.sub_apply, Matrix.cons_val] at this
    have a1 : |ψ T 4| ≤ √(ψ T 4 ^ 2 + ψ T 5 ^ 2) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (ψ T 5)])
    have a2 := (abs_le.1 this).1
    have a3 := (abs_le.1 this).2
    have a4 := neg_abs_le (ψ T 4)
    rw [neg_div] at a2 a3
    linarith

end QMKitChecks.Stirap
