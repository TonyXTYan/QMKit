/-
`exposure`, `lost` and `normError` of `js/stirap.js`: how far the books of a run are from closing.
-/
import QMKitChecks.StirapRun

/-!
# The time spent in the middle state

The code adds up `P_e` with the trapezoid rule as it steps, and `normError` is the most by which what is left and `Γ` times that sum miss 1. Along the motion
they do not miss it at all
(`books_close`).

* `exposure_error` : the sum is off from the time integral of `P_e` along the motion by `C h²` at most.
* `norm_error` : so `normError` falls with the square of the step at least, although the amplitudes are of the fourth order. Without loss it falls with the
  fourth power.
-/

namespace QMKitChecks.Stirap

open Finset Matrix Adiabatic Kutta
open scoped ContDiff

/-- `pop(1)`: the share in the middle state. -/
def middle (v : Fin 6 → ℝ) : ℝ := v 2 ^ 2 + v 3 ^ 2

/-- `exposure` after `i` steps. `before` of the code is 0 at first, which is `pop(1)` at the start. -/
noncomputable def exposure (T Ω d w Δ δ Γ : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => exposure T Ω d w Δ δ Γ N i + 0.5 * (T / N) * ((if i = 0 then 0 else middle (evolved T Ω d w Δ δ Γ N i)) + middle (evolved T Ω d w Δ δ Γ N (i + 1)))

/-- One term of `normError`: what the books miss after `i` steps. -/
noncomputable def missed (T Ω d w Δ δ Γ : ℝ) (N i : ℕ) : ℝ := |evolved T Ω d w Δ δ Γ N i ⬝ᵥ evolved T Ω d w Δ δ Γ N i + Γ * exposure T Ω d w Δ δ Γ N i - 1|

/-- The trapezoid rule on one step, for a function whose slope changes by `L|t - s|` at most. -/
lemma trapezoid {f f' : ℝ → ℝ} {L a h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (hf : ∀ t, a ≤ t → t ≤ a + h → HasDerivAt f (f' t) t)
    (hl : ∀ t, a ≤ t → t ≤ a + h → |f' t - f' a| ≤ L * |t - a|) :
    |0.5 * h * (f a + f (a + h)) - ∫ t in a..(a + h), f t| ≤ L * h ^ 3 := by
  have near := fun t (h1 : a ≤ t) (h2 : t ≤ a + h) => near_tangent hf hl le_rfl (by linarith) h1 h2
  have cf : ContinuousOn f (Set.uIcc a (a + h)) := by
    rw [Set.uIcc_of_le (by linarith)]; exact fun t ht => (hf t ht.1 ht.2).continuousAt.continuousWithinAt
  have cl : Continuous fun t => f a + (t - a) * f' a := by fun_prop
  have e1 : ∫ t in a..(a + h), (f a + (t - a) * f' a) = h * f a + h ^ 2 / 2 * f' a := by
    have : ∀ t ∈ Set.uIcc a (a + h), HasDerivAt (fun t => f a * t + (t - a) ^ 2 / 2 * f' a) (f a + (t - a) * f' a) t := fun t _ => by
      have h1 := (hasDerivAt_id' t).const_mul (f a)
      have h2 := ((((hasDerivAt_id' t).sub_const a).pow 2).div_const 2).mul_const (f' a)
      refine (h1.fun_add h2).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt this (cl.intervalIntegrable _ _)]; ring
  have b1 : |∫ t in a..(a + h), (f t - (f a + (t - a) * f' a))| ≤ L * h ^ 2 / 2 * |a + h - a| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (by linarith)] at ht
    rw [Real.norm_eq_abs, ← sub_sub]
    refine (near t ht.1.le ht.2).trans ?_
    have : (t - a) ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2
    have := mul_le_mul_of_nonneg_left this hL
    linarith
  rw [intervalIntegral.integral_sub cf.intervalIntegrable (cl.intervalIntegrable _ _), e1, add_sub_cancel_left, abs_of_nonneg hh] at b1
  have b2 := near (a + h) (by linarith) le_rfl
  rw [add_sub_cancel_left] at b2
  have p : 0 ≤ L * h ^ 3 := by positivity
  have e : 0.5 * h * (f a + f (a + h)) - ∫ t in a..(a + h), f t = h / 2 * (f (a + h) - f a - h * f' a)
      - ((∫ t in a..(a + h), f t) - (h * f a + h ^ 2 / 2 * f' a)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (le_of_eq (abs_mul _ _)) b1).trans ?_)
  rw [abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ h / 2)
  linarith

variable {T Ω d w Δ δ Γ : ℝ}

/-- The share in the middle state has a slope, and that changes no faster than some `L`. -/
lemma middle_smooth (hT : 0 ≤ T) {ψ : ℝ → Fin 6 → ℝ} (h : Run T Ω d w Δ δ Γ ψ) :
    ∃ L, 0 ≤ L ∧ ∃ m' : ℝ → ℝ, (∀ t, 0 ≤ t → t ≤ T → HasDerivAt (fun t => middle (ψ t)) (m' t) t) ∧ ∀ s t, 0 ≤ s → s ≤ T → 0 ≤ t → t ≤ T → |m' t - m' s| ≤ L
        * |t - s| := by
  obtain ⟨sP, sS⟩ := pump_smooth T Ω d w
  obtain ⟨sP', dP⟩ := smooth_slope sP
  obtain ⟨sS', dS⟩ := smooth_slope sS
  set P := fun t => pump Ω d w (t / T - 0.5) with hP
  set S := fun t => stokes Ω d w (t / T - 0.5) with hS
  let k : ℝ → Fin 6 → ℝ := fun t => slope (P t) (S t) Δ δ Γ (ψ t)
  have dψ : ∀ t, 0 ≤ t → t ≤ T → ∀ i, HasDerivAt (fun t => ψ t i) (k t i) t := h.moves
  let m' : ℝ → ℝ := fun t => 2 * (ψ t 2 * k t 2 + ψ t 3 * k t 3)
  let k2 : ℝ → ℝ := fun t => deriv P t * 0.5 * ψ t 1 + P t * 0.5 * k t 1 + Δ * k t 3 + (deriv S t * 0.5 * ψ t 5 + S t * 0.5 * k t 5) - Γ / 2 * k t 2
  let k3 : ℝ → ℝ := fun t => -(deriv P t * 0.5) * ψ t 0 + -(P t * 0.5) * k t 0 - Δ * k t 2 - (deriv S t * 0.5 * ψ t 4 + S t * 0.5 * k t 4) - Γ / 2 * k t 3
  let m'' : ℝ → ℝ := fun t => 2 * (k t 2 * k t 2 + ψ t 2 * k2 t + (k t 3 * k t 3 + ψ t 3 * k3 t))
  have dm : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt (fun t => middle (ψ t)) (m' t) t := fun t h1 h2 => by
    have a2 := dψ t h1 h2 2; have a3 := dψ t h1 h2 3
    refine ((a2.fun_pow 2).fun_add (a3.fun_pow 2)).congr_deriv ?_
    simp only [m']; push_cast; ring
  have dm' : ∀ t, 0 ≤ t → t ≤ T → HasDerivAt m' (m'' t) t := fun t h1 h2 => by
    have a := dψ t h1 h2
    have b2 : HasDerivAt (fun t => k t 2) (k2 t) t :=
      ((((((dP t).mul_const 0.5).fun_mul (a 1)).fun_add ((a 3).const_mul Δ)).fun_add (((dS t).mul_const 0.5).fun_mul (a 5))).fun_sub ((a 2).const_mul (Γ / 2)))
    have b3 : HasDerivAt (fun t => k t 3) (k3 t) t :=
      (((((dP t).mul_const 0.5).fun_neg.fun_mul (a 0)).fun_sub ((a 2).const_mul Δ)).fun_sub (((dS t).mul_const 0.5).fun_mul (a 4))).fun_sub ((a 3).const_mul (Γ / 2))
    exact (((a 2).fun_mul b2).fun_add ((a 3).fun_mul b3)).const_mul 2
  have cψ : ∀ i, ContinuousOn (fun t => ψ t i) (Set.Icc 0 T) := fun i t ht => (dψ t ht.1 ht.2 i).continuousAt.continuousWithinAt
  have cP : ContinuousOn P (Set.Icc 0 T) := sP.continuous.continuousOn
  have cS : ContinuousOn S (Set.Icc 0 T) := sS.continuous.continuousOn
  have cP' : ContinuousOn (deriv P) (Set.Icc 0 T) := sP'.continuous.continuousOn
  have cS' : ContinuousOn (deriv S) (Set.Icc 0 T) := sS'.continuous.continuousOn
  have ck : ∀ i, ContinuousOn (fun t => k t i) (Set.Icc 0 T) := fun i => by
    have c0 := cψ 0; have c1 := cψ 1; have c2 := cψ 2; have c3 := cψ 3; have c4 := cψ 4; have c5 := cψ 5
    induction i using each <;> simp only [k, slope_0, slope_1, slope_2, slope_3, slope_4, slope_5] <;> fun_prop
  have cc : ∀ r : ℝ, ContinuousOn (fun _ : ℝ => r) (Set.Icc 0 T) := fun r => continuousOn_const
  have ck2 : ContinuousOn k2 (Set.Icc 0 T) :=
    ((((((cP'.mul (cc 0.5)).mul (cψ 1)).add ((cP.mul (cc 0.5)).mul (ck 1))).add ((cc Δ).mul (ck 3))).add
        (((cS'.mul (cc 0.5)).mul (cψ 5)).add ((cS.mul (cc 0.5)).mul (ck 5)))).sub ((cc (Γ / 2)).mul (ck 2)))
  have ck3 : ContinuousOn k3 (Set.Icc 0 T) :=
    (((((cP'.mul (cc 0.5)).neg.mul (cψ 0)).add ((cP.mul (cc 0.5)).neg.mul (ck 0))).sub ((cc Δ).mul (ck 2))).sub
        (((cS'.mul (cc 0.5)).mul (cψ 4)).add ((cS.mul (cc 0.5)).mul (ck 4)))).sub ((cc (Γ / 2)).mul (ck 3))
  have cm : ContinuousOn m'' (Set.Icc 0 T) := (cc 2).mul ((((ck 2).mul (ck 2)).add ((cψ 2).mul ck2)).add (((ck 3).mul (ck 3)).add ((cψ 3).mul ck3)))
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn cm
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 ⟨le_rfl, hT⟩)
  exact ⟨L, hL0, m', dm, fun s t s0 s1 t0 t1 => (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (f := m') (f' := m'')
    (fun x (hx : x ∈ Set.Icc 0 T) => (dm' x hx.1 hx.2).hasDerivWithinAt) (fun x (hx : x ∈ Set.Icc 0 T) => hL x hx) ⟨s0, s1⟩ ⟨t0, t1⟩⟩

/-- Two states that are near each other have nearly the same share anywhere. -/
lemma squares_near {u v : Fin 6 → ℝ} {e : ℝ} (hv : size v ≤ 1) (h : size (u - v) ≤ e) (he : e ≤ 1) : |middle u - middle v| ≤ 3 * e ∧ |u ⬝ᵥ u - v ⬝ᵥ v| ≤ 3 * e := by
  have h0 := size_nonneg (u - v)
  have hu : size u ≤ 2 := by have := size_add (u - v) v; rw [sub_add_cancel] at this; linarith
  let r : (Fin 6 → ℝ) → Fin 6 → ℝ := fun v => ![0, 0, v 2, v 3, 0, 0]
  have hr : ∀ v, size (r v) ≤ size v := fun v => by
    refine Real.sqrt_le_sqrt ?_
    rw [dot6, dot6]; simp only [r, Matrix.cons_val]
    nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 4), mul_self_nonneg (v 5)]
  have both : ∀ {x y : Fin 6 → ℝ}, size x ≤ 2 → size y ≤ 1 → size (x - y) ≤ e → |x ⬝ᵥ x - y ⬝ᵥ y| ≤ 3 * e := fun {x y} hx hy hxy => by
    have e1 : x ⬝ᵥ x - y ⬝ᵥ y = (x - y) ⬝ᵥ (x + y) := by simp only [dot6, Pi.sub_apply, Pi.add_apply]; ring
    rw [e1]
    refine (abs_dot_le _ _).trans ?_
    have := (size_add x y).trans (add_le_add hx hy)
    calc _ ≤ e * 3 := mul_le_mul hxy (by linarith) (size_nonneg _) (h0.trans h)
      _ = _ := mul_comm _ _
  refine ⟨?_, both hu hv h⟩
  have e2 : middle u - middle v = r u ⬝ᵥ r u - r v ⬝ᵥ r v := by simp only [dot6, r, middle, Matrix.cons_val]; ring
  have e3 : r u - r v = r (u - v) := by funext i; induction i using each <;> simp [r]
  rw [e2]
  exact both ((hr u).trans hu) ((hr v).trans hv) (by rw [e3]; exact (hr _).trans h)

/-- **`exposure` against the time spent in the middle state**: off by `C h²` at most after any number of steps `h = T/N`, for steps that are short enough for
the amplitudes to be off by 1 at most. -/
theorem exposure_error (hT : 0 < T) (hΓ : 0 ≤ Γ) {ψ : ℝ → Fin 6 → ℝ} (h : Run T Ω d w Δ δ Γ ψ) : ∃ C, 0 ≤ C ∧ ∃ h₀, 0 < h₀ ∧ ∀ N : ℕ, 0 < N → T / N ≤ h₀ → ∀ i ≤ N,
    |exposure T Ω d w Δ δ Γ N i - ∫ t in (0 : ℝ)..i * (T / N), middle (ψ t)| ≤ C * (T / N) ^ 2
    ∧ |evolved T Ω d w Δ δ Γ N i ⬝ᵥ evolved T Ω d w Δ δ Γ N i - ψ (i * (T / N)) ⬝ᵥ ψ (i * (T / N))| ≤ C * (T / N) ^ 4 := by
  obtain ⟨C, hC, H⟩ := evolve_error hT hΓ h
  obtain ⟨L, hL, m', dm, lip⟩ := middle_smooth hT.le h
  refine ⟨T * (L + 3 * C) + 3 * C, by positivity, min 1 (1 / (C + 1)), by positivity, fun N hN0 hN i hi => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  obtain ⟨r, hr⟩ : ∃ r, r = T / N := ⟨_, rfl⟩
  rw [← hr] at hN ⊢
  have r0 : 0 < r := by rw [hr]; positivity
  have r1 : r ≤ 1 := hN.trans (min_le_left _ _)
  have r2 : C * r ^ 4 ≤ 1 := by
    have a1 : r ≤ 1 / (C + 1) := hN.trans (min_le_right _ _)
    have a2 : r ^ 4 ≤ r := by calc r ^ 4 = r ^ 3 * r := by ring
                               _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ r0.le r1) r0.le
                               _ = r := one_mul r
    have a3 := mul_le_mul_of_nonneg_left (a2.trans a1) hC
    refine a3.trans ?_
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  have TN : T ≤ N := by rw [hr, div_le_one hN'] at r1; exact r1
  have at' : ∀ i ≤ N, (i : ℝ) * r ≤ T := fun i hi => by
    rw [hr, mul_div_assoc', div_le_iff₀ hN', mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hT.le
  have close : ∀ i ≤ N, |middle (evolved T Ω d w Δ δ Γ N i) - middle (ψ (i * r))| ≤ 3 * (C * r ^ 4) ∧ |evolved T Ω d w Δ δ Γ N i ⬝ᵥ evolved T Ω d w Δ δ Γ N i
      - ψ (i * r) ⬝ᵥ ψ (i * r)| ≤ 3 * (C * r ^ 4) :=
    fun i hi => squares_near (h.size_le hΓ (by positivity) (at' i hi)) (by have := H N TN i hi; rwa [← hr] at this) r2
  have cint : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → IntervalIntegrable (fun t => middle (ψ t)) MeasureTheory.volume a b := fun a b ha hab hb => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact fun t ht => (dm t (ha.trans ht.1) (ht.2.trans hb)).continuousAt.continuousWithinAt
  have key : ∀ i ≤ N, |exposure T Ω d w Δ δ Γ N i - ∫ t in (0 : ℝ)..i * r, middle (ψ t)| ≤ i * (L * r ^ 3 + 3 * (C * r ^ 4) * r) := fun i => by
    induction i with
    | zero => intro _; simp [exposure]
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have e : ((i + 1 : ℕ) : ℝ) * r = i * r + r := by push_cast; ring
      have hi' := at' (i + 1) hi
      rw [e] at hi'
      have i0 : 0 ≤ (i : ℝ) * r := by positivity
      have c1 := (close i (by omega)).1
      have c2 := (close (i + 1) hi).1
      rw [e] at c2
      have tr := trapezoid (f := fun t => middle (ψ t)) (a := i * r) (h := r) hL r0.le (fun t a b => dm t (i0.trans a) (b.trans hi')) fun t a b => lip
          (i * r) t i0 (by linarith) (i0.trans a) (b.trans hi')
      have first : (if i = 0 then 0 else middle (evolved T Ω d w Δ δ Γ N i)) = middle (evolved T Ω d w Δ δ Γ N i) := by
        split_ifs with h0
        · subst h0; simp [evolved, kuttas, middle, begin_]
        · rfl
      rw [exposure, first, e, ← intervalIntegral.integral_add_adjacent_intervals (cint 0 (i * r) le_rfl i0 (by linarith))
          (cint (i * r) (i * r + r) i0 (by linarith) hi'), ← hr]
      rw [abs_le] at *
      push_cast
      have h3 : 0 ≤ 3 * (C * r ^ 4) := by positivity
      have q1 := mul_le_mul_of_nonneg_left c1.1 r0.le
      have q2 := mul_le_mul_of_nonneg_left c2.1 r0.le
      have q3 := mul_le_mul_of_nonneg_left c1.2 r0.le
      have q4 := mul_le_mul_of_nonneg_left c2.2 r0.le
      constructor
      · linarith [ih.1, tr.1]
      · linarith [ih.2, tr.2]
  have p4 : 0 ≤ r ^ 4 := by positivity
  constructor
  · refine (key i hi).trans ?_
    have a1 : (i : ℝ) * (L * r ^ 3 + 3 * (C * r ^ 4) * r) = (i * r) * (L * r ^ 2 + 3 * C * r ^ 4) := by ring
    have a2 : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one r0.le r1 (by norm_num)
    rw [a1]
    calc _ ≤ T * (L * r ^ 2 + 3 * C * r ^ 2) := by
          refine mul_le_mul (at' i hi) ?_ (by positivity) hT.le
          have := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 3 * C); linarith
      _ ≤ _ := by have : 0 ≤ 3 * C * r ^ 2 := by positivity
                  linarith
  · refine (close i hi).2.trans ?_
    have : 0 ≤ T * (L + 3 * C) * r ^ 4 := by positivity
    linarith

/-- **`normError` measures the steps and nothing else**: at every step the books miss 1 by `Γ C h² + C h⁴` at most. Without loss that is the fourth power of
the step. -/
theorem norm_error (hT : 0 < T) (hΓ : 0 ≤ Γ) : ∃ C, 0 ≤ C ∧ ∃ h₀, 0 < h₀ ∧ ∀ N : ℕ, 0 < N → T / N ≤ h₀ → ∀ i ≤ N, missed T Ω d w Δ δ Γ N i ≤ Γ * C
    * (T / N) ^ 2 + C * (T / N) ^ 4 := by
  obtain ⟨ψ, h⟩ := run_exists (Ω := Ω) (d := d) (w := w) (Δ := Δ) (δ := δ) hT.le hΓ
  obtain ⟨C, hC, h₀, p, H⟩ := exposure_error hT hΓ h
  refine ⟨C, hC, h₀, p, fun N hN0 hN i hi => ?_⟩
  obtain ⟨a1, a2⟩ := H N hN0 hN i hi
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  have t1 : (i : ℝ) * (T / N) ≤ T := by rw [mul_div_assoc', div_le_iff₀ hN', mul_comm]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hT.le
  have b : ψ (i * (T / N)) ⬝ᵥ ψ (i * (T / N)) + Γ * ∫ r in (0 : ℝ)..i * (T / N), middle (ψ r) = 1 := books_close h (by positivity) t1
  rw [missed, ← b]
  have e : ∀ x y a c : ℝ, x + Γ * a - (y + Γ * c) = Γ * (a - c) + (x - y) := fun x y a c => by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ a2)
  rw [abs_mul, abs_of_nonneg hΓ, mul_assoc]
  exact mul_le_mul_of_nonneg_left a1 hΓ

end QMKitChecks.Stirap
