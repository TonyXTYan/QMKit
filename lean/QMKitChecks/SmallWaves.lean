/-
From the Gross–Pitaevskii equation to sound, and from a step of QMKit's quantum fluid to the matrix `ripple` for a small wave.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import QMKitChecks.Fluid
import QMKitChecks.FluidLoop
import QMKitChecks.StepError

/-!
# Small waves on a fluid at rest

In the units of the fluid the equation is `i∂ψ/∂t = (−∇²/2 + V + |ψ|² − 1)ψ`, and `ψ = 1` is the fluid at rest. Put `ψ = 1 + w`.

* `equation_split`, `rest_le` : what the equation does to `1 + w` is the linear part `small V w`, and besides it no more than `3|w|² + |w|³ + |V||w|`, whatever `w`
is.
* `sound`, `sound_with_loop` : so a small wave `(p + iq)·cos k·r` of the linear equation has a density `n = 2p` with `n̈ = −ω²n − k²V` and Bogoliubov's
  `ω² = k²(1 + k²/4)`. That is where `FluidLoop.lean` starts from. `frequency_units` puts the units back, as `frequency` of `fluid.gas` has them.
* `ripple_is_step` : one step of the code turns `(p, q)` of a small wave by the matrix `ripple φ dt` of `Fluid.lean`, on every grid and for every wave on it.
* `step_split` : what a step does besides is at most a constant times the square of the wave's length, with the constant given.
* `step_slope` : so the matrix is the derivative of the step at the fluid at rest.

That a solution of the full equation stays near one of the linear equation for a long time is not proved.
-/

namespace QMKitChecks.SmallWaves

open Complex Finset
open scoped ComplexConjugate Topology Matrix

/-! ### The equation -/

/-- The sum of the two second derivatives. -/
noncomputable def lap (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := deriv (deriv fun s => ψ s y) x + deriv (deriv fun s => ψ x s) y

/-- `(−∇²/2 + V + |ψ|² − 1)ψ`. -/
noncomputable def equation (V : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := -(1 / 2) * lap ψ x y + (V x y + normSq (ψ x y) - 1 : ℝ) * ψ x y

/-- What is linear in the wave `w` and in `V`. -/
noncomputable def small (V : ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := -(1 / 2) * lap w x y + (2 * (w x y).re + V x y : ℝ)

/-- What is not. -/
noncomputable def rest (v : ℝ) (w : ℂ) : ℂ := normSq w + (2 * w.re + normSq w + v : ℝ) * w

/-- **The equation for `1 + w`** is the linear one and a rest. No size of the wave is asked for. -/
theorem equation_split (V : ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℂ) (x y : ℝ) :
    equation V (fun x y => 1 + w x y) x y = small V w x y + rest (V x y) (w x y) := by
  have h : lap (fun x y => 1 + w x y) x y = lap w x y := by simp [lap]
  rw [equation, h, small, rest]
  have hn : normSq (1 + w x y) = 1 + 2 * (w x y).re + normSq (w x y) := by simp [normSq_apply]; ring
  rw [hn]
  push_cast
  ring

/-- The rest is of the second order in the wave and the potential. -/
theorem rest_le (v : ℝ) (w : ℂ) : ‖rest v w‖ ≤ 3 * ‖w‖ ^ 2 + ‖w‖ ^ 3 + |v| * ‖w‖ := by
  have h1 : |2 * w.re + normSq w + v| ≤ 2 * ‖w‖ + ‖w‖ ^ 2 + |v| := by
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖w‖), abs_two]
    gcongr
    exact abs_re_le_norm w
  calc ‖rest v w‖ ≤ ‖((normSq w : ℝ) : ℂ)‖ + ‖((2 * w.re + normSq w + v : ℝ) : ℂ) * w‖ := norm_add_le _ _
    _ ≤ ‖w‖ ^ 2 + (2 * ‖w‖ + ‖w‖ ^ 2 + |v|) * ‖w‖ := by
        have h2 : |normSq w| = ‖w‖ ^ 2 := by rw [normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖w‖)]
        rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, h2]
        gcongr
    _ = _ := by ring

/-- A standing wave with the wave vector `(kx, ky)`. -/
noncomputable def standing (kx ky x y : ℝ) : ℝ := Real.cos (kx * x + ky * y)
noncomputable def wave (kx ky p q x y : ℝ) : ℂ := (p + q * I) * standing kx ky x y

private lemma cos_twice (c : ℂ) (k b x : ℝ) : deriv (deriv fun s : ℝ => c * ((Real.cos (k * s + b) : ℝ) : ℂ)) x = -(k ^ 2 : ℝ) * (c * (Real.cos (k * x + b) : ℝ))
    := by
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => k * s + b) k s := fun s => by simpa using ((hasDerivAt_id s).const_mul k).add_const b
  have h1 : (deriv fun s : ℝ => c * ((Real.cos (k * s + b) : ℝ) : ℂ)) = fun s => c * ((-Real.sin (k * s + b) * k : ℝ) : ℂ) := by
    funext s; exact ((hl s).cos.ofReal_comp.const_mul c).deriv
  have h2 : HasDerivAt (fun s : ℝ => -Real.sin (k * s + b) * k) (-(Real.cos (k * x + b) * k) * k) x := (hl x).sin.fun_neg.mul_const k
  rw [h1, (h2.ofReal_comp.const_mul c).deriv]
  push_cast
  ring

lemma lap_wave (kx ky p q x y : ℝ) : lap (wave kx ky p q) x y = -(kx ^ 2 + ky ^ 2 : ℝ) * wave kx ky p q x y := by
  have h1 := cos_twice (p + q * I) kx (ky * y) x
  have h2 := cos_twice (p + q * I) ky (kx * x) y
  have e : ∀ s, ky * s + kx * x = kx * x + ky * s := fun s => add_comm _ _
  simp only [e] at h2
  rw [lap]
  simp only [wave, standing]
  rw [h1, h2]
  push_cast
  ring

/-- What the linear equation makes of a standing wave in a potential of the same shape: again one of that shape. -/
theorem small_wave (kx ky p q P x y : ℝ) :
    -I * small (fun x y => P * standing kx ky x y) (wave kx ky p q) x y
      = wave kx ky ((kx ^ 2 + ky ^ 2) / 2 * q) (-(((kx ^ 2 + ky ^ 2) / 2 + 2) * p + P)) x y := by
  have hr : (wave kx ky p q x y).re = p * standing kx ky x y := by simp [wave]
  rw [small, lap_wave, hr]
  simp only [wave]
  push_cast
  linear_combination ((kx ^ 2 + ky ^ 2) / 2 * q * standing kx ky x y : ℂ) * I_sq * (-1 : ℂ)

/-- Bogoliubov's frequency in the units of the fluid. -/
noncomputable def bogoliubov (k : ℝ) : ℝ := k * √(1 + k ^ 2 / 4)

lemma bogoliubov_sq (k : ℝ) : bogoliubov k ^ 2 = k ^ 2 * (1 + k ^ 2 / 4) := by
  rw [bogoliubov, mul_pow, Real.sq_sqrt (by positivity)]

/-- With units it is `√(e(e + 2μ))/ħ`, `e = ħ²k²/2m`, as `frequency` has it. -/
theorem frequency_units {m ħ μ k : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hμ : 0 < μ) (hk : 0 ≤ k) :
    √((ħ * k) ^ 2 / (2 * m) * ((ħ * k) ^ 2 / (2 * m) + 2 * μ)) / ħ = μ / ħ * bogoliubov (k * (ħ / √(m * μ))) := by
  have hs : √(m * μ) ^ 2 = m * μ := Real.sq_sqrt (by positivity)
  have h0 : 0 < √(m * μ) := Real.sqrt_pos.2 (by positivity)
  have h1 : 0 ≤ μ * bogoliubov (k * (ħ / √(m * μ))) := by unfold bogoliubov; positivity
  rw [show μ / ħ * bogoliubov (k * (ħ / √(m * μ))) = μ * bogoliubov (k * (ħ / √(m * μ))) / ħ by ring]
  congr 1
  rw [← Real.sqrt_sq h1, mul_pow μ, bogoliubov_sq, mul_pow k, div_pow ħ, hs]
  congr 1
  field_simp
  ring

/-- **Sound.** If `(p + iq)·cos k·r` moves by the linear equation in the potential `P·cos k·r`, its density `n = 2p` swings with Bogoliubov's frequency and is
pushed by `−k²P`. -/
theorem sound {kx ky : ℝ} {p q P : ℝ → ℝ}
    (h : ∀ t x y, HasDerivAt (fun t => wave kx ky (p t) (q t) x y) (-I * small (fun x y => P t * standing kx ky x y) (wave kx ky (p t) (q t)) x y) t) (t : ℝ) :
    HasDerivAt (fun t => 2 * p t) ((kx ^ 2 + ky ^ 2) * q t) t ∧
      HasDerivAt (fun t => (kx ^ 2 + ky ^ 2) * q t) (-bogoliubov √(kx ^ 2 + ky ^ 2) ^ 2 * (2 * p t) - (kx ^ 2 + ky ^ 2) * P t) t := by
  have h0 := h t 0 0
  rw [small_wave] at h0
  have re : ∀ a b : ℝ, ((a : ℂ) + b * I).re = a := fun a b => by simp
  have im : ∀ a b : ℝ, ((a : ℂ) + b * I).im = b := fun a b => by simp
  have e : ∀ a b, wave kx ky a b 0 0 = a + b * I := fun a b => by simp [wave, standing]
  simp only [e] at h0
  have hp : HasDerivAt p ((kx ^ 2 + ky ^ 2) / 2 * q t) t := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h0
    simpa only [Function.comp_def, reCLM_apply, re] using this
  have hq : HasDerivAt q (-(((kx ^ 2 + ky ^ 2) / 2 + 2) * p t + P t)) t := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h0
    simpa only [Function.comp_def, imCLM_apply, im] using this
  refine ⟨(hp.const_mul 2).congr_deriv (by ring), (hq.const_mul (kx ^ 2 + ky ^ 2)).congr_deriv ?_⟩
  rw [bogoliubov_sq, Real.sq_sqrt (by positivity)]
  ring

/-- The density of `1 + w` is `1 + 2·Re w`, and `|w|²` more. So `2p·cos k·r` is what the camera and the loop see of a small wave. -/
theorem density_split (w : ℂ) : normSq (1 + w) - 1 = 2 * w.re + ‖w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq]; simp [normSq_apply]; ring

/-- **With the loop's potential** `(2Γ/k²)·∂n/∂t` that is the oscillator with friction which `FluidLoop.fades` and its neighbours are about. -/
theorem sound_with_loop {kx ky Γ : ℝ} (hk : 0 < kx ^ 2 + ky ^ 2) {p q P : ℝ → ℝ}
    (h : ∀ t x y, HasDerivAt (fun t => wave kx ky (p t) (q t) x y) (-I * small (fun x y => P t * standing kx ky x y) (wave kx ky (p t) (q t)) x y) t)
    (hP : ∀ t, P t = 2 * Γ / (kx ^ 2 + ky ^ 2) * deriv (fun t => 2 * p t) t) :
    FluidLoop.Sound (bogoliubov √(kx ^ 2 + ky ^ 2)) Γ (fun t => 2 * p t) (fun t => (kx ^ 2 + ky ^ 2) * q t) := by
  refine ⟨fun t => (sound h t).1, fun t => (sound h t).2.congr_deriv ?_⟩
  have := hk.ne'
  rw [hP, (sound h t).1.deriv]
  field_simp

/-! ### The step -/

variable {ι : Type*}

/-- What half a kick does to a small wave: it takes `2s·Re w` from its imaginary part. -/
noncomputable def bend (s : ℝ) (w : ι → ℂ) : ι → ℂ := fun j => w j - (2 * s * (w j).re : ℝ) * I

/-- `e^{iu}` is `1 + iu` but for `u²/2`. -/
lemma phase_le (u : ℝ) : ‖cexp (u * I) - 1 - u * I‖ ≤ u ^ 2 / 2 := by
  have pos : ∀ u : ℝ, 0 ≤ u → ‖cexp (u * I) - 1 - u * I‖ ≤ u ^ 2 / 2 := by
    intro u hu
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (s * I) - 1 - s * I) (cexp (s * I) * I - I) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I s := by simpa using (hasDerivAt_id s).ofReal_comp.mul_const I
      exact (h1.cexp.sub_const 1).fun_sub h1
    have hB : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := fun s => by
      have := ((hasDerivAt_id s).fun_pow 2).div_const 2
      refine this.congr_deriv ?_
      simp
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := u) (B := fun s => s ^ 2 / 2) (B' := fun s => s)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt) (by simp) hB (fun s hs => ?_) (Set.right_mem_Icc.2 hu)
    have e : cexp (s * I) * I - I = (cexp (I * s) - 1) * I := by rw [mul_comm I (s : ℂ)]; ring
    rw [e, norm_mul, norm_I, mul_one]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by rw [Real.norm_eq_abs, abs_of_nonneg hs.1])
  rcases le_total 0 u with h | h
  · exact pos u h
  · have h1 := pos (-u) (by linarith)
    have e : cexp ((-u : ℝ) * I) - 1 - (-u : ℝ) * I = conj (cexp (u * I) - 1 - u * I) := by
      simp [← exp_conj]
    rw [e, norm_conj] at h1
    simpa using h1

/-- Half a kick on `1 + w` is `1 + bend s w`, but for the square of the wave at each point. -/
theorem kick_split (s : ℝ) (w : ι → ℂ) (j : ι) (hw : ‖w j‖ ≤ 1) :
    ‖Fluid.kick 0 s (fun j => 1 + w j) j - (1 + bend s w j)‖ ≤ (9 * s ^ 2 + 4 * |s|) * ‖w j‖ ^ 2 := by
  set a := ‖w j‖
  have ha : 0 ≤ a := norm_nonneg _
  set u : ℝ := -(s * (2 * (w j).re + a ^ 2)) with hu
  have hn : normSq (1 + w j) - 1 = 2 * (w j).re + a ^ 2 := density_split _
  have hk : Fluid.kick 0 s (fun j => 1 + w j) j = cexp (u * I) * (1 + w j) := by
    simp only [Fluid.kick, turn, Pi.zero_apply, zero_add, hn, hu]
  have hub : |u| ≤ 3 * |s| * a := by
    have h1 : |2 * (w j).re + a ^ 2| ≤ 2 * a + a ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two, abs_of_nonneg (sq_nonneg a)]
      gcongr
      exact abs_re_le_norm _
    rw [hu, abs_neg, abs_mul]
    calc |s| * |2 * (w j).re + a ^ 2| ≤ |s| * (2 * a + a ^ 2) := by gcongr
      _ ≤ |s| * (3 * a) := by gcongr; nlinarith
      _ = _ := by ring
  have hu2 : u ^ 2 ≤ 9 * s ^ 2 * a ^ 2 := by
    rw [← sq_abs u]
    calc |u| ^ 2 ≤ (3 * |s| * a) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, sq_abs]; ring
  have e : cexp (u * I) * (1 + w j) - (1 + bend s w j)
      = (cexp (u * I) - 1 - u * I) * (1 + w j) + u * I * w j - (s * a ^ 2 : ℝ) * I := by
    simp only [bend, hu]; push_cast; ring
  rw [hk, e]
  have h1 : ‖1 + w j‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  calc _ ≤ ‖(cexp (u * I) - 1 - u * I) * (1 + w j)‖ + ‖u * I * w j‖ + ‖((s * a ^ 2 : ℝ) : ℂ) * I‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ u ^ 2 / 2 * 2 + 3 * |s| * a * a + |s| * a ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, mul_one, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg a)]
        gcongr
        exact phase_le u
    _ ≤ _ := by nlinarith

section Grid

variable [Fintype ι]

private lemma len_add (a b : ι → ℂ) : len (fun j => a j + b j) ≤ len a + len b := by
  rw [len_eq_norm, len_eq_norm, len_eq_norm]; exact norm_add_le _ _

private lemma len_mono {a b : ι → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ j, ‖a j‖ ≤ c * ‖b j‖) : len a ≤ c * len b := by
  have h1 : sumSq a ≤ c ^ 2 * sumSq b := by
    rw [sumSq, sumSq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h j) 2
  calc len a ≤ √(c ^ 2 * sumSq b) := Real.sqrt_le_sqrt h1
    _ = c * len b := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, len]

private lemma norm_le_len (a : ι → ℂ) (j : ι) : ‖a j‖ ≤ len a := by
  rw [len, ← Real.sqrt_sq (norm_nonneg (a j)), ← normSq_eq_norm_sq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => normSq (a j)) (fun _ _ => normSq_nonneg _) (mem_univ j))

private lemma len_kick (s : ℝ) (w : ι → ℂ) (hw : len w ≤ 1) :
    len (fun j => Fluid.kick 0 s (fun j => 1 + w j) j - (1 + bend s w j)) ≤ (9 * s ^ 2 + 4 * |s|) * len w ^ 2 := by
  have hC : 0 ≤ 9 * s ^ 2 + 4 * |s| := by positivity
  have h0 : 0 ≤ len w := Real.sqrt_nonneg _
  refine (len_mono (c := (9 * s ^ 2 + 4 * |s|) * len w) (by positivity) fun j => ?_).trans (le_of_eq (by ring))
  have h1 := norm_le_len w j
  refine (kick_split s w j (h1.trans hw)).trans ?_
  calc (9 * s ^ 2 + 4 * |s|) * ‖w j‖ ^ 2 = (9 * s ^ 2 + 4 * |s|) * ‖w j‖ * ‖w j‖ := by ring
    _ ≤ _ := by gcongr

private lemma bend_le (s : ℝ) (w : ι → ℂ) : len (bend s w) ≤ (1 + 2 * |s|) * len w := by
  refine len_mono (by positivity) fun j => ?_
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
  have := mul_le_mul_of_nonneg_left (abs_re_le_norm (w j)) (show 0 ≤ 2 * |s| by positivity)
  linarith

/-- What the free flight `K` is on a grid: linear, no longer and no shorter, and nothing for the fluid at rest. -/
structure Flies (K : (ι → ℂ) → ι → ℂ) : Prop where
  add : ∀ a b, K (fun j => a j + b j) = fun j => K a j + K b j
  smul : ∀ (c : ℂ) a, K (fun j => c * a j) = fun j => c * K a j
  keeps : Keeps K
  still : K (fun _ => 1) = fun _ => 1

/-- **A step of any small wave.** The step of the code takes `1 + w` to `1 + bend (K (bend w))`, and what it does besides is at most a constant times the square
of the wave's length `√Σ|w|²`. Here `B = 1 + dt` and `C = 9dt²/4 + 2dt`. -/
theorem step_split {K : (ι → ℂ) → ι → ℂ} (hK : Flies K) {dt : ℝ} (hdt : 0 ≤ dt) (w : ι → ℂ) (hw : len w ≤ 1)
    (hw' : ((1 + dt) + (9 / 4 * dt ^ 2 + 2 * dt)) * len w ≤ 1) :
    len (fun j => Fluid.fluidStep 0 0 dt K (fun j => 1 + w j) j - (1 + bend (dt / 2) (K (bend (dt / 2) w)) j))
      ≤ ((1 + dt) * (9 / 4 * dt ^ 2 + 2 * dt) + (9 / 4 * dt ^ 2 + 2 * dt) * ((1 + dt) + (9 / 4 * dt ^ 2 + 2 * dt)) ^ 2) * len w ^ 2 := by
  set C := 9 / 4 * dt ^ 2 + 2 * dt with hCdef
  have hC : 0 ≤ C := by positivity
  have hs : |dt / 2| = dt / 2 := abs_of_nonneg (by linarith)
  have eC : 9 * (dt / 2) ^ 2 + 4 * |dt / 2| = C := by rw [hs, hCdef]; ring
  have eB : 1 + 2 * |dt / 2| = 1 + dt := by rw [hs]; ring
  have h0 : 0 ≤ len w := Real.sqrt_nonneg _
  have hlen : ∀ a, len (K a) = len a := fun a => by rw [len, len, hK.keeps]
  -- the first kick
  set r : ι → ℂ := fun j => Fluid.kick 0 (dt / 2) (fun j => 1 + w j) j - (1 + bend (dt / 2) w j) with hr
  have hr1 : len r ≤ C * len w ^ 2 := by have := len_kick (dt / 2) w hw; rwa [eC] at this
  set w1 : ι → ℂ := fun j => bend (dt / 2) w j + r j with hw1
  have hk1 : Fluid.kick 0 (dt / 2) (fun j => 1 + w j) = fun j => 1 + w1 j := by funext j; simp only [hw1, hr]; ring
  have hb1 : len w1 ≤ (1 + dt + C) * len w := by
    have h1 := bend_le (dt / 2) w
    rw [eB] at h1
    have h2 : C * len w ^ 2 ≤ C * len w := by rw [sq]; nlinarith [mul_nonneg hC h0]
    calc len w1 ≤ _ := len_add _ _
      _ ≤ (1 + dt) * len w + C * len w := by linarith
      _ = _ := by ring
  -- free flight and the second kick
  have hf : K (fun j => 1 + w1 j) = fun j => 1 + K w1 j := by rw [hK.add, hK.still]
  have hk2 := len_kick (dt / 2) (K w1) (by rw [hlen]; exact hb1.trans hw')
  rw [eC, hlen] at hk2
  have hsum : K w1 = fun j => K (bend (dt / 2) w) j + K r j := hK.add _ _
  have e : (fun j => Fluid.fluidStep 0 0 dt K (fun j => 1 + w j) j - (1 + bend (dt / 2) (K (bend (dt / 2) w)) j))
      = fun j => (Fluid.kick 0 (dt / 2) (fun j => 1 + K w1 j) j - (1 + bend (dt / 2) (K w1) j)) + bend (dt / 2) (K r) j := by
    funext j
    rw [Fluid.fluidStep, hk1, hf]
    simp only [bend, hsum]
    simp only [add_re]
    push_cast
    ring
  rw [e]
  have h3 := bend_le (dt / 2) (K r)
  rw [eB, hlen] at h3
  have h4 : len w1 ^ 2 ≤ ((1 + dt + C) * len w) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb1 2
  calc _ ≤ C * len w1 ^ 2 + (1 + dt) * len r := (len_add _ _).trans (add_le_add hk2 h3)
    _ ≤ C * ((1 + dt + C) * len w) ^ 2 + (1 + dt) * (C * len w ^ 2) := by gcongr
    _ = _ := by ring

/-- **The step is the matrix `ripple`** for a wave `c` that free flight turns by the phase `φ`. That is so for `(p + iq)·c`, and `c` real. -/
theorem ripple_is_step {K : (ι → ℂ) → ι → ℂ} (hK : Flies K) (φ dt : ℝ) (c : ι → ℝ) (hc : K (fun j => (c j : ℂ)) = fun j => cexp (-φ * I) * c j) (v : Fin 2 → ℝ) :
    bend (dt / 2) (K (bend (dt / 2) fun j => (v 0 + v 1 * I) * c j))
      = fun j => ((Fluid.ripple φ dt *ᵥ v) 0 + (Fluid.ripple φ dt *ᵥ v) 1 * I) * c j := by
  have h1 : bend (dt / 2) (fun j => (v 0 + v 1 * I) * c j) = fun j => (v 0 + (v 1 - dt * v 0) * I) * c j := by
    funext j
    have : ((v 0 + v 1 * I) * c j : ℂ).re = v 0 * c j := by simp
    rw [bend, this]; push_cast; ring
  have he : cexp (-φ * I) = Real.cos φ - Real.sin φ * I := by
    rw [exp_mul_I]; simp; ring
  rw [h1, hK.smul, hc]
  funext j
  have h2 : ((v 0 + (v 1 - dt * v 0) * I) * (cexp (-φ * I) * c j) : ℂ)
      = ((Real.cos φ * v 0 + Real.sin φ * (v 1 - dt * v 0) : ℝ) + (Real.cos φ * (v 1 - dt * v 0) - Real.sin φ * v 0 : ℝ) * I) * c j := by
    rw [he]; simp only [ofReal_add, ofReal_sub, ofReal_mul]; linear_combination (-(((Real.sin φ : ℝ) : ℂ) * (v 1 - dt * v 0)) * c j : ℂ) * I_sq
  have h3 : (((Real.cos φ * v 0 + Real.sin φ * (v 1 - dt * v 0) : ℝ) + (Real.cos φ * (v 1 - dt * v 0) - Real.sin φ * v 0 : ℝ) * I) * c j : ℂ).re
      = (Real.cos φ * v 0 + Real.sin φ * (v 1 - dt * v 0)) * c j := by simp [-ofReal_cos, -ofReal_sin]
  simp only [bend, h2, h3]
  rw [Fluid.ripple_eq]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, -ofReal_cos, -ofReal_sin]
  ring

/-- **The matrix is the derivative of the step** at the fluid at rest, in the direction of any wave `w`. -/
theorem step_slope {K : (ι → ℂ) → ι → ℂ} (hK : Flies K) {dt : ℝ} (hdt : 0 ≤ dt) (w : ι → ℂ) (j : ι) :
    HasDerivAt (fun ε : ℝ => Fluid.fluidStep 0 0 dt K (fun j => 1 + ε * w j) j) (bend (dt / 2) (K (bend (dt / 2) w)) j) 0 := by
  set B := (1 + dt) + (9 / 4 * dt ^ 2 + 2 * dt)
  set D := (1 + dt) * (9 / 4 * dt ^ 2 + 2 * dt) + (9 / 4 * dt ^ 2 + 2 * dt) * B ^ 2
  have hB : 0 < B := by positivity
  have hB1 : 1 ≤ B := by simp only [B]; nlinarith [sq_nonneg dt]
  have h0 : 0 ≤ len w := Real.sqrt_nonneg _
  have hlen : ∀ ε : ℝ, len (fun j => (ε : ℂ) * w j) ≤ |ε| * len w := fun ε => len_mono (abs_nonneg ε) fun j => by
    rw [norm_mul, norm_real, Real.norm_eq_abs]
  have hlin : ∀ ε : ℝ, bend (dt / 2) (K (bend (dt / 2) fun j => (ε : ℂ) * w j)) j = ε * bend (dt / 2) (K (bend (dt / 2) w)) j := fun ε => by
    have h1 : ∀ a : ι → ℂ, bend (dt / 2) (fun j => (ε : ℂ) * a j) = fun j => (ε : ℂ) * bend (dt / 2) a j := fun a => by
      funext j; simp only [bend, re_ofReal_mul]; push_cast; ring
    rw [h1, hK.smul, h1]
  have hrest : Fluid.fluidStep 0 0 dt K (fun _ : ι => (1 : ℂ)) j = 1 := by
    have hk : Fluid.kick 0 (dt / 2) (fun _ : ι => (1 : ℂ)) = fun _ => 1 := by funext j; simp [Fluid.kick, turn]
    rw [Fluid.fluidStep, hk, hK.still, hk]
  rw [hasDerivAt_iff_isLittleO]
  have hO : (fun ε : ℝ => Fluid.fluidStep 0 0 dt K (fun j => 1 + ε * w j) j - Fluid.fluidStep 0 0 dt K (fun j => 1 + (0 : ℝ) * w j) j
      - (ε - 0) • bend (dt / 2) (K (bend (dt / 2) w)) j) =O[𝓝 0] fun ε : ℝ => ε ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (D * len w ^ 2) ?_
    have hnear : ∀ᶠ ε : ℝ in 𝓝 0, |ε| < 1 / (B * (len w + 1)) := by
      have := (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 / (B * (len w + 1)) by rw [abs_zero]; positivity))
      exact this
    filter_upwards [hnear] with ε hε
    have h2 : |ε| * (B * (len w + 1)) < 1 := (lt_div_iff₀ (by positivity)).1 hε
    have h3 : B * (|ε| * len w) ≤ 1 := by nlinarith [mul_nonneg (abs_nonneg ε) hB.le]
    have h4 : |ε| * len w ≤ 1 := by nlinarith [mul_nonneg (abs_nonneg ε) h0]
    have h5 := step_split hK hdt (fun j => (ε : ℂ) * w j) ((hlen ε).trans h4) ((mul_le_mul_of_nonneg_left (hlen ε) hB.le).trans h3)
    have h6 := (norm_le_len _ j).trans h5
    simp only [hlin] at h6
    have h7 : Fluid.fluidStep 0 0 dt K (fun j => 1 + ((0 : ℝ) : ℂ) * w j) j = 1 := by simpa using hrest
    have hD : 0 ≤ D := by positivity
    rw [h7, sub_zero, real_smul, sub_sub, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ε)]
    refine h6.trans ?_
    calc D * len (fun j => (ε : ℂ) * w j) ^ 2 ≤ D * (|ε| * len w) ^ 2 := by gcongr; exacts [Real.sqrt_nonneg _, hlen ε]
      _ = _ := by rw [mul_pow, sq_abs]; ring
  refine hO.trans_isLittleO ?_
  simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (n := 2) (by norm_num)

end Grid

/-! ### The waves of the grid -/

section Modes

variable {a b : ℕ}

private lemma dft_lin {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) (m : Fin n) :
    dft (fun j => x j + y j) m = dft x m + dft y m ∧ dft (fun j => c * x j) m = c * dft x m := by
  constructor
  · simp only [dft, add_mul, Finset.sum_add_distrib]
  · simp only [dft, Finset.mul_sum, mul_assoc]

private lemma idft_lin {n : ℕ} (c : ℂ) (x y : Fin n → ℂ) (m : Fin n) :
    idft (fun j => x j + y j) m = idft x m + idft y m ∧ idft (fun j => c * x j) m = c * idft x m := by
  constructor
  · simp only [idft, add_mul, Finset.sum_add_distrib, mul_add]
  · simp only [idft, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

private lemma flight_add (θ : Fin a → ℝ) (η : Fin b → ℝ) (x y : Fin a × Fin b → ℂ) :
    kinetic2D θ η (fun j => x j + y j) = fun j => kinetic2D θ η x j + kinetic2D θ η y j := by
  have h1 : fwdX (fun j => x j + y j) = fun j => fwdX x j + fwdX y j := funext fun q => (dft_lin 0 _ _ q.1).1
  have h2 : ∀ x y : Fin a × Fin b → ℂ, fwdY (fun j => x j + y j) = fun j => fwdY x j + fwdY y j := fun x y => funext fun q => (dft_lin 0 _ _ q.2).1
  have h3 : ∀ x y : Fin a × Fin b → ℂ, invY (fun j => x j + y j) = fun j => invY x j + invY y j := fun x y => funext fun q => (idft_lin 0 _ _ q.2).1
  have h4 : ∀ x y : Fin a × Fin b → ℂ, invX (fun j => x j + y j) = fun j => invX x j + invX y j := fun x y => funext fun q => (idft_lin 0 _ _ q.1).1
  have h5 : ∀ (ϑ : Fin a × Fin b → ℝ) (x y : Fin a × Fin b → ℂ), turn ϑ (fun j => x j + y j) = fun j => turn ϑ x j + turn ϑ y j :=
    fun ϑ x y => funext fun q => by simp only [turn]; ring
  simp only [kinetic2D, h1, h2, h5, h3, h4]

private lemma flight_smul (θ : Fin a → ℝ) (η : Fin b → ℝ) (c : ℂ) (x : Fin a × Fin b → ℂ) :
    kinetic2D θ η (fun j => c * x j) = fun j => c * kinetic2D θ η x j := by
  have h1 : fwdX (fun j => c * x j) = fun j => c * fwdX x j := funext fun q => (dft_lin c _ (fun _ => 0) q.1).2
  have h2 : ∀ x : Fin a × Fin b → ℂ, fwdY (fun j => c * x j) = fun j => c * fwdY x j := fun x => funext fun q => (dft_lin c _ (fun _ => 0) q.2).2
  have h3 : ∀ x : Fin a × Fin b → ℂ, invY (fun j => c * x j) = fun j => c * invY x j := fun x => funext fun q => (idft_lin c _ (fun _ => 0) q.2).2
  have h4 : ∀ x : Fin a × Fin b → ℂ, invX (fun j => c * x j) = fun j => c * invX x j := fun x => funext fun q => (idft_lin c _ (fun _ => 0) q.1).2
  have h5 : ∀ (ϑ : Fin a × Fin b → ℝ) (x : Fin a × Fin b → ℂ), turn ϑ (fun j => c * x j) = fun j => c * turn ϑ x j :=
    fun ϑ x => funext fun q => by simp only [turn]; ring
  simp only [kinetic2D, h1, h2, h5, h3, h4]

/-- A travelling wave of the grid, in the bin `(p, r)` of its transform. -/
noncomputable def mode (p : Fin a) (r : Fin b) (q : Fin a × Fin b) : ℂ :=
  cexp (2 * Real.pi * I * (q.1 : ℕ) * (p : ℕ) / a) * cexp (2 * Real.pi * I * (q.2 : ℕ) * (r : ℕ) / b)

private lemma idft_spike {n : ℕ} (p : Fin n) (c : ℂ) (j : Fin n) :
    idft (fun m => if m = p then n * c else 0) j = c * cexp (2 * Real.pi * I * (j : ℕ) * (p : ℕ) / n) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos p).ne'
  simp only [idft, ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true]
  field_simp

/-- Free flight turns each travelling wave by the angle of its bin. -/
theorem flight_mode (θ : Fin a → ℝ) (η : Fin b → ℝ) (p : Fin a) (r : Fin b) :
    kinetic2D θ η (mode p r) = fun q => cexp ((θ p + η r : ℝ) * I) * mode p r q := by
  set δ : Fin a × Fin b → ℂ := fun q => if q = (p, r) then a * b else 0 with hδ
  have h1 : invX (invY δ) = mode p r := by
    have hY : invY δ = fun q => if q.1 = p then a * cexp (2 * Real.pi * I * (q.2 : ℕ) * (r : ℕ) / b) else 0 := by
      funext q
      by_cases h : q.1 = p
      · have : (fun j => δ (q.1, j)) = fun j => if j = r then (b : ℂ) * a else 0 := by
          funext j; simp only [hδ, Prod.mk.injEq, h, true_and, mul_comm]
        rw [invY, this, idft_spike]; simp only [h, ite_true]
      · have : (fun j => δ (q.1, j)) = fun _ => 0 := by funext j; simp [hδ, h]
        rw [invY, this]; simp [idft, h]
    funext q
    have := idft_spike p (cexp (2 * Real.pi * I * (q.2 : ℕ) * (r : ℕ) / b)) q.1
    rw [hY, invX, mode, this, mul_comm]
  have h2 : fwdY (fwdX (mode p r)) = δ := by rw [← h1, fwdX_invX, fwdY_invY]
  have h3 : turn (fun q => θ q.1 + η q.2) δ = fun q => cexp ((θ p + η r : ℝ) * I) * δ q := by
    funext q
    by_cases h : q = (p, r)
    · rw [h]; simp only [turn]
    · simp [turn, hδ, h]
  have h4 : invX (invY fun q => cexp ((θ p + η r : ℝ) * I) * δ q) = fun q => cexp ((θ p + η r : ℝ) * I) * invX (invY δ) q := by
    have e3 : invY (fun q => cexp ((θ p + η r : ℝ) * I) * δ q) = fun j => cexp ((θ p + η r : ℝ) * I) * invY δ j :=
      funext fun q => (idft_lin _ _ (fun _ => 0) q.2).2
    rw [e3]
    exact funext fun q => (idft_lin _ _ (fun _ => 0) q.1).2
  rw [kinetic2D, h2, h3, h4, h1]

/-- The bin of the wave that runs the other way. -/
def other {n : ℕ} (p : Fin n) : Fin n := ⟨(n - p) % n, Nat.mod_lt _ (Fin.pos p)⟩

/-- It has the same energy. The wave two points long is its own opposite. -/
lemma freq_other {n : ℕ} (p : Fin n) : (freq n (other p : Fin n) : ℝ) ^ 2 = (freq n p : ℝ) ^ 2 := by
  have h : freq n (other p : Fin n) = -freq n p ∨ freq n (other p : Fin n) = freq n p := by
    have hp := p.isLt
    simp only [other]
    rcases Nat.eq_zero_or_pos (p : ℕ) with h0 | h0
    · right; rw [h0]; simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      unfold freq
      split_ifs <;> omega
  rcases h with h | h <;> rw [h]
  push_cast; ring

/-- The root of unity of the other bin is the conjugate one. -/
lemma root_other {n : ℕ} (p j : Fin n) :
    cexp (2 * Real.pi * I * (j : ℕ) * ((other p : Fin n) : ℕ) / n) = cexp (-(2 * Real.pi * I * (j : ℕ) * (p : ℕ) / n)) := by
  have hn : n ≠ 0 := (Fin.pos p).ne'
  have hd : (n : ℤ) ∣ ((j : ℕ) : ℤ) * ((other p : Fin n) : ℕ) - -(((j : ℕ) : ℤ) * (p : ℕ)) := by
    have h1 : (n : ℤ) ∣ ((other p : Fin n) : ℕ) + (p : ℕ) := by
      have hp := p.isLt
      simp only [other]
      rcases Nat.eq_zero_or_pos (p : ℕ) with h0 | h0
      · rw [h0]; simp
      · rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨1, by omega⟩
    have := h1.mul_left ((j : ℕ) : ℤ)
    convert this using 1; ring
  have := exp_two_pi_congr hn hd
  push_cast at this
  rw [show 2 * (Real.pi : ℂ) * I * (j : ℕ) * ((other p : Fin n) : ℕ) / n = 2 * Real.pi * I * ((j : ℕ) * ((other p : Fin n) : ℕ)) / n by ring, this]
  congr 1; ring

/-- A standing wave of the grid. -/
noncomputable def gridWave (p : Fin a) (r : Fin b) (q : Fin a × Fin b) : ℝ :=
  Real.cos (2 * Real.pi * ((q.1 : ℕ) * (p : ℕ) / a + (q.2 : ℕ) * (r : ℕ) / b))

lemma gridWave_eq (p : Fin a) (r : Fin b) (q : Fin a × Fin b) : (gridWave p r q : ℂ) = 1 / 2 * mode p r q + 1 / 2 * mode (other p) (other r) q := by
  rw [mode, mode, root_other, root_other, ← exp_add, ← exp_add, gridWave, ofReal_cos, Complex.cos]
  push_cast
  rw [show ∀ x y : ℂ, 1 / 2 * x + 1 / 2 * y = (x + y) / 2 by intros; ring]
  congr 3 <;> ring

/-- Free flight of the code, in the units of the fluid: each bin turns by `−k²dt/2`. -/
noncomputable def flight (gx gy : Grid) (dt : ℝ) : (Fin gx.n × Fin gy.n → ℂ) → Fin gx.n × Fin gy.n → ℂ :=
  kinetic2D (gx.kineticAngle 1 1 dt) (gy.kineticAngle 1 1 dt)

theorem flight_flies (gx gy : Grid) (dt : ℝ) : Flies (flight gx gy dt) := by
  refine ⟨flight_add _ _, flight_smul _ _, kinetic2D_keeps _ _, ?_⟩
  have h := flight_mode (gx.kineticAngle 1 1 dt) (gy.kineticAngle 1 1 dt) ⟨0, gx.n_pos⟩ ⟨0, gy.n_pos⟩
  have e : mode (⟨0, gx.n_pos⟩ : Fin gx.n) (⟨0, gy.n_pos⟩ : Fin gy.n) = fun _ => 1 := by funext q; simp [mode]
  have f0 : ∀ n, 0 < n → freq n 0 = 0 := fun n hn => by unfold freq; split_ifs <;> omega
  rw [e] at h
  rw [flight, h]
  funext q
  simp [Grid.kineticAngle, f0 _ gx.n_pos, f0 _ gy.n_pos]

/-- The phase by which free flight turns a wave of the grid in a step. -/
noncomputable def phase (gx gy : Grid) (dt : ℝ) (p : Fin gx.n) (r : Fin gy.n) : ℝ :=
  ((freq gx.n p * gx.dk) ^ 2 + (freq gy.n r * gy.dk) ^ 2) * dt / 2

theorem flight_wave (gx gy : Grid) (dt : ℝ) (p : Fin gx.n) (r : Fin gy.n) :
    flight gx gy dt (fun q => (gridWave p r q : ℂ)) = fun q => cexp (-phase gx gy dt p r * I) * gridWave p r q := by
  have hF := flight_flies gx gy dt
  have e : (fun q => (gridWave p r q : ℂ)) = fun q => 1 / 2 * mode p r q + 1 / 2 * mode (other p) (other r) q := funext (gridWave_eq p r)
  have hθ : ∀ (g : Grid) (p : Fin g.n), g.kineticAngle 1 1 dt (other p) = g.kineticAngle 1 1 dt p := fun g p => by
    simp only [Grid.kineticAngle, mul_pow, freq_other]
  have hp : ((gx.kineticAngle 1 1 dt p + gy.kineticAngle 1 1 dt r : ℝ) : ℂ) = -phase gx gy dt p r := by
    simp only [Grid.kineticAngle, phase]; push_cast; ring
  rw [e, hF.add, hF.smul, hF.smul, flight, flight_mode, flight_mode, hθ, hθ, hp]
  funext q
  rw [gridWave_eq]
  ring

/-- **What a step of the code does to a small wave of the grid.** From `1 + (p + iq)·cos` it makes `1 + (p' + iq')·cos` with `(p', q') = ripple φ dt·(p, q)`, to
within
a constant times the square of the wave's length. -/
theorem wave_step (gx gy : Grid) {dt : ℝ} (hdt : 0 ≤ dt) (p : Fin gx.n) (r : Fin gy.n) (v : Fin 2 → ℝ)
    (hw : ((1 + dt) + (9 / 4 * dt ^ 2 + 2 * dt)) * len (fun q => (v 0 + v 1 * I) * gridWave p r q) ≤ 1) :
    let v' := Fluid.ripple (phase gx gy dt p r) dt *ᵥ v
    len (fun q => Fluid.fluidStep 0 0 dt (flight gx gy dt) (fun q => 1 + (v 0 + v 1 * I) * gridWave p r q) q - (1 + (v' 0 + v' 1 * I) * gridWave p r q))
      ≤ ((1 + dt) * (9 / 4 * dt ^ 2 + 2 * dt) + (9 / 4 * dt ^ 2 + 2 * dt) * ((1 + dt) + (9 / 4 * dt ^ 2 + 2 * dt)) ^ 2)
        * len (fun q => (v 0 + v 1 * I) * gridWave p r q) ^ 2 := by
  intro v'
  have h0 : 0 ≤ len (fun q => (v 0 + v 1 * I) * gridWave p r q) := Real.sqrt_nonneg _
  have h1 : len (fun q => (v 0 + v 1 * I) * gridWave p r q) ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ dt + (9 / 4 * dt ^ 2 + 2 * dt) by positivity) h0]
  have h := step_split (flight_flies gx gy dt) hdt _ h1 hw
  rw [ripple_is_step (flight_flies gx gy dt) (phase gx gy dt p r) dt (gridWave p r) (flight_wave gx gy dt p r) v] at h
  exact h

end Modes

end QMKitChecks.SmallWaves
