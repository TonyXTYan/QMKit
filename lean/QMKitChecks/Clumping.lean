/-
How matter clumps in a universe that grows: the equations of `demos/parts/clumping.js`, for the lab of universes.
-/
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clumping

`a` is the size of the universe, `H` how fast it grows as a share of itself, and `l`, `m`, `e` are the shares of light, matter and empty space, so `H² = l/a⁴ + m/a³ + e` in units of today's rate.

* `rate_now`, `rate_drag` : the rate is 1 today, and the brake `2 + (ln H)′` in `grown`. `equal` : light and matter weigh the same at `a = l/m`.
* `age_right` : with matter and empty space alone the age is `2/(3√e) arsinh √(e a³/m)`, which is what `age` adds up in steps of `√a` (`age_steps`).
* `in_log` : **the equation for faint ripples** in time, `δ¨ + 2Hδ˙ = 3/2 (m/a³) δ`, is the one of `grown` in `ln a`.
* `beside_light` : dark matter alone grows as `1 + 3a/2a₌` while there is light. `alone` : with matter alone and a share `f` of it that can move, as `a^p` with `p(p + ½) = 3/2 f`, below 1 if `f` is.
* `sheets_push`, `sheets_move` : **why a flat box is right for faint ripples.** Matter that starts even and moves by `Dψ` along one direction is pushed by exactly `C D ψ`, however large that is, until two sheets
  meet. So `D` obeys the equation of a faint ripple, in one dimension as in three.
* `sound_speed` : light with gas in it carries sound at `c/√(3(1 + R))`. `swing` : how fast a ripple of sound changes with `ln a`, as `swinging` starts the gas.
* `ball_wave` : the mean of a wave over a ball, by which σ₈ is measured.
* `hat_weights`, `hat_wave` : each particle is spread over four points, all of it, and that blurs a wave by `(sin q/q)²` along each axis, twice, which `sharp` puts right.
* `both_forces` : one transform for both parts of the force. `none_pushed` : **no particle pushes itself, and together they stay where they are**, as each is pushed as it was spread.
* `waves_lumpy` : the size that a wave of the first ripples has to have in the flat box, for the strength `Δ²` that it has in space.

The shape of the first ripples (`transfer`), where sound fades (`smooth`) and the measured shares are fits and measurements by others. How well the steps in time and the mesh follow the equation is tested.
-/

namespace QMKitChecks.Clumping

open Real Filter Topology MeasureTheory intervalIntegral

/-! ### The universe as a whole -/

/-- The square of `rate`. -/
noncomputable def square (l m e a : ℝ) : ℝ := l / a ^ 4 + m / a ^ 3 + e

theorem rate_now {l m e : ℝ} (h : e = 1 - m - l) : square l m e 1 = 1 := by rw [square, h]; ring

theorem equal {l m a : ℝ} (hm : 0 < m) (ha : 0 < a) : l / a ^ 4 = m / a ^ 3 ↔ a = l / m := by
  rw [div_eq_div_iff (by positivity) (by positivity), eq_div_iff hm.ne']
  constructor
  · intro h
    have : a ^ 3 ≠ 0 := by positivity
    apply mul_right_cancel₀ this; linear_combination -h
  · intro h; rw [← h]; ring

lemma square_deriv (l m e : ℝ) {a : ℝ} (ha : a ≠ 0) : HasDerivAt (square l m e) ((-4 * l / a ^ 4 - 3 * m / a ^ 3) / a) a := by
  have h1 : HasDerivAt (fun a : ℝ => l / a ^ 4) (-4 * l / a ^ 5) a := by
    refine ((hasDerivAt_const a l).div (hasDerivAt_pow 4 a) (by positivity)).congr_deriv ?_
    field_simp; push_cast; ring
  have h2 : HasDerivAt (fun a : ℝ => m / a ^ 3) (-3 * m / a ^ 4) a := by
    refine ((hasDerivAt_const a m).div (hasDerivAt_pow 3 a) (by positivity)).congr_deriv ?_
    field_simp; push_cast; ring
  refine ((h1.add h2).add_const e).congr_deriv ?_
  field_simp
  ring

/-- The change of `ln H` with `ln a`. The code's `drag` is this and 2. -/
noncomputable def brake (l m e a : ℝ) : ℝ := (-4 * l / a ^ 4 - 3 * m / a ^ 3) / (2 * square l m e a)

theorem rate_drag {l m e u : ℝ} (h : 0 < square l m e (exp u)) : HasDerivAt (fun u => log (√(square l m e (exp u)))) (brake l m e (exp u)) u := by
  have h1 := (square_deriv l m e (exp_pos u).ne').comp u (hasDerivAt_exp u)
  have h2 := (h1.sqrt h.ne').log (sqrt_pos.2 h).ne'
  refine h2.congr_deriv ?_
  have s : √(square l m e (exp u)) * √(square l m e (exp u)) = square l m e (exp u) := mul_self_sqrt h.le
  have s0 := (sqrt_pos.2 h).ne'
  rw [brake, div_mul_cancel₀ _ (exp_pos u).ne', div_div]
  congr 1
  simp only [Function.comp]
  linear_combination 2 * s

/-- **The age of a universe** with matter and empty space: `da/(aH)` is its change. -/
theorem age_right {m e a : ℝ} (hm : 0 < m) (he : 0 < e) (ha : 0 < a) :
    HasDerivAt (fun a => 2 / (3 * √e) * arsinh √(e / m * a ^ 3)) (1 / (a * √(square 0 m e a))) a := by
  have p : 0 < e / m * a ^ 3 := by positivity
  have h1 : HasDerivAt (fun a : ℝ => e / m * a ^ 3) (e / m * (3 * a ^ 2)) a := by simpa using (hasDerivAt_pow 3 a).const_mul (e / m)
  refine (((h1.sqrt p.ne').arsinh).const_mul (2 / (3 * √e))).congr_deriv ?_
  have s1 : 1 + √(e / m * a ^ 3) ^ 2 = a ^ 3 / m * square 0 m e a := by rw [sq_sqrt p.le, square]; field_simp; ring
  have q : 0 < square 0 m e a := by rw [square]; positivity
  have s2 : √(e / m * a ^ 3) = √e * √(a ^ 3 / m) := by rw [← sqrt_mul he.le]; congr 1; field_simp
  rw [s1, sqrt_mul (by positivity), s2]
  have r : √(a ^ 3 / m) * √(a ^ 3 / m) = a ^ 3 / m := mul_self_sqrt (by positivity)
  have r0 : √(a ^ 3 / m) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
  have e0 : √e * √e = e := mul_self_sqrt he.le
  have e1 : √e ≠ 0 := (sqrt_pos.2 he).ne'
  have q0 : √(square 0 m e a) ≠ 0 := (sqrt_pos.2 q).ne'
  rw [smul_eq_mul]
  field_simp
  have r' : √(a ^ 3 / m) ^ 2 = a ^ 3 / m := by rw [pow_two]; exact r
  have e' : √e ^ 2 = e := by rw [pow_two]; exact e0
  rw [r', e']
  field_simp

/-- In steps of `s = √a`, `da/(aH)` is `2s/(s²H) ds`, as in `age`. -/
theorem age_steps {T H : ℝ → ℝ} {s : ℝ} (hs : 0 < s) (h : HasDerivAt T (1 / (s ^ 2 * H (s ^ 2))) (s ^ 2)) : HasDerivAt (fun s => T (s ^ 2)) (2 * s / (s * s * H (s * s))) s := by
  refine (h.comp s (hasDerivAt_pow 2 s)).congr_deriv ?_
  rw [← pow_two]; push_cast; field_simp

/-! ### Faint ripples -/

/-- **From time to `ln a`.** If the ripple `δ(t) = D(ln a)` obeys Newton's law in a universe that grows, `δ¨ + 2Hδ˙ = 3/2 (m/a³) δ`, then `D` obeys the equation of `grown`, and the other way round. -/
theorem in_log {a D D' : ℝ → ℝ} {l m e t D'' : ℝ} (ha : ∀ t, 0 < a t) (hq : ∀ t, 0 < square l m e (a t)) (grow : ∀ t, HasDerivAt a (a t * √(square l m e (a t))) t)
    (h1 : ∀ u, HasDerivAt D (D' u) u) (h2 : HasDerivAt D' D'' (log (a t))) :
    let δ := fun t => D (log (a t))
    deriv (deriv δ) t + 2 * √(square l m e (a t)) * deriv δ t = 3 / 2 * (m / a t ^ 3) * δ t ↔
      D'' + (2 + brake l m e (a t)) * D' (log (a t)) = 3 / 2 * m / (a t ^ 3 * square l m e (a t)) * D (log (a t)) := by
  intro δ
  have dlog (t) : HasDerivAt (fun t => log (a t)) (√(square l m e (a t))) t := by
    refine ((grow t).log (ha t).ne').congr_deriv ?_
    rw [mul_div_cancel_left₀ _ (ha t).ne']
  have d1 : deriv δ = fun t => D' (log (a t)) * √(square l m e (a t)) := by funext t; exact ((h1 _).comp t (dlog t)).deriv
  have dH : HasDerivAt (fun t => √(square l m e (a t))) (brake l m e (a t) * square l m e (a t)) t := by
    have c := (square_deriv l m e (ha t).ne').comp t (grow t)
    refine (c.sqrt (hq t).ne').congr_deriv ?_
    have s := (sqrt_pos.2 (hq t)).ne'
    have h0 := (hq t).ne'
    have a0 := (ha t).ne'
    simp only [Function.comp, brake]
    field_simp
  have d2 : deriv (deriv δ) t = D'' * square l m e (a t) + D' (log (a t)) * (brake l m e (a t) * square l m e (a t)) := by
    rw [d1]
    refine ((h2.comp t (dlog t)).mul dH).deriv.trans ?_
    have s : √(square l m e (a t)) * √(square l m e (a t)) = square l m e (a t) := mul_self_sqrt (hq t).le
    simp only [Function.comp]
    linear_combination D'' * s
  rw [d2, d1]
  have s : √(square l m e (a t)) * √(square l m e (a t)) = square l m e (a t) := mul_self_sqrt (hq t).le
  have h0 := (hq t).ne'
  have a0 := (ha t).ne'
  have left : D'' * square l m e (a t) + D' (log (a t)) * (brake l m e (a t) * square l m e (a t)) + 2 * √(square l m e (a t)) * (D' (log (a t)) * √(square l m e (a t))) =
      (D'' + (2 + brake l m e (a t)) * D' (log (a t))) * square l m e (a t) := by linear_combination 2 * D' (log (a t)) * s
  have right : 3 / 2 * (m / a t ^ 3) * δ t = 3 / 2 * m / (a t ^ 3 * square l m e (a t)) * D (log (a t)) * square l m e (a t) := by simp only [δ]; field_simp
  rw [left, right]
  exact mul_left_inj' h0

/-- **Dark matter beside light**: without empty space, `1 + 3a/2a₌` with `a₌ = l/m` solves the equation. Its change with `ln a` is `3a/2a₌`, and that of this the same again. -/
theorem beside_light {l m u : ℝ} (hl : 0 < l) (hm : 0 < m) :
    let y := fun u => 3 / 2 * exp u / (l / m)
    HasDerivAt (fun u => 1 + y u) (y u) u ∧ HasDerivAt y (y u) u ∧
      y u + (2 + brake l m 0 (exp u)) * y u = 3 / 2 * m / (exp u ^ 3 * square l m 0 (exp u)) * (1 + y u) := by
  intro y
  have d : HasDerivAt y (y u) u := ((hasDerivAt_exp u).const_mul (3 / 2)).div_const (l / m)
  refine ⟨d.const_add 1, d, ?_⟩
  have h := exp_pos u
  simp only [y, brake, square]
  field_simp
  ring

/-- **Matter alone**, of which the share `f` can move: `a^p` solves it exactly if `p² + p/2 = 3f/2`. -/
theorem alone {m f p u : ℝ} (hm : 0 < m) :
    p * p * exp (p * u) + (2 + brake 0 m 0 (exp u)) * (p * exp (p * u)) = 3 / 2 * (f * m) / (exp u ^ 3 * square 0 m 0 (exp u)) * exp (p * u) ↔ p ^ 2 + p / 2 = 3 / 2 * f := by
  have h := exp_pos u
  have b : brake 0 m 0 (exp u) = -3 / 2 := by simp only [brake, square]; field_simp; ring
  have c : 3 / 2 * (f * m) / (exp u ^ 3 * square 0 m 0 (exp u)) = 3 / 2 * f := by simp only [square]; field_simp; ring
  rw [b, c]
  have : p * p * exp (p * u) + (2 + -3 / 2) * (p * exp (p * u)) = (p ^ 2 + p / 2) * exp (p * u) := by ring
  rw [this]
  exact mul_left_inj' (exp_pos _).ne'

/-- So a universe in which only the gas pulls grows its ripples as `a`, and one in which some of the matter is held grows them more slowly. -/
theorem alone_slower {f p : ℝ} (hp : 0 < p) (h : p ^ 2 + p / 2 = 3 / 2 * f) : (f = 1 ↔ p = 1) ∧ (f < 1 ↔ p < 1) := by
  constructor <;> constructor <;> intro k <;> nlinarith

/-! ### Sheets -/

/-- **The push on sheets of matter.** `x(q) = q + Dψ(q)` is where the sheet from `q` is. What it weighs is kept, so the density there is `1/x'`, and by Poisson's equation the slope of `φ` obeys
`(φ')' = C (ρ − 1)`. Then the slope at the sheet is `−C D ψ(q)`, but for a constant: no matter how close the sheets have come, only the way that this one has made counts. -/
theorem sheets_push {ψ ψ' g ρ : ℝ → ℝ} {C D : ℝ} (hψ : ∀ q, HasDerivAt ψ (ψ' q) q) (order : ∀ q, 1 + D * ψ' q ≠ 0) (kept : ∀ q, ρ (q + D * ψ q) = 1 / (1 + D * ψ' q))
    (poisson : ∀ x, HasDerivAt g (C * (ρ x - 1)) x) (q r : ℝ) : g (q + D * ψ q) + C * D * ψ q = g (r + D * ψ r) + C * D * ψ r := by
  have d (q) : HasDerivAt (fun q => g (q + D * ψ q) + C * D * ψ q) 0 q := by
    have x : HasDerivAt (fun q => q + D * ψ q) (1 + D * ψ' q) q := (hasDerivAt_id q).add ((hψ q).const_mul D)
    refine (((poisson _).comp q x).add ((hψ q).const_mul (C * D))).congr_deriv ?_
    rw [kept]; have := order q; field_simp; ring
  exact is_const_of_deriv_eq_zero (fun q => (d q).differentiableAt) (fun q => (d q).deriv) q r

/-- **So they move as faint ripples grow**: with `p = a²ẋ` and `ṗ = −∇φ`, the law `(a² Ḋ)˙ = C D` for the way that they have made, with `C = 3/2 m/a`, is `D¨ + 2HḊ = 3/2 (m/a³) D`. -/
theorem sheets_move {a D : ℝ → ℝ} {m H t D1 D2 : ℝ} (ha : 0 < a t) (grow : HasDerivAt a (a t * H) t) (h2 : HasDerivAt (deriv D) D2 t) (h1 : deriv D t = D1) :
    deriv (fun t => a t ^ 2 * deriv D t) t = 3 / 2 * m / a t * D t ↔ D2 + 2 * H * D1 = 3 / 2 * (m / a t ^ 3) * D t := by
  have d := ((grow.pow 2).mul h2).deriv
  have e : deriv (fun t => a t ^ 2 * deriv D t) t = a t ^ 2 * (D2 + 2 * H * D1) := by
    refine d.trans ?_
    simp only [h1, Pi.pow_apply]; push_cast; ring
  rw [e]
  have r : 3 / 2 * m / a t * D t = a t ^ 2 * (3 / 2 * (m / a t ^ 3) * D t) := by field_simp
  rw [r]
  exact mul_right_inj' (by positivity)

/-! ### Sound before there were atoms -/

/-- **The speed of sound** in light that carries gas along: a squeeze by `δ` makes the light's energy rise by `4/3 δ` and the gas's by `δ`, and only light has pressure, a third of its energy. The square of the
speed is the rise of the pressure for that of the energy, and `R = 3ρ_b/4ρ_γ` as in `heavy`. -/
theorem sound_speed {ργ ρb δ : ℝ} (h : 0 < ργ) (hb : 0 ≤ ρb) (hδ : δ ≠ 0) : ργ * (4 / 3 * δ) / 3 / (ργ * (4 / 3 * δ) + ρb * δ) = 1 / (3 * (1 + 3 * ρb / (4 * ργ))) := by
  have : 4 * ργ + 3 * ρb ≠ 0 := by positivity
  have h2 : ργ * (4 / 3 * δ) + ρb * δ = δ * (4 * ργ + 3 * ρb) / 3 := by ring
  rw [h2]; field_simp

/-- **How a ripple of sound changes** with `ln a`, if its way `r` grows by the speed `c` for each unit of `∫dt/a`, which is `1/(aH)` for one of `ln a`. That is `growth` in `swinging`, for `A = 3 fade`. -/
theorem swing {r : ℝ → ℝ} {A k c a H u : ℝ} (hr : HasDerivAt r (c / (a * H)) u) : HasDerivAt (fun u => A * cos (k * r u)) (-A * k * c * sin (k * r u) / (a * H)) u := by
  refine (((hr.const_mul k).cos).const_mul A).congr_deriv ?_
  ring

/-! ### Balls, points and waves -/

/-- **The mean of a wave over a ball**: `sin(xs)/(xs)` is its mean over the shell at the share `s` of the radius, which weighs `3s² ds`. -/
theorem ball_wave {x : ℝ} (hx : x ≠ 0) : ∫ s in (0 : ℝ)..1, 3 * s ^ 2 * (sin (x * s) / (x * s)) = 3 * (sin x - x * cos x) / x ^ 3 := by
  have d (s : ℝ) : HasDerivAt (fun s => 3 * (sin (x * s) - x * s * cos (x * s)) / x ^ 3) (3 * s ^ 2 * (sin (x * s) / (x * s))) s := by
    have h : HasDerivAt (fun s => x * s) x s := by simpa using (hasDerivAt_id s).const_mul x
    refine (((h.sin.sub (h.mul h.cos)).const_mul 3).div_const (x ^ 3)).congr_deriv ?_
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · field_simp; ring
  have c : Continuous fun s : ℝ => 3 * s ^ 2 * (sin (x * s) / (x * s)) := by
    have : (fun s : ℝ => 3 * s ^ 2 * (sin (x * s) / (x * s))) = fun s => 3 * s * sin (x * s) / x := by
      funext s
      rcases eq_or_ne s 0 with rfl | hs
      · simp
      · field_simp
    rw [this]; fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => d s) (c.intervalIntegrable _ _)]
  simp

/-- What a particle at the shares `x` and `y` of a cell gives to the four points around it is all there is, and its middle is where the particle is. -/
theorem hat_weights (x y : ℝ) : (1 - x) * (1 - y) + x * (1 - y) + (1 - x) * y + x * y = 1 ∧ x * (1 - y) + x * y = x ∧ (1 - x) * y + x * y = y := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **What spreading does to a wave**: the share `1 − |x|` for a point `x` away makes a wave smaller by `(sin q/q)²`, where `2q` is its phase from one point to the next. -/
theorem hat_wave {q : ℝ} (hq : q ≠ 0) : 2 * ∫ x in (0 : ℝ)..1, (1 - x) * cos (2 * q * x) = (sin q / q) ^ 2 := by
  have d (x : ℝ) : HasDerivAt (fun x => (1 - x) * sin (2 * q * x) / (2 * q) - cos (2 * q * x) / (2 * q) ^ 2) ((1 - x) * cos (2 * q * x)) x := by
    have h : HasDerivAt (fun x => 2 * q * x) (2 * q) x := by simpa using (hasDerivAt_id x).const_mul (2 * q)
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    refine (((h1.mul h.sin).div_const (2 * q)).sub (h.cos.div_const ((2 * q) ^ 2))).congr_deriv ?_
    field_simp; ring
  have c : Continuous fun x : ℝ => (1 - x) * cos (2 * q * x) := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => d x) (c.intervalIntegrable _ _)]
  have h2 : cos (2 * q * 1) = 1 - 2 * sin q ^ 2 := by rw [mul_one, cos_two_mul, cos_sq']; ring
  rw [h2]
  simp
  field_simp
  ring

/-- **Both parts of the force in one go**: `re` and `im` in `#pull` are the real and imaginary part of `i(k_x + i k_y) δ s`, so the real part of what comes back is the push along x and the other that along y. -/
theorem both_forces (a b kx ky : ℝ) : (⟨-kx * b - ky * a, kx * a - ky * b⟩ : ℂ) = Complex.I * (kx + Complex.I * ky) * (a + Complex.I * b) := by
  apply Complex.ext <;> simp <;> ring

/-- And that is `−∇φ`, for `−k²φ = δ`: the slope along x of a wave is `i k_x` times it. -/
theorem force_right (kx k2 : ℝ) (φ δ : ℂ) (hk : k2 ≠ 0) (h : -(k2 : ℂ) * φ = δ) : -(Complex.I * kx * φ) = Complex.I * kx * δ / k2 := by
  have : (k2 : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [← h]; field_simp

/-- **Nothing pushes itself.** `w p x` is the share of the particle `p` on the point `x`, for spreading and for reading alike, and `K x y` the push at `x` from what lies on `y`. If the push there and back is
opposite, as `−∇φ` is, all pushes together are 0, and so is that of a particle on itself. -/
theorem none_pushed {P X : Type*} [Fintype X] (w : P → X → ℝ) (K : X → X → ℝ) (odd : ∀ x y, K x y = -K y x) :
    (∀ p, ∑ x, ∑ y, w p x * K x y * w p y = 0) ∧ ∀ s : Finset P, ∑ p ∈ s, ∑ q ∈ s, ∑ x, ∑ y, w p x * K x y * w q y = 0 := by
  have swap (p q : P) : ∑ x, ∑ y, w p x * K x y * w q y = -∑ x, ∑ y, w q x * K x y * w p y := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [odd x y]; ring
  refine ⟨fun p => by have := swap p p; linarith, fun s => ?_⟩
  have : ∑ p ∈ s, ∑ q ∈ s, ∑ x, ∑ y, w p x * K x y * w q y = -∑ p ∈ s, ∑ q ∈ s, ∑ x, ∑ y, w p x * K x y * w q y := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by rw [swap p q]; simp only [Finset.sum_neg_distrib]
  linarith

/-- **How large a wave has to be.** A flat box of the side 1 has `q dq/2π` waves between `q` and `q + dq`, which is `q²/2π` for each unit of `ln q`. If each has the size `s = n√(2πΔ²)/q`, as `wavesOf`
gives, on chance numbers whose waves have the mean square `n²`, the ripples' mean square is `Δ²` for each unit of `ln q`. The transform back divides by `n²`. -/
theorem waves_lumpy {n q Δ2 : ℝ} (hn : n ≠ 0) (hq : q ≠ 0) (h : 0 ≤ Δ2) : q ^ 2 / (2 * π) * (n ^ 2 * (n * √(2 * π * Δ2) / q) ^ 2 / (n ^ 2) ^ 2) = Δ2 := by
  have := pi_pos
  rw [div_pow, mul_pow, sq_sqrt (by positivity)]
  field_simp

end QMKitChecks.Clumping
