/-
What several of the lab pages work out in a line or two of their own: `demos/reference-frames.js`, `teleportation.js`, `scars.js`, `bowling.js`, `catch.js`,
`sandbox.js`, `sculptor.js` and `interferometer.js`.
-/
import QMKitChecks.Teleport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Order.Interval.Finset.Fin

/-!
# Small sums of the lab pages

* `carry_jump`, `carry_adds`, `carry_round` : the jump into another frame, drawn as a slide: one whole share is the jump, shares add up, and three jumps lead back.
* `arrives_right` : how well a teleported state arrives if Bob's half turns are out by an angle, the same for every state.
* `in_step`, `nearest_right` : on which numbers of waves a state can build up along a path of the stadium, and that the page takes the nearest. `corner_bounces` : its
  bow-tie is a path that a ball really takes.
* `touch_right` : where a ball first touched the pin that soaked it up.
* `well_below`, `well_near`, `rests` : the energy of the ground state in the middle of a round hollow, and the width that stays in a bowl.
* `mean_right` : the swinging mean place of a mixture of hydrogen states.
* `averaged_right` : what an uneven phase of the last pulse does to a fringe. `chsh_local`, `chsh_fringe` : the number that is held against 2, and how large it gets.
-/

namespace QMKitChecks.Pages

open Finset Real

/-! ### The jump into another frame -/

/-- `carry` in `reference-frames.js`. -/
noncomputable def carry (v : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  let angle := 2 * π * s / 3
  let c := cos angle
  let k := sin angle / (√3 / 2)
  (c * v.1 + k * (-v.1 + v.2 + v.1 / 2), c * v.2 + k * (-v.1 + v.2 / 2))

/-- **Shares of the jump add up**, so the slide is one even turn. -/
theorem carry_adds (v : ℝ × ℝ) (s t : ℝ) : carry (carry v s) t = carry v (s + t) := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h0 : √3 ≠ 0 := by positivity
  have e : 2 * π * (s + t) / 3 = 2 * π * s / 3 + 2 * π * t / 3 := by ring
  simp only [carry, e, cos_add, sin_add]
  generalize cos (2 * π * s / 3) = c; generalize sin (2 * π * s / 3) = S; generalize cos (2 * π * t / 3) = d; generalize sin (2 * π * t / 3) = T
  have hk (x : ℝ) : x / (√3 / 2) = x * (2 / √3) := by rw [div_eq_mul_inv, inv_div]
  have h4 : (2 / √3) ^ 2 = 4 / 3 := by rw [div_pow, h3]; norm_num
  simp only [hk]
  generalize 2 / √3 = q at h4
  ext
  · linear_combination (-(3 / 4) * S * T * v.1) * h4
  · linear_combination (-(3 / 4) * S * T * v.2) * h4

/-- **A whole share is the jump**: the lab's `(x_A, x_B)` becomes `(x_B − x_A, −x_A)`, the places of B and of the lab as A gives them. -/
theorem carry_jump (v : ℝ × ℝ) : carry v 1 = (v.2 - v.1, -v.1) ∧ carry v 0 = v := by
  have h3 : √3 ≠ 0 := by positivity
  have e : 2 * π * 1 / 3 = π - π / 3 := by ring
  constructor
  · simp only [carry, e, cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin_pi_div_three]
    rw [div_self (by positivity)]
    ext <;> ring
  · simp [carry]

/-- **Three jumps lead back.** -/
theorem carry_round (v : ℝ × ℝ) : carry (carry (carry v 1) 1) 1 = v := by
  simp only [(carry_jump _).1]; ext <;> dsimp only <;> ring

/-! ### Teleportation with half turns that are out -/

/-- `turned(v, k, angle)`: an arrow turned about the axis `k`. -/
noncomputable def turned (v k : Fin 3 → ℝ) (angle : ℝ) : Fin 3 → ℝ :=
  let c := cos angle; let s := sin angle
  let along := (1 - c) * (k 0 * v 0 + k 1 * v 1 + k 2 * v 2)
  ![v 0 * c + (k 1 * v 2 - k 2 * v 1) * s + k 0 * along, v 1 * c + (k 2 * v 0 - k 0 * v 2) * s + k 1 * along,
    v 2 * c + (k 0 * v 1 - k 1 * v 0) * s + k 2 * along]

/-- `AXES`: what Bob turns about after each answer, and nothing after the first. -/
def axes : Fin 4 → Fin 3 → ℝ := ![![0, 0, 0], ![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]

/-- Bob's arrow after his turn, which is out by `slip`. -/
noncomputable def held (v : Fin 3 → ℝ) (quality slip : ℝ) (answer : Fin 4) : Fin 3 → ℝ :=
  if answer = 0 then Teleport.arrows v quality answer else turned (Teleport.arrows v quality answer) (axes answer) (π + slip)

/-- `arrives(quality, slip)`. -/
noncomputable def arrives (quality slip : ℝ) : ℝ := (1 + (quality * (1 + cos slip)) / 2) / 2

/-- **How often Bob's qubit passes for the one that was sent**, over the four equally likely answers, is `arrives`, whichever pure state it was. -/
theorem arrives_right {v : Fin 3 → ℝ} (h : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) (quality slip : ℝ) :
    ∑ a, 1 / 4 * ((1 + held v quality slip a 0 * v 0 + held v quality slip a 1 * v 1 + held v quality slip a 2 * v 2) / 2) = arrives quality slip := by
  simp only [held, turned, axes, Fin.sum_univ_four, arrives, add_comm π slip, cos_add_pi, sin_add_pi]
  simp [Teleport.arrows, Teleport.turns]
  generalize cos slip = c
  linear_combination (quality * (1 + c) / 4) * h

/-! ### Waves on the paths of the stadium -/

/-- The three paths. -/
inductive Orbit | bowtie | horizontal | vertical

/-- How often a wave meets the wall before it is in the middle again, half way round. -/
def Orbit.bounces : Orbit → ℕ | bowtie => 2 | horizontal => 1 | vertical => 1
/-- And how often a cap brings it to a focus: the bounces off the caps. -/
def Orbit.foci : Orbit → ℕ | bowtie => 2 | horizontal => 1 | vertical => 0

/-- `first` in `inStep`: `even` says whether the state is its own mirror image in the direction in which the path comes back. -/
noncomputable def first (o : Orbit) (even : Bool) : ℝ :=
  match o, even with
  | .horizontal, true => 1.5
  | .horizontal, false => 0.5
  | _, true => 1
  | _, false => 0

/-- `inStep`: `Math.round(x)` is the whole number at or below `x + ½`. -/
noncomputable def inStep (o : Orbit) (even : Bool) (n : ℝ) : ℝ := first o even + 2 * ⌊(n - first o even) / 2 + 1 / 2⌋

/-- What half the way round, `w / 2` waves long, makes of a wave: each bounce turns it over, and each focus sets it back by a quarter of a wave. -/
noncomputable def later (o : Orbit) (w : ℝ) : ℂ := Complex.exp (w * (π * Complex.I)) * (-1) ^ o.bounces * (-Complex.I) ^ o.foci

theorem later_first (o : Orbit) (even : Bool) : later o (first o even) = if even then 1 else -1 := by
  have h1 := Complex.exp_pi_mul_I
  have h2 : Complex.exp ((0.5 : ℝ) * (π * Complex.I)) = Complex.I := by rw [show ((0.5 : ℝ) : ℂ) * (π * Complex.I) = π / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have h3 : Complex.exp ((1.5 : ℝ) * (π * Complex.I)) = -Complex.I := by
    rw [show ((1.5 : ℝ) : ℂ) * (π * Complex.I) = π * Complex.I + (0.5 : ℝ) * (π * Complex.I) by push_cast; ring, Complex.exp_add, h1, h2]; ring
  have hI := Complex.I_mul_I
  cases o <;> cases even <;> simp only [later, first, Orbit.bounces, Orbit.foci, h2, h3, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, h1, Complex.exp_zero] <;>
    simp [pow_two, hI]

/-- **A state can build up on just these numbers of waves**: half way round the wave is then what it was, for an even state, or its opposite, for an odd one. -/
theorem in_step (o : Orbit) (even : Bool) (w : ℝ) : later o w = (if even then 1 else -1) ↔ ∃ m : ℤ, w = first o even + 2 * m := by
  have hb : ((-1 : ℂ)) ^ o.bounces ≠ 0 := pow_ne_zero _ (by norm_num)
  have hf : (-Complex.I) ^ o.foci ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 Complex.I_ne_zero)
  have hπ : (π : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 pi_ne_zero) Complex.I_ne_zero
  rw [← later_first, later, later, mul_left_inj' hf, mul_left_inj' hb, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have : ((w : ℂ) - (first o even + 2 * m)) * (π * Complex.I) = 0 := by linear_combination h
  have := (mul_eq_zero.1 this).resolve_right hπ
  exact_mod_cast sub_eq_zero.1 this

/-- **`inStep` gives such a number, and no other is nearer to `n`.** -/
theorem nearest_right (o : Orbit) (even : Bool) (n : ℝ) : later o (inStep o even n) = (if even then 1 else -1) ∧
    ∀ w : ℝ, later o w = (if even then 1 else -1) → |n - inStep o even n| ≤ |n - w| := by
  refine ⟨(in_step o even _).2 ⟨_, rfl⟩, fun w hw => ?_⟩
  obtain ⟨m, rfl⟩ := (in_step o even w).1 hw
  have h := round_le ((n - first o even) / 2) m
  rw [round_eq] at h
  rw [inStep, show n - (first o even + 2 * ((⌊(n - first o even) / 2 + 1 / 2⌋ : ℤ) : ℝ)) = 2 * ((n - first o even) / 2 - (⌊(n - first o even) / 2 + 1 / 2⌋ : ℤ)) by ring,
    show n - (first o even + 2 * (m : ℝ)) = 2 * ((n - first o even) / 2 - m) by ring, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- **The bow-tie keeps the law of reflection.** The page has the corner at 60° up a cap as wide as half the straight part. A ball that comes there from the middle,
`corner − 2 (corner·out) out` with `out` pointing out of the cap, leaves straight down, to the next corner, and as fast. -/
theorem corner_bounces (R : ℝ) :
    let corner := (R + R * cos (π / 3), R * sin (π / 3)); let out := (cos (π / 3), sin (π / 3))
    let into := corner.1 * out.1 + corner.2 * out.2
    (corner.1 - 2 * into * out.1, corner.2 - 2 * into * out.2) = (0, -(√3 * R)) ∧ corner.1 ^ 2 + corner.2 ^ 2 = (√3 * R) ^ 2 := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  simp only [cos_pi_div_three, sin_pi_div_three, Prod.mk.injEq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linear_combination (-R / 4) * h3
  · linear_combination (-(√3 * R) / 4) * h3
  · linear_combination (-(3 / 4) * R ^ 2) * h3

/-! ### Where the pin was touched -/

/-- `back` in `outcomes`: how far to go back from a place `(dx, dy)` off the pin's middle, against the way `(u, v)`. -/
noncomputable def back (dx dy u v R : ℝ) : ℝ :=
  let b := dx * u + dy * v
  b + √(max (b * b - dx * dx - dy * dy + R * R) 0)

/-- **Going back along its way, a ball is at the rim just there**: for a place inside the rim and a way of length 1, the place `back` before it is `R` from the middle, and
any longer way back is outside. So it is where the ball came in. -/
theorem touch_right {dx dy u v R : ℝ} (huv : u ^ 2 + v ^ 2 = 1) (h : dx ^ 2 + dy ^ 2 ≤ R ^ 2) :
    let s := back dx dy u v R
    0 ≤ s ∧ (dx - s * u) ^ 2 + (dy - s * v) ^ 2 = R ^ 2 ∧ ∀ t, s < t → R ^ 2 < (dx - t * u) ^ 2 + (dy - t * v) ^ 2 := by
  intro s
  set b := dx * u + dy * v with hb
  have hd : b ^ 2 ≤ b * b - dx * dx - dy * dy + R * R := by linarith [sq b]
  have hd0 : 0 ≤ b * b - dx * dx - dy * dy + R * R := (sq_nonneg b).trans hd
  have hs : s = b + √(b * b - dx * dx - dy * dy + R * R) := by simp only [s, back, ← hb]; rw [max_eq_left hd0]
  have hq := sq_sqrt hd0
  have hb' : |b| ≤ √(b * b - dx * dx - dy * dy + R * R) := abs_le_sqrt hd
  set q := √(b * b - dx * dx - dy * dy + R * R)
  have hq0 : 0 ≤ q := sqrt_nonneg _
  have line (t : ℝ) : (dx - t * u) ^ 2 + (dy - t * v) ^ 2 = R ^ 2 + ((t - b) ^ 2 - q ^ 2) := by
    rw [hq, hb]; linear_combination t ^ 2 * huv
  refine ⟨by linarith [neg_abs_le b], by rw [line, hs]; ring, fun t ht => ?_⟩
  rw [line]
  nlinarith

/-! ### The middle of a hollow, and the width that stays -/

/-- `jitter(depth, size)`: the frequency in the middle of the hollow, and the energy of the ground state in two directions, with `ħ = m = 1`. -/
noncomputable def jitter (depth size : ℝ) : ℝ := √depth / size

/-- **The round hollow never lies above the bowl with this frequency**, so a bowl's ground state has no less energy than the hollow's. -/
theorem well_below {depth size : ℝ} (hd : 0 ≤ depth) (r : ℝ) :
    -depth * exp (-(r ^ 2) / (2 * size ^ 2)) ≤ -depth + jitter depth size ^ 2 * r ^ 2 / 2 := by
  have h := add_one_le_exp (-(r ^ 2) / (2 * size ^ 2))
  have e : jitter depth size ^ 2 * r ^ 2 / 2 = depth * (r ^ 2 / (2 * size ^ 2)) := by rw [jitter, div_pow, sq_sqrt hd]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left h hd
  linear_combination this

/-- And in the middle the two agree but for a part in `r⁴`. -/
theorem well_near {depth size : ℝ} (hd : 0 ≤ depth) (r : ℝ) :
    -depth + jitter depth size ^ 2 * r ^ 2 / 2 - depth * (r ^ 2 / (2 * size ^ 2)) ^ 2 ≤ -depth * exp (-(r ^ 2) / (2 * size ^ 2)) := by
  have e : jitter depth size ^ 2 * r ^ 2 / 2 = depth * (r ^ 2 / (2 * size ^ 2)) := by rw [jitter, div_pow, sq_sqrt hd]; ring
  rw [e]
  set y := r ^ 2 / (2 * size ^ 2) with hy
  have hy0 : 0 ≤ y := by positivity
  have h : exp (-(r ^ 2) / (2 * size ^ 2)) ≤ 1 - y + y ^ 2 := by
    rw [neg_div, ← hy, exp_neg]
    refine inv_le_of_inv_le₀ (by nlinarith [sq_nonneg (y - 1 / 2)]) ((inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (y - 1 / 2)])).2 ?_)
    nlinarith [add_one_le_exp y, sq_nonneg (y - 1 / 2), pow_nonneg hy0 3]
  linear_combination mul_le_mul_of_nonneg_left h hd

/-- **The width `√(1/2ω)` of the sandbox's round bowl is that of its ground state**: `−ψ″/2 + ω²x²ψ/2 = (ω/2)ψ` in each direction for `ψ = e^{−x²/4σ²}`, which makes `ω`
for two. So at rest in the middle it keeps its width. -/
theorem rests {ω : ℝ} (hω : 0 < ω) (x : ℝ) :
    let σ := √(1 / (2 * ω)); let ψ := fun x : ℝ => exp (-(x ^ 2) / (4 * σ ^ 2))
    HasDerivAt ψ (-(ω * x) * ψ x) x ∧ HasDerivAt (fun x => -(ω * x) * ψ x) (2 * (ω ^ 2 * x ^ 2 / 2 - ω / 2) * ψ x) x := by
  intro σ ψ
  have hσ : σ ^ 2 = 1 / (2 * ω) := sq_sqrt (by positivity)
  have e : ψ = fun x : ℝ => exp (-(ω * x ^ 2 / 2)) := by
    ext x; simp only [ψ, hσ]; congr 1; field_simp; ring
  have h (x : ℝ) : HasDerivAt ψ (-(ω * x) * ψ x) x := by
    rw [e]
    have g : HasDerivAt (fun x : ℝ => -(ω * x ^ 2 / 2)) (-(ω * x)) x := (((hasDerivAt_pow 2 x).const_mul ω).div_const 2).fun_neg.congr_deriv (by push_cast; ring)
    exact g.exp.congr_deriv (mul_comm _ _)
  have g : HasDerivAt (fun x : ℝ => -(ω * x)) (-ω) x := ((hasDerivAt_id x).const_mul ω).fun_neg.congr_deriv (by ring)
  exact ⟨h x, (g.mul (h x)).congr_deriv (by ring)⟩

/-! ### The mean place of a mixture -/

section mixture

variable {n : ℕ} (c E : Fin n → ℝ) (R : Matrix (Fin n) (Fin n) ℂ)

/-- `mean(t)` along one axis: over the pairs `a < b` of the states in use, with `r = 2 c₁ c₂ ⟨1|r|2⟩` and `gap = E₁ − E₂`. -/
noncomputable def mean (t : ℝ) : ℝ :=
  ∑ a, ∑ b ∈ Ioi a, (2 * c a * c b * (R a b).re * cos ((E a - E b) * t) - 2 * c a * c b * (R a b).im * sin ((E a - E b) * t))

/-- The mixture at the time `t`, in the states it is made of. -/
noncomputable def ψ (t : ℝ) (a : Fin n) : ℂ := c a * Complex.exp (-(E a * t : ℝ) * Complex.I)

theorem turn_re (a b : Fin n) (t : ℝ) : (star (ψ c E t a) * R a b * ψ c E t b).re =
    c a * c b * (R a b).re * cos ((E a - E b) * t) - c a * c b * (R a b).im * sin ((E a - E b) * t) := by
  have e : star (ψ c E t a) * R a b * ψ c E t b = ((c a * c b : ℝ) : ℂ) * (R a b * Complex.exp (((E a - E b) * t : ℝ) * Complex.I)) := by
    simp only [ψ, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, map_neg]
    rw [show ((((E a - E b) * t : ℝ) : ℂ) * Complex.I) = -((E a * t : ℝ) : ℂ) * -Complex.I + -((E b * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add]
    push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring

/-- **The sum over pairs is the mean place** `⟨ψ(t)|r|ψ(t)⟩`: no state of hydrogen has a mean place of its own away from the nucleus, so only pairs count. -/
theorem mean_right (h : R.IsHermitian) (h0 : ∀ a, R a a = 0) (t : ℝ) : ((mean c E R t : ℝ) : ℂ) = ∑ a, ∑ b, star (ψ c E t a) * R a b * ψ c E t b := by
  set f : Fin n → Fin n → ℂ := fun b a => star (ψ c E t a) * R a b * ψ c E t b with hf
  have sw (a b : Fin n) : f a b = star (f b a) := by
    simp only [hf, star_mul', star_star]; rw [h.apply]; ring
  have split (a : Fin n) : ∑ b, f b a = ∑ b ∈ {a}ᶜ, f b a := by
    rw [← sum_compl_add_sum {a}, sum_singleton]; simp [hf, h0]
  show _ = ∑ a, ∑ b, f b a
  rw [sum_congr rfl fun a _ => split a, ← sum_sum_Ioi_add_eq_sum_sum_off_diag, mean]
  push_cast
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sw a b, Complex.star_def, Complex.add_conj, hf, turn_re]
  push_cast; ring

end mixture

/-! ### Fringes -/

/-- `SPREAD`: 13 errors of a phase, 0.6 rms apart. -/
noncomputable def spread (i : ℕ) : ℝ := 0.6 * ((i : ℝ) - 6)
/-- `weights`. -/
noncomputable def weight (i : ℕ) : ℝ := exp (-(spread i * spread i) / 2)
/-- `averaged(f, noise)`, for one output. -/
noncomputable def averaged (f : ℝ → ℝ) (noise phase : ℝ) : ℝ := ∑ k ∈ range 13, weight k / (∑ i ∈ range 13, weight i) * f (phase + noise * spread k)
/-- What is left of a fringe that has `m` waves in a turn of the phase. -/
noncomputable def kept (m noise : ℝ) : ℝ := (∑ k ∈ range 13, weight k * cos (m * noise * spread k)) / ∑ i ∈ range 13, weight i

theorem mirrored (g : ℝ → ℝ) (h : ∀ x, g (-x) = -g x) : ∑ k ∈ range 13, weight k * g (spread k) = 0 := by
  have e := sum_range_reflect (fun k => weight k * g (spread k)) 13
  have s : ∀ k ∈ range 13, weight (13 - 1 - k) * g (spread (13 - 1 - k)) = -(weight k * g (spread k)) := fun k hk => by
    have hk' : k ≤ 12 := by have := mem_range.1 hk; omega
    have : spread (13 - 1 - k) = -spread k := by rw [spread, spread, show 13 - 1 - k = 12 - k from rfl, Nat.cast_sub hk']; push_cast; ring
    rw [weight, this, neg_mul_neg, ← weight, h]; ring
  rw [sum_congr rfl s, sum_neg_distrib] at e
  linarith

/-- **An uneven phase leaves the middle of a fringe where it is and moves none of its tops**: it only makes the fringe smaller, by `kept`, which is never more than 1. -/
theorem averaged_right (A B m δ noise phase : ℝ) : averaged (fun φ => A + B * cos (m * φ + δ)) noise phase = A + kept m noise * B * cos (m * phase + δ) ∧ |kept m noise| ≤ 1 := by
  have hw (i : ℕ) : 0 < weight i := exp_pos _
  have hW : 0 < ∑ i ∈ range 13, weight i := sum_pos (fun i _ => hw i) ⟨0, by simp⟩
  constructor
  · have hs := mirrored (fun x => sin (m * noise * x)) fun x => by rw [mul_neg, sin_neg]
    have e (k : ℕ) : weight k / (∑ i ∈ range 13, weight i) * (A + B * cos (m * (phase + noise * spread k) + δ)) =
        (weight k * A + B * cos (m * phase + δ) * (weight k * cos (m * noise * spread k)) - B * sin (m * phase + δ) * (weight k * sin (m * noise * spread k))) /
          ∑ i ∈ range 13, weight i := by
      rw [show m * (phase + noise * spread k) + δ = (m * phase + δ) + m * noise * spread k by ring, cos_add]; ring
    rw [averaged, sum_congr rfl fun k _ => (e k).trans (div_eq_mul_inv _ _), ← sum_mul, sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, hs, kept]
    field_simp; ring
  · rw [kept, abs_div, abs_of_pos hW, div_le_one hW]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_pos (hw k)]
    exact mul_le_of_le_one_right (hw k).le (abs_cos_le_one _)

/-- One place of the list in `chsh`: four correlations, and the largest `|sum − 2v|` over the four, which takes each of them in turn with the other sign. -/
noncomputable def four (a b c d : ℝ) : ℝ := max (max |a + b + c + d - 2 * a| |a + b + c + d - 2 * b|) (max |a + b + c + d - 2 * c| |a + b + c + d - 2 * d|)

/-- `chsh(one, two)` after `i` places of lists with `4q` phases in a turn: `one[i + q]` is a quarter turn on, and `two` is with the other atom's light a quarter turn on. -/
noncomputable def chsh (q : ℕ) (one two : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => max (chsh q one two i) (four (one i) (one ((i + q) % (4 * q))) (two i) (two ((i + q) % (4 * q))))

theorem chsh_le {q : ℕ} {one two : ℕ → ℝ} {S : ℝ} (hS : 0 ≤ S) (h : ∀ i, four (one i) (one ((i + q) % (4 * q))) (two i) (two ((i + q) % (4 * q))) ≤ S) (n : ℕ) :
    chsh q one two n ≤ S := by
  induction n with
  | zero => exact hS
  | succ n ih => exact max_le ih (h n)

theorem le_chsh {q : ℕ} (one two : ℕ → ℝ) {i n : ℕ} (hi : i < n) :
    four (one i) (one ((i + q) % (4 * q))) (two i) (two ((i + q) % (4 * q))) ≤ chsh q one two n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact (ih h).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem two_at_most {x y u v : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * (x - y) + v * (x + y)| ≤ 2 := by
  have h1 : |u * (x - y)| ≤ |x - y| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu
  have h2 : |v * (x + y)| ≤ |x + y| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hv
  have h3 : |x - y| + |x + y| ≤ 2 := by
    obtain ⟨a, b⟩ := abs_le.1 hx; obtain ⟨c, d⟩ := abs_le.1 hy
    rcases abs_cases (x - y) with h | h <;> rcases abs_cases (x + y) with h' | h' <;> linarith
  linarith [abs_add_le (u * (x - y)) (v * (x + y))]

/-- **Without entanglement the number stays at 2 or below**, lost pairs included. Each pair may bring along any plan `l`, with the chance `p l`: what the first atom answers to each
phase, `A i l`, and the second to each of its two, `B₀ l` and `B₁ l`. Each answer is between −1 and 1, so it may be left open, and an atom that is lost answers 0. -/
theorem chsh_local {ι : Type*} (plans : Finset ι) (p : ι → ℝ) (hp : ∀ l ∈ plans, 0 ≤ p l) (h1 : ∑ l ∈ plans, p l = 1) (A : ℕ → ι → ℝ) (B₀ B₁ : ι → ℝ)
    (hA : ∀ i l, |A i l| ≤ 1) (h₀ : ∀ l, |B₀ l| ≤ 1) (h₁ : ∀ l, |B₁ l| ≤ 1) (q n : ℕ) :
    chsh q (fun i => ∑ l ∈ plans, p l * (A i l * B₀ l)) (fun i => ∑ l ∈ plans, p l * (A i l * B₁ l)) n ≤ 2 := by
  refine chsh_le (by norm_num) (fun i => ?_) n
  generalize (i + q) % (4 * q) = j
  have all (f : ι → ℝ) (hf : ∀ l, |f l| ≤ 2) : |∑ l ∈ plans, p l * f l| ≤ 2 := by
    calc |∑ l ∈ plans, p l * f l| ≤ ∑ l ∈ plans, p l * 2 := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => by
          rw [abs_mul, abs_of_nonneg (hp l hl)]; exact mul_le_mul_of_nonneg_left (hf l) (hp l hl))
      _ = 2 := by rw [← sum_mul, h1, one_mul]
  have hn (l : ι) : |-(B₀ l)| ≤ 1 := by rw [abs_neg]; exact h₀ l
  have hm (l : ι) : |-(B₁ l)| ≤ 1 := by rw [abs_neg]; exact h₁ l
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · refine le_of_eq_of_le (congrArg _ ?_) (all _ fun l => two_at_most (hA i l) (hA j l) (hn l) (h₁ l))
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring
  · refine le_of_eq_of_le (congrArg _ ?_) (all _ fun l => two_at_most (hA i l) (hA j l) (h₀ l) (h₁ l))
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring
  · refine le_of_eq_of_le (congrArg _ ?_) (all _ fun l => two_at_most (hA i l) (hA j l) (hm l) (h₀ l))
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring
  · refine le_of_eq_of_le (congrArg _ ?_) (all _ fun l => two_at_most (hA i l) (hA j l) (h₁ l) (h₀ l))
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun l _ => by ring

/-- What the four correlations of a fringe `V cos(φ + δ)` in the sum of the two phases come to at one place. -/
theorem four_fringe (V x : ℝ) : four (V * cos x) (V * cos (x + π / 2)) (V * cos (x + π / 2)) (V * cos (x + π / 2 + π / 2)) = 2 * |V| * (|cos x| + |sin x|) := by
  rw [show x + π / 2 + π / 2 = x + π by ring, cos_add_pi, cos_add_pi_div_two]
  generalize cos x = c; generalize sin x = s
  have e1 : V * c + V * -s + V * -s + V * -c - 2 * (V * c) = -(2 * V * (c + s)) := by ring
  have e2 : V * c + V * -s + V * -s + V * -c - 2 * (V * -s) = 0 := by ring
  have e3 : V * c + V * -s + V * -s + V * -c - 2 * (V * -c) = 2 * V * (c - s) := by ring
  have e : max |c + s| |c - s| = |c| + |s| := by
    rcases abs_cases c with h | h <;> rcases abs_cases s with h' | h' <;> rcases abs_cases (c + s) with g | g <;> rcases abs_cases (c - s) with g' | g' <;>
      rcases max_cases |c + s| |c - s| with m | m <;> linarith
  have h2 : |2 * V| = 2 * |V| := by rw [abs_mul, abs_two]
  rw [four, e1, e2, e3, abs_neg, abs_zero, max_eq_left (abs_nonneg (2 * V * (c + s))), max_eq_right (abs_nonneg (2 * V * (c - s))),
    abs_mul (2 * V), abs_mul (2 * V), ← mul_max_of_nonneg _ _ (abs_nonneg _), e, h2]

/-- **A fringe `V cos(φ₁ + φ₂ + δ)` in the two phases gives at most `2√2·V`, and just that if the list has the best phase**, as it does for `δ = 0`: an eighth of a turn,
which is among the 48 phases of the page. So only a contrast of more than 71% can beat 2. -/
theorem chsh_fringe {q : ℕ} (hq : 0 < q) (V δ : ℝ) :
    let one := fun i : ℕ => V * cos (2 * π * i / (4 * q : ℕ) + δ); let two := fun i : ℕ => V * cos (2 * π * i / (4 * q : ℕ) + δ + π / 2)
    chsh q one two (4 * q) ≤ 2 * √2 * |V| ∧ (Even q → δ = 0 → chsh q one two (4 * q) = 2 * √2 * |V|) := by
  intro one two
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have wrap (i : ℕ) (a : ℝ) : cos (2 * π * ((i + q) % (4 * q) : ℕ) / (4 * q : ℕ) + a) = cos (2 * π * i / (4 * q : ℕ) + a + π / 2) := by
    have h : ((i : ℝ) + q) = (4 * q : ℕ) * ((i + q) / (4 * q) : ℕ) + ((i + q) % (4 * q) : ℕ) := by exact_mod_cast (Nat.div_add_mod (i + q) (4 * q)).symm
    rw [← cos_add_nat_mul_two_pi _ ((i + q) / (4 * q))]
    congr 1
    have h4 : ((4 * q : ℕ) : ℝ) = 4 * q := by push_cast; ring
    rw [h4] at h ⊢
    field_simp
    linear_combination (-4 * π) * h
  have at_i (i : ℕ) : four (one i) (one ((i + q) % (4 * q))) (two i) (two ((i + q) % (4 * q))) =
      2 * |V| * (|cos (2 * π * i / (4 * q : ℕ) + δ)| + |sin (2 * π * i / (4 * q : ℕ) + δ)|) := by
    rw [← four_fringe]; simp only [one, two, add_assoc _ δ]; rw [wrap, wrap]; simp only [← add_assoc]
  have top (x : ℝ) : |cos x| + |sin x| ≤ √2 := by
    refine le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (|cos x| - |sin x|), sq_abs (cos x), sq_abs (sin x), sin_sq_add_cos_sq x]
  have le : chsh q one two (4 * q) ≤ 2 * √2 * |V| := by
    refine chsh_le (by positivity) (fun i => ?_) _
    rw [at_i]
    nlinarith [top (2 * π * i / (4 * q : ℕ) + δ), abs_nonneg V]
  refine ⟨le, fun ⟨r, hr⟩ hδ => le.antisymm ?_⟩
  refine le_of_eq_of_le ?_ (le_chsh one two (show r < 4 * q by omega))
  have e : 2 * π * r / (4 * q : ℕ) + δ = π / 4 := by
    have : (q : ℝ) = r + r := by exact_mod_cast hr
    have hr0 : (r : ℝ) ≠ 0 := fun h => hq' (by rw [this, h, add_zero])
    rw [hδ]; push_cast; rw [this]; field_simp; ring
  rw [at_i, e, cos_pi_div_four, sin_pi_div_four, abs_of_pos (show 0 < √2 / 2 by positivity)]; ring

end QMKitChecks.Pages
