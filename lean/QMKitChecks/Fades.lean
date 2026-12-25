/-
The formulas of `demos/parts/sim.js` for what fades, comes back or moves: a driven qubit that loses its phase and its energy, the two halves of a cat, revivals
in a box, and the fringes that a magnetic flux moves.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import QMKitChecks.Frames

/-!
# Fades, revivals and moved fringes

* `fade_solves`, `fade_add`, `fade_inside` : `fade` is the exact motion of an arrow whose upper level empties at the rate `1/T₁` and whose phase blurs at the
  rate `1/Tφ`, half of `1/T₁` coming on top. Cut into parts it is the same, and it takes no arrow out of the sphere.
* `rotate_add`, `along_steady`, `along_wait` : `along` turns and fades in many short steps. Without fading any number of steps gives the closed form, and so
  does a wait with the drive off, with fading. So only the fading during a pulse has an error from the steps.
* `ramsey_curve` : with `rabi` in MHz the pulses of `sequence` are the quarter turns that `ramsey` stands for.
* `piece_spec` : `along(t)` of `sequence` gives the piece that runs at `t` and what is left of it.
* `half_interference`, `never_half`, `half_energy`, `loss_per_turn` : `halves` of a cat are the times at which half its interference and half its energy are
  gone.
* `returned_eq`, `returned_whole`, `mirrored` : `returned` is `|⟨Ψ(0)|Ψ(t)⟩|²`, whole again after `period`, and after half of it the wave is its own mirror
  image.
* `fringe_phase`, `moved_rows` : `fringePhase` finds by how much the fringes have moved, in degrees from 0 to 360.
* `turn_polar`, `turn_round` : the phase that the packet begins with round a solenoid goes at the rate of the field's own potential, and the two ways past it
  differ by one whole turn for each unit of flux.

The error of the short steps during a pulse has no bound here. Against steps 16 times shorter it was at most 0.0006 over the ranges of the lab's sliders. Nor is
`averageT` held to the integral it stands for. It is a sum over 1200 wave numbers, and behind two thick walls far apart it can miss a narrow resonance or count
one too often, by up to 0.005 in what comes through.
-/

open Real

namespace QMKitChecks.Fades

open Frames (rotate p1)

/-! ### A qubit that fades -/

/-- `fade(dt, { t1, tphi })`, with the rates `r = 1/t1` and `q = 1/tphi`, which are 0 for a lifetime that never ends. -/
noncomputable def fade (r q dt : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1 * exp (-dt * r / 2 - dt * q), v.2.1 * exp (-dt * r / 2 - dt * q), 1 - (1 - v.2.2) * exp (-dt * r))

/-- **What fades and how fast**: the two flat parts of the arrow at the rate `1/2T₁ + 1/Tφ`, and the chance of state 1 at the rate `1/T₁`. -/
theorem fade_solves (r q : ℝ) (v : ℝ × ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun t => (fade r q t v).1) (-(r / 2 + q) * (fade r q t v).1) t ∧ HasDerivAt (fun t => (fade r q t v).2.1) (-(r / 2 + q) * (fade r q t v).2.1) t ∧
      HasDerivAt (fun t => p1 (fade r q t v)) (-r * p1 (fade r q t v)) t := by
  have e : ∀ c : ℝ, HasDerivAt (fun t : ℝ => exp (t * c)) (exp (t * c) * c) t := fun c => by simpa using ((hasDerivAt_id t).mul_const c).exp
  have a : (fun t : ℝ => exp (-t * r / 2 - t * q)) = fun t => exp (t * -(r / 2 + q)) := by funext t; congr 1; ring
  have b : (fun t : ℝ => exp (-t * r)) = fun t => exp (t * -r) := by funext t; congr 1; ring
  have h1 := e (-(r / 2 + q)); rw [← a] at h1
  have h2 := e (-r); rw [← b] at h2
  have e1 : exp (-t * r / 2 - t * q) = exp (t * -(r / 2 + q)) := by congr 1; ring
  have e2 : exp (-t * r) = exp (t * -r) := by congr 1; ring
  refine ⟨(h1.const_mul v.1).congr_deriv ?_, (h1.const_mul v.2.1).congr_deriv ?_, ?_⟩
  · simp only [fade]; rw [e1]; ring
  · simp only [fade]; rw [e1]; ring
  · have h3 : (fun t => p1 (fade r q t v)) = fun t => (1 - v.2.2) / 2 * exp (-t * r) := by funext t; simp only [p1, fade]; ring
    rw [h3]
    refine (h2.const_mul _).congr_deriv ?_
    simp only [p1, fade]; rw [e2]; ring

/-- Two waits in a row are one long wait. -/
theorem fade_add (r q s t : ℝ) (v : ℝ × ℝ × ℝ) : fade r q s (fade r q t v) = fade r q (s + t) v := by
  have e1 : exp (-(s + t) * r / 2 - (s + t) * q) = exp (-s * r / 2 - s * q) * exp (-t * r / 2 - t * q) := by rw [← exp_add]; congr 1; ring
  have e2 : exp (-(s + t) * r) = exp (-s * r) * exp (-t * r) := by rw [← exp_add]; congr 1; ring
  simp only [fade, e1, e2, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

theorem fade_zero (r q : ℝ) (v : ℝ × ℝ × ℝ) : fade r q 0 v = v := by simp [fade]

/-- An arrow in the sphere stays in it. The flat parts may not fade more slowly than at half the rate `1/T₁`, and with `tphi` as the code has it they never do. -/
theorem fade_inside {r q dt : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (ht : 0 ≤ dt) {v : ℝ × ℝ × ℝ} (hv : v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 ≤ 1) :
    (fade r q dt v).1 ^ 2 + (fade r q dt v).2.1 ^ 2 + (fade r q dt v).2.2 ^ 2 ≤ 1 := by
  obtain ⟨x, y, z⟩ := v
  simp only at hv
  simp only [fade]
  set b := exp (-dt * r / 2 - dt * q) with hb
  set d := exp (-dt * r) with hd
  have hd0 : 0 < d := exp_pos _
  have hd1 : d ≤ 1 := by rw [hd, exp_le_one_iff]; nlinarith [mul_nonneg ht hr]
  have hbd : b ^ 2 ≤ d := by
    rw [hb, hd, ← exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast; nlinarith [mul_nonneg ht hq]
  have h1 : (x ^ 2 + y ^ 2) * b ^ 2 ≤ (1 - z ^ 2) * d := by
    refine (mul_le_mul_of_nonneg_left hbd (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) hd0.le)
  nlinarith [mul_nonneg (mul_nonneg hd0.le (sub_nonneg.2 hd1)) (sq_nonneg (1 - z))]

/-- Turning about one axis for a while, and then some more, is turning for the two times together. -/
theorem rotate_add (v : ℝ × ℝ × ℝ) (ω δ φ s t : ℝ) : rotate (rotate v ω δ φ t) ω δ φ s = rotate v ω δ φ (s + t) := by
  by_cases hw : √(ω ^ 2 + δ ^ 2) = 0
  · simp [rotate, hw]
  · have hs : √(ω ^ 2 + δ ^ 2) ^ 2 = ω ^ 2 + δ ^ 2 := sq_sqrt (by positivity)
    simp only [rotate, ite_eq_right hw]
    set w := √(ω ^ 2 + δ ^ 2) with hw'
    have unit : (ω * cos φ / w) ^ 2 + (ω * sin φ / w) ^ 2 + (δ / w) ^ 2 = 1 := by
      field_simp
      rw [hs]; nlinarith [sin_sq_add_cos_sq φ]
    generalize ω * cos φ / w = a at *
    generalize ω * sin φ / w = b at *
    generalize δ / w = c at *
    rw [show w * (s + t) = w * s + w * t by ring, cos_add, sin_add]
    generalize cos (w * s) = c1
    generalize sin (w * s) = s1
    generalize cos (w * t) = c2
    generalize sin (w * t) = s2
    obtain ⟨x, y, z⟩ := v
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination ((a * x + b * y + c * z) * a * (1 - c1) * (1 - c2) - x * s1 * s2) * unit
    · linear_combination ((a * x + b * y + c * z) * b * (1 - c1) * (1 - c2) - y * s1 * s2) * unit
    · linear_combination ((a * x + b * y + c * z) * c * (1 - c1) * (1 - c2) - z * s1 * s2) * unit

/-- One step of `along`: half a fade, a turn, half a fade. -/
noncomputable def step (r q ω δ dt : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := fade r q (dt / 2) (rotate (fade r q (dt / 2) v) ω δ 0 dt)

/-- **Without fading** a piece of the length `T` in any number of steps is one turn. So the arrow of the picture is on the closed curve at every tick, however
the ticks fall. -/
theorem along_steady (ω δ T : ℝ) {n : ℕ} (hn : 0 < n) (v : ℝ × ℝ × ℝ) : (step 0 0 ω δ (T / n))^[n] v = rotate v ω δ 0 T := by
  have none : ∀ dt v, fade 0 0 dt v = v := fun dt v => by simp [fade]
  have h : ∀ k : ℕ, 0 < k → (step 0 0 ω δ (T / n))^[k] v = rotate v ω δ 0 (k * (T / n)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [step, none]
    | succ k _ ih =>
      rw [Function.iterate_succ_apply', ih, step, none, none, rotate_add]
      congr 1; push_cast; ring
  rw [h n hn]; congr 1; field_simp

/-- **While the drive is off** a wait of the length `T` in any number of steps is exact too: one turn about z, and one fade. -/
theorem along_wait (r q δ T : ℝ) {n : ℕ} (hn : 0 < n) (v : ℝ × ℝ × ℝ) : (step r q 0 δ (T / n))^[n] v = fade r q T (rotate v 0 δ 0 T) := by
  have swap : ∀ s t v, rotate (fade r q s v) 0 δ 0 t = fade r q s (rotate v 0 δ 0 t) := fun s t v => by
    rw [Frames.free_turn, Frames.free_turn]; simp only [fade, Prod.mk.injEq]
    exact ⟨by ring, by ring, trivial⟩
  have h : ∀ k : ℕ, (step r q 0 δ (T / n))^[k] v = fade r q (k * (T / n)) (rotate v 0 δ 0 (k * (T / n))) := by
    intro k
    induction k with
    | zero => simp [fade_zero, Frames.free_turn]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, step, swap, fade_add, swap, fade_add, rotate_add,
        show T / n + k * (T / n) = ((k + 1 : ℕ) : ℝ) * (T / n) by push_cast; ring,
        show T / n / 2 + T / n / 2 + k * (T / n) = ((k + 1 : ℕ) : ℝ) * (T / n) by push_cast; ring]
  rw [h n, show (n : ℝ) * (T / n) = T by field_simp]

/-- **`ramseyCurve`** is the end of the sequence that the lab runs: a pulse of `1/(4 rabi)`, the wait, and the same pulse. `rabi` and `detuning` count turns, so
each comes with a `2π`. -/
theorem ramsey_curve {rabi : ℝ} (h : 0 < rabi) (detuning wait : ℝ) :
    Frames.ramsey (2 * π * rabi) (2 * π * detuning) wait = p1 (rotate (rotate (rotate (0, 0, 1) (2 * π * rabi)
        (2 * π * detuning) 0 (1 / (4 * rabi))) 0 (2 * π * detuning) 0 wait)
      (2 * π * rabi) (2 * π * detuning) 0 (1 / (4 * rabi))) := by
  have e : π / (2 * (2 * π * rabi)) = 1 / (4 * rabi) := by field_simp; ring
  rw [Frames.ramsey_eq (by positivity), e]

/-- `along(t)` of `sequence`: which piece runs at `t`, and what is left of it. `start` is where the first of these pieces begins. -/
noncomputable def piece (start : ℝ) : List (ℝ × Bool) → ℝ → Option (Bool × ℝ)
  | [], _ => none
  | (length, on) :: rest, t => if t < start + length - 1e-12 then some (on, start + length - t) else piece (start + length) rest t

/-- **What it gives ends where a piece ends**, and that piece has not ended yet. It gives nothing only once the whole sequence is over, but for `10⁻¹²`. -/
theorem piece_spec (start : ℝ) (pieces : List (ℝ × Bool)) (t : ℝ) :
    match piece start pieces t with
    | some (on, left) => 0 < left ∧ ∃ before length after, pieces = before ++ (length, on) :: after ∧ t + left = start + (before.map Prod.fst).sum + length
    | none => pieces = [] ∨ start + (pieces.map Prod.fst).sum - 1e-12 ≤ t := by
  induction pieces generalizing start with
  | nil => simp [piece]
  | cons p rest ih =>
    obtain ⟨length, on⟩ := p
    rw [piece]
    split_ifs with h
    · exact ⟨by linarith, [], length, rest, rfl, by simp⟩
    · have := ih (start + length)
      split at this
      · rename_i on' left _
        obtain ⟨h1, before, l, after, rfl, h2⟩ := this
        exact ⟨h1, (length, on) :: before, l, after, rfl, by rw [h2]; simp; ring⟩
      · right
        rcases this with rfl | this
        · simp; linarith
        · simp only [List.map_cons, List.sum_cons]; linarith

/-! ### A cat that loses its energy -/

/-- `kappa` of `CatState`, for a share `loss` of the energy lost in each turn. -/
noncomputable def kappa (loss : ℝ) : ℝ := -log (1 - loss) / (2 * π)

/-- What is left of the energy after a number of turns. -/
noncomputable def energy (κ turns : ℝ) : ℝ := exp (-κ * (2 * π * turns))

/-- `coherence(t)` of the cat, `|α|² = a²`: how much of the interference is left. -/
noncomputable def coherence (a κ turns : ℝ) : ℝ := exp (2 * a ^ 2 * (exp (-κ * (2 * π * turns)) - 1))

/-- `loss` is what the slider says: the share of the energy that is gone after one turn. -/
theorem loss_per_turn {loss : ℝ} (h : loss < 1) : energy (kappa loss) 1 = 1 - loss := by
  rw [energy, kappa, show -(-log (1 - loss) / (2 * π)) * (2 * π * 1) = log (1 - loss) by field_simp, exp_log (by linarith)]

/-- **Half the interference is gone** at the time that `halves` gives, if the two parts are far enough apart. -/
theorem half_interference {a κ : ℝ} (hκ : κ ≠ 0) (ha : log 2 < 2 * a ^ 2) : coherence a κ (-log (1 - log 2 / (2 * a ^ 2)) / κ / (2 * π)) = 1 / 2 := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h3 : (0 : ℝ) < 2 * a ^ 2 := h2.trans ha
  have ha0 : a ≠ 0 := by rintro rfl; simp at h3
  have h4 : 0 < 1 - log 2 / (2 * a ^ 2) := by rw [sub_pos, div_lt_one h3]; exact ha
  rw [coherence, show -κ * (2 * π * (-log (1 - log 2 / (2 * a ^ 2)) / κ / (2 * π))) = log (1 - log 2 / (2 * a ^ 2)) by field_simp, exp_log h4]
  rw [show 2 * a ^ 2 * (1 - log 2 / (2 * a ^ 2) - 1) = -log 2 by field_simp; ring, exp_neg, exp_log (by norm_num)]
  norm_num

/-- **If they are closer than that, half of it never goes**, which is the `Infinity` of the code. -/
theorem never_half {a κ : ℝ} (ha : 2 * a ^ 2 ≤ log 2) (turns : ℝ) : 1 / 2 < coherence a κ turns := by
  have h : (1 / 2 : ℝ) = exp (-log 2) := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  rw [h, coherence]
  refine exp_lt_exp.2 ?_
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have e := exp_pos (-κ * (2 * π * turns))
  rcases (sq_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  · nlinarith

/-- Half the energy is gone at the other time. -/
theorem half_energy {κ : ℝ} (hκ : κ ≠ 0) : energy κ (log 2 / κ / (2 * π)) = 1 / 2 := by
  rw [energy, show -κ * (2 * π * (log 2 / κ / (2 * π))) = -log 2 by field_simp, exp_neg, exp_log (by norm_num)]; norm_num

/-! ### A box in which everything comes back -/

section carpet
variable {ι : Type*} (s : Finset ι) (p E : ι → ℝ)

/-- `returned(state, t)`, with the chances `p` of the levels `E`. -/
noncomputable def returned (t : ℝ) : ℝ := (∑ i ∈ s, p i * cos (E i * t)) ^ 2 + (-∑ i ∈ s, p i * sin (E i * t)) ^ 2

/-- **It is `|⟨Ψ(0)|Ψ(t)⟩|²`** for `Ψ(t) = Σ cᵢ e^{-iEᵢt}φᵢ`, with `p = |c|²`. -/
theorem returned_eq (t : ℝ) : returned s p E t = ‖∑ i ∈ s, (p i : ℂ) * Complex.exp (-(E i * t : ℝ) * Complex.I)‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, returned]
  have e : ∀ i, (p i : ℂ) * Complex.exp (-(E i * t : ℝ) * Complex.I) = (p i * cos (E i * t) : ℝ) + (-(p i * sin (E i * t)) : ℝ) * Complex.I := fun i => by
    rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]; push_cast; ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum, Finset.sum_neg_distrib,
      Complex.normSq_add_mul_I]

/-- It never gets above what it was at the start. -/
theorem returned_le (hp : ∀ i ∈ s, 0 ≤ p i) (t : ℝ) : returned s p E t ≤ returned s p E 0 := by
  have h0 : returned s p E 0 = (∑ i ∈ s, p i) ^ 2 := by simp [returned]
  rw [h0, returned_eq]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)) 2
  rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs, abs_of_nonneg (hp i hi)]

/-- **With the energies `n²E₁` of a box the wave is back after `period = 2π/E₁`**, whatever it is made of. -/
theorem returned_whole (n : ι → ℕ) {E₁ : ℝ} (hE : E₁ ≠ 0) : returned s p (fun i => (n i) ^ 2 * E₁) (2 * π / E₁) = returned s p (fun i => (n i) ^ 2 * E₁) 0 := by
  have e : ∀ i, (n i : ℝ) ^ 2 * E₁ * (2 * π / E₁) = ((n i ^ 2 : ℕ) : ℝ) * (2 * π) := fun i => by push_cast; field_simp
  simp only [returned, e, cos_nat_mul_two_pi, mul_zero, cos_zero, sin_zero]
  have : ∀ i, sin (((n i ^ 2 : ℕ) : ℝ) * (2 * π)) = 0 := fun i => by
    rw [show ((n i ^ 2 : ℕ) : ℝ) * (2 * π) = ((2 * n i ^ 2 : ℕ) : ℝ) * π by push_cast; ring, sin_nat_mul_pi]
  simp only [this, mul_zero, Finset.sum_const_zero]

/-- **After half of it the wave is its own mirror image**, but for a sign: `c i` are its shares of the states `sin(nπx)`. -/
theorem mirrored (c : ι → ℂ) (n : ι → ℕ) {E₁ : ℝ} (hE : E₁ ≠ 0) (x : ℝ) :
    ∑ i ∈ s, c i * Complex.exp (-((n i) ^ 2 * E₁ * (2 * π / E₁ / 2) : ℝ) * Complex.I) * (sin (n i * π * x) : ℝ) = -∑ i ∈ s, c i * (sin (n i * π * (1 - x)) : ℝ) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (n i : ℝ) ^ 2 * E₁ * (2 * π / E₁ / 2) = ((n i ^ 2 : ℕ) : ℝ) * π := by push_cast; field_simp
  have e2 : Complex.exp (-(((n i ^ 2 : ℕ) : ℝ) * π : ℝ) * Complex.I) = ((-1) ^ n i : ℝ) := by
    rw [← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg, sin_nat_mul_pi, cos_nat_mul_pi]
    have : ((-1 : ℝ)) ^ (n i ^ 2) = (-1) ^ n i := by
      rcases Nat.even_or_odd (n i) with h | h
      · rw [h.neg_one_pow, (h.pow_of_ne_zero two_ne_zero).neg_one_pow]
      · rw [h.neg_one_pow, (h.pow).neg_one_pow]
    rw [this]; simp
  have e3 : sin (n i * π * (1 - x)) = -((-1) ^ n i * sin (n i * π * x)) := by
    rw [show n i * π * (1 - x) = n i * π - n i * π * x by ring, sin_nat_mul_pi_sub]
  rw [e1, e2, e3]; push_cast; ring

end carpet

/-! ### Fringes that move -/

/-- `at(p)` in `fringePhase`: the part of a curve that has the wave number `q`, over `n` rows at the places `y`. -/
noncomputable def share (q : ℝ) (n : ℕ) (y curve : ℕ → ℝ) : ℂ := ∑ j ∈ Finset.range n, (curve j : ℂ) * Complex.exp ((q * y j : ℝ) * Complex.I)

/-- `fringePhase`, from the two shares: `atan2` is `arg`, and `%` of a positive number is what is left over from whole multiples. -/
noncomputable def fringePhase (a b : ℂ) : ℝ := let d := (a.arg - b.arg) * 180 / π + 720; d - 360 * ⌊d / 360⌋

/-- **It gives the angle between the two**, in degrees from 0 to 360: if the share of the curve is that of the reference turned by `φ`, and larger or smaller by
any factor, it is `φ` but for whole turns. -/
theorem fringe_phase {b : ℂ} (hb : b ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) : let r := fringePhase (ρ * Complex.exp (φ * Complex.I) * b) b
    0 ≤ r ∧ r < 360 ∧ ∃ k : ℤ, r = φ * 180 / π + 360 * k := by
  intro r
  have hr : r = fringePhase (ρ * Complex.exp (φ * Complex.I) * b) b := rfl
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (ρ * Complex.exp (φ * Complex.I) * b).arg - b.arg = φ + 2 * π * m := by
    have h1 : ((ρ * Complex.exp (φ * Complex.I) * b).arg : Real.Angle) = ((φ + b.arg : ℝ) : Real.Angle) := by
      rw [Complex.arg_mul_coe_angle (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)) hb, Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I]
      simp
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
    exact ⟨m, by linarith⟩
  set d := ((ρ * Complex.exp (φ * Complex.I) * b).arg - b.arg) * 180 / π + 720 with hd
  have hr' : r = d - 360 * ⌊d / 360⌋ := hr
  have f1 := Int.floor_le (d / 360)
  have f2 := Int.lt_floor_add_one (d / 360)
  refine ⟨by rw [hr']; linarith, by rw [hr']; linarith, m + 2 - ⌊d / 360⌋, ?_⟩
  rw [hr', hd, hm]; push_cast
  field_simp; ring

/-- **A pattern moved by `m` rows** has its share turned by `q` times the distance, here for one that is empty within `m` rows of the end that it moves to. With
`q = 2π/spacing` that is `360°` for each fringe. -/
theorem moved_rows (q y₀ dy : ℝ) (n m : ℕ) (reference : ℕ → ℝ) (h : ∀ j, n ≤ j + m → reference j = 0) :
    share q n (fun j => y₀ + j * dy) (fun j => if m ≤ j then reference (j - m) else 0)
      = Complex.exp ((q * (m * dy) : ℝ) * Complex.I) * share q n (fun j => y₀ + j * dy) reference := by
  rw [share, share, Finset.mul_sum]
  rcases le_or_gt n m with hn | hn
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro j _; rw [h j (by omega)]; simp
    · intro j hj; rw [ite_eq_right (by have := Finset.mem_range.1 hj; omega)]; simp
  · obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun j hj => by rw [ite_eq_right (by have := Finset.mem_range.1 hj; omega)]; simp, zero_add, Nat.add_comm m k,
        Finset.sum_range_add,
      Finset.sum_eq_zero (s := Finset.range m) fun j _ => by rw [h (k + j) (by omega)]; simp, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring

/-! ### Round a solenoid -/

/-- `turn` in `DoubleSlit`: the phase that the packet is given at the place `(x, y)` from the middle of the tube, `(atan2(y, x) + 2π) % 2π` being the angle from
0 to a whole turn. -/
noncomputable def turn (flux : ℝ) (z : ℂ) : ℝ := -flux * ((z.arg + 2 * π - 2 * π * ⌊(z.arg + 2 * π) / (2 * π)⌋) - π)

/-- **The phase goes evenly with the angle** round the tube, `-flux` for each radian, and is 0 straight before it, where the packet comes from. The potential of
a flux of `-flux` whole quanta, which the electron's charge makes of it, has `-flux/r` along the circle of radius `r`: so the packet starts as the free one
does, in the gauge of the tube. -/
theorem turn_polar (flux : ℝ) {r θ : ℝ} (hr : 0 < r) (h0 : 0 ≤ θ) (h1 : θ < 2 * π) : turn flux (r * Complex.exp (θ * Complex.I)) = -flux * (θ - π) := by
  have hp := pi_pos
  rw [turn, Complex.arg_real_mul _ hr]
  rcases le_or_gt θ π with h | h
  · have a : (Complex.exp (θ * Complex.I)).arg = θ := by rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩]
    have f : ⌊(θ + 2 * π) / (2 * π)⌋ = 1 := by
      rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      push_cast; constructor <;> linarith
    rw [a, f]; push_cast; ring
  · have a : (Complex.exp (θ * Complex.I)).arg = θ - 2 * π := by
      rw [show (θ * Complex.I : ℂ) = ((θ - 2 * π : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
        Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩]
    have f : ⌊(θ - 2 * π + 2 * π) / (2 * π)⌋ = 0 := by
      rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      push_cast; constructor <;> linarith
    rw [a, f]; push_cast; ring

/-- **Behind the tube the two ways round it differ** by a whole turn for each unit of flux: at an angle `ε` above the line straight on and `ε` below it the
phases are `2π flux` apart, less `2ε flux`. So a whole number of quanta moves no fringe. -/
theorem turn_round (flux : ℝ) {r ε : ℝ} (hr : 0 < r) (h0 : 0 < ε) (h1 : ε < π) :
    turn flux (r * Complex.exp (ε * Complex.I)) - turn flux (r * Complex.exp ((2 * π - ε : ℝ) * Complex.I)) = 2 * π * flux - 2 * ε * flux := by
  have hp := pi_pos
  rw [turn_polar flux hr h0.le (by linarith), turn_polar flux hr (by linarith) (by linarith)]; ring

end QMKitChecks.Fades
