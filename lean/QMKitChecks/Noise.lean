/-
Noise on all states of a qubit at once: `demos/parts/qubit-noise.js` and `docs/decoherence.md`.
-/
import QMKitChecks.DecayLab

/-!
# What three kinds of noise do to the Bloch ball

* `dephased`, `depolarised`, `damped` : **with the jumps of `jumpsOf`, the master equation moves the arrow `(x, y, z)` as the lab says**: the part across the axis falls
  at the rate `Γ`, or all of it, or the height goes to its rest at `Γ` and the part across at `Γ/2`.
* `fades`, `fades_only` : the exponentials on the page solve that, and nothing else does.
* `inside` : damping, in cold surroundings or in warm ones, keeps every state in the ball.
* `limit_iff` : **a map that draws the ball up to the state 0 keeps it inside itself exactly if `a² ≤ c`**, where `a` is left of the part across and `c` of the
  distance from the top. `times_iff` : for exponentials that is `T₂ ≤ 2T₁`.
* `leak_whole`, `leak_across`, `leak_height`, `leak_pure` : a step of the single qubits under damping has chances that add up to 1 and the right mean, and leaves a pure
  state pure.
-/

namespace QMKitChecks.Noise

open Matrix DecayLab

/-- `ρ = ½(1 + xσx + yσy + zσz)`. -/
noncomputable def state (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(1 + z) / 2, (x - y * Complex.I) / 2; (x + y * Complex.I) / 2, (1 - z) / 2]

/-- How `ρ` changes when the arrow does by `(x, y, z)`. -/
noncomputable def change (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![z / 2, (x - y * Complex.I) / 2; (x + y * Complex.I) / 2, -z / 2]

/-- The Pauli matrices, and the fall from 1 to 0 and back. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
@[inherit_doc σx] noncomputable def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
@[inherit_doc σx] def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
@[inherit_doc σx] def fall : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
@[inherit_doc σx] def rise : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- A jump with the root of its rate in it counts as often as the rate says. -/
lemma part_root {g : ℝ} (hg : 0 ≤ g) (A ρ : Matrix (Fin 2) (Fin 2) ℂ) : part (((√g : ℝ) : ℂ) • A) ρ = (g : ℂ) • part A ρ := by
  have h : ((√g : ℝ) : ℂ) * ((√g : ℝ) : ℂ) = g := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hg]
  simp only [part, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul, h, smul_sub, smul_add]
  congr 2 <;> congr 1 <;> ring

lemma part_z (x y z : ℝ) : part σz (state x y z) = change (-2 * x) (-2 * y) 0 := by
  have h : σzᴴ = σz := by ext i j; fin_cases i <;> fin_cases j <;> simp [σz]
  rw [part, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [σz, state, change] <;> ring

lemma part_x (x y z : ℝ) : part σx (state x y z) = change 0 (-2 * y) (-2 * z) := by
  have h : σxᴴ = σx := by ext i j; fin_cases i <;> fin_cases j <;> simp [σx]
  rw [part, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx, state, change] <;> ring

lemma part_y (x y z : ℝ) : part σy (state x y z) = change (-2 * x) 0 (-2 * z) := by
  have h : σyᴴ = σy := by ext i j; fin_cases i <;> fin_cases j <;> simp [σy]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
  rw [part, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [σy, state, change] <;> ring_nf <;> simp only [hI, hI3] <;> ring

lemma part_fall (x y z : ℝ) : part fall (state x y z) = change (-(1 / 2) * x) (-(1 / 2) * y) (1 - z) := by
  have h : fallᴴ = rise := by ext i j; fin_cases i <;> fin_cases j <;> simp [fall, rise]
  rw [part, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [fall, rise, state, change] <;> ring

lemma part_rise (x y z : ℝ) : part rise (state x y z) = change (-(1 / 2) * x) (-(1 / 2) * y) (-1 - z) := by
  have h : riseᴴ = fall := by ext i j; fin_cases i <;> fin_cases j <;> simp [fall, rise]
  rw [part, h]
  ext i j; fin_cases i <;> fin_cases j <;> simp [fall, rise, state, change] <;> ring

lemma change_smul (g x y z : ℝ) : (g : ℂ) • change x y z = change (g * x) (g * y) (g * z) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [change] <;> ring

lemma change_add (x y z x' y' z' : ℝ) : change x y z + change x' y' z' = change (x + x') (y + y') (z + z') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [change] <;> ring

/-- **Dephasing**: the part across `z` falls at the rate `Γ`, and the height stays. -/
theorem dephased {Γ : ℝ} (hΓ : 0 ≤ Γ) (x y z : ℝ) : Master.gen 0 [((√(Γ / 2) : ℝ) : ℂ) • σz] 1 (state x y z) = change (-Γ * x) (-Γ * y) 0 := by
  rw [gen_parts, List.map_singleton, List.sum_singleton, part_root (by positivity), part_z, change_smul]
  congr 1 <;> ring

/-- **Depolarising**: all of the arrow falls at the rate `Γ`. -/
theorem depolarised {Γ : ℝ} (hΓ : 0 ≤ Γ) (x y z : ℝ) :
    Master.gen 0 [((√(Γ / 4) : ℝ) : ℂ) • σx, ((√(Γ / 4) : ℝ) : ℂ) • σy, ((√(Γ / 4) : ℝ) : ℂ) • σz] 1 (state x y z) = change (-Γ * x) (-Γ * y) (-Γ * z) := by
  have h : 0 ≤ Γ / 4 := by positivity
  rw [gen_parts]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, part_root h, part_x, part_y, part_z, change_smul, change_add]
  congr 1 <;> ring

/-- **Amplitude damping**, with a share `w` of the jumps going up: the height goes to `1 - 2w` at the rate `Γ`, and the part across falls at half that rate. -/
theorem damped {Γ w : ℝ} (hΓ : 0 ≤ Γ) (h0 : 0 ≤ w) (h1 : w ≤ 1) (x y z : ℝ) :
    Master.gen 0 [((√(Γ * (1 - w)) : ℝ) : ℂ) • fall, ((√(Γ * w) : ℝ) : ℂ) • rise] 1 (state x y z) = change (-(Γ / 2) * x) (-(Γ / 2) * y) (-Γ * (z - (1 - 2 * w))) := by
  have hc : 0 ≤ Γ * (1 - w) := mul_nonneg hΓ (by linarith)
  have hh : 0 ≤ Γ * w := mul_nonneg hΓ h0
  rw [gen_parts]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, part_root hc, part_root hh, part_fall, part_rise, change_smul, change_add]
  congr 1 <;> ring

/-- The closed forms of the page: what goes to its rest `e` at the rate `Γ`. -/
theorem fades (Γ e q t : ℝ) : HasDerivAt (fun t => e + Real.exp (-Γ * t) * (q - e)) (-Γ * ((e + Real.exp (-Γ * t) * (q - e)) - e)) t := by
  have h : HasDerivAt (fun t => Real.exp (-Γ * t)) (Real.exp (-Γ * t) * (-Γ * 1)) t := ((hasDerivAt_id t).const_mul (-Γ)).exp
  exact ((h.mul_const (q - e)).const_add e).congr_deriv (by ring)

/-- Nothing else solves it: whatever goes to `e` at the rate `Γ` is that. -/
theorem fades_only {Γ e : ℝ} {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (-Γ * (f t - e)) t) (t : ℝ) : f t = e + Real.exp (-Γ * t) * (f 0 - e) := by
  have hg : ∀ s, HasDerivAt (fun s => Real.exp (Γ * s) * (f s - e)) 0 s := fun s => by
    have h : HasDerivAt (fun s => Real.exp (Γ * s)) (Real.exp (Γ * s) * (Γ * 1)) s := ((hasDerivAt_id s).const_mul Γ).exp
    exact (h.mul ((hf s).sub_const e)).congr_deriv (by ring)
  have h := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  rw [← h, ← mul_assoc, ← Real.exp_add]
  simp

/-- Damping keeps every state in the ball: `c` is left of the height's distance from its rest `e`, and `√c` of the part across. -/
theorem inside {x y z e c : ℝ} (hr : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) (he : e ^ 2 ≤ 1) (h0 : 0 ≤ c) (h1 : c ≤ 1) : c * x ^ 2 + c * y ^ 2 + (e + c * (z - e)) ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sq_nonneg (z - e)), mul_nonneg h0 (sub_nonneg.2 hr), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 he)]

/-- **How little the part across has to fall when the ball is drawn up to the top.** Every pure state stays in the ball exactly if `a² ≤ c`. -/
theorem limit_iff {a c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : (∀ x z : ℝ, x ^ 2 + z ^ 2 = 1 → (a * x) ^ 2 + (1 - c * (1 - z)) ^ 2 ≤ 1) ↔ a ^ 2 ≤ c := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have ha : 0 < a ^ 2 := lt_of_le_of_lt h0 hc
    -- A state this little below the top, as `u = 1 - z`, already comes out.
    set u := (a ^ 2 - c) / a ^ 2 with hu
    have up : 0 < u := div_pos (by linarith) ha
    have u1 : u ≤ 1 := (div_le_one ha).2 (by linarith)
    have ua : u * a ^ 2 = a ^ 2 - c := div_mul_cancel₀ _ ha.ne'
    have hx : 0 ≤ u * (2 - u) := mul_nonneg up.le (by linarith)
    have := h (√(u * (2 - u))) (1 - u) (by rw [Real.sq_sqrt hx]; ring)
    rw [mul_pow, Real.sq_sqrt hx] at this
    have key : u * (a ^ 2 * (2 - u) - 2 * c + c ^ 2 * u) ≤ 0 := by nlinarith
    have : a ^ 2 * (2 - u) - 2 * c + c ^ 2 * u ≤ 0 := by
      by_contra hp
      push Not at hp
      nlinarith [mul_pos up hp]
    nlinarith [mul_nonneg (sq_nonneg c) up.le]
  · intro h x z hr
    have := inside (x := x) (y := 0) (z := z) (e := 1) (c := c) (by linarith) (by norm_num) h0 h1
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg x)]

/-- With `a = e^{-t/T₂}` and `c = e^{-t/T₁}` that is `T₂ ≤ 2T₁`. -/
theorem times_iff {T₁ T₂ t : ℝ} (h₁ : 0 < T₁) (h₂ : 0 < T₂) (ht : 0 < t) :
    (∀ x z : ℝ, x ^ 2 + z ^ 2 = 1 → (Real.exp (-(t / T₂)) * x) ^ 2 + (1 - Real.exp (-(t / T₁)) * (1 - z)) ^ 2 ≤ 1) ↔ T₂ ≤ 2 * T₁ := by
  rw [limit_iff (Real.exp_pos _).le (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))), ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  constructor
  · intro h
    have h' : t / T₁ ≤ 2 * (t / T₂) := by linarith
    rw [div_le_iff₀ h₁] at h'
    have : t * T₂ ≤ 2 * t * T₁ := by
      calc t * T₂ ≤ 2 * (t / T₂) * T₁ * T₂ := mul_le_mul_of_nonneg_right h' h₂.le
        _ = 2 * t * T₁ := by field_simp
    nlinarith
  · intro h
    have : t / (2 * T₁) ≤ t / T₂ := div_le_div_of_nonneg_left ht.le h₂ h
    have e : t / (2 * T₁) = t / T₁ / 2 := by field_simp
    linarith

/-! ### One step of the single qubits, `#leak`

`l` is `lost`, `w` is `warm`, and `(1 + z)/2` and `(1 - z)/2` are the chances of 0 and 1. A quantum goes out, one comes in, or nothing happens, which itself is
either of two things: that none went out, or that none came in. -/

/-- The four chances add up to 1. -/
theorem leak_whole (z l w : ℝ) :
    (1 - w) * l * ((1 - z) / 2) + w * l * ((1 + z) / 2) + ((1 - w) * (1 - l * ((1 - z) / 2)) + w * (1 - l * ((1 + z) / 2))) = 1 := by ring

/-- The mean of the part across: `k = √(1 - l)` of it is left. After a jump there is none. -/
theorem leak_across (x z k w : ℝ) {l : ℝ} (hd : 1 - l * ((1 - z) / 2) ≠ 0) (hu : 1 - l * ((1 + z) / 2) ≠ 0) :
    (1 - w) * (1 - l * ((1 - z) / 2)) * (x * k / (1 - l * ((1 - z) / 2))) + w * (1 - l * ((1 + z) / 2)) * (x * k / (1 - l * ((1 + z) / 2))) = k * x := by
  rw [mul_assoc (1 - w), mul_div_cancel₀ _ hd, mul_assoc w, mul_div_cancel₀ _ hu]; ring

/-- The mean height: it has gone the share `l` of the way to `1 - 2w`. -/
theorem leak_height (z w : ℝ) {l : ℝ} (hd : 1 - l * ((1 - z) / 2) ≠ 0) (hu : 1 - l * ((1 + z) / 2) ≠ 0) :
    (1 - w) * l * ((1 - z) / 2) * 1 + w * l * ((1 + z) / 2) * (-1)
      + (1 - w) * (1 - l * ((1 - z) / 2)) * (((1 + z) / 2 - (1 - z) / 2 * (1 - l)) / (1 - l * ((1 - z) / 2)))
      + w * (1 - l * ((1 + z) / 2)) * (((1 + z) / 2 * (1 - l) - (1 - z) / 2) / (1 - l * ((1 + z) / 2)))
      = (1 - 2 * w) + (1 - l) * (z - (1 - 2 * w)) := by
  rw [mul_assoc (1 - w) (1 - l * ((1 - z) / 2)), mul_div_cancel₀ _ hd, mul_assoc w (1 - l * ((1 + z) / 2)), mul_div_cancel₀ _ hu]; ring

/-- A pure state for which nothing went out is still pure. -/
theorem leak_pure {x y z l k : ℝ} (hr : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hk : k ^ 2 = 1 - l) (hd : 1 - l * ((1 - z) / 2) ≠ 0) :
    (x * k / (1 - l * ((1 - z) / 2))) ^ 2 + (y * k / (1 - l * ((1 - z) / 2))) ^ 2 + (((1 + z) / 2 - (1 - z) / 2 * (1 - l)) / (1 - l * ((1 - z) / 2))) ^ 2 = 1 := by
  rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hd), mul_pow, mul_pow, hk]
  linear_combination (1 - l) * hr

end QMKitChecks.Noise
