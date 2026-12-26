/-
Laser cooling: the push of six beams on an atom in a field, as `cooling.trap` works it out, and as the cooling arcade does once more in `demos/parts/mot.js`.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Cast

/-!
# Light that slows atoms and holds them

* `share_light`, `share_whole`, `share_alike` : how a beam of circular light is divided among the three lines of an atom, whose states are counted along the field
  at the atom. The shares are the squares of the overlaps, they add up to 1, and six beams together drive all three lines alike.
* `at_rest` : for an atom that sees all light at one frequency, the photons it takes are those of the optical Bloch equations.
* `taken_nonneg`, `taken_most` : no part of the light is taken faster than `γ/2`, however strong it is.
* `slow_push` : **a slow atom near the middle is pushed by `−damping·v − stiffness·z`**, with half of the stiffness across the axis of the coils. This is for the code's
  own sum over 18 parts, in every direction, and with beams of any width.
* `damping_pos` : it is slowed exactly for light below its line. Above it the same light speeds it up.
* `out_third`, `balance`, `warms` : `kT` is where the kicks of the photons and the friction balance, and every mean energy goes there.
* `coldest_least`, `coldest_only`, `doppler_limit` : `coldest` is the lowest `kT` for that much light, at one detuning only, and none is below `ħγ/2`.

For the arcade: `quick_right` bounds what its shorter sum for slow atoms leaves out, `drawn` is the chance of `n` photons in a step, `step_short` says that its step is
short beside the time in which atoms slow down, and `pairs_right` that helium atoms vanish as `−βn²` says.

Not here: how close the formula for the light that counts (`full`) is to the exact equations for a *moving* atom. It is a formula put between two limits, both of which are
right, and `tests/symbolic/cooling.py` holds it against the optical Bloch equations in numbers.
-/

namespace QMKitChecks.Cooling

open Real Filter Topology Finset

/-! ### How a beam is divided -/

/-- What of a beam drives the lines that shift up, not at all, and down. `t` is the cosine between the beam's spin and the field. -/
noncomputable def share (t : ℝ) : Fin 3 → ℝ := ![(1 + t) ^ 2 / 4, (1 - t ^ 2) / 2, (1 - t) ^ 2 / 4]

/-- By how many shifts each of them moves. -/
def up : Fin 3 → ℝ := ![1, 0, -1]

/-- **The shares are the squares of the overlaps** of light `(1, i, 0)/√2`, which turns about z, with the three polarisations about a field at an angle with cosine `c`
and sine `s`. -/
theorem share_light {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    Complex.normSq (((c : ℂ) * 1 + -Complex.I * Complex.I + -(s : ℂ) * 0) / 2) = share c 0 ∧
      Complex.normSq ((s : ℂ) * 1 + 0 * Complex.I + (c : ℂ) * 0) / 2 = share c 1 ∧
      Complex.normSq (((c : ℂ) * 1 + Complex.I * Complex.I + -(s : ℂ) * 0) / 2) = share c 2 := by
  have a : ((c : ℂ) * 1 + -Complex.I * Complex.I + -(s : ℂ) * 0) / 2 = (((1 + c) / 2 : ℝ) : ℂ) := by
    push_cast; linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
  have b : ((c : ℂ) * 1 + Complex.I * Complex.I + -(s : ℂ) * 0) / 2 = (((c - 1) / 2 : ℝ) : ℂ) := by
    push_cast; linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  have e : (s : ℂ) * 1 + 0 * Complex.I + (c : ℂ) * 0 = ((s : ℝ) : ℂ) := by ring
  rw [a, b, e]
  simp only [Complex.normSq_ofReal, share, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine ⟨by ring, by linear_combination h / 2, by ring⟩

/-- Nothing of a beam is lost, and no share is below 0. -/
theorem share_whole (t : ℝ) : ∑ q, share t q = 1 ∧ (t ^ 2 ≤ 1 → ∀ q, 0 ≤ share t q) := by
  constructor
  · simp [Fin.sum_univ_three, share]; ring
  · intro h q; fin_cases q <;> simp [share] <;> positivity

/-- The mean shift of the parts of a beam is the cosine. -/
theorem share_shift (t : ℝ) : ∑ q, share t q * up q = t := by simp [Fin.sum_univ_three, share, up]; ring

/-- **Six beams drive the three lines alike**, whatever the field's direction `n` is and whichever way each pair of beams turns. -/
theorem share_alike {n turn : Fin 3 → ℝ} (hn : ∑ a, n a ^ 2 = 1) (ht : ∀ a, turn a ^ 2 = 1) (q : Fin 3) :
    ∑ a, (share (turn a * n a) q + share (-(turn a * n a)) q) = 2 := by
  have e (a) : (turn a * n a) ^ 2 = n a ^ 2 := by rw [mul_pow, ht, one_mul]
  have f (a) : share (turn a * n a) q + share (-(turn a * n a)) q = if q = 1 then 1 - n a ^ 2 else (1 + n a ^ 2) / 2 := by
    rw [← e a]; fin_cases q <;> simp [share] <;> ring
  simp only [f]
  split_ifs <;> simp only [Fin.sum_univ_three] at hn ⊢ <;> linarith

/-! ### How fast light is taken -/

/-- What an atom takes of part `i` of the light, in photons a unit of time, if part `j` has `L j` times the saturation intensity and is `D j` linewidths above its line. -/
noncomputable def taken {ι : Type*} [Fintype ι] (γ : ℝ) (L D : ι → ℝ) (i : ι) : ℝ :=
  γ / 2 * L i / (1 + (∑ j, L j / (1 + 4 * (D i - D j) ^ 2 / (1 + (∑ l, L l) / 2))) + 4 * D i ^ 2)

/-- **At rest it is the steady state of the optical Bloch equations.** `p` is the chance to be excited, `x` and `y` the two halves of the dipole, `S` all the light against
saturation, `d` the detuning in linewidths, and the unit of time is `1/γ`. -/
theorem at_rest {S : ℝ} (hS : 0 ≤ S) (d p x y : ℝ) (hp : √(S / 2) * y - p = 0) (hx : -d * y - x / 2 = 0) (hy : d * x - y / 2 + √(S / 2) * (1 / 2 - p) = 0) :
    p = S / 2 / (1 + S + 4 * d ^ 2) := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ S / 2)
  rw [eq_div_iff (by positivity)]
  linear_combination -(1 + 4 * d ^ 2) * hp - 2 * √(S / 2) * hy - 4 * d * √(S / 2) * hx + (1 - 2 * p) * h

variable {ι : Type*} [Fintype ι]

private theorem full_ge {L D : ι → ℝ} (hL : ∀ i, 0 ≤ L i) (i : ι) : L i ≤ ∑ j, L j / (1 + 4 * (D i - D j) ^ 2 / (1 + (∑ l, L l) / 2)) := by
  have h0 : 0 ≤ ∑ l, L l := sum_nonneg fun l _ => hL l
  refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => L j / (1 + 4 * (D i - D j) ^ 2 / (1 + (∑ l, L l) / 2))) (fun j _ => ?_) (mem_univ i))
  · simp
  · exact div_nonneg (hL j) (by positivity)

theorem taken_nonneg {γ : ℝ} (hγ : 0 ≤ γ) {L D : ι → ℝ} (hL : ∀ i, 0 ≤ L i) (i : ι) : 0 ≤ taken γ L D i := by
  have := (hL i).trans (full_ge (D := D) hL i); have := hL i
  exact div_nonneg (by positivity) (by positivity)

/-- **Strong light cannot push harder than this**: no part is taken more often than `γ/2` times what it would saturate by itself, and that is below `γ/2`. -/
theorem taken_most {γ : ℝ} (hγ : 0 < γ) {L D : ι → ℝ} (hL : ∀ i, 0 ≤ L i) (i : ι) : taken γ L D i ≤ γ / 2 * (L i / (1 + L i)) ∧ γ / 2 * (L i / (1 + L i)) < γ / 2 := by
  have h := full_ge (D := D) hL i; have h' := hL i
  constructor
  · rw [taken, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left h' (by positivity) (by nlinarith [sq_nonneg (D i)])) (by positivity)
  · have : L i / (1 + L i) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith

/-- If all parts are seen at the same frequency they saturate the atom together. -/
theorem taken_same (γ : ℝ) (L : ι → ℝ) (d : ℝ) (i : ι) : taken γ L (fun _ => d) i = γ / 2 * L i / (1 + ∑ j, L j + 4 * d ^ 2) := by simp [taken]

/-- What the parts of the light do to the first order, when the atom has only just begun to see them apart: each changes by its own shift alone. -/
theorem taken_deriv (γ : ℝ) {L : ℝ → ι → ℝ} (hL : ∀ i, HasDerivAt (fun t => L t i) 0 0) (h0 : ∀ i, 0 ≤ L 0 i) (d : ℝ) (c : ι → ℝ) (i : ι) :
    HasDerivAt (fun t => taken γ (L t) (fun j => d - t * c j) i) (γ / 2 * L 0 i * (8 * d * c i) / (1 + ∑ j, L 0 j + 4 * d ^ 2) ^ 2) 0 := by
  have hS : 0 ≤ ∑ j, L 0 j := sum_nonneg fun j _ => h0 j
  have hsum : HasDerivAt (fun t => ∑ l, L t l) 0 0 := by simpa using HasDerivAt.fun_sum (u := univ) fun l _ => hL l
  have hwide : HasDerivAt (fun t => 1 + (∑ l, L t l) / 2) 0 0 := by simpa using (hsum.div_const 2).const_add 1
  have line (j) : HasDerivAt (fun t : ℝ => d - t * c j) (-c j) 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (c j)).const_sub d
  have hw : (1 + (∑ l, L 0 l) / 2) ≠ 0 := by positivity
  have hfull : HasDerivAt (fun t => ∑ j, L t j / (1 + 4 * ((d - t * c i) - (d - t * c j)) ^ 2 / (1 + (∑ l, L t l) / 2))) 0 0 := by
    have one (j) : HasDerivAt (fun t => L t j / (1 + 4 * ((d - t * c i) - (d - t * c j)) ^ 2 / (1 + (∑ l, L t l) / 2))) 0 0 := by
      have h := (hL j).fun_div (((((((line i).fun_sub (line j)).fun_pow 2).const_mul 4).fun_div hwide hw)).const_add 1) (by simp)
      refine h.congr_deriv ?_
      simp
    simpa using HasDerivAt.fun_sum (u := univ) fun j _ => one j
  have hden := (hfull.const_add 1).fun_add (((line i).fun_pow 2).const_mul 4)
  have hne : (1 + (∑ j, L 0 j / (1 + 4 * ((d - 0 * c i) - (d - 0 * c j)) ^ 2 / (1 + (∑ l, L 0 l) / 2))) + 4 * (d - 0 * c i) ^ 2) ≠ 0 := by
    simp; positivity
  refine (((hL i).const_mul (γ / 2)).fun_div hden hne).congr_deriv ?_
  simp
  ring

/-! ### Six beams and a field -/

/-- The beams, by axis and side, with their three parts. -/
abbrev Part := (Fin 3 × Fin 2) × Fin 3

/-- Which way a beam pushes. -/
def side : Fin 2 → ℝ := ![1, -1]
/-- The light on the axis of the coils turns one way, and across it the other. -/
def spin : Fin 3 → ℝ := ![-1, -1, 1]
/-- What a field of two coils is along each axis, against its slope along z. -/
noncomputable def slope : Fin 3 → ℝ := ![-(1 / 2), -(1 / 2), 1]

/-- Everything that `trap` is given: the detuning `δ`, the light `s` of each beam, the gradient, `w = 2/waist²` (0 for beams without an edge), and the units. -/
structure Setting where
  (δ s gradient w moment γ k ħ : ℝ)

namespace Setting
variable (T : Setting)

/-- `shift`: by how many linewidths the field moves the line, a unit of length from the middle. -/
noncomputable def shift : ℝ := T.moment * T.gradient / (T.ħ * T.γ)
noncomputable def field (x : Fin 3 → ℝ) (a : Fin 3) : ℝ := T.shift * slope a * x a
noncomputable def size (x : Fin 3 → ℝ) : ℝ := √(∑ a, T.field x a ^ 2)
/-- `along`: the field's direction, which is z where there is no field. -/
noncomputable def along (x : Fin 3 → ℝ) (a : Fin 3) : ℝ := if T.size x = 0 then (if a = 2 then 1 else 0) else T.field x a / T.size x
noncomputable def bright (x : Fin 3 → ℝ) (a : Fin 3) : ℝ := T.s * exp (-T.w * ∑ i, if i = a then 0 else x i ^ 2)

/-- The parts of the light at `x`, for a field along `n`. -/
noncomputable def light (n x : Fin 3 → ℝ) (i : Part) : ℝ := T.bright x i.1.1 * share (side i.1.2 * (spin i.1.1 * n i.1.1)) i.2
/-- Their detunings in linewidths, for an atom that has the velocity `v` in a field of the size `B`. -/
noncomputable def seen (v : Fin 3 → ℝ) (B : ℝ) (i : Part) : ℝ := T.δ / T.γ - (side i.1.2 * (T.k / T.γ * v i.1.1) + up i.2 * B)

/-- The push along the axis `a`, for a field along `n` of the size `B`. -/
noncomputable def push (n x v : Fin 3 → ℝ) (B : ℝ) (a : Fin 3) : ℝ :=
  T.ħ * T.k * (∑ q, taken T.γ (T.light n x) (T.seen v B) ((a, 0), q) - ∑ q, taken T.γ (T.light n x) (T.seen v B) ((a, 1), q))
/-- `force(position, velocity)`. -/
noncomputable def force (x v : Fin 3 → ℝ) (a : Fin 3) : ℝ := T.push (T.along x) x v (T.size x) a

noncomputable def damping : ℝ := -8 * T.ħ * T.k ^ 2 * T.s * (T.δ / T.γ) / (1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2) ^ 2
noncomputable def stiffness : ℝ := T.damping * T.moment * T.gradient / (T.ħ * T.k)
noncomputable def kT : ℝ := T.ħ * T.γ * (1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2) / (-8 * (T.δ / T.γ))

variable {T}

theorem along_field (x : Fin 3 → ℝ) (a : Fin 3) : T.along x a * T.size x = T.field x a := by
  by_cases h : T.size x = 0
  · have h2 : ∑ b, T.field x b ^ 2 = 0 := by
      have := Real.sq_sqrt (sum_nonneg fun b (_ : b ∈ univ) => sq_nonneg (T.field x b))
      rw [← this]; change T.size x ^ 2 = 0; rw [h]; ring
    have := (sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg (T.field x b)).1 h2 a (mem_univ a)
    rw [h, mul_zero, pow_eq_zero_iff two_ne_zero |>.1 this]
  · rw [along, ite_eq_right h, div_mul_cancel₀ _ h]

theorem field_scale (x : Fin 3 → ℝ) (t : ℝ) (a : Fin 3) : T.field (t • x) a = t * T.field x a := by simp [field]; ring

theorem size_scale (x : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) : T.size (t • x) = t * T.size x := by
  simp only [size, field_scale, mul_pow, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]

/-- On a straight way out of the middle the field keeps its direction. -/
theorem along_scale (x : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) : T.along (t • x) = T.along x := by
  ext a
  simp only [along, size_scale x ht, field_scale, mul_eq_zero, ht.ne', false_or]
  split_ifs <;> first | rfl | exact mul_div_mul_left _ _ ht.ne'

theorem side_sq (σ : Fin 2) : side σ ^ 2 = 1 := by fin_cases σ <;> simp [side]
theorem spin_sq (a : Fin 3) : spin a ^ 2 = 1 := by fin_cases a <;> simp [spin]

theorem along_le (x : Fin 3 → ℝ) (a : Fin 3) : T.along x a ^ 2 ≤ 1 := by
  by_cases h : T.size x = 0
  · rw [along, ite_eq_left h]; split_ifs <;> norm_num
  · rw [along, ite_eq_right h, div_pow, div_le_one (by positivity), size, Real.sq_sqrt (sum_nonneg fun b _ => sq_nonneg _)]
    exact single_le_sum (f := fun b => T.field x b ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)

theorem light_nonneg (hs : 0 ≤ T.s) {n : Fin 3 → ℝ} (hn : ∀ a, n a ^ 2 ≤ 1) (x : Fin 3 → ℝ) (i : Part) : 0 ≤ T.light n x i :=
  mul_nonneg (mul_nonneg hs (exp_pos _).le) ((share_whole _).2 (by rw [mul_pow, mul_pow, side_sq, spin_sq]; linarith [hn i.1.1]) _)

theorem bright_middle (a : Fin 3) : T.bright 0 a = T.s := by simp [bright]

/-- In the middle all the light is six beams. -/
theorem light_whole (n : Fin 3 → ℝ) : ∑ i, T.light n 0 i = 6 * T.s := by
  rw [Fintype.sum_prod_type]
  simp only [light, bright_middle, ← mul_sum, (share_whole _).1]
  simp; ring

theorem push_deriv (hs : 0 ≤ T.s) {n : Fin 3 → ℝ} (hn : ∀ a, n a ^ 2 ≤ 1) (x v : Fin 3 → ℝ) (B : ℝ) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => T.push n (t • x) (t • v) (t * B) a)
      (T.ħ * T.k * (8 * T.γ * T.s * (T.δ / T.γ) * (T.k / T.γ * v a + spin a * n a * B) / (1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2) ^ 2)) 0 := by
  have hbright (b) : HasDerivAt (fun t : ℝ => T.bright (t • x) b) 0 0 := by
    have one (i) : HasDerivAt (fun t : ℝ => if i = b then (0 : ℝ) else (t * x i) ^ 2) 0 0 := by
      split_ifs
      · exact hasDerivAt_const _ _
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x i)).fun_pow 2
    have h := ((HasDerivAt.fun_sum (u := univ) fun i _ => one i).const_mul (-T.w)).exp.const_mul T.s
    simpa [bright] using h
  have hlight (i : Part) : HasDerivAt (fun t : ℝ => T.light n (t • x) i) 0 0 := by
    simpa [light] using (hbright i.1.1).mul_const (share (side i.1.2 * (spin i.1.1 * n i.1.1)) i.2)
  have h0 (i : Part) : 0 ≤ T.light n ((0 : ℝ) • x) i := light_nonneg hs hn _ i
  have e (t : ℝ) : T.seen (t • v) (t * B) = fun i : Part => T.δ / T.γ - t * (side i.1.2 * (T.k / T.γ * v i.1.1) + up i.2 * B) := by
    ext i; simp only [seen, Pi.smul_apply, smul_eq_mul]; ring
  have part (i : Part) := taken_deriv T.γ (L := fun t => T.light n (t • x)) hlight h0 (T.δ / T.γ) (fun i => side i.1.2 * (T.k / T.γ * v i.1.1) + up i.2 * B) i
  have half (σ : Fin 2) := HasDerivAt.fun_sum (u := univ) fun q (_ : q ∈ univ) => part ((a, σ), q)
  have h := ((half 0).fun_sub (half 1)).const_mul (T.ħ * T.k)
  simp only [push, e]
  refine h.congr_deriv ?_
  simp only [zero_smul, light_whole]
  simp only [light, bright_middle, Fin.sum_univ_three, share, up, side, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem push_rest (n : Fin 3 → ℝ) (a : Fin 3) : T.push n 0 0 0 a = 0 := by
  have e : T.seen 0 0 = fun _ => T.δ / T.γ := by ext i; simp [seen]
  simp only [push, e, taken_same, light, bright_middle, mul_div_assoc, ← mul_sum, ← sum_div, (share_whole _).1]
  ring

/-- Nothing pushes an atom that rests in the middle. -/
theorem force_rest (a : Fin 3) : T.force 0 0 a = 0 := by
  have : T.size 0 = 0 := by simp [size, field]
  rw [force, this, push_rest]

/-- **Slow atoms near the middle feel friction and a spring.** For an atom at `t·x` with the velocity `t·v`, the push is `t` times `−damping·v − stiffness·x` when `t` is
small, with half of the stiffness across the axis of the coils. -/
theorem slow_push (hs : 0 ≤ T.s) (hγ : T.γ ≠ 0) (hk : T.k ≠ 0) (hħ : T.ħ ≠ 0) (x v : Fin 3 → ℝ) (a : Fin 3) :
    Tendsto (fun t : ℝ => T.force (t • x) (t • v) a / t) (𝓝[>] 0) (𝓝 (-T.damping * v a - T.stiffness * (if a = 2 then 1 else 1 / 2) * x a)) := by
  have h := (push_deriv hs (along_le (T := T) x) x v (T.size x) a).tendsto_slope_zero_right
  have e : T.ħ * T.k * (8 * T.γ * T.s * (T.δ / T.γ) * (T.k / T.γ * v a + spin a * T.along x a * T.size x) / (1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2) ^ 2) =
      -T.damping * v a - T.stiffness * (if a = 2 then 1 else 1 / 2) * x a := by
    have hF : 1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2 ≠ 0 := by positivity
    rw [mul_assoc (spin a), along_field, field, shift, stiffness, damping]
    generalize 1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2 = F at hF ⊢
    fin_cases a <;> simp [spin, slope] <;> field_simp <;> ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : 0 < t := ht
  simp only [zero_add, zero_smul, zero_mul, push_rest, sub_zero, smul_eq_mul]
  rw [force, along_scale x ht, size_scale x ht, inv_mul_eq_div]

/-- **Light below the line slows, light above it drives.** -/
theorem damping_pos (hs : 0 < T.s) (hγ : 0 < T.γ) (hk : 0 < T.k) (hħ : 0 < T.ħ) : 0 < T.damping ↔ T.δ < 0 := by
  have hF : 0 < (1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2) ^ 2 := by positivity
  have e : T.damping = 8 * T.ħ * T.k ^ 2 * T.s / T.γ / (1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2) ^ 2 * -T.δ := by rw [damping]; ring
  rw [e, mul_pos_iff_of_pos_left (by positivity), neg_pos]

/-! ### Kicks -/

/-- What one beam gives to an atom at rest in the middle, in photons a unit of time. -/
noncomputable def beam (T : Setting) : ℝ := T.γ / 2 * T.s / (1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2)

/-- **`kT` is where kicks and friction balance.** Along an axis the photons of its two beams give `(ħk)²` each, and all that go out a third of it. That spreads `p²` as fast as
the friction, `2·damping·⟨p²⟩/m`, takes it away when `⟨p²⟩/m = kT`. -/
theorem balance (hs : 0 ≤ T.s) (hγ : T.γ ≠ 0) (hδ : T.δ ≠ 0) : (T.ħ * T.k) ^ 2 * (2 * T.beam + 6 * T.beam / 3) = 2 * T.damping * T.kT := by
  have hF : 1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2 ≠ 0 := by positivity
  have hd : T.δ / T.γ ≠ 0 := div_ne_zero hδ hγ
  rw [beam, damping, kT]
  generalize 1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2 = F at hF ⊢
  generalize T.δ / T.γ = d at hd ⊢
  field_simp
  ring

/-- **The coldest detuning for so much light.** No detuning below the line gives less than `coldest`, … -/
theorem coldest_least (hs : 0 ≤ T.s) (hγ : 0 < T.γ) (hħ : 0 < T.ħ) (hδ : T.δ < 0) : T.ħ * T.γ * √(1 + 6 * T.s) / 2 ≤ T.kT := by
  have hd : 0 < -(T.δ / T.γ) := neg_pos.2 (div_neg_of_neg_of_pos hδ hγ)
  have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + 6 * T.s)
  rw [kT, show -8 * (T.δ / T.γ) = 8 * -(T.δ / T.γ) by ring, le_div_iff₀ (by positivity)]
  have := mul_nonneg (mul_pos hħ hγ).le (sq_nonneg (√(1 + 6 * T.s) - 2 * -(T.δ / T.γ)))
  linear_combination this + T.ħ * T.γ * h

/-- … and only this one gives it. -/
theorem coldest_only (hs : 0 ≤ T.s) (hγ : 0 < T.γ) (hħ : 0 < T.ħ) (hδ : T.δ < 0) : T.kT = T.ħ * T.γ * √(1 + 6 * T.s) / 2 ↔ T.δ = -T.γ * √(1 + 6 * T.s) / 2 := by
  have hd : T.δ / T.γ < 0 := div_neg_of_neg_of_pos hδ hγ
  have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + 6 * T.s)
  have h2 : (T.kT = T.ħ * T.γ * √(1 + 6 * T.s) / 2) ↔ (√(1 + 6 * T.s) + 2 * (T.δ / T.γ)) ^ 2 = 0 := by
    rw [kT, div_eq_iff (by linarith)]
    have : T.ħ * T.γ ≠ 0 := by positivity
    constructor
    · intro e; exact mul_left_cancel₀ this (by linear_combination e + T.ħ * T.γ * h)
    · intro e; linear_combination T.ħ * T.γ * e - T.ħ * T.γ * h
  rw [h2, pow_eq_zero_iff two_ne_zero]
  constructor
  · intro e; field_simp at e; linarith
  · intro e; rw [e]; field_simp; ring

/-- **The Doppler limit**: with this cooling nothing gets below `ħγ/2`. -/
theorem doppler_limit (hs : 0 ≤ T.s) (hγ : 0 < T.γ) (hħ : 0 < T.ħ) (hδ : T.δ < 0) : T.ħ * T.γ / 2 ≤ T.kT := by
  refine le_trans ?_ (coldest_least hs hγ hħ hδ)
  have : 1 ≤ √(1 + 6 * T.s) := Real.one_le_sqrt.2 (by linarith)
  have := mul_le_mul_of_nonneg_left this (mul_pos hħ hγ).le
  linarith

/-- The step of the arcade, a fifth of `m/ħk²`, is short beside the time in which friction takes the speed: at most a fifteenth of it goes in a step. -/
theorem step_short (hs : 0 ≤ T.s) (hk : 0 < T.k) (hħ : 0 < T.ħ) {m : ℝ} (hm : 0 < m) : |T.damping / m * (m / 5 / (T.ħ * T.k ^ 2))| ≤ 1 / 15 := by
  have hF : 0 < 1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2 := by positivity
  have e : T.damping / m * (m / 5 / (T.ħ * T.k ^ 2)) = -(8 / 5 * T.s * (T.δ / T.γ)) / (1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2) ^ 2 := by rw [damping]; field_simp
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : 0 < (1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2) ^ 2), div_le_iff₀ (by positivity), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 / 5 * T.s)]
  have h1 := sq_abs (T.δ / T.γ); have h2 := abs_nonneg (T.δ / T.γ)
  have h3 : 4 * |T.δ / T.γ| ≤ 1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2 := by nlinarith [sq_nonneg (2 * |T.δ / T.γ| - 1)]
  have h4 : 6 * T.s ≤ 1 + 6 * T.s + 4 * (T.δ / T.γ) ^ 2 := by nlinarith
  have := mul_le_mul h4 h3 (by positivity) hF.le
  nlinarith

end Setting

/-- A photon that leaves in any direction gives each axis a third of `(ħk)²` on average: heights on a sphere are spread evenly. -/
theorem out_third : (1 / 2 : ℝ) * ∫ u in (-1 : ℝ)..1, u ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num

/-- **Every mean energy goes to that of the balance.** `y` is `⟨p²⟩/m` for the friction `α`, and the kicks feed it with `2α·kT/m`. -/
theorem warms {α m kT : ℝ} (hα : 0 < α) (hm : 0 < m) (y₀ : ℝ) :
    (∀ t, HasDerivAt (fun t => kT + (y₀ - kT) * exp (-(2 * α / m) * t)) (-(2 * α / m) * (kT + (y₀ - kT) * exp (-(2 * α / m) * t)) + 2 * α / m * kT) t) ∧
      Tendsto (fun t => kT + (y₀ - kT) * exp (-(2 * α / m) * t)) atTop (𝓝 kT) := by
  constructor
  · intro t
    have h := (((hasDerivAt_id t).const_mul (-(2 * α / m))).exp.const_mul (y₀ - kT)).const_add kT
    simp only [id, mul_one] at h
    exact h.congr_deriv (by ring)
  · have h : Tendsto (fun t => exp (-(2 * α / m) * t)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (by positivity)))
    simpa using (h.const_mul (y₀ - kT)).const_add kT

/-! ### What only the arcade does -/

/-- **The shorter sum for slow atoms.** It takes `1 − x` for `1/(1 + x)` where all `x ≤ 0.04`. Of the light that counts it loses less than 0.16 %, … -/
theorem quick_right {L x : ι → ℝ} (hL : ∀ j, 0 ≤ L j) (h0 : ∀ j, 0 ≤ x j) (h1 : ∀ j, x j ≤ 0.04) :
    0 ≤ (∑ j, L j / (1 + x j)) - ∑ j, L j * (1 - x j) ∧ (∑ j, L j / (1 + x j)) - ∑ j, L j * (1 - x j) ≤ 0.0016 * ∑ j, L j := by
  rw [← sum_sub_distrib, mul_sum]
  have e (j) : L j / (1 + x j) - L j * (1 - x j) = L j * (x j ^ 2 / (1 + x j)) := by have := h0 j; field_simp; ring
  constructor
  · exact sum_nonneg fun j _ => by rw [e]; have := h0 j; have := hL j; positivity
  · refine sum_le_sum fun j _ => ?_
    have a := h0 j; have b := h1 j
    rw [e, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hL j)
    rw [div_le_iff₀ (by positivity)]; nlinarith

/-- … and it is the sum of the code, from three sums over the parts that serve all of them. -/
theorem quick_sums (L d : ι → ℝ) (c a : ℝ) :
    ∑ j, L j * (1 - c * (a - d j) ^ 2) = ∑ j, L j - c * (a * (a * ∑ j, L j - 2 * ∑ j, L j * d j) + ∑ j, L j * d j * d j) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- What the loop that counts photons compares with after `n` rounds. -/
noncomputable def left (mean : ℝ) : ℕ → ℝ
  | 0 => exp (-mean)
  | n + 1 => left mean n * (mean / (n + 1))

/-- **The number of photons in a step has Poisson's chances.** The loop takes them away from an even number one after the other, so it stops at `n` with this one. -/
theorem drawn (mean : ℝ) (n : ℕ) : left mean n = exp (-mean) * mean ^ n / n.factorial := by
  induction n with
  | zero => simp [left]
  | succ n ih => rw [left, ih, Nat.factorial_succ, pow_succ]; push_cast; field_simp

/-- **Helium atoms vanish in pairs as `dn/dt = −βn²` says.** `N` dots of `w` atoms each share a cell `V`, each pair of dots goes at the rate `βw/V`, and takes both with it. The
density `n = Nw/V` then falls at `βn²`, less the share `1/N` of it that a dot cannot lose to itself. -/
theorem pairs_right (N : ℕ) (β w : ℝ) {V : ℝ} (hV : V ≠ 0) :
    2 * (N.choose 2 : ℝ) * (β * w / V) * (w / V) = β * (N * w / V) ^ 2 - β * (N * w / V) * (w / V) := by
  rw [Nat.cast_choose_two]; field_simp

end QMKitChecks.Cooling
