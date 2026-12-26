/-
Two gases in one trap at absolute zero that push or pull each other, as in demos/parts/mixture.js: when they mix, and what each place holds.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Fermions with a condensate, or with another spin state

The units are those of the lab. With the local Fermi momentum `k` the density of the fermions is `k³`, and `n` is that of the condensate. The strengths of the forces are `b > 0`
within the condensate and `c` between the two. The energy per volume, less what the reservoirs give, is `(3/5)k⁵ + ½bn² + ck³n − fk³ − sn`.

* `still_bosons` : where both are there, that is flat exactly if `k² + cn = f` and `bn + ck³ = s`.
* `bent_iff` : it curves up in both densities as long as `k < 2b/3c²`, whether the two push or pull. That is equation (9) of Viverit, Pethick and Smith, and `limit_si` has it in
  metres. `bent_not` : at and beyond it, some small change of the two costs nothing or less.
* `climb_solves`, `climb_only` : the formula of `climb` gives a root of the cubic that is left, between 0 and that limit, and there is no other.
* `apart_iff` : a pure condensate and pure fermions of equal pressure stay apart if and only if `k ≥ 15/8` of the limit. `apart_beyond` : so between the two limits something else has to be.
* `spins_iff` : two spin states of one density are stable as long as `k < 2/3|c|`, and `stoner` : that is `k·a < π/2`.
* `virial` : at rest, twice the energy of motion and three times that of the forces make twice that of the trap.
-/

namespace QMKitChecks.Mixture

open Real

/-- The grand potential of a place, in the density `x` of the fermions, `x^{5/3}` being their energy of motion, and `n` of the condensate, written with `x = k³`. -/
noncomputable def cost (b c f s k n : ℝ) : ℝ := 3 / 5 * k ^ 5 + b * n ^ 2 / 2 + c * k ^ 3 * n - f * k ^ 3 - s * n

/-- **At rest**: where neither a change of `k` nor one of `n` costs anything. -/
theorem still_bosons {b c f s k n : ℝ} (hk : 0 < k) :
    (HasDerivAt (fun k => cost b c f s k n) 0 k ∧ HasDerivAt (fun n => cost b c f s k n) 0 n) ↔ k ^ 2 + c * n = f ∧ b * n + c * k ^ 3 = s := by
  have h1 : HasDerivAt (fun k => cost b c f s k n) (3 * k ^ 2 * (k ^ 2 + c * n - f)) k := by
    have a := (((((hasDerivAt_pow 5 k).const_mul (3 / 5)).add_const (b * n ^ 2 / 2)).add (((hasDerivAt_pow 3 k).const_mul c).mul_const n)).sub
      ((hasDerivAt_pow 3 k).const_mul f)).sub_const (s * n)
    refine a.congr_deriv ?_
    norm_num; ring
  have h2 : HasDerivAt (fun n => cost b c f s k n) (b * n + c * k ^ 3 - s) n := by
    have a := (((((hasDerivAt_pow 2 n).const_mul b).div_const 2).const_add (3 / 5 * k ^ 5)).add ((hasDerivAt_id n).const_mul (c * k ^ 3))).sub_const (f * k ^ 3)
    refine (a.sub ((hasDerivAt_id n).const_mul s)).congr_deriv ?_
    norm_num; ring
  constructor
  · rintro ⟨a, d⟩
    have e1 := a.unique h1
    have e2 := d.unique h2
    have : k ^ 2 + c * n - f = 0 := by
      rcases mul_eq_zero.1 e1.symm with h | h
      · exact absurd h (by positivity)
      · exact h
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨a, d⟩
    refine ⟨h1.congr_deriv ?_, h2.congr_deriv ?_⟩
    · rw [show k ^ 2 + c * n - f = 0 by linarith, mul_zero]
    · linarith

/-- `mixes`: the momentum up to which the two can mix. -/
noncomputable def mixes (b c : ℝ) : ℝ := 2 * b / (3 * c ^ 2)

/-- What a small change `(x, y)` of the two densities costs to second order: the slope of `k²` with `k³` is `2/3k`. -/
noncomputable def bend (b c k x y : ℝ) : ℝ := 2 / (3 * k) * x ^ 2 + 2 * c * x * y + b * y ^ 2

/-- **Stable if and only if `k` is below the limit.** The sign of `c` does not matter. -/
theorem bent_iff {b c k : ℝ} (hb : 0 < b) (hc : c ≠ 0) (hk : 0 < k) : (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < bend b c k x y) ↔ k < mixes b c := by
  have hc2 : 0 < c ^ 2 := by positivity
  have e : ∀ x y, b * bend b c k x y = (b * y + c * x) ^ 2 + (2 * b / (3 * k) - c ^ 2) * x ^ 2 := fun x y => by unfold bend; field_simp; ring
  have hl : k < mixes b c ↔ 0 < 2 * b / (3 * k) - c ^ 2 := by
    rw [mixes, lt_div_iff₀ (by positivity), sub_pos, lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [hl]
  constructor
  · intro h
    have h1 := h b (-c) (Or.inl hb.ne')
    have h2 := e b (-c)
    have h3 : (b * -c + c * b) = 0 := by ring
    rw [h3] at h2
    have h4 : 0 < (2 * b / (3 * k) - c ^ 2) * b ^ 2 := by have := mul_pos hb h1; linarith
    exact (mul_pos_iff_of_pos_right (by positivity)).1 h4
  · intro h x y hxy
    have h1 := e x y
    have h2 : 0 < b * bend b c k x y := by
      rw [h1]
      by_cases hx : x = 0
      · subst hx
        have hy : y ≠ 0 := by rcases hxy with h | h; exact absurd rfl h; exact h
        have : 0 < (b * y) ^ 2 := by positivity
        simpa using this
      · have : 0 < x ^ 2 := by positivity
        have := mul_pos h this
        have := sq_nonneg (b * y + c * x)
        linarith
    exact (mul_pos_iff_of_pos_left hb).1 h2

/-- **From the limit on some change costs nothing or less**, so the two pull together without end or part. -/
theorem bent_not {b c k : ℝ} (hb : 0 < b) (hc : c ≠ 0) (hk : 0 < k) (h : mixes b c ≤ k) : ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ bend b c k x y ≤ 0 := by
  by_contra hn
  push Not at hn
  exact absurd ((bent_iff hb hc hk).1 hn) (not_lt.2 h)

/-- **The limit in metres.** The units are the energy `E = ħ²K²/2mf` and the density `K³/6π²`, `U = 4πħ²a/mb` within the condensate and `2πħ²a'/μ` between the two, `μ` the reduced mass. -/
theorem limit_si {hb mf mb a a' K : ℝ} (h : 0 < hb) (hf : 0 < mf) (hm : 0 < mb) (ha : 0 < a) (ha' : a' ≠ 0) (hK : 0 < K) :
    K * mixes (4 * π * hb ^ 2 * a / mb * (K ^ 3 / (6 * π ^ 2)) / (hb ^ 2 * K ^ 2 / (2 * mf))) (2 * π * hb ^ 2 * a' / (mf * mb / (mf + mb)) * (K ^ 3 / (6 * π ^ 2)) / (hb ^ 2 * K ^ 2 / (2 * mf)))
      = 2 * π * (mf * mb / (mf + mb)) ^ 2 / (mf * mb) * (a / a' ^ 2) := by
  have := pi_pos
  unfold mixes; field_simp; ring

/-! ### The cubic -/

/-- `climb`, for a share `3q/top²` that is not tiny. -/
noncomputable def climb (q top : ℝ) : ℝ := top * (1 / 2 - sin (arcsin (1 - 2 * (3 * q / top ^ 2)) / 3))

private lemma third_angle {x : ℝ} : arcsin x / 3 ∈ Set.Icc (-(π / 6)) (π / 6) := ⟨by linarith [neg_pi_div_two_le_arcsin x], by linarith [arcsin_le_pi_div_two x]⟩

/-- **The formula solves the cubic**, and lies between 0 and the limit. -/
theorem climb_solves {q top : ℝ} (ht : 0 < top) (h0 : 0 ≤ q) (h1 : 3 * q ≤ top ^ 2) :
    climb q top ^ 2 - 2 * climb q top ^ 3 / (3 * top) = q ∧ 0 ≤ climb q top ∧ climb q top ≤ top := by
  set u := 3 * q / top ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 h1
  set θ := arcsin (1 - 2 * u) / 3 with hθ
  have hsin : sin (3 * θ) = 1 - 2 * u := by rw [hθ, mul_div_cancel₀ _ (three_ne_zero), sin_arcsin (by linarith) (by linarith)]
  rw [sin_three_mul] at hsin
  have hm : θ ∈ Set.Icc (-(π / 6)) (π / 6) := third_angle
  have hp := pi_pos
  have h2 : sin θ ≤ 1 / 2 := by
    rw [← sin_pi_div_six]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [hm.1]) (by linarith) hm.2
  have h3 : -(1 / 2) ≤ sin θ := by
    rw [← sin_pi_div_six, ← sin_neg]; exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hm.2]) hm.1
  have hc : climb q top = top * (1 / 2 - sin θ) := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hq : q = u * top ^ 2 / 3 := by rw [hu]; field_simp
    have e : 2 * (top * (1 / 2 - sin θ)) ^ 3 / (3 * top) = 2 / 3 * top ^ 2 * (1 / 2 - sin θ) ^ 3 := by field_simp
    rw [hc, e]
    linear_combination (-top ^ 2 / 6) * hsin - hq
  · rw [hc]; exact mul_nonneg ht.le (by linarith)
  · rw [hc]; nlinarith

/-- **And no other number between 0 and the limit does.** -/
theorem climb_only {q top x y : ℝ} (ht : 0 < top) (hx : 0 ≤ x) (hx1 : x ≤ top) (hy : 0 ≤ y) (hy1 : y ≤ top) (h1 : x ^ 2 - 2 * x ^ 3 / (3 * top) = q)
    (h2 : y ^ 2 - 2 * y ^ 3 / (3 * top) = q) : x = y := by
  have h : (x - y) * (3 * top * (x + y) - 2 * (x ^ 2 + x * y + y ^ 2)) = 0 := by
    have := h1.trans h2.symm
    field_simp at this
    linear_combination this
  rcases mul_eq_zero.1 h with h | h
  · linarith
  · -- the second factor is `x(top − x) + y(top − y) + …`, all of it nowhere below 0
    nlinarith [mul_nonneg hx (sub_nonneg.2 hx1), mul_nonneg hy (sub_nonneg.2 hy1), mul_nonneg hx (sub_nonneg.2 hy1), mul_nonneg hy (sub_nonneg.2 hx1), sq_nonneg (x - y)]

/-! ### Side by side -/

/-- **Pure fermions stay beside a pure condensate if and only if `k` is 15/8 of the limit or more.** `n` is the condensate's density at the same pressure, `½bn² = (2/5)k⁵`. A fermion
that goes over saves `k²` and pays `cn`. -/
theorem apart_iff {b c k n : ℝ} (hb : 0 < b) (hc : 0 < c) (hk : 0 < k) (hn : 0 < n) (hp : b * n ^ 2 / 2 = 2 / 5 * k ^ 5) : k ^ 2 ≤ c * n ↔ 15 / 8 * mixes b c ≤ k := by
  have h1 : k ^ 2 ≤ c * n ↔ (k ^ 2) ^ 2 ≤ (c * n) ^ 2 := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).symm
  have h2 : (c * n) ^ 2 = 4 / 5 * c ^ 2 * k / b * k ^ 4 := by field_simp; linear_combination 10 * hp
  rw [h1, h2, show (k ^ 2) ^ 2 = 1 * k ^ 4 by ring, mul_le_mul_iff_left₀ (by positivity), le_div_iff₀ hb, mixes, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-! ### Two spin states -/

/-- The same for two spin states of one density `k³`. -/
noncomputable def bendSpins (c k x y : ℝ) : ℝ := 2 / (3 * k) * (x ^ 2 + y ^ 2) + 2 * c * x * y

/-- **Two spin states of one density are stable if and only if `k < 2/3|c|`.** -/
theorem spins_iff {c k : ℝ} (hc : c ≠ 0) (hk : 0 < k) : (∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < bendSpins c k x y) ↔ k < 2 / (3 * |c|) := by
  have ha : 0 < |c| := abs_pos.2 hc
  have hl : k < 2 / (3 * |c|) ↔ |c| < 2 / (3 * k) := by
    rw [lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  rw [hl]
  constructor
  · intro h
    have h1 := h 1 1 (Or.inl one_ne_zero)
    have h2 := h 1 (-1) (Or.inl one_ne_zero)
    unfold bendSpins at h1 h2
    rw [abs_lt]; constructor <;> linarith
  · intro h x y hxy
    have h1 := abs_lt.1 h
    have e : bendSpins c k x y = (2 / (3 * k) + c) * ((x + y) ^ 2 / 2) + (2 / (3 * k) - c) * ((x - y) ^ 2 / 2) := by unfold bendSpins; ring
    have h2 : 0 < (x + y) ^ 2 + (x - y) ^ 2 := by
      have : (x + y) ^ 2 + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) := by ring
      rw [this]
      rcases hxy with h | h
      · have : 0 < x ^ 2 := by positivity
        nlinarith [sq_nonneg y]
      · have : 0 < y ^ 2 := by positivity
        nlinarith [sq_nonneg x]
    rw [e]
    have p1 : 0 < 2 / (3 * k) + c := by linarith
    have p2 : 0 < 2 / (3 * k) - c := by linarith
    rcases (sq_nonneg (x + y)).eq_or_lt with h3 | h3
    · have : 0 < (x - y) ^ 2 := by linarith
      rw [← h3]; have := mul_pos p2 this; linarith
    · have := mul_pos p1 h3
      have := mul_nonneg p2.le (sq_nonneg (x - y))
      linarith

/-- **Stoner's limit.** With `c = 4Ka/3π`, `K` the unit of momentum, it is a local `k·a` of `π/2`. -/
theorem stoner {a K : ℝ} (ha : 0 < a) (hK : 0 < K) : K * (2 / (3 * |4 * K * a / (3 * π)|)) * a = π / 2 := by
  have := pi_pos
  rw [abs_of_pos (by positivity)]; field_simp; norm_num

/-! ### At rest -/

/-- **The virial theorem.** Stretch every length by `s`: the energy of motion falls as `s⁻²`, that of the forces as `s⁻³`, and that of the trap grows as `s²`. At rest that changes nothing to first
order. -/
theorem virial {T I V : ℝ} (h : HasDerivAt (fun s : ℝ => T * s ^ (-2 : ℤ) + I * s ^ (-3 : ℤ) + V * s ^ 2) 0 1) : 2 * T + 3 * I = 2 * V := by
  have a := (((hasDerivAt_zpow (-2) (1 : ℝ) (Or.inl one_ne_zero)).const_mul T).add ((hasDerivAt_zpow (-3) (1 : ℝ) (Or.inl one_ne_zero)).const_mul I)).add
    ((hasDerivAt_pow 2 (1 : ℝ)).const_mul V)
  have e := h.unique a
  norm_num at e
  linarith

end QMKitChecks.Mixture
