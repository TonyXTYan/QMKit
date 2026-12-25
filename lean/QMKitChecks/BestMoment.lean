/-
When two masses that gravity joins are most entangled, in `demos/parts/gravity.js`, and the lattice of light of `demos/parts/helium.js`.
-/
import QMKitChecks.Gravity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
# The best moment, and some formulas

* `most_top`, `most_halving` : the entanglement has one top in time, before the phase is at `π`, none later is higher, and the halving in `most` ends there.
* `hits_right` : the rate of hits is `n·v̄·2πR²` for a gas at a pressure and a temperature.
* `lattice_right`, `spins_right` : two crossed beams make a lattice with the `k` that the code gives, and the weights of the lines add up to 1 and to their mean over the spin states.

Not here: the formulas for the pull, for the radius and for Casimir and Polder's force, which say no more than their names, and the numbers for the lines of helium.
-/

namespace QMKitChecks.BestMoment

open QMKitChecks.Gravity

/-! ### The best moment -/

section most
open Set
variable {rate lost : ℝ}

/-- What is left of the entanglement at the time `t`, without the `max`. -/
noncomputable def curve (rate lost t : ℝ) : ℝ := known (rate * t) (Real.exp (-lost * t))

/-- `slope` in `most`. -/
noncomputable def slope (rate lost t : ℝ) : ℝ :=
  Real.exp (-lost * t) * (rate / 2 * Real.cos (rate * t / 2) - lost * Real.sin (rate * t / 2)) - lost * Real.exp (-2 * lost * t)

/-- `slope` without the factor that is always above 0. -/
noncomputable def bare (rate lost t : ℝ) : ℝ := rate / 2 * Real.cos (rate * t / 2) - lost * Real.sin (rate * t / 2) - lost * Real.exp (-lost * t)

lemma slope_bare (t : ℝ) : slope rate lost t = Real.exp (-lost * t) * bare rate lost t := by
  rw [slope, bare, show -2 * lost * t = -lost * t + -lost * t by ring, Real.exp_add]; ring

lemma sine_pos (hr : 0 < rate) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ Real.pi / rate) : 0 < Real.sin (rate * t / 2) := by
  rw [le_div_iff₀ hr] at h1
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- **`slope` is the slope of the curve** up to where the phase is at `π`. -/
theorem slope_right (hr : 0 < rate) {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi / rate) : HasDerivAt (curve rate lost) (slope rate lost t) t := by
  have de : HasDerivAt (fun t => Real.exp (-lost * t)) (Real.exp (-lost * t) * (-lost)) t := by simpa using ((hasDerivAt_id t).const_mul (-lost)).exp
  have ds : HasDerivAt (fun t => Real.sin (rate * t / 2)) (Real.cos (rate * t / 2) * (rate / 2)) t := by
    simpa using (((hasDerivAt_id t).const_mul rate).div_const 2).sin
  have d : HasDerivAt (fun t => Real.exp (-lost * t) * Real.sin (rate * t / 2) - (1 - Real.exp (-lost * t) ^ 2) / 2) (slope rate lost t) t := by
    convert (de.mul ds).sub (((de.pow 2).const_sub 1).div_const 2) using 1
    rw [slope, show -2 * lost * t = -lost * t + -lost * t by ring, Real.exp_add]; push_cast; ring
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with s hs
  rw [curve, known, abs_of_pos (sine_pos hr hs.1 hs.2.le)]

/-- **The curve has one top**, at a time `T` before the phase is at `π`: it rises up to there and falls from there to `π`, and what comes after `π` is no higher than what was there at `π`. So no time
at all has more entanglement than `T`. This is for a loss below half of the rate; for more, `Gravity.never` says that there is none, and the code returns 0. -/
theorem most_top (hr : 0 < rate) (h0 : 0 < lost) (h : lost < rate / 2) : ∃ T, 0 < T ∧ T < Real.pi / rate ∧ (∀ t, 0 ≤ t → t < T → 0 < slope rate lost t)
    ∧ (∀ t, T < t → t ≤ Real.pi / rate → slope rate lost t < 0) ∧ ∀ t, 0 ≤ t → curve rate lost t ≤ curve rate lost T := by
  have pi := Real.pi_pos
  have E : 0 < Real.pi / rate := by positivity
  have db (t : ℝ) : HasDerivAt (bare rate lost) (-(rate ^ 2 / 4) * Real.sin (rate * t / 2) - lost * (rate / 2) * Real.cos (rate * t / 2) + lost ^ 2 * Real.exp (-lost * t)) t := by
    have de : HasDerivAt (fun t => Real.exp (-lost * t)) (Real.exp (-lost * t) * (-lost)) t := by simpa using ((hasDerivAt_id t).const_mul (-lost)).exp
    have di : HasDerivAt (fun t => rate * t / 2) (rate / 2) t := by simpa using ((hasDerivAt_id t).const_mul rate).div_const 2
    convert ((di.cos.const_mul (rate / 2)).sub (di.sin.const_mul lost)).sub (de.const_mul lost) using 1
    · rfl
    · ring
  have cont : Continuous (bare rate lost) := continuous_iff_continuousAt.2 fun t => (db t).continuousAt
  have b0 : 0 < bare rate lost 0 := by rw [bare]; simp; linarith
  have b1 : bare rate lost (Real.pi / rate) < 0 := by
    have : rate * (Real.pi / rate) / 2 = Real.pi / 2 := by field_simp
    rw [bare, this, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have := mul_pos h0 (Real.exp_pos (-lost * (Real.pi / rate))); linarith
  -- it can only go through 0 downwards
  have down (t : ℝ) (t0 : 0 < t) (t1 : t ≤ Real.pi / rate) (z : bare rate lost t = 0) :
      -(rate ^ 2 / 4) * Real.sin (rate * t / 2) - lost * (rate / 2) * Real.cos (rate * t / 2) + lost ^ 2 * Real.exp (-lost * t) < 0 := by
    have s := sine_pos hr t0 t1
    have e : lost ^ 2 * Real.exp (-lost * t) = lost * (rate / 2 * Real.cos (rate * t / 2) - lost * Real.sin (rate * t / 2)) := by rw [bare] at z; linear_combination -lost * z
    rw [e]
    have : 0 < (rate ^ 2 / 4 + lost ^ 2) * Real.sin (rate * t / 2) := by positivity
    linarith
  obtain ⟨T, ⟨T0, T1⟩, zT⟩ : ∃ T ∈ Ioo 0 (Real.pi / rate), bare rate lost T = 0 := by
    obtain ⟨T, hT, z⟩ := intermediate_value_Ioo' E.le cont.continuousOn ⟨b1, b0⟩; exact ⟨T, hT, z⟩
  -- below 0 it stays below 0, up to the end
  have stays_ (x : ℝ) (x0 : 0 < x) (bx : bare rate lost x < 0) (y : ℝ) (xy : x ≤ y) (y1 : y ≤ Real.pi / rate) : bare rate lost y < 0 := by
    by_contra hy
    -- the first place where it is back at 0
    set Z := {t | t ∈ Icc x y ∧ 0 ≤ bare rate lost t} with hZ
    have ne : Z.Nonempty := ⟨y, ⟨xy, le_rfl⟩, not_lt.1 hy⟩
    have cl : IsClosed Z := isClosed_Icc.inter (isClosed_le continuous_const cont)
    have bd : BddBelow Z := ⟨x, fun t ht => ht.1.1⟩
    have hz := cl.csInf_mem ne bd
    set z := sInf Z
    have xz : x < z := lt_of_le_of_ne hz.1.1 fun e => by have := hz.2; rw [← e] at this; linarith
    have before (t : ℝ) (h1 : x ≤ t) (h2 : t < z) : bare rate lost t < 0 := by
      by_contra h3; exact absurd (csInf_le bd ⟨⟨h1, h2.le.trans hz.1.2⟩, not_lt.1 h3⟩) (not_le.2 h2)
    have z0 : bare rate lost z = 0 := by
      refine le_antisymm (le_of_tendsto (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Filter.Tendsto _ (nhdsWithin z (Iio z)) _) ?_) hz.2
      filter_upwards [Ioo_mem_nhdsLT xz] with t ht using (before t ht.1.le ht.2).le
    -- there it would have to rise
    have d := down z (x0.trans xz) (hz.1.2.trans y1) z0
    have ev := (db z).tendsto_slope_zero_left
    have : 0 ≤ -(rate ^ 2 / 4) * Real.sin (rate * z / 2) - lost * (rate / 2) * Real.cos (rate * z / 2) + lost ^ 2 * Real.exp (-lost * z) := by
      refine ge_of_tendsto ev ?_
      filter_upwards [Ioo_mem_nhdsLT (show x - z < 0 by linarith)] with t ht
      have := before (z + t) (by linarith [ht.1]) (by linarith [ht.2])
      rw [z0, sub_zero, smul_eq_mul]
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 ht.2.le) this.le
    linarith
  -- so it is above 0 before `T` and below 0 after it
  have after (t : ℝ) (h1 : T < t) (h2 : t ≤ Real.pi / rate) : bare rate lost t < 0 := by
    have d := down T T0 T1.le zT
    have ev := (db T).tendsto_slope_zero_right
    have near := (ev.eventually (gt_mem_nhds d)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < t - T by linarith))
    obtain ⟨s, h3, h4⟩ := near.exists
    rw [zT, sub_zero, smul_eq_mul] at h3
    have : bare rate lost (T + s) < 0 := by
      by_contra h5; exact absurd h3 (not_lt.2 (mul_nonneg (inv_nonneg.2 h4.1.le) (not_lt.1 h5)))
    exact stays_ (T + s) (by linarith [h4.1]) this t (by linarith [h4.2]) h2
  have before (t : ℝ) (h1 : 0 ≤ t) (h2 : t < T) : 0 < bare rate lost t := by
    by_contra h3
    rcases h1.eq_or_lt with e | t0
    · rw [← e] at h3; exact h3 b0
    rcases (not_lt.1 h3).lt_or_eq with h3 | h3
    · have := stays_ t t0 h3 T h2.le T1.le; linarith
    · have d := down t t0 (h2.le.trans T1.le) h3
      have ev := (db t).tendsto_slope_zero_right
      have near := (ev.eventually (gt_mem_nhds d)).and (Ioo_mem_nhdsGT (show (0 : ℝ) < T - t by linarith))
      obtain ⟨s, h4, h5⟩ := near.exists
      rw [h3, sub_zero, smul_eq_mul] at h4
      have : bare rate lost (t + s) < 0 := by
        by_contra h6; exact absurd h4 (not_lt.2 (mul_nonneg (inv_nonneg.2 h5.1.le) (not_lt.1 h6)))
      have := stays_ (t + s) (by linarith [h5.1]) this T (by linarith [h5.2]) T1.le; linarith
  have rises (t : ℝ) (h1 : 0 ≤ t) (h2 : t < T) : 0 < slope rate lost t := by rw [slope_bare]; exact mul_pos (Real.exp_pos _) (before t h1 h2)
  have falls (t : ℝ) (h1 : T < t) (h2 : t ≤ Real.pi / rate) : slope rate lost t < 0 := by rw [slope_bare]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (after t h1 h2)
  have cc : Continuous (curve rate lost) := by unfold curve known; fun_prop
  have up (t : ℝ) (h1 : 0 ≤ t) (h2 : t ≤ T) : curve rate lost t ≤ curve rate lost T := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T) cc.continuousOn (fun s hs => ?_) (fun s hs => ?_) ⟨h1, h2⟩ ⟨T0.le, le_rfl⟩ h2 <;> rw [interior_Icc] at hs
    · exact (slope_right hr hs.1 (hs.2.trans T1)).differentiableAt.differentiableWithinAt
    · rw [(slope_right hr hs.1 (hs.2.trans T1)).deriv]; exact (rises s hs.1.le hs.2).le
  have dn (t : ℝ) (h1 : T ≤ t) (h2 : t ≤ Real.pi / rate) : curve rate lost t ≤ curve rate lost T := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc T (Real.pi / rate)) cc.continuousOn (fun s hs => ?_) (fun s hs => ?_) ⟨le_rfl, T1.le⟩ ⟨h1, h2⟩ h1 <;> rw [interior_Icc] at hs
    · exact (slope_right hr (T0.trans hs.1) hs.2).differentiableAt.differentiableWithinAt
    · rw [(slope_right hr (T0.trans hs.1) hs.2).deriv]; exact (falls s hs.1 hs.2.le).le
  refine ⟨T, T0, T1, rises, falls, fun t ht => ?_⟩
  rcases le_total t T with h1 | h1
  · exact up t ht h1
  rcases le_total t (Real.pi / rate) with h2 | h2
  · exact dn t h1 h2
  · -- later there is less coherence, and at `π` the sine was at its best
    refine le_trans ?_ (dn _ T1.le le_rfl)
    have s1 : |Real.sin (rate * (Real.pi / rate) / 2)| = 1 := by
      rw [show rate * (Real.pi / rate) / 2 = Real.pi / 2 by field_simp, Real.sin_pi_div_two, abs_one]
    have s2 := Real.abs_sin_le_one (rate * t / 2)
    have k1 : Real.exp (-lost * t) ≤ Real.exp (-lost * (Real.pi / rate)) := Real.exp_le_exp.2 (by nlinarith)
    have k0 := Real.exp_pos (-lost * t)
    rw [curve, curve, known, known, s1]
    nlinarith [mul_nonneg k0.le (sub_nonneg.2 s2)]

/-- The halving of `most`: `slope` in the middle above 0 moves the lower end up, or else the upper end down. -/
noncomputable def halve (rate lost : ℝ) (b : ℝ × ℝ) : ℝ × ℝ := if 0 < slope rate lost ((b.1 + b.2) / 2) then ((b.1 + b.2) / 2, b.2) else (b.1, (b.1 + b.2) / 2)

/-- **`most` ends at that top**: after `n` turns, 60 in the code, the time that it gives is before `T` by no more than `π/rate/2ⁿ`. -/
theorem most_halving (hr : 0 < rate) (h0 : 0 < lost) (h : lost < rate / 2) : ∃ T, (∀ t, 0 ≤ t → curve rate lost t ≤ curve rate lost T)
    ∧ ∀ n : ℕ, ((halve rate lost)^[n] (0, Real.pi / rate)).1 ≤ T ∧ T - ((halve rate lost)^[n] (0, Real.pi / rate)).1 ≤ Real.pi / rate / 2 ^ n := by
  obtain ⟨T, T0, T1, up, dn, best⟩ := most_top hr h0 h
  refine ⟨T, best, fun n => ?_⟩
  have key : 0 ≤ ((halve rate lost)^[n] (0, Real.pi / rate)).1 ∧ ((halve rate lost)^[n] (0, Real.pi / rate)).1 ≤ T ∧ T ≤ ((halve rate lost)^[n] (0, Real.pi / rate)).2
      ∧ ((halve rate lost)^[n] (0, Real.pi / rate)).2 ≤ Real.pi / rate
      ∧ ((halve rate lost)^[n] (0, Real.pi / rate)).2 - ((halve rate lost)^[n] (0, Real.pi / rate)).1 = Real.pi / rate / 2 ^ n := by
    induction n with
    | zero => exact ⟨le_rfl, T0.le, T1.le, le_rfl, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      set b := (halve rate lost)^[n] (0, Real.pi / rate)
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih
      have w : Real.pi / rate / 2 ^ (n + 1) = (b.2 - b.1) / 2 := by rw [i5, pow_succ, div_mul_eq_div_div]
      rw [halve, w]
      split_ifs with c
      · refine ⟨by dsimp only; linarith, ?_, i3, i4, by dsimp only; ring⟩
        by_contra c'
        exact absurd c (not_lt.2 (dn _ (not_le.1 c') (by linarith)).le)
      · refine ⟨i1, i2, ?_, by dsimp only; linarith, by dsimp only; ring⟩
        by_contra c'
        exact c (up _ (by linarith) (not_le.1 c'))
  exact ⟨key.2.1, by linarith [key.2.2.1, key.2.2.2.2]⟩

end most

/-! ### Formulas -/

section formulas

/-- **`hits`** is `n·v̄·2πR²` for a gas of the density `n = p/(k_B T)` whose atoms have the mean speed `v̄ = √(8 k_B T/(π m))`: twice the sphere's outline. -/
theorem hits_right {p θ kB m R : ℝ} (hθ : 0 < θ) (hk : 0 < kB) (hm : 0 < m) :
    8 * Real.pi * R * R * p / √(2 * Real.pi * m * kB * θ) = p / (kB * θ) * √(8 * (kB * θ) / (Real.pi * m)) * (2 * (Real.pi * R ^ 2)) := by
  have pi := Real.pi_pos
  have e : √(8 * (kB * θ) / (Real.pi * m)) = 4 * (kB * θ) / √(2 * Real.pi * m * kB * θ) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; field_simp; ring
  rw [e]; field_simp; ring

/-- **`lattice`**: two beams of the wavenumber `K` whose directions are `θ` apart differ by `2k` with the code's `k = K sin(θ/2)`, which is what an atom takes up when it goes from one beam to the
other; and the code's `rate`, `k·recoil/2`, is the kinetic energy of one `ħk` over `ħ`. -/
theorem lattice_right (K θ ħ m : ℝ) : (K * Real.cos θ - K) ^ 2 + (K * Real.sin θ) ^ 2 = (2 * (K * Real.sin (θ / 2))) ^ 2
    ∧ ∀ k, ħ * (k * (ħ * k / m) / 2) = (ħ * k) ^ 2 / (2 * m) := by
  constructor
  · have c : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2); rw [mul_div_cancel₀ _ two_ne_zero] at this; rw [this]; linear_combination 2 * Real.sin_sq_add_cos_sq (θ / 2)
    linear_combination K ^ 2 * Real.sin_sq_add_cos_sq θ - 2 * K ^ 2 * c
  · intro k; ring

/-- `spins`: for the light polarised along the axis that the spin is counted on, and across it, in the states 0 and ±1. -/
def spins : Bool → Bool → Fin 3 → ℚ
  | true, true => ![1 / 3, 0, 2 / 3]
  | true, false => ![0, 1 / 2, 1 / 2]
  | false, true => ![0, 1 / 2, 1 / 2]
  | false, false => ![1 / 6, 1 / 4, 7 / 12]

/-- **The weights of helium-4's lines** add up to 1 in each spin state, and the mean of a line over the three spin states, of which two are ±1, is 1/9, 3/9 and 5/9, for either polarisation. -/
theorem spins_right : (∀ zero along, ∑ line, spins zero along line = 1) ∧ ∀ along line, (spins true along line + 2 * spins false along line) / 3 = ![1 / 9, 3 / 9, 5 / 9] line := by
  constructor
  · intro z a; cases z <;> cases a <;> simp [spins, Fin.sum_univ_three] <;> norm_num
  · intro a l; cases a <;> fin_cases l <;> simp [spins] <;> norm_num

end formulas
end QMKitChecks.BestMoment
