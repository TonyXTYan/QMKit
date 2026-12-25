/-
Sturm's theorem: a true state for every number of zeros, in a potential that may jump.
-/
import QMKitChecks.GridError
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique

/-!
# There is a state for every number of zeros

`GridError.lean` compares the levels of `solve1d.eigen` with true states of a given number of zeros. This file shows that they exist. The
potential may jump finitely many times (`Stepwise`), as in a finite well.

* `exists_state` : for every `i` there is a state with exactly `i` zeros between the walls. Its energy is at most the highest value of `V` plus
  the energy that such a state has in an empty box.
* `one_state` : two states of one energy are multiples of each other.
* `more_zeros_lt` : a state with more zeros has more energy. So the levels are `E₀ < E₁ < E₂ < …`, one for each number of zeros.

The way is Prüfer's. With `ψ = r sin θ` and `ψ' = S r cos θ` the angle has an equation of its own,

`θ' = S cos² θ + (E - V) / (c S) · sin² θ`,

and `ψ` is 0 where `θ` is a multiple of `π`. There `θ' = S > 0`, so each multiple is passed once and upwards. The state fits between the walls
when `θ` gets from 0 to `(i + 1) π`. Where it gets to is continuous in `E` (`end_cont`): not even to `π / 2` if `E` is below the potential, and to
`(i + 1) π` or further if `E` is above it by `c S²` with `S = (i + 1) π / L`.
-/

namespace QMKitChecks.GridError

open Set MeasureTheory

/-! ### Potentials with jumps -/

/-- `V` is made of finitely many continuous pieces. At a jump it has the value to the right of it. -/
inductive Stepwise (V : ℝ → ℝ) : ℝ → ℝ → Prop
  | piece {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (h : ∀ u ∈ Ico a b, V u = f u) : Stepwise V a b
  | join {a p b : ℝ} : Stepwise V a p → Stepwise V p b → Stepwise V a b

namespace Stepwise
variable {V : ℝ → ℝ} {a b : ℝ}

lemma of_cont (hab : a ≤ b) (hV : ContinuousOn V (Icc a b)) : Stepwise V a b := .piece hab V hV fun _ _ => rfl

lemma le (h : Stepwise V a b) : a ≤ b := by
  induction h with
  | piece hab => exact hab
  | join _ _ h1 h2 => exact h1.trans h2

lemma mild (h : Stepwise V a b) : IntervalIntegrable V volume a b ∧ ∃ B, ∀ u ∈ Icc a b, |V u| ≤ B := by
  induction h with
  | @piece a b hab f hf h =>
    refine ⟨(hf.intervalIntegrable_of_Icc hab).congr_uIoo (by rw [uIoo_of_le hab]; exact fun u hu => (h u ⟨hu.1.le, hu.2⟩).symm), ?_⟩
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    refine ⟨max B |V b|, fun u hu => ?_⟩
    rcases hu.2.eq_or_lt with rfl | h1
    · exact le_max_right _ _
    · rw [h u ⟨hu.1, h1⟩]; exact (hB u hu).trans (le_max_left _ _)
  | join _ _ h1 h2 =>
    obtain ⟨i1, B1, h1⟩ := h1
    obtain ⟨i2, B2, h2⟩ := h2
    refine ⟨i1.trans i2, max B1 B2, fun u hu => ?_⟩
    rcases le_total u _ with h | h
    · exact (h1 u ⟨hu.1, h⟩).trans (le_max_left _ _)
    · exact (h2 u ⟨h, hu.2⟩).trans (le_max_right _ _)

lemma toMild {L : ℝ} (h : Stepwise V 0 L) : Mild L V := ⟨h.mild.1, h.mild.2⟩

/-- To the right of every place it is continuous. -/
lemma right (h : Stepwise V a b) : ∀ u ∈ Ico a b, ContinuousWithinAt V (Ici u) u := by
  induction h with
  | @piece a b hab f hf h =>
    intro u hu
    have h1 : ContinuousWithinAt f (Ici u) u := (hf u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hu.2) fun v hv => ⟨hu.1.trans hv.1, hv.2⟩)
    refine h1.congr_of_eventuallyEq ?_ (h u hu)
    filter_upwards [Ico_mem_nhdsGE hu.2] with v hv
    exact h v ⟨hu.1.trans hv.1, hv.2⟩
  | @join a p b _ _ h1 h2 =>
    intro u hu
    rcases lt_or_ge u p with h | h
    · exact h1 u ⟨hu.1, h⟩
    · exact h2 u ⟨h, hu.2⟩

/-- One more step, of the height `J` at `s`. -/
lemma add_step (h : Stepwise V a b) (J s : ℝ) : Stepwise (fun u => V u + J * if s ≤ u then 1 else 0) a b := by
  induction h with
  | @piece a b hab f hf h =>
    rcases le_or_gt s a with h1 | h1
    · exact .piece hab (fun u => f u + J) (hf.add continuousOn_const) fun u hu => by simp [h u hu, h1.trans hu.1]
    rcases le_or_gt b s with h2 | h2
    · exact .piece hab f hf fun u hu => by simp [h u hu, hu.2.trans_le h2]
    · refine .join (p := s) (.piece h1.le f (hf.mono (Icc_subset_Icc le_rfl h2.le)) fun u hu => ?_)
        (.piece h2.le (fun u => f u + J) ((hf.mono (Icc_subset_Icc h1.le le_rfl)).add continuousOn_const) fun u hu => ?_)
      · simp [h u ⟨hu.1, hu.2.trans h2⟩, hu.2]
      · simp [h u ⟨h1.le.trans hu.1, hu.2⟩, hu.1]
  | join _ _ h1 h2 => exact .join h1 h2

end Stepwise

/-! ### The angle -/

/-- How fast the angle turns at `u`. -/
noncomputable def turn (S c : ℝ) (V : ℝ → ℝ) (E u θ : ℝ) : ℝ := S * Real.cos θ ^ 2 + (E - V u) / (c * S) * Real.sin θ ^ 2

lemma turn_lip (S c : ℝ) (V : ℝ → ℝ) (E u : ℝ) {K : ℝ} (hK : |(E - V u) / (c * S) - S| ≤ K) (x y : ℝ) :
    |turn S c V E u x - turn S c V E u y| ≤ K * |x - y| := by
  have h1 : turn S c V E u x - turn S c V E u y = ((E - V u) / (c * S) - S) * (Real.sin (x - y) * Real.sin (x + y)) := by
    rw [Real.sin_sub, Real.sin_add, turn, turn, Real.cos_sq', Real.cos_sq']
    have h2 := Real.sin_sq_add_cos_sq x
    have h3 := Real.sin_sq_add_cos_sq y
    linear_combination ((E - V u) / (c * S) - S) * (Real.sin y ^ 2 * h2 - Real.sin x ^ 2 * h3)
  rw [h1, abs_mul, abs_mul]
  have h2 : |Real.sin (x - y)| * |Real.sin (x + y)| ≤ |x - y| * 1 := mul_le_mul Real.abs_sin_le_abs (Real.abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)
  exact mul_le_mul hK (h2.trans_eq (mul_one _)) (by positivity) ((abs_nonneg _).trans hK)

/-- `θ` follows the equation of the angle from `a` to `b`. -/
structure Turns (S c : ℝ) (V : ℝ → ℝ) (E a b : ℝ) (θ : ℝ → ℝ) : Prop where
  cont : ContinuousOn θ (Icc a b)
  rate : ∀ u ∈ Ico a b, HasDerivWithinAt θ (turn S c V E u (θ u)) (Ici u) u

/-- **The angle exists** from any start, across every jump. -/
lemma exists_turns {S c : ℝ} {V : ℝ → ℝ} {a b : ℝ} (hV : Stepwise V a b) (E : ℝ) : ∀ θ₀, ∃ θ, θ a = θ₀ ∧ Turns S c V E a b θ := by
  induction hV with
  | @piece a b hab f hf h =>
    intro θ₀
    have cq : ContinuousOn (fun u => (E - f u) / (c * S)) (Icc a b) := (continuousOn_const.sub hf).div_const _
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cq
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (cq.sub (continuousOn_const (c := S)))
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB a ⟨le_rfl, hab⟩)
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a ⟨le_rfl, hab⟩)
    have hpl : IsPicardLindelof (turn S c f E) (tmin := a) (tmax := b) ⟨a, le_rfl, hab⟩ θ₀ (⟨|S| + B, by positivity⟩ * ⟨b - a, sub_nonneg.mpr hab⟩) 0
        ⟨|S| + B, by positivity⟩ ⟨K, hK0⟩ := by
      refine ⟨fun u hu => LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => ?_), fun x _ => ?_, fun u hu x _ => ?_, ?_⟩
      · rw [Real.dist_eq, Real.dist_eq]; exact turn_lip S c f E u (hK u hu) x y
      · exact continuousOn_const.add (cq.mul continuousOn_const)
      · rw [Real.norm_eq_abs, turn]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_sq]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.cos_sq_le_one _)
        · rw [abs_mul, abs_sq]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.sin_sq_le_one _)).trans (hB u hu)
      · simp only [sub_self, max_eq_left (sub_nonneg.mpr hab), NNReal.coe_zero, sub_zero]
        exact le_of_eq rfl
    obtain ⟨θ, h0, hθ⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨θ, h0, fun u hu => (hθ u hu).continuousWithinAt, fun u hu => ?_⟩
    have h1 : turn S c V E u (θ u) = turn S c f E u (θ u) := by rw [turn, turn, h u hu]
    rw [h1]
    exact (hθ u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE hu.2) fun v hv => ⟨hu.1.trans hv.1, hv.2⟩)
  | @join a p b h1 h2 ih1 ih2 =>
    intro θ₀
    obtain ⟨θ₁, a1, t1⟩ := ih1 θ₀
    obtain ⟨θ₂, a2, t2⟩ := ih2 (θ₁ p)
    refine ⟨fun u => if u ≤ p then θ₁ u else θ₂ u, by simp [h1.le, a1], ?_, fun u hu => ?_⟩
    · rw [← Icc_union_Icc_eq_Icc h1.le h2.le]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact t1.cont.congr fun u hu => by simp [hu.2]
      · refine t2.cont.congr fun u hu => ?_
        rcases hu.1.eq_or_lt with rfl | h
        · simp [a2]
        · simp [not_le.mpr h]
    · rcases lt_or_ge u p with h | h
      · simp only [h.le, ite_true]
        refine (t1.rate u ⟨hu.1, h⟩).congr_of_eventuallyEq ?_ (by simp [h.le])
        filter_upwards [Ico_mem_nhdsGE h] with v hv
        simp [hv.2.le]
      · have h3 : ∀ v, p ≤ v → (if v ≤ p then θ₁ v else θ₂ v) = θ₂ v := fun v hv => by
          rcases hv.eq_or_lt with rfl | h
          · simp [a2]
          · simp [not_le.mpr h]
        simp only [h3 u h]
        refine (t2.rate u ⟨h, hu.2⟩).congr_of_eventuallyEq ?_ (h3 u h)
        filter_upwards [self_mem_nhdsWithin] with v hv
        exact h3 v (h.trans hv)

section angle
variable {S c E L : ℝ} {V θ : ℝ → ℝ}

/-- **Where the angle gets to is continuous in the energy.** -/
lemma end_cont (hS : S ≠ 0) (hc : c ≠ 0) (hV : Stepwise V 0 L) {Θ : ℝ → ℝ → ℝ} (h0 : ∀ E, Θ E 0 = 0) (h : ∀ E, Turns S c V E 0 L (Θ E)) :
    Continuous fun E => Θ E L := by
  obtain ⟨B, hB⟩ := hV.mild.2
  refine continuous_iff_continuousAt.mpr fun E => ?_
  have hL := hV.le
  let K : NNReal := ⟨(|E| + B) / |c * S| + |S|, by have := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hL⟩); positivity⟩
  have hK : ∀ u ∈ Icc 0 L, |(E - V u) / (c * S) - S| ≤ K := fun u hu => by
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_div]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hB u hu])) (abs_nonneg _)
  have near : ∀ E', dist (Θ E' L) (Θ E L) ≤ gronwallBound 0 K (|E' - E| / |c * S|) L := fun E' => by
    have := dist_le_of_approx_trajectories_ODE_of_mem (v := turn S c V E) (s := fun _ => univ) (K := K) (f := Θ E') (g := Θ E) (δ := 0) (a := 0) (b := L)
      (εf := |E' - E| / |c * S|) (εg := 0) (f' := fun u => turn S c V E' u (Θ E' u)) (g' := fun u => turn S c V E u (Θ E u))
      (fun u hu => (LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.dist_eq, Real.dist_eq]; exact turn_lip S c V E u (hK u ⟨hu.1, hu.2.le⟩) x y).lipschitzOnWith)
      (h E').cont (h E').rate (fun u _ => ?_) (fun _ _ => mem_univ _) (h E).cont (h E).rate (fun _ _ => by simp) (fun _ _ => mem_univ _)
      (by simp [h0]) L ⟨hL, le_rfl⟩
    · simpa using this
    · rw [Real.dist_eq, turn, turn, show S * Real.cos (Θ E' u) ^ 2 + (E' - V u) / (c * S) * Real.sin (Θ E' u) ^ 2
        - (S * Real.cos (Θ E' u) ^ 2 + (E - V u) / (c * S) * Real.sin (Θ E' u) ^ 2) = (E' - E) / (c * S) * Real.sin (Θ E' u) ^ 2 by ring,
        abs_mul, abs_div, abs_of_nonneg (sq_nonneg (Real.sin _))]
      exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)
  have small : Filter.Tendsto (fun E' => gronwallBound 0 K (|E' - E| / |c * S|) L) (nhds E) (nhds 0) := by
    have h1 : Continuous fun E' => gronwallBound 0 K (|E' - E| / |c * S|) L := (gronwallBound_continuous_ε 0 K L).comp (by fun_prop)
    have := h1.tendsto E
    simpa [gronwallBound_ε0_δ0] using this
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) near small)

/-- Below the potential the angle does not get past `π / 2`. -/
lemma end_low (hS : 0 < S) (hc : 0 < c) (hL : 0 ≤ L) (h0 : θ 0 = 0) (h : Turns S c V E 0 L θ) (hE : ∀ u ∈ Icc 0 L, E < V u) : θ L ≤ Real.pi / 2 := by
  refine image_le_of_deriv_right_lt_deriv_boundary (f := θ) (B := fun _ => Real.pi / 2) (B' := fun _ => 0) h.cont h.rate
    (by rw [h0]; positivity) (fun u => hasDerivAt_const u _) (fun u hu hπ => ?_) ⟨hL, le_rfl⟩
  rw [turn, hπ, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have : (E - V u) / (c * S) < 0 := div_neg_of_neg_of_pos (by linarith [hE u ⟨hu.1, hu.2.le⟩]) (by positivity)
  linarith

/-- With the energy `c S²` or more to move with, the angle turns at the rate `S` or faster. -/
lemma end_high (hS : 0 < S) (hc : 0 < c) (hL : 0 ≤ L) (h0 : θ 0 = 0) (h : Turns S c V E 0 L θ) (hE : ∀ u ∈ Icc 0 L, V u + c * S ^ 2 ≤ E) : S * L ≤ θ L := by
  refine image_le_of_deriv_right_le_deriv_boundary (f := fun u => S * u) (f' := fun _ => S) (B := θ) (by fun_prop)
    (fun u _ => (((hasDerivAt_id u).const_mul S).congr_deriv (mul_one S)).hasDerivWithinAt) (by simp [h0]) h.cont h.rate (fun u hu => ?_) ⟨hL, le_rfl⟩
  have h1 : S ≤ (E - V u) / (c * S) := by rw [le_div_iff₀ (by positivity)]; linarith [hE u ⟨hu.1, hu.2.le⟩]
  have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.sin (θ u)))
  rw [turn]
  nlinarith [Real.sin_sq_add_cos_sq (θ u)]

/-- **A multiple of `π` is passed once**, and left behind at some least rate. -/
lemma climbs (hS : 0 < S) (hV : Stepwise V 0 L) (h : Turns S c V E 0 L θ) :
    ∃ δ > 0, ∀ k : ℤ, ∀ u ∈ Icc 0 L, ∀ w ∈ Icc 0 L, u ≤ w → k * Real.pi ≤ θ u → k * Real.pi + δ * (w - u) ≤ θ w := by
  obtain ⟨B, hB⟩ := hV.mild.2
  have hL := hV.le
  have hB0 := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hL⟩)
  set K := (|E| + B) / |c * S| + S with hKdef
  have hK0 : 0 < K := by positivity
  have hK : ∀ u ∈ Icc 0 L, |(E - V u) / (c * S) - S| ≤ K := fun u hu => by
    refine (abs_sub _ _).trans (add_le_add ?_ (abs_of_pos hS).le)
    rw [abs_div]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith [hB u hu])) (abs_nonneg _)
  -- so slow that `δ < S - K (δ L)²`
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, δ + K * (δ * L) ^ 2 < S := by
    have : Filter.Tendsto (fun δ : ℝ => δ + K * (δ * L) ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h2 : Continuous fun δ : ℝ => δ + K * (δ * L) ^ 2 := by fun_prop
      have := h2.tendsto 0
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h2, h3⟩ := ((this.eventually_lt_const hS).and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  refine ⟨δ, hδ, fun k u hu w hw huw hk => ?_⟩
  refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun t => k * Real.pi + δ * (t - u)) (f' := fun _ => δ) (B := θ) (a := u) (b := w) (by fun_prop)
    (fun t _ => ((((hasDerivAt_id t).sub_const u).const_mul δ).const_add (k * Real.pi)).congr_deriv (mul_one δ) |>.hasDerivWithinAt)
    (by simpa using hk) (h.cont.mono (Icc_subset_Icc hu.1 hw.2)) (fun t ht => h.rate t ⟨hu.1.trans ht.1, ht.2.trans_le hw.2⟩) (fun t ht heq => ?_)
    ⟨huw, le_rfl⟩
  have ht' : t ∈ Icc 0 L := ⟨hu.1.trans ht.1, ht.2.le.trans hw.2⟩
  have h2 := turn_lip S c V E t (hK t ht') (θ t) (k * Real.pi)
  have h3 : turn S c V E t (k * Real.pi) = S := by
    rw [turn, Real.sin_int_mul_pi, Real.cos_sq', Real.sin_int_mul_pi]; ring
  have h4 : θ t - k * Real.pi = δ * (t - u) := by rw [← heq]; ring
  -- the sine squared, not only the sine, is small
  have h5 : turn S c V E t (θ t) = S + ((E - V t) / (c * S) - S) * Real.sin (θ t) ^ 2 := by rw [turn, Real.cos_sq']; ring
  have h6 : Real.sin (θ t) ^ 2 ≤ (δ * L) ^ 2 := by
    have h7 : Real.sin (θ t) ^ 2 = Real.sin (δ * (t - u)) ^ 2 := by
      rw [show θ t = δ * (t - u) + k * Real.pi by linarith, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul]
      norm_num
    rw [h7]
    have h8 : 0 ≤ δ * (t - u) := mul_nonneg hδ.le (by linarith [ht.1])
    have h9 : δ * (t - u) ≤ δ * L := mul_le_mul_of_nonneg_left (by linarith [hu.1, ht'.2]) hδ.le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs.trans ((abs_of_nonneg h8).trans_le h9)) 2
  have h10 := (abs_le.mp (hK t ht')).1
  have h11 : K * Real.sin (θ t) ^ 2 ≤ K * (δ * L) ^ 2 := mul_le_mul_of_nonneg_left h6 hK0.le
  have h12 := mul_le_mul_of_nonneg_right h10 (sq_nonneg (Real.sin (θ t)))
  rw [h5]
  linarith

/-- A slope from the right that is continuous is a slope. -/
lemma slope_of_right {f g : ℝ → ℝ} (hL : 0 ≤ L) (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (h : ∀ u ∈ Ioo 0 L, HasDerivWithinAt f (g u) (Ioi u) u) : ∀ u ∈ Icc 0 L, HasDerivWithinAt f (g u) (Icc 0 L) u := by
  let G : ℝ → ℝ := fun t => g (max 0 (min t L))
  have hG : Continuous G := hg.comp_continuous (by fun_prop) fun t => ⟨le_max_left _ _, max_le hL (min_le_right _ _)⟩
  have hGg : ∀ t ∈ Icc 0 L, G t = g t := fun t ht => by simp only [G]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have h1 : ∀ u ∈ Icc 0 L, f u = f 0 + ∫ t in 0..u, G t := fun u hu => by
    have := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := f) (f' := G) hu.1 (hf.mono (Icc_subset_Icc le_rfl hu.2))
      (fun t ht => by rw [hGg t ⟨ht.1.le, ht.2.le.trans hu.2⟩]; exact h t ⟨ht.1, ht.2.trans_le hu.2⟩) (hG.intervalIntegrable _ _)
    rw [this]; ring
  intro u hu
  rw [← hGg u hu]
  exact (((hG.integral_hasStrictDerivAt 0 u).hasDerivAt.const_add (f 0)).hasDerivWithinAt).congr h1 (h1 u hu)

/-- **From the angle back to the wave.** -/
lemma state_of_turns (hS : 0 < S) (hc : 0 < c) (hV : Stepwise V 0 L) (h : Turns S c V E 0 L θ) (h0 : θ 0 = 0) (h1 : Real.sin (θ L) = 0) :
    ∃ r : ℝ → ℝ, (∀ u, 0 < r u) ∧ Standing L c V E (fun u => r u * Real.sin (θ u)) (fun u => S * r u * Real.cos (θ u)) := by
  have hL := hV.le
  set ρ : ℝ → ℝ := fun t => (S - (E - V t) / (c * S)) * (Real.sin (θ t) * Real.cos (θ t)) with hρ
  have cs : ContinuousOn (fun t => Real.sin (θ t) * Real.cos (θ t)) (Icc 0 L) := (Real.continuous_sin.comp_continuousOn h.cont).mul (Real.continuous_cos.comp_continuousOn h.cont)
  have iρ : IntervalIntegrable ρ volume 0 L :=
    (intervalIntegrable_const.sub ((intervalIntegrable_const.sub hV.mild.1).div_const _)).mul_continuousOn (by rwa [uIcc_of_le hL])
  let r : ℝ → ℝ := fun u => Real.exp (∫ t in 0..u, ρ t)
  have cr : ContinuousOn r (Icc 0 L) := by
    have := intervalIntegral.continuousOn_primitive_interval' iρ left_mem_uIcc
    rw [uIcc_of_le hL] at this
    exact Real.continuous_exp.comp_continuousOn this
  have dr : ∀ u ∈ Ico 0 L, HasDerivWithinAt r (r u * ρ u) (Ici u) u := fun u hu => by
    have hsub : uIcc 0 u ⊆ uIcc 0 L := by rw [uIcc_of_le hu.1, uIcc_of_le hL]; exact Icc_subset_Icc le_rfl hu.2.le
    have cρ : ContinuousWithinAt ρ (Ioi u) u := by
      have a1 := ((continuousWithinAt_const (b := S)).sub (((continuousWithinAt_const (b := E)).sub (hV.right u hu)).div_const (c * S)))
      have a2 : ContinuousWithinAt θ (Ici u) u := (h.rate u hu).continuousWithinAt
      exact (a1.mul ((Real.continuous_sin.continuousAt.comp_continuousWithinAt a2).mul (Real.continuous_cos.continuousAt.comp_continuousWithinAt a2))).mono Ioi_subset_Ici_self
    have hm : StronglyMeasurableAtFilter ρ (nhdsWithin u (Ioi u)) volume :=
      ⟨Ioc u L, Ioc_mem_nhdsGT hu.2, ((intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp iρ).aestronglyMeasurable.mono_set (Ioc_subset_Ioc hu.1 le_rfl)⟩
    exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici u) (t := Ioi u) (iρ.mono_set hsub) hm cρ).exp
  have dψ : ∀ u ∈ Ico 0 L, HasDerivWithinAt (fun u => r u * Real.sin (θ u)) (S * r u * Real.cos (θ u)) (Ici u) u := fun u hu => by
    refine ((dr u hu).mul (h.rate u hu).sin).congr_deriv ?_
    simp only [hρ, turn]
    have := Real.sin_sq_add_cos_sq (θ u)
    linear_combination S * r u * Real.cos (θ u) * this
  have dψ' : ∀ u ∈ Ico 0 L, HasDerivWithinAt (fun u => S * r u * Real.cos (θ u)) ((V u - E) / c * (r u * Real.sin (θ u))) (Ici u) u := fun u hu => by
    refine (((dr u hu).const_mul S).mul (h.rate u hu).cos).congr_deriv ?_
    simp only [hρ, turn]
    have := Real.sin_sq_add_cos_sq (θ u)
    have h2 : (V u - E) / c = -(S * ((E - V u) / (c * S))) := by field_simp; ring
    rw [h2]
    linear_combination (-(S * ((E - V u) / (c * S))) * r u * Real.sin (θ u)) * this
  have cψ : ContinuousOn (fun u => r u * Real.sin (θ u)) (Icc 0 L) := cr.mul (Real.continuous_sin.comp_continuousOn h.cont)
  have cψ' : ContinuousOn (fun u => S * r u * Real.cos (θ u)) (Icc 0 L) := (continuousOn_const.mul cr).mul (Real.continuous_cos.comp_continuousOn h.cont)
  refine ⟨r, fun u => Real.exp_pos _, slope_of_right hL cψ cψ' fun u hu => (dψ u ⟨hu.1.le, hu.2⟩).mono Ioi_subset_Ici_self, cψ',
    fun u hu => (dψ' u hu).mono Ioi_subset_Ici_self, by simp [h0], by simp [h1]⟩

end angle

/-! ### The states -/

/-- **Sturm's theorem.** In a potential between `v` and `B`, with any finite number of jumps, there is for every `i` a state with exactly `i` zeros
between the walls. Its energy lies between `v` and `B + c ((i + 1) π / L)²`. -/
theorem exists_state {L c v B : ℝ} (hL : 0 < L) (hc : 0 < c) {V : ℝ → ℝ} (hV : Stepwise V 0 L) (hv : ∀ u ∈ Icc 0 L, v ≤ V u)
    (hB : ∀ u ∈ Icc 0 L, V u ≤ B) (i : ℕ) : ∃ E ψ ψ', Standing L c V E ψ ψ' ∧ (∃ s : Finset ℝ, s.card = i ∧ ∀ u, u ∈ s ↔ u ∈ Ioo 0 L ∧ ψ u = 0) ∧
      v ≤ E ∧ E ≤ B + c * ((i + 1) * Real.pi / L) ^ 2 := by
  have hπ := Real.pi_pos
  set S := (i + 1) * Real.pi / L with hS
  have hS0 : 0 < S := by positivity
  choose Θ h0 hΘ using fun E => exists_turns (S := S) (c := c) hV E 0
  have hSL : S * L = (i + 1) * Real.pi := by rw [hS]; field_simp
  have hvB : v ≤ B := (hv 0 ⟨le_rfl, hL.le⟩).trans (hB 0 ⟨le_rfl, hL.le⟩)
  -- some energy fits
  obtain ⟨E, ⟨-, hE1⟩, hE⟩ : ∃ E ∈ Icc (v - 1) (B + c * S ^ 2), Θ E L = (i + 1) * Real.pi := by
    have a1 : Θ (v - 1) L ≤ Real.pi / 2 := end_low hS0 hc hL.le (h0 _) (hΘ _) fun u hu => by linarith [hv u hu]
    have a2 : (i + 1) * Real.pi ≤ Θ (B + c * S ^ 2) L := hSL ▸ end_high hS0 hc hL.le (h0 _) (hΘ _) fun u hu => by linarith [hB u hu]
    have hle : v - 1 ≤ B + c * S ^ 2 := by have : 0 ≤ c * S ^ 2 := by positivity
                                           linarith
    have := intermediate_value_Icc hle (end_cont hS0.ne' hc.ne' hV h0 hΘ).continuousOn
    exact this ⟨a1.trans (by nlinarith [show (0 : ℝ) ≤ i * Real.pi by positivity]), a2⟩
  obtain ⟨θ, hθ, h00, hE⟩ : ∃ θ, Turns S c V E 0 L θ ∧ θ 0 = 0 ∧ θ L = (i + 1) * Real.pi := ⟨Θ E, hΘ E, h0 E, hE⟩
  obtain ⟨r, hr, hψ⟩ := state_of_turns hS0 hc hV hθ h00 (by rw [hE]; exact_mod_cast Real.sin_nat_mul_pi (i + 1))
  obtain ⟨δ, hδ, up⟩ := climbs hS0 hV hθ
  -- one zero for each multiple of `π` on the way
  have hz : ∀ k : ℕ, k < i → ∃ u ∈ Icc 0 L, θ u = (k + 1) * Real.pi := fun k hk => by
    have := intermediate_value_Icc hL.le hθ.cont
    rw [h00, hE] at this
    refine this ⟨by positivity, ?_⟩
    have : (k : ℝ) + 1 ≤ i + 1 := by exact_mod_cast (show k + 1 ≤ i + 1 by omega)
    gcongr
  have only : ∀ k : ℤ, ∀ u ∈ Icc 0 L, ∀ w ∈ Icc 0 L, θ u = k * Real.pi → θ w = k * Real.pi → u = w := by
    intro k u hu w hw h1 h2
    rcases lt_trichotomy u w with h3 | h3 | h3
    · have := up k u hu w hw h3.le h1.ge; nlinarith [mul_pos hδ (sub_pos.mpr h3)]
    · exact h3
    · have := up k w hw u hu h3.le h2.ge; nlinarith [mul_pos hδ (sub_pos.mpr h3)]
  have zeros : ∃ s : Finset ℝ, s.card = i ∧ ∀ u, u ∈ s ↔ u ∈ Ioo 0 L ∧ r u * Real.sin (θ u) = 0 := by
    choose! z hz1 hz2 using hz
    refine ⟨(Finset.range i).image z, ?_, fun u => ?_⟩
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      have h1 := hz2 a (by simpa using ha)
      rw [hab, hz2 b (by simpa using hb)] at h1
      have := mul_right_cancel₀ hπ.ne' h1
      exact_mod_cast (by linarith : (a : ℝ) = b)
    · rw [Finset.mem_image]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hk := Finset.mem_range.mp hk
        obtain ⟨m1, m2⟩ := hz1 k hk
        have h2 := hz2 k hk
        refine ⟨⟨m1.lt_of_ne fun h => ?_, m2.lt_of_ne fun h => ?_⟩, ?_⟩
        · rw [← h, h00] at h2
          exact absurd h2 (by positivity)
        · rw [h, hE] at h2
          have := mul_right_cancel₀ hπ.ne' h2
          have : (i : ℝ) = k := by linarith
          have : i = k := by exact_mod_cast this
          omega
        · rw [h2, show ((k : ℝ) + 1) * Real.pi = (k + 1 : ℕ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi, mul_zero]
      · rintro ⟨⟨u0, u1⟩, hsin⟩
        have hu : u ∈ Icc 0 L := ⟨u0.le, u1.le⟩
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp ((mul_eq_zero.mp hsin).resolve_left (hr u).ne')
        have m1 : 0 < m := by
          have := up 0 0 ⟨le_rfl, hL.le⟩ u hu u0.le (by simp [h00])
          have h3 : 0 < (m : ℝ) * Real.pi := by rw [hm]; simp at this; nlinarith [mul_pos hδ u0]
          exact_mod_cast pos_of_mul_pos_left h3 hπ.le
        have m2 : m < i + 1 := by
          by_contra! h
          have := up (i + 1) u hu L ⟨hL.le, le_rfl⟩ u1.le (by rw [← hm]; gcongr)
          rw [hE] at this
          push_cast at this
          nlinarith [mul_pos hδ (sub_pos.mpr u1)]
        obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
        have hk : k < i := by omega
        refine ⟨k, Finset.mem_range.mpr hk, only (k + 1) _ (hz1 k hk) _ hu ?_ hm.symm⟩
        rw [hz2 k hk]; push_cast; ring
  refine ⟨E, _, _, hψ, zeros, ?_, hE1⟩
  obtain ⟨s, -, hs⟩ := zeros
  obtain ⟨z, hz⟩ := exists_zeros hL hψ.left hψ.right s hs
  exact floor_le hc hψ hz hV.toMild hv

/-- **One state for each level**: two of the same energy are multiples of each other. -/
theorem one_state {L c E : ℝ} (hL : 0 ≤ L) {V ψ ψ' χ χ' : ℝ → ℝ} (hV : Mild L V) (hψ : Standing L c V E ψ ψ') (hχ : Standing L c V E χ χ') :
    ∀ u ∈ Icc 0 L, χ' 0 * ψ u = ψ' 0 * χ u := by
  have h : Standing L c V E (fun u => χ' 0 * ψ u - ψ' 0 * χ u) (fun u => χ' 0 * ψ' u - ψ' 0 * χ' u) := by
    refine ⟨fun u hu => ((hψ.slope u hu).const_mul _).sub ((hχ.slope u hu).const_mul _), (continuousOn_const.mul hψ.cont').sub (continuousOn_const.mul hχ.cont'),
      fun u hu => (((hψ.curve u hu).const_mul _).sub ((hχ.curve u hu).const_mul _)).congr_deriv (by ring), ?_, ?_⟩
    · simp [hψ.left, hχ.left]
    · simp [hψ.right, hχ.right]
  intro u hu
  have := h.unique hV ⟨le_rfl, hL⟩ (by simp [hψ.left, hχ.left]) (by ring) u hu
  linarith

/-- **More zeros, more energy**, and never the same. -/
theorem more_zeros_lt {L c E E' : ℝ} (hL : 0 < L) (hc : 0 < c) {V ψ ψ' χ χ' : ℝ → ℝ} (hψ : Standing L c V E ψ ψ') (hχ : Standing L c V E' χ χ')
    (s r : Finset ℝ) (hs : ∀ u, u ∈ s ↔ u ∈ Ioo 0 L ∧ ψ u = 0) (hr : ∀ u, u ∈ r ↔ u ∈ Ioo 0 L ∧ χ u = 0) (hV : Mild L V) (hsr : s.card < r.card) : E < E' := by
  refine (more_zeros hL hc hψ hχ s r hs hr hV hsr.le).lt_of_ne fun h => ?_
  subst h
  have h1 := one_state hL.le hV hψ hχ
  -- neither starts with the slope 0, or it would be 0 everywhere and have infinitely many zeros
  have start : ∀ {φ φ' : ℝ → ℝ} (_ : Standing L c V E φ φ') (t : Finset ℝ) (_ : ∀ u, u ∈ t ↔ u ∈ Ioo 0 L ∧ φ u = 0), φ' 0 ≠ 0 := fun hφ t ht h0 =>
    absurd (t.finite_toSet.subset fun u (hu : u ∈ Ioo 0 L) => (ht u).mpr ⟨hu, hφ.unique hV ⟨le_rfl, hL.le⟩ hφ.left h0 u (Ioo_subset_Icc_self hu)⟩)
      (Ioo_infinite hL)
  have a := start hψ s hs
  have b := start hχ r hr
  have : s = r := Finset.ext fun u => by
    rw [hs, hr]
    refine and_congr_right fun hu => ?_
    have h2 := h1 u (Ioo_subset_Icc_self hu)
    constructor
    · intro h3; rw [h3, mul_zero] at h2; exact (mul_eq_zero.mp h2.symm).resolve_left a
    · intro h3; rw [h3, mul_zero] at h2; exact (mul_eq_zero.mp h2).resolve_left b
  rw [this] at hsr
  exact lt_irrefl _ hsr

end QMKitChecks.GridError
