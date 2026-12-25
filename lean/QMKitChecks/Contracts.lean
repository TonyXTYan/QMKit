/-
The two games round `js/stirap.js` and `js/rice-mele.js`: what their scores can be, how the courier finds its place in a run, and why the conveyor gives the
same whenever it is looked at.
-/
import Mathlib.Analysis.Real.Sqrt

/-!
# Scores, and going back in a run

* `courier_range`, `courier_faster`, `courier_won` : the score of `stirap-courier.js` lies between 0 and 1000, the same transfer in less time never scores
  less, and a contract that is kept is worth at
  least `650 f (1 - m)`, with its own limits `f` for the fidelity and `m` for the relay.
* `conveyor_range` : a delivery of `topological-conveyor.js` is worth between 100 and 300.
* `find_right` : the search of `frame` in the courier ends at two neighbouring samples with the time between them.
* `never_depends` : the conveyor keeps some states on its way and goes back to them. Whatever times it was sent to before, it then holds what a run straight to
  that time would.

The scores are taken before they are rounded.
-/

namespace QMKitChecks.Contracts

/-! ### The courier -/

/-- `clamp(v, 0, 1)`. -/
noncomputable def clamp (v : ℝ) : ℝ := max 0 (min 1 v)

/-- `score` of the courier: `F` is the fidelity, `m` the greatest share in the relay, `T` the time and `A` the coupling of the run, `D` and `P` the limits for
these two. -/
noncomputable def courier (F m T A D P : ℝ) : ℝ := 1000 * min 1 F * max 0 (1 - m) * min 1 (D / T) * min 1 (P / max A 1e-12) * (0.65 + 0.35 * clamp (1 - T / D))

lemma clamp_range (v : ℝ) : 0 ≤ clamp v ∧ clamp v ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp_mono {u v : ℝ} (h : u ≤ v) : clamp u ≤ clamp v := max_le_max le_rfl (min_le_min le_rfl h)

/-- **The score lies between 0 and 1000.** -/
theorem courier_range {F m T A D P : ℝ} (hF : 0 ≤ F) (hm : 0 ≤ m) (hT : 0 < T) (hD : 0 < D) (hP : 0 < P) : 0 ≤ courier F m T A D P ∧ courier F m T A D P ≤ 1000 := by
  have hA : 0 < max A 1e-12 := lt_max_of_lt_right (by norm_num)
  obtain ⟨c0, c1⟩ := clamp_range (1 - T / D)
  have f0 : 0 ≤ min 1 F := le_min zero_le_one hF
  have m0 : 0 ≤ max 0 (1 - m) := le_max_left _ _
  have m1 : max 0 (1 - m) ≤ 1 := max_le zero_le_one (by linarith)
  have d0 : 0 ≤ min 1 (D / T) := le_min zero_le_one (by positivity)
  have p0 : 0 ≤ min 1 (P / max A 1e-12) := le_min zero_le_one (by positivity)
  have l0 : 0 ≤ 0.65 + 0.35 * clamp (1 - T / D) := by linarith
  refine ⟨by rw [courier]; positivity, ?_⟩
  calc courier F m T A D P ≤ 1000 * 1 * 1 * 1 * 1 * 1 := by
        rw [courier]; gcongr
        · exact min_le_left _ _
        · exact min_le_left _ _
        · exact min_le_left _ _
        · linarith
    _ = 1000 := by norm_num

/-- **Less time never scores less**, for the same transfer. -/
theorem courier_faster {F m T T' A D P : ℝ} (hF : 0 ≤ F) (hT' : 0 < T') (h : T' ≤ T) (hD : 0 < D) (hP : 0 < P) : courier F m T A D P ≤ courier F m T' A D P := by
  have hA : 0 < max A 1e-12 := lt_max_of_lt_right (by norm_num)
  have f0 : 0 ≤ min 1 F := le_min zero_le_one hF
  have m0 : 0 ≤ max 0 (1 - m) := le_max_left _ _
  have d0 : 0 ≤ min 1 (D / T) := le_min zero_le_one (by have := hT'.trans_le h; positivity)
  have d1 : 0 ≤ min 1 (D / T') := le_min zero_le_one (by positivity)
  have p0 : 0 ≤ min 1 (P / max A 1e-12) := le_min zero_le_one (by positivity)
  have c0 := (clamp_range (1 - T / D)).1
  have l0 : 0 ≤ 0.65 + 0.35 * clamp (1 - T / D) := by linarith
  have e1 : min 1 (D / T) ≤ min 1 (D / T') := min_le_min le_rfl (div_le_div_of_nonneg_left hD.le hT' h)
  have e2 : clamp (1 - T / D) ≤ clamp (1 - T' / D) := clamp_mono (sub_le_sub_left (div_le_div_of_nonneg_right h hD.le) 1)
  rw [courier, courier]
  gcongr

/-- **A contract that is kept is worth something**: `650 f (1 - m₀)` at least, if the fidelity is `f` or more, the relay holds `m₀` or less, and time and
coupling are within their limits. -/
theorem courier_won {F m T A D P f m₀ : ℝ} (hf : 0 ≤ f) (hf1 : f ≤ 1) (h1 : f ≤ F) (hm : m₀ ≤ 1) (h2 : m ≤ m₀) (hT : 0 < T) (h3 : T ≤ D) (hA : 1e-12 ≤ A)
    (h4 : A ≤ P) :
    650 * f * (1 - m₀) ≤ courier F m T A D P := by
  have a0 : 0 < A := lt_of_lt_of_le (by norm_num) hA
  have e1 : min 1 (D / T) = 1 := min_eq_left ((one_le_div hT).2 h3)
  have e2 : min 1 (P / max A 1e-12) = 1 := by rw [max_eq_left hA]; exact min_eq_left ((one_le_div a0).2 h4)
  have e3 : f ≤ min 1 F := le_min hf1 h1
  have e4 : 1 - m₀ ≤ max 0 (1 - m) := le_max_of_le_right (by linarith)
  have c0 := (clamp_range (1 - T / D)).1
  rw [courier, e1, e2, mul_one, mul_one]
  have g1 : f * (1 - m₀) ≤ min 1 F * max 0 (1 - m) := mul_le_mul e3 e4 (by linarith) (hf.trans e3)
  have g0 : 0 ≤ f * (1 - m₀) := mul_nonneg hf (by linarith)
  have g2 := mul_le_mul g1 (by linarith : (0.65 : ℝ) ≤ 0.65 + 0.35 * clamp (1 - T / D)) (by norm_num) (g0.trans g1)
  linarith

/-- The search of `frame`: halve the stretch from `lo` to `hi` until they are neighbours. `s` are the times of the samples. -/
noncomputable def find (s : ℕ → ℝ) (t : ℝ) (lo hi : ℕ) : ℕ × ℕ :=
  if hi - lo > 1 then
    if s ((lo + hi) / 2) > t then find s t lo ((lo + hi) / 2) else find s t ((lo + hi) / 2) hi
  else (lo, hi)
termination_by hi - lo
decreasing_by all_goals omega

/-- **The search ends at the right pair**: two samples next to each other, with the time asked for between them. So the shares that are drawn are never taken
from beyond a sample. -/
theorem find_right (s : ℕ → ℝ) (t : ℝ) (lo hi : ℕ) (h : lo < hi) (h1 : s lo ≤ t) (h2 : t ≤ s hi) :
    (find s t lo hi).2 = (find s t lo hi).1 + 1 ∧ lo ≤ (find s t lo hi).1 ∧ (find s t lo hi).2 ≤ hi ∧ s (find s t lo hi).1 ≤ t ∧ t ≤ s (find s t lo hi).2 := by
  induction lo, hi using find.induct s t with
  | case1 lo hi h0 h3 ih =>
    rw [find, ite_eq_left h0, ite_eq_left h3]
    obtain ⟨a, b, c, d, e⟩ := ih (by omega) h1 h3.le
    exact ⟨a, b, c.trans (by omega), d, e⟩
  | case2 lo hi h0 h3 ih =>
    rw [find, ite_eq_left h0, ite_eq_right h3]
    obtain ⟨a, b, c, d, e⟩ := ih (by omega) (not_lt.1 h3) h2
    exact ⟨a, le_trans (by omega) b, c, d, e⟩
  | case3 lo hi h0 =>
    rw [find, ite_eq_right h0]
    exact ⟨by simp only; omega, le_rfl, le_rfl, h1, h2⟩

/-! ### The conveyor -/

/-- `spare` of the conveyor. -/
noncomputable def spare (part whole : ℝ) : ℝ := max 0 (1 - part / whole)

/-- What a delivery is worth: for the time it took against the deadline, how far it is off the target, and what it left in the upper band. -/
noncomputable def conveyor (time deadline error tolerance excitation most : ℝ) : ℝ := 100 + 100 * spare time deadline + 50 * spare error tolerance + 50
    * spare excitation most

/-- **A delivery is worth between 100 and 300.** -/
theorem conveyor_range {time deadline error tolerance excitation most : ℝ} (h1 : 0 ≤ time) (h2 : 0 < deadline) (h3 : 0 ≤ error) (h4 : 0 < tolerance)
    (h5 : 0 ≤ excitation) (h6 : 0 < most) :
    100 ≤ conveyor time deadline error tolerance excitation most ∧ conveyor time deadline error tolerance excitation most ≤ 300 := by
  have r : ∀ {a b : ℝ}, 0 ≤ a → 0 < b → 0 ≤ spare a b ∧ spare a b ≤ 1 := fun ha hb => ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg ha hb.le])⟩
  have := r h1 h2; have := r h3 h4; have := r h5 h6
  rw [conveyor]; constructor <;> linarith

section again
variable {σ : Type*} (step : ℕ → σ → σ) (start : σ) (every : ℕ)

/-- A run straight on: the state after `m` steps. `step m` is the step from the time `m dt`. -/
def straight : ℕ → σ
  | 0 => start
  | m + 1 => step m (straight m)

/-- What the conveyor holds: how many steps it is at, the state there, and the states that it kept, at every `every`-th step. -/
structure Held (σ : Type*) where
  m : ℕ
  state : σ
  kept : ℕ → Option σ

/-- At the start only the first state is kept. -/
def Held.first : Held σ := ⟨0, start, fun k => if k = 0 then some start else none⟩

/-- One turn of the loop in `#to`: step, and keep the state if it is one to keep and there is none yet. -/
def onward (c : Held σ) : Held σ :=
  ⟨c.m + 1, step c.m c.state, if (c.m + 1) % every = 0 ∧ c.kept ((c.m + 1) / every) = none then Function.update c.kept ((c.m + 1) / every)
      (some (step c.m c.state)) else c.kept⟩

/-- `#to`, for the step `goal`: for an earlier time back to the state kept last before it, and then on. -/
def goTo (c : Held σ) (goal : ℕ) : Held σ :=
  let c' := if goal < c.m then match c.kept (goal / every) with
    | some s => ⟨goal / every * every, s, c.kept⟩
    | none => c else c
  (onward step every)^[goal - c'.m] c'

/-- What always holds: the state is that of a run straight on, and so are those that are kept, and none that lies behind is missing. -/
def Sound (c : Held σ) : Prop := c.state = straight step start c.m ∧ (∀ k s, c.kept k = some s → s = straight step start (k * every)) ∧ ∀ k,
    k * every ≤ c.m → c.kept k ≠ none

variable {step start every}

lemma first_sound (he : 0 < every) : Sound step start every (Held.first start) := by
  refine ⟨rfl, fun k s h => ?_, fun k h => ?_⟩
  · simp only [Held.first] at h
    split_ifs at h with h0
    · rw [h0, zero_mul]; exact (Option.some.inj h).symm
  · have : k = 0 := by
      simp only [Held.first, Nat.le_zero, Nat.mul_eq_zero] at h; omega
    simp [Held.first, this]

lemma onward_sound (he : 0 < every) {c : Held σ} (h : Sound step start every c) : Sound step start every (onward step every c) := by
  obtain ⟨h1, h2, h3⟩ := h
  have s : step c.m c.state = straight step start (c.m + 1) := by rw [h1]; rfl
  refine ⟨s, fun k x hk => ?_, fun k hk => ?_⟩
  · simp only [onward] at hk
    split_ifs at hk with h0
    · by_cases e : k = (c.m + 1) / every
      · rw [e, Function.update_self] at hk
        rw [← Option.some.inj hk, s, e, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0.1)]
      · rw [Function.update_of_ne e] at hk; exact h2 k x hk
    · exact h2 k x hk
  · simp only [onward] at hk ⊢
    by_cases e : k * every ≤ c.m
    · have := h3 k e
      split_ifs with h0
      · by_cases e' : k = (c.m + 1) / every
        · rw [e', Function.update_self]; simp
        · rwa [Function.update_of_ne e']
      · exact this
    · have e1 : k * every = c.m + 1 := by omega
      have e2 : (c.m + 1) % every = 0 := by rw [← e1]; exact Nat.mul_mod_left _ _
      have e3 : (c.m + 1) / every = k := by rw [← e1]; exact Nat.mul_div_cancel _ he
      rw [e2, e3]
      split_ifs with h0
      · rw [Function.update_self]; simp
      · intro h; exact h0 ⟨rfl, h⟩

lemma onwards_sound (he : 0 < every) (n : ℕ) {c : Held σ} (h : Sound step start every c) : Sound step start every ((onward step every)^[n] c)
    ∧ ((onward step every)^[n] c).m = c.m + n := by
  induction n with
  | zero => exact ⟨h, rfl⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact ⟨onward_sound he ih.1,
      by rw [show (onward step every ((onward step every)^[n] c)).m = ((onward step every)^[n] c).m + 1 from rfl, ih.2]; rfl⟩

lemma goTo_sound (he : 0 < every) {c : Held σ} (h : Sound step start every c) (goal : ℕ) : Sound step start every (goTo step every c goal)
    ∧ (goTo step every c goal).m = goal := by
  rw [goTo]
  by_cases h0 : goal < c.m
  · have le : goal / every * every ≤ goal := Nat.div_mul_le_self _ _
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (h.2.2 (goal / every) (le.trans h0.le))
    simp only [ite_eq_left h0, hs]
    have := onwards_sound (step := step) (start := start) he (goal - goal / every * every) (c := ⟨goal / every * every, s, c.kept⟩)
        ⟨h.2.1 _ _ hs, h.2.1, fun k hk => h.2.2 k (hk.trans (le.trans h0.le))⟩
    exact ⟨this.1, this.2.trans (by simp only; omega)⟩
  · simp only [ite_eq_right h0]
    have := onwards_sound (step := step) (start := start) he (goal - c.m) h
    exact ⟨this.1, this.2.trans (by omega)⟩

/-- **What the conveyor holds never depends on the frames.** Send it to any steps in any order, forward or back: at the last of them it holds the state of a
run straight there. -/
theorem never_depends (he : 0 < every) (goals : List ℕ) (goal : ℕ) :
    (goTo step every (goals.foldl (goTo step every) (Held.first start)) goal).state = straight step start goal := by
  have all : ∀ (goals : List ℕ) (c : Held σ), Sound step start every c → Sound step start every (goals.foldl (goTo step every) c) := fun goals => by
    induction goals with
    | nil => exact fun c h => h
    | cons g gs ih => exact fun c h => ih _ (goTo_sound he h g).1
  have := goTo_sound (step := step) (start := start) he (all goals _ (first_sound he)) goal
  rw [this.1.1, this.2]

end again

end QMKitChecks.Contracts
