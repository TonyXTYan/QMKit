/-
The table of the sandbox and its games, `demos/parts/table.js`: distances to a stroke, looks at one spot, and the chance that has left at the edge.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A particle on a table

* `segment_least`, `segment_found` : `toSegment` is the distance to the nearest point between the two ends, also where they are the same point.
* `soft_range`, `soft_falls`, `soft_edge` : `soft` falls from 1 to 0 and is one half at the edge.
* `weigh_whole` : after every look what is on the table and what has left **add up to 1 again**.
* `look_yes`, `look_no` : the two answers multiply `ψ` by `√E` and `√(1 - E)`, and the number that each is divided by is the root of **the chance of that
  answer**.
* `look_mean`, `look_lost` : so on average over the two a look moves no chance about, neither on the table nor to the edge.
* `find_iff`, `find_chance`, `find_none` : `find` starts from each cell with the chance that the particle is in it, and says that it has left with the chance
  `lost`.
* `join_share` : a wave thrown in on top of `n` others gets the weight 1 where they have `n` together.
* `count_frames` : the number of whole steps in a time does not depend on rounding below a millionth of a step.
* `second_wave` : the fourth-order differences in `energy` give a wave of the grid the energy `4u(1 + u/3)/2dx²` with `u = sin²(k dx/2)`, which is never
  negative.

`normal`, by which `find` blurs its place, is in `Normal.lean`, and the time step in `Fluid.lean` and `SplitStep.lean`.
-/

open Real MeasureTheory

namespace QMKitChecks.TableLab

/-! ### Distances and soft edges -/

/-- `s` in `toSegment`: how far along the stretch from `a` to `b` the nearest point is, held between 0 and 1. The `|| 1` of the code stands for a stretch of no
length. -/
noncomputable def along (p a b : ℝ × ℝ) : ℝ :=
  let u := (b.1 - a.1, b.2 - a.2)
  let l := u.1 * u.1 + u.2 * u.2
  min (max (((p.1 - a.1) * u.1 + (p.2 - a.2) * u.2) / if l = 0 then 1 else l) 0) 1

/-- `toSegment(x, y, a, b)`. -/
noncomputable def toSegment (p a b : ℝ × ℝ) : ℝ := √((p.1 - a.1 - along p a b * (b.1 - a.1)) ^ 2 + (p.2 - a.2 - along p a b * (b.2 - a.2)) ^ 2)

theorem along_mem (p a b : ℝ × ℝ) : 0 ≤ along p a b ∧ along p a b ≤ 1 := ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

/-- **No point of the stretch is nearer.** -/
theorem segment_least (p a b : ℝ × ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    toSegment p a b ≤ √((p.1 - (a.1 + s * (b.1 - a.1))) ^ 2 + (p.2 - (a.2 + s * (b.2 - a.2))) ^ 2) := by
  rw [toSegment]
  refine sqrt_le_sqrt ?_
  by_cases hl : (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2) = 0
  · have x : b.1 - a.1 = 0 := by nlinarith [mul_self_nonneg (b.1 - a.1), mul_self_nonneg (b.2 - a.2)]
    have y : b.2 - a.2 = 0 := by nlinarith [mul_self_nonneg (b.1 - a.1), mul_self_nonneg (b.2 - a.2)]
    rw [x, y]; simp
  · have pos : 0 < (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2) :=
      lt_of_le_of_ne (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Ne.symm hl)
    have e : along p a b = min (max (((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2)) / ((b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2))) 0) 1 := by
      simp only [along, hl, ite_false]
    rw [e]
    set l := (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2) with hl'
    set d := (p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2) with hd
    -- as a function of the place along the stretch the square is a parabola with its least value at d/l
    have para : ∀ t : ℝ, (p.1 - a.1 - t * (b.1 - a.1)) ^ 2 + (p.2 - a.2 - t * (b.2 - a.2)) ^ 2 =
        (p.1 - a.1) ^ 2 + (p.2 - a.2) ^ 2 - d ^ 2 / l + l * (t - d / l) ^ 2 := fun t => by
      have h2 : l * (t - d / l) ^ 2 = l * t ^ 2 - 2 * t * d + d ^ 2 / l := by field_simp; ring
      rw [h2, hl', hd]; ring
    have para' := para s
    rw [show (p.1 - (a.1 + s * (b.1 - a.1))) ^ 2 + (p.2 - (a.2 + s * (b.2 - a.2))) ^ 2 =
        (p.1 - a.1 - s * (b.1 - a.1)) ^ 2 + (p.2 - a.2 - s * (b.2 - a.2)) ^ 2 by ring, para, para]
    have near : (min (max (d / l) 0) 1 - d / l) ^ 2 ≤ (s - d / l) ^ 2 := by
      rcases le_total (d / l) 0 with h | h
      · rw [max_eq_right h, min_eq_left zero_le_one]; nlinarith
      · rw [max_eq_left h]
        rcases le_total (d / l) 1 with h' | h'
        · rw [min_eq_left h', sub_self]; nlinarith [sq_nonneg (s - d / l)]
        · rw [min_eq_right h']; nlinarith
    linarith [mul_le_mul_of_nonneg_left near pos.le]

/-- And one is that near. -/
theorem segment_found (p a b : ℝ × ℝ) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ toSegment p a b = √((p.1 - (a.1 + s * (b.1 - a.1))) ^ 2 + (p.2 - (a.2 + s * (b.2 - a.2))) ^ 2) :=
  ⟨along p a b, (along_mem p a b).1, (along_mem p a b).2, by rw [toSegment]; congr 2 <;> ring⟩

/-- `soft(d, over)`. -/
noncomputable def soft (d over : ℝ) : ℝ := 1 / (1 + exp (min (max (d / over) (-40)) 40))

theorem soft_range (d over : ℝ) : 0 < soft d over ∧ soft d over < 1 := by
  have := exp_pos (min (max (d / over) (-40)) 40)
  exact ⟨by rw [soft]; positivity, by rw [soft, div_lt_one (by positivity)]; linarith⟩

/-- Further out it is never more. -/
theorem soft_falls {over : ℝ} (h : 0 < over) : Antitone fun d => soft d over := by
  intro c d hcd
  have hc : c / over ≤ d / over := by gcongr
  have := exp_le_exp.2 (min_le_min_right 40 (max_le_max_right (-40) hc))
  have p := exp_pos (min (max (c / over) (-40)) 40)
  simp only [soft]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- At the edge it is one half, and as much below it outside as above it inside. -/
theorem soft_edge (d over : ℝ) : soft 0 over = 1 / 2 ∧ soft (-d) over + soft d over = 1 := by
  constructor
  · rw [soft, zero_div, max_eq_left (by norm_num), min_eq_left (by norm_num), exp_zero]; norm_num
  · have e : min (max (-d / over) (-40)) 40 = -min (max (d / over) (-40)) 40 := by
      rw [neg_div]
      rcases le_total (d / over) (-40) with h | h
      · rw [max_eq_right h, min_eq_left (show (-40 : ℝ) ≤ 40 by norm_num), max_eq_left (show -40 ≤ -(d / over) by linarith),
          min_eq_right (show 40 ≤ -(d / over) by linarith), neg_neg]
      · rw [max_eq_left h]
        rcases le_total (d / over) 40 with h' | h'
        · rw [min_eq_left h', max_eq_left (by linarith), min_eq_left (by linarith)]
        · rw [min_eq_right h', max_eq_right (by linarith), min_eq_left (by norm_num)]
    rw [soft, soft, e, exp_neg]
    have := exp_pos (min (max (d / over) (-40)) 40)
    field_simp; ring

/-! ### Looking -/

section look
variable {ι : Type*} [Fintype ι]

/-- `norm()`: the chance to be on the table. -/
noncomputable def there (dA : ℝ) (ψ : ι → ℂ) : ℝ := ∑ q, ‖ψ q‖ ^ 2 * dA

/-- `all` in `#weigh`: what is left of the whole chance once `ψ` has been multiplied by `f`. -/
noncomputable def rest (dA : ℝ) (f : ι → ℝ) (lost : ℝ) (ψ : ι → ℂ) : ℝ := ∑ q, ‖(f q : ℂ) * ψ q‖ ^ 2 * dA + lost

/-- `#weigh(f, lost)`: the new wave and the new `lost`. -/
noncomputable def weigh (dA : ℝ) (f : ι → ℝ) (lost : ℝ) (ψ : ι → ℂ) : (ι → ℂ) × ℝ :=
  (fun q => (f q : ℂ) * ψ q * ((1 / √(rest dA f lost ψ) : ℝ) : ℂ), lost / rest dA f lost ψ)

theorem weigh_density {dA : ℝ} {f : ι → ℝ} {lost : ℝ} {ψ : ι → ℂ} (h : 0 < rest dA f lost ψ) (q : ι) :
    ‖(weigh dA f lost ψ).1 q‖ ^ 2 = f q ^ 2 * ‖ψ q‖ ^ 2 / rest dA f lost ψ := by
  simp only [weigh]
  rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, div_pow, one_pow, sq_sqrt h.le]; ring

/-- **The books close after every look**: what is on the table and what has left are 1 together. -/
theorem weigh_whole {dA : ℝ} {f : ι → ℝ} {lost : ℝ} {ψ : ι → ℂ} (h : 0 < rest dA f lost ψ) : there dA (weigh dA f lost ψ).1 + (weigh dA f lost ψ).2 = 1 := by
  have e : there dA (weigh dA f lost ψ).1 = (∑ q, ‖(f q : ℂ) * ψ q‖ ^ 2 * dA) / rest dA f lost ψ := by
    rw [there, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [weigh_density h, norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs]; ring
  rw [e, weigh, ← add_div]; exact div_self h.ne'

/-- `chanceAt`: the chance of a yes, for a spot with the sensitivity `E`, between 0 and 1. -/
noncomputable def chance (dA : ℝ) (E : ι → ℝ) (ψ : ι → ℂ) : ℝ := ∑ q, E q * ‖ψ q‖ ^ 2 * dA

/-- **Yes**: what the new wave is divided by is the root of the chance of a yes. Nothing is lost then, because the particle has been seen. -/
theorem look_yes {dA : ℝ} {E : ι → ℝ} (h0 : ∀ q, 0 ≤ E q) (ψ : ι → ℂ) : rest dA (fun q => √(E q)) 0 ψ = chance dA E ψ := by
  rw [rest, add_zero, chance]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, sq_sqrt (h0 q)]

/-- **No**: here it is the root of the chance of a no, if the chances added up to 1 before. -/
theorem look_no {dA : ℝ} {E : ι → ℝ} (h1 : ∀ q, E q ≤ 1) {ψ : ι → ℂ} {lost : ℝ} (whole : there dA ψ + lost = 1) :
    rest dA (fun q => √(1 - E q)) lost ψ = 1 - chance dA E ψ := by
  have e : ∑ q, ‖((√(1 - E q) : ℝ) : ℂ) * ψ q‖ ^ 2 * dA = there dA ψ - chance dA E ψ := by
    rw [there, chance, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, sq_sqrt (sub_nonneg.2 (h1 q))]; ring
  rw [rest, e]; linarith

/-- **On average a look moves nothing**: the density after a yes and after a no, each with its chance, add up to the density before. -/
theorem look_mean {dA : ℝ} {E : ι → ℝ} (h0 : ∀ q, 0 ≤ E q) (h1 : ∀ q, E q ≤ 1) {ψ : ι → ℂ} {lost : ℝ} (whole : there dA ψ + lost = 1) (c0 : 0 < chance dA E ψ)
    (c1 : chance dA E ψ < 1) (q : ι) :
    chance dA E ψ * ‖(weigh dA (fun q => √(E q)) 0 ψ).1 q‖ ^ 2 + (1 - chance dA E ψ) * ‖(weigh dA (fun q => √(1 - E q)) lost ψ).1 q‖ ^ 2 = ‖ψ q‖ ^ 2 := by
  have y := look_yes h0 ψ (dA := dA)
  have n := look_no h1 whole
  have d : 0 < 1 - chance dA E ψ := sub_pos.2 c1
  rw [weigh_density (by rw [y]; exact c0), weigh_density (by rw [n]; exact d), y, n, sq_sqrt (h0 q), sq_sqrt (sub_nonneg.2 (h1 q)), mul_div_cancel₀ _ c0.ne',
      mul_div_cancel₀ _ d.ne']
  ring

/-- And the chance to have left stays what it was. -/
theorem look_lost {dA : ℝ} {E : ι → ℝ} (h1 : ∀ q, E q ≤ 1) {ψ : ι → ℂ} {lost : ℝ} (whole : there dA ψ + lost = 1) (c1 : chance dA E ψ < 1) :
    chance dA E ψ * (weigh dA (fun q => √(E q)) 0 ψ).2 + (1 - chance dA E ψ) * (weigh dA (fun q => √(1 - E q)) lost ψ).2 = lost := by
  have d : 1 - chance dA E ψ ≠ 0 := (sub_pos.2 c1).ne'
  simp only [weigh, look_no h1 whole, zero_div, mul_zero, zero_add]
  exact mul_div_cancel₀ _ d

/-- **A wave thrown in on top of `n` others** meets them with `√(n/norm)` before them, so that they weigh `n` together and it weighs 1. -/
theorem join_share {dA : ℝ} {ψ : ι → ℂ} (n : ℕ) (h : 0 < there dA ψ) : there dA (fun q => ((√(n / there dA ψ) : ℝ) : ℂ) * ψ q) = n := by
  have e : there dA (fun q => ((√(n / there dA ψ) : ℝ) : ℂ) * ψ q) = n / there dA ψ * there dA ψ := by
    conv_lhs => rw [there]
    rw [there, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [norm_mul, mul_pow, Complex.norm_real, norm_eq_abs, sq_abs, ← there, sq_sqrt (by positivity)]; ring
  rw [e, div_mul_cancel₀ _ h.ne']

end look

/-- The loop of `find`: the first cell at which the sum of the chances is above `u`, or none. -/
noncomputable def find : List ℝ → ℝ → Option ℕ
  | [], _ => none
  | w :: rest, u => if u < w then some 0 else (find rest (u - w)).map (· + 1)

/-- **It is the cell `j` for the numbers between the sum of the chances before it and the sum with it.** -/
theorem find_iff (w : List ℝ) (hw : ∀ x ∈ w, 0 ≤ x) (u : ℝ) (j : ℕ) (hu : 0 ≤ u) : find w u = some j ↔ j < w.length ∧ (w.take j).sum ≤ u ∧
    u < (w.take (j + 1)).sum := by
  induction w generalizing u j with
  | nil => simp [find]
  | cons x l ih =>
    have hl : ∀ z ∈ l, 0 ≤ z := fun z hz => hw z (List.mem_cons_of_mem _ hz)
    rw [find]
    split_ifs with h
    · cases j with
      | zero => simp [hu, h]
      | succ j =>
        have : 0 ≤ (l.take j).sum := List.sum_nonneg fun z hz => hl z (List.mem_of_mem_take hz)
        simp; intro _ _; linarith
    · cases j with
      | zero => simp; intro _; exact not_lt.1 h
      | succ j =>
        have := ih hl (u - x) j (by linarith)
        simp only [Option.map_eq_some_iff, Nat.add_right_cancel_iff, exists_eq_right, this, List.length_cons, Nat.add_lt_add_iff_right, List.take_succ_cons,
            List.sum_cons]
        refine and_congr_right fun _ => ?_
        constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **Each cell comes with its own chance**, as long as they are not more than 1 together. -/
theorem find_chance (w : List ℝ) (hw : ∀ x ∈ w, 0 ≤ x) (h1 : w.sum ≤ 1) (j : ℕ) (hj : j < w.length) :
    volume {u : ℝ | u ∈ Set.Ico 0 1 ∧ find w u = some j} = ENNReal.ofReal w[j] := by
  have lower : 0 ≤ (w.take j).sum := List.sum_nonneg fun z hz => hw z (List.mem_of_mem_take hz)
  have next : (w.take (j + 1)).sum = (w.take j).sum + w[j] := List.sum_take_succ w j hj
  have upper : (w.take (j + 1)).sum ≤ w.sum := by
    have h := congrArg List.sum (List.take_append_drop (j + 1) w)
    rw [List.sum_append] at h
    have : 0 ≤ (w.drop (j + 1)).sum := List.sum_nonneg fun z hz => hw z (List.mem_of_mem_drop hz)
    linarith
  have e : {u : ℝ | u ∈ Set.Ico 0 1 ∧ find w u = some j} = Set.Ico (w.take j).sum (w.take (j + 1)).sum := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    constructor
    · rintro ⟨⟨a, -⟩, c⟩; exact ((find_iff w hw u j a).1 c).2
    · rintro ⟨a, b⟩
      exact ⟨⟨lower.trans a, by linarith⟩, (find_iff w hw u j (lower.trans a)).2 ⟨hj, a, b⟩⟩
  rw [e, volume_Ico, next, add_sub_cancel_left]

/-- **It finds nothing** just for the numbers from the chance to be on the table upwards. So it says that the particle has left with the chance that it has. -/
theorem find_none (w : List ℝ) (u : ℝ) (hw : ∀ x ∈ w, 0 ≤ x) : find w u = none ↔ w.sum ≤ u ∨ w = [] := by
  induction w generalizing u with
  | nil => simp [find]
  | cons x l ih =>
    have hl : ∀ z ∈ l, 0 ≤ z := fun z hz => hw z (List.mem_cons_of_mem _ hz)
    have pos : 0 ≤ l.sum := List.sum_nonneg hl
    rw [find]
    split_ifs with h
    · simp; linarith
    · simp only [Option.map_eq_none_iff, ih _ hl, List.sum_cons, or_false]
      constructor
      · rintro (a | rfl)
        · linarith
        · simp; exact not_lt.1 h
      · intro a; left; linarith

/-! ### Steps and energy -/

/-- `count(t, dt)`. -/
noncomputable def count (t dt : ℝ) : ℤ := ⌊t / dt + 1e-6⌋

/-- **However a time was put together**, if it is `n` steps but for less than a millionth of one, it counts as `n`. -/
theorem count_frames {t dt : ℝ} (hd : 0 < dt) (n : ℤ) (h0 : -1e-6 * dt ≤ t - n * dt) (h1 : t - n * dt < (1 - 1e-6) * dt) : count t dt = n := by
  have e : t / dt = n + (t - n * dt) / dt := by field_simp; ring
  rw [count, Int.floor_eq_iff, e]
  constructor
  · have : -1e-6 ≤ (t - n * dt) / dt := by rw [le_div_iff₀ hd]; exact h0
    linarith
  · have : (t - n * dt) / dt < 1 - 1e-6 := by rw [div_lt_iff₀ hd]; exact h1
    linarith

/-- `second` in `energy`, along one axis. -/
noncomputable def second (dx : ℝ) (f : ℤ → ℂ) (i : ℤ) : ℂ := (16 * (f (i + 1) + f (i - 1)) - f (i + 2) - f (i - 2) - 30 * f i) / (12 * dx * dx)

/-- **What `energy` makes of a wave of the grid** `e^{iki dx}`: `-ψ''/2` is `ψ` times `4u(1 + u/3)/2dx²`, with `u = sin²(k dx/2)`. That is `k²/2` for long
waves, and never negative. -/
theorem second_wave (dx k : ℝ) (i : ℤ) : let u := sin (k * dx / 2) ^ 2;
    -second dx (fun j => Complex.exp (Complex.I * (k * (j * dx)))) i / 2 =
        ((4 * u * (1 + u / 3) / (2 * dx ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * (k * (i * dx))) := by
  intro u
  have two : cos (k * dx) = 1 - 2 * u := by
    have h := cos_sq_add_sin_sq (k * dx / 2)
    have h' := cos_two_mul (k * dx / 2)
    rw [show 2 * (k * dx / 2) = k * dx by ring] at h'
    simp only [u]; linarith
  have four : cos (2 * (k * dx)) = 2 * (1 - 2 * u) ^ 2 - 1 := by rw [cos_two_mul, two]
  set w := Complex.exp (Complex.I * (k * (i * dx))) with hw
  have shift : ∀ m : ℤ, Complex.exp (Complex.I * (k * (((i + m : ℤ) : ℂ) * dx))) = w * Complex.exp (((m : ℝ) * (k * dx) : ℝ) * Complex.I) := fun m => by
    rw [hw, ← Complex.exp_add]; congr 1; push_cast; ring
  have pairs : ∀ y : ℝ, Complex.exp (y * Complex.I) + Complex.exp ((-y : ℝ) * Complex.I) = ((2 * cos y : ℝ) : ℂ) := fun y => by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg,
        sin_neg]; push_cast; ring
  have p1 := pairs (k * dx)
  have p2 := pairs (2 * (k * dx))
  rw [two] at p1
  rw [four] at p2
  have s1 := shift 1
  have s2 := shift (-1)
  have s3 := shift 2
  have s4 := shift (-2)
  simp only [second]
  rw [show i - 1 = i + -1 by ring, show i - 2 = i + -2 by ring, s1, s2, s3, s4, ← hw]
  rw [show ((1 : ℤ) : ℝ) * (k * dx) = k * dx by push_cast; ring, show ((-1 : ℤ) : ℝ) * (k * dx) = -(k * dx) by push_cast; ring,
    show ((2 : ℤ) : ℝ) * (k * dx) = 2 * (k * dx) by push_cast; ring, show ((-2 : ℤ) : ℝ) * (k * dx) = -(2 * (k * dx)) by push_cast; ring]
  generalize Complex.exp (((k * dx : ℝ) : ℂ) * Complex.I) = e1 at *
  generalize Complex.exp (((-(k * dx) : ℝ) : ℂ) * Complex.I) = e2 at *
  generalize Complex.exp (((2 * (k * dx) : ℝ) : ℂ) * Complex.I) = e3 at *
  generalize Complex.exp (((-(2 * (k * dx)) : ℝ) : ℂ) * Complex.I) = e4 at *
  have top : 16 * (w * e1 + w * e2) - w * e3 - w * e4 - 30 * w = -(48 * u + 16 * u ^ 2) * w := by push_cast at p1 p2; linear_combination 16 * w * p1 - w * p2
  rw [top]
  rcases eq_or_ne dx 0 with rfl | hd
  · simp
  · have hd' : (dx : ℂ) ≠ 0 := by exact_mod_cast hd
    push_cast
    field_simp; ring

end QMKitChecks.TableLab
