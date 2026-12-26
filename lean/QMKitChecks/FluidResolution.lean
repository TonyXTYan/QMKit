import QMKitChecks.FluidLimit

/-!
# Choosing the spacing for a noisy curvature measurement

For the xx entry of the nine-pixel stencil, the mesh error bound grows as the
square of the horizontal spacing. The noise bound grows as its inverse square.
Both can be as large as their bounds at once. Two nonnegative fields can even
give the same nine readings with opposite true curvatures. This makes the
central difference minimax for that entry, among estimators using this patch
with no extra information about the field.

The fields are C⁴ on the central row, with fourth derivative bounded by
`M`. Errors at the pixels can be correlated and have absolute value at most
`η`. Everything here uses exact arithmetic. The class imposes no known value
or sign of the curvature at the centre and no equation of motion.

With positive bounds, the optimal spacing is the fourth root of `48η/M`.
On a finite grid of spacings differing by factors of two, `plan` bisects the
range to minimise the worst-case error. The search also applies to the full
Hessian under the derivative bounds of `SquarePatch`. The last two results
propagate an entry error through the response model.
-/

namespace QMKitChecks.FluidResolution

open FluidCurvature FluidCurvatureError FluidCore FluidResponse Set

/-- Worst-case absolute error of the xx entry at horizontal spacing `h`. -/
def bound {R : Type*} [Field R] (M η h : R) : R :=
  M * h^2 / 12 + 4 * η / h^2

variable {M η h k : ℝ} {f : ℝ → ℝ → ℝ} {u : Pixel → ℝ}

/-- The centre is at the origin. Nonnegativity is needed only to specify
the class for the lower bound. -/
structure Admissible (M η h k : ℝ) (f : ℝ → ℝ → ℝ) (u : Pixel → ℝ) : Prop where
  field : ∀ x ∈ Icc (-h) h, ∀ y ∈ Icc (-k) k, 0 ≤ f x y
  row : LineBound 4 (fun x => f x 0) h M
  noise : ∀ i, |sample h k f i - u i| ≤ η

/-- An estimator receives all nine readings. Its parameters, including
both spacings and the noise bound, may be chosen before the observation. -/
def Uniform (M η h k : ℝ) (estimate : (Pixel → ℝ) → ℝ) (r : ℝ) : Prop :=
  ∀ f u, Admissible M η h k f u → |(curvature f 0 0).xx - estimate u| ≤ r

/-- The upper bound requires only the central row's smoothness and the
error bound on the samples. -/
theorem stencil_error (ph : 0 < h) (pk : 0 < k)
    (smooth : LineBound 4 (fun x => f x 0) h M)
    (data : ∀ i, |sample h k f i - u i| ≤ η) :
    |(curvature f 0 0).xx - (stencil h k u).xx| ≤ bound M η h := by
  refine (abs_sub_le _ (stencil h k (sample h k f)).xx _).trans
    (add_le_add ?_ (noise ph pk data).1)
  simpa only [curvature, stencil, sample, shift] using second_error ph smooth

private noncomputable def level (M η h : ℝ) := η + M * h^4 / 24

/-- The quartic takes the values `-η, η, -η` on the sampled row. -/
private noncomputable def wave (M η h x : ℝ) :=
  M / 24 * x^4 - bound M η h / 2 * x^2 + η

private theorem bound_times (M η : ℝ) (ph : 0 < h) :
    bound M η h / 2 * h^2 = M / 24 * h^4 + 2 * η := by
  unfold bound
  field_simp
  ring

private theorem wave_bound (hm : 0 ≤ M) (he : 0 ≤ η) (ph : 0 < h)
    {x : ℝ} (hx : x ∈ Icc (-h) h) :
    |wave M η h x| ≤ level M η h := by
  have small : |x| ≤ h := abs_le.mpr hx
  have le2 : x^2 ≤ h^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) small 2
  have le4 : x^4 ≤ h^4 := by
    simpa only [show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using pow_le_pow_left₀ (sq_nonneg x) le2 2
  have b : 0 ≤ bound M η h := by unfold bound; positivity
  have budget := mul_le_mul_of_nonneg_left le2 (show 0 ≤ bound M η h / 2 by positivity)
  rw [bound_times M η ph] at budget
  unfold wave level
  rw [abs_le]
  constructor
  · linarith [show 0 ≤ M * x^4 by positivity]
  · linarith [mul_le_mul_of_nonneg_left le4 hm,
      show 0 ≤ bound M η h * x^2 by positivity]

private theorem wave_pixel (M : ℝ) (he : 0 ≤ η) (ph : 0 < h) (i : Fin 3) :
    |wave M η h (shift h i)| = η := by
  have side : wave M η h h = -η := by
    unfold wave
    rw [bound_times M η ph]
    ring
  have other : wave M η h (-h) = -η := by
    simpa [wave, show (-h)^4 = h^4 by ring] using side
  fin_cases i
  · change |wave M η h (-h)| = _
    rw [other, abs_neg, abs_of_nonneg he]
  · simp [shift, wave, abs_of_nonneg he]
  · change |wave M η h h| = _
    rw [side, abs_neg, abs_of_nonneg he]

private noncomputable def exampleField (M η h s x _y : ℝ) :=
  level M η h + s * wave M η h x

private theorem derivative (M η h s x : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t => exampleField M η h s t 0) x =
      (if n = 0 then level M η h else 0) + s *
        (M / 24 * ((Nat.descFactorial 4 n : ℝ) * x^(4-n)) -
         bound M η h / 2 * ((Nat.descFactorial 2 n : ℝ) * x^(2-n)) +
         if n = 0 then η else 0) := by
  unfold exampleField wave
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const,
    iteratedDeriv_const_mul _ (by fun_prop),
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const,
    iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow,
    iteratedDeriv_const_mul _ (by fun_prop), iteratedDeriv_pow]

private theorem witness (hm : 0 ≤ M) (he : 0 ≤ η) (ph : 0 < h)
    (k : ℝ) {s : ℝ} (hs : |s| = 1) :
    Admissible M η h k (exampleField M η h s) (fun _ => level M η h) ∧
    (curvature (exampleField M η h s) 0 0).xx = -s * bound M η h := by
  refine ⟨⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx y _
    have small : |s * wave M η h x| ≤ level M η h := by
      rw [abs_mul, hs, one_mul]
      exact wave_bound hm he ph hx
    unfold exampleField
    linarith [(abs_le.mp small).1]
  · intro x _
    unfold exampleField wave
    fun_prop
  · intro x _
    rw [derivative]
    norm_num [Nat.descFactorial, abs_mul, hs, abs_of_nonneg hm]
  · intro i
    simp only [sample, exampleField, add_sub_cancel_left, abs_mul, hs, one_mul,
      wave_pixel M he ph]
    exact le_rfl
  · simp only [curvature, derivative]
    norm_num [Nat.descFactorial]

/-- The same constant readings can hide opposite second derivatives.
The readings and both underlying fields are nonnegative on the patch. -/
theorem indistinguishable (hm : 0 ≤ M) (he : 0 ≤ η) (ph : 0 < h) (k : ℝ) :
    ∃ (c : ℝ) (f g : ℝ → ℝ → ℝ), 0 ≤ c ∧
      Admissible M η h k f (fun _ => c) ∧ Admissible M η h k g (fun _ => c) ∧
      (curvature f 0 0).xx = bound M η h ∧ (curvature g 0 0).xx = -bound M η h := by
  obtain ⟨hf, eqf⟩ := witness hm he ph k (s := -1) (by norm_num)
  obtain ⟨hg, eqg⟩ := witness hm he ph k (s := 1) (by norm_num)
  exact ⟨level M η h, _, _, by unfold level; positivity, hf, hg, by simpa using eqf,
    by simpa using eqg⟩

/-- Both mesh and noise contributions can have their largest size at once. -/
theorem sharp (hm : 0 ≤ M) (he : 0 ≤ η) (ph : 0 < h) (k : ℝ) :
    ∃ f u, Admissible M η h k f u ∧
      |(curvature f 0 0).xx - (stencil h k u).xx| = bound M η h := by
  obtain ⟨c, f, _, _, hf, _, eqf, _⟩ := indistinguishable hm he ph k
  refine ⟨f, _, hf, ?_⟩
  have z : c - 2*c + c = 0 := by ring
  simp [eqf, stencil, z, abs_of_nonneg (show 0 ≤ bound M η h by unfold bound; positivity)]

/-- At these spacings the stencil has a uniform bound and every other
deterministic estimator of the xx entry must allow at least that much. -/
theorem minimax (hm : 0 ≤ M) (he : 0 ≤ η) (ph : 0 < h) (pk : 0 < k) :
    Uniform M η h k (fun u => (stencil h k u).xx) (bound M η h) ∧
    ∀ est r, Uniform M η h k est r → bound M η h ≤ r := by
  refine ⟨fun _ _ hf => stencil_error ph pk hf.row hf.noise, ?_⟩
  intro est r safe
  obtain ⟨c, f, g, _, hf, hg, eqf, eqg⟩ := indistinguishable hm he ph k
  have pos := safe f _ hf
  have neg := safe g _ hg
  rw [eqf, abs_le] at pos
  rw [eqg, abs_le] at neg
  linarith

/-! ## Continuous choice of spacing -/

/-- Spacing balancing the two sources of error, for positive `M` and `η`. -/
noncomputable def pitch (M η : ℝ) := √(√(48 * η / M))

/-- The smallest uniform error at the balanced spacing. -/
noncomputable def minimum (M η : ℝ) := 2 * √(M * η / 3)

theorem pitch_pos (hm : 0 < M) (he : 0 < η) : 0 < pitch M η := by
  unfold pitch
  positivity

theorem pitch_fourth (hm : 0 < M) (he : 0 < η) : M * (pitch M η)^4 = 48 * η := by
  unfold pitch
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity)]
  field_simp

theorem balance (hm : 0 < M) (he : 0 < η) :
    M * (pitch M η)^2 / 12 = 4 * η / (pitch M η)^2 := by
  rw [eq_div_iff (sq_pos_of_pos (pitch_pos hm he)).ne']
  linarith [pitch_fourth hm he]

theorem at_pitch (hm : 0 < M) (he : 0 < η) :
    bound M η (pitch M η) = minimum M η := by
  have e : √(M * η / 3) = M * (pitch M η)^2 / 12 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    linarith [congrArg (fun x => M * x) (pitch_fourth hm he)]
  rw [bound, ← balance hm he, minimum, e]
  ring

/-- The cost of a spacing mismatch is an exact square. -/
theorem penalty (hm : 0 < M) (he : 0 < η) (ph : 0 < h) :
    bound M η h - minimum M η = M * (h^2 - (pitch M η)^2)^2 / (12 * h^2) := by
  rw [← at_pitch hm he, bound, bound, ← balance hm he]
  field_simp
  linarith [pitch_fourth hm he]

theorem best_possible (hm : 0 < M) (he : 0 < η) (ph : 0 < h) :
    minimum M η ≤ bound M η h := by
  rw [← sub_nonneg, penalty hm he ph]
  positivity

/-- For positive bounds the minimising spacing is unique. -/
theorem optimal_iff (hm : 0 < M) (he : 0 < η) (ph : 0 < h) :
    bound M η h = minimum M η ↔ h = pitch M η := by
  rw [← sub_eq_zero, penalty hm he ph, div_eq_zero_iff, mul_eq_zero]
  simp [hm.ne', ph.ne', sub_eq_zero, sq_eq_sq₀ ph.le (pitch_pos hm he).le]

/-- Given the vertical pitch, does any horizontal spacing and any estimator
on the resulting patch guarantee the prescribed absolute error? -/
theorem attainable_iff (hm : 0 < M) (he : 0 < η) (pk : 0 < k) (r : ℝ) :
    (∃ h est, 0 < h ∧ Uniform M η h k est r) ↔ minimum M η ≤ r := by
  constructor
  · rintro ⟨h, est, ph, safe⟩
    exact (best_possible hm he ph).trans ((minimax hm.le he.le ph pk).2 est r safe)
  · intro target
    have ph := pitch_pos hm he
    refine ⟨pitch M η, fun u => (stencil (pitch M η) k u).xx, ph, fun f u hf => ?_⟩
    exact ((minimax hm.le he.le ph pk).1 f u hf).trans ((at_pitch hm he).le.trans target)

/-- With one source of error absent and the other positive, every spacing
can be improved. With both absent the stencil is exact at all spacings. -/
theorem boundary (ph : 0 < h) :
    (∀ M : ℝ, 0 < M → bound M 0 (h/2) < bound M 0 h) ∧
    (∀ η : ℝ, 0 < η → bound 0 η (2*h) < bound 0 η h) ∧
    bound 0 0 h = 0 := by
  simp only [bound, mul_zero, zero_div, add_zero, zero_mul, zero_add, and_true]
  constructor
  · intro M hm
    linarith [show 0 < M * h^2 by positivity]
  · intro η he
    field_simp
    norm_num

/-! ## Two neighbouring levels -/

/-- Choose between neighbouring grid spacings using one comparison, without
square roots or divisions. A tie chooses the smaller spacing. -/
def choose {R : Type*} [Field R] [LinearOrder R] (M η h : R) : R :=
  if 12 * η ≤ M * h^4 then h else 2*h

private theorem next_iff (M η : ℝ) (ph : 0 < h) :
    bound M η h ≤ bound M η (2*h) ↔ 12*η ≤ M*h^4 := by
  have e : bound M η h - bound M η (2*h) = (12*η - M*h^4)/(4*h^2) := by
    unfold bound
    field_simp
    ring
  rw [← sub_nonpos, e, div_le_iff₀ (by positivity), zero_mul, sub_nonpos]

theorem choose_spec (M η : ℝ) (ph : 0 < h) :
    bound M η (choose M η h) = min (bound M η h) (bound M η (2*h)) := by
  unfold choose
  split
  · exact (min_eq_left ((next_iff M η ph).mpr ‹_›)).symm
  · exact (min_eq_right (lt_of_not_ge (mt (next_iff M η ph).mp ‹_›)).le).symm

private theorem ratio (hm : 0 < M) (he : 0 < η) (ph : 0 < h)
    (lo : (pitch M η)^2 ≤ 2*h^2) (hi : h^2 ≤ 2*(pitch M η)^2) :
    bound M η h ≤ 5/4 * minimum M η := by
  have gap : bound M η h - 5/4 * minimum M η =
      M * ((pitch M η)^2 - 2*h^2) * (2*(pitch M η)^2 - h^2) / (24*h^2) := by
    rw [← at_pitch hm he, bound, bound, ← balance hm he]
    field_simp
    linarith [pitch_fourth hm he]
  rw [← sub_nonpos, gap]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr lo))
      (sub_nonneg.mpr hi)) (by positivity)

/-- On a grid whose spacings double, bracketing the optimum loses at most
a quarter of the optimum error budget. -/
theorem dyadic (hm : 0 < M) (he : 0 < η) (ph : 0 < h)
    (lo : h ≤ pitch M η) (hi : pitch M η ≤ 2*h) :
    0 < choose M η h ∧ bound M η (choose M η h) ≤ 5/4 * minimum M η := by
  have hp := pitch_pos hm he
  rw [choose_spec M η ph]
  refine ⟨by unfold choose; split <;> positivity, ?_⟩
  rcases le_total ((pitch M η)^2) (2*h^2) with lower | upper
  · exact min_le_of_left_le (ratio hm he ph lower
      (by linarith [pow_le_pow_left₀ ph.le lo 2, sq_nonneg (pitch M η)]))
  · apply min_le_of_right_le
    exact ratio hm he (by positivity)
      (by linarith [pow_le_pow_left₀ hp.le hi 2, sq_nonneg h])
      (by linarith)

/-- The factor of 5/4 occurs when the two choices have identical error. -/
theorem dyadic_tie (hm : 0 < M) (he : 0 < η) (ph : 0 < h) (tie : M*h^4 = 12*η) :
    bound M η (choose M η h) = 5/4 * minimum M η := by
  have root : √(M * η / 3) = M*h^2/6 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    linarith [congrArg (fun x => M * x) tie]
  rw [choose, ite_eq_left tie.ge, bound, minimum, root]
  field_simp
  linarith

/-! ## Bisection over a finite range -/

/-- Bisect the closed range of levels. A test at `j` compares the cost of
`j` with that of `j+1`. The count includes only these comparisons. -/
private def bisect (p : ℕ → Bool) (lo hi : ℕ) : ℕ → ℕ × ℕ
  | 0 => (lo, 0)
  | n+1 =>
    if lo < hi then
      let m := (lo+hi)/2
      let q := if p m then bisect p lo m n else bisect p (m+1) hi n
      (q.1, q.2 + 1)
    else (lo, 0)

private theorem bisect_spec (p : ℕ → Bool) (lo hi n : ℕ) (ordered : lo ≤ hi)
    (width : hi + 1 ≤ lo + 2^n) :
    let q := bisect p lo hi n
    lo ≤ q.1 ∧ q.1 ≤ hi ∧ q.2 ≤ n ∧
      (lo < q.1 → p (q.1-1) = false) ∧ (q.1 < hi → p q.1 = true) := by
  induction n generalizing lo hi with
  | zero =>
    rw [pow_zero] at width
    simp only [bisect]
    omega
  | succ n ih =>
    rw [pow_succ] at width
    by_cases move : lo < hi
    · simp only [bisect, ite_eq_left move]
      split
      · rename_i hit
        obtain ⟨a, b, c, lower, upper⟩ := ih lo ((lo+hi)/2) (by omega) (by omega)
        refine ⟨a, by omega, by omega, lower, fun _ => ?_⟩
        rcases b.eq_or_lt with eq | lt
        · rw [eq]
          exact hit
        · exact upper lt
      · rename_i miss
        obtain ⟨a, b, c, lower, upper⟩ := ih ((lo+hi)/2+1) hi (by omega) (by omega)
        refine ⟨by omega, b, by omega, fun _ => ?_, upper⟩
        rcases a.eq_or_lt with eq | lt
        · rw [← eq, Nat.add_sub_cancel]
          exact Bool.not_eq_true _ |>.mp miss
        · exact lower lt
    · simp only [bisect, ite_eq_right move]
      omega

private theorem all_left (p : ℕ → Bool) (yes : ∀ i, p i = true)
    (lo hi n : ℕ) (width : hi + 1 ≤ lo + 2^n) :
    hi + 1 ≤ lo + 2^(bisect p lo hi n).2 := by
  induction n generalizing lo hi with
  | zero => exact width
  | succ n ih =>
    rw [pow_succ] at width
    by_cases move : lo < hi
    · simp only [bisect, ite_eq_left move, yes, ↓reduceIte, pow_succ]
      have := ih lo ((lo+hi)/2) (by omega)
      omega
    · simp only [bisect, ite_eq_right move, pow_zero]
      omega

/-- Starting at the finest available pitch `h`, allow at most `d` doublings.
The result gives the selected level and the number of threshold comparisons.
No samples are taken during the search. -/
def plan {R : Type*} [Field R] [LinearOrder R] (M η h : R) (d : ℕ) : ℕ × ℕ :=
  bisect (fun j => decide (12 * η ≤ M * (2^j*h)^4)) 0 d (Nat.clog 2 (d+1))

/-- The worst-case number of threshold comparisons is logarithmic in
the number of available spacings. Arithmetic bit costs are separate. -/
theorem comparisons {R : Type*} [Field R] [LinearOrder R] (M η h : R) (d : ℕ) :
    let p := plan M η h d
    p.1 ≤ d ∧ p.2 ≤ Nat.clog 2 (d+1) := by
  have s := bisect_spec (fun j => decide (12 * η ≤ M * (2^j*h)^4)) 0 d
    (Nat.clog 2 (d+1)) (Nat.zero_le _) (by rw [zero_add]; exact Nat.le_pow_clog (by decide) _)
  exact ⟨s.2.1, s.2.2.1⟩

/-- The comparison bound is attained even with exact data. -/
theorem comparisons_sharp (hm : 0 ≤ M) (h : ℝ) (d : ℕ) :
    (plan M 0 h d).2 = Nat.clog 2 (d+1) := by
  refine le_antisymm (comparisons _ _ _ _).2 (Nat.clog_le_of_le_pow ?_)
  have slow := all_left (fun j => decide (12 * 0 ≤ M * (2^j*h)^4))
    (by intro i; rw [decide_eq_true_eq, mul_zero]; positivity) 0 d
    (Nat.clog 2 (d+1)) (by rw [zero_add]; exact Nat.le_pow_clog (by decide) _)
  rwa [zero_add] at slow

/-- Physical spacing chosen by the finite search. -/
def selected {R : Type*} [Field R] [LinearOrder R] (M η h : R) (d : ℕ) : R :=
  2^(plan M η h d).1 * h

/-- The exact rational search makes the same decisions as the real model,
including equality in the threshold comparison. -/
theorem plan_rat (M η h : ℚ) (d : ℕ) :
    plan M η h d = plan (M : ℝ) η h d := by
  unfold plan
  congr 1
  funext i
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  norm_cast

/-- Casting the computed rational cost gives the real model's cost. -/
theorem selected_rat (M η h : ℚ) (d : ℕ) :
    (bound M η (selected M η h d) : ℚ) = bound (M : ℝ) η (selected (M : ℝ) η h d) := by
  unfold selected bound
  rw [plan_rat]
  push_cast
  rfl

theorem selected_pos (M η : ℝ) (ph : 0 < h) (d : ℕ) : 0 < selected M η h d := by
  unfold selected
  positivity

/-- Costs decrease strictly up to the selected level and never decrease
after it. This also fixes the choice of the finer spacing at a tie. -/
theorem split_cost (hm : 0 ≤ M) (η : ℝ) (ph : 0 < h) (d : ℕ) :
    let i := (plan M η h d).1
    let cost := fun j : ℕ => bound M η (2^j*h)
    StrictAntiOn cost (Icc 0 i) ∧ MonotoneOn cost (Icc i d) := by
  have s := bisect_spec (fun j => decide (12 * η ≤ M * (2^j*h)^4)) 0 d
    (Nat.clog 2 (d+1)) (Nat.zero_le _) (by rw [zero_add]; exact Nat.le_pow_clog (by decide) _)
  let i := (plan M η h d).1
  let cost := fun j : ℕ => bound M η (2^j*h)
  have mono : Monotone (fun j : ℕ => M * (2^j*h)^4) := by
    intro j k le
    dsimp
    gcongr
    norm_num
  have step (j : ℕ) : cost j ≤ cost (j+1) ↔ 12*η ≤ M*(2^j*h)^4 := by
    unfold cost
    rw [pow_succ', mul_assoc]
    exact next_iff M η (by positivity)
  change StrictAntiOn cost (Icc 0 i) ∧ MonotoneOn cost (Icc i d)
  constructor
  · apply strictAntiOn_of_succ_lt ordConnected_Icc
    intro j _ _ hj
    rw [Order.succ_eq_add_one] at hj ⊢
    have lt : j+1 ≤ i := hj.2
    have last : ¬12*η ≤ M*(2^(i-1)*h)^4 :=
      of_decide_eq_false (s.2.2.2.1 (show 0 < i by omega))
    exact lt_of_not_ge fun better => last (((step j).mp better).trans
      (mono (show j ≤ i-1 by omega)))
  · apply monotoneOn_of_le_succ ordConnected_Icc
    intro j _ hj hk
    rw [Order.succ_eq_add_one] at hk ⊢
    have lt : j+1 ≤ d := hk.2
    have first : 12*η ≤ M*(2^i*h)^4 :=
      of_decide_eq_true (s.2.2.2.2 (show i < d by have := hj.1; omega))
    exact (step j).mpr (first.trans (mono hj.1))

/-- Exact optimum over all levels, even when the unrestricted optimum
lies outside the available range. Both derivative and noise bounds may
include zero. -/
theorem finite_optimum (hm : 0 ≤ M) (η : ℝ) (ph : 0 < h) (d : ℕ) :
    ∀ j ≤ d, bound M η (selected M η h d) ≤ bound M η (2^j*h) := by
  intro j hj
  obtain ⟨left, right⟩ := split_cost hm η ph d
  rcases lt_or_ge j (plan M η h d).1 with lt | ge
  · exact (left ⟨Nat.zero_le _, lt.le⟩ ⟨Nat.zero_le _, le_rfl⟩ lt).le
  · exact right ⟨le_rfl, (comparisons _ _ _ _).1⟩ ⟨ge, hj⟩ ge

/-- An exact budget test for an arbitrary target error `r` and a fixed
vertical spacing. The competing estimator may be any function of the
nine readings at a single admissible horizontal spacing. -/
theorem finite_attainable_iff (hm : 0 ≤ M) (he : 0 ≤ η) (ph : 0 < h) (pk : 0 < k)
    (d : ℕ) (r : ℝ) :
    (∃ j ≤ d, ∃ est, Uniform M η (2^j*h) k est r) ↔
    bound M η (selected M η h d) ≤ r := by
  constructor
  · rintro ⟨j, hj, est, safe⟩
    exact (finite_optimum hm η ph d j hj).trans
      ((minimax hm he (by positivity) pk).2 est r safe)
  · intro target
    refine ⟨_, (comparisons M η h d).1, fun u => (stencil (selected M η h d) k u).xx,
      fun f u hf => ?_⟩
    exact ((minimax hm he (selected_pos M η ph d) pk).1 f u hf).trans target

/-- A finite range that includes the optimum incurs at most the
sharp dyadic rounding loss. -/
theorem finite_ratio (hm : 0 < M) (he : 0 < η) (ph : 0 < h) (d : ℕ)
    (lo : h ≤ pitch M η) (hi : pitch M η ≤ 2^d*h) :
    bound M η (selected M η h d) ≤ 5/4 * minimum M η := by
  obtain ⟨j, lower, upper⟩ := exists_nat_pow_near
    ((one_le_div ph).mpr lo) (show (1 : ℝ) < 2 by norm_num)
  have optimal := finite_optimum hm.le η ph d
  by_cases full : d ≤ j
  · have lower' : 2^d*h ≤ pitch M η :=
      (le_div_iff₀ ph).mp ((pow_le_pow_right₀ (by norm_num) full).trans lower)
    refine (optimal d le_rfl).trans ?_
    rw [le_antisymm lower' hi, at_pitch hm he]
    have hr : 0 ≤ minimum M η := by unfold minimum; positivity
    linarith
  · have next := Nat.succ_le_of_lt (lt_of_not_ge full)
    have upper' : pitch M η ≤ 2*(2^j*h) := by
      rw [← mul_assoc, ← pow_succ']
      exact ((div_lt_iff₀ ph).mp upper).le
    have loss := (dyadic hm he (by positivity) ((le_div_iff₀ ph).mp lower) upper').2
    rw [choose_spec M η (by positivity)] at loss
    refine le_trans (le_min (optimal j (Nat.le_of_succ_le next)) ?_) loss
    rw [← mul_assoc, ← pow_succ']
    exact optimal _ next

/-! ## Square patches and the response model -/

section Square

variable {A B C D shiftError : ℝ} {t : Hessian ℝ}

/-- On a square grid a single fourth derivative budget can cover all
three entries. The mixed difference requires twice the sum of its two
derivative bounds. This gives an upper bound for the whole Hessian. -/
theorem square_allowance (ph : 0 < h) (he : 0 ≤ η)
    (xx : A ≤ M) (xy : 2 * (B+C) ≤ M) (yy : D ≤ M) (shiftError : ℝ) :
    allowance h h η shiftError (mesh h h A B C D) ≤ shiftError + bound M η h := by
  unfold allowance mesh bound
  apply add_le_add_right
  refine max_le ?_ (max_le ?_ ?_)
  · dsimp
    gcongr
  · dsimp
    rw [← sq]
    have noise : η / h^2 ≤ 4 * η / h^2 := by gcongr; linarith
    exact add_le_add (by linarith [mul_le_mul_of_nonneg_right xy (sq_nonneg h)]) noise
  · dsimp
    gcongr

/-- For the full Hessian use a square of nine readings. Each pure fourth
derivative bound may be as large as `M`, the sum of the two mixed bounds
as large as `M/2`. -/
structure SquarePatch (M η h : ℝ) (f : ℝ → ℝ → ℝ) (u : Pixel → ℝ)
    : Prop extends Admissible M η h h f u where
  column : LineBound 4 (f 0) h M
  mixed : ∃ B C, 2 * (B+C) ≤ M ∧ CornerBound f h h B C

/-- The estimator must meet the same tolerance on all three entries. -/
def SquareUniform (M η h : ℝ) (est : (Pixel → ℝ) → Hessian ℝ) (r : ℝ) : Prop :=
  ∀ f u, SquarePatch M η h f u → Within (est u) (curvature f 0 0) r

private theorem constant_line (c r : ℝ) (hm : 0 ≤ M) {n : ℕ} (hn : n ≠ 0) :
    LineBound n (fun _ => c) r M :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ => by simpa [iteratedDeriv_const, hn] using hm⟩

private theorem square_witness (hm : 0 ≤ M) (he : 0 ≤ η) (ph : 0 < h)
    {s : ℝ} (hs : |s| = 1) :
    SquarePatch M η h (exampleField M η h s) (fun _ => level M η h) := by
  refine ⟨(witness hm he ph h hs).1, constant_line _ _ hm (by decide), 0, 0,
    by simpa using hm, ?_⟩
  constructor
  · intros
    unfold exampleField wave
    fun_prop
  · exact fun x _ => constant_line (n := 1)
      (iteratedDeriv 3 (fun u => exampleField M η h s u 0) x) h le_rfl (by decide)
  · exact constant_line (n := 3)
      (deriv (fun u => exampleField M η h s u 0) 0) h le_rfl (by decide)

/-- Under the square-patch derivative bounds the same minimax result
holds simultaneously for all three entries, in maximum absolute error. -/
theorem square_minimax (hm : 0 ≤ M) (he : 0 ≤ η) (ph : 0 < h) :
    SquareUniform M η h (stencil h h) (bound M η h) ∧
    ∀ est r, SquareUniform M η h est r → bound M η h ≤ r := by
  constructor
  · intro f u hf
    obtain ⟨B, C, xy, corners⟩ := hf.mixed
    have off : Within (curvature f 0 0) (curvature f 0 0) 0 := by simp [Within]
    have err := within_patch ph ph hf.noise (consistent ph ph hf.row corners hf.column) off
    have up := square_allowance ph he le_rfl xy le_rfl 0
    rw [zero_add] at up
    exact ⟨err.1.trans up, err.2.1.trans up, err.2.2.trans up⟩
  · intro est r safe
    have pos := (safe _ _ (square_witness hm he ph (s := -1) (by norm_num))).1
    have neg := (safe _ _ (square_witness hm he ph (s := 1) (by norm_num))).1
    rw [(witness hm he ph h (s := -1) (by norm_num)).2, abs_le] at pos
    rw [(witness hm he ph h (s := 1) (by norm_num)).2, abs_le] at neg
    linarith

/-- The search for horizontal resolution also selects an optimal square
for the whole Hessian under the stated common derivative budget. -/
theorem square_attainable_iff (hm : 0 ≤ M) (he : 0 ≤ η) (ph : 0 < h)
    (d : ℕ) (r : ℝ) :
    (∃ j ≤ d, ∃ est, SquareUniform M η (2^j*h) est r) ↔
    bound M η (selected M η h d) ≤ r := by
  constructor
  · rintro ⟨j, hj, est, safe⟩
    exact (finite_optimum hm η ph d j hj).trans
      ((square_minimax hm he (by positivity)).2 est r safe)
  · intro target
    let k := selected M η h d
    refine ⟨_, (comparisons M η h d).1, stencil k k, fun f u hf => ?_⟩
    have w := (square_minimax hm he (selected_pos M η ph d)).1 f u hf
    exact ⟨w.1.trans target, w.2.1.trans target, w.2.2.trans target⟩

/-- The error certificate for the selected patch separates the effect
of a misplaced centre from the achievable mesh and noise budget. -/
theorem selected_patch (hm : 0 < M) (he : 0 < η) (ph : 0 < h) (d : ℕ)
    (lo : h ≤ pitch M η) (hi : pitch M η ≤ 2^d*h)
    (xx : A ≤ M) (xy : 2 * (B+C) ≤ M) (yy : D ≤ M)
    (row : LineBound 4 (fun x => f x 0) (selected M η h d) A)
    (corners : CornerBound f (selected M η h d) (selected M η h d) B C)
    (column : LineBound 4 (f 0) (selected M η h d) D)
    (data : ∀ i, |sample (selected M η h d) (selected M η h d) f i - u i| ≤ η)
    (off : Within (curvature f 0 0) t shiftError) :
    Within (stencil (selected M η h d) (selected M η h d) u) t
      (shiftError + 5/4 * minimum M η) := by
  have ps := selected_pos M η ph d
  have err := within_patch ps ps data (consistent ps ps row corners column) off
  have goal := (square_allowance ps he.le xx xy yy shiftError).trans
    (add_le_add_right (finite_ratio hm he ph d lo hi) _)
  exact ⟨err.1.trans goal, err.2.1.trans goal, err.2.2.trans goal⟩

/-- Amplification factor when every measured entry is bounded by `P`
and the conservative determinant bound is at least `ℓ > 0`. -/
noncomputable def gain (P ℓ b : ℝ) := |b| * (1 / √ℓ + 3 * P^2 / (ℓ * √ℓ))

/-- An entrywise certificate such as `selected_patch` gives a finite response
error and a tolerance at which the guard accepts. All conditioning checks
use the measured Hessian `H`. The conclusion compares the response model at
two Hessians. Identifying the true response with a velocity requires a
separate physical argument. -/
theorem response_rate {H : Hessian ℝ} {e s P ℓ : ℝ}
    (w : Within H t e) (hs : |s| = 1)
    (xx : |H.xx| ≤ P) (xy : |H.xy| ≤ P) (yy : |H.yy| ≤ P)
    (pos : e < H.xx) (pd : 0 < ℓ) (margin : ℓ ≤ lower H e) (b : ℝ) :
    let r := gain P ℓ b * e
    estimateResponse H s e b r = some (response H s b) ∧
      |(response t s b).1 - (response H s b).1| ≤ r ∧
      |(response t s b).2 - (response H s b).2| ≤ r := by
  have he := (abs_nonneg _).trans w.1
  have ep := pos.le.trans ((le_abs_self H.xx).trans xx)
  have hp := he.trans ep
  have slack : budget H e ≤ 6 * P * e := by
    unfold budget
    have size : |H.xx| + |H.yy| + 2 * |H.xy| ≤ 4*P := by linarith
    linarith [mul_le_mul_of_nonneg_right size he, mul_le_mul_of_nonneg_right ep he]
  have fits (q : ℝ) (hq : |q| ≤ P) :
      radius q e (budget H e) (lower H e) b ≤ gain P ℓ b * e := by
    calc
      _ ≤ |b| * (e / √ℓ + P * (6 * P * e) / (2 * ℓ * √ℓ)) := by
        unfold radius
        have hE := budget_nonneg H he
        have hl := pd.trans_le margin
        gcongr
      _ = _ := by
        unfold gain
        have hsqrt := Real.sqrt_pos.mpr pd
        field_simp
        ring
  have ok : accept H e b (gain P ℓ b * e) := accept_iff.mpr
    ⟨he, by unfold gain; positivity, pos, pd.trans_le margin,
      fits _ (by rwa [abs_neg]), fits _ xx⟩
  have returned : estimateResponse H s e b (gain P ℓ b * e) = some (response H s b) := by
    simp [estimateResponse, ok]
  exact ⟨returned, (enclosure w hs returned).2.2⟩

open Filter Topology

/-- Using the certificate supplied by `selected_patch`, refining the
available range to keep bracketing the optimum gives convergence and
eventual acceptance of the response at any fixed positive tolerance.
Only the sample and centring errors need to go to zero here. -/
theorem response_limit {η err : ℕ → ℝ} {H : ℕ → Hessian ℝ}
    (he : Tendsto η atTop (𝓝 0)) (off : Tendsto err atTop (𝓝 0))
    (within : ∀ n, Within (H n) t (err n + 5/4 * minimum M (η n)))
    (pos : 0 < t.xx) (pd : 0 < det t) (s b : ℝ) {tol : ℝ} (htol : 0 < tol) :
    let E := fun n => err n + 5/4 * minimum M (η n)
    Tendsto (fun n => response (H n) s b) atTop (𝓝 (response t s b)) ∧
      ∀ᶠ n in atTop, estimateResponse (H n) s (E n) b tol = some (response (H n) s b) := by
  apply FluidLimit.response_limit within _ pos pd s b htol
  simpa [minimum] using
    off.add (((((he.const_mul M).div_const 3).sqrt).const_mul 2).const_mul (5/4))

end Square

end QMKitChecks.FluidResolution
