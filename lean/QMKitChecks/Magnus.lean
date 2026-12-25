/-
`levels.evolve`: the exponent of a step, the step itself, and the loop that chooses how long it is.
-/
import QMKitChecks.MagnusError
import QMKitChecks.Strang
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A few levels whose matrix changes

* `exponent_hermitian`, `go_unitary` : the exponent is Hermitian, so every step is unitary, however long it is.
* `exponent_still`, `exponent_commute`, `gauss` : an `H` that stands still is taken exactly, and one that commutes with itself and is a polynomial up to `t⁵` too.
* `exponent_back`, `go_back` : a step back undoes a step forth.
* `step_order` : a step is off by the seventh power of its length, by the fifth with the rougher scheme, and so much do the two differ.
* `go_apart` : the two steps differ by no more than their exponents.
* `turn_now`, `turns_end` : the steps that are taken fill the time asked for, and the loop ends.

`Series.turnLevels_error` has the exponential of the exponent as the code sums it, and `Lines.lean` has `follow`.
-/

namespace QMKitChecks.Magnus

open NormedSpace

section Exponent
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] [StarRing 𝔸] [StarModule ℂ 𝔸]

/-- `_swap(a, b) = -i(ab - (ab)†)`. -/
noncomputable def swap (a b : 𝔸) : 𝔸 := (-Complex.I) • (a * b - star (a * b))

/-- `fine` and `rough` of `_exponent`, from its `a`, `b` and `c`. -/
noncomputable def fine (a b c : 𝔸) : 𝔸 :=
  a + (1 / 12 : ℝ) • c + (1 / 240 : ℝ) • swap ((-20 : ℝ) • a - c + swap a b) (b - (1 / 60 : ℝ) • swap a ((2 : ℝ) • c + swap a b))
@[inherit_doc fine] noncomputable def rough (a b c : 𝔸) : 𝔸 := a + (1 / 12 : ℝ) • c - (1 / 12 : ℝ) • swap a b

/-- `a`, `b` and `c` of `_exponent`, from `H/ħ` at the three places. -/
noncomputable def ca (d : ℝ) (middle : 𝔸) : 𝔸 := d • middle
@[inherit_doc ca] noncomputable def cb (d : ℝ) (first last : 𝔸) : 𝔸 := (√15 * d / 3) • (last - first)
@[inherit_doc ca] noncomputable def cc (d : ℝ) (first middle last : 𝔸) : 𝔸 := (10 * d / 3) • (last - (2 : ℝ) • middle + first)

/-- `_exponent`: the pair `(fine, rough)` for `H/ħ` at the first, the middle and the last place of a step of `d`. -/
noncomputable def exponent (first middle last : 𝔸) (d : ℝ) : 𝔸 × 𝔸 :=
  (fine (ca d middle) (cb d first last) (cc d first middle last), rough (ca d middle) (cb d first last) (cc d first middle last))

lemma star_real (r : ℝ) (x : 𝔸) : star (r • x) = r • star x := by
  rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]

/-- A `_swap` is Hermitian, whatever goes in. -/
lemma star_swap (a b : 𝔸) : star (swap a b) = swap a b := by
  rw [swap, star_smul, star_sub, star_star, ← neg_sub (a * b), smul_neg, ← neg_smul]; simp

omit [StarModule ℂ 𝔸] in
/-- For Hermitian matrices it is `-i[a, b]`. -/
lemma swap_eq {a b : 𝔸} (ha : star a = a) (hb : star b = b) : swap a b = (-Complex.I) • br a b := by rw [swap, star_mul, ha, hb, br]

/-- **Both exponents are Hermitian** if `H` is, for a step of any length. -/
theorem exponent_hermitian {first middle last : 𝔸} (h1 : star first = first) (h2 : star middle = middle) (h3 : star last = last) (d : ℝ) :
    star (exponent first middle last d).1 = (exponent first middle last d).1 ∧ star (exponent first middle last d).2 = (exponent first middle last d).2 := by
  have ha : star (ca d middle) = ca d middle := by rw [ca, star_real, h2]
  have hc : star (cc d first middle last) = cc d first middle last := by
    rw [cc, star_real, star_add, star_sub, star_real, h1, h2, h3]
  constructor
  · simp only [exponent, fine, star_add, star_real, star_swap, ha, hc]
  · simp only [exponent, rough, star_add, star_sub, star_real, star_swap, ha, hc]

omit [StarModule ℂ 𝔸] in
/-- **An `H` that stands still is taken exactly**: both exponents are `dH/ħ`. -/
theorem exponent_still (h : 𝔸) (d : ℝ) : exponent h h h d = (d • h, d • h) := by
  have hb : cb d h h = 0 := by rw [cb, sub_self, smul_zero]
  have hc : cc d h h h = 0 := by rw [cc]; module
  have s0 : ∀ x : 𝔸, swap x 0 = 0 := fun x => by simp [swap]
  simp only [exponent, fine, rough, hb, hc, s0, smul_zero, add_zero, sub_zero, ca]

/-- **An `H` that always commutes with itself**: then the exponent is `d(5 H₁ + 8 H₂ + 5 H₃)/18ħ`, Gauss's rule for `∫H dt/ħ`. -/
theorem exponent_commute {first middle last : 𝔸} (h1 : star first = first) (h2 : star middle = middle) (h3 : star last = last) (c12 : Commute first middle)
    (c13 : Commute first last) (c23 : Commute middle last) (d : ℝ) :
    (exponent first middle last d).1 = (d / 18) • ((5 : ℝ) • first + (8 : ℝ) • middle + (5 : ℝ) • last)
      ∧ (exponent first middle last d).2 = (d / 18) • ((5 : ℝ) • first + (8 : ℝ) • middle + (5 : ℝ) • last) := by
  have ha : star (ca d middle) = ca d middle := by rw [ca, star_real, h2]
  have hb : star (cb d first last) = cb d first last := by rw [cb, star_real, star_sub, h1, h3]
  have hc : star (cc d first middle last) = cc d first middle last := by rw [cc, star_real, star_add, star_sub, star_real, h1, h2, h3]
  have zero : ∀ {x y : 𝔸}, star x = x → star y = y → Commute x y → swap x y = 0 := fun hx hy hxy => by
    rw [swap_eq hx hy, br, hxy.eq, sub_self, smul_zero]
  have cab : Commute (ca d middle) (cb d first last) := ((c23.sub_right c12.symm).smul_right _).smul_left _
  have mc : Commute middle (last - (2 : ℝ) • middle + first) := (c23.sub_right ((Commute.refl middle).smul_right _)).add_right c12.symm
  have cac : Commute (ca d middle) (cc d first middle last) := (mc.smul_right _).smul_left _
  have cbc : Commute (cb d first last) (cc d first middle last) := by
    have h4 : Commute last (last - (2 : ℝ) • middle + first) := ((Commute.refl last).sub_right (c23.symm.smul_right _)).add_right c13.symm
    have h5 : Commute first (last - (2 : ℝ) • middle + first) := (c13.sub_right (c12.smul_right _)).add_right (Commute.refl first)
    exact ((h4.sub_left h5).smul_right _).smul_left _
  have u := zero ha hb cab
  have v : swap (ca d middle) ((2 : ℝ) • cc d first middle last) = 0 := zero ha (by rw [star_real, hc]) (cac.smul_right _)
  have w : swap ((-20 : ℝ) • ca d middle - cc d first middle last) (cb d first last) = 0 :=
    zero (by rw [star_sub, star_real, ha, hc]) hb ((cab.smul_left _).sub_left cbc.symm)
  constructor
  · simp only [exponent, fine, u, add_zero, v, smul_zero, sub_zero, w]
    simp only [ca, cc]; module
  · simp only [exponent, rough, u, smul_zero, sub_zero]
    simp only [ca, cc]; module

omit [StarModule ℂ 𝔸] in
/-- **A step back undoes a step forth exactly**: with the places the other way round and `-d` the exponent is the same with the other sign. -/
theorem exponent_back (first middle last : 𝔸) (d : ℝ) : (exponent last middle first (-d)).1 = -(exponent first middle last d).1 := by
  have ha : ca (-d) middle = -ca d middle := by rw [ca, ca]; module
  have hb : cb (-d) last first = cb d first last := by rw [cb, cb]; module
  have hc : cc (-d) last middle first = -cc d first middle last := by rw [cc, cc]; module
  have sl : ∀ x y : 𝔸, swap (-x) y = -swap x y := fun x y => by simp only [swap, neg_mul, star_neg]; module
  have sr : ∀ x y : 𝔸, swap x (-y) = -swap x y := fun x y => by simp only [swap, mul_neg, star_neg]; module
  simp only [exponent, fine, ha, hb, hc, sl]
  generalize ca d middle = a
  generalize cb d first last = b
  generalize cc d first middle last = c
  have e1 : (2 : ℝ) • -c + -swap a b = -((2 : ℝ) • c + swap a b) := by module
  have e2 : (-20 : ℝ) • -a - -c + -swap a b = -((-20 : ℝ) • a - c + swap a b) := by module
  rw [e1, sr, neg_neg, e2, sl]; module

/-- In the form that `MagnusOrder.lean` counts the powers of: `-i` times the exponent, by commutators. -/
theorem exponent_eq {first middle last : 𝔸} (h1 : star first = first) (h2 : star middle = middle) (h3 : star last = last) (d : ℝ) :
    (-Complex.I) • (exponent first middle last d).1
        = fineX ((-Complex.I) • ca d middle) ((-Complex.I) • cb d first last) ((-Complex.I) • cc d first middle last)
      ∧ (-Complex.I) • (exponent first middle last d).2
        = roughX ((-Complex.I) • ca d middle) ((-Complex.I) • cb d first last) ((-Complex.I) • cc d first middle last) := by
  have ha : star (ca d middle) = ca d middle := by rw [ca, star_real, h2]
  have hb : star (cb d first last) = cb d first last := by rw [cb, star_real, star_sub, h1, h3]
  have hc : star (cc d first middle last) = cc d first middle last := by rw [cc, star_real, star_add, star_sub, star_real, h1, h2, h3]
  have key : ∀ {x y : 𝔸}, star x = x → star y = y → (-Complex.I) • swap x y = br ((-Complex.I) • x) ((-Complex.I) • y) := fun hx hy => by
    rw [swap_eq hx hy]; simp only [br, smul_mul_assoc, mul_smul_comm, smul_sub]
  have sm : ∀ (r : ℝ) (x : 𝔸), (-Complex.I) • r • x = r • (-Complex.I) • x := fun r x => smul_comm _ _ _
  simp only [exponent, fine, rough, fineX, roughX, smul_add, smul_sub, sm]
  rw [key ha hb, key (by simp only [star_add, star_sub, star_real, star_swap, ha, hc]) (by simp only [star_sub, star_real, star_swap, hb])]
  simp only [smul_add, smul_sub, sm]
  rw [key ha hb, key ha (by simp only [star_add, star_real, star_swap, hc])]
  simp only [smul_add, sm]
  rw [key ha hb]
  exact ⟨rfl, trivial⟩

end Exponent

/-! ### The step -/

section Step
open Filter Topology Asymptotics
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸] [CStarRing 𝔸] [StarModule ℂ 𝔸]

/-- What the step multiplies the state by, `e^{-iO}`. -/
noncomputable def go (O : 𝔸) : 𝔸 := exp ((-Complex.I) • O)

omit [CompleteSpace 𝔸] [CStarRing 𝔸] in
lemma skew {O : 𝔸} (h : star O = O) : star ((-Complex.I) • O) = -((-Complex.I) • O) := by rw [star_smul, h, ← neg_smul]; simp

/-- **Every step is unitary**, however long it is and however fast `H` changes: so the norm stays what it was. -/
theorem go_unitary {first middle last : 𝔸} (h1 : star first = first) (h2 : star middle = middle) (h3 : star last = last) (d : ℝ) :
    go (exponent first middle last d).1 ∈ unitary 𝔸 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.2 (skew (exponent_hermitian h1 h2 h3 d).1))

omit [CStarRing 𝔸] [StarModule ℂ 𝔸] in
/-- **The step back after the step forth is nothing**, with `H` at the same places. -/
theorem go_back (first middle last : 𝔸) (d : ℝ) : go (exponent last middle first (-d)).1 * go (exponent first middle last d).1 = 1 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  rw [go, go, exponent_back, smul_neg, ← exp_add_of_commute ((Commute.refl _).neg_left), neg_add_cancel, exp_zero]

/-- **How far the two schemes are apart is no more than their exponents are**: `‖e^{-iF} - e^{-iR}‖ ≤ ‖F - R‖`. The code looks at `‖(F - R)ψ‖`, which is no
larger than that; it is the first order of what the two make of `ψ`. -/
theorem go_apart {F R : 𝔸} (hF : star F = F) (hR : star R = R) : ‖go F - go R‖ ≤ ‖F - R‖ := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  set X := (-Complex.I) • F with hX
  set Y := (-Complex.I) • R with hY
  have cX : Strang.Contractive X := Strang.contractive_of_skewAdjoint (skew hF)
  have cY : Strang.Contractive Y := Strang.contractive_of_skewAdjoint (skew hR)
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => exp (r • X) * exp ((1 - r) • Y)) (exp (r • X) * (X - Y) * exp ((1 - r) • Y)) r := by
    intro r
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X r
    have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) Y (1 - r)).scomp r ((hasDerivAt_id r).const_sub 1)
    refine (h1.mul h2).congr_deriv ?_
    simp only [Function.comp_apply, neg_smul, one_smul]
    noncomm_ring
  have h := Strang.norm_le_upto (k := 0) (C := ‖X - Y‖) zero_le_one hd fun r h0 h1 => by
    rw [pow_zero, mul_one]; exact Strang.norm_between (cX r h0) (cY _ (by linarith)) _
  simp only [sub_self, zero_smul, exp_zero, mul_one, one_mul, sub_zero, one_smul, zero_add, one_pow, Nat.cast_zero, div_one] at h
  rw [go, go]
  refine h.trans (le_of_eq ?_)
  rw [hX, hY, ← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]

omit [CStarRing 𝔸] in
/-- **The step is of the sixth order**: over a step of `d` it is off by `d⁷` at most, for any `H` with six derivatives. `H` is over `ħ`, its time counts from
the middle of the step, and `w` is the exact motion from `-d/2` to `d/2`. -/
theorem step_order {H : ℝ → 𝔸} (hH : ∀ t, star (H t) = H t) {a0 a1 a2 a3 a4 a5 : 𝔸} (hs : Smooth (fun t => (-Complex.I) • H t) a0 a1 a2 a3 a4 a5)
    {w : ℝ → 𝔸} (h0 : w 0 = 1) (hw : ∀ h, HasDerivAt w (((-Complex.I) • H h) * w h + w h * ((-Complex.I) • H (-h))) h) :
    (fun d => go (exponent (H (-(√0.15 * d))) (H 0) (H (√0.15 * d)) d).1 - w (d / 2)) =O[𝓝[≥] 0] (fun d : ℝ => d ^ 7)
      ∧ (fun d => go (exponent (H (-(√0.15 * d))) (H 0) (H (√0.15 * d)) d).2 - w (d / 2)) =O[𝓝[≥] 0] (fun d : ℝ => d ^ 5)
      ∧ (fun d => (exponent (H (-(√0.15 * d))) (H 0) (H (√0.15 * d)) d).1 - (exponent (H (-(√0.15 * d))) (H 0) (H (√0.15 * d)) d).2)
        =O[𝓝 0] (fun d : ℝ => d ^ 5) := by
  have ea : ∀ d, (-Complex.I) • ca d (H 0) = sa (fun t => (-Complex.I) • H t) d := fun d => by rw [ca, sa, smul_comm]
  have eb : ∀ d, (-Complex.I) • cb d (H (-(√0.15 * d))) (H (√0.15 * d)) = sb (fun t => (-Complex.I) • H t) d := fun d => by
    rw [cb, sb, smul_comm, smul_sub (-Complex.I)]
  have ec : ∀ d, (-Complex.I) • cc d (H (-(√0.15 * d))) (H 0) (H (√0.15 * d)) = sc (fun t => (-Complex.I) • H t) d := fun d => by
    rw [cc, sc, smul_comm, smul_add (-Complex.I), smul_sub (-Complex.I), smul_comm (-Complex.I) (2 : ℝ)]
  have key := fun d => exponent_eq (hH (-(√0.15 * d))) (hH 0) (hH (√0.15 * d)) d
  simp only [ea, eb, ec] at key
  refine ⟨?_, ?_, ?_⟩
  · simp only [go, (key _).1]; exact fine_order hs h0 hw
  · simp only [go, (key _).2]; exact rough_order hs h0 hw
  · have h1 := fine_rough hs
    have h2 := IsBigO.const_smul_left h1 Complex.I
    refine h2.congr_left fun d => ?_
    rw [Pi.smul_apply]
    dsimp only
    rw [← (key d).1, ← (key d).2, ← smul_sub, smul_smul]; simp

end Step

/-! ### Gauss's three places -/

/-- **Gauss's rule is exact up to the fifth power of the time**: so an `H` that commutes with itself and is such a polynomial has `∫H dt/ħ` for its exponent,
which is the exact motion. The three places are those of the code, `NODE = √0.15` of the step from its middle. -/
theorem gauss {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (h : ℕ → V) (d : ℝ) :
    (d / 18) • ((5 : ℝ) • ∑ i ∈ Finset.range 6, (-(√0.15 * d)) ^ i • h i + (8 : ℝ) • ∑ i ∈ Finset.range 6, (0 : ℝ) ^ i • h i
        + (5 : ℝ) • ∑ i ∈ Finset.range 6, (√0.15 * d) ^ i • h i)
      = ∫ s in (-(d / 2))..(d / 2), ∑ i ∈ Finset.range 6, s ^ i • h i := by
  have e : ∀ i : ℕ, ∫ s in (-(d / 2))..(d / 2), s ^ i • h i = (((d / 2) ^ (i + 1) - (-(d / 2)) ^ (i + 1)) / (i + 1)) • h i := fun i => by
    rw [intervalIntegral.integral_smul_const, integral_pow]
  rw [intervalIntegral.integral_finsetSum fun i _ => (by fun_prop : Continuous fun s : ℝ => s ^ i • h i).intervalIntegrable _ _]
  simp only [e]
  have n1 := nodes.1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have : (d / 18) • ((5 : ℝ) • (0 + (-(√0.15 * d)) ^ 0 • h 0 + (-(√0.15 * d)) ^ 1 • h 1 + (-(√0.15 * d)) ^ 2 • h 2 + (-(√0.15 * d)) ^ 3 • h 3
      + (-(√0.15 * d)) ^ 4 • h 4 + (-(√0.15 * d)) ^ 5 • h 5) + (8 : ℝ) • (0 + (0 : ℝ) ^ 0 • h 0 + (0 : ℝ) ^ 1 • h 1 + (0 : ℝ) ^ 2 • h 2 + (0 : ℝ) ^ 3 • h 3
      + (0 : ℝ) ^ 4 • h 4 + (0 : ℝ) ^ 5 • h 5) + (5 : ℝ) • (0 + (√0.15 * d) ^ 0 • h 0 + (√0.15 * d) ^ 1 • h 1 + (√0.15 * d) ^ 2 • h 2 + (√0.15 * d) ^ 3 • h 3
      + (√0.15 * d) ^ 4 • h 4 + (√0.15 * d) ^ 5 • h 5)) = d • h 0 + (d ^ 3 * (√0.15 ^ 2 * (5 / 9))) • h 2 + (d ^ 5 * ((√0.15 ^ 2) ^ 2 * (5 / 9))) • h 4 := by module
  rw [this, n1]; push_cast; module

/-! ### The loop -/

section Loop

/-- `change`: how much longer the next step may be, from the `error` of this one; `goal` is the code's `ERROR`. -/
noncomputable def change (goal error : ℝ) : ℝ := if 0 < error then min 4 (max 0.2 (0.9 * (goal / error) ^ (0.2 : ℝ))) else 4

/-- A turn of the loop of `evolve` on `(now, d)`, on the way of the length `until` from one of the times to the next. `error now h` is what the two schemes
differ by over a step of `h` from there. -/
noncomputable def turn (goal span most until' : ℝ) (error : ℝ → ℝ → ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let rest := until' - s.1
  let h := min s.2 rest
  let c := change goal (error s.1 h)
  if goal < error s.1 h ∧ 1e-13 * span < h then (s.1, h * c)
  else if h = rest then (until', if 1 ≤ c then s.2 else min most (h * c))
  else (s.1 + h, min most (h * c))

lemma change_bounds {goal error : ℝ} : 0.2 ≤ change goal error ∧ change goal error ≤ 4 := by
  unfold change
  split_ifs
  · exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  · norm_num

/-- A step that is refused is followed by one that is a tenth shorter at least. -/
lemma change_refused {goal error : ℝ} (hg : 0 < goal) (h : goal < error) : change goal error ≤ 0.9 := by
  have he : 0 < error := hg.trans h
  rw [change, ite_eq_left he]
  refine (min_le_right _ _).trans (max_le (by norm_num) ?_)
  have : (goal / error) ^ (0.2 : ℝ) ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one he).2 h.le) (by norm_num)
  linarith

variable {goal span most until' : ℝ} {error : ℝ → ℝ → ℝ}

/-- **The steps that are taken add up to the whole time**, and no turn goes past it or back: `now` only moves by the step that is taken, and ends at `until`. -/
theorem turn_now {s : ℝ × ℝ} (h1 : s.1 < until') (h2 : 0 < s.2) (hm : 0 < most) :
    s.1 ≤ (turn goal span most until' error s).1 ∧ (turn goal span most until' error s).1 ≤ until' ∧ 0 < (turn goal span most until' error s).2 := by
  have hh : 0 < min s.2 (until' - s.1) := lt_min h2 (by linarith)
  have hc := change_bounds (goal := goal) (error := error s.1 (min s.2 (until' - s.1)))
  have hp : 0 < min s.2 (until' - s.1) * change goal (error s.1 (min s.2 (until' - s.1))) := mul_pos hh (by linarith [hc.1])
  simp only [turn]
  split_ifs with a b c
  · exact ⟨le_rfl, h1.le, hp⟩
  · exact ⟨h1.le, le_rfl, h2⟩
  · exact ⟨h1.le, le_rfl, lt_min hm hp⟩
  · refine ⟨by linarith, ?_, lt_min hm hp⟩
    have := min_le_right s.2 (until' - s.1); linarith

/-- **The loop ends at the time that was asked for**, if short steps are good: from some length `δ` down none is refused or followed by a shorter one. For an
`H` with six derivatives `step_order` gives that, since the error goes as the fifth power. -/
theorem turns_end {δ : ℝ} (hg : 0 < goal) (hδ : 0 < δ) (hm : 0 < most) (hgood : ∀ now h, 0 < h → h ≤ δ → error now h ≤ goal ∧ 1 ≤ change goal (error now h))
    {s : ℝ × ℝ} (h1 : s.1 < until') (h2 : 0 < s.2) : ∃ k, ((turn goal span most until' error)^[k] s).1 = until' := by
  set T := turn goal span most until' error with hT
  -- no step gets shorter than `m`
  set m := min s.2 (min (0.2 * δ) most) with hm'
  have m0 : 0 < m := lt_min h2 (lt_min (by linarith) hm)
  have mδ : m ≤ 0.2 * δ := (min_le_right _ _).trans (min_le_left _ _)
  have mm : m ≤ most := (min_le_right _ _).trans (min_le_right _ _)
  -- one turn: refused and shorter, or there, or further by `m`
  have one : ∀ x : ℝ × ℝ, x.1 < until' → m ≤ x.2 →
      ((T x).1 = x.1 ∧ m ≤ (T x).2 ∧ (T x).2 ≤ 0.9 * x.2 ∧ δ < x.2) ∨ (T x).1 = until' ∨ (x.1 + m ≤ (T x).1 ∧ (T x).1 < until' ∧ m ≤ (T x).2) := by
    intro x hx hxm
    have hh : 0 < min x.2 (until' - x.1) := lt_min (by linarith) (by linarith)
    have hb := change_bounds (goal := goal) (error := error x.1 (min x.2 (until' - x.1)))
    simp only [hT, turn]
    split_ifs with a b c
    · left
      have long : δ < min x.2 (until' - x.1) := by
        by_contra hle
        exact absurd (hgood x.1 _ hh (not_lt.1 hle)).1 (not_le.2 a.1)
      refine ⟨rfl, ?_, ?_, long.trans_le (min_le_left _ _)⟩
      · nlinarith [hb.1]
      · have := change_refused hg a.1
        calc _ ≤ x.2 * 0.9 := mul_le_mul (min_le_left _ _) this (by linarith [hb.1]) (by linarith)
          _ = _ := by ring
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hd : min x.2 (until' - x.1) = x.2 := (min_choice _ _).resolve_right b
      rw [hd] at hh hb b ⊢
      refine ⟨by linarith, ?_, le_min mm ?_⟩
      · have := lt_of_le_of_ne (min_eq_left_iff.1 hd) b; linarith
      · rcases le_or_gt x.2 δ with h3 | h3
        · have := (hgood x.1 x.2 hh h3).2; nlinarith
        · nlinarith [hb.1]
  -- so after some turns it is there, or further by `m`
  have go : ∀ n : ℕ, ∀ x : ℝ × ℝ, x.1 < until' → m ≤ x.2 → x.2 * 0.9 ^ n ≤ δ →
      ∃ k, (T^[k] x).1 = until' ∨ (x.1 + m ≤ (T^[k] x).1 ∧ (T^[k] x).1 < until' ∧ m ≤ (T^[k] x).2) := by
    intro n
    induction n with
    | zero =>
      intro x hx hxm hxd
      rcases one x hx hxm with ⟨-, -, -, h⟩ | h | h
      · simp at hxd; linarith
      · exact ⟨1, Or.inl h⟩
      · exact ⟨1, Or.inr h⟩
    | succ n ih =>
      intro x hx hxm hxd
      rcases one x hx hxm with ⟨a, b, c, -⟩ | h | h
      · obtain ⟨k, hk⟩ := ih (T x) (by rw [a]; exact hx) b (by
          calc _ ≤ 0.9 * x.2 * 0.9 ^ n := by gcongr
            _ = x.2 * 0.9 ^ (n + 1) := by ring
            _ ≤ δ := hxd)
        rw [a] at hk
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
      · exact ⟨1, Or.inl h⟩
      · exact ⟨1, Or.inr h⟩
  have start : ∀ N : ℕ, ∀ x : ℝ × ℝ, x.1 < until' → m ≤ x.2 → until' - x.1 ≤ N * m → ∃ k, (T^[k] x).1 = until' := by
    intro N
    induction N with
    | zero => intro x hx _ h; simp at h; linarith
    | succ N ih =>
      intro x hx hxm h
      have hpos : 0 < x.2 := by linarith
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / x.2 by positivity) (show (0.9 : ℝ) < 1 by norm_num)
      obtain ⟨k, hk | ⟨a, b, c⟩⟩ := go n x hx hxm (by rw [lt_div_iff₀ hpos] at hn; linarith)
      · exact ⟨k, hk⟩
      · obtain ⟨j, hj⟩ := ih _ b c (by push_cast at h; linarith)
        exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
  obtain ⟨N, hN⟩ := exists_nat_ge ((until' - s.1) / m)
  exact start N s h1 (min_le_left _ _) ((div_le_iff₀ m0).1 hN)

end Loop

end QMKitChecks.Magnus
