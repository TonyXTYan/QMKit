/-
The chances in quantum pool, `demos/parts/pool.js`: beams drawn from a wave, branches drawn by lot, and what a reading does to the chances.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import QMKitChecks.Normal
import QMKitChecks.Pool

/-!
# The odds of quantum pool

* `beam_law` : four standard normal numbers, put through a root of the table of spreads, are spread as the wave is. `flight_law` : and a flight takes one such
  spread into the next. So **it does not matter when a wave is cut into beams**, as long as it has met nothing.
* `shifted_even` : a number spread evenly, moved round by any step, is spread evenly. `point_law` : so each point that `evenly` makes is, by
  itself, a set of standard normal numbers, and what the branches say is right on average.
* `lot_even`, `kept_mean`, `kept_whole` : **thinning is fair.** Each unlikely branch keeps its weight on average, their weights add up to exactly what they did,
  and exactly as many are kept as there is room for. `room_right` : the weight they are given is above that of each of them, and no more than that of any
  branch that is kept for certain.
* `weigh_mean`, `weigh_whole` : **a reading leaves the odds as they were on average**, whatever is read: Born's rule for the collapse.
  `drop_small` : the code then drops branches below a millionth. That moves no chance by more than the weight that is dropped.
* `read_bayes`, `read_square`, `read_code` : on a table without edges, the gain and the spreads after a reading are those of Bayes' rule for places and velocities, but
  for the kick, which is in `PoolWaves.lean`.
* `given_spread` : the velocity that `given` draws for a ball at a chosen place has the spread that is left there.
-/

open Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace QMKitChecks.Pool

/-! ### Beams from a wave -/

section law
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The law of a beam**: `x + T z`, with standard normal numbers `z`, is spread as `T Tᵀ` says. -/
theorem beam_law (x : EuclideanSpace ℝ ι) (T : Matrix ι ι ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z => x + toEuclideanCLM (𝕜 := ℝ) T z) = multivariateGaussian x (T * Tᵀ) := by
  have hp : (T * Tᵀ).PosSemidef := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_self_mul_conjTranspose T
  have hm : Measurable fun z : EuclideanSpace ℝ ι => x + toEuclideanCLM (𝕜 := ℝ) T z := by fun_prop
  refine Measure.ext_of_charFun (E := EuclideanSpace ℝ ι) ?_
  ext s
  rw [charFun_multivariateGaussian hp, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have hi : ∀ z : EuclideanSpace ℝ ι, ⟪x + toEuclideanCLM (𝕜 := ℝ) T z, s⟫ = ⟪s, x⟫ + ⟪z, toEuclideanCLM (𝕜 := ℝ) Tᵀ s⟫ := by
    intro z
    rw [inner_add_left, real_inner_comm s x, real_inner_comm s (toEuclideanCLM (𝕜 := ℝ) T z), inner_toEuclideanCLM, inner_toEuclideanCLM, Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, dotProduct_comm (_ ᵥ* T)]
  have e : ∀ z : EuclideanSpace ℝ ι, Complex.exp (⟪x + toEuclideanCLM (𝕜 := ℝ) T z, s⟫ * Complex.I)
      = Complex.exp (⟪s, x⟫ * Complex.I) * Complex.exp (⟪z, toEuclideanCLM (𝕜 := ℝ) Tᵀ s⟫ * Complex.I) := by
    intro z; rw [hi, ← Complex.exp_add]; push_cast; ring_nf
  simp_rw [e]
  rw [integral_const_mul, ← charFun_apply, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have hn : ‖toEuclideanCLM (𝕜 := ℝ) Tᵀ s‖ ^ 2 = s ⬝ᵥ (T * Tᵀ) *ᵥ s := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanCLM, ofLp_toEuclideanCLM, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec s, Matrix.mulVec_transpose]
  rw [← hn]; push_cast; ring

/-- **A flight takes the law of a wave's beams into that of the wave after the flight**, so it does not matter when a wave is cut. The same for any other
change of places and velocities by a matrix, such as a cushion's image. -/
theorem flight_law (x : EuclideanSpace ℝ ι) {c : Matrix ι ι ℝ} (hc : c.PosSemidef) (F : Matrix ι ι ℝ) :
    (multivariateGaussian x c).map (toEuclideanCLM (𝕜 := ℝ) F) = multivariateGaussian (toEuclideanCLM (𝕜 := ℝ) F x) (F * c * Fᵀ) := by
  have hr : CFC.sqrt c * (CFC.sqrt c)ᵀ = c := by
    have h1 : (CFC.sqrt c)ᵀ = CFC.sqrt c := by
      have := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg c)).isHermitian
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [h1]; exact CFC.sqrt_mul_sqrt_self c (Matrix.nonneg_iff_posSemidef.2 hc)
  rw [multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : (toEuclideanCLM (𝕜 := ℝ) F) ∘ (fun z => x + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt c) z)
      = fun z => toEuclideanCLM (𝕜 := ℝ) F x + toEuclideanCLM (𝕜 := ℝ) (F * CFC.sqrt c) z := by
    funext z; simp [map_mul]
  rw [e, beam_law, Matrix.transpose_mul]
  congr 1
  rw [← Matrix.mul_assoc, Matrix.mul_assoc F, hr]

end law

/-! ### Evenly spread numbers -/

/-- A number between 0 and `L`, moved down by `w` and round the end if need be. -/
noncomputable def lot (L w u : ℝ) : ℝ := if w ≤ u then u - w else u - w + L

theorem measurable_lot (L w : ℝ) : Measurable (lot L w) :=
  Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

/-- It is spread evenly if it was so before. -/
theorem lot_even {L w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ L) : MeasurePreserving (lot L w) (volume.restrict (Ico 0 L)) (volume.restrict (Ico 0 L)) := by
  refine ⟨measurable_lot L w, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_lot L w) hs, Measure.restrict_apply (measurable_lot L w hs), Measure.restrict_apply hs]
  have e : lot L w ⁻¹' s ∩ Ico 0 L = ((fun u => u + -w) ⁻¹' (s ∩ Ico 0 (L - w))) ∪ ((fun u => u + (L - w)) ⁻¹' (s ∩ Ico (L - w) L)) := by
    ext u
    simp only [lot, mem_inter_iff, mem_preimage, mem_Ico, mem_union]
    constructor
    · rintro ⟨hu, h2, h3⟩
      split_ifs at hu with h
      · left; exact ⟨by rwa [← sub_eq_add_neg], by linarith, by linarith⟩
      · right; exact ⟨by rwa [show u + (L - w) = u - w + L by ring], by linarith, by linarith⟩
    · rintro (⟨hu, h2, h3⟩ | ⟨hu, h2, h3⟩)
      · refine ⟨?_, by linarith, by linarith⟩
        rw [ite_eq_left (by linarith), sub_eq_add_neg]; exact hu
      · refine ⟨?_, by linarith, by linarith⟩
        rw [ite_eq_right (by linarith), show u - w + L = u + (L - w) by ring]; exact hu
  have d : Disjoint ((fun u => u + -w) ⁻¹' (s ∩ Ico 0 (L - w))) ((fun u => u + (L - w)) ⁻¹' (s ∩ Ico (L - w) L)) := by
    rw [Set.disjoint_left]
    rintro u ⟨-, h2, -⟩ ⟨-, -, h3⟩
    simp only at h2 h3; linarith
  rw [e, measure_union d ((measurable_add_const _) (hs.inter measurableSet_Ico)), measure_preimage_add_right, measure_preimage_add_right,
    ← measure_union (by
      rw [Set.disjoint_left]; rintro u ⟨-, -, h2⟩ ⟨-, h3, -⟩; linarith) (hs.inter measurableSet_Ico), ← inter_union_distrib_left,
    Ico_union_Ico_eq_Ico (by linarith) (by linarith)]

/-- **`(s + k g) % 1` is spread evenly if `s` is**, for every number `a` that is added. -/
theorem shifted_even (a : ℝ) : MeasurePreserving (fun u => Int.fract (u + a)) (volume.restrict (Ico 0 1)) (volume.restrict (Ico (0 : ℝ) 1)) := by
  have h0 := Int.fract_nonneg a
  have h1 := Int.fract_lt_one a
  have h := lot_even (L := 1) (w := 1 - Int.fract a) (by linarith) (by linarith)
  refine h.congr (measurable_fract.comp (measurable_add_const a)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ico] with u hu
  have hf : Int.fract (u + a) = Int.fract (u + Int.fract a) := by
    conv_lhs => rw [← Int.floor_add_fract a, show u + ((⌊a⌋ : ℝ) + Int.fract a) = u + Int.fract a + (⌊a⌋ : ℝ) by ring, Int.fract_add_intCast]
  have own : ∀ x : ℝ, 0 ≤ x → x < 1 → Int.fract x = x := fun x h0 h1 => Int.fract_eq_self.2 ⟨h0, h1⟩
  rw [hf, lot]
  split_ifs with h
  · rw [show u + Int.fract a = (u - (1 - Int.fract a)) + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast,
      own (u - (1 - Int.fract a)) (by linarith) (by linarith [hu.2])]
  · rw [own (u + Int.fract a) (by linarith [hu.1]) (by linarith)]; ring

/-- **Each pair of numbers that `evenly` makes is, by itself, a pair of independent standard normal ones**, whatever the steps `a` and `b` of that point are. So the
mean of anything over the beams of a cut is right on average over the start. -/
theorem point_law (a b : ℝ) : Measure.map (fun p : ℝ × ℝ => Normal.draw (Int.fract (p.1 + a), Int.fract (p.2 + b))) (volume.restrict (Ico 0 1 ×ˢ Ico 0 1))
    = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have h := (shifted_even a).prod (shifted_even b)
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
  rw [← Normal.pair_normal]
  conv_rhs => rw [← h.map_eq]
  rw [Measure.map_map Normal.measurable_draw h.measurable]
  rfl

/-! ### Thinning by lot -/

/-- What is left of the number that was drawn after some branches: `u -= w`, and `u += least` where that goes below 0. -/
noncomputable def after (least : ℝ) : ℝ → List ℝ → ℝ := List.foldl fun u w => lot least w u

/-- The weight that a branch `w` gets if those in `before` come first in the list: `least` if the lot falls on it, and otherwise 0. -/
noncomputable def kept (least u : ℝ) (before : List ℝ) (w : ℝ) : ℝ := if after least u before < w then least else 0

/-- All of these weights together. -/
noncomputable def keptAll (least : ℝ) : ℝ → List ℝ → List ℝ
  | _, [] => []
  | u, w :: ws => (if u < w then least else 0) :: keptAll least (lot least w u) ws

/-- `keptAll` is `kept`, one branch after the other. -/
theorem keptAll_split (least u : ℝ) (before : List ℝ) (w : ℝ) (rest : List ℝ) :
    keptAll least u (before ++ w :: rest) = keptAll least u before ++ kept least u before w :: keptAll least (after least u (before ++ [w])) rest := by
  induction before generalizing u with
  | nil => simp only [List.nil_append, keptAll, kept, after, List.foldl_nil, List.foldl_cons]; congr
  | cons v vs ih => simp only [List.cons_append, keptAll, ih, kept, after, List.foldl_cons]; congr

/-- What is left of the lot is spread evenly at every turn. -/
theorem after_even {least : ℝ} {ws : List ℝ} (h : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ least) :
    MeasurePreserving (fun u => after least u ws) (volume.restrict (Ico 0 least)) (volume.restrict (Ico 0 least)) := by
  induction ws with
  | nil => exact MeasurePreserving.id _
  | cons w ws ih =>
    have := (ih fun v hv => h v (List.mem_cons_of_mem _ hv)).comp (lot_even (h w List.mem_cons_self).1 (h w List.mem_cons_self).2)
    exact this

/-- **Each branch keeps its weight on average** over the number that is drawn, wherever it stands in the list. -/
theorem kept_mean {least w : ℝ} {before : List ℝ} (hb : ∀ v ∈ before, 0 ≤ v ∧ v ≤ least) (h0 : 0 ≤ w) (h1 : w ≤ least) (hl : 0 < least) :
    (∫ u in Ico 0 least, kept least u before w) / least = w := by
  have hm : Measurable fun u : ℝ => if u < w then least else (0 : ℝ) := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have e := (after_even hb).map_eq
  have : ∫ u in Ico 0 least, kept least u before w = ∫ u in Ico 0 least, if u < w then least else (0 : ℝ) := by
    conv_rhs => rw [← e]
    rw [integral_map (after_even hb).measurable.aemeasurable hm.aestronglyMeasurable]
    rfl
  rw [this]
  have hi : (fun u : ℝ => if u < w then least else (0 : ℝ)) = (Iio w).indicator fun _ => least := by funext u; simp [indicator]
  rw [hi, setIntegral_indicator measurableSet_Iio, show Ico (0 : ℝ) least ∩ Iio w = Ico 0 w by
    ext u; simp only [mem_inter_iff, mem_Ico, mem_Iio]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_le h1⟩, h.2⟩⟩]
  rw [setIntegral_const]
  simp [Measure.real, h0]
  field_simp

theorem lot_mem {least w u : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ least) (hu : u ∈ Ico 0 least) : lot least w u ∈ Ico 0 least := by
  rw [lot]; split_ifs with h
  · exact ⟨by linarith, by linarith [hu.2]⟩
  · exact ⟨by linarith [hu.1], by linarith⟩

/-- What the kept ones weigh is what all weighed, up to what is left of the lot. -/
theorem kept_sum (least u : ℝ) (ws : List ℝ) : (keptAll least u ws).sum = ws.sum + after least u ws - u := by
  induction ws generalizing u with
  | nil => simp [keptAll, after]
  | cons w ws ih =>
    simp only [keptAll, List.sum_cons, ih, after, List.foldl_cons, lot]
    split_ifs <;> linarith

/-- **The weights add up as before, and there is room for all that are kept**: if the unlikely branches weigh `room · least` together, exactly `room` of them are left. -/
theorem kept_whole {least u : ℝ} {ws : List ℝ} (room : ℕ) (h : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ least) (hu : u ∈ Ico 0 least) (hr : ws.sum = room * least) :
    (keptAll least u ws).sum = ws.sum ∧ ((keptAll least u ws).filter fun v => v ≠ 0).length = room := by
  have hl : 0 < least := hu.1.trans_lt hu.2
  have count : ∀ u ws, (keptAll least u ws).sum = ((keptAll least u ws).filter fun v => v ≠ 0).length * least := by
    intro u ws
    induction ws generalizing u with
    | nil => simp [keptAll]
    | cons w ws ih =>
      simp only [keptAll, List.sum_cons, ih]
      split_ifs
      · simp [hl.ne']; ring
      · simp
  have inside : ∀ (ws : List ℝ) (u : ℝ), u ∈ Ico 0 least → (∀ w ∈ ws, 0 ≤ w ∧ w ≤ least) → after least u ws ∈ Ico 0 least := by
    intro ws
    induction ws with
    | nil => intro u hu _; exact hu
    | cons w ws ih =>
      intro u hu h
      exact ih _ (lot_mem (h w List.mem_cons_self).1 (h w List.mem_cons_self).2 hu) fun v hv => h v (List.mem_cons_of_mem _ hv)
  have ha := inside ws u hu h
  have s := kept_sum least u ws
  have c := count u ws
  have hn : ((keptAll least u ws).filter fun v => v ≠ 0).length = room := by
    generalize ((keptAll least u ws).filter fun v => v ≠ 0).length = n at c ⊢
    have e : ((n : ℝ) - room) * least = after least u ws - u := by rw [sub_mul]; linarith
    have h1 : ((n : ℝ) - room) < 1 := by
      by_contra hh; have := mul_le_mul_of_nonneg_right (not_lt.1 hh) hl.le; linarith [ha.2, hu.1]
    have h2 : -1 < ((n : ℝ) - room) := by
      by_contra hh; have := mul_le_mul_of_nonneg_right (not_lt.1 hh) hl.le; linarith [ha.1, hu.2]
    have h3 : (n : ℤ) - room < 1 := by exact_mod_cast h1
    have h4 : -1 < (n : ℤ) - room := by exact_mod_cast h2
    omega
  exact ⟨by rw [c, hn, hr], hn⟩

/-- **The weight that is handed out is right.** The branches stand in the order of their weights `w 0 ≥ w 1 ≥ …`, there is room for `goal` of them, and `k` is
where the loop stops: before it each branch weighed at least an even share of what was left. Then all of those are at least as heavy as `least`, and all others
lighter. -/
theorem room_right {w : ℕ → ℝ} {n goal k : ℕ} (hw : Antitone w) (h0 : ∀ i < n, 0 < w i) (hg : goal < n) (hk : k < goal)
    (went : ∀ i < k, ∑ j ∈ Finset.Ico i n, w j ≤ w i * (goal - i : ℕ)) (stop : k = goal - 1 ∨ w k * (goal - k : ℕ) < ∑ j ∈ Finset.Ico k n, w j) :
    let least := (∑ j ∈ Finset.Ico k n, w j) / (goal - k : ℕ); (∀ i < k, least ≤ w i) ∧ ∀ i, k ≤ i → w i < least := by
  intro least
  have pos : ∀ i < goal, (0 : ℝ) < (goal - i : ℕ) := fun i hi => by exact_mod_cast Nat.sub_pos_of_lt hi
  have falls : ∀ d i, i + d = k → least ≤ (∑ j ∈ Finset.Ico i n, w j) / (goal - i : ℕ) := by
    intro d
    induction d with
    | zero => intro i hi; simp only [add_zero] at hi; rw [hi]
    | succ d ih =>
      intro i hi
      refine (ih (i + 1) (by omega)).trans ?_
      have hw' := went i (by omega)
      have p1 := pos i (by omega)
      have p2 := pos (i + 1) (by omega)
      rw [div_le_div_iff₀ p2 p1]
      have cut : ∑ j ∈ Finset.Ico i n, w j = w i + ∑ j ∈ Finset.Ico (i + 1) n, w j := Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      have cast : ((goal - i : ℕ) : ℝ) = (goal - (i + 1) : ℕ) + 1 := by exact_mod_cast (by omega : goal - i = goal - (i + 1) + 1)
      rw [cut, cast] at hw' ⊢
      nlinarith
  refine ⟨fun i hi => (falls (k - i) i (by omega)).trans ?_, fun i hi => (hw hi).trans_lt ?_⟩
  · rw [div_le_iff₀ (pos i (by omega))]; exact went i hi
  · rw [lt_div_iff₀ (pos k hk)]
    rcases stop with h | h
    · have : goal - k = 1 := by omega
      rw [this, Nat.cast_one, mul_one, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      have : 0 < ∑ j ∈ Finset.Ico (k + 1) n, w j := Finset.sum_pos (fun j hj => h0 j (Finset.mem_Ico.1 hj).2) ⟨k + 1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
      linarith
    · exact h

/-! ### Readings -/

section weigh
variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset κ) (w : κ → ℝ) (like : κ → Ω → ℝ)

/-- The weight of a branch after a reading `r`. -/
noncomputable def weigh (r : Ω) (i : κ) : ℝ := w i * like i r / ∑ j ∈ s, w j * like j r

omit [MeasurableSpace Ω] in
/-- They add up to 1 for every reading that can be. -/
theorem weigh_whole {r : Ω} (h : ∑ j ∈ s, w j * like j r ≠ 0) : ∑ i ∈ s, weigh s w like r i = 1 := by
  simp only [weigh]; rw [← Finset.sum_div, div_self h]

/-- **On average over the readings each branch keeps its weight**, each reading with the chance that the branches together give it. So a pocket's chance, or that of
anything else that the reading itself does not move, is the same with and without the collapse. -/
theorem weigh_mean (hw : ∀ i ∈ s, 0 ≤ w i) (hl : ∀ i ∈ s, ∀ r, 0 ≤ like i r) (h1 : ∀ i ∈ s, ∫ r, like i r ∂μ = 1) {i : κ} (hi : i ∈ s) :
    ∫ r, (∑ j ∈ s, w j * like j r) * weigh s w like r i ∂μ = w i := by
  have e : ∀ r, (∑ j ∈ s, w j * like j r) * weigh s w like r i = w i * like i r := by
    intro r
    by_cases h : ∑ j ∈ s, w j * like j r = 0
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hw j hj) (hl j hj r)).1 h i hi
      rw [h, zero_mul, this]
    · rw [weigh, mul_div_cancel₀ _ h]
  simp_rw [e]
  rw [integral_const_mul, h1 i hi, mul_one]

omit [MeasurableSpace Ω] in
/-- **What the cut after a reading costs.** The branches of `s` that are not in `t` are dropped and the rest are scaled up to add up to 1 again. No event `A` changes its chance by
more than the weight that is dropped, which is at most the limit `least` for each branch. -/
theorem drop_small [DecidableEq κ] {t A : Finset κ} {least : ℝ} (ht : t ⊆ s) (hA : A ⊆ s) (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (hp : 0 < ∑ i ∈ t, w i)
    (hl : ∀ i ∈ s \ t, w i ≤ least) :
    |∑ i ∈ A ∩ t, w i / ∑ j ∈ t, w j - ∑ i ∈ A, w i| ≤ ∑ i ∈ s \ t, w i ∧ ∑ i ∈ s \ t, w i ≤ (s \ t).card * least := by
  refine ⟨?_, by simpa using Finset.sum_le_card_nsmul _ _ _ hl⟩
  have whole : ∑ i ∈ s \ t, w i + ∑ i ∈ t, w i = 1 := by rw [Finset.sum_sdiff ht, h1]
  have split : ∑ i ∈ A ∩ t, w i + ∑ i ∈ A \ t, w i = ∑ i ∈ A, w i := Finset.sum_inter_add_sum_sdiff A t w
  have a0 : 0 ≤ ∑ i ∈ A ∩ t, w i := Finset.sum_nonneg fun i hi => hw i (hA (Finset.mem_inter.1 hi).1)
  have a1 : ∑ i ∈ A ∩ t, w i ≤ ∑ i ∈ t, w i := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun i hi _ => hw i (ht hi)
  have b0 : 0 ≤ ∑ i ∈ A \ t, w i := Finset.sum_nonneg fun i hi => hw i (hA (Finset.mem_sdiff.1 hi).1)
  have b1 : ∑ i ∈ A \ t, w i ≤ ∑ i ∈ s \ t, w i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff hA subset_rfl) fun i hi _ => hw i (Finset.mem_sdiff.1 hi).1
  rw [← Finset.sum_div, ← split]
  set a := ∑ i ∈ A ∩ t, w i
  set b := ∑ i ∈ A \ t, w i
  set k := ∑ i ∈ t, w i
  set d := ∑ i ∈ s \ t, w i
  have q1 : a / k ≤ 1 := (div_le_one hp).2 a1
  have q0 : 0 ≤ a / k := div_nonneg a0 hp.le
  have e : a / k - (a + b) = a / k * d - b := by
    have : a = a / k * k := (div_mul_cancel₀ a hp.ne').symm
    have hk : k = 1 - d := by linarith
    calc a / k - (a + b) = a / k - (a / k * k + b) := by rw [← this]
      _ = a / k * (1 - k) - b := by ring
      _ = _ := by rw [show 1 - k = d by linarith]
  have d0 : 0 ≤ d := b0.trans b1
  rw [e, abs_le]
  constructor
  · linarith [mul_nonneg q0 d0]
  · linarith [mul_le_of_le_one_left d0 q1]

end weigh

section bayes
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : Matrix n n ℝ} {H : Matrix m n ℝ} {V : ℝ}

/-- How sure a reading of `H x` with the variance `V` is: `H c Hᵀ + V`. -/
def seen (c : Matrix n n ℝ) (H : Matrix m n ℝ) (V : ℝ) : Matrix m m ℝ := H * c * Hᵀ + V • 1

/-- `gain`. -/
noncomputable def gain (c : Matrix n n ℝ) (H : Matrix m n ℝ) (V : ℝ) : Matrix n m ℝ := c * Hᵀ * (seen c H V)⁻¹

/-- The spreads after the reading, without the kick. -/
noncomputable def told (c : Matrix n n ℝ) (H : Matrix m n ℝ) (V : ℝ) : Matrix n n ℝ := c - gain c H V * H * c

omit [DecidableEq n] in
theorem gain_eq (hS : IsUnit (seen c H V).det) : told c H V * Hᵀ = V • gain c H V := by
  have hs : gain c H V * seen c H V = c * Hᵀ := by rw [gain, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS, Matrix.mul_one]
  have : gain c H V * H * c * Hᵀ = gain c H V * seen c H V - V • gain c H V := by
    rw [seen, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, add_sub_cancel_right]; simp only [Matrix.mul_assoc]
  rw [told, Matrix.sub_mul, this, hs]; abel

/-- **The spreads after a reading are those of Bayes' rule**: what is sure adds up, `1/c' = 1/c + HᵀH/V`. -/
theorem read_bayes (hV : V ≠ 0) (hc : IsUnit c.det) (hS : IsUnit (seen c H V).det) : told c H V * (c⁻¹ + V⁻¹ • (Hᵀ * H)) = 1 := by
  rw [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, gain_eq hS, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hV, one_smul, told, Matrix.sub_mul,
    Matrix.mul_nonsing_inv _ hc, Matrix.mul_assoc (gain c H V * H), Matrix.mul_nonsing_inv _ hc, Matrix.mul_one, sub_add_cancel]

/-- **And so is the middle, and the chance of the reading.** For a wave whose offset from its middle is `y`, and a reading that is `e` off what was expected, the
two exponents are that of a wave round `G e` with the new spreads, and that of a normal number `e` with the spreads `H c Hᵀ + V`. -/
theorem read_square (hV : V ≠ 0) (hc : IsUnit c.det) (hs : cᵀ = c) (hS : IsUnit (seen c H V).det) (y : n → ℝ) (e : m → ℝ) :
    y ⬝ᵥ c⁻¹ *ᵥ y + V⁻¹ * ((e - H *ᵥ y) ⬝ᵥ (e - H *ᵥ y))
      = (y - gain c H V *ᵥ e) ⬝ᵥ (c⁻¹ + V⁻¹ • (Hᵀ * H)) *ᵥ (y - gain c H V *ᵥ e) + e ⬝ᵥ (seen c H V)⁻¹ *ᵥ e := by
  set A := c⁻¹ + V⁻¹ • (Hᵀ * H) with hA
  set G := gain c H V with hG
  have hAt : Aᵀ = A := by rw [hA, Matrix.transpose_add, Matrix.transpose_nonsing_inv, hs, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAG : A * G = V⁻¹ • Hᵀ := by
    have h1 : A * told c H V = 1 := mul_eq_one_comm.1 (read_bayes hV hc hS)
    have h2 : G = V⁻¹ • (told c H V * Hᵀ) := by rw [gain_eq hS, smul_smul, inv_mul_cancel₀ hV, one_smul]
    rw [h2, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have hHG : H * G = 1 - V • (seen c H V)⁻¹ := by
    have h1 : H * c * Hᵀ = seen c H V - V • 1 := by rw [seen, add_sub_cancel_right]
    rw [hG, gain, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hS, Matrix.smul_mul, Matrix.one_mul]
  have q1 : y ⬝ᵥ A *ᵥ y = y ⬝ᵥ c⁻¹ *ᵥ y + V⁻¹ * ((H *ᵥ y) ⬝ᵥ (H *ᵥ y)) := by
    rw [hA, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y Hᵀ,
      Matrix.vecMul_transpose]
  have q2 : y ⬝ᵥ A *ᵥ (G *ᵥ e) = V⁻¹ * ((H *ᵥ y) ⬝ᵥ e) := by
    rw [Matrix.mulVec_mulVec, hAG, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have q3 : (G *ᵥ e) ⬝ᵥ A *ᵥ y = V⁻¹ * ((H *ᵥ y) ⬝ᵥ e) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAt, dotProduct_comm, q2]
  have q4 : (G *ᵥ e) ⬝ᵥ A *ᵥ (G *ᵥ e) = V⁻¹ * (e ⬝ᵥ e) - e ⬝ᵥ (seen c H V)⁻¹ *ᵥ e := by
    rw [Matrix.mulVec_mulVec, hAG, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hHG,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm ((seen c H V)⁻¹ *ᵥ e) e]
    field_simp
  have l : (e - H *ᵥ y) ⬝ᵥ (e - H *ᵥ y) = e ⬝ᵥ e - 2 * ((H *ᵥ y) ⬝ᵥ e) + (H *ᵥ y) ⬝ᵥ (H *ᵥ y) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm e (H *ᵥ y)]; ring
  have r : (y - G *ᵥ e) ⬝ᵥ A *ᵥ (y - G *ᵥ e) = y ⬝ᵥ A *ᵥ y - y ⬝ᵥ A *ᵥ (G *ᵥ e) - (G *ᵥ e) ⬝ᵥ A *ᵥ y + (G *ᵥ e) ⬝ᵥ A *ᵥ (G *ᵥ e) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
  rw [l, r, q1, q2, q3, q4]
  ring

/-- The velocity at a chosen place, `v + G (x' − x)` with `G = c_vx / c_xx`: it does not go with the beam's own place `x` any more, and has the spread that is left there.
Here `A`, `B` and `D` are the spreads of the places, of velocities with places, and of the velocities. -/
theorem given_spread {A : Matrix m m ℝ} (hA : IsUnit A.det) (B D : Matrix m m ℝ) : let G := B * A⁻¹
    B - G * A = 0 ∧ D - G * Bᵀ - B * Gᵀ + G * A * Gᵀ = D - B * A⁻¹ * Bᵀ := by
  intro G
  have h : G * A = B := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one]
  exact ⟨by rw [h, sub_self], by rw [h]; abel⟩

end bayes

/-- The places among the four numbers. -/
def places : Matrix (Fin 2) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 1, 0, 0]

/-- **`gain` of the module is this one**, written out with the inverse of a 2 × 2 table. What it adds to the place is what
the code adds before it sets a middle that lies beyond a cushion on the cushion. -/
theorem read_code {c : Table} (hs : cᵀ = c) (V : ℝ) (i : Fin 4) : let p := c 0 0 + V; let q := c 1 1 + V; let s := c 0 1; let det := p * q - s * s
    det ≠ 0 → gain c places V i 0 = (c i 0 * q - c i 1 * s) / det ∧ gain c places V i 1 = (c i 1 * p - c i 0 * s) / det := by
  intro p q s det hd
  have h10 : c 1 0 = c 0 1 := congrFun (congrFun hs 0) 1
  have hS : seen c places V = !![p, s; s, q] := by
    ext a b
    simp only [seen, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Matrix.smul_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> simp [places, h10, p, q, s]
  have hD : (seen c places V).det = det := by rw [hS, Matrix.det_fin_two_of]
  have hI : (seen c places V)⁻¹ = det⁻¹ • !![q, -s; -s, p] := by rw [Matrix.inv_def, hD, Ring.inverse_eq_inv', hS, Matrix.adjugate_fin_two_of]
  rw [gain, hI]
  constructor <;> simp [places, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> field_simp <;> ring

end QMKitChecks.Pool
