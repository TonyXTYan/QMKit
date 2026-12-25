/-
Two masses, each in two places at once, that only gravity joins: when `demos/parts/gravity.js` may call them entangled.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Entangled by gravity, or not

`pairOf` is the state of the pair: four ways with a phase each, and `keep` is the share of its coherence that each mass still has. `entanglement` transposes B's half and takes twice
the size of what comes out negative, and `known` is its closed form.

* `turned_value` : the mean of the transposed matrix in any state, in closed form.
* `turned_ge`, `turned_least` : it never goes below `-max(0, known)/2`, and where `known` is above 0 it gets there. So `known` is what `entanglement` works out, for all phases and any `keep`.
* `product_turned`, `mixture_turned` : no mixture of states in which each mass has a state of its own has anything negative there. So where `known` is above 0 the pair is entangled.
* `entangles_iff` : with `keep = e^{-γt}` that is where `|sin (Φ/2)| > sinh (γt)`.
* `never` : if coherence goes at least half as fast as the phase grows, it never gets there, at any time.
* `soon` : and if it goes slower, it gets there at once, however slowly the phase grows.

That a pair of two-level systems with nothing negative there is not entangled is a theorem of the Horodeckis, and not proved here.
-/

namespace QMKitChecks.Gravity

open Complex Matrix
open scoped ComplexConjugate

/-- Which place A is in, and which B. -/
abbrev Way := Fin 2 × Fin 2

/-- The share of the coherence between two places of one mass. -/
def stays (keep : ℝ) (a c : Fin 2) : ℝ := if a = c then 1 else keep

/-- `pairOf(phases, keep)`. -/
noncomputable def pair (φ : Way → ℝ) (keep : ℝ) (p q : Way) : ℂ :=
  (1 / 4 * stays keep p.1 q.1 * stays keep p.2 q.2 : ℝ) * cexp ((φ p - φ q : ℝ) * I)

/-- B's half transposed. -/
def turned (ρ : Way → Way → ℂ) (p q : Way) : ℂ := ρ (p.1, q.2) (q.1, p.2)

/-- The mean of a matrix in the state `x`. -/
noncomputable def mean (ρ : Way → Way → ℂ) (x : Way → ℂ) : ℂ := ∑ p, ∑ q, conj (x p) * ρ p q * x q

/-- `joint(phases)`, the only part that entangles. -/
def joint (φ : Way → ℝ) : ℝ := φ (0, 0) + φ (1, 1) - φ (0, 1) - φ (1, 0)

/-- `known(phase, keep)` without its `max`. -/
noncomputable def known (Φ keep : ℝ) : ℝ := keep * |Real.sin (Φ / 2)| - (1 - keep ^ 2) / 2

/-- A phase for each of A's places and each of B's. They entangle nothing. -/
noncomputable def own (φ : Way → ℝ) (p : Way) : ℝ :=
  (if p.1 = 0 then 0 else φ (1, 0) - φ (0, 0) + joint φ / 2) - (if p.2 = 0 then 0 else φ (0, 1) - φ (0, 0) + joint φ / 2)

/-- What is left of the transposed matrix without them. -/
noncomputable def core (θ keep : ℝ) (p q : Way) : ℂ :=
  1 / 4 * (if p.1 = q.1 then if p.2 = q.2 then 1 else keep * cexp ((if p.1 = p.2 then -θ else θ : ℝ) * I)
    else if p.2 = q.2 then keep * cexp ((if p.1 = p.2 then θ else -θ : ℝ) * I) else keep ^ 2)

lemma turned_pair (φ : Way → ℝ) (keep : ℝ) (p q : Way) :
    turned (pair φ keep) p q = cexp ((own φ p : ℝ) * I) * core (joint φ / 2) keep p q * cexp ((-own φ q : ℝ) * I) := by
  have key : ∀ (r a b c s : ℝ), a = b + s + c → (r : ℂ) * cexp ((a : ℝ) * I) = cexp ((b : ℝ) * I) * (r * cexp ((s : ℝ) * I)) * cexp ((c : ℝ) * I) := by
    rintro r a b c s rfl
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add]; ring
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have h : core (joint φ / 2) keep (a, b) (c, d) = (1 / 4 * stays keep a c * stays keep b d : ℝ)
      * cexp (((if a = c then if b = d then 0 else (if a = b then -(joint φ / 2) else joint φ / 2)
        else if b = d then (if a = b then joint φ / 2 else -(joint φ / 2)) else 0 : ℝ) : ℝ) * I) := by
    unfold core stays
    split_ifs <;> simp <;> ring
  have hs : stays keep d b = stays keep b d := by simp [stays, eq_comm]
  rw [h]
  change ((1 / 4 * stays keep a c * stays keep d b : ℝ) : ℂ) * cexp ((φ (a, d) - φ (c, b) : ℝ) * I) = _
  rw [hs]
  apply key
  clear h key hs
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [own, joint] <;> ring

/-- **The transposed matrix in closed form**, once the masses' own phases are taken out of `x`. -/
theorem turned_value (φ : Way → ℝ) (keep : ℝ) (x : Way → ℂ) :
    let θ := joint φ / 2
    let y : Way → ℂ := fun p => cexp ((-own φ p : ℝ) * I) * x p
    let u := y (0, 0) + y (1, 1); let v := y (0, 1) + y (1, 0); let u' := y (0, 0) - y (1, 1); let v' := y (0, 1) - y (1, 0)
    mean (turned (pair φ keep)) x = (1 / 8 * ((1 + keep ^ 2) * (normSq u + normSq v) + 4 * keep * Real.cos θ * (u.re * v.re + u.im * v.im)
      + (1 - keep ^ 2) * (normSq u' + normSq v') + 4 * keep * Real.sin θ * (u'.re * v'.im - u'.im * v'.re)) : ℝ) := by
  intro θ y u v u' v'
  have hc : ∀ p, conj (x p) * cexp ((own φ p : ℝ) * I) = conj (y p) := by
    intro p
    simp only [y, map_mul, ← Complex.exp_conj, conj_I, conj_ofReal]
    rw [mul_comm]; push_cast; ring_nf
  have h1 : mean (turned (pair φ keep)) x = ∑ p, ∑ q, conj (y p) * core θ keep p q * y q := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [turned_pair, ← hc]; simp only [y, θ]; ring
  have e1 : cexp ((θ : ℝ) * I) = Real.cos θ + Real.sin θ * I := by rw [exp_mul_I, ofReal_cos, ofReal_sin]
  have e2 : cexp ((-θ : ℝ) * I) = Real.cos θ - Real.sin θ * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  rw [h1]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, core]
  simp only [u, v, u', v']
  generalize y (0, 0) = p; generalize y (0, 1) = q; generalize y (1, 0) = r; generalize y (1, 1) = s
  simp only [Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false, e1, e2]
  apply Complex.ext
  · simp [normSq_apply, ← ofReal_pow]; ring
  · simp [normSq_apply, ← ofReal_pow]; ring

lemma own_norm (φ : Way → ℝ) (x : Way → ℂ) (p : Way) : normSq (cexp ((-own φ p : ℝ) * I) * x p) = normSq (x p) := by
  rw [normSq_mul, normSq_eq_norm_sq (cexp _), norm_exp_ofReal_mul_I]; simp

lemma cross_le (u v : ℂ) : |u.re * v.im - u.im * v.re| ≤ (normSq u + normSq v) / 2 ∧ |u.re * v.re + u.im * v.im| ≤ (normSq u + normSq v) / 2 := by
  simp only [normSq_apply]
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (u.re - v.im), sq_nonneg (u.im + v.re), sq_nonneg (u.re + v.im), sq_nonneg (u.im - v.re),
      sq_nonneg (u.re - v.re), sq_nonneg (u.im - v.im), sq_nonneg (u.re + v.re), sq_nonneg (u.im + v.im)]

/-- **Nothing below `-max(0, known)/2`.** -/
theorem turned_ge (φ : Way → ℝ) {keep : ℝ} (h0 : 0 ≤ keep) (x : Way → ℂ) :
    -(max 0 (known (joint φ) keep) / 2) * ∑ p, normSq (x p) ≤ (mean (turned (pair φ keep)) x).re := by
  have h := turned_value φ keep x
  simp only at h
  rw [h, ofReal_re]
  have hn : ∑ p, normSq (x p) = ∑ p, normSq (cexp ((-own φ p : ℝ) * I) * x p) := Finset.sum_congr rfl fun p _ => (own_norm φ x p).symm
  rw [hn]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  generalize cexp ((-own φ (0, 0) : ℝ) * I) * x (0, 0) = p; generalize cexp ((-own φ (0, 1) : ℝ) * I) * x (0, 1) = q
  generalize cexp ((-own φ (1, 0) : ℝ) * I) * x (1, 0) = r; generalize cexp ((-own φ (1, 1) : ℝ) * I) * x (1, 1) = s
  set θ := joint φ / 2 with hθ
  obtain ⟨c1, -⟩ := cross_le (p - s) (q - r)
  obtain ⟨-, c2⟩ := cross_le (p + s) (q + r)
  set A := normSq (p + s) + normSq (q + r) with hA
  set B := normSq (p - s) + normSq (q - r) with hB
  have hB0 : 0 ≤ B := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have hA0 : 0 ≤ A := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  have hAB : A + B = 2 * (normSq p + normSq q + (normSq r + normSq s)) := by simp only [hA, hB, normSq_apply, add_re, add_im, sub_re, sub_im]; ring
  have k1 : |4 * keep * Real.cos θ * ((p + s).re * (q + r).re + (p + s).im * (q + r).im)| ≤ 2 * keep * A := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * keep)]
    have := mul_le_mul (Real.abs_cos_le_one θ) c2 (abs_nonneg _) zero_le_one
    nlinarith
  have k2 : |4 * keep * Real.sin θ * ((p - s).re * (q - r).im - (p - s).im * (q - r).re)| ≤ 2 * keep * |Real.sin θ| * B := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * keep)]
    have := mul_le_mul_of_nonneg_left c1 (mul_nonneg h0 (abs_nonneg (Real.sin θ)))
    nlinarith
  have k3 := (abs_le.mp k1).1
  have k4 := (abs_le.mp k2).1
  have k5 : 2 * keep * A ≤ (1 + keep ^ 2) * A := by nlinarith [sq_nonneg (1 - keep)]
  have hK : known (joint φ) keep = keep * |Real.sin θ| - (1 - keep ^ 2) / 2 := rfl
  have k6 : -(max 0 (known (joint φ) keep)) * (A + B) ≤ -(known (joint φ) keep) * B := by
    have m1 := le_max_left 0 (known (joint φ) keep); have m2 := le_max_right 0 (known (joint φ) keep)
    nlinarith
  rw [hAB] at k6
  rw [hK] at k6 ⊢
  nlinarith [k3, k4, k5, k6]

/-- **And where the pair is entangled, that is reached**, by a state of length 1. -/
theorem turned_least (φ : Way → ℝ) (keep : ℝ) :
    ∃ x : Way → ℂ, ∑ p, normSq (x p) = 1 ∧ mean (turned (pair φ keep)) x = ((-(known (joint φ) keep / 2) : ℝ) : ℂ) := by
  -- half in each way, and a quarter turn between equal and opposite sides, to the left or to the right as the sine has it
  let s : ℝ := if 0 ≤ Real.sin (joint φ / 2) then 1 else -1
  let y : Way → ℂ := fun p => if p = (0, 0) then 1 / 2 else if p = (1, 1) then -1 / 2 else if p = (0, 1) then -(s : ℂ) * I / 2 else s * I / 2
  have hs : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
  have habs : s * Real.sin (joint φ / 2) = |Real.sin (joint φ / 2)| := by
    simp only [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h)]; ring
  refine ⟨fun p => cexp ((own φ p : ℝ) * I) * y p, ?_, ?_⟩
  · have : ∀ p, normSq (cexp ((own φ p : ℝ) * I) * y p) = normSq (y p) := fun p => by
      rw [normSq_mul, normSq_eq_norm_sq (cexp _), norm_exp_ofReal_mul_I]; simp
    simp only [this, Fintype.sum_prod_type, Fin.sum_univ_two, y]
    simp [normSq_apply]
    nlinarith [hs]
  · have h := turned_value φ keep (fun p => cexp ((own φ p : ℝ) * I) * y p)
    have hy : ∀ p, cexp ((-own φ p : ℝ) * I) * (cexp ((own φ p : ℝ) * I) * y p) = y p := fun p => by
      rw [← mul_assoc, ← Complex.exp_add]; push_cast; simp
    simp only [hy] at h
    rw [h]
    congr 1
    simp [y, normSq_apply, known]
    rw [← habs]
    nlinarith [hs]

/-- **A product of two states has nothing negative in it once turned.** -/
theorem product_turned (a b : Fin 2 → ℂ) (x : Way → ℂ) :
    mean (turned fun p q => a p.1 * b p.2 * (conj (a q.1) * conj (b q.2))) x = (normSq (∑ p : Way, conj (x p) * (a p.1 * conj (b p.2))) : ℝ) := by
  rw [← mul_conj, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [turned, map_mul, conj_conj]
  ring

/-- **Nor has any mixture of them.** -/
theorem mixture_turned {κ : Type*} (s : Finset κ) {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (a b : κ → Fin 2 → ℂ) (x : Way → ℂ) :
    0 ≤ (mean (turned fun p q => ∑ k ∈ s, w k * (a k p.1 * b k p.2 * (conj (a k q.1) * conj (b k q.2)))) x).re := by
  have h : mean (turned fun p q => ∑ k ∈ s, w k * (a k p.1 * b k p.2 * (conj (a k q.1) * conj (b k q.2)))) x
      = ∑ k ∈ s, (w k : ℂ) * mean (turned fun p q => a k p.1 * b k p.2 * (conj (a k q.1) * conj (b k q.2))) x := by
    simp only [mean, turned, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => by ring
  rw [h, re_sum]
  refine Finset.sum_nonneg fun k hk => ?_
  rw [product_turned, ← ofReal_mul, ofReal_re]
  exact mul_nonneg (hw k hk) (normSq_nonneg _)

/-- **So where `known` is above 0, the pair is no such mixture.** -/
theorem entangled {φ : Way → ℝ} {keep : ℝ} (h : 0 < known (joint φ) keep) {κ : Type*} (s : Finset κ) {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k)
    (a b : κ → Fin 2 → ℂ) : pair φ keep ≠ fun p q => ∑ k ∈ s, w k * (a k p.1 * b k p.2 * (conj (a k q.1) * conj (b k q.2))) := by
  intro he
  obtain ⟨x, -, hx⟩ := turned_least φ keep
  have := mixture_turned s hw a b x
  rw [← he, hx, ofReal_re] at this
  linarith

/-- **`entangles(phase, lost)`**: `|sin (Φ/2)| > sinh (γt)`. -/
theorem entangles_iff (Φ g : ℝ) : 0 < known Φ (Real.exp (-g)) ↔ Real.sinh g < |Real.sin (Φ / 2)| := by
  have h : known Φ (Real.exp (-g)) = Real.exp (-g) * (|Real.sin (Φ / 2)| - Real.sinh g) := by
    have : Real.exp (-g) * Real.exp g = 1 := by rw [← Real.exp_add]; simp
    rw [known, Real.sinh_eq]
    linear_combination (1 / 2 : ℝ) * this
  rw [h, mul_pos_iff_of_pos_left (Real.exp_pos _), sub_pos]

/-- **Coherence that goes at least half as fast as the phase grows leaves nothing entangled**, at any time. -/
theorem never {rate lost t : ℝ} (h : |rate| / 2 ≤ lost) (ht : 0 ≤ t) : known (rate * t) (Real.exp (-(lost * t))) ≤ 0 := by
  rw [← not_lt, entangles_iff, not_lt]
  have h0 : 0 ≤ lost * t := mul_nonneg ((by positivity : 0 ≤ |rate| / 2).trans h) ht
  calc |Real.sin (rate * t / 2)| ≤ |rate * t / 2| := Real.abs_sin_le_abs
    _ = |rate| / 2 * t := by rw [abs_div, abs_mul, abs_of_nonneg ht, abs_two]; ring
    _ ≤ lost * t := mul_le_mul_of_nonneg_right h ht
    _ ≤ Real.sinh (lost * t) := Real.self_le_sinh_iff.mpr h0

/-- **Coherence that goes slower than that leaves some, from the start.** -/
theorem soon {rate lost : ℝ} (h : lost < |rate| / 2) : ∃ T > 0, ∀ t, 0 < t → t < T → 0 < known (rate * t) (Real.exp (-(lost * t))) := by
  -- at the start the sine climbs faster than the sinh
  let f : ℝ → ℝ := fun t => Real.sin (|rate| * t / 2) - Real.sinh (lost * t)
  have hf : HasDerivAt f (|rate| / 2 - lost) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => |rate| * t / 2) (|rate| / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul |rate|).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => lost * t) lost 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul lost
    exact (h1.sin.sub h2.sinh).congr_deriv (by simp)
  have hs := (hasDerivAt_iff_tendsto_slope.mp hf).eventually (lt_mem_nhds (sub_pos.mpr h))
  obtain ⟨T, hT, hb⟩ := Metric.mem_nhdsWithin_iff.mp hs
  refine ⟨T, hT, fun t ht0 htT => ?_⟩
  have h0 : 0 < slope f 0 t := hb ⟨by simpa [abs_of_pos ht0] using htT, by simpa using ht0.ne'⟩
  have h1 : 0 < f t := by
    rw [slope_def_field] at h0
    have h2 : f 0 = 0 := by simp [f]
    rw [h2, sub_zero, sub_zero] at h0
    exact (div_pos_iff_of_pos_right ht0).mp h0
  rw [entangles_iff]
  have h3 : |Real.sin (rate * t / 2)| = |Real.sin (|rate| * t / 2)| := by
    rcases abs_cases rate with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    rw [show -rate * t / 2 = -(rate * t / 2) by ring, Real.sin_neg, abs_neg]
  rw [h3]
  have := le_abs_self (Real.sin (|rate| * t / 2))
  simp only [f] at h1
  linarith

end QMKitChecks.Gravity
