/-
What is measured on two masses that gravity may have entangled, in `demos/parts/gravity.js`.
-/
import QMKitChecks.Gravity
/-!
# The witness

* `witness_known` : for the pair of the lab, with its own phases measured away and the sign that the lab takes, the witness is `−2·known`. So it is below 0 exactly where there is entanglement.
* `witness_product`, `witness_mixture` : no mixture of states in which each mass has a state of its own gets it below 0, for either sign.
* `both_right`, `amplitude_right` : the picture's chance that both masses leave by their upper exits is what the state gives, and without loss it is the square of the amplitude that is drawn.

The Bell test is in `BellTest.lean`, and when the pair is most entangled in `BestMoment.lean`.
-/

namespace QMKitChecks.Witness

open Complex Matrix QMKitChecks.Gravity
open scoped ComplexConjugate

/-! ### The witness -/

section witness

/-- `PAULI.X`. -/
def X : Fin 2 → Fin 2 → ℂ := ![![0, 1], ![1, 0]]
/-- `PAULI.Y`. -/
def Y : Fin 2 → Fin 2 → ℂ := ![![0, -I], ![I, 0]]
/-- `PAULI.Z`. -/
def Z : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, -1]]
/-- `PAULI.I`. -/
def One : Fin 2 → Fin 2 → ℂ := ![![1, 0], ![0, 1]]

/-- `mean(rho, name)`: the real part of the trace of the state times the product. -/
noncomputable def measured (ρ : Way → Way → ℂ) (A B : Fin 2 → Fin 2 → ℂ) : ℝ := (∑ p : Way, ∑ q : Way, ρ p q * (A q.1 p.1 * B q.2 p.2)).re

/-- `witness(means, side)`. -/
noncomputable def witness (ρ : Way → Way → ℂ) (side : ℝ) : ℝ := 1 - measured ρ X X - side * (measured ρ Y Z + measured ρ Z Y)

/-- The four phases of the pair once the own ones are taken off, as `apart` leaves them out: a quarter of the joint phase each. -/
noncomputable def alone (Φ : ℝ) (p : Way) : ℝ := if p.1 = p.2 then Φ / 4 else -(Φ / 4)

/-- What `apart` gives, taken off, leaves just that. -/
theorem apart_right (φ : Way → ℝ) (p : Way) : φ p - (φ p - joint φ / 4 * (if p.1 = p.2 then 1 else -1)) = alone (joint φ) p := by
  rw [alone]; split_ifs <;> ring

/-- The entries of the pair that the products below pick out. -/
lemma pair_entry (Φ keep : ℝ) (p q : Way) : pair (alone Φ) keep p q
    = ((1 / 4 * stays keep p.1 q.1 * stays keep p.2 q.2 * Real.cos (alone Φ p - alone Φ q) : ℝ) : ℂ) + ((1 / 4 * stays keep p.1 q.1 * stays keep p.2 q.2 * Real.sin
        (alone Φ p - alone Φ q) : ℝ) : ℂ) * I := by
  rw [pair, exp_mul_I, ← ofReal_cos, ← ofReal_sin]; push_cast; ring

/-- The means that the lab looks at. -/
theorem means (Φ keep : ℝ) : measured (pair (alone Φ) keep) X X = keep ^ 2 ∧ measured (pair (alone Φ) keep) Y Z = -(keep * Real.sin (Φ / 2))
    ∧ measured (pair (alone Φ) keep) Z Y = -(keep * Real.sin (Φ / 2)) ∧ measured (pair (alone Φ) keep) X One = keep * Real.cos (Φ / 2)
    ∧ measured (pair (alone Φ) keep) One X = keep * Real.cos (Φ / 2) ∧ measured (pair (alone Φ) keep) Y One = 0 ∧ measured (pair (alone Φ) keep) One Y = 0
    ∧ measured (pair (alone Φ) keep) X Y = 0 ∧ measured (pair (alone Φ) keep) Y X = 0 ∧ measured (pair (alone Φ) keep) Y Y = 0 ∧ measured (pair (alone Φ) keep) One One = 1 := by
  have b : -(Φ / 4) - Φ / 4 = -(Φ / 2) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [measured, pair_entry, Fintype.sum_prod_type, Fin.sum_univ_two, X, Y, Z, One, stays, alone, b, -ofReal_mul, -ofReal_cos, -ofReal_sin] <;> ring_nf

/-- **The witness finds the pair exactly where it is entangled.** With the sign that the lab works out beforehand, `−sign(sin(Φ/2))`, it is `−2·known`: below 0 where `known` is above 0, and nowhere
else, however much coherence is lost. -/
theorem witness_known (Φ keep : ℝ) {side : ℝ} (h : side * Real.sin (Φ / 2) = -|Real.sin (Φ / 2)|) : witness (pair (alone Φ) keep) side = -2 * known Φ keep := by
  obtain ⟨xx, yz, zy, -⟩ := means Φ keep
  rw [witness, xx, yz, zy, known]; linear_combination 2 * keep * h

/-- Whatever sign the sine has, one of the two signs of the witness does it. -/
theorem side_right (s : ℝ) : (if 0 < s then (-1 : ℝ) else 1) * s = -|s| := by
  split_ifs with h
  · rw [abs_of_pos h]; ring
  · rw [abs_of_nonpos (not_lt.1 h)]; ring

/-- What one mass gives for a Pauli matrix, in the state `a`. -/
noncomputable def arrow (a : Fin 2 → ℂ) (A : Fin 2 → Fin 2 → ℂ) : ℝ := (∑ i, ∑ j, a i * conj (a j) * A j i).re

lemma arrow_real (a : Fin 2 → ℂ) : (∑ i, ∑ j, a i * conj (a j) * X j i).im = 0 ∧ (∑ i, ∑ j, a i * conj (a j) * Y j i).im = 0 ∧ (∑ i, ∑ j, a i * conj (a j) * Z j i).im = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Fin.sum_univ_two, X, Y, Z] <;> ring

/-- The three together are as long as the state's square. -/
lemma arrow_long (a : Fin 2 → ℂ) : arrow a X ^ 2 + arrow a Y ^ 2 + arrow a Z ^ 2 = (normSq (a 0) + normSq (a 1)) ^ 2 := by
  simp [arrow, Fin.sum_univ_two, X, Y, Z, normSq_apply]; ring

lemma product_mean (a b : Fin 2 → ℂ) (A B : Fin 2 → Fin 2 → ℂ) (hA : (∑ i, ∑ j, a i * conj (a j) * A j i).im = 0) :
    measured (fun p q => a p.1 * b p.2 * conj (a q.1 * b q.2)) A B = arrow a A * arrow b B := by
  have e : ∑ p : Way, ∑ q : Way, a p.1 * b p.2 * conj (a q.1 * b q.2) * (A q.1 p.1 * B q.2 p.2) = (∑ i, ∑ j, a i * conj (a j) * A j i) * ∑ i, ∑ j, b i * conj (b j) * B j i := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, map_mul]; ring
  rw [measured, e, Complex.mul_re, hA, arrow, arrow]; ring

/-- **No product of two states gets the witness below 0**, whichever sign it has. -/
theorem witness_product (a b : Fin 2 → ℂ) (ha : normSq (a 0) + normSq (a 1) = 1) (hb : normSq (b 0) + normSq (b 1) = 1) {side : ℝ} (hs : side = 1 ∨ side = -1) :
    0 ≤ witness (fun p q => a p.1 * b p.2 * conj (a q.1 * b q.2)) side := by
  obtain ⟨x, y, z⟩ := arrow_real a
  have la := arrow_long a; have lb := arrow_long b
  rw [ha] at la; rw [hb] at lb
  rw [witness, product_mean a b X X x, product_mean a b Y Z y, product_mean a b Z Y z]
  rcases hs with rfl | rfl
  · nlinarith [sq_nonneg (arrow a X - arrow b X), sq_nonneg (arrow a Y - arrow b Z), sq_nonneg (arrow a Z - arrow b Y)]
  · nlinarith [sq_nonneg (arrow a X - arrow b X), sq_nonneg (arrow a Y + arrow b Z), sq_nonneg (arrow a Z + arrow b Y)]

lemma mixed_sum {κ ι : Type*} [Fintype ι] (s : Finset κ) (w : κ → ℝ) (f : κ → ι → ι → ℂ) (g : ι → ι → ℂ) :
    (∑ p, ∑ q, (∑ k ∈ s, w k * f k p q) * g p q).re = ∑ k ∈ s, w k * (∑ p, ∑ q, f k p q * g p q).re := by
  have e : ∑ p, ∑ q, (∑ k ∈ s, w k * f k p q) * g p q = ∑ k ∈ s, (w k : ℂ) * ∑ p, ∑ q, f k p q * g p q := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => mul_assoc _ _ _
  rw [e, re_sum]; exact Finset.sum_congr rfl fun k _ => re_ofReal_mul _ _

lemma split_sum {κ : Type*} (s : Finset κ) (w x y z : κ → ℝ) (r : ℝ) :
    ∑ k ∈ s, w k - ∑ k ∈ s, w k * x k - r * (∑ k ∈ s, w k * y k + ∑ k ∈ s, w k * z k) = ∑ k ∈ s, w k * (1 - x k - r * (y k + z k)) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by ring

/-- **Nor does any mixture of them.** -/
theorem witness_mixture {κ : Type*} (s : Finset κ) {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (one : ∑ k ∈ s, w k = 1) (a b : κ → Fin 2 → ℂ) (ha : ∀ k ∈ s, normSq (a k 0)
    + normSq (a k 1) = 1)
    (hb : ∀ k ∈ s, normSq (b k 0) + normSq (b k 1) = 1) {side : ℝ} (hs : side = 1 ∨ side = -1) : 0 ≤ witness (fun p q => ∑ k ∈ s, w k * (a k p.1 * b k p.2 * conj
        (a k q.1 * b k q.2))) side := by
  set f : κ → Way → Way → ℂ := fun k p q => a k p.1 * b k p.2 * conj (a k q.1 * b k q.2) with hf
  have lin (A B : Fin 2 → Fin 2 → ℂ) : measured (fun p q => ∑ k ∈ s, w k * f k p q) A B = ∑ k ∈ s, w k * measured (f k) A B := mixed_sum s w f _
  have e : witness (fun p q => ∑ k ∈ s, w k * f k p q) side = ∑ k ∈ s, w k * witness (f k) side := by
    simp only [witness, lin]; exact (congrArg (fun z => z - _ - _) one.symm).trans (split_sum s w (fun k => measured (f k) X X) (fun k => measured (f k) Y Z)
        (fun k => measured (f k) Z Y) side)
  change 0 ≤ witness (fun p q => ∑ k ∈ s, w k * f k p q) side
  rw [e]
  exact Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (witness_product _ _ (ha k hk) (hb k hk) hs)

/-- The product `cos θ·X + sin θ·Y` that a fringe moved by `θ` measures. -/
noncomputable def fringe (θ : ℝ) (i j : Fin 2) : ℂ := Real.cos θ * X i j + Real.sin θ * Y i j

lemma two_sums {ι : Type*} [Fintype ι] (F G : ι → ι → ℂ) (x y : ℝ) : (∑ p, ∑ q, (x * F p q + y * G p q)).re = x * (∑ p, ∑ q, F p q).re + y * (∑ p, ∑ q, G p q).re := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, add_re, re_ofReal_mul]

lemma measured_left (θ : ℝ) (ρ : Way → Way → ℂ) (B : Fin 2 → Fin 2 → ℂ) : measured ρ (fringe θ) B = Real.cos θ * measured ρ X B + Real.sin θ * measured ρ Y B := by
  refine Eq.trans ?_ (two_sums (fun p q => ρ p q * (X q.1 p.1 * B q.2 p.2)) (fun p q => ρ p q * (Y q.1 p.1 * B q.2 p.2)) _ _)
  exact congrArg re (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [fringe]; ring)

lemma measured_right (θ : ℝ) (ρ : Way → Way → ℂ) (A : Fin 2 → Fin 2 → ℂ) : measured ρ A (fringe θ) = Real.cos θ * measured ρ A X + Real.sin θ * measured ρ A Y := by
  refine Eq.trans ?_ (two_sums (fun p q => ρ p q * (A q.1 p.1 * X q.2 p.2)) (fun p q => ρ p q * (A q.1 p.1 * Y q.2 p.2)) _ _)
  exact congrArg re (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [fringe]; ring)

/-- **`both` is the chance that both masses leave by their upper exits**, a quarter of `1 + A + B + AB` in the state of the pair, for a phase set at each. -/
theorem both_right (Φ keep a b : ℝ) : (measured (pair (alone Φ) keep) One One + measured (pair (alone Φ) keep) (fringe a) One + measured (pair (alone Φ) keep) One (fringe b)
      + measured (pair (alone Φ) keep) (fringe a) (fringe b)) / 4 = (1 + keep * Real.cos (Φ / 2) * (Real.cos a + Real.cos b) + keep * keep * Real.cos a * Real.cos b) / 4 := by
  obtain ⟨xx, -, -, x1, ox, y1, oy, xy, yx, yy, oo⟩ := means Φ keep
  have l := measured_left a; have r := measured_right b
  rw [l, r, r, l, l, xx, x1, ox, y1, oy, xy, yx, yy, oo]; ring

/-- **The amplitude that is drawn has that chance as its square** while nothing is lost. -/
theorem amplitude_right (Φ a b : ℝ) : (Real.cos (Φ / 4) * (Real.cos ((a + b) / 2) / 2 + Real.cos ((a - b) / 2) / 2)) ^ 2 + (Real.sin (Φ / 4) * (Real.cos ((a
    + b) / 2) / 2 - Real.cos ((a - b) / 2) / 2)) ^ 2
    = (1 + Real.cos (Φ / 2) * (Real.cos a + Real.cos b) + Real.cos a * Real.cos b) / 4 := by
  have h1 : Real.cos ((a + b) / 2) = Real.cos (a / 2) * Real.cos (b / 2) - Real.sin (a / 2) * Real.sin (b / 2) := by rw [add_div, Real.cos_add]
  have h2 : Real.cos ((a - b) / 2) = Real.cos (a / 2) * Real.cos (b / 2) + Real.sin (a / 2) * Real.sin (b / 2) := by rw [sub_div, Real.cos_sub]
  have c (x y : ℝ) (h : x = 2 * y) : Real.cos x = 2 * Real.cos y ^ 2 - 1 := by rw [h, Real.cos_two_mul]
  rw [h1, h2, c (Φ / 2) (Φ / 4) (by ring), c a (a / 2) (by ring), c b (b / 2) (by ring)]
  have s (x : ℝ) : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linear_combination Real.sin_sq_add_cos_sq x
  have := s (Φ / 4); have := s (a / 2); have := s (b / 2)
  have e : (Real.sin (Φ / 4) * ((Real.cos (a / 2) * Real.cos (b / 2) - Real.sin (a / 2) * Real.sin (b / 2)) / 2 - (Real.cos (a / 2) * Real.cos (b / 2) + Real.sin
      (a / 2) * Real.sin (b / 2)) / 2)) ^ 2
      = Real.sin (Φ / 4) ^ 2 * Real.sin (a / 2) ^ 2 * Real.sin (b / 2) ^ 2 := by ring
  rw [e, s, s, s]; ring

end witness

end QMKitChecks.Witness
