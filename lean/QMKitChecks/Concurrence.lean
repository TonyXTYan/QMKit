/-
The number that `demos/parts/gravity.js` works out for two masses joined by gravity is their concurrence.
-/
import QMKitChecks.Gravity

/-!
# How entangled the two masses are

For one pure state `ψ` of two systems with two places each, the concurrence is `2|ψ₀₀ψ₁₁ - ψ₀₁ψ₁₀|` (`conc`): 0 for a product, 1 for a pair that is entangled as much as can be.
A mixed state can be put together from pure ones in many ways, and its concurrence is the least mean that any of them has. That is its definition, and `entanglement` in the code takes
another route: twice the size of what comes out negative in the partial transpose. For the states of the lab the two agree:

* `conc_ge` : no way to put the state together has a mean below `max(0, known)`.
* `conc_reached` : and one of them has just that.
* `not_entangled` : so where `known ≤ 0` the state is a mixture of products, written out with 16 of them. With `Gravity.entangled`, the pair is entangled if and only if `known > 0`, and
  no theorem of Horodecki's is needed.
-/

namespace QMKitChecks.Gravity

open Complex Matrix
open scoped ComplexConjugate

/-- The concurrence of a pure state. -/
noncomputable def conc (ψ : Way → ℂ) : ℝ := 2 * ‖ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)‖

/-! ### No less -/

/-- What a pure state has negative once turned is half its concurrence at most. -/
lemma pure_turned (ψ x : Way → ℂ) : -(conc ψ / 2) * ∑ p, normSq (x p) ≤ (mean (turned fun p q => ψ p * conj (ψ q)) x).re := by
  let N : Fin 2 → Fin 2 → ℂ := fun b d => conj (x (0, b)) * ψ (0, d) + conj (x (1, b)) * ψ (1, d)
  have h1 : (mean (turned fun p q => ψ p * conj (ψ q)) x).re = normSq (N 0 0) + normSq (N 1 1) + 2 * (N 0 1 * conj (N 1 0)).re := by
    simp only [mean, turned, Fintype.sum_prod_type, Fin.sum_univ_two, N, normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im, map_add, map_mul]
    ring
  have h2 : N 0 0 * N 1 1 - N 0 1 * N 1 0 = conj (x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0)) * (ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)) := by
    simp only [N, map_sub, map_mul]; ring
  have h3 : ‖N 0 1‖ * ‖N 1 0‖ ≤ ‖N 0 0‖ * ‖N 1 1‖ + ‖x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0)‖ * ‖ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)‖ := by
    rw [← norm_mul, ← norm_mul, ← norm_conj (x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0)), ← norm_mul, ← h2]
    calc ‖N 0 1 * N 1 0‖ = ‖N 0 0 * N 1 1 - (N 0 0 * N 1 1 - N 0 1 * N 1 0)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
  have h4 : -(‖N 0 1‖ * ‖N 1 0‖) ≤ (N 0 1 * conj (N 1 0)).re := by
    have := (abs_le.mp (Complex.abs_re_le_norm (N 0 1 * conj (N 1 0)))).1
    rwa [norm_mul, norm_conj] at this
  have h5 : 2 * ‖x (0, 0) * x (1, 1) - x (0, 1) * x (1, 0)‖ ≤ ∑ p, normSq (x p) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, normSq_eq_norm_sq]
    have := norm_sub_le (x (0, 0) * x (1, 1)) (x (0, 1) * x (1, 0))
    rw [norm_mul, norm_mul] at this
    nlinarith [sq_nonneg (‖x (0, 0)‖ - ‖x (1, 1)‖), sq_nonneg (‖x (0, 1)‖ - ‖x (1, 0)‖)]
  have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg (ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)))
  rw [h1, normSq_eq_norm_sq, normSq_eq_norm_sq, conc]
  nlinarith [sq_nonneg (‖N 0 0‖ - ‖N 1 1‖)]

/-- **No way to put the pair's state together from pure ones is less entangled on average than `known`.** -/
theorem conc_ge (φ : Way → ℝ) (keep : ℝ) {κ : Type*} (s : Finset κ) {w : κ → ℝ} (hw : ∀ k ∈ s, 0 ≤ w k) (ψ : κ → Way → ℂ)
    (h : pair φ keep = fun p q => ∑ k ∈ s, w k * (ψ k p * conj (ψ k q))) : max 0 (known (joint φ) keep) ≤ ∑ k ∈ s, w k * conc (ψ k) := by
  have h0 : ∀ k, 0 ≤ conc (ψ k) := fun k => by rw [conc]; positivity
  refine max_le (Finset.sum_nonneg fun k hk => mul_nonneg (hw k hk) (h0 k)) ?_
  obtain ⟨x, hx1, hx⟩ := turned_least φ keep
  have e : mean (turned (pair φ keep)) x = ∑ k ∈ s, (w k : ℂ) * mean (turned fun p q => ψ k p * conj (ψ k q)) x := by
    rw [h]
    simp only [mean, turned, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => by ring
  have e' := congrArg re e
  rw [hx, ofReal_re, re_sum] at e'
  have : ∑ k ∈ s, -(w k * conc (ψ k)) / 2 ≤ ∑ k ∈ s, ((w k : ℂ) * mean (turned fun p q => ψ k p * conj (ψ k q)) x).re := by
    refine Finset.sum_le_sum fun k hk => ?_
    have h1 := pure_turned (ψ k) x
    rw [hx1, mul_one] at h1
    rw [re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left h1 (hw k hk)
    linarith
  have e2 : ∑ k ∈ s, -(w k * conc (ψ k)) / 2 = -(1 / 2) * ∑ k ∈ s, w k * conc (ψ k) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [← e', e2] at this
  linarith

/-! ### And no more -/

/-- `±1`. -/
def sg (i : Fin 2) : ℝ := if i = 0 then 1 else -1

lemma sg_sq (i : Fin 2) : sg i * sg i = 1 := by fin_cases i <;> simp [sg]

/-- All the states that are needed: each place as likely as the others, `C` the coherence of one mass, `S` what the phase makes of it, `T` that of both together. -/
noncomputable def sheet (C S T : ℝ) (p q : Way) : ℂ :=
  1 / 4 * (if p.1 = q.1 then if p.2 = q.2 then 1 else C + sg p.1 * sg p.2 * S * I else if p.2 = q.2 then C + sg p.1 * sg p.2 * S * I else T)

/-- The phases that one mass has by itself. -/
noncomputable def ownA (φ : Way → ℝ) (a : Fin 2) : ℝ := if a = 0 then 0 else φ (1, 0) - φ (0, 0) + joint φ / 2
noncomputable def ownB (φ : Way → ℝ) (b : Fin 2) : ℝ := if b = 0 then 0 else φ (0, 1) - φ (0, 0) + joint φ / 2

/-- The pair's state is a sheet but for them. -/
lemma pair_sheet (φ : Way → ℝ) (keep : ℝ) (p q : Way) :
    pair φ keep p q = cexp (ownA φ p.1 * I) * cexp (ownB φ p.2 * I) * sheet (keep * Real.cos (joint φ / 2)) (keep * Real.sin (joint φ / 2)) (keep ^ 2) p q
      * conj (cexp (ownA φ q.1 * I) * cexp (ownB φ q.2 * I)) := by
  have e1 : ∀ s : ℝ, s * s = 1 → (keep : ℂ) * cexp ((s * (joint φ / 2) : ℝ) * I) = (keep * Real.cos (joint φ / 2) : ℝ) + s * (keep * Real.sin (joint φ / 2) : ℝ) * I := by
    intro s hs
    have : s = 1 ∨ s = -1 := by
      have : (s - 1) * (s + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; linarith
      · right; linarith
    rcases this with rfl | rfl
    · rw [one_mul, exp_mul_I, ← ofReal_cos, ← ofReal_sin]; push_cast; ring
    · rw [neg_one_mul, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  have key : ∀ (r t a b c d : ℝ) (f : ℝ), f = a + b + t - (c + d) → ((r : ℝ) : ℂ) * cexp ((f : ℝ) * I)
      = cexp (a * I) * cexp (b * I) * (r * cexp ((t : ℝ) * I)) * conj (cexp (c * I) * cexp (d * I)) := by
    rintro r t a b c d f rfl
    rw [map_mul, ← exp_conj, ← exp_conj, map_mul, map_mul, conj_I, conj_ofReal, conj_ofReal]
    push_cast
    rw [show ((a : ℂ) + b + t - (c + d)) * I = a * I + b * I + t * I + c * -I + d * -I by ring, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    ring
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have h : sheet (keep * Real.cos (joint φ / 2)) (keep * Real.sin (joint φ / 2)) (keep ^ 2) (a, b) (c, d)
      = (1 / 4 * stays keep a c * stays keep b d : ℝ) * cexp (((if a = c then if b = d then 0 else sg a * sg b * (joint φ / 2)
        else if b = d then sg a * sg b * (joint φ / 2) else 0 : ℝ) : ℝ) * I) := by
    have h1 := e1 (sg a * sg b) (by linear_combination sg_sq a * (sg b * sg b) + sg_sq b)
    unfold sheet stays
    rw [ofReal_mul (sg a) (sg b)] at h1
    split_ifs
    · simp
    · rw [mul_one, ofReal_mul]; push_cast at h1 ⊢; linear_combination (-1 / 4 : ℂ) * h1
    · rw [mul_one, ofReal_mul]; push_cast at h1 ⊢; linear_combination (-1 / 4 : ℂ) * h1
    · simp; ring
  rw [h, pair]
  apply key
  clear h key e1
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [ownA, ownB, joint, sg] <;> ring

section parts
variable {X R P Q : ℝ}

/-- A mass with the coherence `±X`, and the rest of its arrow across, `±R`. -/
noncomputable def across (X R : ℝ) (e h a : Fin 2) : ℂ := (√(1 / 2) : ℝ) * if a = 0 then 1 else sg e * X + sg h * R * I
/-- The same with the rest along: more in one place than in the other. `P² = (1 + R)/2`, `Q² = (1 - R)/2`. -/
noncomputable def along (P Q : ℝ) (e h a : Fin 2) : ℂ := if a = 0 then (if h = 0 then (P : ℂ) else Q) else sg e * (if h = 0 then (Q : ℂ) else P)

lemma across_matrix (hR : X ^ 2 + R ^ 2 = 1) (e h a c : Fin 2) :
    across X R e h a * conj (across X R e h c) = 1 / 2 * if a = c then 1 else sg e * X - sg a * sg h * R * I := by
  have h2 : ((√(1 / 2) : ℝ) : ℂ) * ((√(1 / 2) : ℝ) : ℂ) = 1 / 2 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rw [← ofReal_mul, this]; push_cast; ring
  have hR' : (X : ℂ) ^ 2 + (R : ℂ) ^ 2 = 1 := by exact_mod_cast hR
  have he : ((sg e : ℝ) : ℂ) * sg e = 1 := by exact_mod_cast sg_sq e
  have hh : ((sg h : ℝ) : ℂ) * sg h = 1 := by exact_mod_cast sg_sq h
  unfold across
  fin_cases a <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ite_true, one_ne_zero, zero_ne_one, ite_false, map_mul, map_add, conj_ofReal, conj_I, map_one, sg, ofReal_one, ofReal_neg]
  · linear_combination h2
  · change _ * _ * (_ * ((sg e : ℂ) * X + (sg h : ℂ) * R * -I)) = 1 / 2 * ((sg e : ℂ) * X - 1 * (sg h : ℂ) * R * I)
    linear_combination ((sg e : ℂ) * X - (sg h : ℂ) * R * I) * h2
  · change _ * ((sg e : ℂ) * X + (sg h : ℂ) * R * I) * (_ * 1) = 1 / 2 * ((sg e : ℂ) * X - -1 * (sg h : ℂ) * R * I)
    linear_combination ((sg e : ℂ) * X + (sg h : ℂ) * R * I) * h2
  · change _ * ((sg e : ℂ) * X + (sg h : ℂ) * R * I) * (_ * ((sg e : ℂ) * X + (sg h : ℂ) * R * -I)) = 1 / 2 * 1
    linear_combination (((sg e : ℂ) * X) ^ 2 - ((sg h : ℂ) * R * I) ^ 2) * h2 + 1 / 2 * X ^ 2 * he + 1 / 2 * R ^ 2 * hh + 1 / 2 * hR'
      - 1 / 2 * ((sg h : ℂ) * R) ^ 2 * I_sq

lemma along_matrix (hP : P * P = (1 + R) / 2) (hQ : Q * Q = (1 - R) / 2) (hPQ : P * Q = X / 2) (e h a c : Fin 2) :
    along P Q e h a * conj (along P Q e h c) = 1 / 2 * if a = c then (1 + sg a * sg h * R : ℂ) else sg e * X := by
  have hP' : (P : ℂ) * P = (1 + R) / 2 := by exact_mod_cast hP
  have hQ' : (Q : ℂ) * Q = (1 - R) / 2 := by exact_mod_cast hQ
  have hPQ' : (P : ℂ) * Q = X / 2 := by exact_mod_cast hPQ
  unfold along
  fin_cases a <;> fin_cases c <;> fin_cases h <;> fin_cases e <;>
    simp [sg] <;> first | linear_combination hP' | linear_combination hQ' | linear_combination hPQ'

/-- A pure state with `C = ±C₀`, `S = S₀` and `T = 1`. -/
noncomputable def tied (C S : ℝ) (e : Fin 2) (p : Way) : ℂ := 1 / 2 * if p.1 = p.2 then 1 else sg e * C - S * I

lemma tied_matrix {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) (e : Fin 2) (p q : Way) : tied C S e p * conj (tied C S e q) = sheet (sg e * C) S 1 p q := by
  have h' : (C : ℂ) ^ 2 + (S : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  unfold tied sheet
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> simp [sg, h2] <;>
    first | linear_combination (1 / 4 : ℂ) * h' - 1 / 4 * (S : ℂ) ^ 2 * I_sq | ring

lemma tied_conc {C S : ℝ} (h : C ^ 2 + S ^ 2 = 1) (e : Fin 2) : conc (tied C S e) = |S| := by
  have h' : (C : ℂ) ^ 2 + (S : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have he : ((sg e : ℝ) : ℂ) * sg e = 1 := by exact_mod_cast sg_sq e
  have e1 : tied C S e (0, 0) * tied C S e (1, 1) - tied C S e (0, 1) * tied C S e (1, 0) = ((1 / 2 * S : ℝ) : ℂ) * (S + (sg e * C : ℝ) * I) := by
    simp only [tied, Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false]
    push_cast
    linear_combination (-1 / 4 : ℂ) * h' - 1 / 4 * (C : ℂ) ^ 2 * he - 1 / 4 * (S : ℂ) ^ 2 * I_sq
  have e2 : ‖(S + (sg e * C : ℝ) * I : ℂ)‖ = 1 := by
    rw [norm_def, normSq_add_mul_I, show S ^ 2 + (sg e * C) ^ 2 = 1 by linear_combination C ^ 2 * sg_sq e + h, Real.sqrt_one]
  rw [conc, e1, norm_mul, e2, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring

end parts

/-- Which state of the mixture: the sign of its coherence, and either the tied one or one of eight products. -/
abbrev Which := Fin 2 × Option (Fin 2 × Fin 2 × Fin 2)

/-- Their weights. -/
noncomputable def weight (w ν τ : ℝ) : Which → ℝ
  | (e, none) => (1 + sg e * ν) / 2 * w
  | (e, some (_, h, h')) => (1 + sg e * ν) / 2 * (1 - w) * ((1 + sg h * sg h' * τ) / 8)

/-- And the states. In a product one arrow points across where the other points along. -/
noncomputable def member (C S X R P Q : ℝ) : Which → Way → ℂ
  | (e, none) => tied C S e
  | (e, some (j, h, h')) => fun p => if j = 0 then across X R e h p.1 * along P Q e h' p.2 else along P Q e h p.1 * across X R e h' p.2

lemma member_conc {C S X R P Q : ℝ} (e : Fin 2) (x : Fin 2 × Fin 2 × Fin 2) : conc (member C S X R P Q (e, some x)) = 0 := by
  obtain ⟨j, h, h'⟩ := x
  rw [conc, member]
  split_ifs
  all_goals
    rw [mul_eq_zero, norm_eq_zero]; right; ring

/-- **The mixture.** -/
lemma mixture {w ν τ C S X R P Q : ℝ} (hCS : C ^ 2 + S ^ 2 = 1) (hR : X ^ 2 + R ^ 2 = 1) (hP : P * P = (1 + R) / 2) (hQ : Q * Q = (1 - R) / 2) (hPQ : P * Q = X / 2)
    (p q : Way) : ∑ k : Which, (weight w ν τ k : ℂ) * (member C S X R P Q k p * conj (member C S X R P Q k q))
      = sheet (ν * (w * C + (1 - w) * X)) (w * S - (1 - w) * τ * R ^ 2 / 2) (w + (1 - w) * X ^ 2) p q := by
  have hR' : (X : ℂ) ^ 2 + (R : ℂ) ^ 2 = 1 := by exact_mod_cast hR
  have pr : ∀ e j h h', member C S X R P Q (e, some (j, h, h')) p * conj (member C S X R P Q (e, some (j, h, h')) q)
      = if j = 0 then (across X R e h p.1 * conj (across X R e h q.1)) * (along P Q e h' p.2 * conj (along P Q e h' q.2))
        else (along P Q e h p.1 * conj (along P Q e h q.1)) * (across X R e h' p.2 * conj (across X R e h' q.2)) := by
    intro e j h h'
    simp only [member]
    split_ifs <;> simp only [map_mul] <;> ring
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_option, pr, across_matrix hR, along_matrix hP hQ hPQ]
  simp only [member, tied_matrix hCS, weight, Fintype.sum_prod_type, Fin.sum_univ_two]
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  unfold sheet
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [sg] <;> ring

/-- The phases of the masses' own put on, which changes no concurrence. -/
lemma conc_own (φ : Way → ℝ) (ψ : Way → ℂ) : conc (fun p => cexp (ownA φ p.1 * I) * cexp (ownB φ p.2 * I) * ψ p) = conc ψ := by
  rw [conc, conc]
  congr 1
  have : cexp (ownA φ 0 * I) * cexp (ownB φ 0 * I) * ψ (0, 0) * (cexp (ownA φ 1 * I) * cexp (ownB φ 1 * I) * ψ (1, 1))
      - cexp (ownA φ 0 * I) * cexp (ownB φ 1 * I) * ψ (0, 1) * (cexp (ownA φ 1 * I) * cexp (ownB φ 0 * I) * ψ (1, 0))
      = cexp (ownA φ 0 * I) * cexp (ownB φ 0 * I) * cexp (ownA φ 1 * I) * cexp (ownB φ 1 * I) * (ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0)) := by ring
  simp only
  rw [this, norm_mul, norm_mul, norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]
  ring

/-- What the numbers of a mixture have to do. -/
structure Fits (keep Φ w ν τ C S X : ℝ) : Prop where
  w0 : 0 ≤ w
  w1 : w ≤ 1
  ν1 : |ν| ≤ 1
  τ1 : |τ| ≤ 1
  X0 : 0 ≤ X
  X1 : X ≤ 1
  unit : C ^ 2 + S ^ 2 = 1
  one : ν * (w * C + (1 - w) * X) = keep * Real.cos (Φ / 2)
  phase : w * S - (1 - w) * τ * (1 - X ^ 2) / 2 = keep * Real.sin (Φ / 2)
  both : w + (1 - w) * X ^ 2 = keep ^ 2

lemma weight_nonneg {keep Φ w ν τ C S X : ℝ} (f : Fits keep Φ w ν τ C S X) (k : Which) : 0 ≤ weight w ν τ k := by
  have hν := abs_le.mp f.ν1
  have hτ := abs_le.mp f.τ1
  have h1 : ∀ e, 0 ≤ (1 + sg e * ν) / 2 := fun e => by fin_cases e <;> simp [sg] <;> linarith
  have h2 : ∀ h h', 0 ≤ (1 + sg h * sg h' * τ) / 8 := fun h h' => by fin_cases h <;> fin_cases h' <;> simp [sg] <;> linarith
  obtain ⟨e, _ | ⟨j, h, h'⟩⟩ := k
  · exact mul_nonneg (h1 e) f.w0
  · exact mul_nonneg (mul_nonneg (h1 e) (by linarith [f.w1])) (h2 h h')

/-- With such numbers the pair's state is the mixture, and its mean concurrence is `w|S|`. -/
lemma fits_mixture {φ : Way → ℝ} {keep w ν τ C S X : ℝ} (f : Fits keep (joint φ) w ν τ C S X) :
    ∃ ψ : Which → Way → ℂ, (pair φ keep = fun p q => ∑ k, (weight w ν τ k : ℂ) * (ψ k p * conj (ψ k q))) ∧ ∑ k, weight w ν τ k * conc (ψ k) = w * |S| ∧
      ∀ e x, ∃ a b : Fin 2 → ℂ, ∀ p, ψ (e, some x) p = a p.1 * b p.2 := by
  set R := √(1 - X ^ 2) with hRdef
  have hX2 : X ^ 2 ≤ 1 := by nlinarith [f.X0, f.X1]
  have hRsq : R ^ 2 = 1 - X ^ 2 := Real.sq_sqrt (by linarith)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR1 : R ≤ 1 := by nlinarith [sq_nonneg X]
  have hP : √((1 + R) / 2) * √((1 + R) / 2) = (1 + R) / 2 := Real.mul_self_sqrt (by linarith)
  have hQ : √((1 - R) / 2) * √((1 - R) / 2) = (1 - R) / 2 := Real.mul_self_sqrt (by linarith)
  have hPQ : √((1 + R) / 2) * √((1 - R) / 2) = X / 2 := by
    rw [← Real.sqrt_mul (by linarith), show (1 + R) / 2 * ((1 - R) / 2) = (X / 2) ^ 2 by linear_combination (-1 / 4 : ℝ) * hRsq, Real.sqrt_sq (by linarith [f.X0])]
  set P := √((1 + R) / 2)
  set Q := √((1 - R) / 2)
  refine ⟨fun k p => cexp (ownA φ p.1 * I) * cexp (ownB φ p.2 * I) * member C S X R P Q k p, ?_, ?_, ?_⟩
  · funext p q
    have h := mixture (w := w) (ν := ν) (τ := τ) f.unit (by rw [hRsq]; ring) hP hQ hPQ p q
    rw [hRsq, f.one, f.phase, f.both] at h
    rw [pair_sheet, ← h, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul]; ring
  · simp only [conc_own]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_option, member_conc, mul_zero, Finset.sum_const_zero, add_zero]
    simp only [member, tied_conc f.unit, weight, Fin.sum_univ_two, sg]
    simp; ring
  · rintro e ⟨j, h, h'⟩
    by_cases hj : j = 0
    · exact ⟨fun a => cexp (ownA φ a * I) * across X R e h a, fun b => cexp (ownB φ b * I) * along P Q e h' b, fun p => by simp only [member, hj, ite_true]; ring⟩
    · exact ⟨fun a => cexp (ownA φ a * I) * along P Q e h a, fun b => cexp (ownB φ b * I) * across X R e h' b, fun p => by simp only [member, hj, ite_false]; ring⟩

lemma sin_cos_keep (keep Φ : ℝ) : (keep * Real.cos (Φ / 2)) ^ 2 + (keep * Real.sin (Φ / 2)) ^ 2 = keep ^ 2 := by
  linear_combination keep ^ 2 * Real.sin_sq_add_cos_sq (Φ / 2)

/-- Where `known ≤ 0` products are enough. -/
lemma fits_low {keep Φ : ℝ} (h0 : 0 ≤ keep) (h1 : keep ≤ 1) (h : known Φ keep ≤ 0) : ∃ τ, Fits keep Φ 0 (Real.cos (Φ / 2)) τ 1 0 keep := by
  rw [known] at h
  refine ⟨-(2 * (keep * Real.sin (Φ / 2)) / (1 - keep ^ 2)), le_rfl, zero_le_one, Real.abs_cos_le_one _, ?_, h0, h1, by norm_num, by ring, ?_, by ring⟩
  · rcases eq_or_lt_of_le h1 with rfl | hk
    · norm_num
    · have hd : 0 < 1 - keep ^ 2 := by nlinarith
      rw [abs_neg, abs_div, abs_of_pos hd, div_le_one hd, abs_mul, abs_mul, abs_two, abs_of_nonneg h0]; linarith
  · rcases eq_or_lt_of_le h1 with rfl | hk
    · have : Real.sin (Φ / 2) = 0 := by
        have : |Real.sin (Φ / 2)| ≤ 0 := by linarith
        exact abs_nonpos_iff.mp this
      rw [this]; norm_num
    · have hd : 1 - keep ^ 2 ≠ 0 := by nlinarith
      field_simp; ring

set_option maxHeartbeats 1000000 in
/-- Where it is above 0, with just as much of the tied ones as must be. -/
lemma fits_high {keep Φ : ℝ} (h0 : 0 ≤ keep) (h1 : keep ≤ 1) (h : 0 < known Φ keep) : ∃ w ν τ C S X, Fits keep Φ w ν τ C S X ∧ w * |S| = known Φ keep := by
  set k := known Φ keep with hk
  set d := (1 - keep ^ 2) / 2 with hd
  set s := keep * Real.sin (Φ / 2) with hs
  set c := keep * Real.cos (Φ / 2) with hc
  have hcs : c ^ 2 + s ^ 2 = keep ^ 2 := sin_cos_keep keep Φ
  have hks : k = |s| - d := by rw [hk, known, hs, abs_mul, abs_of_nonneg h0]
  have hd0 : 0 ≤ d := by rw [hd]; nlinarith
  set σ := |s| with hσ
  have hσ2 : σ ^ 2 = s ^ 2 := sq_abs s
  have hσ0 : 0 < σ := by linarith
  have hg : keep ^ 2 = 1 - 2 * d := by rw [hd]; ring
  have hσg : σ ≤ keep := by nlinarith [sq_nonneg c]
  have hσd : σ ≤ 1 - d := by nlinarith [sq_nonneg (1 - keep)]
  have hd1 : 0 < 1 - d := by nlinarith
  set q := √((1 - d) ^ 2 - σ ^ 2) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = (1 - d) ^ 2 - σ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hcq : c ^ 2 ≤ q ^ 2 := by nlinarith
  set w := (1 - d) * k / σ with hw
  have hw1 : 1 - w = d * (1 + k) / σ := by rw [hw, hks]; field_simp; ring
  have hk0 : 0 < k := h
  have w0 : 0 < w := by positivity
  have w1 : 0 ≤ 1 - w := by rw [hw1]; positivity
  -- the sign of the phase
  obtain ⟨t, ht, hts⟩ : ∃ t : ℝ, t ^ 2 = 1 ∧ s = t * σ := by
    rcases le_total 0 s with h | h
    · exact ⟨1, by norm_num, by rw [hσ, abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [hσ, abs_of_nonpos h]; ring⟩
  have habs : |t| = 1 := by rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, ht]; norm_num
  let C := q / (1 - d)
  let S := t * σ / (1 - d)
  have hν : ∃ ν : ℝ, |ν| ≤ 1 ∧ ν * q = c := by
    rcases eq_or_lt_of_le hq0 with h | h
    · refine ⟨0, by norm_num, ?_⟩
      rw [← h] at hcq
      have : c = 0 := by nlinarith [sq_nonneg c]
      rw [this, zero_mul]
    · refine ⟨c / q, ?_, by field_simp⟩
      rw [abs_div, abs_of_pos h, div_le_one h]
      exact abs_le_of_sq_le_sq hcq hq0
  obtain ⟨ν, hν1, hνq⟩ := hν
  have hwC : w * C = k * q / σ := by simp only [C, hw]; field_simp
  have hwS : w * S = t * k := by simp only [S, hw]; field_simp
  have hunit : C ^ 2 + S ^ 2 = 1 := by
    simp only [C, S]; rw [div_pow, div_pow, hq2, mul_pow, ht]; field_simp; ring
  have hwS' : w * |S| = k := by
    simp only [S]; rw [abs_div, abs_mul, habs, abs_of_pos hσ0, abs_of_pos hd1, hw]; field_simp
  rcases eq_or_lt_of_le hd0 with hdz | hdp
  · -- nothing lost: the tied ones alone
    have hw' : w = 1 := by linarith [show 1 - w = 0 by rw [hw1, ← hdz]; simp]
    refine ⟨w, ν, 0, C, S, 0, ⟨w0.le, by linarith, hν1, by norm_num, le_rfl, zero_le_one, hunit, ?_, ?_, ?_⟩, hwS'⟩
    · rw [hw', sub_self, zero_mul, add_zero, one_mul]
      simp only [C]; rw [← hdz, sub_zero, div_one, hνq, hc]
    · rw [hwS, hw', hks, ← hdz, ← hs]; linear_combination -hts
    · rw [hw', hg, ← hdz]; ring
  · have hw1p : 0 < 1 - w := by rw [hw1]; positivity
    let X := q / (1 + k)
    have h1k : 0 < 1 + k := by linarith
    have hX2 : X ^ 2 = (1 - d - σ) / (1 + k) := by
      simp only [X]; rw [div_pow, hq2, hks]
      have : 1 + (σ - d) ≠ 0 := by linarith
      field_simp; ring
    have hX0 : 0 ≤ X := by simp only [X]; positivity
    have hX1 : X ^ 2 ≤ 1 := by rw [hX2, div_le_one h1k]; linarith
    have hwX : (1 - w) * X = d * q / σ := by rw [hw1]; simp only [X]; field_simp
    have hwX2 : (1 - w) * X ^ 2 = d * (1 - d - σ) / σ := by rw [hX2, hw1]; field_simp
    refine ⟨w, ν, -t, C, S, X, ⟨w0.le, by linarith, hν1, by rw [abs_neg, habs], hX0, by nlinarith, hunit, ?_, ?_, ?_⟩, hwS'⟩
    · rw [hwC, hwX, ← hc, ← hνq, hks]; field_simp; ring
    · rw [hwS, show (1 - w) * -t * (1 - X ^ 2) / 2 = -t / 2 * ((1 - w) - (1 - w) * X ^ 2) by ring, hwX2, hw1, ← hs, hts, hks]; field_simp; ring
    · rw [hwX2, hg, hw, hks]; field_simp; ring

/-- **One way to put the state together has just `max(0, known)` on average.** With `conc_ge`, that is the concurrence of the pair. -/
theorem conc_reached (φ : Way → ℝ) {keep : ℝ} (h0 : 0 ≤ keep) (h1 : keep ≤ 1) :
    ∃ (w : Which → ℝ) (ψ : Which → Way → ℂ), (∀ k, 0 ≤ w k) ∧ (pair φ keep = fun p q => ∑ k, (w k : ℂ) * (ψ k p * conj (ψ k q))) ∧
      ∑ k, w k * conc (ψ k) = max 0 (known (joint φ) keep) := by
  rcases le_or_gt (known (joint φ) keep) 0 with h | h
  · obtain ⟨τ, f⟩ := fits_low h0 h1 h
    obtain ⟨ψ, h2, h3, -⟩ := fits_mixture f
    exact ⟨_, ψ, weight_nonneg f, h2, by rw [h3, max_eq_left h, zero_mul]⟩
  · obtain ⟨w, ν, τ, C, S, X, f, e⟩ := fits_high h0 h1 h
    obtain ⟨ψ, h2, h3, -⟩ := fits_mixture f
    exact ⟨_, ψ, weight_nonneg f, h2, by rw [h3, e, max_eq_right h.le]⟩

/-- **Where `known ≤ 0` the pair is not entangled**: its state is a mixture of products. -/
theorem not_entangled {φ : Way → ℝ} {keep : ℝ} (h0 : 0 ≤ keep) (h1 : keep ≤ 1) (h : known (joint φ) keep ≤ 0) :
    ∃ (w : Fin 2 × Fin 2 × Fin 2 × Fin 2 → ℝ) (a b : Fin 2 × Fin 2 × Fin 2 × Fin 2 → Fin 2 → ℂ), (∀ k, 0 ≤ w k) ∧
      pair φ keep = fun p q => ∑ k, (w k : ℂ) * (a k p.1 * b k p.2 * (conj (a k q.1) * conj (b k q.2))) := by
  obtain ⟨τ, f⟩ := fits_low h0 h1 h
  obtain ⟨ψ, h2, -, h4⟩ := fits_mixture f
  choose a b hab using h4
  refine ⟨fun k => weight 0 (Real.cos (joint φ / 2)) τ (k.1, some k.2), fun k => a k.1 k.2, fun k => b k.1 k.2, fun k => weight_nonneg f _, ?_⟩
  rw [h2]
  funext p q
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_option]
  simp only [weight, mul_zero, ofReal_zero, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hab, hab, map_mul]

end QMKitChecks.Gravity
