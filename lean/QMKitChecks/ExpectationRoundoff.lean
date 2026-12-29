import QMKitChecks.Expectation
import QMKitChecks.Levels

/-!
# Rounding in the two loops of `density.expect`

Assume the scalar operations satisfy `Levels.Rounds`, with relative error u
and absolute allowance η, and that every result is finite. This includes
each real product within a complex product and each component of an addition.
The two bounds compare against exact arithmetic on the supplied inputs.
Errors already present in those inputs are treated in `Expectation`.
-/

noncomputable section
namespace QMKitChecks.ExpectationRoundoff
open QMKitChecks.Expectation
open Finset
open scoped ComplexConjugate

variable {u η Ω : ℝ} {fl : ℝ → EReal}

/-- The real part or the imaginary part of one complex product.
The sign is applied to the rounded product, as in the JavaScript loops. -/
def component (fl : ℝ → EReal) (s p q r : ℝ) : Prop :=
  ∃ a b : ℝ, fl p = a ∧ fl q = b ∧ fl (a + s*b) = r

/-- Sign +1 for x y, sign -1 for conj(x) y. -/
def product (fl : ℝ → EReal) (s : ℝ) (x y z : ℂ) : Prop :=
  component fl (-s) (x.re*y.re) (x.im*y.im) z.re ∧
  component fl s (x.re*y.im) (x.im*y.re) z.im

/-- Two rounded scalar additions. -/
def plus (fl : ℝ → EReal) (x y z : ℂ) : Prop :=
  fl (x.re+y.re) = z.re ∧ fl (x.im+y.im) = z.im

/-- Each list element is added to the previous rounded total. -/
inductive Adds (fl : ℝ → EReal) : ℂ → List ℂ → ℂ → Prop where
  | nil (x : ℂ) : Adds fl x [] x
  | cons {x y z out : ℂ} {l : List ℂ} :
      plus fl x y z → Adds fl z l out → Adds fl x (y :: l) out

private lemma component_error (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u)
    {p q s r M : ℝ} (hs : |s| = 1) (hm : |p| + |q| ≤ M) (h : component fl s p q r) :
    |r - (p + s*q)| ≤ (2*u+u^2)*M + (3+2*u)*η := by
  obtain ⟨a,b,hp,hq,hf⟩ := h
  have e : |a+s*b - (p+s*q)| ≤ u*M+2*η := by
    rw [show a+s*b - (p+s*q) = a-p + s*(b-q) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, hs, one_mul]
    nlinarith [hr.near _ _ hp,hr.near _ _ hq,mul_le_mul_of_nonneg_left hm hu]
  have k : |a+s*b| ≤ (M+(u*M+2*η)) := by
    have t := abs_add_le (a+s*b-(p+s*q)) (p+s*q)
    rw [sub_add_cancel] at t
    have w := abs_add_le p (s*q)
    rw [abs_mul,hs,one_mul] at w
    linarith
  apply (abs_sub_le _ (a+s*b) _).trans
  linarith [hr.near _ _ hf,mul_le_mul_of_nonneg_left k hu]

private lemma pair_le {a b c d X Y : ℝ} (hx : X^2 = a^2+b^2) (hy : Y^2 = c^2+d^2)
    (x : 0 ≤ X) (y : 0 ≤ Y) : |a*c|+|b*d| ≤ X*Y := by
  rw [abs_mul, abs_mul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,hx,hy]
  have h := sq_nonneg (|a| * |d| - |b| * |c|)
  simp only [sub_sq,mul_pow,sq_abs] at h
  simp only [add_sq,mul_pow,sq_abs]
  linarith

def rel (u : ℝ) : ℝ := 4*u + 2*u^2

def floorError (u η : ℝ) : ℝ := (6+4*u)*η

/-- The two components use six real operations in all. -/
theorem product_error_bound (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u)
    {x y z : ℂ} {s : ℝ} (hs : |s| = 1) (h : product fl s x y z) :
    ‖z - (⟨x.re, s*x.im⟩ : ℂ)*y‖ ≤ rel u * ‖x‖ * ‖y‖ + floorError u η := by
  have hn (w : ℂ) : ‖w‖^2 = w.re^2+w.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
  have p := pair_le (hn x) (hn y) (norm_nonneg x) (norm_nonneg y)
  have q := pair_le (hn x) ((hn y).trans (add_comm _ _)) (norm_nonneg x) (norm_nonneg y)
  have a := component_error hr hu ((abs_neg s).trans hs) p h.1
  have b := component_error hr hu hs q h.2
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
  rw [show x.re*y.re-s*x.im*y.im = x.re*y.re + -s*(x.im*y.im) by ring,
      show x.re*y.im+s*x.im*y.re = x.re*y.im+s*(x.im*y.re) by ring]
  unfold rel floorError
  linarith

private lemma plus_error (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u)
    {x y z : ℂ} (h : plus fl x y z) :
    ‖z - (x+y)‖ ≤ 2*u*(‖x‖+‖y‖) + 2*η := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have a : |x.re+y.re| ≤ ‖x‖ + ‖y‖ :=
    (Complex.abs_re_le_norm (x+y)).trans (norm_add_le _ _)
  have b : |x.im+y.im| ≤ ‖x‖ + ‖y‖ :=
    (Complex.abs_im_le_norm (x+y)).trans (norm_add_le _ _)
  simp only [Complex.sub_re, Complex.sub_im,Complex.add_re,Complex.add_im]
  linarith [hr.near _ _ h.1,hr.near _ _ h.2,
    mul_le_mul_of_nonneg_left a hu,mul_le_mul_of_nonneg_left b hu]

/-- Growth allowed over m additions, including adding to zero. -/
def growth (u : ℝ) (m : ℕ) := (1+2*u)^m

private lemma one_le_growth (hu : 0 ≤ u) (m : ℕ) : 1 ≤ growth u m :=
  one_le_pow₀ (by linarith)

/-- Successive additions on the rounded running total. The bound uses
the sum of absolute values and can be used even when the exact sum is zero. -/
theorem Adds.error (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u) (he : 0 ≤ η)
    {x out : ℂ} {l : List ℂ} (h : Adds fl x l out) :
    ‖out - (x + l.sum)‖ ≤ (growth u l.length - 1) * (‖x‖ + (l.map (‖·‖)).sum) +
      growth u l.length * (l.length : ℝ) * (2*η) := by
  induction h with
  | nil x => simp [growth]
  | @cons x y z out l hstep _ ih =>
    let G := growth u l.length
    have hg : 1 ≤ G := one_le_growth hu _
    have s := plus_error hr hu hstep
    have a : ‖z‖ ≤ (1+2*u)*(‖x‖+‖y‖) + 2*η := by
      linarith [norm_sub_norm_le z (x+y), norm_add_le x y]
    have b : 0 ≤ (l.map (‖·‖)).sum := by
      apply List.sum_nonneg
      intro t ht
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp ht
      exact norm_nonneg _
    have step : growth u (l.length+1) = G*(1+2*u) := pow_succ _ _
    simp only [List.sum_cons,List.map_cons,List.length_cons,step,Nat.cast_add,Nat.cast_one]
    rw [← add_assoc x, show out - (x + y + l.sum) = out - (z + l.sum) + (z - (x+y)) by ring]
    refine ((norm_add_le _ _).trans (add_le_add ih s)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hg)
    have h₂ := mul_nonneg (mul_nonneg (zero_le_one.trans hg) hu) b
    have h₃ := mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hg) hu)
      (show 0 ≤ (l.length : ℝ) + 1 by positivity)) he
    change (G - 1) * _ + G * _ * _ + _ ≤ _
    linarith only [h₁,h₂,h₃]

variable {n : ℕ}

/-- Row order in both JavaScript loops. -/
def rows {α : Type} (f : Fin n → Fin n → α) : List α :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (f i)

private lemma rows_sum {α : Type} [AddCommMonoid α] (f : Fin n → Fin n → α) :
    (rows f).sum = ∑ i, ∑ j, f i j := by
  have eq (l : List (Fin n)) : (l.flatMap fun i => (List.finRange n).map (f i)).sum =
      (l.map fun i => ∑ j, f i j).sum := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.sum_append, ih, ← List.ofFn_eq_map, List.sum_ofFn]
      simp
  rw [rows, eq, ← List.ofFn_eq_map, List.sum_ofFn]

private lemma rows_length (f : Fin n → Fin n → ℂ) : (rows f).length = n^2 := by
  simp [rows,List.length_flatMap,pow_two]

private lemma rows_norm (f : Fin n → Fin n → ℂ) :
    ((rows f).map (‖·‖)).sum = ∑ i, ∑ j, ‖f i j‖ := by
  rw [← rows_sum (fun i j => ‖f i j‖)]
  simp [rows,List.map_flatMap,Function.comp_def]

/-- Sum with errors in the terms and in the additions. -/
theorem sum_roundoff (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u) (he : 0 ≤ η)
    {a b : Fin n → Fin n → ℂ} {out : ℂ} {d : Fin n → Fin n → ℝ}
    (hab : ∀ i j, ‖b i j - a i j‖ ≤ d i j) (h : Adds fl 0 (rows b) out) :
    ‖out - ∑ i, ∑ j, a i j‖ ≤
      (growth u (n^2)-1) * ∑ i, ∑ j, ‖a i j‖ +
      growth u (n^2) * ((∑ i, ∑ j, d i j) + (n : ℝ)^2*(2*η)) := by
  have t := h.error hr hu he
  rw [zero_add,rows_sum,rows_length,norm_zero,zero_add,rows_norm,Nat.cast_pow] at t
  have k : (∑ i, ∑ j, ‖b i j‖) ≤ (∑ i, ∑ j, ‖a i j‖) + (∑ i, ∑ j, d i j) := by
    simp only [← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith [norm_sub_norm_le (b i j) (a i j),hab i j]
  have e : ‖(∑ i, ∑ j, b i j) - ∑ i, ∑ j, a i j‖ ≤ ∑ i, ∑ j, d i j := by
    simp only [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => hab i j))
  refine le_trans (show ‖out - ∑ i, ∑ j, a i j‖ ≤ ‖out - ∑ i, ∑ j, b i j‖ +
      ‖(∑ i, ∑ j, b i j) - ∑ i, ∑ j, a i j‖ by simp only [← dist_eq_norm]; exact dist_triangle _ _ _) ?_
  linarith only [t,e,mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (one_le_growth hu (n^2)))]

private lemma ordinary (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u)
    {x y z : ℂ} (h : product fl 1 x y z) :
    ‖z - x*y‖ ≤ rel u * ‖x‖ * ‖y‖ + floorError u η := by
  simpa using product_error_bound hr hu (show |(1:ℝ)| = 1 by norm_num) h

/-- Arithmetic error on a supplied density matrix. The bound uses the sum
of moduli of the unrounded terms and does not require a nonzero trace. -/
theorem matrix_roundoff (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u) (he : 0 ≤ η)
    {ρ A b : Square n} {out : ℂ}
    (hm : ∀ i j, product fl 1 (ρ i j) (A j i) (b i j))
    (h : Adds fl 0 (rows b) out) :
    ‖out - (ρ * A).trace‖ ≤
      (growth u (n^2) * (1+rel u) - 1) * (∑ i, ∑ j, ‖ρ i j‖ * ‖A j i‖) +
        growth u (n^2) * (n : ℝ)^2 * (floorError u η + 2*η) := by
  have a := sum_roundoff hr hu he (a := fun i j => ρ i j * A j i)
    (b := fun i j => b i j) (d := fun i j => rel u * ‖ρ i j‖ * ‖A j i‖ + floorError u η)
    (fun i j => ordinary hr hu (hm i j)) h
  rw [← Plain.expect_trace, Plain.expect]
  refine a.trans (le_of_eq ?_)
  simp only [norm_mul, mul_assoc, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma term_error (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u)
    {x y z p q : ℂ} (hp : product fl (-1) x y p) (hq : product fl 1 z p q) :
    ‖q - z*(conj x * y)‖ ≤ ((1+rel u)^2-1)*(‖z‖*(‖x‖*‖y‖)) +
      floorError u η * ((1+rel u)*‖z‖ + 1) := by
  have a : ‖p - conj x * y‖ ≤ rel u * ‖x‖ * ‖y‖ + floorError u η := by
    have c : (⟨x.re, (-1:ℝ)*x.im⟩ : ℂ) = conj x := by apply Complex.ext <;> simp
    rw [← c]
    exact product_error_bound hr hu (by norm_num) hp
  have b := ordinary hr hu hq
  have h₁ : ‖p‖ ≤ (1+rel u)*(‖x‖*‖y‖)+floorError u η := by
    have f := norm_sub_norm_le p (conj x * y)
    rw [norm_mul,Complex.norm_conj] at f
    linarith
  have h₂ : 0 ≤ rel u := by unfold rel; positivity
  have c : ‖q - z*(conj x * y)‖ ≤ ‖q-z*p‖ + ‖z‖ * ‖p-conj x*y‖ := by
    rw [← norm_mul]
    apply le_trans _ (norm_add_le _ _)
    exact le_of_eq (by congr 1; ring)
  apply c.trans
  linarith only [b, mul_le_mul_of_nonneg_left a (norm_nonneg z),
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg h₂ (norm_nonneg z))]

/-- Arithmetic error on a supplied state vector. The intermediate product
p and each accumulated term b may be rounded differently. The absolute
allowance for p is propagated through the matrix entries. -/
theorem state_roundoff (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u) (he : 0 ≤ η)
    {ψ : Fin n → ℂ} {A p b : Square n} {out : ℂ}
    (hp : ∀ i j, product fl (-1) (ψ i) (ψ j) (p i j))
    (hm : ∀ i j, product fl 1 (A i j) (p i j) (b i j))
    (h : Adds fl 0 (rows b) out) :
    ‖out - Plain.expectState ψ A‖ ≤
      (growth u (n^2) * (1+rel u)^2 - 1) * (∑ i, ∑ j, ‖A i j‖ * (‖ψ i‖ * ‖ψ j‖)) +
      growth u (n^2) * ((floorError u η + 2*η) * (n : ℝ)^2 +
        floorError u η * (1+rel u) * (∑ i, ∑ j, ‖A i j‖)) := by
  have a := sum_roundoff hr hu he (a := fun i j => A i j * (conj (ψ i) * ψ j))
    (b := fun i j => b i j)
    (d := fun i j => ((1+rel u)^2-1)*(‖A i j‖*(‖ψ i‖*‖ψ j‖)) +
      floorError u η * ((1+rel u)*‖A i j‖ + 1))
    (fun i j => term_error hr hu (hp i j) (hm i j)) h
  rw [quadratic]
  refine a.trans (le_of_eq ?_)
  simp only [norm_mul,Complex.norm_conj,sum_add_distrib,← mul_sum,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-! ### Error at small unit roundoff -/

private lemma growth_linear (hu : 0 ≤ u) (m : ℕ) (hs : 4*u*m ≤ 1) :
    growth u m ≤ 1 + 4*u*m := by
  unfold growth
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ] at hs ⊢
    have a : 4*u*m ≤ 1 := by linarith
    rw [pow_succ]
    apply (mul_le_mul_of_nonneg_right (ih a) (show 0 ≤ 1+2*u by positivity)).trans
    linarith only [mul_le_mul_of_nonneg_right a hu]

/-- With m additions and k complex multiplications in any one term, the
relative factor multiplying the sum of moduli is at most 4u(m+2k).
The condition applies to the number of operations, regardless of cancellation. -/
theorem factor_linear (hu : 0 ≤ u) (m k : ℕ) (hs : 4*u*(m+2*(k:ℝ)) ≤ 1) :
    growth u m * (1+rel u)^k - 1 ≤ 4*u*(m+2*(k:ℝ)) := by
  have h : 1 + rel u ≤ (1+2*u)^2 := by unfold rel; nlinarith [sq_nonneg u]
  have a := pow_le_pow_left₀ (show 0 ≤ 1+rel u by unfold rel; positivity) h k
  rw [← pow_mul] at a
  have ht := mul_le_mul_of_nonneg_left a (show 0 ≤ (1+2*u)^m by positivity)
  rw [← pow_add] at ht
  have b : 4*u*((m+2*k : ℕ):ℝ) ≤ 1 := by push_cast; exact hs
  have c := ht.trans (growth_linear hu (m+2*k) b)
  push_cast at c
  exact sub_le_iff_le_add.mpr (c.trans_eq (add_comm _ _))

private lemma small_factors (hu : 0 ≤ u) (he : 0 ≤ η) (m : ℕ)
    (hs : 4*u*((m:ℝ)+2) ≤ 1) :
    growth u m * (floorError u η + 2*η) ≤ 18*η ∧
      growth u m * floorError u η * (1+rel u) ≤ 14*η := by
  have h : 4*u*m ≤ 1 := by linarith
  have hg : growth u m ≤ 2 := by linarith only [growth_linear hu m h, h]
  have hr : growth u m * (1+rel u) ≤ 2 := by
    have f := factor_linear hu m 1 (by simpa using hs)
    simp only [Nat.cast_one,mul_one,pow_one] at f
    linarith only [f,hs]
  have b : floorError u η ≤ 7*η := by
    unfold floorError
    apply mul_le_mul_of_nonneg_right _ he
    linarith [show 0 ≤ 4*u*m by positivity]
  constructor
  · apply (mul_le_mul_of_nonneg_right hg (by unfold floorError; positivity)).trans
    linarith only [b]
  · rw [mul_right_comm]
    apply (mul_le_mul_of_nonneg_right hr (by unfold floorError; positivity)).trans
    linarith only [b]

/-- Error in the matrix branch, with a coefficient linear in the number
of terms and a separate allowance for underflow. -/
theorem matrix_linear (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u) (he : 0 ≤ η)
    (hs : 4*u*((n:ℝ)^2+2) ≤ 1) {ρ A b : Square n} {out : ℂ}
    (hm : ∀ i j, product fl 1 (ρ i j) (A j i) (b i j))
    (h : Adds fl 0 (rows b) out) :
    ‖out - (ρ * A).trace‖ ≤
      4*u*((n:ℝ)^2+2) * (∑ i, ∑ j, ‖ρ i j‖ * ‖A j i‖) + 18*η*(n:ℝ)^2 := by
  apply (matrix_roundoff hr hu he hm h).trans
  have f := factor_linear hu (n^2) 1 (by simpa using hs)
  simp only [Nat.cast_one,Nat.cast_pow,pow_one,mul_one] at f
  refine add_le_add (mul_le_mul_of_nonneg_right f (by positivity)) ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (small_factors hu he (n^2) (by simpa using hs)).1
    (sq_nonneg _)

/-- Error in the state branch. A small first product can lose precision
before multiplication by a large entry of A. -/
theorem state_linear (hr : Levels.Rounds u η Ω fl) (hu : 0 ≤ u) (he : 0 ≤ η)
    (hs : 4*u*((n:ℝ)^2+4) ≤ 1) {ψ : Fin n → ℂ} {A p b : Square n} {out : ℂ}
    (hp : ∀ i j, product fl (-1) (ψ i) (ψ j) (p i j))
    (hm : ∀ i j, product fl 1 (A i j) (p i j) (b i j))
    (h : Adds fl 0 (rows b) out) :
    ‖out - Plain.expectState ψ A‖ ≤
      4*u*((n:ℝ)^2+4) * (∑ i, ∑ j, ‖A i j‖ * (‖ψ i‖ * ‖ψ j‖)) +
      (18*η*(n:ℝ)^2 + 14*η*(∑ i, ∑ j, ‖A i j‖)) := by
  apply (state_roundoff hr hu he hp hm h).trans
  have f := factor_linear hu (n^2) 2 (by norm_num; exact hs)
  push_cast at f
  rw [show (2:ℝ)*2 = 4 by norm_num] at f
  have a := small_factors hu he (n^2) (by push_cast; linarith)
  refine add_le_add (mul_le_mul_of_nonneg_right f (by positivity)) ?_
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right a.1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_right a.2 (by positivity))

end QMKitChecks.ExpectationRoundoff
