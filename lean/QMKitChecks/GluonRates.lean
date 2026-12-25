/-
Quarks and gluons that make each other, from the spinors, polarisations and colours of `demos/parts/feynman.js` to the textbook's `|ℳ|²`.
-/
import QMKitChecks.Gluons
import QMKitChecks.Textbook

/-!
# Quarks and gluons that make each other

A gluon's momentum in place of its wave gives 0 only if the other gluon's wave is a real one, so the short sum `−g^μν` over helicities does not work for two gluons at once. Here every
helicity is worked out on its own, about the common middle, with the waves and vertices of the code. In the plane y = 0 all of this is real (`rho`, `lft`, `rgt`), and what comes out is
short.

* `Way.shape`, `Way.waves` : what `along`, `wave` and `pol` give for four momenta without mass, by cosine and sine of half the angle.
* `viaColumn`, `viaRow`, `viaBoson` : the three diagrams of a quark line and two gluons, as `meet` and `travel` do them. `rowOnly_eq` : the same three when a pair comes out.
* `pair_values`, `meet_values`, `make_values` : their numbers for each helicity, put together by the colours `T^dT^c` and `T^cT^d`. Two gluons of one helicity make no quarks.
* `line_colours`, `gluon_colours` : the sums over colours, `16/3 (X² + Y²) − 4/3 XY` and `72 (X² + Y² − XY)`.
* `quarks_and_gluons` : **`q q̄ → g g`, `q g → q g` and `g g → q q̄`**, averaged, for massless quarks at every energy and angle.
* `four_values` : for four gluons only 6 of the 16 choices of helicities give anything.
* `gluons_and_gluons` : **`g g → g g`**, `(9/2) g⁴ [3 − tu/s² − su/t² − st/u²]`.

Quarks have no mass here. That these are all the diagrams is not shown.
-/

namespace QMKitChecks.GluonRates

open Matrix hiding row vec
open Minkowski Spinors Polarisation Traces
open Reactions (rdot collide)
open Complex (I)
open scoped ComplexConjugate Real

/-! ### Waves in the plane of the collision -/

/-- A momentum without mass in the plane y = 0, by cosine `C` and sine `S` of half its angle to z. `e` is `+1` on the side of +x and `−1` on the other. -/
def go (K C S e : ℝ) : Real4 := ![K, e * (K * (2 * S * C)), 0, K * (C ^ 2 - S ^ 2)]

/-- A vector whose y component is imaginary and whose others are real, as all are here. -/
def rho (a : Real4) : Vec := ![a 0, a 1, I * a 2, a 3]

/-- Spinors with one hand and real numbers. -/
def lft (x : Fin 2 → ℝ) : Spin → ℂ := Sum.elim (fun i => (x i : ℂ)) 0
def rgt (x : Fin 2 → ℝ) : Spin → ℂ := Sum.elim 0 fun i => (x i : ℂ)

/-- The two states along such a momentum. -/
def arrow (C S e : ℝ) (h : Bool) : Fin 2 → ℝ := if h then ![C, S * e] else ![-(S * e), C]

/-- The polarisations, without their `1/√2`. -/
def turn (C S e : ℝ) (out h : Bool) : Real4 := ![0, -sgn h * (C ^ 2 - S ^ 2) * e, (if out then 1 else -1) * e, sgn h * (2 * S * C)]

/-- What is asked of these numbers. On the axis the code takes the side of +x. -/
structure Way (K C S e : ℝ) : Prop where
  K0 : 0 < K
  C0 : 0 ≤ C
  S0 : 0 ≤ S
  one : C ^ 2 + S ^ 2 = 1
  side : e = 1 ∨ e = -1 ∧ 0 < S * C

theorem Way.shape {K C S e : ℝ} (w : Way K C S e) :
    size (go K C S e) = K ∧ ch (go K C S e) = C ∧ sh (go K C S e) = S ∧ ex (go K C S e) = e ∧ ey (go K C S e) = 0 ∧ ct (go K C S e) = C ^ 2 - S ^ 2 ∧ st (go K C S e) = 2 * S * C := by
  obtain ⟨K0, C0, S0, one, side⟩ := w
  have e2 : e ^ 2 = 1 := by rcases side with h | h <;> simp [h]
  have z : size (go K C S e) = K := by
    rw [size, show go K C S e 1 ^ 2 + go K C S e 2 ^ 2 + go K C S e 3 ^ 2 = K ^ 2 by
      simp only [go, cons_val]; linear_combination (K * (2 * S * C)) ^ 2 * e2 + K ^ 2 * (C ^ 2 + S ^ 2 + 1) * one, Real.sqrt_sq K0.le]
  have a : across (go K C S e) = K * (2 * S * C) := by
    rw [across, show go K C S e 1 ^ 2 + go K C S e 2 ^ 2 = (K * (2 * S * C)) ^ 2 by simp only [go, cons_val]; linear_combination (K * (2 * S * C)) ^ 2 * e2, Real.sqrt_sq (by positivity)]
  have q : go K C S e 3 / K = C ^ 2 - S ^ 2 := by simp only [go, cons_val]; field_simp
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ch, z, ite_eq_right K0.ne', q, show (1 + (C ^ 2 - S ^ 2)) / 2 = C ^ 2 by linear_combination -one / 2, Real.sqrt_sq C0]
  · rw [sh, z, ite_eq_right K0.ne', q, show (1 - (C ^ 2 - S ^ 2)) / 2 = S ^ 2 by linear_combination -one / 2, Real.sqrt_sq S0]
  · rw [ex, a]
    split_ifs with h
    · rcases side with s | s
      · exact s.symm
      · have := s.2; have := mul_pos K0 s.2; nlinarith
    · rw [div_eq_iff h]; simp [go]
  · rw [ey, a]; split_ifs <;> simp [go]
  · rw [ct, z, ite_eq_right K0.ne', q]
  · rw [st, z, a, ite_eq_right K0.ne']; field_simp

/-- What the code writes for a quark that comes, an antiquark's row, and so on, at such a momentum. -/
theorem Way.waves {K C S e : ℝ} (w : Way K C S e) :
    (u (go K C S e) 0 true = ((√(2 * K) : ℝ) : ℂ) • rgt (arrow C S e true) ∧ u (go K C S e) 0 false = ((√(2 * K) : ℝ) : ℂ) • lft (arrow C S e false))
      ∧ (v (go K C S e) 0 true = ((√(2 * K) : ℝ) : ℂ) • lft (arrow C S e false) ∧ v (go K C S e) 0 false = ((√(2 * K) : ℝ) : ℂ) • rgt (-arrow C S e true))
      ∧ ∀ out h, pol (go K C S e) 0 out (some h) = (r : ℂ) • rho (turn C S e out h) := by
  obtain ⟨z, c, s, x, y, t, t'⟩ := w.shape
  have p : plus (go K C S e) = √(2 * K) := by rw [plus, z]; congr 1; simp [go]; ring
  have m : minus (go K C S e) 0 = 0 := by simp [minus]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun out h => ?_⟩
  · ext i; rcases i with i | i <;> fin_cases i <;> simp [u, halves, m, p, along, rgt, arrow, c, s, x, y]
  · ext i; rcases i with i | i <;> fin_cases i <;> simp [u, halves, m, p, along, lft, arrow, c, s, x, y]
  · ext i; rcases i with i | i <;> fin_cases i <;> simp [v, halves, m, p, along, lft, arrow, c, s, x, y]
  · ext i; rcases i with i | i <;> fin_cases i <;> simp [v, halves, m, p, along, rgt, arrow, c, s, x, y]
  · ext μ; fin_cases μ <;> cases out <;> simp [pol, rho, turn, x, y, t, t'] <;> ring

/-! ### The arithmetic of such waves is real -/

/-- The product of two of them. -/
def rd (a b : Real4) : ℝ := a 0 * b 0 - a 1 * b 1 + a 2 * b 2 - a 3 * b 3

theorem dot_rho (a b : Real4) : dot (rho a) (rho b) = (rd a b : ℝ) := by simp only [dot, rho, rd, cons_val]; push_cast; linear_combination -(a 2 * b 2 : ℂ) * Complex.I_mul_I

theorem rho_add (a b : Real4) : rho (a + b) = rho a + rho b := by ext μ; fin_cases μ <;> simp [rho]; ring
theorem rho_sub (a b : Real4) : rho (a - b) = rho a - rho b := by ext μ; fin_cases μ <;> simp [rho]; ring
theorem rho_neg (a : Real4) : rho (-a) = -rho a := by ext μ; fin_cases μ <;> simp [rho]
theorem vec_go (K C S e : ℝ) : Spinors.vec (go K C S e) = rho (go K C S e) := by ext μ; fin_cases μ <;> simp [Spinors.vec, rho, go]

/-- `V̸` between two hands. -/
def up (a : Real4) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![(a 0 + a 3) * x 0 + (a 1 + a 2) * x 1, (a 1 - a 2) * x 0 + (a 0 - a 3) * x 1]
def down (a : Real4) (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![(a 0 - a 3) * x 0 - (a 1 + a 2) * x 1, -(a 1 - a 2) * x 0 + (a 0 + a 3) * x 1]

theorem turn_twice (z : ℂ) : I * (I * z) = -z := by linear_combination z * Complex.I_mul_I

theorem slash_lft (a : Real4) (x : Fin 2 → ℝ) : slash (rho a) *ᵥ lft x = rgt (up a x) := by
  ext i; rcases i with i | i <;> fin_cases i <;> simp [slash, bar, rho, lft, rgt, up, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, turn_twice, sub_eq_add_neg]
theorem slash_rgt (a : Real4) (x : Fin 2 → ℝ) : slash (rho a) *ᵥ rgt x = lft (down a x) := by
  ext i; rcases i with i | i <;> fin_cases i <;> simp [slash, sig, rho, lft, rgt, down, mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, turn_twice] <;>
    first | (left; ring) | ring

theorem row_lft (x : Fin 2 → ℝ) : row (lft x) = rgt x ∧ row (rgt x) = lft x := by
  constructor <;> ext i <;> rcases i with i | i <;> simp [row, lft, rgt]
theorem row_real (f : ℝ) (w : Spin → ℂ) : row ((f : ℂ) • w) = (f : ℂ) • row w := by ext i; rcases i with i | i <;> simp [row]
theorem lft_dot (x y : Fin 2 → ℝ) : rgt x ⬝ᵥ rgt y = ((x 0 * y 0 + x 1 * y 1 : ℝ) : ℂ) ∧ lft x ⬝ᵥ lft y = ((x 0 * y 0 + x 1 * y 1 : ℝ) : ℂ) ∧ rgt x ⬝ᵥ lft y = 0 ∧ lft x ⬝ᵥ rgt y = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [lft, rgt, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

/-- The currents. -/
def flow (s : ℝ) (x y : Fin 2 → ℝ) : Real4 := ![x 0 * y 0 + x 1 * y 1, s * (x 0 * y 1 + x 1 * y 0), s * (x 1 * y 0 - x 0 * y 1), s * (x 0 * y 0 - x 1 * y 1)]

theorem current_flow (x y : Fin 2 → ℝ) : current 1 1 (rgt x) (lft y) = rho (flow (-1) x y) ∧ current 1 1 (lft x) (rgt y) = rho (flow 1 x y)
    ∧ current 1 1 (rgt x) (rgt y) = 0 ∧ current 1 1 (lft x) (lft y) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [current_eq] <;> ext μ <;> fin_cases μ <;> simp [half, lft, rgt, rho, flow] <;> ring

/-! ### The three ways for a quark line and two gluons -/

/-- The quark meets the gluon `a` first, then `b`: what `meet` and `travel` in the code do from the side of the column, times `−i`. `Q` is the momentum between, and `d` what it is divided by. -/
noncomputable def viaColumn (gs : ℝ) (d : ℂ) (Q a b : Vec) (χ ψ : Spin → ℂ) : ℂ := -I * dot (I • current gs gs χ (travelColumn d Q 0 ((I • (slash a * hand gs gs)) *ᵥ ψ))) b

/-- The same from the side of the row: `a` meets it first. `R` runs into the next vertex, against the arrow. -/
noncomputable def viaRow (gs : ℝ) (d : ℂ) (R a b : Vec) (χ ψ : Spin → ℂ) : ℂ := -I * dot (I • current gs gs (travelRow d R 0 (χ ᵥ* (I • (slash a * hand gs gs)))) ψ) b

/-- The line gives off a gluon with the momentum `P`, which meets the other two. -/
noncomputable def viaBoson (gs : ℝ) (d : ℂ) (P q a b : Vec) (χ ψ : Spin → ℂ) : ℂ := -I * dot (Gluons.meetThree gs P q (travel d P 0 (I • current gs gs χ ψ)) a) b

theorem current_same (c : ℝ) (χ ψ : Spin → ℂ) : current c c χ ψ = (c : ℂ) • current 1 1 χ ψ := by simp [current_eq, smul_add]

theorem viaColumn_eq (gs : ℝ) (d : ℂ) (Q a b : Vec) (χ ψ : Spin → ℂ) : viaColumn gs d Q a b χ ψ = -(gs ^ 2 * d) * (χ ⬝ᵥ (slash b *ᵥ (slash Q *ᵥ (slash a *ᵥ ψ)))) := by
  rw [viaColumn, dot_smul_left, current_dot, travel_column, hand_same]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, mul_smul_comm, smul_mul_assoc, mul_one, smul_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul, mulVec_mulVec, mul_assoc]
  linear_combination -(gs ^ 2 * d * (χ ⬝ᵥ (slash b * (slash Q * slash a)) *ᵥ ψ) : ℂ) * (I * I - 1) * Complex.I_mul_I

theorem viaRow_eq (gs : ℝ) (d : ℂ) (R a b : Vec) (χ ψ : Spin → ℂ) : viaRow gs d R a b χ ψ = -(gs ^ 2 * d) * (χ ⬝ᵥ (slash a *ᵥ (slash (-R) *ᵥ (slash b *ᵥ ψ)))) := by
  rw [viaRow, dot_smul_left, current_dot, travel_row, hand_same]
  simp only [Complex.ofReal_zero, zero_smul, add_zero, mul_smul_comm, mul_one, smul_mulVec, vecMul_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, mulVec_mulVec,
      ← dotProduct_mulVec, mul_assoc]
  linear_combination -(gs ^ 2 * d * (χ ⬝ᵥ (slash a * (slash (-R) * slash b)) *ᵥ ψ) : ℂ) * (I * I - 1) * Complex.I_mul_I

theorem viaBoson_eq (gs : ℝ) (d : ℂ) (P q a b : Vec) (χ ψ : Spin → ℂ) : viaBoson gs d P q a b χ ψ = -I * (gs ^ 2 * d) * Gluons.Gam P q (-(P + q)) (current 1 1 χ ψ) a b := by
  rw [viaBoson, Gluons.meetThree_dot, travel, ite_eq_left rfl, current_same]
  simp only [Gluons.Gam, dot_smul_left, dot_smul_right]
  linear_combination (I * gs ^ 2 * d * (dot (current 1 1 χ ψ) a * dot (P - q) b + dot a b * dot (q - -(P + q)) (current 1 1 χ ψ) + dot b (current 1 1 χ ψ) * dot (-(P
      + q) - P) a) : ℂ) * Complex.I_mul_I

/-- All three are linear in each wave. -/
theorem scale (gs : ℝ) (d x : ℂ) (Q a b : Vec) (f : ℝ) (χ ψ : Spin → ℂ) (q : Vec) :
    viaColumn gs d Q (x • a) (x • b) ((f : ℂ) • χ) ((f : ℂ) • ψ) = f ^ 2 * x ^ 2 * viaColumn gs d Q a b χ ψ
        ∧ viaRow gs d Q (x • a) (x • b) ((f : ℂ) • χ) ((f : ℂ) • ψ) = f ^ 2 * x ^ 2 * viaRow gs d Q a b χ ψ
      ∧ viaBoson gs d Q q (x • a) (x • b) ((f : ℂ) • χ) ((f : ℂ) • ψ) = f ^ 2 * x ^ 2 * viaBoson gs d Q q a b χ ψ := by
  have c : current 1 1 ((f : ℂ) • χ) ((f : ℂ) • ψ) = (f ^ 2 : ℂ) • current 1 1 χ ψ := by
    ext μ; simp only [current, mulVec_smul, dotProduct_smul, smul_dotProduct, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [viaColumn_eq, slash_smul, smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  · simp only [viaRow_eq, slash_smul, smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  · simp only [viaBoson_eq, c, Gluons.Gam, dot_smul_left, dot_smul_right]; ring

/-- `Γ` for real numbers, with the current first, as `viaBoson` has it. -/
def gamR (P q J a b : Real4) : ℝ := rd J a * rd (P - q) b + rd a b * rd (q + (P + q)) J + rd b J * rd (-(P + q) - P) a

theorem gam_rho (P q J a b : Real4) : Gluons.Gam (rho P) (rho q) (-(rho P + rho q)) (rho J) (rho a) (rho b) = (gamR P q J a b : ℝ) := by
  rw [Gluons.Gam, sub_neg_eq_add, ← rho_add, ← rho_neg, ← rho_sub, ← rho_sub, ← rho_add, dot_rho, dot_rho, dot_rho, dot_rho, dot_rho, dot_rho, gamR]; push_cast; rfl

/-- With the colours `T^dT^c` and `T^cT^d` in front, where the third way goes to both, all that is left for a line of the left hand is two real numbers. -/
theorem parts_left (gs d d' d'' : ℝ) (Q R P q a b : Real4) (x y : Fin 2 → ℝ) :
    viaColumn gs d (rho Q) (rho a) (rho b) (rgt x) (lft y) + I * viaBoson gs d'' (rho P) (rho q) (rho a) (rho b) (rgt x) (lft y)
        = (gs ^ 2 * (d'' * gamR P q (flow (-1) x y) a b - d * (x ⬝ᵥ up b (down Q (up a y)))) : ℝ)
      ∧ viaRow gs d' (rho R) (rho a) (rho b) (rgt x) (lft y) - I * viaBoson gs d'' (rho P) (rho q) (rho a) (rho b) (rgt x) (lft y)
        = (gs ^ 2 * (-(d'' * gamR P q (flow (-1) x y) a b) - d' * (x ⬝ᵥ up a (down (-R) (up b y)))) : ℝ) := by
  rw [viaColumn_eq, viaRow_eq, viaBoson_eq, (current_flow x y).1, gam_rho, ← rho_neg, slash_lft, slash_rgt, slash_lft, slash_lft, slash_rgt, slash_lft, (lft_dot _ _).1, (lft_dot _ _).1]
  simp only [dotProduct, Fin.sum_univ_two]
  push_cast
  constructor
  · linear_combination -(gs ^ 2 * d'' * gamR P q (flow (-1) x y) a b : ℂ) * Complex.I_mul_I
  · linear_combination (gs ^ 2 * d'' * gamR P q (flow (-1) x y) a b : ℂ) * Complex.I_mul_I

theorem parts_right (gs d d' d'' : ℝ) (Q R P q a b : Real4) (x y : Fin 2 → ℝ) :
    viaColumn gs d (rho Q) (rho a) (rho b) (lft x) (rgt y) + I * viaBoson gs d'' (rho P) (rho q) (rho a) (rho b) (lft x) (rgt y)
        = (gs ^ 2 * (d'' * gamR P q (flow 1 x y) a b - d * (x ⬝ᵥ down b (up Q (down a y)))) : ℝ)
      ∧ viaRow gs d' (rho R) (rho a) (rho b) (lft x) (rgt y) - I * viaBoson gs d'' (rho P) (rho q) (rho a) (rho b) (lft x) (rgt y)
        = (gs ^ 2 * (-(d'' * gamR P q (flow 1 x y) a b) - d' * (x ⬝ᵥ down a (up (-R) (down b y)))) : ℝ) := by
  rw [viaColumn_eq, viaRow_eq, viaBoson_eq, (current_flow x y).2.1, gam_rho, ← rho_neg, slash_rgt, slash_lft, slash_rgt, slash_rgt, slash_lft, slash_rgt, (lft_dot _ _).2.1, (lft_dot _ _).2.1]
  simp only [dotProduct, Fin.sum_univ_two]
  push_cast
  constructor
  · linear_combination -(gs ^ 2 * d'' * gamR P q (flow 1 x y) a b : ℂ) * Complex.I_mul_I
  · linear_combination (gs ^ 2 * d'' * gamR P q (flow 1 x y) a b : ℂ) * Complex.I_mul_I

/-- The same with the sizes of the waves, `√(2K)` for spinors and `1/√2` for polarisations. -/
theorem sized_left {f K : ℝ} (hf : f ^ 2 = 2 * K) {gs d d' d'' A B : ℝ} {Q R P q a b : Real4} {x y : Fin 2 → ℝ}
    (hA : K * (gs ^ 2 * (d'' * gamR P q (flow (-1) x y) a b - d * (x ⬝ᵥ up b (down Q (up a y))))) = A)
    (hB : K * (gs ^ 2 * (-(d'' * gamR P q (flow (-1) x y) a b) - d' * (x ⬝ᵥ up a (down (-R) (up b y))))) = B) :
    viaColumn gs d (rho Q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • rgt x) ((f : ℂ) • lft y) + I
        * viaBoson gs d'' (rho P) (rho q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • rgt x) ((f : ℂ) • lft y) = (A : ℝ)
      ∧ viaRow gs d' (rho R) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • rgt x) ((f : ℂ) • lft y)
          - I * viaBoson gs d'' (rho P) (rho q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • rgt x) ((f : ℂ) • lft y) = (B : ℝ) := by
  have f2 : (f : ℂ) ^ 2 * (r : ℂ) ^ 2 = (K : ℝ) := by rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hf, r_sq]; push_cast; ring
  obtain ⟨h1, h2⟩ := parts_left gs d d' d'' Q R P q a b x y
  rw [(scale _ _ _ _ _ _ _ _ _ 0).1, (scale _ _ _ _ _ _ _ _ _ 0).2.1, (scale _ _ _ _ _ _ _ _ _ _).2.2, f2, ← hA, ← hB, Complex.ofReal_mul, Complex.ofReal_mul K, ← h1, ← h2]
  constructor <;> ring

theorem sized_right {f K : ℝ} (hf : f ^ 2 = 2 * K) {gs d d' d'' A B : ℝ} {Q R P q a b : Real4} {x y : Fin 2 → ℝ}
    (hA : K * (gs ^ 2 * (d'' * gamR P q (flow 1 x y) a b - d * (x ⬝ᵥ down b (up Q (down a y))))) = A)
    (hB : K * (gs ^ 2 * (-(d'' * gamR P q (flow 1 x y) a b) - d' * (x ⬝ᵥ down a (up (-R) (down b y))))) = B) :
    viaColumn gs d (rho Q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • lft x) ((f : ℂ) • rgt y) + I
        * viaBoson gs d'' (rho P) (rho q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • lft x) ((f : ℂ) • rgt y) = (A : ℝ)
      ∧ viaRow gs d' (rho R) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • lft x) ((f : ℂ) • rgt y)
          - I * viaBoson gs d'' (rho P) (rho q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • lft x) ((f : ℂ) • rgt y) = (B : ℝ) := by
  have f2 : (f : ℂ) ^ 2 * (r : ℂ) ^ 2 = (K : ℝ) := by rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, hf, r_sq]; push_cast; ring
  obtain ⟨h1, h2⟩ := parts_right gs d d' d'' Q R P q a b x y
  rw [(scale _ _ _ _ _ _ _ _ _ 0).1, (scale _ _ _ _ _ _ _ _ _ 0).2.1, (scale _ _ _ _ _ _ _ _ _ _).2.2, f2, ← hA, ← hB, Complex.ofReal_mul, Complex.ofReal_mul K, ← h1, ← h2]
  constructor <;> ring

/-- A line does not change its hand at a gluon. -/
theorem none_right {f gs A B : ℝ} {d d' d'' : ℂ} {Q R P q a b : Real4} {x y : Fin 2 → ℝ} (hA : A = 0) (hB : B = 0) :
    viaColumn gs d (rho Q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • rgt x) ((f : ℂ) • rgt y) + I
        * viaBoson gs d'' (rho P) (rho q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • rgt x) ((f : ℂ) • rgt y) = (A : ℝ)
      ∧ viaRow gs d' (rho R) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • rgt x) ((f : ℂ) • rgt y)
          - I * viaBoson gs d'' (rho P) (rho q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • rgt x) ((f : ℂ) • rgt y) = (B : ℝ) := by
  simp only [hA, hB, (scale _ _ _ _ _ _ _ _ _ 0).1, (scale _ _ _ _ _ _ _ _ _ 0).2.1, (scale _ _ _ _ _ _ _ _ _ _).2.2, viaColumn_eq, viaRow_eq, viaBoson_eq, ← rho_neg, slash_lft, slash_rgt,
    (lft_dot _ _).2.2.1, (current_flow x y).2.2.1, Gluons.Gam, dot_zero_left, dot_zero_right, mul_zero, zero_mul, add_zero, sub_zero,
    Complex.ofReal_zero, and_self]

theorem none_left {f gs A B : ℝ} {d d' d'' : ℂ} {Q R P q a b : Real4} {x y : Fin 2 → ℝ} (hA : A = 0) (hB : B = 0) :
    viaColumn gs d (rho Q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • lft x) ((f : ℂ) • lft y) + I
        * viaBoson gs d'' (rho P) (rho q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • lft x) ((f : ℂ) • lft y) = (A : ℝ)
      ∧ viaRow gs d' (rho R) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • lft x) ((f : ℂ) • lft y)
          - I * viaBoson gs d'' (rho P) (rho q) ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((f : ℂ) • lft x) ((f : ℂ) • lft y) = (B : ℝ) := by
  simp only [hA, hB, (scale _ _ _ _ _ _ _ _ _ 0).1, (scale _ _ _ _ _ _ _ _ _ 0).2.1, (scale _ _ _ _ _ _ _ _ _ _).2.2, viaColumn_eq, viaRow_eq, viaBoson_eq, ← rho_neg, slash_lft, slash_rgt,
    (lft_dot _ _).2.2.2, (current_flow x y).2.2.2, Gluons.Gam, dot_zero_left, dot_zero_right, mul_zero, zero_mul, add_zero, sub_zero,
    Complex.ofReal_zero, and_self]

/-- Cosine and sine of an angle by the tangent of its half, so that all that is to be shown is about fractions of one number. -/
theorem by_half {C S : ℝ} (C0 : 0 < C) (S0 : 0 < S) (one : C ^ 2 + S ^ 2 = 1) : ∃ τ : ℝ, 0 < τ ∧ 0 < 1 - τ ^ 2 ∧ C = (1 - τ ^ 2) / (1 + τ ^ 2) ∧ S = 2 * τ / (1 + τ ^ 2) := by
  have C1 : C < 1 := by nlinarith
  have a : 0 < 1 + C := by linarith
  have e : (S / (1 + C)) ^ 2 = (1 - C) / (1 + C) := by rw [div_pow]; field_simp; linear_combination one
  refine ⟨S / (1 + C), by positivity, ?_, ?_, ?_⟩
  · rw [e, sub_pos, div_lt_one a]; linarith
  · rw [e]; field_simp; ring
  · rw [e]; field_simp; ring

/-! ### A quark and an antiquark into two gluons -/

section Pair

variable {K C S : ℝ}

/-- The four momenta of `collide` without masses, by half the angle. -/
theorem ways (hK : 0 < K) (C0 : 0 < C) (S0 : 0 < S) (one : C ^ 2 + S ^ 2 = 1) : Way K 1 0 1 ∧ Way K 0 1 1 ∧ Way K C S 1 ∧ Way K S C (-1) :=
  ⟨⟨hK, by norm_num, le_rfl, by norm_num, .inl rfl⟩, ⟨hK, le_rfl, by norm_num, by norm_num, .inl rfl⟩, ⟨hK, C0.le, S0.le, one, .inl rfl⟩, ⟨hK, S0.le, C0.le, by linarith, .inr ⟨rfl,
      by positivity⟩⟩⟩

theorem pair_values (hK : 0 < K) (C0 : 0 < C) (S0 : 0 < S) (one : C ^ 2 + S ^ 2 = 1) (gs : ℝ) (i j h h' : Bool) :
    let p₁ := go K 1 0 1
    let p₂ := go K 0 1 1
    let k₁ := go K C S 1
    let k₂ := go K S C (-1)
    let χ := row (v p₂ 0 j)
    let ψ := u p₁ 0 i
    let a := pol k₁ 0 true (some h)
    let b := pol k₂ 0 true (some h')
    let B := viaBoson gs ((1 / (4 * K ^ 2) : ℝ) : ℂ) (Spinors.vec p₁ + Spinors.vec p₂) (-Spinors.vec k₁) a b χ ψ
    let X := if j = !i ∧ h' = !h then -sgn h * (if h = i then C ^ 2 else S ^ 2) else 0
    viaColumn gs ((-1 / (4 * K ^ 2 * S ^ 2) : ℝ) : ℂ) (Spinors.vec p₁ - Spinors.vec k₁) a b χ ψ + I * B = (2 * gs ^ 2 * (X * (C / S)) : ℝ)
      ∧ viaRow gs ((-1 / (4 * K ^ 2 * C ^ 2) : ℝ) : ℂ) (Spinors.vec p₂ - Spinors.vec k₁) a b χ ψ - I * B = (2 * gs ^ 2 * (X * (S / C)) : ℝ) := by
  intro p₁ p₂ k₁ k₂ χ ψ a b B X
  obtain ⟨w₁, w₂, w₃, w₄⟩ := ways hK C0 S0 one
  obtain ⟨⟨u₁, u₂⟩, -, -⟩ := w₁.waves
  obtain ⟨-, ⟨v₁, v₂⟩, -⟩ := w₂.waves
  obtain ⟨-, -, e₁⟩ := w₃.waves
  obtain ⟨-, -, e₂⟩ := w₄.waves
  have hf : √(2 * K) ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  obtain ⟨τ, t0, t1, hC, hS⟩ := by_half C0 S0 one
  have t2 : 0 < 1 + τ ^ 2 := by positivity
  simp only [B, X, χ, ψ, a, b, p₁, p₂, k₁, k₂, e₁, e₂, vec_go, ← rho_neg, ← rho_add, ← rho_sub]
  cases i <;> cases j <;> simp only [u₁, u₂, v₁, v₂, row_real, (row_lft _).1, (row_lft _).2]
  · exact none_left (by simp) (by simp)
  · refine sized_left hf ?_ ?_ <;> clear * - hK t0 t1 t2 hC hS <;> cases h <;> cases h' <;>
      simp [gamR, rd, flow, up, down, go, turn, arrow, sgn, dotProduct, Fin.sum_univ_two] <;> rw [hC, hS] <;> field_simp <;> first | ring1 | (right; right; ring1)
  · refine sized_right hf ?_ ?_ <;> clear * - hK t0 t1 t2 hC hS <;> cases h <;> cases h' <;>
      simp [gamR, rd, flow, up, down, go, turn, arrow, sgn, dotProduct, Fin.sum_univ_two] <;> rw [hC, hS] <;> field_simp <;> first | ring1 | (right; right; ring1)
  · exact none_right (by simp) (by simp)

/-- A quark and a gluon that meet and part, `q g → q g`. -/
theorem meet_values (hK : 0 < K) (C0 : 0 < C) (S0 : 0 < S) (one : C ^ 2 + S ^ 2 = 1) (gs : ℝ) (i j h h' : Bool) :
    let p₁ := go K 1 0 1
    let k₁ := go K 0 1 1
    let p₂ := go K C S 1
    let k₂ := go K S C (-1)
    let χ := row (u p₂ 0 j)
    let ψ := u p₁ 0 i
    let a := pol k₁ 0 false (some h)
    let b := pol k₂ 0 true (some h')
    let B := viaBoson gs ((-1 / (4 * K ^ 2 * S ^ 2) : ℝ) : ℂ) (Spinors.vec p₁ - Spinors.vec p₂) (Spinors.vec k₁) a b χ ψ
    let X := if j = i ∧ h' = h then (if h = i then 1 else C ^ 2) / S ^ 2 else 0
    viaColumn gs ((1 / (4 * K ^ 2) : ℝ) : ℂ) (Spinors.vec p₁ + Spinors.vec k₁) a b χ ψ + I * B = (2 * gs ^ 2 * (X * -C) : ℝ)
      ∧ viaRow gs ((-1 / (4 * K ^ 2 * C ^ 2) : ℝ) : ℂ) (Spinors.vec k₁ - Spinors.vec p₂) a b χ ψ - I * B = (2 * gs ^ 2 * (X * (1 / C)) : ℝ) := by
  intro p₁ k₁ p₂ k₂ χ ψ a b B X
  obtain ⟨w₁, w₂, w₃, w₄⟩ := ways hK C0 S0 one
  obtain ⟨⟨u₁, u₂⟩, -, -⟩ := w₁.waves
  obtain ⟨-, -, a₂⟩ := w₂.waves
  obtain ⟨⟨u₅, u₆⟩, -, -⟩ := w₃.waves
  obtain ⟨-, -, a₄⟩ := w₄.waves
  have hf : √(2 * K) ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  obtain ⟨τ, t0, t1, hC, hS⟩ := by_half C0 S0 one
  have t2 : 0 < 1 + τ ^ 2 := by positivity
  simp only [B, X, χ, ψ, a, b, p₁, p₂, k₁, k₂, a₂, a₄, vec_go, ← rho_add, ← rho_sub]
  cases i <;> cases j <;> simp only [u₁, u₂, u₅, u₆, row_real, (row_lft _).1, (row_lft _).2]
  · refine sized_left hf ?_ ?_ <;> clear * - hK t0 t1 t2 hC hS <;> cases h <;> cases h' <;>
      simp [gamR, rd, flow, up, down, go, turn, arrow, sgn, dotProduct, Fin.sum_univ_two] <;> rw [hC, hS] <;> field_simp <;> first | ring1 | (right; right; ring1) | (right; right; right; ring1)
  · exact none_left (by simp) (by simp)
  · exact none_right (by simp) (by simp)
  · refine sized_right hf ?_ ?_ <;> clear * - hK t0 t1 t2 hC hS <;> cases h <;> cases h' <;>
      simp [gamR, rd, flow, up, down, go, turn, arrow, sgn, dotProduct, Fin.sum_univ_two] <;> rw [hC, hS] <;> field_simp <;> first | ring1 | (right; right; ring1) | (right; right; right; ring1)

/-- Two gluons that make a quark and an antiquark, `g g → q q̄`. -/
theorem make_values (hK : 0 < K) (C0 : 0 < C) (S0 : 0 < S) (one : C ^ 2 + S ^ 2 = 1) (gs : ℝ) (i j h h' : Bool) :
    let k₁ := go K 1 0 1
    let k₂ := go K 0 1 1
    let p₁ := go K C S 1
    let p₂ := go K S C (-1)
    let χ := row (u p₁ 0 i)
    let ψ := v p₂ 0 j
    let a := pol k₁ 0 false (some h)
    let b := pol k₂ 0 false (some h')
    let B := viaBoson gs ((1 / (4 * K ^ 2) : ℝ) : ℂ) (-(Spinors.vec k₁ + Spinors.vec k₂)) (Spinors.vec k₁) a b χ ψ
    let X := if j = !i ∧ h' = !h then sgn h * (if h = i then C ^ 2 else S ^ 2) else 0
    viaColumn gs ((-1 / (4 * K ^ 2 * C ^ 2) : ℝ) : ℂ) (Spinors.vec p₁ - Spinors.vec k₂) a b χ ψ + I * B = (2 * gs ^ 2 * (X * (S / C)) : ℝ)
      ∧ viaRow gs ((-1 / (4 * K ^ 2 * S ^ 2) : ℝ) : ℂ) (Spinors.vec k₁ - Spinors.vec p₁) a b χ ψ - I * B = (2 * gs ^ 2 * (X * (C / S)) : ℝ) := by
  intro k₁ k₂ p₁ p₂ χ ψ a b B X
  obtain ⟨w₁, w₂, w₃, w₄⟩ := ways hK C0 S0 one
  obtain ⟨-, -, a₁⟩ := w₁.waves
  obtain ⟨-, -, a₂⟩ := w₂.waves
  obtain ⟨⟨u₅, u₆⟩, -, -⟩ := w₃.waves
  obtain ⟨-, ⟨v₇, v₈⟩, -⟩ := w₄.waves
  have hf : √(2 * K) ^ 2 = 2 * K := Real.sq_sqrt (by positivity)
  obtain ⟨τ, t0, t1, hC, hS⟩ := by_half C0 S0 one
  have t2 : 0 < 1 + τ ^ 2 := by positivity
  simp only [B, X, χ, ψ, a, b, p₁, p₂, k₁, k₂, a₁, a₂, vec_go, ← rho_neg, ← rho_add, ← rho_sub]
  cases i <;> cases j <;> simp only [u₅, u₆, v₇, v₈, row_real, (row_lft _).1, (row_lft _).2]
  · exact none_right (by simp) (by simp)
  · refine sized_left hf ?_ ?_ <;> clear * - hK t0 t1 t2 hC hS <;> cases h <;> cases h' <;>
      simp [gamR, rd, flow, up, down, go, turn, arrow, sgn, dotProduct, Fin.sum_univ_two] <;> rw [hC, hS] <;> field_simp <;> first | ring1 | (right; right; ring1)
  · refine sized_right hf ?_ ?_ <;> clear * - hK t0 t1 t2 hC hS <;> cases h <;> cases h' <;>
      simp [gamR, rd, flow, up, down, go, turn, arrow, sgn, dotProduct, Fin.sum_univ_two] <;> rw [hC, hS] <;> field_simp <;> first | ring1 | (right; right; ring1)
  · exact none_left (by simp) (by simp)

end Pair

/-! ### Colours and the sums -/

open Colour (viaQuark viaAntiquark viaGluon) in
/-- The three ways with their colours, summed over all of these: `16/3 (X² + Y²) − 4/3 XY`, where `X` and `Y` are the first two ways with their part of the third. -/
theorem line_colours {x y z : ℂ} {X Y : ℝ} (hX : x + I * z = X) (hY : y - I * z = Y) :
    ∑ c, ∑ d, ∑ i, ∑ j, ‖viaQuark c d i j * x + viaAntiquark c d i j * y + viaGluon c d i j * z‖ ^ 2 = 16 / 3 * (X ^ 2 + Y ^ 2) - 4 / 3 * (X * Y) := by
  apply Complex.ofReal_injective
  obtain ⟨h1, h2, h3, -, -, -⟩ := Colour.quarks_to_gluons
  have h4 := congrArg star h3
  simp only [star_sum, star_mul', star_star] at h4
  have e : ∀ c d i j, ((‖viaQuark c d i j * x + viaAntiquark c d i j * y + viaGluon c d i j * z‖ : ℝ) : ℂ) ^ 2
      = X ^ 2 * (viaQuark c d i j * star (viaQuark c d i j)) + Y ^ 2 * (viaAntiquark c d i j * star (viaAntiquark c d i j))
        + X * Y * (viaQuark c d i j * star (viaAntiquark c d i j)) + X * Y * (star (viaQuark c d i j) * viaAntiquark c d i j) := by
    intro c d i j
    rw [← Complex.ofReal_pow, norm_sq, show viaQuark c d i j * x + viaAntiquark c d i j * y + viaGluon c d i j * z = viaQuark c d i j * X + viaAntiquark c d i j * Y by
      rw [Colour.viaGluon_eq, ← hX, ← hY]; ring]
    simp only [map_add, map_mul, Complex.conj_ofReal, ← starRingEnd_apply]; ring
  push_cast
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2, h3, h4]
  simp only [star_div₀, star_neg, star_ofNat]
  ring

open Colour (viaQuark viaAntiquark viaGluon) in
/-- `ℳ` of the code for `q q̄ → g g`, with the three diagrams in the order `t`, `u`, `s` and their colours: `a` and `b` those of antiquark and quark, `c` and `d` those of the gluons. -/
noncomputable def pairToGluons (gs s t w : ℝ) (p₁ p₂ k₁ k₂ : Real4) (c d : Fin 8) (a b : Fin 3) (i j h h' : Bool) : ℂ :=
  let ε := pol k₁ 0 true (some h)
  let ε' := pol k₂ 0 true (some h')
  viaQuark c d a b * viaColumn gs (share (t - 0 * 0) 0) (Spinors.vec p₁ - Spinors.vec k₁) ε ε' (row (v p₂ 0 j)) (u p₁ 0 i)
    + viaAntiquark c d a b * viaRow gs (share (w - 0 * 0) 0) (Spinors.vec p₂ - Spinors.vec k₁) ε ε' (row (v p₂ 0 j)) (u p₁ 0 i)
    + viaGluon c d a b * viaBoson gs (share (s - 0 * 0) 0) (Spinors.vec p₁ + Spinors.vec p₂) (-Spinors.vec k₁) ε ε' (row (v p₂ 0 j)) (u p₁ 0 i)

open Colour (viaQuark viaAntiquark viaGluon) in
/-- `q g → q g`, in the order `s`, `u`, `t`. `a` and `b` are the colours of the quark that leaves and of the one that comes, `c` and `d` those of the gluon that comes and of the one that
leaves. -/
noncomputable def quarkAndGluon (gs s t w : ℝ) (p₁ k₁ p₂ k₂ : Real4) (c d : Fin 8) (a b : Fin 3) (i j h h' : Bool) : ℂ :=
  let ε := pol k₁ 0 false (some h)
  let ε' := pol k₂ 0 true (some h')
  viaQuark c d a b * viaColumn gs (share (s - 0 * 0) 0) (Spinors.vec p₁ + Spinors.vec k₁) ε ε' (row (u p₂ 0 j)) (u p₁ 0 i)
    + viaAntiquark c d a b * viaRow gs (share (w - 0 * 0) 0) (Spinors.vec k₁ - Spinors.vec p₂) ε ε' (row (u p₂ 0 j)) (u p₁ 0 i)
    + viaGluon c d a b * viaBoson gs (share (t - 0 * 0) 0) (Spinors.vec p₁ - Spinors.vec p₂) (Spinors.vec k₁) ε ε' (row (u p₂ 0 j)) (u p₁ 0 i)

/-- What `meet` and `travel` do from the side of the row alone, closed with the last column, as the code does for a quark and an antiquark that come out: `a` first, then `b`. -/
noncomputable def rowOnly (gs : ℝ) (d : ℂ) (R a b : Vec) (χ ψ : Spin → ℂ) : ℂ :=
  -I * ((travelRow d R 0 (χ ᵥ* (I • (slash a * hand gs gs)))) ᵥ* (I • (slash b * hand gs gs)) ⬝ᵥ ψ)

/-- Two gluons with the momenta `k`, `k'` make one, which the row takes up. -/
noncomputable def rowBoson (gs : ℝ) (d : ℂ) (k k' a b : Vec) (χ ψ : Spin → ℂ) : ℂ :=
  -I * ((χ ᵥ* (I • (slash (travel d (k + k') 0 (Gluons.meetThree gs k k' a b)) * hand gs gs))) ⬝ᵥ ψ)

/-- They are the ways from before, with the lines in another order. -/
theorem rowOnly_eq (gs : ℝ) (d : ℂ) (R a b k k' : Vec) (χ ψ : Spin → ℂ) :
    rowOnly gs d R a b χ ψ = viaRow gs d R a b χ ψ ∧ rowOnly gs d R b a χ ψ = viaColumn gs d (-R) a b χ ψ ∧ rowBoson gs d k k' a b χ ψ = viaBoson gs d (-(k + k')) k a b χ ψ := by
  have h : ∀ a b, rowOnly gs d R a b χ ψ = viaRow gs d R a b χ ψ := by
    intro a b
    rw [rowOnly, viaRow, dot_smul_left, current_dot, vecMul_smul, smul_dotProduct, dotProduct_mulVec, smul_eq_mul]
  refine ⟨h a b, ?_, ?_⟩
  · rw [h, viaRow_eq, viaColumn_eq]
  · rw [rowBoson, viaBoson_eq, vecMul_smul, smul_dotProduct, ← dotProduct_mulVec, ← current_dot, travel, ite_eq_left rfl, dot_smul_right, dot_comm, Gluons.meetThree_dot, current_same,
      show -(-(k + k') + k) = k' by abel, ← Gluons.Gam_round]
    simp only [Gluons.Gam, dot_smul_left, dot_smul_right, smul_eq_mul]
    linear_combination (I * gs ^ 2 * d * (dot a b * dot (k - k') (current 1 1 χ ψ) + dot b (current 1 1 χ ψ) * dot (k' - -(k + k')) a + dot (current 1 1 χ ψ) a * dot (-(k
        + k') - k) b) : ℂ) * Complex.I_mul_I

open Colour (viaQuark viaAntiquark viaGluon) in
/-- `g g → q q̄`, in the order `u`, `t`, `s`. `c` and `d` are the colours of the gluons, `a` and `b` those of quark and antiquark. By `Colour.gluons_to_quarks` the code finds these three
colours. -/
noncomputable def gluonsToPair (gs s t w : ℝ) (k₁ k₂ p₁ p₂ : Real4) (c d : Fin 8) (a b : Fin 3) (i j h h' : Bool) : ℂ :=
  let ε := pol k₁ 0 false (some h)
  let ε' := pol k₂ 0 false (some h')
  viaQuark c d a b * rowOnly gs (share (w - 0 * 0) 0) (Spinors.vec k₂ - Spinors.vec p₁) ε' ε (row (u p₁ 0 i)) (v p₂ 0 j)
    + viaAntiquark c d a b * rowOnly gs (share (t - 0 * 0) 0) (Spinors.vec k₁ - Spinors.vec p₁) ε ε' (row (u p₁ 0 i)) (v p₂ 0 j)
    + viaGluon c d a b * rowBoson gs (share (s - 0 * 0) 0) (Spinors.vec k₁) (Spinors.vec k₂) ε ε' (row (u p₁ 0 i)) (v p₂ 0 j)

/-- The momenta of `collide` without masses are those from above, and so are `s`, `t` and `u`. -/
theorem collide_go {E θ : ℝ} (hE : 0 < E) (h0 : 0 < θ) (h1 : θ < π) :
    let C := Real.cos (θ / 2)
    let S := Real.sin (θ / 2)
    let p := collide 0 0 0 0 E θ
    (0 < C ∧ 0 < S ∧ C ^ 2 + S ^ 2 = 1) ∧ (p 0 = go (E / 2) 1 0 1 ∧ p 1 = go (E / 2) 0 1 1 ∧ p 2 = go (E / 2) C S 1 ∧ p 3 = go (E / 2) S C (-1))
      ∧ E ^ 2 = 4 * (E / 2) ^ 2 ∧ rdot (p 0 - p 2) (p 0 - p 2) = -(4 * (E / 2) ^ 2 * S ^ 2) ∧ rdot (p 0 - p 3) (p 0 - p 3) = -(4 * (E / 2) ^ 2 * C ^ 2) := by
  intro C S p
  have q := (Textbook.no_masses hE θ).2.2
  have e : Kinematics.energy 0 (E / 2) = E / 2 := by rw [Kinematics.energy, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
  have one : C ^ 2 + S ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have s2 : Real.sin θ = 2 * S * C := by rw [← Real.sin_two_mul]; congr 1; ring
  have c2 : Real.cos θ = C ^ 2 - S ^ 2 := by rw [← Real.cos_two_mul']; congr 1; ring
  obtain ⟨t, w, -⟩ := Textbook.no_masses hE θ
  refine ⟨⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩, Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith), one⟩, ⟨?_, ?_, ?_, ?_⟩, by ring, ?_, ?_⟩
  · ext μ; simp only [p, collide, cons_val]; rw [q, e]; fin_cases μ <;> simp [go]
  · ext μ; simp only [p, collide, cons_val]; rw [q, e]; fin_cases μ <;> simp [go]
  · ext μ; simp only [p, collide, cons_val]; rw [q, e, s2, c2]; fin_cases μ <;> simp [go]
  · ext μ; simp only [p, collide, cons_val]; rw [q, e, s2, c2]; fin_cases μ <;> simp [go]
    · left; ring
    · ring
  · rw [t, c2]; linear_combination E ^ 2 / 2 * one
  · rw [w, c2]; linear_combination E ^ 2 / 2 * one

theorem share_real {t : ℝ} (h : t ≠ 0) : share (t - 0 * 0) 0 = ((1 / t : ℝ) : ℂ) := by rw [Textbook.light_share h]; push_cast; rfl

/-- Eight sums, four over colours and four over helicities. -/
theorem colours_first (F : Fin 8 → Fin 8 → Fin 3 → Fin 3 → Bool → Bool → Bool → Bool → ℝ) :
    ∑ c, ∑ d, ∑ a, ∑ b, ∑ i, ∑ j, ∑ h, ∑ h', F c d a b i j h h' = ∑ i, ∑ j, ∑ h, ∑ h', ∑ c, ∑ d, ∑ a, ∑ b, F c d a b i j h h' := by
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]

/-- **Quarks and gluons**, from spinors, polarisations and colours, averaged over what comes in, at every energy and angle and without masses: `q q̄ → g g` gives `g⁴ [(32/27)(t² +
u²)/(tu) − (8/3)(t² + u²)/s²]`, `q g → q g` gives `g⁴ [(s² + u²)/t² − (4/9)(s² + u²)/(su)]` and `g g → q q̄` gives `g⁴ [(1/6)(t² + u²)/(tu) − (3/8)(t² + u²)/s²]`. -/
theorem quarks_and_gluons {E θ : ℝ} (gs : ℝ) (hE : 0 < E) (h0 : 0 < θ) (h1 : θ < π) :
    let p := collide 0 0 0 0 E θ
    let s := E ^ 2
    let t := rdot (p 0 - p 2) (p 0 - p 2)
    let w := rdot (p 0 - p 3) (p 0 - p 3)
    1 / 36 * ∑ c, ∑ d, ∑ a, ∑ b, ∑ i, ∑ j, ∑ h, ∑ h', ‖pairToGluons gs s t w (p 0) (p 1) (p 2) (p 3) c d a b i j h h'‖ ^ 2
        = gs ^ 4 * (32 / 27 * ((t ^ 2 + w ^ 2) / (t * w)) - 8 / 3 * ((t ^ 2 + w ^ 2) / s ^ 2))
      ∧ 1 / 96 * ∑ c, ∑ d, ∑ a, ∑ b, ∑ i, ∑ j, ∑ h, ∑ h', ‖quarkAndGluon gs s t w (p 0) (p 1) (p 2) (p 3) c d a b i j h h'‖ ^ 2
        = gs ^ 4 * ((s ^ 2 + w ^ 2) / t ^ 2 - 4 / 9 * ((s ^ 2 + w ^ 2) / (s * w)))
      ∧ 1 / 256 * ∑ c, ∑ d, ∑ a, ∑ b, ∑ i, ∑ j, ∑ h, ∑ h', ‖gluonsToPair gs s t w (p 0) (p 1) (p 2) (p 3) c d a b i j h h'‖ ^ 2
        = gs ^ 4 * (1 / 6 * ((t ^ 2 + w ^ 2) / (t * w)) - 3 / 8 * ((t ^ 2 + w ^ 2) / s ^ 2)) := by
  intro p s t w
  obtain ⟨⟨C0, S0, one⟩, ⟨p0, p1, p2, p3⟩, hs, ht, hw⟩ := collide_go hE h0 h1
  have K0 : 0 < E / 2 := by positivity
  have s0 : s ≠ 0 := by simp only [s]; positivity
  have t0 : t ≠ 0 := by simp only [t, p, ht]; exact neg_ne_zero.2 (by positivity)
  have w0 : w ≠ 0 := by simp only [w, p, hw]; exact neg_ne_zero.2 (by positivity)
  have ds : share (s - 0 * 0) 0 = ((1 / (4 * (E / 2) ^ 2) : ℝ) : ℂ) := by rw [share_real s0]; simp only [s, hs]
  have dt : share (t - 0 * 0) 0 = ((-1 / (4 * (E / 2) ^ 2 * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ) := by rw [share_real t0]; simp only [t, p, ht]; rw [div_neg, neg_div]
  have dw : share (w - 0 * 0) 0 = ((-1 / (4 * (E / 2) ^ 2 * Real.cos (θ / 2) ^ 2) : ℝ) : ℂ) := by rw [share_real w0]; simp only [w, p, hw]; rw [div_neg, neg_div]
  rw [colours_first, colours_first, colours_first]
  let sum : ℝ → ℝ → ℝ := fun X Y => 16 / 3 * ((2 * gs ^ 2 * X) ^ 2 + (2 * gs ^ 2 * Y) ^ 2) - 4 / 3 * (2 * gs ^ 2 * X * (2 * gs ^ 2 * Y))
  let C := Real.cos (θ / 2)
  let S := Real.sin (θ / 2)
  -- What each choice of helicities gives, once the colours are summed over.
  have hA : ∀ i j h h', ∑ c, ∑ d, ∑ a, ∑ b, ‖pairToGluons gs s t w (p 0) (p 1) (p 2) (p 3) c d a b i j h h'‖ ^ 2
      = sum ((if j = !i ∧ h' = !h then -sgn h * (if h = i then C ^ 2 else S ^ 2) else 0) * (C / S)) ((if j = !i ∧ h' = !h then -sgn h * (if h = i then C ^ 2 else S ^ 2) else 0) * (S / C)) := by
    intro i j h h'
    simp only [pairToGluons, ds, dt, dw]
    rw [show p 0 = _ from p0, show p 1 = _ from p1, show p 2 = _ from p2, show p 3 = _ from p3]
    exact line_colours (pair_values K0 C0 S0 one gs i j h h').1 (pair_values K0 C0 S0 one gs i j h h').2
  have hB : ∀ i j h h', ∑ c, ∑ d, ∑ a, ∑ b, ‖quarkAndGluon gs s t w (p 0) (p 1) (p 2) (p 3) c d a b i j h h'‖ ^ 2
      = sum ((if j = i ∧ h' = h then (if h = i then 1 else C ^ 2) / S ^ 2 else 0) * (-C)) ((if j = i ∧ h' = h then (if h = i then 1 else C ^ 2) / S ^ 2 else 0) * (1 / C)) := by
    intro i j h h'
    simp only [quarkAndGluon, ds, dt, dw]
    rw [show p 0 = _ from p0, show p 1 = _ from p1, show p 2 = _ from p2, show p 3 = _ from p3]
    exact line_colours (meet_values K0 C0 S0 one gs i j h h').1 (meet_values K0 C0 S0 one gs i j h h').2
  have hD : ∀ i j h h', ∑ c, ∑ d, ∑ a, ∑ b, ‖gluonsToPair gs s t w (p 0) (p 1) (p 2) (p 3) c d a b i j h h'‖ ^ 2
      = sum ((if j = !i ∧ h' = !h then sgn h * (if h = i then C ^ 2 else S ^ 2) else 0) * (S / C)) ((if j = !i ∧ h' = !h then sgn h * (if h = i then C ^ 2 else S ^ 2) else 0) * (C / S)) := by
    intro i j h h'
    simp only [gluonsToPair, (rowOnly_eq _ _ _ (pol (p 0) 0 false (some h)) (pol (p 1) 0 false (some h')) 0 0 _ _).1,
        (rowOnly_eq _ _ _ (pol (p 0) 0 false (some h)) (pol (p 1) 0 false (some h')) 0 0 _ _).2.1,
      (rowOnly_eq _ _ 0 _ _ _ _ _ _).2.2, neg_sub, ds, dt, dw]
    rw [show p 0 = _ from p0, show p 1 = _ from p1, show p 2 = _ from p2, show p 3 = _ from p3]
    exact line_colours (make_values K0 C0 S0 one gs i j h h').1 (make_values K0 C0 S0 one gs i j h h').2
  simp only [hA, hB, hD]
  simp only [sum, C, S, s, t, w, p, hs, ht, hw]
  generalize E / 2 = K at K0
  generalize Real.cos (θ / 2) = C at C0 one
  generalize Real.sin (θ / 2) = S at S0 one
  obtain ⟨τ, t0, t1, hC, hS⟩ := by_half C0 S0 one
  have t2 : 0 < 1 + τ ^ 2 := by positivity
  clear * - K0 t0 t1 t2 hC hS
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, and_true, and_false, ite_true, ite_false, sgn]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hC, hS] <;> field_simp <;> ring

/-! ### Four gluons -/

/-- What leaves a vertex of three gluons, for real numbers. -/
def join (p q a b : Real4) : Real4 := rd a b • (p - q) + rd a (q + (p + q)) • b + rd b (-(p + q) - p) • a

theorem rho_smul (c : ℝ) (a : Real4) : rho (c • a) = (c : ℂ) • rho a := by ext μ; fin_cases μ <;> simp [rho]; ring

theorem join_rho (gs : ℝ) (p q a b : Real4) : Gluons.meetThree gs (rho p) (rho q) (rho a) (rho b) = (gs : ℂ) • rho (join p q a b) := by
  rw [Gluons.meetThree, sub_neg_eq_add, ← rho_add, ← rho_neg, ← rho_sub, ← rho_sub, ← rho_add, dot_rho, dot_rho, dot_rho, ← rho_smul, ← rho_smul, ← rho_smul, ← rho_add, ← rho_add, join]

theorem r_four : (r : ℂ) ^ 4 = 1 / 4 := by
  have : (r : ℂ) ^ 2 = 1 / 2 := by rw [← Complex.ofReal_pow, r_sq]; push_cast; rfl
  rw [show (r : ℂ) ^ 4 = ((r : ℂ) ^ 2) ^ 2 by ring, this]; norm_num

/-- Two vertices of three gluons with a gluon between them that has the momentum `P`, times `−i`. It meets `c` and leaves by `e`, or the other way round. -/
theorem two_threes (gs d : ℝ) (P q p p' a b c e : Real4) :
    -I * dot (Gluons.meetThree gs (rho P) (rho q) (travel d (rho P) 0 (Gluons.meetThree gs (rho p) (rho p') ((r : ℂ) • rho a) ((r : ℂ) • rho b))) ((r : ℂ) • rho c)) ((r : ℂ) • rho e)
        = (-(gs ^ 2 * d / 4 * gamR P q (join p p' a b) c e) : ℝ)
      ∧ -I * dot (Gluons.meetThree gs (rho q) (rho P) ((r : ℂ) • rho c) (travel d (rho P) 0 (Gluons.meetThree gs (rho p) (rho p') ((r : ℂ) • rho a) ((r : ℂ) • rho b)))) ((r : ℂ) • rho e)
        = -((-(gs ^ 2 * d / 4 * gamR P q (join p p' a b) c e) : ℝ) : ℂ) := by
  have m : Gluons.meetThree gs (rho p) (rho p') ((r : ℂ) • rho a) ((r : ℂ) • rho b) = ((r : ℂ) ^ 2 * gs) • rho (join p p' a b) := by
    rw [mul_smul, ← join_rho]
    simp only [Gluons.meetThree, dot_smul_left, dot_smul_right, smul_add, smul_smul]
    module
  have g := gam_rho P q (join p p' a b) c e
  have h : -I * dot (Gluons.meetThree gs (rho P) (rho q) (travel d (rho P) 0 (Gluons.meetThree gs (rho p) (rho p') ((r : ℂ) • rho a) ((r : ℂ) • rho b))) ((r : ℂ) • rho c)) ((r : ℂ) • rho e)
      = (-(gs ^ 2 * d / 4 * gamR P q (join p p' a b) c e) : ℝ) := by
    rw [m, travel, ite_eq_left rfl, Gluons.meetThree_dot]
    push_cast
    rw [← g]
    simp only [Gluons.Gam, dot_smul_left, dot_smul_right]
    generalize rho (join p p' a b) = J
    linear_combination (gs ^ 2 * d * (dot J (rho c) * dot (rho P - rho q) (rho e) + dot (rho c) (rho e) * dot (rho q - -(rho P + rho q)) J
      + dot (rho e) J * dot (-(rho P + rho q) - rho P) (rho c)) : ℂ) * ((r : ℂ) ^ 4 * Complex.I_mul_I - r_four)
  refine ⟨h, ?_⟩
  rw [Gluons.meetThree_swap, dot_neg_left, mul_neg, h]

theorem one_four (gs : ℝ) (a b c e : Real4) :
    -I * dot (Gluons.meetFour gs ((r : ℂ) • rho a) ((r : ℂ) • rho b) ((r : ℂ) • rho c)) ((r : ℂ) • rho e) = (-(gs ^ 2 / 4 * (rd a c * rd b e - rd b c * rd a e)) : ℝ) := by
  simp only [Gluons.meetFour, dot_smul_left, dot_smul_right, dot_sub_left, dot_rho]
  push_cast
  linear_combination (gs ^ 2 * (rd a c * rd b e - rd b c * rd a e) : ℂ) * ((r : ℂ) ^ 4 * Complex.I_mul_I - r_four)

section Four

variable {K C S : ℝ}

/-- What each choice of helicities gives, without its last factor: 6 of the 16 are not 0. -/
def six (C S : ℝ) (h₁ h₂ h₃ h₄ : Bool) : ℝ :=
  if h₃ = h₁ ∧ h₄ = h₂ then (if h₁ = h₂ then 1 else C ^ 4) else if h₃ = !h₁ ∧ h₄ = !h₂ ∧ h₂ = !h₁ then S ^ 4 else 0

/-- The three diagrams with a gluon in the middle, and a pairing of the vertex of four, for real numbers. -/
noncomputable def middle₃ (gs d : ℝ) (P q p p' a b c e : Real4) : ℝ := -(gs ^ 2 * d / 4 * gamR P q (join p p' a b) c e)
noncomputable def pairing (gs : ℝ) (x y z e : Real4) : ℝ := -(gs ^ 2 / 4 * (rd x z * rd y e - rd y z * rd x e))

/-- What the two colours that are left have in front of them. -/
def Sums (K C S gs : ℝ) (h₁ h₂ h₃ h₄ : Bool) : Prop :=
  let p₁ := go K 1 0 1
  let p₂ := go K 0 1 1
  let k₁ := go K C S 1
  let a := turn 1 0 1 false h₁
  let b := turn 0 1 1 false h₂
  let c := turn C S 1 true h₃
  let e := turn S C (-1) true h₄
  let s := middle₃ gs (1 / (4 * K ^ 2)) (p₁ + p₂) (-k₁) p₁ p₂ a b c e + pairing gs a b c e
  let t := middle₃ gs (-1 / (4 * K ^ 2 * S ^ 2)) (p₁ - k₁) p₂ p₁ (-k₁) a c b e + pairing gs a c b e
  let u := middle₃ gs (-1 / (4 * K ^ 2 * C ^ 2)) (p₂ - k₁) p₁ p₂ (-k₁) b c a e + pairing gs b c a e
  s + t = -(2 * gs ^ 2 / S ^ 2) * six C S h₁ h₂ h₃ h₄ ∧ t + u = -(2 * gs ^ 2 / S ^ 2) * six C S h₁ h₂ h₃ h₄ / C ^ 2

set_option maxHeartbeats 1000000 in
theorem four_half (hK : 0 < K) (C0 : 0 < C) (S0 : 0 < S) (one : C ^ 2 + S ^ 2 = 1) (gs : ℝ) (h₂ h₃ h₄ : Bool) : Sums K C S gs false h₂ h₃ h₄ := by
  -- By the tangent of half the angle, in which all of this is a fraction.
  obtain ⟨τ, t0, h⟩ : ∃ τ : ℝ, 0 < τ ∧ S = τ * C := ⟨S / C, by positivity, by field_simp⟩
  have t2 : 0 < 1 + τ ^ 2 := by positivity
  have hC : C ^ 2 = 1 / (1 + τ ^ 2) := by rw [eq_div_iff t2.ne']; rw [h] at one; linear_combination one
  have hS : S ^ 2 = τ ^ 2 / (1 + τ ^ 2) := by rw [h, mul_pow, hC]; ring
  have hSC : 2 * S * C = 2 * τ / (1 + τ ^ 2) := by rw [h, show 2 * (τ * C) * C = 2 * τ * C ^ 2 by ring, hC]; ring
  have hC4 : C ^ 4 = 1 / (1 + τ ^ 2) ^ 2 := by rw [show C ^ 4 = (C ^ 2) ^ 2 by ring, hC, div_pow, one_pow]
  have hS4 : S ^ 4 = τ ^ 4 / (1 + τ ^ 2) ^ 2 := by rw [show S ^ 4 = (S ^ 2) ^ 2 by ring, hS, div_pow]; ring
  have hCS : 2 * C * S = 2 * τ / (1 + τ ^ 2) := by rw [← hSC]; ring
  simp only [Sums, middle₃, pairing, six, go, turn, hC, hS, hSC, hCS, hC4, hS4]
  clear * - hK t0 t2
  cases h₂ <;> cases h₃ <;> cases h₄ <;> constructor <;> simp [gamR, join, rd, sgn, -one_div] <;> field_simp <;> ring1

/-- In a mirror every helicity is the other one, and the plane of the collision stays as it is. -/
def mirror (a : Real4) : Real4 := ![-a 0, -a 1, a 2, -a 3]

theorem turn_not (C S e : ℝ) (out h : Bool) : turn C S e out (!h) = mirror (turn C S e out h) := by
  ext μ; cases h <;> fin_cases μ <;> simp [turn, mirror, sgn]; all_goals ring

set_option linter.unusedVariables false in -- it takes a minute here and finds nothing
theorem mirror_same (gs d : ℝ) {P q p p' : Real4} (hP : P 2 = 0) (hq : q 2 = 0) (hp : p 2 = 0) (hp' : p' 2 = 0) (a b c e : Real4) :
    middle₃ gs d P q p p' (mirror a) (mirror b) (mirror c) (mirror e) = middle₃ gs d P q p p' a b c e ∧ pairing gs (mirror a) (mirror b) (mirror c) (mirror e) = pairing gs a b c e := by
  constructor
  · simp only [middle₃, gamR, join, rd, mirror, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, cons_val, hP, hq, hp, hp']; ring
  · simp only [pairing, rd, mirror, cons_val]; ring

/-- So for all 16. -/
theorem four_values (hK : 0 < K) (C0 : 0 < C) (S0 : 0 < S) (one : C ^ 2 + S ^ 2 = 1) (gs : ℝ) (h₁ h₂ h₃ h₄ : Bool) : Sums K C S gs h₁ h₂ h₃ h₄ := by
  cases h₁
  · exact four_half hK C0 S0 one gs h₂ h₃ h₄
  · have h := four_half hK C0 S0 one gs (!h₂) (!h₃) (!h₄)
    have g : ∀ C S e, go K C S e 2 = 0 := fun C S e => by simp [go]
    have x : six C S (!true) (!h₂) (!h₃) (!h₄) = six C S true h₂ h₃ h₄ := by cases h₂ <;> cases h₃ <;> cases h₄ <;> simp [six]
    simp only [Sums, ← Bool.not_true, turn_not, x] at h ⊢
    simpa only [(mirror_same gs _ (show (go K 1 0 1 + go K 0 1 1) 2 = 0 by simp [g]) (show (-go K C S 1) 2 = 0 by simp [g]) (g _ _ _) (g _ _ _) _ _ _ _).1,
      (mirror_same gs _ (show (go K 1 0 1 - go K C S 1) 2 = 0 by simp [g]) (g 0 1 1) (g _ _ _) (show (-go K C S 1) 2 = 0 by simp [g]) _ _ _ _).1,
      (mirror_same gs _ (show (go K 0 1 1 - go K C S 1) 2 = 0 by simp [g]) (g 1 0 1) (g _ _ _) (show (-go K C S 1) 2 = 0 by simp [g]) _ _ _ _).1,
      (mirror_same gs 0 (g 1 0 1) (g 1 0 1) (g 1 0 1) (g 1 0 1) _ _ _ _).2] using h

end Four

open Colour (pairing1 pairing2 pairing3) in
/-- Four gluons with their colours, summed over all of these: `72 (X² + Y² − XY)`. By Jacobi's identity only two of the three colours are left. -/
theorem gluon_colours {x y z : ℂ} {X Y : ℝ} (hX : x + y = X) (hY : y + z = Y) :
    ∑ a, ∑ b, ∑ c, ∑ d, ‖pairing1 a b c d * x + pairing2 a b c d * y + pairing3 a b c d * z‖ ^ 2 = 72 * (X ^ 2 + Y ^ 2 - X * Y) := by
  apply Complex.ofReal_injective
  obtain ⟨h1, -, h3, -, h5, -⟩ := Colour.four_gluons
  have r1 : ∀ a b c d, star (pairing1 a b c d) = pairing1 a b c d := Colour.pairing_real
  have r3 : ∀ a b c d, star (pairing3 a b c d) = pairing3 a b c d := fun a b c d => Colour.pairing_real b c a d
  have e : ∀ a b c d, ((‖pairing1 a b c d * x + pairing2 a b c d * y + pairing3 a b c d * z‖ : ℝ) : ℂ) ^ 2
      = X ^ 2 * (pairing1 a b c d * star (pairing1 a b c d)) + Y ^ 2 * (pairing3 a b c d * star (pairing3 a b c d)) + 2 * X * Y * (pairing1 a b c d * star (pairing3 a b c d)) := by
    intro a b c d
    rw [← Complex.ofReal_pow, norm_sq, show pairing1 a b c d * x + pairing2 a b c d * y + pairing3 a b c d * z = pairing1 a b c d * X + pairing3 a b c d * Y by
      rw [Colour.pairings, ← hX, ← hY]; ring]
    simp only [map_add, map_mul, Complex.conj_ofReal]
    rw [starRingEnd_apply, starRingEnd_apply, r1, r3]; ring
  push_cast
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h3, h5]
  ring

open Colour (pairing1 pairing2 pairing3 crossed unit) in
/-- `ℳ` of the code for `g g → g g`: `s`, `t` and `u` with a gluon in the middle, and the vertex of four in its three pairings, each with its colour. -/
noncomputable def fourGluons (gs s t w : ℝ) (p₁ p₂ k₁ k₂ : Real4) (a b c d : Fin 8) (h₁ h₂ h₃ h₄ : Bool) : ℂ :=
  let ε₁ := pol p₁ 0 false (some h₁)
  let ε₂ := pol p₂ 0 false (some h₂)
  let ε₃ := pol k₁ 0 true (some h₃)
  let ε₄ := pol k₂ 0 true (some h₄)
  let P₁ := Spinors.vec p₁
  let P₂ := Spinors.vec p₂
  let K₁ := -Spinors.vec k₁
  pairing1 a b c d * (-I * dot (Gluons.meetThree gs (P₁ + P₂) K₁ (travel (share (s - 0 * 0) 0) (P₁ + P₂) 0 (Gluons.meetThree gs P₁ P₂ ε₁ ε₂)) ε₃) ε₄)
    + pairing2 a b c d * (-I * dot (Gluons.meetThree gs (P₁ + K₁) P₂ (travel (share (t - 0 * 0) 0) (P₁ + K₁) 0 (Gluons.meetThree gs P₁ K₁ ε₁ ε₃)) ε₂) ε₄)
    + crossed (unit a) (crossed (unit b) (unit c)) d * (-I * dot (Gluons.meetThree gs P₁ (P₂ + K₁) ε₁ (travel (share (w - 0 * 0) 0) (P₂ + K₁) 0 (Gluons.meetThree gs P₂ K₁ ε₂ ε₃))) ε₄)
    + (pairing1 a b c d * (-I * dot (Gluons.meetFour gs ε₁ ε₂ ε₃) ε₄) + pairing2 a b c d * (-I * dot (Gluons.meetFour gs ε₁ ε₃ ε₂) ε₄)
      + pairing3 a b c d * (-I * dot (Gluons.meetFour gs ε₂ ε₃ ε₁) ε₄))

/-- **`g g → g g`**, from polarisations and colours, averaged over the 4 helicities and 64 colours that come in, at every energy and angle: `(9/2) g⁴ [3 − tu/s² − su/t² − st/u²]`. -/
theorem gluons_and_gluons {E θ : ℝ} (gs : ℝ) (hE : 0 < E) (h0 : 0 < θ) (h1 : θ < π) :
    let p := collide 0 0 0 0 E θ
    let s := E ^ 2
    let t := rdot (p 0 - p 2) (p 0 - p 2)
    let w := rdot (p 0 - p 3) (p 0 - p 3)
    1 / 256 * ∑ h₁, ∑ h₂, ∑ h₃, ∑ h₄, ∑ a, ∑ b, ∑ c, ∑ d, ‖fourGluons gs s t w (p 0) (p 1) (p 2) (p 3) a b c d h₁ h₂ h₃ h₄‖ ^ 2
      = 9 / 2 * gs ^ 4 * (3 - t * w / s ^ 2 - s * w / t ^ 2 - s * t / w ^ 2) := by
  intro p s t w
  obtain ⟨⟨C0, S0, one⟩, ⟨p0, p1, p2, p3⟩, hs, ht, hw⟩ := collide_go hE h0 h1
  have K0 : 0 < E / 2 := by positivity
  have s0 : s ≠ 0 := by simp only [s]; positivity
  have t0 : t ≠ 0 := by simp only [t, p, ht]; exact neg_ne_zero.2 (by positivity)
  have w0 : w ≠ 0 := by simp only [w, p, hw]; exact neg_ne_zero.2 (by positivity)
  have ds : share (s - 0 * 0) 0 = ((1 / (4 * (E / 2) ^ 2) : ℝ) : ℂ) := by rw [share_real s0]; simp only [s, hs]
  have dt : share (t - 0 * 0) 0 = ((-1 / (4 * (E / 2) ^ 2 * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ) := by rw [share_real t0]; simp only [t, p, ht]; rw [div_neg, neg_div]
  have dw : share (w - 0 * 0) 0 = ((-1 / (4 * (E / 2) ^ 2 * Real.cos (θ / 2) ^ 2) : ℝ) : ℂ) := by rw [share_real w0]; simp only [w, p, hw]; rw [div_neg, neg_div]
  obtain ⟨w₁, w₂, w₃, w₄⟩ := ways K0 C0 S0 one
  let X : Bool → Bool → Bool → Bool → ℝ := fun h₁ h₂ h₃ h₄ => -(2 * gs ^ 2 / Real.sin (θ / 2) ^ 2) * six (Real.cos (θ / 2)) (Real.sin (θ / 2)) h₁ h₂ h₃ h₄
  have hX : ∀ h₁ h₂ h₃ h₄, ∑ a, ∑ b, ∑ c, ∑ d, ‖fourGluons gs s t w (p 0) (p 1) (p 2) (p 3) a b c d h₁ h₂ h₃ h₄‖ ^ 2
      = 72 * (X h₁ h₂ h₃ h₄ ^ 2 + (X h₁ h₂ h₃ h₄ / Real.cos (θ / 2) ^ 2) ^ 2 - X h₁ h₂ h₃ h₄ * (X h₁ h₂ h₃ h₄ / Real.cos (θ / 2) ^ 2)) := by
    intro h₁ h₂ h₃ h₄
    obtain ⟨x, y⟩ := four_values K0 C0 S0 one gs h₁ h₂ h₃ h₄
    rw [← gluon_colours (by rw [← Complex.ofReal_add]; exact congrArg _ x) (by rw [← Complex.ofReal_add]; exact congrArg _ y)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg (‖·‖ ^ 2) ?_
    simp only [fourGluons, ds, dt, dw]
    rw [show p 0 = _ from p0, show p 1 = _ from p1, show p 2 = _ from p2, show p 3 = _ from p3, w₁.waves.2.2, w₂.waves.2.2, w₃.waves.2.2, w₄.waves.2.2]
    simp only [vec_go, ← rho_neg, ← rho_add]
    rw [(two_threes _ _ _ _ _ _ _ _ _ _).1, (two_threes _ _ _ _ _ _ _ _ _ _).1, (two_threes _ _ _ _ _ _ _ _ _ _).2, one_four, one_four, one_four, Colour.pairing3_swap]
    simp only [middle₃, pairing, sub_eq_add_neg]
    push_cast
    ring
  simp only [hX, X]
  simp only [s, t, w, p, hs, ht, hw]
  generalize E / 2 = K at K0
  generalize Real.cos (θ / 2) = C at C0 one
  generalize Real.sin (θ / 2) = S at S0 one
  obtain ⟨τ, t0, t1, hC, hS⟩ := by_half C0 S0 one
  have t2 : 0 < 1 + τ ^ 2 := by positivity
  clear * - K0 t0 t1 t2 hC hS
  simp [six]
  rw [hC, hS]
  field_simp
  ring

end QMKitChecks.GluonRates
