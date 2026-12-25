/-
The Rice and Mele pump of `js/rice-mele.js`: its Hamiltonian, the turn of the Bloch vectors, the current and the smallest gap.
-/
import QMKitChecks.Adiabatic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The lattice, and one momentum of it

A row of cells with two sites `A` and `B` each. A particle hops with `v` inside a cell and with `w` to the next, and `B` lies lower than `A` by `2z`. For the
momentum `k` that is
`H = d·σ` with `d = (v + w cos k, w sin k, z)`. A state of two amplitudes is kept as its Bloch vector `s`.

* `wave_moves`, `cell_balance`, `flow_current` : `H(k)` is what the lattice does to a wave of momentum `k`. What a cell gains is what flows in at its left
  boundary less what flows out at its right
  one, and for a wave that flow is `s·∂H/∂k`, the current of the code.
* `bloch_moves` : the Schrödinger equation of the two amplitudes gives `s' = 2 d × s`, also when `d` changes.
* `rotate_moves`, `rotate_only` : `rotate` solves that for a `d` that stands still, and nothing else does.
* `rotate_add`, `rotate_size` : two turns of `h/2` are one of `h`, and the length stays 1. So `normError` holds only rounding.
* `lower_share`, `start_lower` : `excitation` is the chance to find the upper level, between 0 and 1, and it is 0 at the start.
* `gap_least`, `gap_reached` : `minimumGap` is the least distance `2|d|` of the two levels over all `k` and `θ`, no less and no more.
* `gap_closes` : it is 0 exactly for `|b| = Δ`, where `idealIndex` answers null (the code does so within `10⁻¹⁰` of it).
-/

namespace QMKitChecks.RiceMele

open Finset Matrix Adiabatic
open scoped ComplexConjugate

/-! ### The turn of a Bloch vector -/

/-- `cross` of the code. -/
def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ := ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

@[simp] lemma cross_0 (a b : Fin 3 → ℝ) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
@[simp] lemma cross_1 (a b : Fin 3 → ℝ) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
@[simp] lemma cross_2 (a b : Fin 3 → ℝ) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma each {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by fin_cases i; exacts [h0, h1, h2]

/-- `rotate`: the turn of `s` by the angle `2|d|t` about `d`, as the code writes it. -/
noncomputable def rotate (s d : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  if size d = 0 then s else
    Real.cos (2 * size d * t) • s + Real.sin (2 * size d * t) • cross ((1 / size d) • d) s + (((1 / size d) • d) ⬝ᵥ s * (1 - Real.cos (2 * size d * t))) •
        (1 / size d) • d

lemma dot3 (u v : Fin 3 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by simp [dotProduct, Fin.sum_univ_three]

lemma cross_self_dot (d s : Fin 3 → ℝ) : cross d s ⬝ᵥ s = 0 := by rw [dot3, cross_0, cross_1, cross_2]; ring

lemma cross_dot_left (d s : Fin 3 → ℝ) : cross d s ⬝ᵥ d = 0 := by rw [dot3, cross_0, cross_1, cross_2]; ring

lemma cross_add (d s u : Fin 3 → ℝ) : cross d (s + u) = cross d s + cross d u := by
  funext i; induction i using each <;> simp <;> ring

lemma cross_smul (d s : Fin 3 → ℝ) (r : ℝ) : cross d (r • s) = r • cross d s := by
  funext i; induction i using each <;> simp <;> ring

/-- `2 d × s` as a linear map of `s`: the equation of motion. -/
def pull (d : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 3 → ℝ where
  toFun s := (2 : ℝ) • cross d s
  map_add' s u := by rw [cross_add, smul_add]
  map_smul' r s := by rw [cross_smul, smul_comm]; rfl

lemma pull_apply (d s : Fin 3 → ℝ) (i : Fin 3) : pull d s i = 2 * cross d s i := rfl

/-- `|d × s| ≤ |d||s|`. -/
lemma cross_size (d s : Fin 3 → ℝ) : size (cross d s) ≤ size d * size s := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (size_nonneg _) (size_nonneg _), ?_⟩
  rw [mul_pow, size_sq, size_sq, dot3, dot3, dot3, cross_0, cross_1, cross_2]
  nlinarith [sq_nonneg (d 0 * s 0 + d 1 * s 1 + d 2 * s 2)]

lemma size_zero_iff (d : Fin 3 → ℝ) : size d = 0 ↔ d = 0 := by
  constructor
  · intro h
    have h2 := size_sq d
    rw [h, dot3] at h2
    funext i
    induction i using each <;> simp only [Pi.zero_apply] <;> nlinarith [sq_nonneg (d 0), sq_nonneg (d 1), sq_nonneg (d 2)]
  · rintro rfl; exact size_zero

lemma unit_dot {d : Fin 3 → ℝ} (h : size d ≠ 0) : ((1 / size d) • d) ⬝ᵥ ((1 / size d) • d) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← size_sq]; field_simp

/-- **`rotate` is the motion**: `ds/dt = 2 d × s`, also for `d = 0`, where the code hands the vector back. -/
theorem rotate_moves (s d : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) : HasDerivAt (fun t => rotate s d t i) (pull d (rotate s d t) i) t := by
  by_cases h : size d = 0
  · have hd := (size_zero_iff d).1 h
    simp only [rotate, ite_eq_left h]
    refine (hasDerivAt_const _ _).congr_deriv ?_
    rw [hd, pull_apply]; induction i using each <;> simp
  have hu := unit_dot h
  have hd : d = size d • (1 / size d) • d := by rw [smul_smul, mul_one_div_cancel h, one_smul]
  have a0 : HasDerivAt (fun t : ℝ => 2 * size d * t) (2 * size d) t := by simpa using (hasDerivAt_id' t).const_mul (2 * size d)
  have hp : pull d (rotate s d t) i = 2 * size d * cross ((1 / size d) • d) (rotate s d t) i := by
    rw [pull_apply]; nth_rewrite 1 [hd]; induction i using each <;> simp <;> ring
  rw [hp]
  simp only [rotate, ite_eq_right h]
  generalize (1 / size d) • d = a at *
  generalize size d = m at *
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have := ((a0.cos.mul_const (s i)).fun_add (a0.sin.mul_const (cross a s i))).fun_add (((a0.cos.const_sub 1).const_mul (a ⬝ᵥ s)).mul_const (a i))
  refine this.congr_deriv ?_
  rw [dot3] at hu
  generalize Real.cos (2 * m * t) = c
  generalize Real.sin (2 * m * t) = q
  induction i using each <;> simp only [cross_0, cross_1, cross_2, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination (2 * m * q * s 0) * hu
  · linear_combination (2 * m * q * s 1) * hu
  · linear_combination (2 * m * q * s 2) * hu

lemma pull_dot (d u : Fin 3 → ℝ) : pull d u ⬝ᵥ u ≤ 0 := by
  have h : pull d u = (2 : ℝ) • cross d u := rfl
  rw [h, smul_dotProduct, cross_self_dot, smul_zero]

/-- At the start of a turn nothing has turned. -/
theorem rotate_zero (s d : Fin 3 → ℝ) : rotate s d 0 = s := by
  rw [rotate]; split_ifs <;> simp

/-- **Nothing else moves like that**: whatever obeys `ds/dt = 2 d × s` with this `d` is what `rotate` gives. -/
theorem rotate_only {d : Fin 3 → ℝ} {s : ℝ → Fin 3 → ℝ} (hs : ∀ t i, HasDerivAt (fun t => s t i) (pull d (s t) i) t) {t : ℝ} (ht : 0 ≤ t) : s t
    = rotate (s 0) d t := by
  have h := carried (y := fun t => s t - rotate (s 0) d t) (z := fun t => pull d (s t - rotate (s 0) d t)) (a := 0) (b := t) (F := 0) le_rfl ht
    (fun r _ _ i => ((hs r i).sub (rotate_moves (s 0) d r i)).congr_deriv (by rw [map_sub]; rfl)) fun r _ _ => by rw [zero_mul]; exact pull_dot _ _
  rw [rotate_zero, sub_self, size_zero, zero_mul, add_zero] at h
  exact sub_eq_zero.1 ((size_zero_iff _).1 (le_antisymm h (size_nonneg _)))

/-- **Two turns about the same `d` are one**, so the two half steps of `step` are one step. -/
theorem rotate_add (s d : Fin 3 → ℝ) (a b : ℝ) : rotate (rotate s d a) d b = rotate s d (a + b) := by
  by_cases h : size d = 0
  · simp only [rotate, ite_eq_left h]
  have hu := unit_dot h
  simp only [rotate, ite_eq_right h, mul_add, Real.cos_add, Real.sin_add]
  generalize (1 / size d) • d = n at *
  rw [dot3] at hu
  generalize Real.cos (2 * size d * a) = c
  generalize Real.sin (2 * size d * a) = q
  generalize Real.cos (2 * size d * b) = c'
  generalize Real.sin (2 * size d * b) = q'
  funext i
  induction i using each <;> simp only [cross_0, cross_1, cross_2, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination (-(q * q' * s 0) + (n 0 * s 0 + n 1 * s 1 + n 2 * s 2) * (1 - c) * (1 - c') * n 0) * hu
  · linear_combination (-(q * q' * s 1) + (n 0 * s 0 + n 1 * s 1 + n 2 * s 2) * (1 - c) * (1 - c') * n 1) * hu
  · linear_combination (-(q * q' * s 2) + (n 0 * s 0 + n 1 * s 1 + n 2 * s 2) * (1 - c) * (1 - c') * n 2) * hu

/-- **A turn keeps the length.** -/
theorem rotate_size (s d : Fin 3 → ℝ) (t : ℝ) : size (rotate s d t) = size s := by
  have h : ∀ t, HasDerivAt (fun t => rotate s d t ⬝ᵥ rotate s d t) 0 t := fun t => by
    refine (dot_deriv (rotate_moves s d t) (rotate_moves s d t)).congr_deriv ?_
    have : pull d (rotate s d t) ⬝ᵥ rotate s d t = 0 := by
      have h : pull d (rotate s d t) = (2 : ℝ) • cross d (rotate s d t) := rfl
      rw [h, smul_dotProduct, cross_self_dot, smul_zero]
    rw [dotProduct_comm (rotate s d t) (pull d _)]
    exact (congrArg₂ (· + ·) this this).trans (add_zero _)
  have := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0
  rw [rotate_zero] at this
  rw [size, this, size]


/-! ### The Hamiltonian -/

/-- What sets the pump: the mean hop, how much the two hops are swung apart, how much the sites are, and what the sites are apart all the time. -/
structure Setting where
  J : ℝ
  δ : ℝ
  Δ : ℝ
  b : ℝ

/-- What `validate` lets through, as far as the theorems need it. -/
structure Setting.Good (p : Setting) : Prop where
  J_pos : 0 < p.J
  δ_pos : 0 < p.δ
  δ_le : p.δ ≤ p.J
  Δ_pos : 0 < p.Δ

variable (p : Setting)

/-- The hop inside a cell. -/
noncomputable def inner (θ : ℝ) : ℝ := p.J + p.δ * Real.cos θ
/-- The hop to the next cell. -/
noncomputable def outer (θ : ℝ) : ℝ := p.J - p.δ * Real.cos θ
/-- What site `A` lies higher than the mean of the two. -/
noncomputable def tilt (θ : ℝ) : ℝ := p.Δ * Real.sin θ + p.b

/-- `d` of `hamiltonian`. -/
noncomputable def field (k θ : ℝ) : Fin 3 → ℝ := ![inner p θ + outer p θ * Real.cos k, outer p θ * Real.sin k, tilt p θ]
/-- `velocity` of `hamiltonian`. -/
noncomputable def speed (k θ : ℝ) : Fin 3 → ℝ := ![-(outer p θ) * Real.sin k, outer p θ * Real.cos k, 0]

@[simp] lemma field_0 (k θ : ℝ) : field p k θ 0 = inner p θ + outer p θ * Real.cos k := rfl
@[simp] lemma field_1 (k θ : ℝ) : field p k θ 1 = outer p θ * Real.sin k := rfl
@[simp] lemma field_2 (k θ : ℝ) : field p k θ 2 = tilt p θ := rfl
@[simp] lemma speed_0 (k θ : ℝ) : speed p k θ 0 = -(outer p θ) * Real.sin k := rfl
@[simp] lemma speed_1 (k θ : ℝ) : speed p k θ 1 = outer p θ * Real.cos k := rfl
@[simp] lemma speed_2 (k θ : ℝ) : speed p k θ 2 = 0 := rfl

/-- `velocity` is `∂d/∂k`. -/
theorem speed_eq (k θ : ℝ) (i : Fin 3) : HasDerivAt (fun k => field p k θ i) (speed p k θ i) k := by
  induction i using each
  · exact (((Real.hasDerivAt_cos k).const_mul (outer p θ)).const_add (inner p θ)).congr_deriv (by rw [speed_0]; ring)
  · exact (Real.hasDerivAt_sin k).const_mul (outer p θ)
  · exact hasDerivAt_const k _

/-! ### Amplitudes and Bloch vectors -/

/-- The Bloch vector of a state with the amplitude `x` on `A` and `y` on `B`. -/
noncomputable def bloch (x y : ℂ) : Fin 3 → ℝ := ![2 * (conj x * y).re, 2 * (conj x * y).im, Complex.normSq x - Complex.normSq y]

/-- `d·σ` on a state: what it gives on `A`, and on `B`. -/
noncomputable def upA (d : Fin 3 → ℝ) (x y : ℂ) : ℂ := d 2 * x + (d 0 - Complex.I * d 1) * y
noncomputable def upB (d : Fin 3 → ℝ) (x y : ℂ) : ℂ := (d 0 + Complex.I * d 1) * x - d 2 * y

/-- The length of the Bloch vector is the norm of the state. -/
theorem bloch_size (x y : ℂ) : size (bloch x y) = Complex.normSq x + Complex.normSq y := by
  rw [size, Real.sqrt_eq_iff_mul_self_eq (dot_self_nonneg _) (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)), dot3]
  simp only [bloch, Matrix.cons_val, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- `s·d` is the mean energy. -/
theorem bloch_energy (d : Fin 3 → ℝ) (x y : ℂ) : bloch x y ⬝ᵥ d = (conj x * upA d x y + conj y * upB d x y).re := by
  rw [dot3]
  simp only [bloch, upA, upB, Matrix.cons_val, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma re_deriv {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun t => (f t).re) f'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
lemma im_deriv {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (h : HasDerivAt f f' t) : HasDerivAt (fun t => (f t).im) f'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

/-- **The Bloch vector stands for the Schrödinger equation**: if the two amplitudes obey `i ψ' = (d·σ)ψ`, their Bloch vector obeys `s' = 2 d × s`. Here `d` may
change with the time. -/
theorem bloch_moves {d : ℝ → Fin 3 → ℝ} {x y : ℝ → ℂ} {t : ℝ} (hx : HasDerivAt x (-Complex.I * upA (d t) (x t) (y t)) t)
    (hy : HasDerivAt y (-Complex.I * upB (d t) (x t) (y t)) t)
    (i : Fin 3) : HasDerivAt (fun t => bloch (x t) (y t) i) (pull (d t) (bloch (x t) (y t)) i) t := by
  have xr := re_deriv hx; have xi := im_deriv hx; have yr := re_deriv hy; have yi := im_deriv hy
  simp only [upA, upB, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im] at xr xi yr yi
  rw [pull_apply]
  induction i using each
  · refine ((((xr.fun_mul yr).fun_add (xi.fun_mul yi)).const_mul 2).congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · simp only [cross_0, bloch, Matrix.cons_val, Complex.normSq_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    · simp only [bloch, Matrix.cons_val, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  · refine ((((xr.fun_mul yi).fun_sub (xi.fun_mul yr)).const_mul 2).congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · simp only [cross_1, bloch, Matrix.cons_val, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    · simp only [bloch, Matrix.cons_val, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  · refine ((((xr.fun_mul xr).fun_add (xi.fun_mul xi)).fun_sub ((yr.fun_mul yr).fun_add (yi.fun_mul yi))).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    · simp only [cross_2, bloch, Matrix.cons_val, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    · simp only [bloch, Matrix.cons_val, Complex.normSq_apply]

/-! ### The row of cells -/

/-- What the lattice does to amplitudes `X j` on `A` and `Y j` on `B` of the cell `j`: `B` of the cell before is next to `A`, and `A` of the next one to `B`. -/
noncomputable def hopA (θ : ℝ) (X Y : ℤ → ℂ) (j : ℤ) : ℂ := tilt p θ * X j + inner p θ * Y j + outer p θ * Y (j - 1)
noncomputable def hopB (θ : ℝ) (X Y : ℤ → ℂ) (j : ℤ) : ℂ := inner p θ * X j + outer p θ * X (j + 1) - tilt p θ * Y j

/-- What passes the boundary from the cell `j` to the next in a unit of time. -/
noncomputable def flow (θ : ℝ) (X Y : ℤ → ℂ) (j : ℤ) : ℝ := 2 * outer p θ * (conj (X (j + 1)) * Y j).im

/-- **`H(k)` is the lattice for one momentum**: it turns the wave `(x, y) e^{ikj}` into `(H(k)(x, y)) e^{ikj}`, with `d` from `hamiltonian`. -/
theorem wave_moves (k θ : ℝ) (x y : ℂ) (j : ℤ) :
    hopA p θ (fun j => x * Complex.exp (Complex.I * k * j)) (fun j => y * Complex.exp (Complex.I * k * j)) j = upA (field p k θ) x y
        * Complex.exp (Complex.I * k * j)
    ∧ hopB p θ (fun j => x * Complex.exp (Complex.I * k * j)) (fun j => y * Complex.exp (Complex.I * k * j)) j = upB (field p k θ) x y
        * Complex.exp (Complex.I * k * j) := by
  have e1 : Complex.exp (Complex.I * k * ((j - 1 : ℤ) : ℂ)) = Complex.exp (Complex.I * k * j) * (Complex.cos k - Complex.sin k * Complex.I) := by
    have : Complex.cos k - Complex.sin k * Complex.I = Complex.exp (-k * Complex.I) := by rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [this, ← Complex.exp_add]; exact congrArg _ (by push_cast; ring)
  have e2 : Complex.exp (Complex.I * k * ((j + 1 : ℤ) : ℂ)) = Complex.exp (Complex.I * k * j) * (Complex.cos k + Complex.sin k * Complex.I) := by
    rw [← Complex.exp_mul_I, ← Complex.exp_add]; exact congrArg _ (by push_cast; ring)
  constructor
  · simp only [hopA, upA, field_0, field_1, field_2, e1]; push_cast; ring
  · simp only [hopB, upB, field_0, field_1, field_2, e2]; push_cast; ring

/-- **What a cell gains is what flows in on its left less what flows out on its right**, for every motion of the lattice, also while `θ` changes. -/
theorem cell_balance {θ : ℝ → ℝ} {X Y : ℝ → ℤ → ℂ} {t : ℝ} (hX : ∀ j, HasDerivAt (fun t => X t j) (-Complex.I * hopA p (θ t) (X t) (Y t) j) t)
    (hY : ∀ j, HasDerivAt (fun t => Y t j) (-Complex.I * hopB p (θ t) (X t) (Y t) j) t) (j : ℤ) :
    HasDerivAt (fun t => Complex.normSq (X t j) + Complex.normSq (Y t j)) (flow p (θ t) (X t) (Y t) (j - 1) - flow p (θ t) (X t) (Y t) j) t := by
  have xr := re_deriv (hX j); have xi := im_deriv (hX j); have yr := re_deriv (hY j); have yi := im_deriv (hY j)
  refine ((((xr.fun_mul xr).fun_add (xi.fun_mul xi)).fun_add ((yr.fun_mul yr).fun_add (yi.fun_mul yi))).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_)
  · simp only [flow, sub_add_cancel, hopA, hopB, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  · simp only [Complex.normSq_apply]

/-- **The current of the code is that flow**: for a wave of momentum `k` it is `s·∂d/∂k` past every boundary. On a ring of `nk` cells each such wave has the
norm `1/nk` in a cell, so all of them
together carry the mean of `s·velocity` over the momenta, as `step` adds up. -/
theorem flow_current (k θ : ℝ) (x y : ℂ) (j : ℤ) :
    flow p θ (fun j => x * Complex.exp (Complex.I * k * j)) (fun j => y * Complex.exp (Complex.I * k * j)) j = bloch x y ⬝ᵥ speed p k θ := by
  have e : conj (Complex.exp (Complex.I * k * ((j + 1 : ℤ) : ℂ))) * Complex.exp (Complex.I * k * j) = ((Real.cos k : ℝ) : ℂ) - (Real.sin k : ℝ) * Complex.I := by
    rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_cos, Complex.ofReal_sin]
    have : Complex.cos k - Complex.sin k * Complex.I = Complex.exp (-k * Complex.I) := by rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [this]; refine congrArg _ ?_
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]; push_cast; ring
  rw [flow, map_mul, show conj x * conj (Complex.exp (Complex.I * k * ((j + 1 : ℤ) : ℂ))) * (y * Complex.exp (Complex.I * k * j))
    = (conj x * y) * (conj (Complex.exp (Complex.I * k * ((j + 1 : ℤ) : ℂ))) * Complex.exp (Complex.I * k * j)) by ring, e, dot3]
  simp only [bloch, speed_0, speed_1, speed_2, Matrix.cons_val, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

/-! ### The two levels -/

/-- **The two levels are `±|d|`**: any energy of a state other than 0 squares to `|d|²`. So the gap is `2|d|`. -/
theorem level_sq {d : Fin 3 → ℝ} {x y : ℂ} {E : ℝ} (h0 : x ≠ 0 ∨ y ≠ 0) (hA : upA d x y = E * x) (hB : upB d x y = E * y) : E ^ 2 = size d ^ 2 := by
  have ha : upA d (upA d x y) (upB d x y) = ((size d ^ 2 : ℝ) : ℂ) * x := by
    rw [size_sq, dot3]; simp only [upA, upB]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hb : upB d (upA d x y) (upB d x y) = ((size d ^ 2 : ℝ) : ℂ) * y := by
    rw [size_sq, dot3]; simp only [upA, upB]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have la : upA d (E * x) (E * y) = E * upA d x y := by simp only [upA]; ring
  have lb : upB d (E * x) (E * y) = E * upB d x y := by simp only [upB]; ring
  rw [hA, hB, la, hA] at ha
  rw [hA, hB, lb, hB] at hb
  have : ((E ^ 2 : ℝ) : ℂ) = ((size d ^ 2 : ℝ) : ℂ) := by
    rcases h0 with h | h
    · exact mul_right_cancel₀ h (by rw [← ha]; push_cast; ring)
    · exact mul_right_cancel₀ h (by rw [← hb]; push_cast; ring)
  exact_mod_cast this

/-- One term of `excitation`. -/
noncomputable def lifted (s d : Fin 3 → ℝ) : ℝ := if 1e-12 < size d then (1 + s ⬝ᵥ d / size d) / 2 else 0.5

/-- **`excitation` is the chance to find the upper level**: with it and what it lacks to 1, the levels `|d|` and `-|d|` have the mean energy `s·d` of the
state. It lies between 0 and 1. -/
theorem lower_share {s d : Fin 3 → ℝ} (hs : size s = 1) (hd : 1e-12 < size d) :
    lifted s d * size d + (1 - lifted s d) * -size d = s ⬝ᵥ d ∧ 0 ≤ lifted s d ∧ lifted s d ≤ 1 := by
  have h0 : 0 < size d := lt_trans (by norm_num) hd
  rw [lifted, ite_eq_left hd]
  have := abs_le.1 (abs_dot_le s d)
  rw [hs, one_mul] at this
  have h1 : -1 ≤ s ⬝ᵥ d / size d := by rw [le_div_iff₀ h0]; linarith
  have h2 : s ⬝ᵥ d / size d ≤ 1 := by rw [div_le_iff₀ h0]; linarith
  exact ⟨by field_simp; ring, by linarith, by linarith⟩

/-- `spins` at the start. -/
noncomputable def lowest (d : Fin 3 → ℝ) : Fin 3 → ℝ := (-1 / size d) • d

/-- **The pump starts in the lower level**: the Bloch vectors have the length 1, stand still at the first Hamiltonian, and nothing is in the upper level. -/
theorem start_lower {d : Fin 3 → ℝ} (hd : 1e-12 < size d) (t : ℝ) : size (lowest d) = 1 ∧ rotate (lowest d) d t = lowest d ∧ lifted (lowest d) d = 0 := by
  have h0 : size d ≠ 0 := (lt_trans (by norm_num) hd).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [lowest, size_smul, abs_div, abs_neg, abs_one, abs_of_nonneg (size_nonneg d)]; field_simp
  · rw [rotate, ite_eq_right h0, lowest]
    have hu : d 0 * d 0 + d 1 * d 1 + d 2 * d 2 = size d ^ 2 := by rw [size_sq, dot3]
    generalize Real.cos (2 * size d * t) = c
    generalize Real.sin (2 * size d * t) = q
    generalize size d = m at *
    funext i
    induction i using each <;> simp only [cross_0, cross_1, cross_2, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · have : 1 / m * d 0 * (-1 / m * d 0) + 1 / m * d 1 * (-1 / m * d 1) + 1 / m * d 2 * (-1 / m * d 2) = -1 := by field_simp; linarith
      rw [this]; ring
    · have : 1 / m * d 0 * (-1 / m * d 0) + 1 / m * d 1 * (-1 / m * d 1) + 1 / m * d 2 * (-1 / m * d 2) = -1 := by field_simp; linarith
      rw [this]; ring
    · have : 1 / m * d 0 * (-1 / m * d 0) + 1 / m * d 1 * (-1 / m * d 1) + 1 / m * d 2 * (-1 / m * d 2) = -1 := by field_simp; linarith
      rw [this]; ring
  · rw [lifted, ite_eq_left hd, lowest, smul_dotProduct, ← size_sq, smul_eq_mul]; field_simp; ring

/-! ### The smallest gap -/

/-- What `minimumGap` minimises: `|d|²` at `k = π`, with `x = sin θ`. -/
noncomputable def bowl (x : ℝ) : ℝ := 4 * p.δ ^ 2 * (1 - x ^ 2) + (p.Δ * x + p.b) ^ 2

/-- `minimumGap`: the ends `x = ±1`, and the lowest point of the parabola, moved to the nearer end if it lies outside, but only if it opens upwards. -/
noncomputable def gap : ℝ :=
  2 * √(max 0 (if 0 < p.Δ * p.Δ - 4 * p.δ * p.δ then min (min (bowl p (-1)) (bowl p 1)) (bowl p (max (-1) (min 1 (-p.Δ * p.b / (p.Δ * p.Δ - 4 * p.δ * p.δ)))))
    else min (bowl p (-1)) (bowl p 1)))

lemma bowl_nonneg {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : 0 ≤ bowl p x := by
  rw [bowl]; have : 0 ≤ 1 - x ^ 2 := by nlinarith
  positivity

lemma field_sq (k θ : ℝ) : size (field p k θ) ^ 2 = bowl p (Real.sin θ) + 2 * inner p θ * outer p θ * (1 + Real.cos k) := by
  rw [size_sq, dot3, field_0, field_1, field_2, bowl]
  have h1 := Real.sin_sq_add_cos_sq k
  have h2 := Real.sin_sq_add_cos_sq θ
  simp only [inner, outer, tilt]
  linear_combination (p.J - p.δ * Real.cos θ) ^ 2 * h1 + 4 * p.δ ^ 2 * h2

variable {p}

lemma hops_nonneg (hp : p.Good) (θ : ℝ) : 0 ≤ inner p θ ∧ 0 ≤ outer p θ := by
  have h1 := Real.neg_one_le_cos θ
  have h2 := Real.cos_le_one θ
  constructor
  · rw [inner]; nlinarith [hp.δ_pos, hp.δ_le]
  · rw [outer]; nlinarith [hp.δ_pos, hp.δ_le]

/-- **No momentum and no phase has less than `minimumGap`** between the two levels. -/
theorem gap_least (hp : p.Good) (k θ : ℝ) : gap p ≤ 2 * size (field p k θ) := by
  have hx1 := Real.neg_one_le_sin θ
  have hx2 := Real.sin_le_one θ
  have hb0 := bowl_nonneg p hx1 hx2
  rw [gap]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hf : bowl p (Real.sin θ) ≤ size (field p k θ) ^ 2 := by
    rw [field_sq]
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hops_nonneg hp θ).1) (hops_nonneg hp θ).2)
        (by linarith [Real.neg_one_le_cos k] : 0 ≤ 1 + Real.cos k)
    linarith
  refine Real.sqrt_le_iff.2 ⟨size_nonneg _, (max_le hb0 ?_).trans hf⟩
  generalize Real.sin θ = x at *
  have e : ∀ x, bowl p x = (p.Δ * p.Δ - 4 * p.δ * p.δ) * x ^ 2 + 2 * p.Δ * p.b * x + (p.b ^ 2 + 4 * p.δ ^ 2) := fun x => by rw [bowl]; ring
  simp only [e]
  generalize hA : p.Δ * p.Δ - 4 * p.δ * p.δ = A
  split_ifs with h
  · refine (min_le_right _ _).trans ?_
    obtain ⟨m, hm⟩ : ∃ m, m = -p.Δ * p.b / A := ⟨_, rfl⟩
    have hb : p.Δ * p.b = -(A * m) := by rw [hm]; field_simp
    have hb2 : 2 * p.Δ * p.b = -(2 * A * m) := by linarith
    rw [← hm, hb2]
    have key : ∀ c, 0 ≤ (x - c) * (x + c - 2 * m) → A * c ^ 2 + -(2 * A * m) * c + (p.b ^ 2 + 4 * p.δ ^ 2) ≤ A * x ^ 2 + -(2 * A * m) * x
        + (p.b ^ 2 + 4 * p.δ ^ 2) := fun c hc => by
      have := mul_nonneg h.le hc
      nlinarith
    refine key _ ?_
    rcases le_total 1 m with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by norm_num)]; nlinarith
    · rw [min_eq_right h1]
      rcases le_total m (-1) with h2 | h2
      · rw [max_eq_left h2]; nlinarith
      · rw [max_eq_right h2]; nlinarith [sq_nonneg (x - m)]
  · push Not at h
    have h2 : A * (1 - x ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by nlinarith)
    rcases le_total 0 (p.Δ * p.b) with h3 | h3
    · refine (min_le_left _ _).trans ?_; nlinarith
    · refine (min_le_right _ _).trans ?_; nlinarith

variable (p) in
/-- **And there is one that has just that**, at `k = π`. -/
theorem gap_reached : ∃ k θ, 2 * size (field p k θ) = gap p := by
  have at' : ∀ x, -1 ≤ x → x ≤ 1 → size (field p Real.pi (Real.arcsin x)) = √(max 0 (bowl p x)) := fun x h1 h2 => by
    have := field_sq p Real.pi (Real.arcsin x)
    rw [Real.sin_arcsin h1 h2, Real.cos_pi, add_neg_cancel, mul_zero, add_zero] at this
    rw [max_eq_right (bowl_nonneg p h1 h2), ← this, Real.sqrt_sq (size_nonneg _)]
  have two : ∀ x y, (min (bowl p x) (bowl p y) = bowl p x) ∨ min (bowl p x) (bowl p y) = bowl p y := fun x y => min_choice _ _
  rw [gap]
  split_ifs with h
  · set c := max (-1) (min 1 (-p.Δ * p.b / (p.Δ * p.Δ - 4 * p.δ * p.δ)))
    have hc1 : -1 ≤ c := le_max_left _ _
    have hc2 : c ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    rcases two (-1) 1 with e | e <;> rw [e] <;> rcases two _ c with e' | e' <;> rw [e']
    · exact ⟨_, _, congrArg _ (at' (-1) le_rfl (by norm_num))⟩
    · exact ⟨_, _, congrArg _ (at' c hc1 hc2)⟩
    · exact ⟨_, _, congrArg _ (at' 1 (by norm_num) le_rfl)⟩
    · exact ⟨_, _, congrArg _ (at' c hc1 hc2)⟩
  · rcases two (-1) 1 with e | e <;> rw [e]
    · exact ⟨_, _, congrArg _ (at' (-1) le_rfl (by norm_num))⟩
    · exact ⟨_, _, congrArg _ (at' 1 (by norm_num) le_rfl)⟩

/-- **The gap closes exactly for `|b| = Δ`**, the case for which `idealIndex` answers null. -/
theorem gap_closes (hp : p.Good) : gap p = 0 ↔ |p.b| = p.Δ := by
  constructor
  · intro h
    obtain ⟨k, θ, e⟩ := gap_reached p
    have h0 : size (field p k θ) = 0 := by linarith
    have h1 := field_sq p k θ
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hops_nonneg hp θ).1) (hops_nonneg hp θ).2)
        (by linarith [Real.neg_one_le_cos k] : 0 ≤ 1 + Real.cos k)
    have hx1 := Real.neg_one_le_sin θ
    have hx2 := Real.sin_le_one θ
    rw [h0, bowl] at h1
    generalize Real.sin θ = x at *
    have h3 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have hδ := hp.δ_pos
    have h4 : 0 ≤ 4 * p.δ ^ 2 * (1 - x ^ 2) := by positivity
    have h5 : (p.Δ * x + p.b) ^ 2 = 0 := by nlinarith [sq_nonneg (p.Δ * x + p.b)]
    have h6 : 1 - x ^ 2 = 0 := by
      have : 4 * p.δ ^ 2 * (1 - x ^ 2) = 0 := by nlinarith
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    have h7 : p.b = -(p.Δ * x) := by have := pow_eq_zero_iff (two_ne_zero) |>.1 h5; linarith
    rw [h7, abs_neg, abs_mul, abs_of_pos hp.Δ_pos, ← Real.sqrt_sq_eq_abs, show x ^ 2 = 1 by linarith, Real.sqrt_one, mul_one]
  · intro h
    have hg : 0 ≤ gap p := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    refine le_antisymm ?_ hg
    rcases abs_choice p.b with e | e
    · have := gap_least hp Real.pi (-(Real.pi / 2))
      have h1 := field_sq p Real.pi (-(Real.pi / 2))
      rw [Real.sin_neg, Real.sin_pi_div_two, Real.cos_pi, bowl, show p.b = p.Δ by rw [← h, e]] at h1
      have : size (field p Real.pi (-(Real.pi / 2))) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by rw [h1]; ring)
      linarith
    · have := gap_least hp Real.pi (Real.pi / 2)
      have h1 := field_sq p Real.pi (Real.pi / 2)
      rw [Real.sin_pi_div_two, Real.cos_pi, bowl, show p.b = -p.Δ by rw [← h, e]; ring] at h1
      have : size (field p Real.pi (Real.pi / 2)) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by rw [h1]; ring)
      linarith

end QMKitChecks.RiceMele
