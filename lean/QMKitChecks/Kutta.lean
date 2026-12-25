/-
The classical method of Runge and Kutta for a linear equation of motion that changes with time, as `js/stirap.js` uses it, and how fast its error falls.
-/
import QMKitChecks.Adiabatic

/-!
# The order of the method of Runge and Kutta

A state of real numbers moves by `ψ' = A(t)ψ`. The code takes the slope four times in a step `h`: at the start, twice in the middle and at the end, each from a
state that the slope before leads to, and
goes on with a sixth, two sixths, two sixths and a sixth of them.

* `one_kutta` : a step from a state on the motion is off by `C h⁵` at most, with one `C` for all times.
* `kutta_error` : after any number of steps of `h ≤ 1` the state is off by `C h⁴` at most. So half the step leaves a sixteenth of the error.

It is needed that `A` never makes a state longer, and that it is as smooth as `Smooth4` says: near every time it is a polynomial of the third degree but for
`C h⁴`.
-/

namespace QMKitChecks.Kutta

open Finset Matrix Adiabatic

variable {ι : Type*} [Fintype ι]

/-- One step of the code: `k1` to `k4`, and what `y` becomes. -/
noncomputable def kutta (A : ℝ → (ι → ℝ) →ₗ[ℝ] ι → ℝ) (t h : ℝ) (y : ι → ℝ) : ι → ℝ :=
  let k1 := A t y
  let k2 := A (t + h / 2) (y + (h / 2) • k1)
  let k3 := A (t + h / 2) (y + (h / 2) • k2)
  let k4 := A (t + h) (y + h • k3)
  y + (h / 6) • (k1 + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4)

/-- `A` has a bound, and near every time up to `T` it is a polynomial of the third degree with bounded coefficients, but for `B h⁴`. -/
structure Smooth4 (A : ℝ → (ι → ℝ) →ₗ[ℝ] ι → ℝ) (T B : ℝ) (a₀ a₁ a₂ a₃ : ℝ → (ι → ℝ) →ₗ[ℝ] ι → ℝ) : Prop where
  pos : 0 ≤ B
  size_le : ∀ t u, size (A t u) ≤ B * size u
  a₀_le : ∀ t, 0 ≤ t → t ≤ T → ∀ u, size (a₀ t u) ≤ B * size u
  a₁_le : ∀ t, 0 ≤ t → t ≤ T → ∀ u, size (a₁ t u) ≤ B * size u
  a₂_le : ∀ t, 0 ≤ t → t ≤ T → ∀ u, size (a₂ t u) ≤ B * size u
  a₃_le : ∀ t, 0 ≤ t → t ≤ T → ∀ u, size (a₃ t u) ≤ B * size u
  near : ∀ t, 0 ≤ t → t ≤ T → ∀ h, 0 ≤ h → h ≤ 1 → ∀ u, size (A (t + h) u - (a₀ t u + h • a₁ t u + h ^ 2 • a₂ t u + h ^ 3 • a₃ t u)) ≤ B * h ^ 4 * size u

/-- `f(t, h)` is a polynomial of the third degree in `h` but for `C h⁴`, with one `C` for all `t` up to `T`, which also bounds the coefficients. -/
def Jet (T : ℝ) (f : ℝ → ℝ → ι → ℝ) (u₀ u₁ u₂ u₃ : ℝ → ι → ℝ) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t → t ≤ T → size (u₀ t) ≤ C ∧ size (u₁ t) ≤ C ∧ size (u₂ t) ≤ C ∧ size (u₃ t) ≤ C ∧
    ∀ h, 0 ≤ h → h ≤ 1 → size (f t h - (u₀ t + h • u₁ t + h ^ 2 • u₂ t + h ^ 3 • u₃ t)) ≤ C * h ^ 4

lemma size_smul_le {r c : ℝ} (hr : |r| ≤ 1) {u : ι → ℝ} (h : size u ≤ c) : size (r • u) ≤ c := by
  rw [size_smul]
  exact (mul_le_mul hr h (size_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))

lemma Jet.const {T : ℝ} {y : ℝ → ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, 0 ≤ t → t ≤ T → size (y t) ≤ C) : Jet T (fun t _ => y t) y 0 0 0 :=
  ⟨C, hC, fun t h1 h2 => ⟨h t h1 h2, by simpa [size_zero] using hC, by simpa [size_zero] using hC, by simpa [size_zero] using hC,
      fun r h3 _ => by simp [size_zero]; positivity⟩⟩

/-- A step along a slope. -/
lemma Jet.push {T : ℝ} {k : ℝ → ℝ → ι → ℝ} {c₀ c₁ c₂ c₃ y : ℝ → ι → ℝ} (hk : Jet T k c₀ c₁ c₂ c₃) {Y : ℝ} (hY : 0 ≤ Y)
    (hy : ∀ t, 0 ≤ t → t ≤ T → size (y t) ≤ Y) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    Jet T (fun t h => y t + (κ * h) • k t h) y (fun t => κ • c₀ t) (fun t => κ • c₁ t) (fun t => κ • c₂ t) := by
  obtain ⟨C, hC, H⟩ := hk
  have hκ : |κ| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  refine ⟨Y + 2 * C, by positivity, fun t t0 t1 => ?_⟩
  obtain ⟨b0, b1, b2, b3, b4⟩ := H t t0 t1
  refine ⟨(hy t t0 t1).trans (by linarith), (size_smul_le hκ b0).trans (by linarith), (size_smul_le hκ b1).trans (by linarith),
      (size_smul_le hκ b2).trans (by linarith), fun h h2 h3 => ?_⟩
  have e : y t + (κ * h) • k t h - (y t + h • κ • c₀ t + h ^ 2 • κ • c₁ t + h ^ 3 • κ • c₂ t)
      = (κ * h) • (k t h - (c₀ t + h • c₁ t + h ^ 2 • c₂ t + h ^ 3 • c₃ t)) + (κ * h ^ 4) • c₃ t := by module
  rw [e]
  refine (size_add _ _).trans ?_
  rw [size_smul, size_smul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have g1 : κ * h * size (k t h - (c₀ t + h • c₁ t + h ^ 2 • c₂ t + h ^ 3 • c₃ t)) ≤ 1 * (C * h ^ 4) :=
    mul_le_mul (by nlinarith) (b4 h h2 h3) (size_nonneg _) zero_le_one
  have g2 : κ * h ^ 4 * size (c₃ t) ≤ 1 * h ^ 4 * C := mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) b3 (size_nonneg _) (by positivity)
  have : 0 ≤ Y * h ^ 4 := by positivity
  linarith

section
variable {A : ℝ → (ι → ℝ) →ₗ[ℝ] ι → ℝ} {T B : ℝ} {a₀ a₁ a₂ a₃ : ℝ → (ι → ℝ) →ₗ[ℝ] ι → ℝ} (hA : Smooth4 A T B a₀ a₁ a₂ a₃)
include hA

/-- A slope, taken at the share `κ` of the step. -/
lemma Jet.slope {f : ℝ → ℝ → ι → ℝ} {u₀ u₁ u₂ u₃ : ℝ → ι → ℝ} (hf : Jet T f u₀ u₁ u₂ u₃) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) :
    Jet T (fun t h => A (t + κ * h) (f t h)) (fun t => a₀ t (u₀ t)) (fun t => a₀ t (u₁ t) + κ • a₁ t (u₀ t))
        (fun t => a₀ t (u₂ t) + κ • a₁ t (u₁ t) + κ ^ 2 • a₂ t (u₀ t))
      (fun t => a₀ t (u₃ t) + κ • a₁ t (u₂ t) + κ ^ 2 • a₂ t (u₁ t) + κ ^ 3 • a₃ t (u₀ t)) := by
  obtain ⟨C, hC, H⟩ := hf
  have hB := hA.pos
  have hκ : |κ| ≤ 1 := by rw [abs_of_nonneg h0]; exact h1
  have hκ2 : |κ ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hκ
  have hκ3 : |κ ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hκ
  refine ⟨11 * (B * C), by positivity, fun t t0 t1 => ?_⟩
  obtain ⟨b0, b1, b2, b3, b4⟩ := H t t0 t1
  have l : ∀ {a : (ι → ℝ) →ₗ[ℝ] ι → ℝ} {u : ι → ℝ}, (∀ u, size (a u) ≤ B * size u) → size u ≤ C → size (a u) ≤ B * C :=
      fun ha hu => (ha _).trans (mul_le_mul_of_nonneg_left hu hB)
  have m0 := hA.a₀_le t t0 t1; have m1 := hA.a₁_le t t0 t1; have m2 := hA.a₂_le t t0 t1; have m3 := hA.a₃_le t t0 t1
  have hBC : 0 ≤ B * C := by positivity
  refine ⟨(l m0 b0).trans (by linarith), ?_, ?_, ?_, fun h h2 h3 => ?_⟩
  · refine (size_add _ _).trans ?_; have := l m0 b1; have := size_smul_le hκ (l m1 b0); linarith
  · refine (size_add _ _).trans ((add_le_add_left (size_add _ _) _).trans ?_)
    have := l m0 b2; have := size_smul_le hκ (l m1 b1); have := size_smul_le hκ2 (l m2 b0); linarith
  · refine (size_add _ _).trans ((add_le_add_left ((size_add _ _).trans (add_le_add_left (size_add _ _) _)) _).trans ?_)
    have := l m0 b3; have := size_smul_le hκ (l m1 b2); have := size_smul_le hκ2 (l m2 b1); have := size_smul_le hκ3 (l m3 b0); linarith
  · obtain ⟨P, hP⟩ : ∃ P, P = u₀ t + h • u₁ t + h ^ 2 • u₂ t + h ^ 3 • u₃ t := ⟨_, rfl⟩
    have hh : |h| ≤ 1 := by rw [abs_of_nonneg h2]; exact h3
    have hh2 : |h ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hh
    have hh3 : |h ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hh
    have sP : size P ≤ 4 * C := by
      rw [hP]
      refine (size_add _ _).trans ((add_le_add_left ((size_add _ _).trans (add_le_add_left (size_add _ _) _)) _).trans ?_)
      have := size_smul_le hh b1; have := size_smul_le hh2 b2; have := size_smul_le hh3 b3; linarith
    have e : A (t + κ * h) (f t h) - (a₀ t (u₀ t) + h • (a₀ t (u₁ t) + κ • a₁ t (u₀ t)) + h ^ 2 • (a₀ t (u₂ t) + κ • a₁ t (u₁ t) + κ ^ 2 • a₂ t (u₀ t))
        + h ^ 3 • (a₀ t (u₃ t) + κ • a₁ t (u₂ t) + κ ^ 2 • a₂ t (u₁ t) + κ ^ 3 • a₃ t (u₀ t)))
        = A (t + κ * h) (f t h - P) + (A (t + κ * h) P - (a₀ t P + (κ * h) • a₁ t P + (κ * h) ^ 2 • a₂ t P + (κ * h) ^ 3 • a₃ t P))
          + h ^ 4 • ((κ • a₁ t (u₃ t) + κ ^ 2 • a₂ t (u₂ t) + κ ^ 3 • a₃ t (u₁ t)) + (h • κ ^ 2 • a₂ t (u₃ t) + h • κ ^ 3 • a₃ t (u₂ t)) + h ^ 2 • κ ^ 3 • a₃ t
              (u₃ t)) := by
      rw [map_sub, hP]
      simp only [map_add, map_smul]
      module
    rw [e]
    have g1 : size (A (t + κ * h) (f t h - P)) ≤ B * (C * h ^ 4) := (hA.size_le _ _).trans (mul_le_mul_of_nonneg_left (by rw [hP]; exact b4 h h2 h3) hB)
    have g2 := hA.near t t0 t1 (κ * h) (by positivity) (by nlinarith) P
    have g2' : B * (κ * h) ^ 4 * size P ≤ B * h ^ 4 * (4 * C) := by
      have : (κ * h) ^ 4 ≤ h ^ 4 := pow_le_pow_left₀ (by positivity) (by nlinarith) 4
      exact mul_le_mul (mul_le_mul_of_nonneg_left this hB) sP (size_nonneg _) (by positivity)
    have g3 : size ((κ • a₁ t (u₃ t) + κ ^ 2 • a₂ t (u₂ t) + κ ^ 3 • a₃ t (u₁ t)) + (h • κ ^ 2 • a₂ t (u₃ t) + h • κ ^ 3 • a₃ t (u₂ t)) + h ^ 2 • κ ^ 3 • a₃ t
        (u₃ t)) ≤ 6 * (B * C) := by
      have s1 := size_smul_le hκ (l m1 b3); have s2 := size_smul_le hκ2 (l m2 b2); have s3 := size_smul_le hκ3 (l m3 b1)
      have s4 := size_smul_le hh (size_smul_le hκ2 (l m2 b3)); have s5 := size_smul_le hh (size_smul_le hκ3 (l m3 b2)); have s6 :=
          size_smul_le hh2 (size_smul_le hκ3 (l m3 b3))
      have q1 := size_add (κ • a₁ t (u₃ t) + κ ^ 2 • a₂ t (u₂ t) + κ ^ 3 • a₃ t (u₁ t) + (h • κ ^ 2 • a₂ t (u₃ t) + h • κ ^ 3 • a₃ t (u₂ t)))
          (h ^ 2 • κ ^ 3 • a₃ t (u₃ t))
      have q2 := size_add (κ • a₁ t (u₃ t) + κ ^ 2 • a₂ t (u₂ t) + κ ^ 3 • a₃ t (u₁ t)) (h • κ ^ 2 • a₂ t (u₃ t) + h • κ ^ 3 • a₃ t (u₂ t))
      have q3 := size_add (κ • a₁ t (u₃ t) + κ ^ 2 • a₂ t (u₂ t)) (κ ^ 3 • a₃ t (u₁ t))
      have q4 := size_add (κ • a₁ t (u₃ t)) (κ ^ 2 • a₂ t (u₂ t))
      have q5 := size_add (h • κ ^ 2 • a₂ t (u₃ t)) (h • κ ^ 3 • a₃ t (u₂ t))
      linarith
    refine (size_add _ _).trans ((add_le_add (size_add _ _) (le_of_eq (size_smul _ _))).trans ?_)
    rw [abs_of_nonneg (by positivity : 0 ≤ h ^ 4)]
    have g4 := mul_le_mul_of_nonneg_left g3 (by positivity : 0 ≤ h ^ 4)
    linarith

omit hA in
omit [Fintype ι] in
lemma poly_deriv (c₀ c₁ c₂ c₃ c₄ : ι → ℝ) (s : ℝ) (i : ι) : HasDerivAt (fun s : ℝ => (c₀ + s • c₁ + s ^ 2 • c₂ + s ^ 3 • c₃ + s ^ 4 • c₄) i)
    ((c₁ + s • (2 : ℝ) • c₂ + s ^ 2 • (3 : ℝ) • c₃ + s ^ 3 • (4 : ℝ) • c₄) i) s := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h := ((((hasDerivAt_const s (c₀ i)).fun_add ((hasDerivAt_id' s).mul_const (c₁ i))).fun_add ((hasDerivAt_pow 2 s).mul_const (c₂ i))).fun_add
      ((hasDerivAt_pow 3 s).mul_const (c₃ i))).fun_add
    ((hasDerivAt_pow 4 s).mul_const (c₄ i))
  exact h.congr_deriv (by push_cast; ring)

/-- **One step is off by the fifth power of its length**, from any state on the motion, with one constant for all times. -/
theorem one_kutta (hc : ∀ t u, A t u ⬝ᵥ u ≤ 0) {ψ : ℝ → ι → ℝ} (hψ : ∀ t, 0 ≤ t → t ≤ T → ∀ i, HasDerivAt (fun t => ψ t i) (A t (ψ t) i) t) {Y : ℝ} (hY : 0 ≤ Y)
    (sψ : ∀ t, 0 ≤ t → t ≤ T → size (ψ t) ≤ Y) : ∃ C, 0 ≤ C ∧ ∀ t h, 0 ≤ t → 0 ≤ h → h ≤ 1 → t + h ≤ T → size (ψ (t + h) - kutta A t h (ψ t)) ≤ C * h ^ 5 := by
  -- the motion as a polynomial of the fourth degree
  let b₁ : ℝ → ι → ℝ := fun t => a₀ t (ψ t)
  let b₂ : ℝ → ι → ℝ := fun t => (1 / 2 : ℝ) • (a₀ t (b₁ t) + a₁ t (ψ t))
  let b₃ : ℝ → ι → ℝ := fun t => (1 / 3 : ℝ) • (a₀ t (b₂ t) + a₁ t (b₁ t) + a₂ t (ψ t))
  let b₄ : ℝ → ι → ℝ := fun t => (1 / 4 : ℝ) • (a₀ t (b₃ t) + a₁ t (b₂ t) + a₂ t (b₁ t) + a₃ t (ψ t))
  have hB := hA.pos
  have up : ∀ (a : ℝ → (ι → ℝ) →ₗ[ℝ] ι → ℝ) (u : ℝ → ι → ℝ), (∀ t, 0 ≤ t → t ≤ T → ∀ u, size (a t u) ≤ B * size u)
      → (∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (u t) ≤ c) →
      ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (a t (u t)) ≤ c := fun a u ha ⟨c, hc0, hu⟩ =>
    ⟨B * c, by positivity, fun t t0 t1 => (ha t t0 t1 _).trans (mul_le_mul_of_nonneg_left (hu t t0 t1) hB)⟩
  obtain ⟨c1, c1', s1⟩ := up a₀ ψ hA.a₀_le ⟨Y, hY, sψ⟩
  have more : ∀ (r : ℝ) (u v : ℝ → ι → ℝ), |r| ≤ 1 → (∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (u t) ≤ c) → (∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (v t) ≤ c) →
      ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (r • (u t + v t)) ≤ c := fun r u v hr ⟨c, hc0, hu⟩ ⟨d, hd0, hv⟩ =>
    ⟨c + d, by positivity, fun t t0 t1 => size_smul_le hr ((size_add _ _).trans (add_le_add (hu t t0 t1) (hv t t0 t1)))⟩
  have plus : ∀ (u v : ℝ → ι → ℝ), (∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (u t) ≤ c) → (∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (v t) ≤ c) →
      ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (u t + v t) ≤ c := fun u v ⟨c, hc0, hu⟩ ⟨d, hd0, hv⟩ =>
    ⟨c + d, by positivity, fun t t0 t1 => (size_add _ _).trans (add_le_add (hu t t0 t1) (hv t t0 t1))⟩
  have B0 : ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (ψ t) ≤ c := ⟨Y, hY, sψ⟩
  have B1 := up a₀ ψ hA.a₀_le B0
  have B2 : ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (b₂ t) ≤ c := more (1 / 2) _ _ (by norm_num [abs_of_pos]) (up a₀ b₁ hA.a₀_le B1) (up a₁ ψ hA.a₁_le B0)
  have B3 : ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (b₃ t) ≤ c :=
    more (1 / 3) _ _ (by norm_num [abs_of_pos]) (plus _ _ (up a₀ b₂ hA.a₀_le B2) (up a₁ b₁ hA.a₁_le B1)) (up a₂ ψ hA.a₂_le B0)
  have B4 : ∃ c, 0 ≤ c ∧ ∀ t, 0 ≤ t → t ≤ T → size (b₄ t) ≤ c :=
    more (1 / 4) _ _ (by norm_num [abs_of_pos]) (plus _ _ (plus _ _ (up a₀ b₃ hA.a₀_le B3) (up a₁ b₂ hA.a₁_le B2)) (up a₂ b₁ hA.a₂_le B1)) (up a₃ ψ hA.a₃_le B0)
  let q : ℝ → ℝ → ι → ℝ := fun t h => ψ t + h • b₁ t + h ^ 2 • b₂ t + h ^ 3 • b₃ t + h ^ 4 • b₄ t
  have Jq : Jet T q ψ b₁ b₂ b₃ := by
    obtain ⟨d1, e1, f1⟩ := B1; obtain ⟨d2, e2, f2⟩ := B2; obtain ⟨d3, e3, f3⟩ := B3; obtain ⟨d4, e4, f4⟩ := B4
    refine ⟨Y + d1 + d2 + d3 + d4, by positivity, fun t t0 t1 => ⟨(sψ t t0 t1).trans (by linarith), (f1 t t0 t1).trans (by linarith),
        (f2 t t0 t1).trans (by linarith), (f3 t t0 t1).trans (by linarith),
      fun h h2 h3 => ?_⟩⟩
    rw [show q t h - (ψ t + h • b₁ t + h ^ 2 • b₂ t + h ^ 3 • b₃ t) = h ^ 4 • b₄ t by simp only [q]; module, size_smul, abs_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right ((f4 t t0 t1).trans (by linarith)) (by positivity)
  obtain ⟨C₁, hC₁, H₁⟩ := Jq.slope hA (κ := 1) zero_le_one le_rfl
  have off : ∀ t h, 0 ≤ t → 0 ≤ h → h ≤ 1 → t + h ≤ T → size (ψ (t + h) - q t h) ≤ C₁ * h ^ 5 := fun t h t0 h2 h3 t1 => by
    have := carried (y := fun s => ψ (t + s) - q t s) (z := fun s => A (t + s) (ψ (t + s))
        - (b₁ t + s • (2 : ℝ) • b₂ t + s ^ 2 • (3 : ℝ) • b₃ t + s ^ 3 • (4 : ℝ) • b₄ t)) (a := 0) (b := h)
      (F := C₁ * h ^ 4) (by positivity) h2 (fun s s0 s1 i => ?_) fun s s0 s1 => ?_
    · have z : ψ (t + 0) - q t 0 = 0 := by simp [q]
      rw [z, size_zero, zero_add, sub_zero] at this
      exact this.trans (le_of_eq (by ring))
    · have d := (hψ (t + s) (by linarith) (by linarith) i).comp s ((hasDerivAt_id' s).const_add t)
      rw [mul_one] at d
      exact d.sub (poly_deriv (ψ t) (b₁ t) (b₂ t) (b₃ t) (b₄ t) s i)
    · have e : A (t + s) (ψ (t + s)) - (b₁ t + s • (2 : ℝ) • b₂ t + s ^ 2 • (3 : ℝ) • b₃ t + s ^ 3 • (4 : ℝ) • b₄ t)
          = A (t + s) (ψ (t + s) - q t s) + (A (t + 1 * s) (q t s) - (a₀ t (ψ t) + s • (a₀ t (b₁ t) + (1 : ℝ) • a₁ t (ψ t))
              + s ^ 2 • (a₀ t (b₂ t) + (1 : ℝ) • a₁ t (b₁ t) + (1 : ℝ) ^ 2 • a₂ t (ψ t))
            + s ^ 3 • (a₀ t (b₃ t) + (1 : ℝ) • a₁ t (b₂ t) + (1 : ℝ) ^ 2 • a₂ t (b₁ t) + (1 : ℝ) ^ 3 • a₃ t (ψ t)))) := by
        have e2 : (2 : ℝ) • b₂ t = a₀ t (b₁ t) + (1 : ℝ) • a₁ t (ψ t) := by simp only [b₂]; module
        have e3 : (3 : ℝ) • b₃ t = a₀ t (b₂ t) + (1 : ℝ) • a₁ t (b₁ t) + (1 : ℝ) ^ 2 • a₂ t (ψ t) := by simp only [b₃]; module
        have e4 : (4 : ℝ) • b₄ t = a₀ t (b₃ t) + (1 : ℝ) • a₁ t (b₂ t) + (1 : ℝ) ^ 2 • a₂ t (b₁ t) + (1 : ℝ) ^ 3 • a₃ t (ψ t) := by simp only [b₄]; module
        rw [e2, e3, e4, map_sub, one_mul]
        abel
      rw [e, add_dotProduct]
      have g1 := hc (t + s) (ψ (t + s) - q t s)
      have g2 := (H₁ t t0 (by linarith)).2.2.2.2 s s0 (by linarith)
      have g3 : C₁ * s ^ 4 ≤ C₁ * h ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s0 s1 4) hC₁
      have g4 := (dot_le _ (ψ (t + s) - q t s)).trans (mul_le_mul_of_nonneg_right (g2.trans g3) (size_nonneg _))
      linarith
  -- the four slopes
  have now : ∀ t, 0 ≤ t → t ≤ T → ∀ u, A t u = a₀ t u := fun t t0 t1 u => by
    have := hA.near t t0 t1 0 le_rfl zero_le_one u
    simp only [add_zero, zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul] at this
    exact sub_eq_zero.1 (size_eq_zero this)
  have J1 : Jet T (fun t _ => a₀ t (ψ t)) (fun t => a₀ t (ψ t)) 0 0 0 := Jet.const c1' s1
  have J2 := (J1.push hY sψ (κ := 1 / 2) (by norm_num) (by norm_num)).slope hA (κ := 1 / 2) (by norm_num) (by norm_num)
  have J3 := (J2.push hY sψ (κ := 1 / 2) (by norm_num) (by norm_num)).slope hA (κ := 1 / 2) (by norm_num) (by norm_num)
  have J4 := (J3.push hY sψ (κ := 1) (by norm_num) (by norm_num)).slope hA (κ := 1) (by norm_num) (by norm_num)
  obtain ⟨C₂, hC₂, H₂⟩ := J2
  obtain ⟨C₃, hC₃, H₃⟩ := J3
  obtain ⟨C₄, hC₄, H₄⟩ := J4
  refine ⟨C₁ + (2 * C₂ + 2 * C₃ + C₄), by positivity, fun t h t0 h2 h3 t1 => ?_⟩
  have tT : t ≤ T := by linarith
  have g2 := (H₂ t t0 tT).2.2.2.2 h h2 h3
  have g3 := (H₃ t t0 tT).2.2.2.2 h h2 h3
  have g4 := (H₄ t t0 tT).2.2.2.2 h h2 h3
  beta_reduce at g2 g3 g4
  simp only [Pi.zero_apply, smul_zero, map_zero, zero_add, add_zero] at g2 g3 g4
  have half : (1 / 2 : ℝ) * h = h / 2 := by ring
  simp only [half, one_mul] at g2 g3 g4
  rw [kutta, now t t0 tT]
  generalize A (t + h / 2) (ψ t + (h / 2) • a₀ t (ψ t)) = k2 at *
  generalize A (t + h / 2) (ψ t + (h / 2) • k2) = k3 at *
  generalize A (t + h) (ψ t + h • k3) = k4 at *
  have join : ∀ P₂ P₃ P₄ : ι → ℝ, size (k2 - P₂) ≤ C₂ * h ^ 4 → size (k3 - P₃) ≤ C₃ * h ^ 4 → size (k4 - P₄) ≤ C₄ * h ^ 4 →
      q t h = ψ t + (h / 6) • (a₀ t (ψ t) + (2 : ℝ) • P₂ + (2 : ℝ) • P₃ + P₄) →
      size (ψ (t + h) - (ψ t + (h / 6) • (a₀ t (ψ t) + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4))) ≤ (C₁ + (2 * C₂ + 2 * C₃ + C₄)) * h ^ 5 := fun P₂ P₃ P₄ e2 e3 e4 e => by
    have : ψ (t + h) - (ψ t + (h / 6) • (a₀ t (ψ t) + (2 : ℝ) • k2 + (2 : ℝ) • k3 + k4))
        = (ψ (t + h) - q t h) - ((h / 3) • (k2 - P₂) + (h / 3) • (k3 - P₃) + (h / 6) • (k4 - P₄)) := by rw [e]; module
    rw [this]
    refine (size_sub _ _).trans ((add_le_add (off t h t0 h2 h3 t1) ((size_add _ _).trans (add_le_add_left (size_add _ _) _))).trans ?_)
    rw [size_smul, size_smul, size_smul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have m2 := mul_le_mul_of_nonneg_left e2 h2; have m3 := mul_le_mul_of_nonneg_left e3 h2; have m4 := mul_le_mul_of_nonneg_left e4 h2
    have n2 : 0 ≤ C₂ * h ^ 5 := by positivity
    have n3 : 0 ≤ C₃ * h ^ 5 := by positivity
    have n4 : 0 ≤ C₄ * h ^ 5 := by positivity
    linarith
  refine join _ _ _ g2 g3 g4 ?_
  simp only [q, b₁, b₂, b₃, b₄, map_add, map_smul]
  module

/-- What one step makes of a difference between two states: it grows by the factor `1 + hL` at most. -/
lemma kutta_apart (t : ℝ) {h : ℝ} (h2 : 0 ≤ h) (h3 : h ≤ 1) (u v : ι → ℝ) : size (kutta A t h u - kutta A t h v) ≤ (1 + h * (B * (1 + B * (1 + B * (1 + B)))))
    * size (u - v) := by
  have hB := hA.pos
  have e : kutta A t h u - kutta A t h v = kutta A t h (u - v) := by
    simp only [kutta, map_add, map_smul, map_sub]; module
  rw [e]
  generalize u - v = w
  have s := size_nonneg w
  have grow : ∀ {k : ι → ℝ} {c κ : ℝ}, 0 ≤ c → 0 ≤ κ → κ ≤ 1 → size k ≤ c * size w → size (w + κ • k) ≤ (1 + c) * size w := fun {k c κ} hc h0 h1 hk => by
    refine (size_add _ _).trans ?_
    have := size_smul_le (r := κ) (by rw [abs_of_nonneg h0]; exact h1) hk
    linarith
  have k1 := hA.size_le t w
  have k2 := (hA.size_le (t + h / 2) (w + (h / 2) • A t w)).trans (mul_le_mul_of_nonneg_left (grow hB (by linarith) (by linarith) k1) hB)
  rw [← mul_assoc] at k2
  have k3 := (hA.size_le (t + h / 2) (w + (h / 2) • A (t + h / 2) (w + (h / 2) • A t w))).trans
      (mul_le_mul_of_nonneg_left (grow (by positivity) (by linarith) (by linarith) k2) hB)
  rw [← mul_assoc] at k3
  have k4 := (hA.size_le (t + h) (w + h • A (t + h / 2) (w + (h / 2) • A (t + h / 2) (w + (h / 2) • A t w)))).trans
      (mul_le_mul_of_nonneg_left (grow (by positivity) h2 h3 k3) hB)
  rw [← mul_assoc] at k4
  rw [kutta]
  refine (size_add _ _).trans ?_
  rw [size_smul, abs_of_nonneg (by positivity)]
  have l1 : B ≤ B * (1 + B * (1 + B * (1 + B))) := le_mul_of_one_le_right hB (by have : 0 ≤ B * (1 + B * (1 + B)) := by positivity
                                                                                 linarith)
  have l2 : B * (1 + B) ≤ B * (1 + B * (1 + B * (1 + B))) := by
    have : B ≤ B * (1 + B * (1 + B)) := le_mul_of_one_le_right hB (by have : 0 ≤ B * (1 + B) := by positivity
                                                                      linarith)
    exact mul_le_mul_of_nonneg_left (by linarith) hB
  have l3 : B * (1 + B * (1 + B)) ≤ B * (1 + B * (1 + B * (1 + B))) := by
    have : B ≤ B * (1 + B) := le_mul_of_one_le_right hB (by linarith)
    have := mul_le_mul_of_nonneg_left (by linarith : 1 + B ≤ 1 + B * (1 + B)) hB
    exact mul_le_mul_of_nonneg_left (by linarith) hB
  generalize B * (1 + B * (1 + B * (1 + B))) = L at *
  have m1 := k1.trans (mul_le_mul_of_nonneg_right l1 s)
  have m2 := k2.trans (mul_le_mul_of_nonneg_right l2 s)
  have m3 := k3.trans (mul_le_mul_of_nonneg_right l3 s)
  have all : size (A t w + (2 : ℝ) • A (t + h / 2) (w + (h / 2) • A t w) + (2 : ℝ) • A (t + h / 2) (w + (h / 2) • A (t + h / 2) (w + (h / 2) • A t w))
      + A (t + h) (w + h • A (t + h / 2) (w + (h / 2) • A (t + h / 2) (w + (h / 2) • A t w)))) ≤ 6 * (L * size w) := by
    refine (size_add _ _).trans ((add_le_add_left ((size_add _ _).trans (add_le_add_left (size_add _ _) _)) _).trans ?_)
    rw [size_smul, size_smul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have := mul_le_mul_of_nonneg_left all (by positivity : 0 ≤ h / 6)
  linarith

omit hA in
variable (A) in
/-- The loop: `y` after `i` steps of `h`. -/
noncomputable def kuttas (h : ℝ) (y : ι → ℝ) : ℕ → ι → ℝ
  | 0 => y
  | i + 1 => kutta A (i * h) h (kuttas h y i)

/-- **The loop is off by the fourth power of the step**, all the way up to the time `T`. -/
theorem kutta_error (hc : ∀ t u, A t u ⬝ᵥ u ≤ 0) {ψ : ℝ → ι → ℝ} (hψ : ∀ t, 0 ≤ t → t ≤ T → ∀ i, HasDerivAt (fun t => ψ t i) (A t (ψ t) i) t) {Y : ℝ} (hY : 0 ≤ Y)
    (sψ : ∀ t, 0 ≤ t → t ≤ T → size (ψ t) ≤ Y) (hT : 0 ≤ T) :
    ∃ C, 0 ≤ C ∧ ∀ h, 0 ≤ h → h ≤ 1 → ∀ i : ℕ, i * h ≤ T → size (kuttas A h (ψ 0) i - ψ (i * h)) ≤ C * h ^ 4 := by
  obtain ⟨C, hC, H⟩ := one_kutta hA hc hψ hY sψ
  have hB := hA.pos
  obtain ⟨L, hL⟩ : ∃ L, L = B * (1 + B * (1 + B * (1 + B))) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  refine ⟨C * T * Real.exp (L * T), by positivity, fun h h2 h3 i hi => ?_⟩
  have key : ∀ i : ℕ, i * h ≤ T → size (kuttas A h (ψ 0) i - ψ (i * h)) ≤ C * h ^ 4 * (i * h) * Real.exp (L * (i * h)) := fun i => by
    induction i with
    | zero => intro _; simp [kuttas, size_zero]
    | succ i ih =>
      intro hi
      have e : ((i + 1 : ℕ) : ℝ) * h = i * h + h := by push_cast; ring
      rw [e] at hi ⊢
      have i0 : (0 : ℝ) ≤ i * h := by positivity
      have ih := ih (by linarith)
      have a1 := kutta_apart hA (i * h) h2 h3 (kuttas A h (ψ 0) i) (ψ (i * h))
      rw [← hL] at a1
      have a2 := H (i * h) h i0 h2 h3 hi
      have d : kuttas A h (ψ 0) (i + 1) - ψ (i * h + h) = (kutta A (i * h) h (kuttas A h (ψ 0) i) - kutta A (i * h) h (ψ (i * h)))
          - (ψ (i * h + h) - kutta A (i * h) h (ψ (i * h))) := by
        rw [kuttas]; abel
      rw [d]
      refine (size_sub _ _).trans ((add_le_add a1 a2).trans ?_)
      have g1 : 1 + h * L ≤ Real.exp (L * h) := by have := Real.add_one_le_exp (L * h); linarith
      have g2 : 1 ≤ Real.exp (L * (i * h + h)) := Real.one_le_exp (by positivity)
      have g3 : Real.exp (L * (i * h + h)) = Real.exp (L * h) * Real.exp (L * (i * h)) := by rw [← Real.exp_add]; congr 1; ring
      calc _ ≤ Real.exp (L * h) * (C * h ^ 4 * (i * h) * Real.exp (L * (i * h))) + C * h ^ 5 * 1 := by
            rw [mul_one]; exact add_le_add_left (mul_le_mul g1 ih (size_nonneg _) (Real.exp_pos _).le) _
        _ ≤ C * h ^ 4 * (i * h) * Real.exp (L * (i * h + h)) + C * h ^ 5 * Real.exp (L * (i * h + h)) := by
            refine add_le_add (le_of_eq (by rw [g3]; ring)) (mul_le_mul_of_nonneg_left g2 (by positivity))
        _ = _ := by ring
  refine (key i hi).trans ?_
  have i0 : (0 : ℝ) ≤ i * h := by positivity
  calc C * h ^ 4 * (i * h) * Real.exp (L * (i * h)) ≤ C * h ^ 4 * T * Real.exp (L * T) := by gcongr
    _ = _ := by ring

end

end QMKitChecks.Kutta
