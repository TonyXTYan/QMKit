/-
The momentum axis, the measure-aware transform and the kinetic step of a periodic QMKit grid.
-/
import QMKitChecks.Dft

/-!
# Grid conventions

A periodic grid has `n` points `x_j = x₀ + j dx` with `dx = L/n`, and momenta `k_m = (m - ⌊n/2⌋) dk`
with `dk = 2π/L`. The transform is `φ(k_m) = (dx/√2π) Σ_j ψ_j e^{-i k_m x_j}`
(`spec/conventions.md`, sections 2 and 3).

* `freq_src` : the reshuffle in `toK` and the one in `splitStep` agree about which FFT bin holds
  which momentum, for even and odd `n`.
* `toK_eq` : what `toK` computes is the sum in the conventions.
* `fromK_toK`, `toK_parseval` : it inverts, and `Σ|φ|² dk = Σ|ψ|² dx` with no correction factor.
* `kinetic_planeWave` : the kinetic step turns a plane wave of momentum `k_m` by exactly
  `e^{-iħk_m² dt/2m}`. So with `V = 0` the time step is exact for everything the grid holds.
* `linspace_spacing` : labels from `linspace(-π/dx, π/dx, n)` are too wide by `n/(n-1)`.
-/

namespace QMKitChecks

open Complex Finset
open scoped Real

/-- The signed frequency in FFT bin `j`: `j < n - ⌊n/2⌋ ? j : j - n`, as in `SplitStep` of
`js/qmkit.js`; NumPy's `fftfreq` is the same times `1/(n dx)`. -/
def freq (n j : ℕ) : ℤ := if j < n - n / 2 then (j : ℤ) else (j : ℤ) - n

/-- For even `n`, and so for the 2D kernel, `f < n/2 ? f : f - n` is the same thing. -/
theorem freq_of_even {n j : ℕ} (h : Even n) :
    freq n j = if j < n / 2 then (j : ℤ) else (j : ℤ) - n := by
  obtain ⟨r, rfl⟩ := h
  unfold freq
  split_ifs <;> omega

/-- The frequencies are the `n` whole numbers from `-⌊n/2⌋`. -/
theorem freq_mem {n j : ℕ} (h : j < n) :
    -((n / 2 : ℕ) : ℤ) ≤ freq n j ∧ freq n j < n - (n / 2 : ℕ) := by
  unfold freq
  split_ifs <;> omega

/-- `((m - h) % n + n) % n` with JavaScript's `%`, which keeps the sign of its left side. -/
def srcJS (n m : ℕ) : ℤ := (((m : ℤ) - (n / 2 : ℕ)).tmod n + n).tmod n

lemma srcJS_eq {n m : ℕ} (h : m < n) : srcJS n m = ((m : ℤ) - (n / 2 : ℕ)) % n := by
  unfold srcJS
  have hn : (0 : ℤ) < n := by omega
  have h1 : |((m : ℤ) - (n / 2 : ℕ))| < n := by rw [abs_lt]; omega
  have h2 : ((m : ℤ) - (n / 2 : ℕ)).tmod n = (m : ℤ) - (n / 2 : ℕ) := by
    rcases le_total 0 ((m : ℤ) - (n / 2 : ℕ)) with hs | hs
    · exact Int.tmod_eq_of_lt hs (by omega)
    · have : (-((m : ℤ) - (n / 2 : ℕ))).tmod n = -((m : ℤ) - (n / 2 : ℕ)) :=
        Int.tmod_eq_of_lt (by omega) (by omega)
      rw [Int.neg_tmod] at this
      omega
  rw [h2, Int.tmod_eq_emod_of_nonneg (by omega), Int.add_emod_right]

/-- The FFT bin that `toK` reads for entry `m` of the ascending momentum axis. -/
def src {n : ℕ} (m : Fin n) : Fin n :=
  ⟨((((m : ℕ) : ℤ) - (n / 2 : ℕ)) % n).toNat, by
    have := m.isLt
    have h1 := Int.emod_nonneg (((m : ℕ) : ℤ) - (n / 2 : ℕ)) (b := n) (by omega)
    have h2 := Int.emod_lt_of_pos (((m : ℕ) : ℤ) - (n / 2 : ℕ)) (b := n) (by omega)
    omega⟩

lemma src_cast {n : ℕ} (m : Fin n) :
    (((src m : Fin n) : ℕ) : ℤ) = (((m : ℕ) : ℤ) - (n / 2 : ℕ)) % n := by
  have := m.isLt
  have h1 := Int.emod_nonneg (((m : ℕ) : ℤ) - (n / 2 : ℕ)) (b := n) (by omega)
  simp only [src]
  omega

/-- The index that the code computes is `src`. -/
theorem srcJS_eq_src {n : ℕ} (m : Fin n) : srcJS n m = ((src m : Fin n) : ℕ) := by
  rw [srcJS_eq m.isLt, src_cast]

lemma src_cases {n : ℕ} (m : Fin n) :
    (((src m : Fin n) : ℕ) : ℤ) =
      if (m : ℕ) < n / 2 then ((m : ℕ) : ℤ) - (n / 2 : ℕ) + n else ((m : ℕ) : ℤ) - (n / 2 : ℕ) := by
  have := m.isLt
  rw [src_cast]
  split_ifs with h
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt] <;> omega
  · rw [Int.emod_eq_of_lt] <;> omega

/-- **The two reshuffles agree.** The bin that `toK` reads for `k_m = (m - ⌊n/2⌋) dk` is the one that
the kinetic step gives the frequency `m - ⌊n/2⌋`. -/
theorem freq_src {n : ℕ} (m : Fin n) :
    freq n ((src m : Fin n) : ℕ) = ((m : ℕ) : ℤ) - (n / 2 : ℕ) := by
  have h := src_cases m
  have := m.isLt
  unfold freq
  split_ifs at h ⊢ <;> omega

lemma src_injective {n : ℕ} : Function.Injective (src : Fin n → Fin n) := by
  intro a b h
  have ha := freq_src a
  have hb := freq_src b
  rw [h, hb] at ha
  exact Fin.ext (by omega)

/-- Every bin is read exactly once. -/
noncomputable def srcEquiv (n : ℕ) : Fin n ≃ Fin n :=
  Equiv.ofBijective src (Finite.injective_iff_bijective.mp src_injective)

@[simp] lemma srcEquiv_apply {n : ℕ} (m : Fin n) : srcEquiv n m = src m := rfl

/-! ## The grid -/

/-- A periodic grid: number of points, length and first point. -/
structure Grid where
  n : ℕ
  L : ℝ
  x₀ : ℝ
  n_pos : 0 < n
  L_pos : 0 < L

namespace Grid

variable (g : Grid)

noncomputable def dx : ℝ := g.L / g.n
noncomputable def dk : ℝ := 2 * π / g.L
noncomputable def x (j : Fin g.n) : ℝ := g.x₀ + g.dx * (j : ℕ)
/-- The ascending momentum axis. -/
noncomputable def k (m : Fin g.n) : ℝ := (((m : ℕ) : ℝ) - (g.n / 2 : ℕ)) * g.dk

lemma dx_pos : 0 < g.dx := div_pos g.L_pos (by exact_mod_cast g.n_pos)
lemma dk_pos : 0 < g.dk := div_pos (by positivity) g.L_pos

/-- `toK` of `js/qmkit.js` and `to_k` of the Python track: transform, reshuffle, move the origin,
scale. -/
noncomputable def toK (ψ : Fin g.n → ℂ) (m : Fin g.n) : ℂ :=
  dft ψ (src m) * exp (-(I * g.k m * g.x₀)) * (g.dx / √(2 * π) : ℝ)

/-- `fromK`: put the origin back, undo the reshuffle, inverse transform, scale. -/
noncomputable def fromK (φ : Fin g.n → ℂ) (j : Fin g.n) : ℂ :=
  idft (fun b => (φ ((srcEquiv g.n).symm b)) * exp (I * g.k ((srcEquiv g.n).symm b) * g.x₀)) j
    * (g.n * g.dk / √(2 * π) : ℝ)

lemma kx_eq (m j : Fin g.n) :
    I * g.k m * g.x j
      = 2 * π * I * ((((j : ℕ) : ℤ) * (((m : ℕ) : ℤ) - (g.n / 2 : ℕ)) : ℤ) : ℂ) / g.n
        + I * g.k m * g.x₀ := by
  have hn : (g.n : ℂ) ≠ 0 := by exact_mod_cast g.n_pos.ne'
  have hL : (g.L : ℂ) ≠ 0 := by exact_mod_cast g.L_pos.ne'
  simp only [k, x, dx, dk]
  generalize g.n / 2 = r
  push_cast
  field_simp
  ring

/-- The phase of a plane wave at a grid point splits into the FFT's root of unity and the origin's
phase. -/
lemma exp_kx (m j : Fin g.n) :
    exp (I * g.k m * g.x j)
      = exp (2 * π * I * (j : ℕ) * ((src m : Fin g.n) : ℕ) / g.n) * exp (I * g.k m * g.x₀) := by
  have hd : (g.n : ℤ) ∣ ((j : ℕ) : ℤ) * (((m : ℕ) : ℤ) - (g.n / 2 : ℕ))
      - ((j : ℕ) : ℤ) * (((src m : Fin g.n) : ℕ) : ℤ) := by
    rw [← mul_sub, src_cast]
    exact Dvd.dvd.mul_left (Int.dvd_self_sub_emod) _
  rw [kx_eq, exp_add, exp_two_pi_congr g.n_pos.ne' hd]
  congr 2
  push_cast
  ring

/-- **`toK` is the sum in the conventions**, `φ(k_m) = (dx/√2π) Σ_j ψ_j e^{-i k_m x_j}`. -/
theorem toK_eq (ψ : Fin g.n → ℂ) (m : Fin g.n) :
    g.toK ψ m = (g.dx / √(2 * π) : ℝ) * ∑ j, ψ j * exp (-(I * g.k m * g.x j)) := by
  simp only [toK, dft, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := congrArg (fun z => z⁻¹) (g.exp_kx m j)
  simp only [mul_inv, ← exp_neg] at h
  rw [h]
  ring

/-- **Round trip.** -/
theorem fromK_toK (ψ : Fin g.n → ℂ) : g.fromK (g.toK ψ) = ψ := by
  funext j
  have hn : (g.n : ℝ) ≠ 0 := by exact_mod_cast g.n_pos.ne'
  have hL := g.L_pos.ne'
  have hs : (√(2 * π)) * (√(2 * π)) = 2 * π := Real.mul_self_sqrt (by positivity)
  have hs0 : √(2 * π) ≠ 0 := by positivity
  have h : (fun b => (g.toK ψ ((srcEquiv g.n).symm b))
      * exp (I * g.k ((srcEquiv g.n).symm b) * g.x₀))
      = fun b => (g.dx / √(2 * π) : ℝ) * dft ψ b := by
    funext b
    simp only [toK]
    rw [← srcEquiv_apply, Equiv.apply_symm_apply]
    have : exp (-(I * g.k ((srcEquiv g.n).symm b) * g.x₀))
        * exp (I * g.k ((srcEquiv g.n).symm b) * g.x₀) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    linear_combination (dft ψ b * (g.dx / √(2 * π) : ℝ)) * this
  have hl : idft (fun b => ((g.dx / √(2 * π) : ℝ) : ℂ) * dft ψ b) j
      = (g.dx / √(2 * π) : ℝ) * idft (dft ψ) j := by
    simp only [idft, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [fromK, h, hl, idft_dft]
  have hc : (g.dx / √(2 * π)) * (g.n * g.dk / √(2 * π)) = 1 := by
    simp only [dx, dk]
    field_simp
    rw [sq, hs]
  calc _ = (((g.dx / √(2 * π)) * (g.n * g.dk / √(2 * π)) : ℝ) : ℂ) * ψ j := by
        push_cast; ring
    _ = ψ j := by rw [hc]; simp

/-- **Parseval with the measures in place**: `Σ|φ|² dk = Σ|ψ|² dx`. -/
theorem toK_parseval (ψ : Fin g.n → ℂ) : sumSq (g.toK ψ) * g.dk = sumSq ψ * g.dx := by
  have hn : (g.n : ℝ) ≠ 0 := by exact_mod_cast g.n_pos.ne'
  have hL := g.L_pos.ne'
  have hs0 : √(2 * π) ≠ 0 := by positivity
  have hs : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
  have h1 : ∀ m, normSq (g.toK ψ m) = normSq (dft ψ (srcEquiv g.n m)) * (g.dx / √(2 * π)) ^ 2 := by
    intro m
    have hu : normSq (exp (-(I * g.k m * g.x₀))) = 1 := by
      rw [normSq_eq_norm_sq, show -(I * (g.k m : ℂ) * g.x₀) = ((-(g.k m * g.x₀) : ℝ) : ℂ) * I by
        push_cast; ring, norm_exp_ofReal_mul_I, one_pow]
    simp only [toK, map_mul, hu, normSq_ofReal, srcEquiv_apply]
    ring
  have h2 : sumSq (g.toK ψ) = sumSq (dft ψ) * (g.dx / √(2 * π)) ^ 2 := by
    simp only [sumSq, h1]
    rw [← Finset.sum_mul, Equiv.sum_comp (srcEquiv g.n) (fun b => normSq (dft ψ b))]
  rw [h2, sumSq_dft, div_pow, hs]
  simp only [dx, dk]
  field_simp

/-! ## The kinetic step -/

/-- Transform, turn each bin by an angle, transform back. -/
noncomputable def _root_.QMKitChecks.turnBins {n : ℕ} (θ : Fin n → ℝ) (ψ : Fin n → ℂ) :
    Fin n → ℂ := idft fun b => exp (θ b * I) * dft ψ b

/-- The angles of the kinetic step, `-ħk² dt/2m` with `k = freq · dk`. -/
noncomputable def kineticAngle (m ħ dt : ℝ) (b : Fin g.n) : ℝ :=
  -(ħ * (freq g.n b * g.dk) ^ 2 * dt / (2 * m))

/-- **A plane wave keeps its shape and turns at its own kinetic energy**, `E = ħ²k²/2m`: the step
multiplies `e^{ik_q x}` by `e^{-iE dt/ħ}`, exactly. -/
theorem kinetic_planeWave (m ħ dt : ℝ) (q : Fin g.n) :
    turnBins (g.kineticAngle m ħ dt) (fun j => exp (I * g.k q * g.x j))
      = fun j => exp (((-(ħ * g.k q ^ 2 * dt / (2 * m)) : ℝ) : ℂ) * I) * exp (I * g.k q * g.x j) := by
  have hn := g.n_pos.ne'
  have hn' : (g.n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hd : ∀ b, dft (fun j => exp (I * g.k q * g.x j)) b
      = if src q = b then g.n * exp (I * g.k q * g.x₀) else 0 := by
    intro b
    simp only [dft, g.exp_kx q]
    have : ∀ j : Fin g.n, exp (2 * π * I * (j : ℕ) * ((src q : Fin g.n) : ℕ) / g.n)
        * exp (I * g.k q * g.x₀) * exp (-(2 * π * I * (j : ℕ) * (b : ℕ) / g.n))
        = exp (I * g.k q * g.x₀) * (exp (2 * π * I * (j : ℕ) * ((src q : Fin g.n) : ℕ) / g.n)
          * exp (-(2 * π * I * (j : ℕ) * (b : ℕ) / g.n))) := fun j => by ring
    simp_rw [this]
    rw [← Finset.mul_sum, sum_rows hn]
    split_ifs <;> ring
  have hθ : g.kineticAngle m ħ dt (src q) = -(ħ * g.k q ^ 2 * dt / (2 * m)) := by
    simp only [kineticAngle, freq_src, k]
    generalize g.n / 2 = r
    push_cast
    ring
  funext j
  simp only [turnBins, idft, hd, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hθ, g.exp_kx q j]
  field_simp

/-- `linspace(-π/dx, π/dx, n)` spaces its labels by `n/(n-1)` times the true `dk`. -/
theorem linspace_spacing (h : 1 < g.n) :
    (2 * π / g.dx) / (g.n - 1) = g.dk * (g.n / (g.n - 1)) := by
  have h1 : (g.n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < g.n := by exact_mod_cast h
    linarith
  have hL := g.L_pos.ne'
  have hn : (g.n : ℝ) ≠ 0 := by exact_mod_cast g.n_pos.ne'
  simp only [dx, dk]
  field_simp

end Grid

end QMKitChecks
