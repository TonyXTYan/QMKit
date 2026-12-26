/-
Light in a crystal, and what a crystal makes of it, as in QMKit's `js/crystals.js`: the waves for any direction, phase matching along a crystal and a poled one, what the two photons
of a pair share, and doubling.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# `js/crystals.js`

A plane wave with the wave vector `K` exists in a crystal if `K × (K × E) + k₀² ε E = 0` has a solution other than 0, so if the determinant of `waves` vanishes.

* `one_axis` : with one optic axis the determinant is a product, of `|K|² = n_o² k₀²`, the ordinary wave, and `(K·a)²/n_o² + (|K|² − (K·a)²)/n_e² = k₀²`.
* `extra_root` : the `kz` of `uniaxial` solves the second of them, and `extra_exists` : its root is one of a number that is not negative as long as the light can enter.
* `straight_index` : straight ahead `1/n² = cos²θ/n_o² + sin²θ/n_e²`, and `walk_off` : there `−∂kz/∂kx = n²(1/n_o² − 1/n_e²) sin θ cos θ`.
* `three_indices` : with three indices the determinant is Fresnel's equation, and `fresnel_root` : the `kz` of `biaxial` solves it. `fresnel_straight` : straight ahead it is `n_y` or `n_z`.
* `extra_fall`, `third_fall` : what `fallBy` works out for both, without large numbers that cancel, is `kz(0, 0) − kz(x, y)`.
* `slices` : slices that are alike all along a crystal add up to `sin x/x` with `x = Δk·L/2`, `slices_spread` : their mean square distance from the middle is a third, in halves of the length,
and `gauss_slices` : a Gaussian with the same one gives `e^{−x²/6}`.
* `poled` : flipping the sign every half period leaves `2/π`.
* `shared_most`, `shared_all` : what the two orders of a pair have in common is at most 1, and 1 if signal and idler can be exchanged.
* `purity_most`, `purity_product` : the purity that `purity` and `schmidt` sum up is at most 1, and 1 for a product.
* `both_pass`, `bell_most`, `bell_reached` : the odds behind two polarisers, and that `bellOf` is the largest Bell value there is, `2√(1 + V²)`.
* `power_kept`, `doubled`, `doubled_first` : the equations of `double` keep the power, and `tanh` and `1/cosh` solve them with perfect matching.
* `focus_real`, `focus_part`, `focus_most` : the integral that `focusing` sums is real, and at most what a wide beam would give. `round_beam` : `given` for a round beam, and `pulse_share` : 2/3 for a pulse.
-/

namespace QMKitChecks.Crystals

open Real Matrix Finset

/-! ### Waves in a crystal -/

/-- `K × (K × E) + k₀² ε E` as a matrix on `E`, for a crystal with the squared indices `a b c` along the three axes. -/
def waves (a b c k0 : ℝ) (K : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => K i * K j - (if i = j then K 0 ^ 2 + K 1 ^ 2 + K 2 ^ 2 - k0 ^ 2 * ![a, b, c] i else 0)

/-- **One optic axis, the third:** an ordinary and an extraordinary wave. -/
theorem one_axis (o e k0 : ℝ) (K : Fin 3 → ℝ) :
    (waves o o e k0 K).det = k0 ^ 2 * (K 0 ^ 2 + K 1 ^ 2 + K 2 ^ 2 - o * k0 ^ 2) * (o * (K 0 ^ 2 + K 1 ^ 2) + e * K 2 ^ 2 - o * e * k0 ^ 2) := by
  rw [Matrix.det_fin_three]; simp [waves]; ring

/-- What `uniaxial` calls `A`, with `u = 1/n_o²` and `v = 1/n_e²`. -/
noncomputable def lead (u v θ : ℝ) : ℝ := cos θ ^ 2 * (u - v) + v

/-- The extraordinary `kz` of `uniaxial`. -/
noncomputable def extra (u v θ k0 x y : ℝ) : ℝ :=
  (√((sin θ * cos θ * (u - v) * x) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * x ^ 2 + v * y ^ 2 - k0 ^ 2)) - sin θ * cos θ * (u - v) * x) / lead u v θ

lemma lead_pos {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (θ : ℝ) : 0 < lead u v θ := by
  have h : lead u v θ = cos θ ^ 2 * u + sin θ ^ 2 * v := by rw [lead, sin_sq]; ring
  rw [h]
  rcases eq_or_ne (cos θ) 0 with hc | hc
  · have hs : sin θ ^ 2 = 1 := by rw [sin_sq, hc]; ring
    rw [hc, hs]; simpa using hv
  · have : 0 < cos θ ^ 2 := by positivity
    positivity

/-- **It lies on the extraordinary wave's surface:** `(K·a)²/n_o² + (|K|² − (K·a)²)/n_e² = k₀²`. -/
theorem extra_root {u v θ k0 x y : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : 0 ≤ (sin θ * cos θ * (u - v) * x) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * x ^ 2 + v * y ^ 2 - k0 ^ 2)) :
    let z := extra u v θ k0 x y
    let along := sin θ * x + cos θ * z
    along ^ 2 * u + (x ^ 2 + y ^ 2 + z ^ 2 - along ^ 2) * v = k0 ^ 2 := by
  intro z along
  have hA := lead_pos hu hv θ
  have hz : lead u v θ * z + sin θ * cos θ * (u - v) * x =
      √((sin θ * cos θ * (u - v) * x) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * x ^ 2 + v * y ^ 2 - k0 ^ 2)) := by
    simp only [z, extra]; field_simp; ring
  have h2 := congrArg (· ^ 2) hz
  simp only [sq_sqrt h] at h2
  have h3 : lead u v θ * (along ^ 2 * u + (x ^ 2 + y ^ 2 + z ^ 2 - along ^ 2) * v - k0 ^ 2) = 0 := by
    simp only [along]
    have e : lead u v θ * ((sin θ * x + cos θ * z) ^ 2 * u + (x ^ 2 + y ^ 2 + z ^ 2 - (sin θ * x + cos θ * z) ^ 2) * v - k0 ^ 2) =
        (lead u v θ * z + sin θ * cos θ * (u - v) * x) ^ 2 - ((sin θ * cos θ * (u - v) * x) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * x ^ 2 + v * y ^ 2 - k0 ^ 2)) := by
      rw [lead]; ring
    rw [e, h2]; ring
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 hA.ne'
  · linarith

/-- The root is one of a number that is not negative while the sideways part is one that light can have in a medium of either index. -/
theorem extra_exists {u v θ k0 x y : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : u * (x ^ 2 + y ^ 2) ≤ k0 ^ 2) (hy : v * (x ^ 2 + y ^ 2) ≤ k0 ^ 2) :
    0 ≤ (sin θ * cos θ * (u - v) * x) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * x ^ 2 + v * y ^ 2 - k0 ^ 2) := by
  have hA := lead_pos hu hv θ
  have h : (sin θ ^ 2 * (u - v) + v) * x ^ 2 + v * y ^ 2 ≤ k0 ^ 2 := by
    have hs := sin_sq_add_cos_sq θ
    have h1 : (sin θ ^ 2 * (u - v) + v) * x ^ 2 + v * y ^ 2 = sin θ ^ 2 * (u * x ^ 2 + v * y ^ 2) + cos θ ^ 2 * (v * (x ^ 2 + y ^ 2)) := by
      rw [sin_sq]; ring
    have h2 : u * x ^ 2 + v * y ^ 2 ≤ k0 ^ 2 := by
      rcases le_total u v with h | h <;> nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x), mul_le_mul_of_nonneg_right h (sq_nonneg y)]
    rw [h1]
    calc _ ≤ sin θ ^ 2 * k0 ^ 2 + cos θ ^ 2 * k0 ^ 2 := by gcongr
      _ = k0 ^ 2 := by rw [← add_mul, hs, one_mul]
  nlinarith [sq_nonneg (sin θ * cos θ * (u - v) * x)]

/-- **Straight ahead:** `1/n² = cos²θ/n_o² + sin²θ/n_e²`. -/
theorem straight_index {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (θ : ℝ) {k0 : ℝ} (hk : 0 < k0) :
    (k0 / extra u v θ k0 0 0) ^ 2 = cos θ ^ 2 * u + sin θ ^ 2 * v := by
  have hA := lead_pos hu hv θ
  have h : lead u v θ = cos θ ^ 2 * u + sin θ ^ 2 * v := by rw [lead, sin_sq]; ring
  have e : extra u v θ k0 0 0 = k0 * √(lead u v θ) / lead u v θ := by
    rw [extra]; congr 1
    rw [show (sin θ * cos θ * (u - v) * 0) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * 0 ^ 2 + v * 0 ^ 2 - k0 ^ 2) = k0 ^ 2 * lead u v θ by ring,
      sqrt_mul (by positivity), sqrt_sq hk.le]; ring
  have hs : √(lead u v θ) ≠ 0 := (sqrt_pos.mpr hA).ne'
  rw [e, ← h, div_pow, div_pow, mul_pow, sq_sqrt hA.le]
  field_simp

/-- **The walk-off:** the energy goes at the angle `−∂kz/∂kx` to the wave, which is `n²(1/n_o² − 1/n_e²) sin θ cos θ`. -/
theorem walk_off {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (θ : ℝ) {k0 : ℝ} (hk : 0 < k0) :
    HasDerivAt (fun x => extra u v θ k0 x 0) (-((u - v) * sin θ * cos θ / (cos θ ^ 2 * u + sin θ ^ 2 * v))) 0 := by
  have hA := lead_pos hu hv θ
  have h : lead u v θ = cos θ ^ 2 * u + sin θ ^ 2 * v := by rw [lead, sin_sq]; ring
  have hin : HasDerivAt (fun x : ℝ => (sin θ * cos θ * (u - v) * x) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * x ^ 2 + v * 0 ^ 2 - k0 ^ 2)) 0 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (sin θ * cos θ * (u - v))).pow 2
    have h2 := ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (sin θ ^ 2 * (u - v) + v)).add_const (v * 0 ^ 2 - k0 ^ 2)).const_mul (lead u v θ)
    refine ((h1.sub h2).congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Pi.pow_apply, id]; ring
  have hne : (sin θ * cos θ * (u - v) * (0 : ℝ)) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * (0 : ℝ) ^ 2 + v * 0 ^ 2 - k0 ^ 2) ≠ 0 := by
    have : 0 < lead u v θ * k0 ^ 2 := by positivity
    intro h0; apply this.ne'; linarith [h0, show (sin θ * cos θ * (u - v) * (0 : ℝ)) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * (0 : ℝ) ^ 2 + v * 0 ^ 2 - k0 ^ 2) = lead u v θ * k0 ^ 2 by ring]
  have hall := ((hin.sqrt hne).sub ((hasDerivAt_id (0 : ℝ)).const_mul (sin θ * cos θ * (u - v)))).div_const (lead u v θ)
  refine (hall.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  · rw [← h]; simp; field_simp
  · simp [extra]

/-- **Three indices:** Fresnel's equation, quadratic in `K₀²`. The light runs close to the first axis. -/
theorem three_indices (a b c k0 : ℝ) (K : Fin 3 → ℝ) :
    (waves a b c k0 K).det = k0 ^ 2 * (a * (K 0 ^ 2) ^ 2 + (b * K 1 ^ 2 + c * K 2 ^ 2 + a * (K 1 ^ 2 + K 2 ^ 2) - k0 ^ 2 * a * (b + c)) * K 0 ^ 2 +
      ((K 1 ^ 2 + K 2 ^ 2) * (b * K 1 ^ 2 + c * K 2 ^ 2) - k0 ^ 2 * (b * (a + c) * K 1 ^ 2 + c * (a + b) * K 2 ^ 2) + (k0 ^ 2) ^ 2 * a * b * c)) := by
  rw [Matrix.det_fin_three]; simp [waves]; ring

/-- The `kz` of `biaxial`, for the slower wave with `way = 1` and the other with `way = −1`. -/
noncomputable def third (a b c k0 way x y : ℝ) : ℝ :=
  let B := b * y ^ 2 + c * x ^ 2 + a * (y ^ 2 + x ^ 2) - k0 ^ 2 * a * (b + c)
  let D := (y ^ 2 + x ^ 2) * (b * y ^ 2 + c * x ^ 2) - k0 ^ 2 * (b * (a + c) * y ^ 2 + c * (a + b) * x ^ 2) + (k0 ^ 2) ^ 2 * a * b * c
  √((way * √(B ^ 2 - 4 * a * D) - B) / (2 * a))

/-- **It solves Fresnel's equation**, wherever both roots are roots of numbers that are not negative. -/
theorem fresnel_root {a b c k0 way x y : ℝ} (ha : 0 < a) (hw : way ^ 2 = 1)
    (hd : 0 ≤ (b * y ^ 2 + c * x ^ 2 + a * (y ^ 2 + x ^ 2) - k0 ^ 2 * a * (b + c)) ^ 2 -
      4 * a * ((y ^ 2 + x ^ 2) * (b * y ^ 2 + c * x ^ 2) - k0 ^ 2 * (b * (a + c) * y ^ 2 + c * (a + b) * x ^ 2) + (k0 ^ 2) ^ 2 * a * b * c))
    (hz : 0 ≤ way * √((b * y ^ 2 + c * x ^ 2 + a * (y ^ 2 + x ^ 2) - k0 ^ 2 * a * (b + c)) ^ 2 -
      4 * a * ((y ^ 2 + x ^ 2) * (b * y ^ 2 + c * x ^ 2) - k0 ^ 2 * (b * (a + c) * y ^ 2 + c * (a + b) * x ^ 2) + (k0 ^ 2) ^ 2 * a * b * c)) -
      (b * y ^ 2 + c * x ^ 2 + a * (y ^ 2 + x ^ 2) - k0 ^ 2 * a * (b + c))) :
    (waves a b c k0 ![third a b c k0 way x y, y, x]).det = 0 := by
  rw [three_indices]
  simp only [Matrix.cons_val]
  set B := b * y ^ 2 + c * x ^ 2 + a * (y ^ 2 + x ^ 2) - k0 ^ 2 * a * (b + c) with hB
  set D := (y ^ 2 + x ^ 2) * (b * y ^ 2 + c * x ^ 2) - k0 ^ 2 * (b * (a + c) * y ^ 2 + c * (a + b) * x ^ 2) + (k0 ^ 2) ^ 2 * a * b * c with hD
  have ht : third a b c k0 way x y ^ 2 = (way * √(B ^ 2 - 4 * a * D) - B) / (2 * a) := by
    rw [third]; exact sq_sqrt (div_nonneg hz (by positivity))
  rw [ht]
  have e : (way * √(B ^ 2 - 4 * a * D)) ^ 2 = B ^ 2 - 4 * a * D := by rw [mul_pow, hw, sq_sqrt hd, one_mul]
  generalize way * √(B ^ 2 - 4 * a * D) = r at e
  have : a * ((r - B) / (2 * a)) ^ 2 + B * ((r - B) / (2 * a)) + D = 0 := by
    field_simp
    linear_combination e
  rw [this, mul_zero]

/-- **Straight ahead** its two waves have the indices of the second and the third axis. -/
theorem fresnel_straight {a b c k0 : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : b ≤ c) (hk : 0 ≤ k0) :
    third a b c k0 1 0 0 = √c * k0 ∧ third a b c k0 (-1) 0 0 = √b * k0 := by
  have h : √((b * 0 ^ 2 + c * 0 ^ 2 + a * (0 ^ 2 + 0 ^ 2) - k0 ^ 2 * a * (b + c)) ^ 2 -
      4 * a * ((0 ^ 2 + 0 ^ 2) * (b * 0 ^ 2 + c * 0 ^ 2) - k0 ^ 2 * (b * (a + c) * 0 ^ 2 + c * (a + b) * 0 ^ 2) + (k0 ^ 2) ^ 2 * a * b * c)) = k0 ^ 2 * a * (c - b) := by
    rw [show _ - _ = (k0 ^ 2 * a * (c - b)) ^ 2 by ring]
    exact sqrt_sq (mul_nonneg (by positivity) (by linarith))
  constructor
  · simp only [third]; rw [h, show (1 * (k0 ^ 2 * a * (c - b)) - (b * 0 ^ 2 + c * 0 ^ 2 + a * (0 ^ 2 + 0 ^ 2) - k0 ^ 2 * a * (b + c))) / (2 * a) = c * k0 ^ 2 by field_simp; ring,
      sqrt_mul (hb.trans hc), sqrt_sq hk]
  · simp only [third]; rw [h, show (-1 * (k0 ^ 2 * a * (c - b)) - (b * 0 ^ 2 + c * 0 ^ 2 + a * (0 ^ 2 + 0 ^ 2) - k0 ^ 2 * a * (b + c))) / (2 * a) = b * k0 ^ 2 by field_simp; ring,
      sqrt_mul hb, sqrt_sq hk]

/-- A root taken from a root, without taking one large number from another. -/
lemma root_fall {p t : ℝ} (hp : 0 < p) (h : t ≤ p ^ 2) : p - √(p ^ 2 - t) = t / (p + √(p ^ 2 - t)) := by
  have hr := sqrt_nonneg (p ^ 2 - t)
  have h2 := sq_sqrt (sub_nonneg.mpr h)
  rw [eq_div_iff (by positivity)]
  linear_combination -h2

/-- **How `kz` falls to the sides, one optic axis:** what `fallBy` works out, with the numbers of `uniaxialFall`, is `kz(0, 0) − kz(x, y)`. -/
theorem extra_fall {u v θ k0 x y : ℝ} (hu : 0 < u) (hv : 0 < v) (hk : 0 < k0) (h : u * v * x ^ 2 + lead u v θ * v * y ^ 2 ≤ (√(lead u v θ) * k0) ^ 2) :
    let t := u * v * x ^ 2 + lead u v θ * v * y ^ 2
    extra u v θ k0 0 0 - extra u v θ k0 x y =
      (t / (√(lead u v θ) * k0 + √((√(lead u v θ) * k0) ^ 2 - t)) + sin θ * cos θ * (u - v) * x) / lead u v θ := by
  intro t
  have hA := lead_pos hu hv θ
  have hs : √(lead u v θ) ^ 2 = lead u v θ := sq_sqrt hA.le
  rw [← root_fall (mul_pos (sqrt_pos.mpr hA) hk) h]
  have e0 : (sin θ * cos θ * (u - v) * 0) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * 0 ^ 2 + v * 0 ^ 2 - k0 ^ 2) = (√(lead u v θ) * k0) ^ 2 := by
    rw [mul_pow (√_), hs]; ring
  have e : (sin θ * cos θ * (u - v) * x) ^ 2 - lead u v θ * ((sin θ ^ 2 * (u - v) + v) * x ^ 2 + v * y ^ 2 - k0 ^ 2) = (√(lead u v θ) * k0) ^ 2 - t := by
    rw [mul_pow (√_), hs]; simp only [t]; rw [lead]
    linear_combination (-(v * (u - v)) * x ^ 2) * sin_sq_add_cos_sq θ
  rw [extra, extra, e0, e, sqrt_sq (by positivity)]
  ring

/-- **With three indices** the same, with the numbers of `biaxialFall`: what stands under Fresnel's inner root is a square and a small rest, `(k₀² a (c − b))² − more`. -/
theorem third_fall {a b c k0 way x y : ℝ} (ha : 0 < a) (hk : 0 < k0) (hc : b < c) :
    let g := k0 ^ 2 * a * (c - b)
    let F := (a - b) * y ^ 2
    let G := (a - c) * x ^ 2
    let more := 2 * g * (F - G) - (F + G) ^ 2
    let w := way / (2 * a) * more / (g + √(g ^ 2 - more)) + (a + b) / (2 * a) * y ^ 2 + (a + c) / (2 * a) * x ^ 2
    let z := third a b c k0 way 0 0
    more ≤ g ^ 2 → 0 < z → w ≤ z ^ 2 → z - third a b c k0 way x y = w / (z + √(z ^ 2 - w)) := by
  intro g F G more w z hm hz hw
  have hg : 0 < g := mul_pos (by positivity) (by linarith)
  rw [← root_fall hz hw]
  have e0 : z = √((way * g + k0 ^ 2 * a * (b + c)) / (2 * a)) := by
    simp only [z, third]
    rw [show (b * 0 ^ 2 + c * 0 ^ 2 + a * (0 ^ 2 + 0 ^ 2) - k0 ^ 2 * a * (b + c)) ^ 2 -
      4 * a * ((0 ^ 2 + 0 ^ 2) * (b * 0 ^ 2 + c * 0 ^ 2) - k0 ^ 2 * (b * (a + c) * 0 ^ 2 + c * (a + b) * 0 ^ 2) + (k0 ^ 2) ^ 2 * a * b * c) = g ^ 2 by simp only [g]; ring, sqrt_sq hg.le]
    congr 1; ring
  have hz2 : z ^ 2 = (way * g + k0 ^ 2 * a * (b + c)) / (2 * a) := by
    rw [e0]; exact sq_sqrt (sqrt_pos.mp (e0 ▸ hz)).le
  have hr := root_fall hg hm
  have hw' : w = way / (2 * a) * (g - √(g ^ 2 - more)) + (a + b) / (2 * a) * y ^ 2 + (a + c) / (2 * a) * x ^ 2 := by
    rw [hr]; simp only [w]; ring
  congr 1
  rw [hz2, hw']
  simp only [third]
  rw [show (b * y ^ 2 + c * x ^ 2 + a * (y ^ 2 + x ^ 2) - k0 ^ 2 * a * (b + c)) ^ 2 -
      4 * a * ((y ^ 2 + x ^ 2) * (b * y ^ 2 + c * x ^ 2) - k0 ^ 2 * (b * (a + c) * y ^ 2 + c * (a + b) * x ^ 2) + (k0 ^ 2) ^ 2 * a * b * c) = g ^ 2 - more by
    simp only [g, more, F, G]; ring]
  congr 1
  field_simp
  ring

/-! ### Slices of a crystal -/

/-- **What `matching` is:** slices alike all along the crystal, each with the phase `Δk z`. With `z = L s/2` and `x = Δk L/2` they add up to `sin x/x`. -/
theorem slices {x : ℝ} (hx : x ≠ 0) : (∫ s in (-1 : ℝ)..1, Complex.exp ((x * s : ℝ) * Complex.I)) / 2 = (sin x / x : ℝ) := by
  have hc : (x : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hx) Complex.I_ne_zero
  have e : ∀ s : ℝ, Complex.exp ((x * s : ℝ) * Complex.I) = Complex.exp ((x : ℂ) * Complex.I * s) := fun s => by congr 1; push_cast; ring
  simp_rw [e]
  rw [integral_exp_mul_complex hc]
  have hs : (sin x : ℂ) = (Complex.exp (-(x : ℂ) * Complex.I) - Complex.exp (x * Complex.I)) * Complex.I / 2 := by rw [Complex.ofReal_sin, Complex.sin]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  push_cast [hs]
  rw [show (x : ℂ) * Complex.I * 1 = x * Complex.I by ring, show (x : ℂ) * Complex.I * -1 = -x * Complex.I by ring]
  field_simp
  rw [Complex.I_sq]; ring

/-- Their mean square distance from the middle, in halves of the length. -/
theorem slices_spread : (∫ s in (-1 : ℝ)..1, s ^ 2) / 2 = 1 / 3 := by
  rw [integral_pow]; norm_num

/-- **The other profile:** a strength that follows a Gaussian with that mean square leaves `e^{−x²/6}`. -/
theorem gauss_slices (x : ℝ) : MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 (1 / 3)) x = (exp (-x * x / 6) : ℝ) := by
  rw [ProbabilityTheory.charFun_gaussianReal]; push_cast; congr 1; ring

/-- **Poling:** the coefficient changes its sign every half period, just as the wave does. What is left on average of a full strength is `2/π`. -/
theorem poled : ((∫ x in (-(π / 2))..(π / 2), cos x) + ∫ x in (π / 2)..(3 * π / 2), -cos x) / (2 * π) = 2 / π := by
  have h : sin (3 * π / 2) = -1 := by rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  rw [intervalIntegral.integral_neg, integral_cos, integral_cos, h, sin_neg, sin_pi_div_two]
  field_simp; norm_num

/-! ### The two photons of a pair -/

/-- **What the two orders of a pair have in common is 1 at most.** `σ` exchanges the colours of signal and idler, and `u` is any phase. -/
theorem shared_most {ι : Type*} [Fintype ι] (f : ι → ℝ) (σ : Equiv.Perm ι) (u : ι → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    ‖∑ i, ((f i * f (σ i) : ℝ) : ℂ) * u i‖ ≤ ∑ i, f i ^ 2 := by
  calc _ ≤ ∑ i, ‖((f i * f (σ i) : ℝ) : ℂ) * u i‖ := norm_sum_le _ _
    _ = ∑ i, |f i * f (σ i)| := by simp [hu]
    _ ≤ ∑ i, (f i ^ 2 + f (σ i) ^ 2) / 2 := sum_le_sum fun i _ => by
        rw [abs_mul]; nlinarith [sq_nonneg (|f i| - |f (σ i)|), sq_abs (f i), sq_abs (f (σ i))]
    _ = ∑ i, f i ^ 2 := by
        rw [← sum_div, sum_add_distrib, Equiv.sum_comp σ fun i => f i ^ 2]; ring

/-- It is 1 if nothing changes when they are exchanged, and no phase is left. -/
theorem shared_all {ι : Type*} [Fintype ι] (f : ι → ℝ) (σ : Equiv.Perm ι) (h : ∀ i, f (σ i) = f i) : ∑ i, f i * f (σ i) = ∑ i, f i ^ 2 :=
  sum_congr rfl fun i _ => by rw [h, sq]

/-- What `purity` sums up, before it divides by the square of `∑ f²`. -/
def pure {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) : ℝ := ∑ a, ∑ c, (∑ b, f a b * f c b) ^ 2

/-- **The purity of one photon is 1 at most.** -/
theorem purity_most {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) : pure f ≤ (∑ a, ∑ b, f a b ^ 2) ^ 2 := by
  calc pure f ≤ ∑ a, ∑ c, (∑ b, f a b ^ 2) * ∑ b, f c b ^ 2 := sum_le_sum fun a _ => sum_le_sum fun c _ => sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [sq, sum_mul_sum]

/-- **It is 1 for a product** of a shape for one photon and a shape for the other. -/
theorem purity_product {ι κ : Type*} [Fintype ι] [Fintype κ] (g : ι → ℝ) (h : κ → ℝ) :
    pure (fun a b => g a * h b) = (∑ a, ∑ b, (g a * h b) ^ 2) ^ 2 := by
  have e : ∀ a c, ∑ b, g a * h b * (g c * h b) = g a * g c * ∑ b, h b ^ 2 := fun a c => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  simp_rw [pure, e, mul_pow, ← mul_sum, ← sum_mul, ← mul_sum]
  rw [← sum_mul]; ring

/-- `bothPass`: the odds that both photons pass, for `H V` or `V H` with the share `V` of the amplitude in common. -/
noncomputable def bothPass (a b V : ℝ) : ℝ := ((cos a * sin b) ^ 2 + (sin a * cos b) ^ 2 + 2 * V * cos a * sin b * sin a * cos b) / 2

/-- The mean of the product of two results, 1 for a photon that passes and −1 for one that doesn't. -/
noncomputable def same (a b V : ℝ) : ℝ := bothPass a b V + bothPass (a + π / 2) (b + π / 2) V - bothPass (a + π / 2) b V - bothPass a (b + π / 2) V

theorem both_pass (a b V : ℝ) : same a b V = V * sin (2 * a) * sin (2 * b) - cos (2 * a) * cos (2 * b) := by
  simp only [same, bothPass, cos_add_pi_div_two, sin_add_pi_div_two, sin_two_mul, cos_two_mul']; ring

/-- **`bellOf` is the most that four settings of the polarisers give.** -/
theorem bell_most (a a' b b' V : ℝ) : same a b V + same a b' V + same a' b V - same a' b' V ≤ 2 * √(1 + V ^ 2) := by
  simp only [both_pass]
  obtain ⟨s, d, hb, hb'⟩ : ∃ s d, 2 * b = s + d ∧ 2 * b' = s - d := ⟨b + b', b - b', by ring, by ring⟩
  rw [hb, hb', sin_add, cos_add, sin_sub, cos_sub]
  set p := V * sin (2 * a) * sin s - cos (2 * a) * cos s with hp
  set q := V * sin (2 * a') * cos s + cos (2 * a') * sin s with hq
  have e : V * sin (2 * a) * (sin s * cos d + cos s * sin d) - cos (2 * a) * (cos s * cos d - sin s * sin d) +
      (V * sin (2 * a) * (sin s * cos d - cos s * sin d) - cos (2 * a) * (cos s * cos d + sin s * sin d)) +
      (V * sin (2 * a') * (sin s * cos d + cos s * sin d) - cos (2 * a') * (cos s * cos d - sin s * sin d)) -
      (V * sin (2 * a') * (sin s * cos d - cos s * sin d) - cos (2 * a') * (cos s * cos d + sin s * sin d)) = 2 * (cos d * p + sin d * q) := by
    simp only [hp, hq]; ring
  rw [e]
  have h1 : p ^ 2 ≤ V ^ 2 * sin s ^ 2 + cos s ^ 2 := by
    nlinarith [sq_nonneg (sin (2 * a) * cos s + cos (2 * a) * (V * sin s)), sin_sq_add_cos_sq (2 * a)]
  have h2 : q ^ 2 ≤ V ^ 2 * cos s ^ 2 + sin s ^ 2 := by
    nlinarith [sq_nonneg (sin (2 * a') * sin s - cos (2 * a') * (V * cos s)), sin_sq_add_cos_sq (2 * a')]
  have h3 : (cos d * p + sin d * q) ^ 2 ≤ 1 + V ^ 2 := by
    have := sq_nonneg (cos d * q - sin d * p)
    have hd := sin_sq_add_cos_sq d
    have hs := sin_sq_add_cos_sq s
    have h5 : (cos d * p + sin d * q) ^ 2 + (cos d * q - sin d * p) ^ 2 = p ^ 2 + q ^ 2 := by
      linear_combination (p ^ 2 + q ^ 2) * hd
    have h6 : V ^ 2 * sin s ^ 2 + cos s ^ 2 + (V ^ 2 * cos s ^ 2 + sin s ^ 2) = 1 + V ^ 2 := by linear_combination (1 + V ^ 2) * hs
    linarith
  linarith [le_sqrt_of_sq_le h3]

/-- **And it is reached**, with 0 and 45° on one side and `±arctan(V)/2` from 90° on the other. -/
theorem bell_reached (V : ℝ) : ∃ a a' b b', same a b V + same a b' V + same a' b V - same a' b' V = 2 * √(1 + V ^ 2) := by
  refine ⟨0, π / 4, π / 2 - arctan V / 2, π / 2 + arctan V / 2, ?_⟩
  simp only [both_pass]
  have h1 : 2 * (π / 2 - arctan V / 2) = π - arctan V := by ring
  have h2 : 2 * (π / 2 + arctan V / 2) = arctan V + π := by ring
  have h3 : 2 * (π / 4) = π / 2 := by ring
  rw [h1, h2, h3, sin_pi_sub, cos_pi_sub, sin_add_pi, cos_add_pi, sin_pi_div_two, cos_pi_div_two, mul_zero, sin_zero, cos_zero, cos_arctan, sin_arctan]
  have : √(1 + V ^ 2) ≠ 0 := by positivity
  field_simp
  rw [sq_sqrt (by positivity)]; ring

/-! ### Doubling -/

/-- **The equations of `double` keep the power:** `a₁' = i g a₁* a₂ e^{−iΔz}` and `a₂' = i g a₁² e^{iΔz}`, for any strength and mismatch. -/
theorem power_kept {a₁ a₂ : ℝ → ℂ} {g Δ : ℝ}
    (h₁ : ∀ z, HasDerivAt a₁ (Complex.I * g * (starRingEnd ℂ) (a₁ z) * a₂ z * Complex.exp (-(Δ * z : ℝ) * Complex.I)) z)
    (h₂ : ∀ z, HasDerivAt a₂ (Complex.I * g * a₁ z ^ 2 * Complex.exp ((Δ * z : ℝ) * Complex.I)) z) (z : ℝ) :
    Complex.normSq (a₁ z) + Complex.normSq (a₂ z) = Complex.normSq (a₁ 0) + Complex.normSq (a₂ 0) := by
  have key : ∀ z, HasDerivAt (fun z => Complex.normSq (a₁ z) + Complex.normSq (a₂ z)) 0 z := by
    intro z
    have re := fun {a : ℝ → ℂ} {a' : ℂ} (h : HasDerivAt a a' z) => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z h)
    have im := fun {a : ℝ → ℂ} {a' : ℂ} (h : HasDerivAt a a' z) => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z h)
    have all := ((((re (h₁ z)).mul (re (h₁ z))).add ((im (h₁ z)).mul (im (h₁ z)))).add (((re (h₂ z)).mul (re (h₂ z))).add ((im (h₂ z)).mul (im (h₂ z)))))
    refine (all.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [Complex.normSq_apply])
    have c1 : Complex.exp (-(Δ * z : ℝ) * Complex.I) = ⟨cos (Δ * z), -sin (Δ * z)⟩ := by
      rw [← Complex.ofReal_neg]; apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, cos_neg]
      · rw [Complex.exp_ofReal_mul_I_im, sin_neg]
    have c2 : Complex.exp ((Δ * z : ℝ) * Complex.I) = ⟨cos (Δ * z), sin (Δ * z)⟩ := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re]
      · rw [Complex.exp_ofReal_mul_I_im]
    rw [c1, c2]
    simp [sq, Complex.mul_re, Complex.mul_im]
    ring
  have := is_const_of_deriv_eq_zero (fun z => (key z).differentiableAt) (fun z => (key z).deriv) z 0
  simpa using this

/-- **With perfect matching** the doubled light grows as `tanh gz`, -/
theorem doubled (g z : ℝ) : HasDerivAt (fun z => tanh (g * z)) (g * (1 / cosh (g * z)) ^ 2) z := by
  have hc : cosh (g * z) ≠ 0 := (cosh_pos _).ne'
  have h := (((hasDerivAt_id z).const_mul g).sinh).div ((hasDerivAt_id z).const_mul g).cosh hc
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp [tanh_eq_sinh_div_cosh])
  have := cosh_sq (g * z)
  simp only [id, mul_one]
  field_simp
  linear_combination g * this

/-- and the first beam falls as `1/cosh gz`. Together the two solve the equations, with `a₁ = 1/cosh` and `a₂ = i tanh`. -/
theorem doubled_first (g z : ℝ) : HasDerivAt (fun z => 1 / cosh (g * z)) (-(g * (1 / cosh (g * z)) * tanh (g * z))) z ∧ (1 / cosh (g * z)) ^ 2 + tanh (g * z) ^ 2 = 1 := by
  have hc : cosh (g * z) ≠ 0 := (cosh_pos _).ne'
  constructor
  · have h := (((hasDerivAt_id z).const_mul g).cosh).inv hc
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by simp)
    rw [tanh_eq_sinh_div_cosh]; simp only [id, mul_one]; field_simp
  · rw [tanh_eq_sinh_div_cosh]
    have := cosh_sq (g * z)
    field_simp
    linarith

/-! ### Doubling with a focus -/

/-- **The integral of Boyd and Kleinman is real.** What the two halves of a crystal give adds up to `2(cos mτ + τ sin mτ)/(1 + τ²)`, which `focusing` sums. -/
theorem focus_real (m τ : ℝ) :
    Complex.exp ((m * τ : ℝ) * Complex.I) / (1 + τ * Complex.I) + Complex.exp ((m * -τ : ℝ) * Complex.I) / (1 + (-τ : ℝ) * Complex.I)
      = ((2 * (cos (m * τ) + τ * sin (m * τ)) / (1 + τ ^ 2) : ℝ) : ℂ) := by
  have h : (1 + τ ^ 2 : ℝ) ≠ 0 := by positivity
  have a : (1 + τ * Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have b : (1 + (-τ : ℝ) * Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have hc : (1 + (τ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, div_add_div _ _ a b]
  rw [show m * -τ = -(m * τ) by ring, cos_neg, sin_neg]
  push_cast
  rw [div_eq_div_iff (mul_ne_zero a (by simpa using b)) hc]
  linear_combination (2 * (τ : ℂ) ^ 2 * (Complex.cos (m * τ) + τ * Complex.sin (m * τ)) - (1 + (τ : ℂ) ^ 2) * (2 * τ * Complex.sin (m * τ))) * Complex.I_sq

/-- Each part of a crystal gives at most what it would without a focus, -/
theorem focus_part (m τ : ℝ) : |(cos (m * τ) + τ * sin (m * τ)) / (1 + τ ^ 2)| ≤ 1 := by
  have h : 0 < 1 + τ ^ 2 := by positivity
  rw [abs_div, abs_of_pos h, div_le_one h]
  refine abs_le_of_sq_le_sq ?_ h.le
  nlinarith [sq_nonneg (sin (m * τ) - τ * cos (m * τ)), sin_sq_add_cos_sq (m * τ), sq_nonneg τ, mul_nonneg (sq_nonneg τ) (sq_nonneg τ)]

/-- **so a focus never gets more out of a crystal than the formula for a wide beam of the same width says:** `h ≤ ξ`. -/
theorem focus_most (m : ℝ) {ξ : ℝ} (hξ : 0 < ξ) : (∫ τ in (0 : ℝ)..ξ, (cos (m * τ) + τ * sin (m * τ)) / (1 + τ ^ 2)) ^ 2 / ξ ≤ ξ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ξ) (C := 1) (f := fun τ => (cos (m * τ) + τ * sin (m * τ)) / (1 + τ ^ 2))
    fun τ _ => by rw [Real.norm_eq_abs]; exact focus_part m τ
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hξ, one_mul] at h
  rw [div_le_iff₀ hξ]
  calc _ = |∫ τ in (0 : ℝ)..ξ, (cos (m * τ) + τ * sin (m * τ)) / (1 + τ ^ 2)| ^ 2 := (sq_abs _).symm
    _ ≤ ξ ^ 2 := by gcongr
    _ = ξ * ξ := sq ξ

/-- **A round beam that is used up:** `s²·given` with `s² = 2·weak` is `s² − 2 s tanh s + 2 ln cosh s`, which grows by `2s tanh²s`: each ring of the beam gives `tanh²` of its own strength. -/
theorem round_beam (s : ℝ) : HasDerivAt (fun s => s ^ 2 - 2 * s * tanh s + 2 * log (cosh s)) (2 * s * tanh s ^ 2) s := by
  have hc : cosh s ≠ 0 := (cosh_pos _).ne'
  have ht : HasDerivAt tanh ((1 / cosh s) ^ 2) s := by simpa using doubled 1 s
  have h := ((hasDerivAt_pow 2 s).sub (((hasDerivAt_id s).const_mul 2).mul ht)).add (((hasDerivAt_cosh s).log hc).const_mul 2)
  refine h.congr_deriv ?_
  have := cosh_sq s
  simp only [id, tanh_eq_sinh_div_cosh]
  field_simp
  push_cast
  linear_combination 2 * s * this

/-- **A pulse of `sech²`** gives two thirds of what its top would: `∫ sech⁴ = 4/3` where `∫ sech² = 2`. -/
theorem pulse_share (t : ℝ) : HasDerivAt (fun t => tanh t - tanh t ^ 3 / 3) ((1 / cosh t) ^ 4) t := by
  have hc : cosh t ≠ 0 := (cosh_pos _).ne'
  have ht : HasDerivAt tanh ((1 / cosh t) ^ 2) t := by simpa using doubled 1 t
  refine (ht.sub ((ht.pow 3).div_const 3)).congr_deriv ?_
  have := cosh_sq t
  rw [tanh_eq_sinh_div_cosh]
  push_cast
  field_simp
  linear_combination this

end QMKitChecks.Crystals
