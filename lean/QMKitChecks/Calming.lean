/-
What the loop knows of a condensate that sloshes and breathes: `Rest`, `slopeOf`, the reading of a picture and `lightOf` in `demos/calm-condensate.js`.
-/
import QMKitChecks.Ghost
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A condensate that is watched and calmed

Lengths, energies and times are those of the trap, `ħ = m = ω = 1`. The cloud at rest has the energies `K` of its motion, `M` of its atoms' push and `T` in the trap. The
wave that has swollen by `λ = 1 + b` is `ψ(x/λ)/√λ`.

* `swollen` : its three energies are `K/λ²`, `M/λ` and `λ²T`.
* `breath_right` : at rest that energy is flat, `2K + M = 2T`, and **the breathing frequency of the lab is the one with which `b` swings** in it, with the mass `⟨x²⟩ = 2T`.
  `breath_ends` : it is 2 for atoms that ignore each other, `√3` if their push is all there is, and in between for all others.
* `kick_right` : the light that a camera needs, a random phase that is blurred like its picture, gives each atom the energy `κ/(8√π σ³)` in a unit of time.
* `picture_moves` : the two slopes with which a picture is compared are its derivatives for a shift and for a swelling.
* `reading_right`, `reading_noise` : what a small shift does to a picture is read as that shift, and **the camera's noise in it is the noise that the library's filter counts on**.
* `eighth` : the differences in `slopeOf` are exact for every polynomial of the eighth degree.
-/

namespace QMKitChecks.Calming

open MeasureTheory Real Finset

/-! ### How it breathes -/

/-- The wave swollen by `l`. -/
noncomputable def swell (ψ : ℝ → ℝ) (l x : ℝ) : ℝ := ψ (x / l) / √l

/-- The energies of a real wave: of its motion, of the push `g` and in the trap, and its norm. -/
noncomputable def moving (ψ : ℝ → ℝ) : ℝ := ∫ x, deriv ψ x ^ 2 / 2
@[inherit_doc moving] noncomputable def pushing (g : ℝ) (ψ : ℝ → ℝ) : ℝ := ∫ x, g * ψ x ^ 4 / 2
@[inherit_doc moving] noncomputable def trapped (ψ : ℝ → ℝ) : ℝ := ∫ x, x ^ 2 * ψ x ^ 2 / 2

/-- **Swollen by `l`, the cloud moves with `K/l²`, pushes with `M/l` and sits in the trap with `l²T`.** -/
theorem swollen (ψ : ℝ → ℝ) (g : ℝ) {l : ℝ} (hl : 0 < l) :
    moving (swell ψ l) = moving ψ / l ^ 2 ∧ pushing g (swell ψ l) = pushing g ψ / l ∧ trapped (swell ψ l) = trapped ψ * l ^ 2 ∧
      ∫ x, swell ψ l x ^ 2 = ∫ x, ψ x ^ 2 := by
  have hs : √l ^ 2 = l := sq_sqrt hl.le
  have hs4 : √l ^ 4 = l ^ 2 := by rw [show √l ^ 4 = (√l ^ 2) ^ 2 by ring, hs]
  have hs0 : √l ≠ 0 := (sqrt_pos.2 hl).ne'
  have sub (f : ℝ → ℝ) : ∫ x, f (x / l) = l * ∫ x, f x := by
    have := Measure.integral_comp_div f l
    rwa [smul_eq_mul, abs_of_pos hl] at this
  have hd (x : ℝ) : deriv (swell ψ l) x = deriv ψ (x / l) / l / √l := by
    have e : swell ψ l = fun x => (√l)⁻¹ * ψ (l⁻¹ * x) := by funext x; rw [swell, div_eq_mul_inv x, mul_comm x, div_eq_mul_inv, mul_comm]
    rw [e, deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, div_eq_mul_inv x, mul_comm x]; field_simp
  have go (f h : ℝ → ℝ) (e : ∀ x, f x = h (x / l)) : ∫ x, f x = l * ∫ x, h x := by rw [← sub h]; exact integral_congr_ae (.of_forall e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [moving, go _ (fun y => deriv ψ y ^ 2 / 2 / l ^ 3) fun x => by rw [hd, div_pow, hs]; field_simp, integral_div, moving]; field_simp
  · rw [pushing, go _ (fun y => g * ψ y ^ 4 / 2 / l ^ 2) fun x => by rw [swell, div_pow, hs4]; field_simp, integral_div, pushing]; field_simp
  · rw [trapped, go _ (fun y => y ^ 2 * ψ y ^ 2 / 2 * l) fun x => by rw [swell, div_pow, hs]; field_simp, integral_mul_const, trapped]; ring
  · rw [go _ (fun y => ψ y ^ 2 / l) fun x => by rw [swell, div_pow, hs], integral_div]; field_simp

/-- The energy at the swelling `b`. -/
noncomputable def stretched (K M T b : ℝ) : ℝ := K / (1 + b) ^ 2 + M / (1 + b) + T * (1 + b) ^ 2

/-- `breath`. -/
noncomputable def breath (K M T : ℝ) : ℝ := √((6 * K + 2 * M + 2 * T) / (2 * T))

theorem stretched_slope (K M T : ℝ) {b : ℝ} (hb : 1 + b ≠ 0) :
    HasDerivAt (stretched K M T) (-2 * K / (1 + b) ^ 3 - M / (1 + b) ^ 2 + 2 * T * (1 + b)) b := by
  have h1 : HasDerivAt (fun b : ℝ => 1 + b) 1 b := (hasDerivAt_id b).const_add 1
  have h2 : HasDerivAt (fun b : ℝ => (1 + b) ^ 2) (2 * (1 + b)) b := by simpa using h1.fun_pow 2
  refine ((((hasDerivAt_const b K).div h2 (pow_ne_zero 2 hb)).add ((hasDerivAt_const b M).div h1 hb)).add (h2.const_mul T)).congr_deriv ?_
  field_simp; ring

/-- **The lab's frequency is that of the swelling**: where the energy is flat at `b = 0`, which means `2K + M = 2T`, its curvature there is `breath² · ⟨x²⟩`. The mass of
the swelling is `⟨x²⟩ = 2T`, since an atom at `x` goes at the speed `x·ḃ`. -/
theorem breath_right {K M T : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hT : 0 < T) (hrest : HasDerivAt (stretched K M T) 0 0) :
    2 * K + M = 2 * T ∧ HasDerivAt (fun b => -2 * K / (1 + b) ^ 3 - M / (1 + b) ^ 2 + 2 * T * (1 + b)) (breath K M T ^ 2 * (2 * T)) 0 := by
  constructor
  · have := (stretched_slope K M T (b := 0) (by norm_num)).unique hrest
    norm_num at this; linarith
  · have h1 : HasDerivAt (fun b : ℝ => 1 + b) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    have h2 : HasDerivAt (fun b : ℝ => (1 + b) ^ 2) 2 0 := by simpa using h1.fun_pow 2
    have h3 : HasDerivAt (fun b : ℝ => (1 + b) ^ 3) 3 0 := by simpa using h1.fun_pow 3
    refine ((((hasDerivAt_const (0 : ℝ) (-2 * K)).div h3 (by norm_num)).sub ((hasDerivAt_const (0 : ℝ) M).div h2 (by norm_num))).add (h1.const_mul (2 * T))).congr_deriv ?_
    rw [breath, sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
    norm_num; ring

/-- **It is 2 for a gas that ignores itself and `√3` for one that only pushes**, and between the two for all others. -/
theorem breath_ends {K M T : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hT : 0 < T) (hrest : 2 * K + M = 2 * T) :
    (M = 0 → breath K M T = 2) ∧ (K = 0 → breath K M T = √3) ∧ √3 ≤ breath K M T ∧ breath K M T ≤ 2 := by
  have e : (6 * K + 2 * M + 2 * T) / (2 * T) = 3 + K / T := by field_simp; linarith
  have hKT : K ≤ T := by linarith
  have h2 : (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩ <;> rw [breath, e]
  · rw [show K = T by linarith, div_self hT.ne', h2]; norm_num
  · rw [h]; simp
  · exact sqrt_le_sqrt (by have := div_nonneg hK hT.le; linarith)
  · rw [h2]; exact sqrt_le_sqrt (by have := (div_le_one hT).2 hKT; linarith)

/-! ### What the light does -/

/-- `kernel`: the blur of the camera. -/
noncomputable def kernel (s x : ℝ) : ℝ := exp (-x ^ 2 / (2 * s * s)) / (s * √(2 * π))

/-- `kick`. -/
noncomputable def kick (s : ℝ) : ℝ := 1 / (8 * √π * s ^ 3)

/-- **The energy that the light gives.** The phase that light of the strength `κ` prints in a unit of time is `√κ` times white noise blurred by the camera's kernel. Its slope
is a momentum with the mean square `κ·∫ kernel'²`, and half of that is `κ·kick`. So a light with `κ = quanta/(2π·kick)` gives as many quanta in a turn, which takes `2π`. -/
theorem kick_right {s : ℝ} (hs : 0 < s) : (∫ x, deriv (kernel s) x ^ 2) / 2 = kick s ∧ ∀ quanta : ℝ, quanta / (2 * π * kick s) * kick s * (2 * π) = quanta := by
  have hp : √π ^ 2 = π := sq_sqrt pi_pos.le
  have hp0 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  constructor
  · have hd (x : ℝ) : deriv (kernel s) x = exp (-x ^ 2 / (2 * s * s)) * (-x / (s * s)) / (s * √(2 * π)) := by
      have h : HasDerivAt (fun x : ℝ => -x ^ 2 / (2 * s * s)) (-x / (s * s)) x := by
        refine (((hasDerivAt_pow 2 x).neg).div_const (2 * s * s)).congr_deriv ?_
        field_simp; norm_num
      exact (h.exp.div_const _).deriv
    have hv : (0 : ℝ) < s ^ 2 / 2 := by positivity
    have e (x : ℝ) : deriv (kernel s) x ^ 2 = 1 / (2 * √π * s ^ 5) * (Ghost.gauss x (s ^ 2 / 2) * x ^ 2) := by
      have h1 : √(2 * π * (s ^ 2 / 2)) = √π * s := by rw [show 2 * π * (s ^ 2 / 2) = π * s ^ 2 by ring, sqrt_mul pi_pos.le, sqrt_sq hs.le]
      have h2 : exp (-x ^ 2 / (2 * s * s)) ^ 2 = exp (-x * x / (2 * (s ^ 2 / 2))) := by
        rw [← exp_nat_mul]; congr 1; push_cast; field_simp
      rw [hd, Ghost.gauss, h1, ← h2, div_pow, mul_pow, mul_pow, sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)]
      field_simp
      rw [hp]
    rw [integral_congr_ae (.of_forall e), integral_const_mul, Ghost.gauss_var hv, kick]
    field_simp; norm_num
  · intro q
    have : kick s ≠ 0 := by rw [kick]; positivity
    field_simp

/-! ### What a picture says -/

/-- `at`: the picture `n` of the cloud at rest, moved by `X` and swollen by `1 + b`. -/
noncomputable def picture (n : ℝ → ℝ) (place X b : ℝ) : ℝ := n ((place - X) / (1 + b)) / (1 + b)

/-- **The slopes that `at` gives with a picture are how it changes with a shift and with a swelling**, wherever `d` is the slope of the picture at rest. -/
theorem picture_moves {n : ℝ → ℝ} {d place X b : ℝ} (hb : 1 + b ≠ 0) (hn : HasDerivAt n d ((place - X) / (1 + b))) :
    HasDerivAt (fun X => picture n place X b) (-d / (1 + b) ^ 2) X ∧
      HasDerivAt (fun b => picture n place X b) (-(n ((place - X) / (1 + b)) + (place - X) / (1 + b) * d) / (1 + b) ^ 2) b := by
  constructor
  · have h : HasDerivAt (fun X : ℝ => (place - X) / (1 + b)) (-1 / (1 + b)) X := ((hasDerivAt_id X).const_sub place).div_const _
    refine ((hn.comp X h).div_const (1 + b)).congr_deriv ?_
    field_simp
  · have h1 : HasDerivAt (fun b : ℝ => 1 + b) 1 b := (hasDerivAt_id b).const_add 1
    have h : HasDerivAt (fun b : ℝ => (place - X) / (1 + b)) (-(place - X) / (1 + b) ^ 2) b := by
      refine ((hasDerivAt_const b (place - X)).div h1 hb).congr_deriv ?_
      ring
    refine ((hn.comp b h).div h1 hb).congr_deriv ?_
    simp only [Function.comp]; field_simp; ring

variable {ι : Type*}

/-- `shift[k]/size[k]`: what a picture says of a motion with the slope `way`, against the picture that was expected. -/
noncomputable def reading (pixels : Finset ι) (way : ι → ℝ) (atoms : ℝ) (off : ι → ℝ) : ℝ :=
  (∑ j ∈ pixels, way j * atoms * off j) / ∑ j ∈ pixels, (way j * atoms) ^ 2

/-- **A small shift is read as it is**: if each pixel is off by its slope times `x`, the reading is `x`. A second motion comes into it by the overlap of the two slopes only. -/
theorem reading_right (pixels : Finset ι) (way other : ι → ℝ) (atoms x y : ℝ) (h : ∑ j ∈ pixels, (way j * atoms) ^ 2 ≠ 0)
    (apart : ∑ j ∈ pixels, way j * other j = 0) : reading pixels way atoms (fun j => atoms * (way j * x + other j * y)) = x := by
  rw [reading, div_eq_iff h, mul_sum]
  have e : ∑ j ∈ pixels, way j * atoms * (atoms * (way j * x + other j * y)) = ∑ j ∈ pixels, x * (way j * atoms) ^ 2 + atoms ^ 2 * y * ∑ j ∈ pixels, way j * other j := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [e, apart, mul_zero, add_zero]

/-- **The noise of a reading is the one that the filter counts on.** Noise of the size `grain` in each pixel by itself gives a reading with the variance `Σ weight² · grain²`. With
the lab's `grain² = 1/(4ηκ·dt·Δ)`, for pixels `Δ` wide, that is `1/(4η·strength·dt)` for the lab's `strength = κ·atoms²·shift`, where `shift = Σ slope²·Δ`. -/
theorem reading_noise (pixels : Finset ι) (way : ι → ℝ) {atoms eta light dt wide : ℝ} (ha : atoms ≠ 0) (he : eta ≠ 0) (hl : light ≠ 0) (ht : dt ≠ 0) (hw : wide ≠ 0)
    (h : ∑ j ∈ pixels, way j ^ 2 ≠ 0) :
    ∑ j ∈ pixels, (way j * atoms / ∑ i ∈ pixels, (way i * atoms) ^ 2) ^ 2 * (1 / (4 * eta * light * dt * wide)) =
      1 / (4 * eta * (light * atoms * atoms * ((∑ j ∈ pixels, way j ^ 2) * wide)) * dt) := by
  have e : ∑ i ∈ pixels, (way i * atoms) ^ 2 = (∑ i ∈ pixels, way i ^ 2) * atoms ^ 2 := by rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [e]
  set S := ∑ i ∈ pixels, way i ^ 2
  have e2 : ∑ j ∈ pixels, (way j * atoms / (S * atoms ^ 2)) ^ 2 * (1 / (4 * eta * light * dt * wide)) = S * (1 / (S * atoms) ^ 2 * (1 / (4 * eta * light * dt * wide))) := by
    have e3 (j : ι) : (way j * atoms / (S * atoms ^ 2)) ^ 2 * (1 / (4 * eta * light * dt * wide)) = way j ^ 2 * (1 / (S * atoms) ^ 2 * (1 / (4 * eta * light * dt * wide))) := by
      field_simp
    simp only [e3]; rw [← sum_mul]
  rw [e2]; field_simp

/-! ### Slopes on the grid -/

/-- `slopeOf` at one place: four differences with the weights 4/5, −1/5, 4/105 and −1/280. -/
noncomputable def slope (f : ℝ → ℝ) (dx x : ℝ) : ℝ :=
  4 / 5 / dx * (f (x + dx) - f (x - dx)) + -1 / 5 / dx * (f (x + 2 * dx) - f (x - 2 * dx)) + 4 / 105 / dx * (f (x + 3 * dx) - f (x - 3 * dx)) +
    -1 / 280 / dx * (f (x + 4 * dx) - f (x - 4 * dx))

/-- **It is exact for every polynomial of the eighth degree**, here written around the place itself, where its slope is `a 1`. -/
theorem eighth (a : ℕ → ℝ) {dx : ℝ} (h : dx ≠ 0) (x : ℝ) : slope (fun y => ∑ k ∈ range 9, a k * (y - x) ^ k) dx x = a 1 := by
  simp only [slope, sum_range_succ, sum_range_zero]
  field_simp; ring

end QMKitChecks.Calming
