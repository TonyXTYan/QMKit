/-
Free flight in two dimensions in one stroke: `js/free-flight.js`, and what `demos/fourier-flight.js` reads off it.
-/
import QMKitChecks.SplitStep
import QMKitChecks.Sums
import QMKitChecks.PathTail
import QMKitChecks.Closed

/-!
# Free flight and the far field

`at(t)` transforms a wave on a periodic grid, turns every momentum by `-ħk²t/2m` and transforms back. `detector(t)` multiplies the wave by `e^{i|x|²/2s}` with
`s = ħt/m`, transforms once, and multiplies by `e^{is|k|²/2 - iπ/2}/s`: this is the wave at the places `x = sk`.

* `toK2_eq`, `fromK2_toK2`, `toK2_fromK2`, `parseval2` : `toK2d` and `fromK2d` are the two sums of the conventions, undo each other, and keep the norm.
* `at_solves` : what `at` gives are the values at the points of the grid of one smooth wave on the ring, and that solves the free Schrödinger equation at every
  time and place
  without error. It is the given wave at `t = 0`.
* `at_add`, `at_momentum`, `at_norm` : flights follow on from each other, forward and back, and leave the density of the momentum and the norm as they are.
* `detector_fresnel` : what `detector` gives is the sum over the source of the propagator of open space, from each point of the grid to `sk`.
* `spreads_solves`, `kernel_packet` : that sum solves the free Schrödinger equation in open space, and the propagator takes a Gaussian packet to where it
  should be.
* `detector_density`, `detector_norm` : `densityK` is `|wave|² s²`, and the norm is that of the source, with the step `s dk` of the detector.
* `detector_late`, `detector_limit`, `score_late` : `phi` tends to the momentum wave, and the score of the lab is 1 but for `√⟨|x|⁴⟩/2s`.
* `chirp_sampled` : from the time on at which the lab changes over to the detector, the factor on the source turns by half a turn at most from point to point.
* `painted_keeps`, `painted_whole` : the brush for the phase leaves the size of the wave alone, turns by half a turn at most, and in its middle gives the
  chosen phase.
-/

namespace QMKitChecks.FreeFlight

open Complex Finset

variable (gx gy : Grid)

/-! ### The two transforms -/

/-- `flightTransform2D`: `toK` along every row, then along every column. -/
noncomputable def toK2 (ψ : Fin gx.n × Fin gy.n → ℂ) (q : Fin gx.n × Fin gy.n) : ℂ := gx.toK (fun i => gy.toK (fun j => ψ (i, j)) q.2) q.1

/-- `flightTransform2D` with `inverse`: `fromK` along every row, then along every column. -/
noncomputable def fromK2 (φ : Fin gx.n × Fin gy.n → ℂ) (q : Fin gx.n × Fin gy.n) : ℂ := gx.fromK (fun i => gy.fromK (fun j => φ (i, j)) q.2) q.1

variable {gx gy}

lemma two_roots (a b : ℝ) : a * b / (2 * Real.pi) = a / √(2 * Real.pi) * (b / √(2 * Real.pi)) := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]

/-- A sum of sums, each with its factor. -/
lemma nest {ι κ : Type*} [Fintype ι] [Fintype κ] (a b : ℂ) (u : ι → ℂ) (f w : ι × κ → ℂ) (e : κ → ℂ) (h : ∀ p, w p = u p.1 * e p.2) :
    a * ∑ i, (b * ∑ j, f (i, j) * e j) * u i = a * b * ∑ p : ι × κ, f p * w p := by
  rw [Fintype.sum_prod_type, mul_assoc a b, mul_sum univ _ b]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [mul_assoc, sum_mul]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [h]; ring)

/-- **`toK2d` is the sum in the conventions**, along both axes. -/
theorem toK2_eq (ψ : Fin gx.n × Fin gy.n → ℂ) (q : Fin gx.n × Fin gy.n) :
    toK2 gx gy ψ q = (gx.dx * gy.dx / (2 * Real.pi) : ℝ) * ∑ p : Fin gx.n × Fin gy.n, ψ p * exp (-(I * (gx.k q.1 * gx.x p.1 + gy.k q.2 * gy.x p.2))) := by
  rw [toK2, Grid.toK_eq, two_roots, ofReal_mul]
  simp only [Grid.toK_eq]
  exact nest _ _ (fun i => exp (-(I * gx.k q.1 * gx.x i))) ψ _ (fun j => exp (-(I * gy.k q.2 * gy.x j))) fun p => by rw [← exp_add]; exact congrArg _ (by ring)

/-- `fromK2d` is the sum in the conventions. -/
theorem fromK2_eq (φ : Fin gx.n × Fin gy.n → ℂ) (q : Fin gx.n × Fin gy.n) :
    fromK2 gx gy φ q = (gx.dk * gy.dk / (2 * Real.pi) : ℝ) * ∑ p : Fin gx.n × Fin gy.n, φ p * exp (I * (gx.k p.1 * gx.x q.1 + gy.k p.2 * gy.x q.2)) := by
  rw [fromK2, Sums.fromK_eq, two_roots, ofReal_mul]
  simp only [Sums.fromK_eq]
  exact nest _ _ (fun i => exp (I * gx.k i * gx.x q.1)) φ _ (fun j => exp (I * gy.k j * gy.x q.2)) fun p => by rw [← exp_add]; exact congrArg _ (by ring)

lemma toK_smul (g : Grid) (c : ℂ) (ψ : Fin g.n → ℂ) (m : Fin g.n) : g.toK (fun j => c * ψ j) m = c * g.toK ψ m := by
  simp only [g.toK_eq, mul_sum]; exact sum_congr rfl fun j _ => by ring

lemma toK_sum (g : Grid) {ι : Type*} (s : Finset ι) (ψ : ι → Fin g.n → ℂ) (m : Fin g.n) : g.toK (fun j => ∑ i ∈ s, ψ i j) m = ∑ i ∈ s, g.toK (ψ i) m := by
  simp only [g.toK_eq, mul_sum, sum_mul]; rw [sum_comm]

lemma toK_sub (g : Grid) (ψ χ : Fin g.n → ℂ) (m : Fin g.n) : g.toK (fun j => ψ j - χ j) m = g.toK ψ m - g.toK χ m := by
  simp only [g.toK_eq, sub_mul, sum_sub_distrib, mul_sub]

/-- **Round trip.** -/
theorem fromK2_toK2 (ψ : Fin gx.n × Fin gy.n → ℂ) : fromK2 gx gy (toK2 gx gy ψ) = ψ := by
  funext ⟨a, b⟩
  have h : ∀ i, gy.fromK (fun j => toK2 gx gy ψ (i, j)) b = gx.toK (fun i' => ψ (i', b)) i := fun i => by
    have e : (fun j => toK2 gx gy ψ (i, j)) = fun j => ∑ i', ((gx.dx / √(2 * Real.pi) : ℝ) * exp (-(I * gx.k i * gx.x i'))) * gy.toK (fun j => ψ (i', j)) j := by
      funext j
      rw [toK2, Grid.toK_eq, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    have lin : ∀ c : Fin gx.n → ℂ, gy.fromK (fun j => ∑ i', c i' * gy.toK (fun j => ψ (i', j)) j) b = ∑ i', c i' * ψ (i', b) := fun c => by
      have := congrFun (gy.fromK_toK fun j => ∑ i', c i' * ψ (i', j)) b
      rw [← this]
      congr 1
      funext j
      rw [toK_sum]
      exact sum_congr rfl fun i' _ => (toK_smul gy _ _ _).symm
    rw [e, lin, Grid.toK_eq, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  change gx.fromK (fun i => gy.fromK (fun j => toK2 gx gy ψ (i, j)) b) a = _
  rw [funext h, gx.fromK_toK]

/-- `toK2d` as a linear map. -/
noncomputable def toK2L (gx gy : Grid) : (Fin gx.n × Fin gy.n → ℂ) →ₗ[ℂ] Fin gx.n × Fin gy.n → ℂ where
  toFun := toK2 gx gy
  map_add' ψ χ := by funext q; simp only [toK2_eq, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  map_smul' c ψ := by funext q; simp only [toK2_eq, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]; exact sum_congr rfl fun j _ => by ring

/-- **The other way round**: a spectrum that is painted is the spectrum of the wave that it gives. -/
theorem toK2_fromK2 (φ : Fin gx.n × Fin gy.n → ℂ) : toK2 gx gy (fromK2 gx gy φ) = φ := by
  have hi : Function.Injective (toK2L gx gy) := Function.LeftInverse.injective (g := fromK2 gx gy) fromK2_toK2
  obtain ⟨ψ, rfl⟩ := LinearMap.surjective_of_injective hi φ
  change toK2 gx gy (fromK2 gx gy (toK2 gx gy ψ)) = toK2 gx gy ψ
  rw [fromK2_toK2]

/-- **The norm in both planes**: `Σ|φ|² dk_x dk_y = Σ|ψ|² dx dy`. -/
theorem parseval2 (ψ : Fin gx.n × Fin gy.n → ℂ) : sumSq (toK2 gx gy ψ) * (gx.dk * gy.dk) = sumSq ψ * (gx.dx * gy.dx) := by
  have h1 : ∀ b, (∑ a, normSq (toK2 gx gy ψ (a, b))) * gx.dk = (∑ i, normSq (gy.toK (fun j => ψ (i, j)) b)) * gx.dx :=
      fun b => gx.toK_parseval fun i => gy.toK (fun j => ψ (i, j)) b
  have h2 : ∀ i, (∑ b, normSq (gy.toK (fun j => ψ (i, j)) b)) * gy.dk = (∑ j, normSq (ψ (i, j))) * gy.dx := fun i => gy.toK_parseval fun j => ψ (i, j)
  calc sumSq (toK2 gx gy ψ) * (gx.dk * gy.dk) = (∑ b, (∑ a, normSq (toK2 gx gy ψ (a, b))) * gx.dk) * gy.dk := by
        rw [sumSq, Fintype.sum_prod_type_right, sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring
    _ = (∑ i, (∑ b, normSq (gy.toK (fun j => ψ (i, j)) b)) * gy.dk) * gx.dx := by
        simp_rw [h1, sum_mul]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by simp_rw [h2]; rw [sumSq, Fintype.sum_prod_type, sum_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring

/-! ### `at` -/

variable (gx gy) in
/-- The angles of `at`: `-(ħt/2m)(k_x² + k_y²)`. -/
noncomputable def angle (m ħ t : ℝ) (q : Fin gx.n × Fin gy.n) : ℝ := -(ħ * t / (2 * m)) * (gx.k q.1 ^ 2 + gy.k q.2 ^ 2)

variable (gx gy) in
/-- `FreeFlight2D.at`. At `t = 0` the code returns the wave itself: see `at_zero`. -/
noncomputable def flown (m ħ t : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) : Fin gx.n × Fin gy.n → ℂ := fromK2 gx gy (turn (angle gx gy m ħ t) (toK2 gx gy ψ))

/-- What `at` leaves out at `t = 0` would change nothing. -/
theorem at_zero (m ħ : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) : flown gx gy m ħ 0 ψ = ψ := by
  have : angle gx gy m ħ 0 = 0 := by funext q; simp [angle]
  rw [flown, this, turn_zero, fromK2_toK2]

/-- **Flights follow on from each other**, for times of either sign. So a flight of `-t` undoes one of `t`. -/
theorem at_add (m ħ t s : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) : flown gx gy m ħ t (flown gx gy m ħ s ψ) = flown gx gy m ħ (t + s) ψ := by
  rw [flown, flown, toK2_fromK2, turn_turn, flown]
  congr 2
  funext q; simp only [Pi.add_apply, angle]; ring

/-- **The density of the momentum stays**, at every `k`. -/
theorem at_momentum (m ħ t : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) (q : Fin gx.n × Fin gy.n) :
    normSq (toK2 gx gy (flown gx gy m ħ t ψ) q) = normSq (toK2 gx gy ψ q) := by rw [flown, toK2_fromK2, normSq_turn]

/-- The norm stays. -/
theorem at_norm (m ħ t : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) : sumSq (flown gx gy m ħ t ψ) = sumSq ψ := by
  have h1 := parseval2 (gx := gx) (gy := gy) (flown gx gy m ħ t ψ)
  have h2 : sumSq (toK2 gx gy (flown gx gy m ħ t ψ)) = sumSq (toK2 gx gy ψ) := sum_congr rfl fun q _ => at_momentum m ħ t ψ q
  rw [h2, parseval2] at h1
  exact (mul_right_cancel₀ (mul_pos gx.dx_pos gy.dx_pos).ne' h1).symm

variable (gx gy) in
/-- One wave of the ring, `e^{i(k_x x + k_y y)}`, with its angle at the time `t`. -/
noncomputable def ripple (m ħ : ℝ) (p : Fin gx.n × Fin gy.n) (t x y : ℝ) : ℂ := exp (I * (angle gx gy m ħ t p + gx.k p.1 * x + gy.k p.2 * y))

variable (gx gy) in
/-- The wave between the points of the grid: the sum of `fromK2d` at any place, with weights `w` for its derivatives. -/
noncomputable def between (m ħ : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) (w : Fin gx.n × Fin gy.n → ℂ) (t x y : ℝ) : ℂ :=
  (gx.dk * gy.dk / (2 * Real.pi) : ℝ) * ∑ p : Fin gx.n × Fin gy.n, w p * toK2 gx gy ψ p * ripple gx gy m ħ p t x y

lemma ripple_t (m ħ : ℝ) (p : Fin gx.n × Fin gy.n) (t x y : ℝ) :
    HasDerivAt (fun t => ripple gx gy m ħ p t x y) (I * ((-(ħ / (2 * m)) * (gx.k p.1 ^ 2 + gy.k p.2 ^ 2) : ℝ) : ℂ) * ripple gx gy m ħ p t x y) t := by
  have h : HasDerivAt (fun t : ℝ => I * ((angle gx gy m ħ t p : ℝ) + gx.k p.1 * x + gy.k p.2 * y))
      (I * ((-(ħ / (2 * m)) * (gx.k p.1 ^ 2 + gy.k p.2 ^ 2) : ℝ) : ℂ)) t := by
    refine HasDerivAt.const_mul I (HasDerivAt.add_const _ (HasDerivAt.add_const _ (HasDerivAt.ofReal_comp ?_)))
    have := (hasDerivAt_id' t).const_mul (-(ħ / (2 * m)) * (gx.k p.1 ^ 2 + gy.k p.2 ^ 2))
    rw [mul_one] at this
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [angle]; ring
  exact h.cexp.congr_deriv (by rw [ripple]; ring)

lemma ripple_x (m ħ : ℝ) (p : Fin gx.n × Fin gy.n) (t x y : ℝ) : HasDerivAt (fun x => ripple gx gy m ħ p t x y) (I * gx.k p.1 * ripple gx gy m ħ p t x y) x := by
  have h : HasDerivAt (fun x : ℝ => I * ((angle gx gy m ħ t p : ℝ) + gx.k p.1 * x + gy.k p.2 * y)) (I * (gx.k p.1 * ((1 : ℝ) : ℂ))) x :=
    HasDerivAt.const_mul I (HasDerivAt.add_const _ (HasDerivAt.const_add _ (HasDerivAt.const_mul _ (hasDerivAt_id' x).ofReal_comp)))
  exact h.cexp.congr_deriv (by rw [ripple]; push_cast; ring)

lemma ripple_y (m ħ : ℝ) (p : Fin gx.n × Fin gy.n) (t x y : ℝ) : HasDerivAt (fun y => ripple gx gy m ħ p t x y) (I * gy.k p.2 * ripple gx gy m ħ p t x y) y := by
  have h : HasDerivAt (fun y : ℝ => I * ((angle gx gy m ħ t p : ℝ) + gx.k p.1 * x + gy.k p.2 * y)) (I * (gy.k p.2 * ((1 : ℝ) : ℂ))) y :=
    HasDerivAt.const_mul I (HasDerivAt.const_add _ (HasDerivAt.const_mul _ (hasDerivAt_id' y).ofReal_comp))
  exact h.cexp.congr_deriv (by rw [ripple]; push_cast; ring)

/-- A sum of waves is differentiated wave by wave. -/
lemma sum_deriv {C : ℂ} {u v : Fin gx.n × Fin gy.n → ℂ} {f : Fin gx.n × Fin gy.n → ℝ → ℂ} {s : ℝ} (h : ∀ p, HasDerivAt (f p) (v p * f p s) s) :
    HasDerivAt (fun s => C * ∑ p, u p * f p s) (C * ∑ p, u p * (v p * f p s)) s :=
  HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun p _ => (h p).const_mul (u p))

lemma between_t (m ħ : ℝ) (ψ w : Fin gx.n × Fin gy.n → ℂ) (t x y : ℝ) : HasDerivAt (fun t => between gx gy m ħ ψ w t x y)
    (between gx gy m ħ ψ (fun p => I * ((-(ħ / (2 * m)) * (gx.k p.1 ^ 2 + gy.k p.2 ^ 2) : ℝ) : ℂ) * w p) t x y) t :=
  (sum_deriv fun p => ripple_t m ħ p t x y).congr_deriv (congrArg _ (sum_congr rfl fun p _ => by ring))

lemma between_x (m ħ : ℝ) (ψ w : Fin gx.n × Fin gy.n → ℂ) (t x y : ℝ) : HasDerivAt (fun x => between gx gy m ħ ψ w t x y)
    (between gx gy m ħ ψ (fun p => I * gx.k p.1 * w p) t x y) x :=
  (sum_deriv fun p => ripple_x m ħ p t x y).congr_deriv (congrArg _ (sum_congr rfl fun p _ => by ring))

lemma between_y (m ħ : ℝ) (ψ w : Fin gx.n × Fin gy.n → ℂ) (t x y : ℝ) : HasDerivAt (fun y => between gx gy m ħ ψ w t x y)
    (between gx gy m ħ ψ (fun p => I * gy.k p.2 * w p) t x y) y :=
  (sum_deriv fun p => ripple_y m ħ p t x y).congr_deriv (congrArg _ (sum_congr rfl fun p _ => by ring))

/-- At the points of the grid it is what `at` gives. -/
lemma between_grid (m ħ t : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) (q : Fin gx.n × Fin gy.n) :
    between gx gy m ħ ψ (fun _ => 1) t (gx.x q.1) (gy.x q.2) = flown gx gy m ħ t ψ q := by
  rw [flown, fromK2_eq, between]
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  rw [turn, ripple, one_mul, mul_comm (exp (_ * I)), mul_assoc, ← exp_add]
  exact congrArg _ (congrArg _ (by ring))

lemma whole_turn (g : Grid) (a : Fin g.n) : exp (I * (g.k a * g.L)) = 1 := by
  have hL : (g.L : ℂ) ≠ 0 := by exact_mod_cast g.L_pos.ne'
  rw [exp_eq_one_iff]
  refine ⟨((a : ℕ) : ℤ) - (g.n / 2 : ℕ), ?_⟩
  rw [Grid.k, Grid.dk]
  generalize g.n / 2 = r
  push_cast; field_simp

/-- **`at` is exact.** There is one smooth wave `Ψ(t, x, y)`, the sum of the waves that the grid keeps, that solves `iħ ∂Ψ/∂t = -(ħ²/2m)(∂²Ψ/∂x² + ∂²Ψ/∂y²)` at
every time and
place, has the length of the grid as its period, is the given wave at the points of the grid at `t = 0`, and is what `at(t)` gives there at any other time `t`.
-/
theorem at_solves {m ħ : ℝ} (hm : m ≠ 0) (ψ : Fin gx.n × Fin gy.n → ℂ) :
    ∃ Ψ Ψt Ψx Ψy Ψxx Ψyy : ℝ → ℝ → ℝ → ℂ,
      (∀ t x y, HasDerivAt (fun t => Ψ t x y) (Ψt t x y) t ∧ HasDerivAt (fun x => Ψ t x y) (Ψx t x y) x ∧ HasDerivAt (fun x => Ψx t x y) (Ψxx t x y) x
        ∧ HasDerivAt (fun y => Ψ t x y) (Ψy t x y) y ∧ HasDerivAt (fun y => Ψy t x y) (Ψyy t x y) y)
      ∧ (∀ t x y, I * ħ * Ψt t x y = -(ħ ^ 2 / (2 * m) : ℝ) * (Ψxx t x y + Ψyy t x y))
      ∧ (∀ t x y, Ψ t (x + gx.L) y = Ψ t x y ∧ Ψ t x (y + gy.L) = Ψ t x y)
      ∧ (∀ q : Fin gx.n × Fin gy.n, Ψ 0 (gx.x q.1) (gy.x q.2) = ψ q)
      ∧ ∀ t, ∀ q : Fin gx.n × Fin gy.n, Ψ t (gx.x q.1) (gy.x q.2) = flown gx gy m ħ t ψ q := by
  refine ⟨between gx gy m ħ ψ fun _ => 1, _, _, _, _, _, fun t x y => ⟨between_t m ħ ψ _ t x y, between_x m ħ ψ _ t x y, between_x m ħ ψ _ t x y,
      between_y m ħ ψ _ t x y,
    between_y m ħ ψ _ t x y⟩, fun t x y => ?_, fun t x y => ⟨?_, ?_⟩, fun q => ?_, fun t q => between_grid m ħ t ψ q⟩
  · have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    simp only [between, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    push_cast
    field_simp
  · rw [between, between]
    refine congrArg _ (sum_congr rfl fun p _ => congrArg _ ?_)
    rw [ripple, ripple, show I * ((angle gx gy m ħ t p : ℝ) + gx.k p.1 * ((x + gx.L : ℝ) : ℂ) + gy.k p.2 * y)
      = I * ((angle gx gy m ħ t p : ℝ) + gx.k p.1 * x + gy.k p.2 * y) + I * (gx.k p.1 * gx.L) by push_cast; ring, exp_add, whole_turn, mul_one]
  · rw [between, between]
    refine congrArg _ (sum_congr rfl fun p _ => congrArg _ ?_)
    rw [ripple, ripple, show I * ((angle gx gy m ħ t p : ℝ) + gx.k p.1 * x + gy.k p.2 * ((y + gy.L : ℝ) : ℂ))
      = I * ((angle gx gy m ħ t p : ℝ) + gx.k p.1 * x + gy.k p.2 * y) + I * (gy.k p.2 * gy.L) by push_cast; ring, exp_add, whole_turn, mul_one]
  · rw [between_grid, at_zero]

/-! ### `detector` -/

variable (gx gy) in
/-- The angles that `detector` turns the source by: `|x|²/2s`, with `s = ħt/m`. -/
noncomputable def chirp (s : ℝ) (q : Fin gx.n × Fin gy.n) : ℝ := (gx.x q.1 ^ 2 + gy.x q.2 ^ 2) / (2 * s)

variable (gx gy) in
/-- `phi` of `detector`. -/
noncomputable def farPhi (s : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) : Fin gx.n × Fin gy.n → ℂ := toK2 gx gy (turn (chirp gx gy s) ψ)

variable (gx gy) in
/-- `wave` of `detector`, at the place `(s k_x, s k_y)`: `c` and `s` of the code carry the `1/s`. -/
noncomputable def farWave (s : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) (q : Fin gx.n × Fin gy.n) : ℂ :=
  farPhi gx gy s ψ q * ((Real.cos (s * (gx.k q.1 ^ 2 + gy.k q.2 ^ 2) / 2 - Real.pi / 2) / s : ℝ)
    + (Real.sin (s * (gx.k q.1 ^ 2 + gy.k q.2 ^ 2) / 2 - Real.pi / 2) / s : ℝ) * I)

variable (gx gy) in
/-- The sum over the source of the propagator of open space (`Paths.kernel`, which is that of `paths.free` in the library), along both axes. -/
noncomputable def spreads (m ħ : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) (t x y : ℝ) : ℂ :=
  ∑ p : Fin gx.n × Fin gy.n, Paths.kernel m ħ t (gx.x p.1) x * Paths.kernel m ħ t (gy.x p.2) y * ψ p * (gx.dx * gy.dx : ℝ)

/-- **`detector` is the propagator of open space**: its wave at `(s k_x, s k_y)`, with `s = ħt/m`, is the sum over the points of the source of
`K(t; x' → s k_x) K(t; y' → s k_y) ψ(x', y') dx dy`,
exactly and at every `t > 0`. So nothing comes back in at the other side of the grid, and what is left out is only what lies between and beyond the points of
the source. -/
theorem detector_fresnel {m ħ t : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (ht : 0 < t) (ψ : Fin gx.n × Fin gy.n → ℂ) (q : Fin gx.n × Fin gy.n) :
    farWave gx gy (ħ * t / m) ψ q = spreads gx gy m ħ ψ t (ħ * t / m * gx.k q.1) (ħ * t / m * gy.k q.2) := by
  have hs : 0 < ħ * t / m := by positivity
  have root : √(m / (2 * Real.pi * ħ * t)) * √(m / (2 * Real.pi * ħ * t)) = 1 / (2 * Real.pi) / (ħ * t / m) := by
    rw [Real.mul_self_sqrt (by positivity)]; field_simp
  rw [farWave, farPhi, toK2_eq, spreads, mul_sum, sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [Paths.kernel, Paths.kernel, turn, chirp]
  have e1 : ((Real.cos (ħ * t / m * (gx.k q.1 ^ 2 + gy.k q.2 ^ 2) / 2 - Real.pi / 2) / (ħ * t / m) : ℝ) : ℂ)
      + (Real.sin (ħ * t / m * (gx.k q.1 ^ 2 + gy.k q.2 ^ 2) / 2 - Real.pi / 2) / (ħ * t / m) : ℝ) * I
      = (1 / (ħ * t / m) : ℝ) * exp (((ħ * t / m * (gx.k q.1 ^ 2 + gy.k q.2 ^ 2) / 2 - Real.pi / 2 : ℝ) : ℂ) * I) := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    generalize ħ * t / m = r
    push_cast; ring
  have e2 : exp (((m * (ħ * t / m * gx.k q.1 - gx.x p.1) ^ 2 / (2 * t) / ħ - Real.pi / 4 : ℝ) : ℂ) * I)
      * exp (((m * (ħ * t / m * gy.k q.2 - gy.x p.2) ^ 2 / (2 * t) / ħ - Real.pi / 4 : ℝ) : ℂ) * I)
      = exp ((((gx.x p.1 ^ 2 + gy.x p.2 ^ 2) / (2 * (ħ * t / m)) : ℝ) : ℂ) * I) * exp (-(I * (gx.k q.1 * gx.x p.1 + gy.k q.2 * gy.x p.2)))
        * exp (((ħ * t / m * (gx.k q.1 ^ 2 + gy.k q.2 ^ 2) / 2 - Real.pi / 2 : ℝ) : ℂ) * I) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    have : m * (ħ * t / m * gx.k q.1 - gx.x p.1) ^ 2 / (2 * t) / ħ - Real.pi / 4 + (m * (ħ * t / m * gy.k q.2 - gy.x p.2) ^ 2 / (2 * t) / ħ - Real.pi / 4)
        = (gx.x p.1 ^ 2 + gy.x p.2 ^ 2) / (2 * (ħ * t / m)) - (gx.k q.1 * gx.x p.1 + gy.k q.2 * gy.x p.2)
            + (ħ * t / m * (gx.k q.1 ^ 2 + gy.k q.2 ^ 2) / 2 - Real.pi / 2) := by
      field_simp; ring
    refine congrArg _ ?_
    rw [← add_mul, ← ofReal_add, this]; push_cast; ring
  rw [e1]
  have e3 : ((√(m / (2 * Real.pi * ħ * t)) : ℝ) : ℂ) * (√(m / (2 * Real.pi * ħ * t)) : ℝ) * (gx.dx * gy.dx : ℝ) = (gx.dx * gy.dx / (2 * Real.pi) : ℝ)
      * (1 / (ħ * t / m) : ℝ) := by
    rw [← ofReal_mul, root, ← ofReal_mul, ← ofReal_mul]; exact congrArg _ (by ring)
  linear_combination -(((√(m / (2 * Real.pi * ħ * t)) : ℝ) : ℂ) * (√(m / (2 * Real.pi * ħ * t)) : ℝ) * (gx.dx * gy.dx : ℝ) * ψ p) * e2
    - (ψ p * (exp ((((gx.x p.1 ^ 2 + gy.x p.2 ^ 2) / (2 * (ħ * t / m)) : ℝ) : ℂ) * I) * exp (-(I * (gx.k q.1 * gx.x p.1 + gy.k q.2 * gy.x p.2)))
        * exp (((ħ * t / m * (gx.k q.1 ^ 2 + gy.k q.2 ^ 2) / 2 - Real.pi / 2 : ℝ) : ℂ) * I))) * e3

/-- The propagator in time and in the place where it arrives, for its slope and its bend: `iħ ∂K/∂t = -(ħ²/2m) ∂²K/∂b²`. -/
lemma kernel_moves {m ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    HasDerivAt (fun t => Paths.kernel m ħ t a b) ((-(1 / (2 * t)) - I * (m * (b - a) ^ 2 / (2 * t ^ 2 * ħ))) * Paths.kernel m ħ t a b) t
    ∧ HasDerivAt (fun b => Paths.kernel m ħ t a b) (I * (m * (b - a) / (t * ħ)) * Paths.kernel m ħ t a b) b
    ∧ HasDerivAt (fun b : ℝ => I * (m * (b - a) / (t * ħ)) * Paths.kernel m ħ t a b)
        (((I * (m * (b - a) / (t * ħ))) ^ 2 + I * (m / (t * ħ))) * Paths.kernel m ħ t a b) b := by
  have hx : ∀ b : ℝ, HasDerivAt (fun b => Paths.kernel m ħ t a b) (I * (m * (b - a) / (t * ħ)) * Paths.kernel m ħ t a b) b := fun b => by
    have h : HasDerivAt (fun b : ℝ => m * (b - a) ^ 2 / (2 * t) / ħ - Real.pi / 4) (m * (b - a) / (t * ħ)) b := by
      have := ((((hasDerivAt_id' b).sub_const a).pow 2).const_mul m |>.div_const (2 * t) |>.div_const ħ).sub_const (Real.pi / 4)
      refine this.congr_deriv ?_
      simp only [Nat.cast_ofNat, pow_one, Nat.reduceSub, mul_one]; field_simp
    have := ((h.ofReal_comp.mul_const I).cexp).const_mul ((√(m / (2 * Real.pi * ħ * t)) : ℝ) : ℂ)
    refine this.congr_deriv ?_
    rw [Paths.kernel]; push_cast; ring
  refine ⟨?_, hx b, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => √(m / (2 * Real.pi * ħ * t))) (-(1 / (2 * t)) * √(m / (2 * Real.pi * ħ * t))) t := by
      have hp : 0 < m / (2 * Real.pi * ħ * t) := by positivity
      have h0 : HasDerivAt (fun t : ℝ => m / (2 * Real.pi * ħ * t)) (-(m / (2 * Real.pi * ħ * t) / t)) t := by
        have := ((hasDerivAt_id' t).const_mul (2 * Real.pi * ħ)).fun_inv (by positivity) |>.const_mul m
        refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [div_eq_mul_inv])
        field_simp
      refine (h0.sqrt hp.ne').congr_deriv ?_
      have hr := Real.mul_self_sqrt hp.le
      have hr0 : √(m / (2 * Real.pi * ħ * t)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
      generalize √(m / (2 * Real.pi * ħ * t)) = r at *
      rw [← hr]; field_simp
    have h2 : HasDerivAt (fun t : ℝ => m * (b - a) ^ 2 / (2 * t) / ħ - Real.pi / 4) (-(m * (b - a) ^ 2 / (2 * t ^ 2 * ħ))) t := by
      have := (((hasDerivAt_id' t).const_mul 2).fun_inv (by positivity) |>.const_mul (m * (b - a) ^ 2) |>.div_const ħ).sub_const (Real.pi / 4)
      refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp only [div_eq_mul_inv])
      field_simp
    have := h1.ofReal_comp.fun_mul (h2.ofReal_comp.mul_const I).cexp
    refine this.congr_deriv ?_
    rw [Paths.kernel]; push_cast; ring
  · have h : HasDerivAt (fun b : ℝ => I * ((m * (b - a) / (t * ħ) : ℝ) : ℂ)) (I * ((m / (t * ħ) : ℝ) : ℂ)) b := by
      refine HasDerivAt.const_mul I (HasDerivAt.ofReal_comp ?_)
      refine ((((hasDerivAt_id' b).sub_const a).const_mul m).div_const (t * ħ)).congr_deriv (by rw [mul_one])
    have := h.fun_mul (hx b)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    · push_cast; ring
    · push_cast; ring

/-- **What `detector` samples solves the free Schrödinger equation in open space**, at every time `t > 0` and every place, on the points of the detector or
not. -/
theorem spreads_solves {m ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (ψ : Fin gx.n × Fin gy.n → ℂ) :
    ∃ Ψt Ψx Ψy Ψxx Ψyy : ℝ → ℝ → ℝ → ℂ, ∀ t x y, 0 < t →
      HasDerivAt (fun t => spreads gx gy m ħ ψ t x y) (Ψt t x y) t ∧ HasDerivAt (fun x => spreads gx gy m ħ ψ t x y) (Ψx t x y) x
          ∧ HasDerivAt (fun x => Ψx t x y) (Ψxx t x y) x
        ∧ HasDerivAt (fun y => spreads gx gy m ħ ψ t x y) (Ψy t x y) y ∧ HasDerivAt (fun y => Ψy t x y) (Ψyy t x y) y
        ∧ I * ħ * Ψt t x y = -(ħ ^ 2 / (2 * m) : ℝ) * (Ψxx t x y + Ψyy t x y) := by
  let K := Paths.kernel m ħ
  let T : ℝ → ℝ → ℝ → ℂ := fun t a b => (-(1 / (2 * t)) - I * (m * (b - a) ^ 2 / (2 * t ^ 2 * ħ))) * K t a b
  let S : ℝ → ℝ → ℝ → ℂ := fun t a b => I * (m * (b - a) / (t * ħ)) * K t a b
  let B : ℝ → ℝ → ℝ → ℂ := fun t a b => ((I * (m * (b - a) / (t * ħ))) ^ 2 + I * (m / (t * ħ))) * K t a b
  let add : (Fin gx.n × Fin gy.n → ℂ) → ℂ := fun f => ∑ p, f p * ψ p * (gx.dx * gy.dx : ℝ)
  refine ⟨fun t x y => add fun p => T t (gx.x p.1) x * K t (gy.x p.2) y + K t (gx.x p.1) x * T t (gy.x p.2) y, fun t x y => add fun p => S t (gx.x p.1) x
      * K t (gy.x p.2) y,
    fun t x y => add fun p => K t (gx.x p.1) x * S t (gy.x p.2) y, fun t x y => add fun p => B t (gx.x p.1) x * K t (gy.x p.2) y,
    fun t x y => add fun p => K t (gx.x p.1) x * B t (gy.x p.2) y, fun t x y ht => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact HasDerivAt.fun_sum fun p _ => (((kernel_moves hm hħ ht _ _).1.fun_mul (kernel_moves hm hħ ht _ _).1).mul_const _).mul_const _
  · exact HasDerivAt.fun_sum fun p _ => (((kernel_moves hm hħ ht _ _).2.1.mul_const _).mul_const _).mul_const _
  · exact HasDerivAt.fun_sum fun p _ => (((kernel_moves hm hħ ht _ _).2.2.mul_const _).mul_const _).mul_const _
  · exact HasDerivAt.fun_sum fun p _ => (((kernel_moves hm hħ ht _ _).2.1.const_mul _).mul_const _).mul_const _
  · exact HasDerivAt.fun_sum fun p _ => (((kernel_moves hm hħ ht _ _).2.2.const_mul _).mul_const _).mul_const _
  · have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have one : ∀ a b : ℝ, I * ħ * T t a b = -(ħ ^ 2 / (2 * m) : ℝ) * B t a b := fun a b => by
      simp only [T, B]
      have : I * (ħ : ℂ) * (-(1 / (2 * t)) - I * (m * (b - a) ^ 2 / (2 * t ^ 2 * ħ))) = -(ħ ^ 2 / (2 * m) : ℝ)
          * ((I * (m * (b - a) / (t * ħ))) ^ 2 + I * (m / (t * ħ))) := by
        push_cast; field_simp; ring
      linear_combination K t a b * this
    simp only [add]
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    linear_combination (K t (gy.x p.2) y * ψ p * (gx.dx * gy.dx : ℝ)) * one (gx.x p.1) x + (K t (gx.x p.1) x * ψ p * (gx.dx * gy.dx : ℝ)) * one (gy.x p.2) y

/-- **The propagator takes a Gaussian packet to where it should be**: the wave of `packets.free_gaussian` at the start, spread by `K(t; a → b)` over all of the
line, is that wave at the time `t`,
its size and its phase with it. This is what fixes the factor `e^{-iπ/2}/s` of `detector`. -/
theorem kernel_packet {m ħ s0 t : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (hs : 0 < s0) (ht : 0 < t) (x0 k0 b : ℝ) :
    ∫ a : ℝ, Paths.kernel m ħ t a b * Closed.packet s0 x0 k0 m ħ 0 a = Closed.packet s0 x0 k0 m ħ t b := by
  have hz := Closed.s2_ne (m := m) (hb := ħ) hs t
  have hdef : Closed.s2 s0 m ħ t = s0 * s0 + I * ħ * t / (2 * m) := rfl
  have h0 : Closed.s2 s0 m ħ 0 = ((s0 ^ 2 : ℝ) : ℂ) := by rw [Closed.s2]; push_cast; ring
  have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hsc : (s0 : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set z := Closed.s2 s0 m ħ t with hzd
  set β : ℂ := I * m / (2 * t * ħ) - 1 / (4 * s0 ^ 2) with hβ
  have hβz : β = -(m * z / (I * (2 * ħ * t * s0 ^ 2))) := by
    rw [hβ, hdef]; field_simp; ring_nf; rw [I_sq]; ring
  have hβre : β.re < 0 := by
    have : β = ((-(1 / (4 * s0 ^ 2)) : ℝ) : ℂ) + ((m / (2 * t * ħ) : ℝ) : ℂ) * I := by rw [hβ]; push_cast; ring
    rw [this, add_re, re_ofReal_mul, ofReal_re, I_re, mul_zero, add_zero, neg_lt_zero]; positivity
  have hroot : (Real.pi / -β : ℂ) ^ (1 / 2 : ℂ) = (√(2 * Real.pi * ħ * t / m) * s0 : ℝ) * exp ((Real.pi / 4 : ℝ) * I) / z ^ (1 / 2 : ℂ) := by
    have e1 : (Real.pi / -β : ℂ) = ((2 * Real.pi * ħ * t / m * s0 ^ 2 : ℝ) : ℂ) * (I * z⁻¹) := by
      rw [hβz]; push_cast; field_simp
    have hre : 0 < z.re := by rw [hzd, Closed.s2_re]; positivity
    have him : 0 < z.im := by rw [hzd, Closed.s2_im]; positivity
    have a1 : arg z ∈ Set.Ioo 0 (Real.pi / 2) := by
      constructor
      · have := arg_nonneg_iff.2 him.le
        exact lt_of_le_of_ne this fun h => him.ne' (arg_eq_zero_iff.1 h.symm).2
      · exact (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))).2
    have a2 : arg z ≠ Real.pi := by have := Real.pi_pos; linarith [a1.2]
    have a3 : arg z⁻¹ = -arg z := by rw [arg_inv, ite_eq_right a2]
    have a4 : (I * z⁻¹) ^ (1 / 2 : ℂ) = I ^ (1 / 2 : ℂ) * z⁻¹ ^ (1 / 2 : ℂ) := by
      refine mul_cpow ?_ _
      rw [arg_I, a3]; constructor <;> linarith [a1.1, a1.2, Real.pi_pos]
    have a5 : I ^ (1 / 2 : ℂ) = exp ((Real.pi / 4 : ℝ) * I) := by
      rw [cpow_def_of_ne_zero I_ne_zero, log_I]; exact congrArg _ (by push_cast; ring)
    rw [e1, mul_cpow (by rw [arg_ofReal_of_nonneg (by positivity), zero_add]; exact ⟨neg_pi_lt_arg _, arg_le_pi _⟩), a4, a5, inv_cpow _ _ a2,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
          Real.sqrt_sq hs.le, div_eq_mul_inv]
    ring
  have hs2 : (((s0 ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = s0 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  set C : ℂ := (((2 * Real.pi) ^ (-(1 / 4) : ℝ) * √s0 : ℝ) : ℂ) with hC
  set γ : ℂ := I * k0 - I * m * b / (t * ħ) + x0 / (2 * s0 ^ 2) with hγ
  set δ : ℂ := I * m * b ^ 2 / (2 * t * ħ) - I * (Real.pi / 4) - I * k0 * x0 - x0 ^ 2 / (4 * s0 ^ 2) with hδ
  have e (a : ℝ) : Paths.kernel m ħ t a b * Closed.packet s0 x0 k0 m ħ 0 a = ((√(m / (2 * Real.pi * ħ * t)) : ℝ) * (C / s0)) * exp (β * a ^ 2 + γ * a + δ) := by
    rw [Paths.kernel, Closed.packet, h0, hs2, ← hC]
    have : exp (((m * (b - a) ^ 2 / (2 * t) / ħ - Real.pi / 4 : ℝ) : ℂ) * I)
        * exp (I * k0 * (a - x0) - I * ħ * k0 * k0 * (0 : ℝ) / (2 * m) - (a - x0 - ħ * k0 / m * (0 : ℝ)) ^ 2 / (4 * ((s0 ^ 2 : ℝ) : ℂ)))
            = exp (β * a ^ 2 + γ * a + δ) := by
      rw [← exp_add]; refine congrArg _ ?_
      rw [hβ, hγ, hδ]; push_cast; field_simp; ring
    rw [← this]; ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul, integral_cexp_quadratic hβre, hroot, Closed.packet, ← hC, ← hzd]
  have h1 : √(m / (2 * Real.pi * ħ * t)) * √(2 * Real.pi * ħ * t / m) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show m / (2 * Real.pi * ħ * t) * (2 * Real.pi * ħ * t / m) = 1 by field_simp, Real.sqrt_one]
  have h2 : ((√(m / (2 * Real.pi * ħ * t)) : ℝ) : ℂ) * (√(2 * Real.pi * ħ * t / m) : ℝ) = 1 := by rw [← ofReal_mul, h1, ofReal_one]
  have h3 : exp ((Real.pi / 4 : ℝ) * I) * exp (δ - γ ^ 2 / (4 * β)) = exp (I * k0 * (b - x0) - I * ħ * k0 * k0 * t / (2 * m) - (b - x0 - ħ * k0 / m * t) ^ 2 /
      (4 * z)) := by
    rw [← exp_add]; refine congrArg _ ?_
    have hz' : (s0 * s0 + I * ħ * t / (2 * m) : ℂ) ≠ 0 := by rw [← hdef]; exact hz
    have hz'' : (2 * m * s0 ^ 2 + I * ħ * t : ℂ) ≠ 0 := fun h => hz' (by
      have : (s0 * s0 + I * ħ * t / (2 * m) : ℂ) = (2 * m * s0 ^ 2 + I * ħ * t) / (2 * m) := by field_simp
      rw [this, h, zero_div])
    have g : γ ^ 2 / (4 * β) = -(I * (ħ * t * s0 ^ 2) * γ ^ 2 / (2 * m * z)) := by
      rw [hβz]; field_simp; ring
    rw [g, hδ, hγ, hdef]
    rw [show (s0 * s0 + I * ħ * t / (2 * m) : ℂ) = (2 * m * s0 ^ 2 + I * ħ * t) / (2 * m) by field_simp]
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = 2 * m * s0 ^ 2 + I * ħ * t := ⟨_, rfl⟩
    rw [← hw] at hz'' ⊢
    push_cast
    field_simp
    rw [hw]
    ring_nf
    simp only [I_sq, I_pow_three]
    ring
  rw [ofReal_mul]
  have h4 := mul_inv_cancel₀ hsc
  linear_combination (C * √(m / (2 * Real.pi * ħ * t)) * √(2 * Real.pi * ħ * t / m) * exp ((Real.pi / 4 : ℝ) * I) * exp (δ - γ ^ 2 / (4 * β)) / z ^ (1 / 2 : ℂ)) * h4
    + (C * exp ((Real.pi / 4 : ℝ) * I) * exp (δ - γ ^ 2 / (4 * β)) / z ^ (1 / 2 : ℂ)) * h2 + (C / z ^ (1 / 2 : ℂ)) * h3

/-- **`densityK` is `|wave|² s²`**, the density with respect to `d²k`. -/
theorem detector_density {s : ℝ} (hs : s ≠ 0) (ψ : Fin gx.n × Fin gy.n → ℂ) (q : Fin gx.n × Fin gy.n) : normSq (farWave gx gy s ψ q) * s ^ 2
    = normSq (farPhi gx gy s ψ q) := by
  rw [farWave, map_mul, normSq_add_mul_I]
  generalize s * (gx.k q.1 ^ 2 + gy.k q.2 ^ 2) / 2 - Real.pi / 2 = a
  have : (Real.cos a / s) ^ 2 + (Real.sin a / s) ^ 2 = 1 / s ^ 2 := by rw [div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq]
  rw [this]; field_simp

/-- **No part of the wave is lost at the detector**: `Σ|wave|² dx dy` with the steps `s dk_x` and `s dk_y` that `detector` gives is that of the source. -/
theorem detector_norm {s : ℝ} (hs : s ≠ 0) (ψ : Fin gx.n × Fin gy.n → ℂ) :
    sumSq (farWave gx gy s ψ) * ((s * gx.dk) * (s * gy.dk)) = sumSq ψ * (gx.dx * gy.dx) := by
  have h1 : sumSq (farWave gx gy s ψ) * s ^ 2 = sumSq (farPhi gx gy s ψ) := by rw [sumSq, sumSq, sum_mul]; exact sum_congr rfl fun q _ => detector_density hs ψ q
  have h2 := parseval2 (gx := gx) (gy := gy) (turn (chirp gx gy s) ψ)
  rw [turn_keeps] at h2
  rw [← h2, ← farPhi, ← h1]; ring

/-! ### Late times -/

variable (gx gy) in
/-- `⟨|x|⁴⟩` of the source. -/
noncomputable def fourth (ψ : Fin gx.n × Fin gy.n → ℂ) : ℝ := (∑ q, (gx.x q.1 ^ 2 + gy.x q.2 ^ 2) ^ 2 * normSq (ψ q)) * (gx.dx * gy.dx)

lemma fourth_nonneg (ψ : Fin gx.n × Fin gy.n → ℂ) : 0 ≤ fourth gx gy ψ :=
  mul_nonneg (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _)) (mul_pos gx.dx_pos gy.dx_pos).le

/-- **At late times `phi` is the momentum wave**: the whole difference of the two, `Σ|phi - φ|² d²k`, is `⟨|x|⁴⟩/4s²` at most, with `s = ħt/m`. -/
theorem detector_late (s : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) :
    sumSq (fun q => farPhi gx gy s ψ q - toK2 gx gy ψ q) * (gx.dk * gy.dk) ≤ fourth gx gy ψ / (4 * s ^ 2) := by
  have e : (fun q => farPhi gx gy s ψ q - toK2 gx gy ψ q) = toK2 gx gy fun q => turn (chirp gx gy s) ψ q - ψ q := by
    funext q; simp only [farPhi, toK2_eq, sub_mul, sum_sub_distrib, mul_sub]
  rw [e, parseval2, fourth, mul_div_right_comm, sum_div]
  refine mul_le_mul_of_nonneg_right (sum_le_sum fun q _ => ?_) (mul_pos gx.dx_pos gy.dx_pos).le
  have h1 : turn (chirp gx gy s) ψ q - ψ q = (exp ((chirp gx gy s q : ℂ) * I) - 1) * ψ q := by rw [turn]; ring
  have h2 : ‖exp ((chirp gx gy s q : ℂ) * I) - 1‖ ≤ |chirp gx gy s q| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := chirp gx gy s q)
    rwa [mul_comm I, Real.norm_eq_abs] at this
  beta_reduce
  rw [h1, map_mul, normSq_eq_norm_sq, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq ?_)) (normSq_nonneg _)
  rw [sq_abs, chirp, div_pow]; ring

/-- So at every `k` it tends to the momentum wave. -/
theorem detector_limit {m ħ : ℝ} (hm : 0 < m) (hħ : 0 < ħ) (ψ : Fin gx.n × Fin gy.n → ℂ) (q : Fin gx.n × Fin gy.n) :
    Filter.Tendsto (fun t => farPhi gx gy (ħ * t / m) ψ q) Filter.atTop (nhds (toK2 gx gy ψ q)) := by
  have hd := mul_pos gx.dk_pos gy.dk_pos
  have hc := fourth_nonneg (gx := gx) (gy := gy) ψ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun t => √(fourth gx gy ψ / (4 * (gx.dk * gy.dk))) * (m / ħ) * t⁻¹) (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with t ht
    have hs : 0 < ħ * t / m := by positivity
    have h1 := detector_late (gx := gx) (gy := gy) (ħ * t / m) ψ
    have h2 : normSq (farPhi gx gy (ħ * t / m) ψ q - toK2 gx gy ψ q) ≤ sumSq fun q => farPhi gx gy (ħ * t / m) ψ q - toK2 gx gy ψ q :=
      single_le_sum (f := fun q => normSq (farPhi gx gy (ħ * t / m) ψ q - toK2 gx gy ψ q)) (fun _ _ => normSq_nonneg _) (mem_univ q)
    have h3 := (mul_le_mul_of_nonneg_right h2 hd.le).trans h1
    rw [← le_div_iff₀ hd, normSq_eq_norm_sq] at h3
    refine (Real.le_sqrt_of_sq_le h3).trans (le_of_eq ?_)
    have : fourth gx gy ψ / (4 * (ħ * t / m) ^ 2) / (gx.dk * gy.dk) = fourth gx gy ψ / (4 * (gx.dk * gy.dk)) * ((m / ħ * t⁻¹) ^ 2) := by field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  · have := tendsto_inv_atTop_zero (𝕜 := ℝ) |>.const_mul (√(fourth gx gy ψ / (4 * (gx.dk * gy.dk))) * (m / ħ))
    rwa [mul_zero] at this

variable (gx gy) in
/-- `distance` in the lab's `frame`: half of what the two densities of the momentum differ by, in all. -/
noncomputable def distance (s : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) : ℝ :=
  ∑ q, |normSq (farPhi gx gy s ψ q) - normSq (toK2 gx gy ψ q)| * (gx.dk * gy.dk) / 2

variable (gx gy) in
/-- `score` in the lab's `frame`: `box(1 - distance, 0, 1)`. -/
noncomputable def score (s : ℝ) (ψ : Fin gx.n × Fin gy.n → ℂ) : ℝ := max 0 (min 1 (1 - distance gx gy s ψ))

/-- For a wave of norm 1 the two ends of the box are never needed, so the score is 1 less the distance. -/
theorem score_plain (s : ℝ) {ψ : Fin gx.n × Fin gy.n → ℂ} (h1 : sumSq ψ * (gx.dx * gy.dx) = 1) : score gx gy s ψ = 1 - distance gx gy s ψ := by
  have hd := mul_pos gx.dk_pos gy.dk_pos
  have h0 : 0 ≤ distance gx gy s ψ := sum_nonneg fun q _ => by positivity
  have h2 : distance gx gy s ψ ≤ 1 := by
    have p1 : sumSq (farPhi gx gy s ψ) * (gx.dk * gy.dk) = 1 := by rw [farPhi, parseval2, turn_keeps, h1]
    have p2 : sumSq (toK2 gx gy ψ) * (gx.dk * gy.dk) = 1 := by rw [parseval2, h1]
    calc distance gx gy s ψ ≤ ∑ q, (normSq (farPhi gx gy s ψ q) + normSq (toK2 gx gy ψ q)) * (gx.dk * gy.dk) / 2 := sum_le_sum fun q _ => by
          have := abs_sub_le_iff.2 ⟨(by linarith [normSq_nonneg (farPhi gx gy s ψ q), normSq_nonneg (toK2 gx gy ψ q)] :
              normSq (farPhi gx gy s ψ q) - normSq (toK2 gx gy ψ q) ≤ normSq (farPhi gx gy s ψ q) + normSq (toK2 gx gy ψ q)),
            by linarith [normSq_nonneg (farPhi gx gy s ψ q), normSq_nonneg (toK2 gx gy ψ q)]⟩
          have := mul_le_mul_of_nonneg_right this hd.le
          linarith
      _ = (sumSq (farPhi gx gy s ψ) * (gx.dk * gy.dk) + sumSq (toK2 gx gy ψ) * (gx.dk * gy.dk)) / 2 := by
          rw [← sum_div, ← sum_mul, sum_add_distrib, add_mul]; rfl
      _ = 1 := by rw [p1, p2]; norm_num
  rw [score, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- **The score of the lab tends to 1 like `1/t`**: for a wave of norm 1 it is short of 1 by `√⟨|x|⁴⟩ / 2s` at most, with `s = ħt/m`. -/
theorem score_late {s : ℝ} (hs : 0 < s) {ψ : Fin gx.n × Fin gy.n → ℂ} (h1 : sumSq ψ * (gx.dx * gy.dx) = 1) :
    1 - √(fourth gx gy ψ) / (2 * s) ≤ score gx gy s ψ ∧ score gx gy s ψ ≤ 1 := by
  have hd := mul_pos gx.dk_pos gy.dk_pos
  have h0 : 0 ≤ distance gx gy s ψ := sum_nonneg fun q _ => by positivity
  rw [score_plain s h1]
  refine ⟨sub_le_sub_left ?_ 1, by linarith⟩
  set f := farPhi gx gy s ψ with hf
  set g := toK2 gx gy ψ with hg
  set w := gx.dk * gy.dk with hw
  have p1 : sumSq f * w = 1 := by rw [hf, hw, farPhi, parseval2, turn_keeps, h1]
  have p2 : sumSq g * w = 1 := by rw [hg, hw, parseval2, h1]
  have late := detector_late (gx := gx) (gy := gy) s ψ
  have one : ∀ q, |normSq (f q) - normSq (g q)| ≤ ‖f q - g q‖ * (‖f q‖ + ‖g q‖) := fun q => by
    rw [normSq_eq_norm_sq, normSq_eq_norm_sq, sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖f q‖ + ‖g q‖), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
  have cs := Real.sum_mul_le_sqrt_mul_sqrt univ (fun q => ‖f q - g q‖) fun q => ‖f q‖ + ‖g q‖
  have b1 : √(∑ q, (‖f q‖ + ‖g q‖) ^ 2) ≤ √(4 / w) := by
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hd]
    calc (∑ q, (‖f q‖ + ‖g q‖) ^ 2) * w ≤ (∑ q, (2 * normSq (f q) + 2 * normSq (g q))) * w := by
          refine mul_le_mul_of_nonneg_right (sum_le_sum fun q _ => ?_) hd.le
          rw [normSq_eq_norm_sq, normSq_eq_norm_sq]; nlinarith [sq_nonneg (‖f q‖ - ‖g q‖)]
      _ = 2 * (sumSq f * w) + 2 * (sumSq g * w) := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, sumSq, sumSq]; ring
      _ = 4 := by rw [p1, p2]; norm_num
  have b2 : √(∑ q, ‖f q - g q‖ ^ 2) ≤ √(fourth gx gy ψ / (4 * s ^ 2) / w) := by
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hd]
    refine (le_of_eq ?_).trans late
    rw [sumSq]; exact congrArg (· * w) (sum_congr rfl fun q _ => (normSq_eq_norm_sq _).symm)
  have hF := fourth_nonneg (gx := gx) (gy := gy) ψ
  calc distance gx gy s ψ = (∑ q, |normSq (f q) - normSq (g q)|) * (w / 2) := by rw [distance, sum_mul]; exact sum_congr rfl fun q _ => by ring
    _ ≤ (√(fourth gx gy ψ / (4 * s ^ 2) / w) * √(4 / w)) * (w / 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (sum_le_sum fun q _ => one q).trans (cs.trans (mul_le_mul b2 b1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    _ = √(fourth gx gy ψ) / (2 * s) := by
        rw [← Real.sqrt_mul (by positivity), show fourth gx gy ψ / (4 * s ^ 2) / w * (4 / w) = fourth gx gy ψ * (1 / (s * w)) ^ 2 by field_simp, Real.sqrt_mul hF,
          Real.sqrt_sq (by positivity)]
        field_simp

/-- **When the lab changes over to the detector the source is sampled finely enough.** On a grid round 0, and from `s dk ≥ dx` on, the factor `e^{ix²/2s}`
turns by half a turn at most between
neighbouring points, on each axis. Before that it turns faster near the edges, and the points could not tell. -/
theorem chirp_sampled (g : Grid) (h0 : g.x₀ = -(g.L / 2)) {s : ℝ} (hs : g.dx ≤ s * g.dk) (i j : Fin g.n) (hij : (j : ℕ) = i + 1) :
    |g.x j ^ 2 / (2 * s) - g.x i ^ 2 / (2 * s)| ≤ Real.pi := by
  have hdk := g.dk_pos
  have hdx := g.dx_pos
  have hs0 : 0 < s := pos_of_mul_pos_left (hdx.trans_le hs) hdk.le
  have hn : (g.n : ℝ) * g.dx = g.L := by rw [Grid.dx]; have : (g.n : ℝ) ≠ 0 := by exact_mod_cast g.n_pos.ne'
                                         field_simp
  have hk : g.L * g.dk = 2 * Real.pi := by rw [Grid.dk]; have := g.L_pos.ne'; field_simp
  have hj : ((i : ℕ) : ℝ) + 2 ≤ g.n := by have := j.isLt; rw [hij] at this; exact_mod_cast this
  have hi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have e1 : g.x j - g.x i = g.dx := by rw [Grid.x, Grid.x, hij]; push_cast; ring
  have e2 : |g.x j + g.x i| ≤ g.L := by
    rw [Grid.x, Grid.x, hij, h0, abs_le]; push_cast
    constructor <;> nlinarith [mul_nonneg hdx.le hi, mul_le_mul_of_nonneg_left hj hdx.le]
  rw [show g.x j ^ 2 / (2 * s) - g.x i ^ 2 / (2 * s) = (g.x j + g.x i) * (g.x j - g.x i) / (2 * s) by ring, e1, abs_div, abs_mul, abs_of_pos hdx,
      abs_of_pos (by positivity : 0 < 2 * s),
    div_le_iff₀ (by positivity)]
  calc |g.x j + g.x i| * g.dx ≤ g.L * (s * g.dk) := mul_le_mul e2 hs hdx.le g.L_pos.le
    _ = Real.pi * (2 * s) := by linear_combination s * hk

/-! ### The brush for the phase -/

/-- `paint` with the tool for the phase, at one point: `z` is the wave there, `w` between 0 and 1 what the brush weighs. -/
noncomputable def painted (z : ℂ) (chosen w : ℝ) : ℂ := (‖z‖ : ℂ) * exp (((arg z + w * arg (Real.cos (chosen - arg z) + Real.sin (chosen - arg z) * I) : ℝ) : ℂ) * I)

/-- The brush for the phase leaves the size of the wave alone. -/
theorem painted_keeps (z : ℂ) (chosen w : ℝ) : ‖painted z chosen w‖ = ‖z‖ := by
  rw [painted, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm]

/-- **It goes the shorter way round**, by half a turn at most, and in its middle, where `w = 1`, it gives the chosen phase. -/
theorem painted_whole (z : ℂ) (chosen : ℝ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    |w * arg (Real.cos (chosen - arg z) + Real.sin (chosen - arg z) * I)| ≤ Real.pi ∧ painted z chosen 1 = ‖z‖ * exp (chosen * I) := by
  constructor
  · rw [abs_mul, abs_of_nonneg h0]
    calc _ ≤ 1 * Real.pi := mul_le_mul h1 (abs_arg_le_pi _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · have e : exp (((chosen - arg z : ℝ) : ℂ) * I) = Real.cos (chosen - arg z) + Real.sin (chosen - arg z) * I := by rw [exp_mul_I, ofReal_cos, ofReal_sin]
    have h := norm_mul_exp_arg_mul_I (exp (((chosen - arg z : ℝ) : ℂ) * I))
    rw [norm_exp_ofReal_mul_I, ofReal_one, one_mul] at h
    rw [painted, one_mul, ← e, ofReal_add, add_mul, exp_add, h, ← exp_add, ofReal_sub]
    refine congrArg _ (congrArg _ (by ring))

end QMKitChecks.FreeFlight
