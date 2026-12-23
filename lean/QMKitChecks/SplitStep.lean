/-
The split-step loops of QMKit's `evolve1d` and `evolve2d`: norm, reversibility, the merged loop and
the absorbed probability.
-/
import QMKitChecks.Grid

/-!
# What the split-step loops conserve

States are functions `ι → ℂ` on the grid points. A step multiplies by `e^{-iV dt/2ħ}`, applies a
kinetic map `K`, multiplies by `e^{-iV dt/2ħ}` again and, with an absorbing edge, by a real mask.

* `step_keeps` : without a mask the step conserves `Σ|ψ|²` for every real `V` and every `dt`, for
  the 1D kernel (`turnBins_keeps`), the 2D kernel (`kinetic2D_keeps`) and the 2D kernel with a vector
  potential (`kineticA_keeps`).
* `step_back` : stepping by `dt` and then by `-dt` returns the state.
* `merged_eq` : the loop that merges the closing half step with the next opening one, mask and all,
  gives the same state as the plain steps. `merged_gauge` : changing gauge once at each end
  is the same as changing it at every step.
* `no_step_resonance` : the largest `dt` for which the step cannot couple two momenta by accident.
* `books_close` : after any number of steps, what is left plus what `absorbed` holds is what there
  was at the start.
-/

namespace QMKitChecks

open Complex Finset

variable {ι : Type*}

/-- Multiply by `e^{iθ}`, point by point. -/
noncomputable def turn (θ : ι → ℝ) (ψ : ι → ℂ) : ι → ℂ := fun q => exp (θ q * I) * ψ q

/-- Multiply by a real function, point by point. -/
def scale (w : ι → ℝ) (ψ : ι → ℂ) : ι → ℂ := fun q => (w q : ℂ) * ψ q

/-- One step: half the potential, the kinetic map, half the potential. `h = -V dt/2ħ`. -/
noncomputable def step (h : ι → ℝ) (K : (ι → ℂ) → ι → ℂ) (ψ : ι → ℂ) : ι → ℂ :=
  turn h (K (turn h ψ))

lemma turn_turn (θ η : ι → ℝ) (ψ : ι → ℂ) : turn θ (turn η ψ) = turn (θ + η) ψ := by
  funext q
  simp only [turn, Pi.add_apply]
  rw [← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

@[simp] lemma turn_zero (ψ : ι → ℂ) : turn 0 ψ = ψ := by
  funext q; simp [turn]

lemma turn_neg_turn (θ : ι → ℝ) (ψ : ι → ℂ) : turn (-θ) (turn θ ψ) = ψ := by
  rw [turn_turn, neg_add_cancel, turn_zero]

lemma turn_scale (θ w : ι → ℝ) (ψ : ι → ℂ) : turn θ (scale w ψ) = scale w (turn θ ψ) := by
  funext q; simp only [turn, scale]; ring

lemma normSq_turn (θ : ι → ℝ) (ψ : ι → ℂ) (q : ι) : normSq (turn θ ψ q) = normSq (ψ q) := by
  rw [turn, map_mul, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
  ring

/-! ## Norm -/

/-- A map that conserves `Σ|ψ|²`. -/
def Keeps [Fintype ι] (K : (ι → ℂ) → ι → ℂ) : Prop := ∀ ψ, sumSq (K ψ) = sumSq ψ

lemma turn_keeps [Fintype ι] (θ : ι → ℝ) : Keeps (turn θ) := fun ψ => by
  simp only [sumSq, normSq_turn]

/-- **The step conserves the norm** if the kinetic map does, whatever the potential and the time
step. -/
theorem step_keeps [Fintype ι] (h : ι → ℝ) {K : (ι → ℂ) → ι → ℂ} (hK : Keeps K) :
    Keeps (step h K) := fun ψ => by
  rw [step, turn_keeps, hK, turn_keeps]

/-- The 1D kinetic map conserves the norm. -/
theorem turnBins_keeps {n : ℕ} (θ : Fin n → ℝ) : Keeps (turnBins θ) := by
  intro ψ
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [sumSq]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have h1 : n * sumSq (turnBins θ ψ) = n * sumSq ψ := by
    rw [turnBins, sumSq_idft, ← sumSq_dft]
    exact turn_keeps θ (dft ψ)
  exact mul_left_cancel₀ hn h1

/-! ## Two dimensions -/

section TwoD

variable {a b : ℕ}

/-- `dft` along the first axis, and its inverse. -/
noncomputable def fwdX (ψ : Fin a × Fin b → ℂ) : Fin a × Fin b → ℂ :=
  fun q => dft (fun i => ψ (i, q.2)) q.1
noncomputable def invX (ψ : Fin a × Fin b → ℂ) : Fin a × Fin b → ℂ :=
  fun q => idft (fun i => ψ (i, q.2)) q.1
/-- `dft` along the second axis, and its inverse. -/
noncomputable def fwdY (ψ : Fin a × Fin b → ℂ) : Fin a × Fin b → ℂ :=
  fun q => dft (fun j => ψ (q.1, j)) q.2
noncomputable def invY (ψ : Fin a × Fin b → ℂ) : Fin a × Fin b → ℂ :=
  fun q => idft (fun j => ψ (q.1, j)) q.2

lemma invX_fwdX (ψ : Fin a × Fin b → ℂ) : invX (fwdX ψ) = ψ := by
  funext q; exact congrFun (idft_dft fun i => ψ (i, q.2)) q.1
lemma fwdX_invX (ψ : Fin a × Fin b → ℂ) : fwdX (invX ψ) = ψ := by
  funext q; exact congrFun (dft_idft fun i => ψ (i, q.2)) q.1
lemma invY_fwdY (ψ : Fin a × Fin b → ℂ) : invY (fwdY ψ) = ψ := by
  funext q; exact congrFun (idft_dft fun j => ψ (q.1, j)) q.2
lemma fwdY_invY (ψ : Fin a × Fin b → ℂ) : fwdY (invY ψ) = ψ := by
  funext q; exact congrFun (dft_idft fun j => ψ (q.1, j)) q.2

lemma sumSq_fwdX (ψ : Fin a × Fin b → ℂ) : sumSq (fwdX ψ) = a * sumSq ψ := by
  simp only [sumSq, Fintype.sum_prod_type_right, fwdX, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  exact sumSq_dft fun i => ψ (i, j)

lemma sumSq_fwdY (ψ : Fin a × Fin b → ℂ) : sumSq (fwdY ψ) = b * sumSq ψ := by
  simp only [sumSq, Fintype.sum_prod_type, fwdY, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]
  exact sumSq_dft fun j => ψ (i, j)

/-- The 2D kinetic map in the order of the code: forward along both axes, one multiplication by the
product of the two axes' phases, back along both. -/
noncomputable def kinetic2D (θ : Fin a → ℝ) (η : Fin b → ℝ) (ψ : Fin a × Fin b → ℂ) :
    Fin a × Fin b → ℂ :=
  invX (invY (turn (fun q => θ q.1 + η q.2) (fwdY (fwdX ψ))))

theorem kinetic2D_keeps (θ : Fin a → ℝ) (η : Fin b → ℝ) : Keeps (kinetic2D θ η) := by
  intro ψ
  rcases Nat.eq_zero_or_pos a with h | ha
  · subst h; simp [sumSq]
  rcases Nat.eq_zero_or_pos b with h | hb
  · subst h; simp [sumSq]
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h : (b : ℝ) * (a * sumSq (kinetic2D θ η ψ)) = b * (a * sumSq ψ) := by
    rw [kinetic2D, ← sumSq_fwdX, fwdX_invX, ← sumSq_fwdY, fwdY_invY, turn_keeps, sumSq_fwdY,
      sumSq_fwdX]
  exact mul_left_cancel₀ ha' (mul_left_cancel₀ hb' h)

theorem kinetic2D_neg (θ : Fin a → ℝ) (η : Fin b → ℝ) (ψ : Fin a × Fin b → ℂ) :
    kinetic2D (-θ) (-η) (kinetic2D θ η ψ) = ψ := by
  have : (fun q : Fin a × Fin b => (-θ) q.1 + (-η) q.2) = -(fun q => θ q.1 + η q.2) := by
    funext q; simp only [Pi.neg_apply]; ring
  rw [kinetic2D, this, kinetic2D, fwdX_invX, fwdY_invY, turn_neg_turn, invY_fwdY, invX_fwdX]

/-- The kinetic map of one axis with its own angles on every line: the vector potential shifts the
momentum by its mean over the line. -/
noncomputable def linesX (θ : Fin a × Fin b → ℝ) (ψ : Fin a × Fin b → ℂ) : Fin a × Fin b → ℂ :=
  invX (turn θ (fwdX ψ))
noncomputable def linesY (η : Fin a × Fin b → ℝ) (ψ : Fin a × Fin b → ℂ) : Fin a × Fin b → ℂ :=
  invY (turn η (fwdY ψ))

lemma linesX_keeps (θ : Fin a × Fin b → ℝ) : Keeps (linesX θ) := by
  intro ψ
  rcases Nat.eq_zero_or_pos a with h | ha
  · subst h; simp [sumSq]
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  refine mul_left_cancel₀ ha' ?_
  rw [linesX, ← sumSq_fwdX, fwdX_invX, turn_keeps, sumSq_fwdX]

lemma linesY_keeps (η : Fin a × Fin b → ℝ) : Keeps (linesY η) := by
  intro ψ
  rcases Nat.eq_zero_or_pos b with h | hb
  · subst h; simp [sumSq]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  refine mul_left_cancel₀ hb' ?_
  rw [linesY, ← sumSq_fwdY, fwdY_invY, turn_keeps, sumSq_fwdY]

/-- The kinetic map with a vector potential, in the gauge that takes `A_x` away: `x/2`, over to the
gauge that takes `A_y` away, `y`, back, `x/2`. `Λx` and `Λy` are the two gauge angles. -/
noncomputable def kineticA (Λx Λy θ η : Fin a × Fin b → ℝ) (ψ : Fin a × Fin b → ℂ) :
    Fin a × Fin b → ℂ :=
  linesX θ (turn (-(Λx - Λy)) (linesY η (turn (Λx - Λy) (linesX θ ψ))))

theorem kineticA_keeps (Λx Λy θ η : Fin a × Fin b → ℝ) : Keeps (kineticA Λx Λy θ η) := by
  intro ψ
  rw [kineticA, linesX_keeps, turn_keeps, linesY_keeps, turn_keeps, linesX_keeps]

/-- It is `x/2`, `y`, `x/2`, each axis in its own gauge, once the outer gauge is put back. -/
theorem kineticA_eq (Λx Λy θ η : Fin a × Fin b → ℝ) (ψ : Fin a × Fin b → ℂ) :
    turn Λx (kineticA Λx Λy θ η (turn (-Λx) ψ))
      = turn Λx (linesX θ (turn (-Λx) (turn Λy (linesY η (turn (-Λy)
          (turn Λx (linesX θ (turn (-Λx) ψ)))))))) := by
  simp only [kineticA, turn_turn]
  congr 5
  · abel
  · abel

lemma linesX_neg (θ : Fin a × Fin b → ℝ) (ψ : Fin a × Fin b → ℂ) :
    linesX (-θ) (linesX θ ψ) = ψ := by
  rw [linesX, linesX, fwdX_invX, turn_neg_turn, invX_fwdX]

lemma linesY_neg (η : Fin a × Fin b → ℝ) (ψ : Fin a × Fin b → ℂ) :
    linesY (-η) (linesY η ψ) = ψ := by
  rw [linesY, linesY, fwdY_invY, turn_neg_turn, invY_fwdY]

/-- With `dt` negated, which negates the bin angles and leaves the gauge alone, it undoes itself. -/
theorem kineticA_neg (Λx Λy θ η : Fin a × Fin b → ℝ) (ψ : Fin a × Fin b → ℂ) :
    kineticA Λx Λy (-θ) (-η) (kineticA Λx Λy θ η ψ) = ψ := by
  have h : ∀ (Λ : Fin a × Fin b → ℝ) (φ : Fin a × Fin b → ℂ), turn Λ (turn (-Λ) φ) = φ := by
    intro Λ φ
    rw [turn_turn, add_neg_cancel, turn_zero]
  rw [kineticA, kineticA, linesX_neg, h, linesY_neg, turn_neg_turn, linesX_neg]

end TwoD

/-- Putting a gauge on and taking it off again does not touch the norm. -/
theorem gauge_keeps [Fintype ι] (Λ : ι → ℝ) {K : (ι → ℂ) → ι → ℂ} (hK : Keeps K) :
    Keeps fun ψ => turn Λ (K (turn (-Λ) ψ)) := fun ψ => by
  rw [turn_keeps, hK, turn_keeps]

/-! ## Resonances of the step -/

/-- **No resonance.** The step repeats a phase every `2π`, so it can hand a wave energy in lumps of
`2πħ/dt`. If `dt` times the largest kinetic energy *of both axes together* stays below `2πħ`, no two
momenta of the grid are that far apart. `E` and `E'` are the kinetic energies along the axes. -/
theorem no_step_resonance {a b : ℕ} {E : Fin a → ℝ} {E' : Fin b → ℝ} {X Y ħ dt : ℝ} (hħ : 0 < ħ)
    (hdt : 0 < dt) (h0 : ∀ i, 0 ≤ E i) (h0' : ∀ j, 0 ≤ E' j) (hX : ∀ i, E i ≤ X)
    (hY : ∀ j, E' j ≤ Y) (h : dt * (X + Y) / ħ < 2 * Real.pi) (p q : Fin a × Fin b) :
    dt * |(E p.1 + E' p.2) - (E q.1 + E' q.2)| / ħ < 2 * Real.pi := by
  refine lt_of_le_of_lt ?_ h
  gcongr
  rw [abs_le]
  constructor <;> linarith [h0 p.1, h0 q.1, h0' p.2, h0' q.2, hX p.1, hX q.1, hY p.2, hY q.2]

/-! ## Back in time -/

/-- **Reversibility.** A step with the angles negated, which is a step by `-dt`, undoes the step. -/
theorem step_back (h : ι → ℝ) {K K' : (ι → ℂ) → ι → ℂ} (hK : ∀ ψ, K' (K ψ) = ψ) (ψ : ι → ℂ) :
    step (-h) K' (step h K ψ) = ψ := by
  rw [step, step, turn_neg_turn, hK, turn_neg_turn]

theorem turnBins_neg {n : ℕ} (θ : Fin n → ℝ) (ψ : Fin n → ℂ) :
    turnBins (-θ) (turnBins θ ψ) = ψ := by
  have : turnBins (-θ) (turnBins θ ψ) = idft (turn (-θ) (dft (idft (turn θ (dft ψ))))) := rfl
  rw [this, dft_idft, turn_neg_turn, idft_dft]

/-! ## The merged loop -/

/-- A step with an absorbing mask. -/
noncomputable def maskedStep (w h : ι → ℝ) (K : (ι → ℂ) → ι → ℂ) (ψ : ι → ℂ) : ι → ℂ :=
  scale w (step h K ψ)

/-- `N + 1` steps as `evolve2d` runs them: one opening half step; `N` times the kinetic map and then
mask and both half steps in one; the kinetic map, mask and closing half step. -/
noncomputable def merged (w h : ι → ℝ) (K : (ι → ℂ) → ι → ℂ) (N : ℕ) (ψ : ι → ℂ) : ι → ℂ :=
  scale w (turn h (K ((fun χ => scale w (turn (h + h) (K χ)))^[N] (turn h ψ))))

lemma merged_inner (w h : ι → ℝ) (K : (ι → ℂ) → ι → ℂ) (N : ℕ) (ψ : ι → ℂ) :
    (fun χ => scale w (turn (h + h) (K χ)))^[N] (turn h ψ) = turn h ((maskedStep w h K)^[N] ψ) := by
  have hs : Function.Semiconj (turn h) (maskedStep w h K)
      (fun χ => scale w (turn (h + h) (K χ))) := by
    intro φ
    simp only [maskedStep, step, turn_scale, turn_turn]
  exact ((hs.iterate_right N).eq ψ).symm

/-- **Merging the half steps changes nothing.** -/
theorem merged_eq (w h : ι → ℝ) (K : (ι → ℂ) → ι → ℂ) (N : ℕ) (ψ : ι → ℂ) :
    merged w h K N ψ = (maskedStep w h K)^[N + 1] ψ := by
  rw [merged, merged_inner, Function.iterate_succ_apply']
  rfl

/-- **Changing gauge once at each end** is the same as doing it inside every step. -/
theorem merged_gauge (w h Λ : ι → ℝ) (K : (ι → ℂ) → ι → ℂ) (N : ℕ) (ψ : ι → ℂ) :
    turn Λ (merged w h K N (turn (-Λ) ψ))
      = (maskedStep w h fun χ => turn Λ (K (turn (-Λ) χ)))^[N + 1] ψ := by
  rw [merged_eq]
  have hs : Function.Semiconj (turn Λ) (maskedStep w h K)
      (maskedStep w h fun χ => turn Λ (K (turn (-Λ) χ))) := by
    intro φ
    have : turn (-Λ) (turn h (turn Λ φ)) = turn h φ := by
      rw [turn_turn, turn_turn]; congr 1; abel
    simp only [maskedStep, step, turn_scale, this]
    rw [turn_turn, turn_turn, add_comm]
  have := (hs.iterate_right (N + 1)).eq (turn (-Λ) ψ)
  rw [this]
  congr 1
  rw [turn_turn, add_neg_cancel, turn_zero]

/-! ## The absorbed probability -/

/-- State and `absorbed` array after one masked step. -/
noncomputable def bookStep (w h : ι → ℝ) (K : (ι → ℂ) → ι → ℂ) (s : (ι → ℂ) × (ι → ℝ)) :
    (ι → ℂ) × (ι → ℝ) :=
  (maskedStep w h K s.1, fun q => s.2 q + (1 - w q ^ 2) * normSq (step h K s.1 q))

/-- The density the merged loop adds to `absorbed`, taken straight after the kinetic map, is the
density at the end of the step. -/
theorem absorbed_density (h : ι → ℝ) (K : (ι → ℂ) → ι → ℂ) (φ : ι → ℂ) (q : ι) :
    normSq (K (turn h φ) q) = normSq (step h K φ q) := by
  rw [step, normSq_turn]

/-- **The books close**: what is left plus what was absorbed never changes, for any real mask. -/
theorem books_close [Fintype ι] (w h : ι → ℝ) {K : (ι → ℂ) → ι → ℂ} (hK : Keeps K) (N : ℕ)
    (s : (ι → ℂ) × (ι → ℝ)) :
    sumSq ((bookStep w h K)^[N] s).1 + ∑ q, ((bookStep w h K)^[N] s).2 q
      = sumSq s.1 + ∑ q, s.2 q := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ← ih]
    set t := (bookStep w h K)^[N] s
    have h1 : sumSq (bookStep w h K t).1 = ∑ q, w q ^ 2 * normSq (step h K t.1 q) := by
      simp only [bookStep, maskedStep, sumSq, scale, map_mul, normSq_ofReal]
      exact Finset.sum_congr rfl fun q _ => by ring
    have h2 : ∑ q, normSq (step h K t.1 q) = sumSq t.1 := step_keeps h hK t.1
    rw [h1, ← h2]
    simp only [bookStep, Finset.sum_add_distrib]
    rw [add_left_comm, ← Finset.sum_add_distrib, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by ring

end QMKitChecks
