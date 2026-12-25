/-
A Bragg pulse seen in a mirror: `half` in `demos/bragg.js`, and `flip` in `pulseOf` and `matrix` in `demos/superposed-bragg.js`.
-/
import QMKitChecks.Bragg

/-!
# A pulse in a mirror, and backwards

Two short cuts of the Bragg labs go by symmetry. One works out what a pulse does to atoms that start in the upper state from a second pulse, with all rates and phases
turned round, on atoms that start in the lower one. The other takes only half of the velocities in a cloud, because the pulse moves as many atoms at `−q` as at `q`.
Here both are proved for the pulse as the library steps it, whatever the length of its steps. The ladder of states is the same read from either end, as `_basis` makes it.

* `flipped` : **the pulse with the tones turned round, on velocities turned round, is the same pulse with the ladder read from the other end**.
* `phase_moves` : a phase of the light goes to the amplitude that climbs one step as `e^{iχ}` and to the one that goes down as `e^{−iχ}`.
* `backwards` : the steps of a pulse whose shape is even in time read the same from both ends, so its matrix is its own transpose.
* `half_right` : so for a pulse with one tone and no detuning **the share that goes from `−n` to `n` is the same at `q` and at `−q`**.
* `half_mean` : and the mean over a cloud needs half of it, with double weights but for the middle.
-/

namespace QMKitChecks.Mirrored

open NormedSpace Matrix Bragg
open Series (asMap)
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [local instance] matrixReal matrixRat matrixComplete

variable {n : ℕ}

/-- All parts of a pulse as one matrix. -/
noncomputable def whole (E : Fin n → ℝ) : List Act → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | a :: acts => whole E acts * a.exact E

/-- It is what `allExact` does to the amplitudes. -/
theorem whole_eq (E : Fin n → ℝ) (acts : List Act) (c : EuclideanSpace ℂ (Fin n)) : allExact E acts c = asMap (whole E acts) c := by
  induction acts generalizing c with
  | nil => rw [whole, asMap_one]; rfl
  | cons a acts ih => rw [whole, asMap_mul, ← ih]; rfl

theorem whole_append (E : Fin n → ℝ) (a b : List Act) : whole E (a ++ b) = whole E b * whole E a := by
  induction a with
  | nil => simp [whole]
  | cons x a ih => rw [List.cons_append, whole, ih, whole, Matrix.mul_assoc]

/-- The same part with the sum of the tones conjugated: all rates and phases turned round. -/
noncomputable def turned : Act → Act
  | .free a => .free a
  | .light g l => .light g (conj l)

theorem pull_transpose (d : ℂ) : (pull d : Matrix (Fin n) (Fin n) ℂ)ᵀ = pull (conj d) := by
  ext a b
  rw [transpose_apply, pull, pull, of_apply, of_apply, Complex.conj_conj]
  split_ifs <;> first | rfl | omega

theorem exact_transpose (E : Fin n → ℝ) (a : Act) : (a.exact E)ᵀ = (turned a).exact E := by
  cases a with
  | free a => simp only [Act.exact, turned, diagonal_transpose]
  | light g l => rw [Act.exact, turned, Act.exact, ← exp_transpose, transpose_smul, pull_transpose]

theorem whole_transpose (E : Fin n → ℝ) (acts : List Act) : (whole E acts)ᵀ = whole E (acts.reverse.map turned) := by
  induction acts with
  | nil => simp [whole]
  | cons a acts ih => rw [whole, transpose_mul, ih, exact_transpose, List.reverse_cons, List.map_append, whole_append]; simp [whole]

/-! ### The ladder from the other end -/

/-- A matrix with its rows and columns read from the other end. -/
def mirror (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := M.submatrix Fin.rev Fin.rev

theorem mirror_mul (A B : Matrix (Fin n) (Fin n) ℂ) : mirror (A * B) = mirror A * mirror B := by
  rw [mirror, mirror, mirror, ← submatrix_mul_equiv A B Fin.rev Fin.revPerm Fin.rev]; rfl

theorem mirror_exp (A : Matrix (Fin n) (Fin n) ℂ) : mirror (exp A) = exp (mirror A) := by
  let P : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix Fin.rev id
  have e (M : Matrix (Fin n) (Fin n) ℂ) : P * M * P = mirror M := by
    ext i j
    have h1 (k : Fin n) : (P * M) i k = M (Fin.rev i) k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)] <;> simp +contextual [P, Matrix.one_apply, eq_comm]
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => by rw [h1 k], Finset.sum_eq_single (Fin.rev j)]
    · rw [mirror, submatrix_apply]; show M _ _ * (1 : Matrix (Fin n) (Fin n) ℂ) (Fin.rev (Fin.rev j)) j = _; rw [Fin.rev_rev, Matrix.one_apply_eq, mul_one]
    · intro k _ hk
      have : Fin.rev k ≠ j := fun h => hk (by rw [← h, Fin.rev_rev])
      simp [P, this]
    · simp
  have h1 : P * P = 1 := by
    have := e 1
    rw [Matrix.mul_one] at this
    rw [this, mirror]; ext i j; simp [Matrix.one_apply]
  have := Matrix.exp_units_conj ⟨P, P, h1, h1⟩ A
  rw [← e, ← e]; exact this.symm

theorem exact_mirror (E : Fin n → ℝ) (a : Act) : mirror (a.exact E) = (turned a).exact (E ∘ Fin.rev) := by
  cases a with
  | free a =>
    ext i j
    simp only [mirror, Act.exact, turned, submatrix_apply, diagonal_apply, Fin.rev_inj, Function.comp]
  | light g l =>
    rw [Act.exact, mirror_exp, turned, Act.exact]
    congr 1
    ext i j
    rw [mirror, submatrix_apply, Matrix.smul_apply, Matrix.smul_apply, pull, pull, of_apply, of_apply, Complex.conj_conj]
    have := i.2; have := j.2
    simp only [Fin.val_rev]
    congr 1
    split_ifs <;> first | rfl | omega

/-- **Read from the other end, a pulse is the pulse with all rates and phases turned round, on the energies turned round.** So its amplitudes from the lower state
are the first pulse's from the upper one. -/
theorem flipped (E : Fin n → ℝ) (acts : List Act) : mirror (whole E acts) = whole (E ∘ Fin.rev) (acts.map turned) := by
  induction acts with
  | nil => ext i j; simp [mirror, whole, Matrix.one_apply]
  | cons a acts ih => rw [whole, mirror_mul, ih, exact_mirror]; rfl

/-- The energies of the ladder at the velocity `q`: the states go from `−low` up in steps of 2, with as many above 0 as below. -/
noncomputable def ladder (n : ℕ) (q : ℝ) (k : Fin n) : ℝ := ((2 * (k : ℕ) - (n - 1) : ℝ) + q) ^ 2

/-- Turned round they are those at `−q`. -/
theorem ladder_turned (n : ℕ) (q : ℝ) : ladder n q ∘ Fin.rev = ladder n (-q) := by
  funext k
  have h : ((Fin.rev k : Fin n) : ℕ) + (k + 1) = n := by rw [Fin.val_rev]; have := k.2; omega
  have h : (((Fin.rev k : Fin n) : ℕ) : ℝ) = n - (k + 1) := by
    have : ((((Fin.rev k : Fin n) : ℕ) + (k + 1) : ℕ) : ℝ) = n := by exact_mod_cast h
    push_cast at this; linarith
  rw [Function.comp, ladder, ladder, h]; ring

/-- The tones with their rates and phases turned round are the conjugate. -/
theorem tones_turned (tones : List (ℝ × ℝ × ℝ)) (t : ℝ) : tonesAt (tones.map fun o => (o.1, -o.2.1, -o.2.2)) t = conj (tonesAt tones t) := by
  rw [tonesAt, tonesAt, map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun o _ => ?_)
  simp only [Function.comp, show -o.2.1 * t + -o.2.2 = -(o.2.1 * t + o.2.2) by ring, Real.cos_neg, Real.sin_neg, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- **A phase of the light goes to the states**: with `e^{iχ}` more on the drive, the amplitude from place `b` to place `a` has `e^{iχ(a − b)}` more. The lab's tones have
`χ = −φ`, so one step up gets `e^{−iφ}` and one step down `e^{iφ}`. -/
theorem phase_moves (E : Fin n → ℝ) (χ : ℝ) (acts : List Act) :
    whole E (acts.map fun a => match a with | .free t => .free t | .light g l => .light g (l * Complex.exp (Complex.I * χ))) = wind χ * whole E acts * wind (-χ) := by
  have one (a : Act) : (match a with | .free t => Act.free t | .light g l => .light g (l * Complex.exp (Complex.I * χ))).exact E = wind χ * a.exact E * wind (-χ) := by
    cases a with
    | free t =>
      simp only [Act.exact]
      rw [wind, diagonal_mul_diagonal, wind, diagonal_mul_diagonal]
      congr 1; funext k
      have : Complex.exp (Complex.I * χ * (k : ℕ)) * Complex.exp (Complex.I * ((-χ : ℝ) : ℂ) * (k : ℕ)) = 1 := by
        rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
      linear_combination -Complex.exp (-(Complex.I * (t * E k))) * this
    | light g l =>
      simp only [Act.exact]
      have h := Matrix.exp_units_conj ⟨wind χ, wind (-χ), (wind_back _).1, (wind_back _).2⟩ ((-(Complex.I * g)) • (pull l : Matrix (Fin n) (Fin n) ℂ))
      refine Eq.trans ?_ h
      congr 1
      show _ = wind χ * _ * wind (-χ)
      have p (χ' r : ℝ) := wind_pull (n := n) r χ'
      have hl : wind χ * pull l * wind (-χ) = (pull (l * Complex.exp (Complex.I * χ)) : Matrix (Fin n) (Fin n) ℂ) := by
        have h0 : (‖l‖ : ℂ) * Complex.exp (Complex.I * l.arg) = l := by rw [mul_comm Complex.I]; exact Complex.norm_mul_exp_arg_mul_I l
        have w1 : wind χ * wind l.arg = (wind (χ + l.arg) : Matrix (Fin n) (Fin n) ℂ) := by
          rw [wind, wind, wind, diagonal_mul_diagonal]; congr 1; funext k; rw [← Complex.exp_add]; congr 1; push_cast; ring
        have w2 : wind (-l.arg) * wind (-χ) = (wind (-(χ + l.arg)) : Matrix (Fin n) (Fin n) ℂ) := by
          rw [wind, wind, wind, diagonal_mul_diagonal]; congr 1; funext k; rw [← Complex.exp_add]; congr 1; push_cast; ring
        calc _ = wind χ * (wind l.arg * ((‖l‖ : ℂ) • pull 1) * wind (-l.arg)) * wind (-χ) := by rw [p, h0]
          _ = wind (χ + l.arg) * ((‖l‖ : ℂ) • pull 1) * wind (-(χ + l.arg)) := by rw [← w1, ← w2]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [p]; congr 1; rw [Complex.ofReal_add, mul_add, Complex.exp_add]; linear_combination Complex.exp (Complex.I * χ) * h0
      rw [Matrix.mul_smul, Matrix.smul_mul, hl]
  induction acts with
  | nil => simp [whole, (wind_back χ).1]
  | cons a acts ih =>
    rw [List.map_cons, whole, ih, one, whole]
    calc _ = wind χ * whole E acts * (wind (-χ) * wind χ) * a.exact E * wind (-χ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [(wind_back χ).2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-! ### The pulse backwards -/

/-- One step read from its end is the step at the other side of 0. -/
theorem step_backwards (rabi dt : ℝ) {rise : ℝ → ℝ} (hr : ∀ t, rise (-t) = rise t) (t : ℝ) :
    (between rabi dt rise (fun _ => 1) t free light).reverse = between rabi dt rise (fun _ => 1) (-(t + dt)) free light := by
  have h {x y : ℝ} (e : x = -y) : rise x = rise y := by rw [e, hr]
  simp only [free, light, between, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.cons.injEq, Act.light.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> congr 3 <;> exact h (by ring)

/-- **The parts of a whole pulse with one tone and an even shape read the same from both ends.** -/
theorem backwards (rabi most T : ℝ) {rise : ℝ → ℝ} (hr : ∀ t, rise (-t) = rise t) :
    (carry rabi most (-T) T rise fun _ => 1).reverse = carry rabi most (-T) T rise fun _ => 1 := by
  rw [carry]
  set K := steps most (-T) T
  have hK : (K : ℝ) ≠ 0 := by have : 1 ≤ K := le_max_right _ _; positivity
  rw [List.reverse_flatMap, List.range_eq_range', List.reverse_range', List.flatMap_map, List.range_eq_range']
  refine List.flatMap_congr fun k hk => ?_
  have hk : k < K := by simpa using hk
  rw [Function.comp, step_backwards _ _ hr]
  congr 1
  have : ((0 + K - 1 - k : ℕ) : ℝ) = K - 1 - k := by
    rw [show 0 + K - 1 - k = K - (1 + k) by omega, Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]; field_simp; ring

/-- **As many atoms go from `−n` to `n` at `q` as at `−q`**, for a pulse with one tone, no detuning and a shape that is even in time. `b` is the place of the start on the
ladder, and `rev b` is as far from the middle on the other side. -/
theorem half_right (rabi most T q : ℝ) {rise : ℝ → ℝ} (hr : ∀ t, rise (-t) = rise t) (b : Fin n) :
    ‖whole (ladder n (-q)) (carry rabi most (-T) T rise fun _ => 1) (Fin.rev b) b‖ ^ 2 =
      ‖whole (ladder n q) (carry rabi most (-T) T rise fun _ => 1) (Fin.rev b) b‖ ^ 2 := by
  set acts := carry rabi most (-T) T rise fun _ => 1 with ha
  have plain : acts.map turned = acts := by
    have : ∀ a ∈ acts, turned a = a := by
      intro a h
      obtain ⟨k, -, h⟩ := List.mem_flatMap.1 h
      revert h
      simp only [free, light, between, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h | h | h | h | h | h | h | h | h) <;> subst h <;> simp [turned]
    exact (List.map_congr_left this).trans (List.map_id _)
  have h1 : mirror (whole (ladder n q) acts) = whole (ladder n (-q)) acts := by rw [flipped, plain, ladder_turned]
  have h2 : (whole (ladder n q) acts)ᵀ = whole (ladder n q) acts := by rw [whole_transpose, backwards _ _ _ hr, plain]
  rw [← h1, mirror, submatrix_apply, Fin.rev_rev, ← h2, transpose_apply, h2]

/-- **The mean over half of a cloud**, with double weights but for the middle: `half`. The velocities `q` go from `0` to `2h` and are even about the middle one. -/
theorem half_mean (h : ℕ) (q w : ℕ → ℝ) (f : ℝ → ℝ) (hq : ∀ i ≤ h, q (2 * h - i) = -q i) (hw : ∀ i ≤ h, w (2 * h - i) = w i) (hf : ∀ x, f (-x) = f x) :
    ∑ i ∈ Finset.range (2 * h + 1), w i * f (q i) = ∑ i ∈ Finset.range (h + 1), (if 2 * i + 1 = 2 * h + 1 then w i else 2 * w i) * f (q i) := by
  rw [show 2 * h + 1 = h + 1 + h by ring, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ (n := h),
    ← Finset.sum_range_reflect (fun i => w (h + 1 + i) * f (q (h + 1 + i))) h]
  have e1 : ∑ i ∈ Finset.range h, (if 2 * i + 1 = h + 1 + h then w i else 2 * w i) * f (q i) = ∑ i ∈ Finset.range h, 2 * (w i * f (q i)) :=
    Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (by have := Finset.mem_range.1 hi; omega)]; ring
  have e2 : ∑ i ∈ Finset.range h, w (h + 1 + (h - 1 - i)) * f (q (h + 1 + (h - 1 - i))) = ∑ i ∈ Finset.range h, w i * f (q i) :=
    Finset.sum_congr rfl fun i hi => by
      have := Finset.mem_range.1 hi
      rw [show h + 1 + (h - 1 - i) = 2 * h - i by omega, hw i (by omega), hq i (by omega), hf]
  rw [e1, e2, ite_eq_left (by ring), ← Finset.mul_sum]; ring

end QMKitChecks.Mirrored
