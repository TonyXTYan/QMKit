/-
The chain of magnets in `demos/stern-gerlach.js`: `chances`, and the way of one atom in `Beam`.
-/
import QMKitChecks.SpinTurn
import Mathlib.Tactic.Linarith

/-!
# Atoms through a chain of magnets

The lab keeps a short list of chances and the angle of the last magnet that left a mark. Here the atoms have a density matrix, which starts with all states alike,
and each magnet projects it on the beams along its own axis: on the upper beam if that alone is kept, on all of them if somebody looks, and not at all if they
come together again unseen. The matrices are real, because all magnets turn about the beam.

* `flips` : a turn the other way makes the same chances, so it does not matter that the lab turns from the old magnet to the new.
* `chain_right` : **the share that gets through, times the chance of a spot, is what the density matrix gives for that spot**, for every spin and every chain.
* `through_right` : the share that gets through is the trace that is left.
* `rejoined` : a magnet whose beams come together unseen could as well not be there.
* `fly_right` : the lab's single atoms, which take one beam after the other by lot, get to each spot with the same chance.
-/

namespace QMKitChecks.SternGerlach

open Matrix Finset QMKitChecks.Spin

variable {n : ℕ}

theorem grown_flips (c s : ℝ) (n a b : ℕ) : grown c (-s) n a b = (-1) ^ (a + b) * grown c s n a b := by
  induction n generalizing a b with
  | zero => simp only [grown]; split_ifs with h <;> simp [h]
  | succ n ih =>
    simp only [grown, grow, ih]
    cases a with
    | zero => cases b with
      | zero => simp
      | succ b => simp only [Nat.zero_add, Nat.add_sub_cancel, pow_succ, Nat.cast_zero, Real.sqrt_zero]; split_ifs <;> ring
    | succ a => cases b with
      | zero => simp only [Nat.add_zero, Nat.add_sub_cancel, pow_succ, Nat.cast_zero, Real.sqrt_zero]; split_ifs <;> ring
      | succ b => simp only [Nat.add_sub_cancel, show a + 1 + (b + 1) = a + b + 1 + 1 by ring, show a + (b + 1) = a + b + 1 by ring,
          show a + 1 + b = a + b + 1 by ring, pow_succ]; split_ifs <;> ring

/-- A turn the other way changes signs only. -/
theorem flips (n : ℕ) (θ : ℝ) (a b : Fin (n + 1)) : turn n (-θ) a b ^ 2 = turn n θ a b ^ 2 := by
  simp only [turn, of_apply]
  rw [neg_div, Real.cos_neg, Real.sin_neg, grown_flips, mul_pow, ← pow_mul, mul_comm, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one]

/-! ### What the lab does -/

/-- What becomes of the beams behind a magnet. -/
inductive After | keep | rejoin | look

/-- The chances of the beams of the last magnet that left a mark and its angle, or `none` for atoms fresh from the oven; and the share that got through. -/
structure Atoms (n : ℕ) where
  state : Option ((Fin (n + 1) → ℝ) × ℝ)
  through : ℝ

/-- `spread(angle)`: how the atoms divide at a magnet. -/
noncomputable def spread (state : Option ((Fin (n + 1) → ℝ) × ℝ)) (angle : ℝ) (m : Fin (n + 1)) : ℝ :=
  match state with
  | none => 1 / (n + 1)
  | some (p, last) => ∑ k, p k * turn n (angle - last) m k ^ 2

/-- One turn of the loop in `chances`. -/
noncomputable def pass (a : Atoms n) (magnet : ℝ × After) : Atoms n :=
  match magnet.2 with
  | .rejoin => a
  | .look => ⟨some (spread a.state magnet.1, magnet.1), a.through⟩
  | .keep => ⟨some (fun m => if m = 0 then 1 else 0, magnet.1), a.through * spread a.state magnet.1 0⟩

/-- All of `chances` before the last magnet. -/
noncomputable def chain (magnets : List (ℝ × After)) : Atoms n := magnets.foldl pass ⟨none, 1⟩

/-! ### What the atoms do -/

/-- The projector on beam `m` of a magnet at an angle. -/
noncomputable def beam (angle : ℝ) (m : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := turn n angle * single m m 1 * (turn n angle)ᵀ

/-- What a magnet leaves of the density matrix. -/
noncomputable def filter (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (magnet : ℝ × After) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  match magnet.2 with
  | .rejoin => ρ
  | .look => ∑ m, beam magnet.1 m * ρ * beam magnet.1 m
  | .keep => beam magnet.1 0 * ρ * beam magnet.1 0

/-- The atoms of the oven after some magnets. Its trace is the share that got through. -/
noncomputable def left (magnets : List (ℝ × After)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := magnets.foldl filter ((1 / (n + 1 : ℝ)) • 1)

/-- The beams' chances on the diagonal, along a magnet's axis. -/
noncomputable def stands (p : Fin (n + 1) → ℝ) (angle : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := turn n angle * diagonal p * (turn n angle)ᵀ

/-- The density matrix that the lab's numbers stand for. -/
noncomputable def density (a : Atoms n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  match a.state with
  | none => (a.through / (n + 1)) • 1
  | some (p, last) => a.through • stands p last

theorem conj_diagonal (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (p : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    (Q * diagonal p * Qᵀ) m m = ∑ k, p k * Q m k ^ 2 := by
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [mul_diagonal, transpose_apply]; ring

/-- The chance of a beam, read off the density matrix along the magnet's axis. -/
theorem read_off (a : Atoms n) (angle : ℝ) (m : Fin (n + 1)) :
    ((turn n angle)ᵀ * density a * turn n angle) m m = a.through * spread a.state angle m := by
  obtain ⟨state, through⟩ := a
  cases state with
  | none => simp [density, spread, (turn_orthogonal n angle).1]; ring
  | some q =>
    obtain ⟨p, last⟩ := q
    have e : (turn n angle)ᵀ * (through • stands p last) * turn n angle = through • (turn n (last - angle) * diagonal p * (turn n (last - angle))ᵀ) := by
      rw [show last - angle = -angle + last by ring, turn_add, ← turn_transpose, transpose_mul, transpose_transpose, stands]
      simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc]
    rw [density, e, Matrix.smul_apply, conj_diagonal, smul_eq_mul, spread]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    rw [← flips, neg_sub]

theorem beam_filter (ρ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (angle : ℝ) (m : Fin (n + 1)) :
    beam angle m * ρ * beam angle m = turn n angle * single m m (((turn n angle)ᵀ * ρ * turn n angle) m m) * (turn n angle)ᵀ := by
  have e : single m m (1 : ℝ) * ((turn n angle)ᵀ * ρ * turn n angle) * single m m 1 = single m m (((turn n angle)ᵀ * ρ * turn n angle) m m) := by
    ext i j
    by_cases hi : m = i <;> by_cases hj : m = j <;> simp [hi, hj, single_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_ite_eq, ite_and]
  rw [← e, beam]
  simp only [Matrix.mul_assoc]

/-- One magnet on the lab's numbers and on the density matrix. -/
theorem density_pass (a : Atoms n) (magnet : ℝ × After) : density (pass a magnet) = filter (density a) magnet := by
  obtain ⟨angle, after⟩ := magnet
  cases after with
  | rejoin => rfl
  | keep =>
    rw [filter, beam_filter, read_off]
    simp only [pass, density, stands]
    rw [← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j
    simp only [Matrix.smul_apply, diagonal_apply, single_apply, smul_eq_mul]
    by_cases hi : i = 0 <;> by_cases hj : i = j <;> simp_all [eq_comm]
  | look =>
    simp only [filter, beam_filter, read_off]
    simp only [pass, density, stands]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext i j
    rw [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply]
    simp only [single_apply, smul_eq_mul]
    by_cases hj : i = j
    · subst hj; simp
    · rw [sum_eq_zero fun m _ => by rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hj (h1 ▸ h2)]; simp [hj]

theorem density_chain (magnets : List (ℝ × After)) : density (chain magnets : Atoms n) = left magnets := by
  have key (a : Atoms n) (ρ) (h : density a = ρ) : density (magnets.foldl pass a) = magnets.foldl filter ρ := by
    induction magnets generalizing a ρ with
    | nil => exact h
    | cons m l ih => exact ih _ _ (by rw [density_pass, h])
  exact key _ _ rfl

/-- **The share that gets through times the chance of a spot is what the density matrix gives for the spot**, whatever the spin, the angles and what is done with
the beams in between. -/
theorem chain_right (magnets : List (ℝ × After)) (angle : ℝ) (m : Fin (n + 1)) :
    (chain magnets : Atoms n).through * spread (chain magnets : Atoms n).state angle m = ((turn n angle)ᵀ * (left magnets : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * turn n angle) m m := by
  rw [← density_chain, read_off]

/-- The chances of the beams at a magnet add up to 1 if those before it did. -/
theorem spread_sum (state : Option ((Fin (n + 1) → ℝ) × ℝ)) (h : ∀ q ∈ state, ∑ k, q.1 k = 1) (angle : ℝ) : ∑ m, spread state angle m = 1 := by
  cases state with
  | none => simp [spread]; field_simp
  | some q =>
    simp only [spread]
    rw [sum_comm]
    simp only [← mul_sum, chances, mul_one]
    exact h q rfl

theorem chain_whole (magnets : List (ℝ × After)) : ∀ q ∈ (chain magnets : Atoms n).state, ∑ k, q.1 k = 1 := by
  have key (a : Atoms n) (h : ∀ q ∈ a.state, ∑ k, q.1 k = 1) : ∀ q ∈ (magnets.foldl pass a).state, ∑ k, q.1 k = 1 := by
    induction magnets generalizing a with
    | nil => exact h
    | cons m l ih =>
      refine ih _ ?_
      obtain ⟨angle, after⟩ := m
      cases after with
      | rejoin => exact h
      | keep => intro q hq; obtain rfl := Option.mem_some_iff.mp hq; simp
      | look => intro q hq; obtain rfl := Option.mem_some_iff.mp hq; exact spread_sum _ h _
  exact key _ (by simp)

/-- **`through` is the trace that is left**, and the spots at the screen share it out. -/
theorem through_right (magnets : List (ℝ × After)) (angle : ℝ) :
    (chain magnets : Atoms n).through = (left magnets : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).trace ∧
      ∑ m, spread (chain magnets : Atoms n).state angle m = 1 := by
  have h := spread_sum _ (chain_whole (n := n) magnets) angle
  refine ⟨?_, h⟩
  calc _ = ∑ m, (chain magnets : Atoms n).through * spread (chain magnets : Atoms n).state angle m := by rw [← mul_sum, h, mul_one]
    _ = ((turn n angle)ᵀ * (left magnets : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * turn n angle).trace := sum_congr rfl fun m _ => chain_right magnets angle m
    _ = _ := by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, (turn_orthogonal n angle).2, Matrix.one_mul]

/-- **A magnet whose beams come together unseen could as well not be there.** -/
theorem rejoined (before rest : List (ℝ × After)) (angle : ℝ) : (chain (before ++ (angle, .rejoin) :: rest) : Atoms n) = chain (before ++ rest) := by
  simp [chain, pass]

/-! ### One atom at a time -/

/-- `#turn`: the chance to go from beam `k` of the last magnet to beam `r`. An atom fresh from the oven stays in the beam that was drawn for it. -/
noncomputable def goes (last : Option ℝ) (angle : ℝ) (r k : Fin (n + 1)) : ℝ :=
  match last with
  | none => if r = k then 1 else 0
  | some b => turn n (angle - b) r k ^ 2

/-- The chance that an atom in beam `k` flies through the magnets and lands in spot `m` of the last one, by the steps of `#fly`. -/
noncomputable def fly (screen : ℝ) (m : Fin (n + 1)) : List (ℝ × After) → Option ℝ → Fin (n + 1) → ℝ
  | [], last, k => goes last screen m k
  | (_, .rejoin) :: rest, last, k => fly screen m rest last k
  | (angle, .look) :: rest, last, k => ∑ r, goes last angle r k * fly screen m rest (some angle) r
  | (angle, .keep) :: rest, last, k => goes last angle 0 k * fly screen m rest (some angle) 0

/-- The chances of the beams, all alike for atoms fresh from the oven. -/
noncomputable def beams (state : Option ((Fin (n + 1) → ℝ) × ℝ)) (k : Fin (n + 1)) : ℝ := state.elim (1 / (n + 1)) fun q => q.1 k

theorem goes_spread (state : Option ((Fin (n + 1) → ℝ) × ℝ)) (angle : ℝ) (r : Fin (n + 1)) :
    ∑ k, beams state k * goes (state.map Prod.snd) angle r k = spread state angle r := by
  cases state <;> simp [beams, goes, spread]

/-- **An atom that takes one beam after the other by lot gets through and to spot `m` with the chance that `chances` gives.** -/
theorem fly_right (magnets : List (ℝ × After)) (screen : ℝ) (m : Fin (n + 1)) :
    ∑ k : Fin (n + 1), 1 / (n + 1) * fly screen m magnets none k = (chain magnets : Atoms n).through * spread (chain magnets : Atoms n).state screen m := by
  have key (a : Atoms n) : a.through * ∑ k, beams a.state k * fly screen m magnets (a.state.map Prod.snd) k =
      (magnets.foldl pass a).through * spread (magnets.foldl pass a).state screen m := by
    induction magnets generalizing a with
    | nil => rw [← goes_spread]; rfl
    | cons w l ih =>
      obtain ⟨angle, after⟩ := w
      rw [List.foldl_cons, ← ih]
      cases after with
      | rejoin => rfl
      | look =>
        simp only [fly, pass, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [show beams (some (spread a.state angle, angle)) r = spread a.state angle r from rfl, ← goes_spread, sum_mul, mul_sum]
        exact sum_congr rfl fun k _ => by simp only [Option.map_some]; ring
      | keep =>
        simp only [fly, pass, beams, Option.elim_some, Option.map_some, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
        rw [← goes_spread, mul_assoc, sum_mul]
        exact congrArg _ (sum_congr rfl fun k _ => by simp only [beams]; ring)
  have := key ⟨none, 1⟩
  rw [one_mul] at this
  exact this

end QMKitChecks.SternGerlach
