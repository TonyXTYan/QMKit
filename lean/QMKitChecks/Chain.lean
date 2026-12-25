/-
Bosons on a few sites: the states, the hops and the Hamiltonian of `hubbard.py`, what it asks of a state, and why the search for the ground state starts well.
-/
import Mathlib.Data.List.Range
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-!
# A chain of sites

* `mem_occupations`, `occupations_once`, `occupations_length`, `occupations_order` : `_occupations` lists every way to put the atoms on the sites, once each, in the order that is
  promised, and their number is the binomial that the code checks.
* `place_after`, `hop_is` : `_hop(i, j)` finds the right places and is `a_i†a_j`, with `lower` and `raise` for operators, which commute as those of bosons do (`bosons`).
* `act_is`, `atoms_kept`, `matrix_symmetric` : `_act` is `−J ∑ (a_i†a_j + a_j†a_i) + U/2 ∑ n_i(n_i − 1)` over the bonds, keeps the number of atoms, and is Hermitian.
* `numbers_sum`, `variance_eq`, `coherence_is`, `coherence_hermitian`, `coherence_positive`, `coherence_trace`, `momentum_nonneg`, `momentum_sum` : what is asked of a state.
* `positive_everywhere`, `one_ground`, `all_linked`, `even_start` : for `J > 0` there is one ground state, it has one sign everywhere, and the even start has something of it.
* `lobe_second_order`, `lobe_inside`, `lobe_outside`, `lobe_none` : `lobe` is where the mean-field insulator ends. The other states of a site, with two atoms more or less, are left
  out there: to second order they do nothing.

The number of sites is `s + 1`. The search itself is in `Lanczos.lean`. Not here: `evolve`, and the rounding.
-/

open Finset Real

namespace QMKitChecks.Chain

/-! ### Every way to put the atoms on the sites -/

/-- `_occupations(atoms, sites)` with `sites = s + 1`: all on the only site, or for each number on the first site, from all of them down to 0, the ways to put the rest on
the others. -/
def occupations : (s : ℕ) → ℕ → List (Fin (s + 1) → ℕ)
  | 0, atoms => [fun _ => atoms]
  | s + 1, atoms => (List.range (atoms + 1)).reverse.flatMap fun n => (occupations s (atoms - n)).map (Fin.cons n)

/-- **Every way is on the list**, and nothing else is: those of the rows whose numbers add up to the atoms. -/
theorem mem_occupations {s atoms : ℕ} {n : Fin (s + 1) → ℕ} : n ∈ occupations s atoms ↔ ∑ i, n i = atoms := by
  induction s generalizing atoms with
  | zero =>
    simp only [occupations, List.mem_singleton]
    exact ⟨fun h => by rw [h]; simp, fun h => funext fun i => by rw [Fin.eq_zero i, ← h]; simp⟩
  | succ s ih =>
    simp only [occupations, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map]
    rw [Fin.sum_univ_succ]
    constructor
    · rintro ⟨a, ha, m, hm, rfl⟩
      rw [ih] at hm
      simp only [Fin.cons_zero, Fin.cons_succ, hm]; omega
    · intro h
      exact ⟨n 0, by omega, Fin.tail n, ih.2 (by simp only [Fin.tail]; omega), Fin.cons_self_tail n⟩

/-- `n` stands before `n'`: on the first site where they differ it has more atoms. -/
def Before {s : ℕ} (n n' : Fin (s + 1) → ℕ) : Prop := ∃ i, n' i < n i ∧ ∀ j < i, n j = n' j

/-- **The order**: those with the most on the first site first, and so on along the sites. -/
theorem occupations_order (s atoms : ℕ) : (occupations s atoms).Pairwise Before := by
  induction s generalizing atoms with
  | zero => simp [occupations]
  | succ s ih =>
    rw [occupations, List.pairwise_flatMap]
    constructor
    · intro a _
      rw [List.pairwise_map]
      refine (ih _).imp ?_
      rintro m m' ⟨i, hi, hj⟩
      refine ⟨i.succ, by simpa using hi, fun j hjs => ?_⟩
      induction j using Fin.cases with
      | zero => simp
      | succ j => simpa using hj j (Fin.succ_lt_succ_iff.1 hjs)
    · rw [List.pairwise_reverse]
      refine List.pairwise_lt_range.imp fun {a b} hab => ?_
      intro n hn n' hn'
      obtain ⟨m, _, rfl⟩ := List.mem_map.1 hn
      obtain ⟨m', _, rfl⟩ := List.mem_map.1 hn'
      exact ⟨0, by simpa using hab, fun j hj => absurd hj (Fin.not_lt_zero j)⟩

/-- **No way is there twice.** -/
theorem occupations_once (s atoms : ℕ) : (occupations s atoms).Nodup :=
  (occupations_order s atoms).imp fun {a b} h e => by
    obtain ⟨i, hi, _⟩ := h
    rw [e] at hi; exact lt_irrefl _ hi

/-- **How many there are**: the binomial `comb(atoms + sites − 1, atoms)` that the constructor checks. -/
theorem occupations_length (s atoms : ℕ) : (occupations s atoms).length = (atoms + (s + 1) - 1).choose atoms := by
  suffices h : (occupations s atoms).length = (atoms + s).choose s by
    rw [h, show atoms + (s + 1) - 1 = atoms + s by omega, Nat.choose_symm_add]
  induction s generalizing atoms with
  | zero => simp [occupations]
  | succ s ih =>
    rw [occupations, List.length_flatMap, List.map_reverse, List.sum_reverse]
    simp only [List.length_map, ih]
    calc _ = ∑ n ∈ range (atoms + 1), (atoms - n + s).choose s := rfl
      _ = ∑ n ∈ range (atoms + 1), (n + s).choose s := by
          rw [← sum_range_reflect]
          exact sum_congr rfl fun n hn => by rw [mem_range] at hn; rw [show atoms - (atoms + 1 - 1 - n) = n by omega]
      _ = _ := Nat.sum_range_add_choose atoms s

/-! ### Hopping -/

/-- What takes an atom from the site `j` and puts one on `i`, as `_hop` does it: first `after[:, j] -= 1`, then `after[:, i] += 1`. -/
def after {s : ℕ} (i j : Fin (s + 1)) (n : Fin (s + 1) → ℕ) : Fin (s + 1) → ℕ :=
  let less := Function.update n j (n j - 1)
  Function.update less i (less i + 1)

/-- `by` in `_hop`: `√(n[j] · (after[i] + 1))`, with `after[i]` read between the two. -/
noncomputable def strength {s : ℕ} (i j : Fin (s + 1)) (n : Fin (s + 1) → ℕ) : ℝ := √((n j : ℝ) * ((Function.update n j (n j - 1) i : ℕ) + 1))

variable {s : ℕ} (atoms : ℕ)

/-- The number of states. -/
abbrev size (s atoms : ℕ) : ℕ := (occupations s atoms).length

/-- `states[k]`. -/
def states (k : Fin (size s atoms)) : Fin (s + 1) → ℕ := (occupations s atoms).get k

/-- `_place`: where a row stands. -/
def place (n : Fin (s + 1) → ℕ) : ℕ := (occupations s atoms).idxOf n

variable {atoms}

lemma states_mem (k : Fin (size s atoms)) : ∑ i, states atoms k i = atoms := mem_occupations.1 (List.get_mem _ _)

lemma states_injective : Function.Injective (states (s := s) atoms) := List.nodup_iff_injective_get.1 (occupations_once s atoms)

lemma exists_state {n : Fin (s + 1) → ℕ} (h : ∑ i, n i = atoms) : ∃ k, states atoms k = n := List.mem_iff_get.1 (mem_occupations.2 h)

/-- `_place` finds every row where it is. -/
theorem place_states (k : Fin (size s atoms)) : place atoms (states atoms k) = k := by
  rw [place, states, List.get_eq_getElem, (occupations_once s atoms).idxOf_getElem]

lemma after_sum {i j : Fin (s + 1)} {n : Fin (s + 1) → ℕ} (h : 0 < n j) : ∑ l, after i j n l = ∑ l, n l := by
  simp only [after]
  have a := sum_update_of_mem (mem_univ i) (Function.update n j (n j - 1)) (Function.update n j (n j - 1) i + 1)
  have b := sum_update_of_mem (mem_univ j) n (n j - 1)
  have c := add_sum_erase univ (Function.update n j (n j - 1)) (mem_univ i)
  have d := add_sum_erase univ n (mem_univ j)
  rw [sdiff_singleton_eq_erase] at a b
  omega

/-- **The places are right**: every hop leads to a row on the list, at the place that the table gives. -/
theorem place_after {i j : Fin (s + 1)} {k l : Fin (size s atoms)} (h : 0 < states atoms l j) :
    place atoms (after i j (states atoms l)) = k ↔ after i j (states atoms l) = states atoms k := by
  obtain ⟨m, hm⟩ := exists_state (atoms := atoms) (n := after i j (states atoms l)) (by rw [after_sum h, states_mem])
  rw [← hm, place_states, states_injective.eq_iff]
  exact Fin.val_inj

/-! ### Atoms put on and taken off, as operators -/

/-- `a_j` on a wave `φ` over all rows of numbers. -/
noncomputable def lower (j : Fin (s + 1)) (φ : (Fin (s + 1) → ℕ) → ℂ) (n : Fin (s + 1) → ℕ) : ℂ := (√(n j + 1 : ℝ) : ℝ) * φ (n + Pi.single j 1)

/-- `a_i†`. -/
noncomputable def raise (i : Fin (s + 1)) (φ : (Fin (s + 1) → ℕ) → ℂ) (n : Fin (s + 1) → ℕ) : ℂ := if 0 < n i then (√(n i : ℝ) : ℝ) * φ (n - Pi.single i 1) else 0

lemma there_and_back (n : Fin (s + 1) → ℕ) (i : Fin (s + 1)) : n + Pi.single i 1 - Pi.single i 1 = n := by
  funext l; simp

/-- These are the operators of bosons: `a_i a_j† − a_j† a_i` is 1 for `i = j` and 0 for two sites. -/
theorem bosons (i j : Fin (s + 1)) (φ : (Fin (s + 1) → ℕ) → ℂ) (n : Fin (s + 1) → ℕ) :
    lower i (raise j φ) n - raise j (lower i φ) n = if i = j then φ n else 0 := by
  have sq : ∀ x : ℝ, 0 ≤ x → ((√x : ℝ) : ℂ) * ((√x : ℝ) : ℂ) = (x : ℂ) := fun x hx => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]
  split_ifs with h
  · subst h
    simp only [lower, raise, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    rw [ite_eq_left (by omega), show n + Pi.single i 1 - Pi.single i 1 = n from there_and_back _ _]
    split_ifs with h0
    · have e : n - Pi.single i 1 + Pi.single i 1 = n := by
        funext l
        by_cases hl : l = i
        · subst hl; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp [hl]
      have c : ((n i - 1 : ℕ) : ℝ) + 1 = n i := by rw [Nat.cast_sub h0]; push_cast; ring
      rw [e, c]
      push_cast
      rw [← mul_assoc, ← mul_assoc, sq _ (by positivity), sq _ (by positivity)]; push_cast; ring
    · have : n i = 0 := by omega
      rw [this]; simp
  · simp only [lower, raise, Pi.add_apply, Pi.sub_apply]
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h), add_zero, Nat.sub_zero]
    split_ifs with h0
    · have e : n + Pi.single i 1 - Pi.single j 1 = n - Pi.single j 1 + Pi.single i 1 := by
        funext l
        simp only [Pi.add_apply, Pi.sub_apply]
        by_cases hl : l = j
        · subst hl; simp [Ne.symm h]
        · simp [hl]
      rw [e]; ring
    · simp

lemma raise_lower_self (i : Fin (s + 1)) (φ : (Fin (s + 1) → ℕ) → ℂ) (n : Fin (s + 1) → ℕ) : raise i (lower i φ) n = n i * φ n := by
  have h := bosons i i φ n
  rw [ite_eq_left rfl] at h
  have e : lower i (raise i φ) n = (n i + 1) * φ n := by
    simp only [lower, raise, Pi.add_apply, Pi.single_eq_same]
    rw [ite_eq_left (by omega), show n + Pi.single i 1 - Pi.single i 1 = n from there_and_back _ _, ← mul_assoc]
    push_cast
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  rw [e] at h; linear_combination -h

/-- `a_i†a_j` on a wave: what comes to a row from the one with an atom more on `j` and one less on `i`. -/
lemma raise_lower (i j : Fin (s + 1)) (φ : (Fin (s + 1) → ℕ) → ℂ) (n : Fin (s + 1) → ℕ) :
    raise i (lower j φ) n = if 0 < n i then (strength i j (n - Pi.single i 1 + Pi.single j 1) : ℂ) * φ (n - Pi.single i 1 + Pi.single j 1) else 0 := by
  simp only [raise, lower]
  split_ifs with h
  · rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (Nat.cast_nonneg _), strength]
    congr 3
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, Function.update_self]
      push_cast [Nat.cast_sub (show 1 ≤ n i from h)]; ring_nf
    · rw [Function.update_of_ne hij]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij]
      push_cast [Nat.cast_sub (show 1 ≤ n i from h)]; ring_nf
  · rfl

lemma after_eq {i j : Fin (s + 1)} {m n : Fin (s + 1) → ℕ} : (0 < m j ∧ after i j m = n) ↔ (0 < n i ∧ m = n - Pi.single i 1 + Pi.single j 1) := by
  have e : after i j m = m - Pi.single j 1 + Pi.single i 1 := by
    funext l
    simp only [after, Pi.add_apply, Pi.sub_apply, Function.update_apply, Pi.single_apply]
    split_ifs <;> simp_all
  rw [e]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨by simp, funext fun l => ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp_all <;> omega
  · rintro ⟨h, rfl⟩
    refine ⟨by simp, funext fun l => ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp_all <;> omega

/-! ### The matrix of the chain -/

/-- `bonds`: each site and the next, and on a ring of more than two the last and the first. -/
def bonds (s : ℕ) (ring : Bool) : List (Fin (s + 1) × Fin (s + 1)) :=
  (List.finRange s).map (fun i => (i.castSucc, i.succ)) ++ if ring ∧ 2 < s + 1 then [(Fin.last s, 0)] else []

/-- One `_hop(i, j)` in `np.bincount(_to, by · ψ[_from])`: what comes to the place `k`. -/
noncomputable def arrives (i j : Fin (s + 1)) (ψ : Fin (size s atoms) → ℂ) (k : Fin (size s atoms)) : ℂ :=
  ∑ l, if 0 < states atoms l j ∧ place atoms (after i j (states atoms l)) = k then (strength i j (states atoms l) : ℂ) * ψ l else 0

/-- `_levels`. -/
noncomputable def levels (U : ℝ) (k : Fin (size s atoms)) : ℝ := U / 2 * ∑ i, (states atoms k i : ℝ) * (states atoms k i - 1)

/-- `_act`: the energies of the rows, less `J` times what comes over each bond, both ways. -/
noncomputable def act (J U : ℝ) (ring : Bool) (ψ : Fin (size s atoms) → ℂ) (k : Fin (size s atoms)) : ℂ :=
  levels U k * ψ k - ((bonds s ring).map fun b => J * arrives b.1 b.2 ψ k + J * arrives b.2 b.1 ψ k).sum

/-- The list of amplitudes as a wave over all rows of numbers, 0 where the numbers do not add up to the atoms. -/
noncomputable def wave (ψ : Fin (size s atoms) → ℂ) (n : Fin (s + 1) → ℕ) : ℂ := ∑ k, if states atoms k = n then ψ k else 0

lemma wave_states (ψ : Fin (size s atoms) → ℂ) (k : Fin (size s atoms)) : wave ψ (states atoms k) = ψ k := by
  simp [wave, states_injective.eq_iff]

lemma wave_outside (ψ : Fin (size s atoms) → ℂ) {n : Fin (s + 1) → ℕ} (h : ∑ i, n i ≠ atoms) : wave ψ n = 0 :=
  sum_eq_zero fun k _ => ite_eq_right fun e => h (by rw [← e, states_mem])

/-- **`_hop(i, j)` is `a_i†a_j`**: on the list it gives what the operators give. -/
theorem hop_is (i j : Fin (s + 1)) (ψ : Fin (size s atoms) → ℂ) (k : Fin (size s atoms)) :
    arrives i j ψ k = raise i (lower j (wave ψ)) (states atoms k) := by
  rw [raise_lower, arrives, wave]
  simp only [mul_sum, mul_ite, mul_zero]
  rw [show ∀ (p : Prop) [Decidable p] (f : Fin (size s atoms) → ℂ), (if p then ∑ l, f l else 0) = ∑ l, if p then f l else 0 from fun p _ f => by split_ifs <;> simp]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : 0 < states atoms l j ∧ after i j (states atoms l) = states atoms k
  · have h' := after_eq.1 h
    rw [ite_eq_left ⟨h.1, (place_after h.1).2 h.2⟩, ite_eq_left h'.1, ite_eq_left h'.2, ← h'.2]
  · rw [ite_eq_right fun h1 => h ⟨h1.1, (place_after h1.1).1 h1.2⟩]
    split_ifs with h1 h2
    · exact absurd (after_eq.2 ⟨h1, h2⟩) h
    · rfl
    · rfl

/-- **The Bose–Hubbard Hamiltonian** `−J ∑ (a_i†a_j + a_j†a_i) + U/2 ∑ a_i†a_i†a_i a_i`, over the bonds and the sites. -/
noncomputable def hamiltonian (J U : ℝ) (ring : Bool) (φ : (Fin (s + 1) → ℕ) → ℂ) (n : Fin (s + 1) → ℕ) : ℂ :=
  U / 2 * ∑ i, raise i (raise i (lower i (lower i φ))) n - J * ((bonds s ring).map fun b => raise b.1 (lower b.2 φ) n + raise b.2 (lower b.1 φ) n).sum

lemma repulsion (i : Fin (s + 1)) (φ : (Fin (s + 1) → ℕ) → ℂ) (n : Fin (s + 1) → ℕ) :
    raise i (raise i (lower i (lower i φ))) n = n i * (n i - 1) * φ n := by
  rw [raise]
  split_ifs with h
  · rw [raise_lower_self]
    have h2 := raise_lower_self i φ n
    rw [raise, ite_eq_left h] at h2
    have e : ((n - Pi.single i 1 : Fin (s + 1) → ℕ) i : ℂ) = n i - 1 := by
      simp only [Pi.sub_apply, Pi.single_eq_same]; push_cast [Nat.cast_sub (show 1 ≤ n i from h)]; ring
    rw [e]; linear_combination (n i - 1 : ℂ) * h2
  · have : n i = 0 := by omega
    rw [this]; simp

/-- **`_act` is that Hamiltonian** on the states that hold the atoms. -/
theorem act_is (J U : ℝ) (ring : Bool) (ψ : Fin (size s atoms) → ℂ) (k : Fin (size s atoms)) :
    act J U ring ψ k = hamiltonian J U ring (wave ψ) (states atoms k) := by
  rw [act, hamiltonian]
  congr 1
  · simp only [repulsion, wave_states, levels]
    push_cast
    rw [← sum_mul]; ring
  · simp only [hop_is, ← mul_add]
    rw [List.sum_map_mul_left]

/-- **The number of atoms stays**: the Hamiltonian takes a wave of that many atoms to another one, so nothing is lost by keeping the list alone. -/
theorem atoms_kept (J U : ℝ) (ring : Bool) (ψ : Fin (size s atoms) → ℂ) : hamiltonian J U ring (wave ψ) = wave (act J U ring ψ) := by
  funext n
  by_cases h : ∑ i, n i = atoms
  · obtain ⟨k, rfl⟩ := exists_state h
    rw [wave_states, act_is]
  · have hop : ∀ i j, raise i (lower j (wave ψ)) n = 0 := fun i j => by
      rw [raise_lower]
      split_ifs with hi
      · rw [wave_outside ψ fun h1 => h ?_, mul_zero]
        have h2 := (after_eq (i := i) (j := j) (n := n)).2 ⟨hi, rfl⟩
        rw [← h2.2, after_sum h2.1, h1]
      · rfl
    rw [wave_outside _ h, hamiltonian]
    simp [repulsion, hop, wave_outside ψ h]

/-! ### It is Hermitian -/

/-- The entry `(k, l)` of `a_i†a_j`. -/
noncomputable def hopEntry (i j : Fin (s + 1)) (k l : Fin (size s atoms)) : ℝ :=
  if 0 < states atoms l j ∧ after i j (states atoms l) = states atoms k then strength i j (states atoms l) else 0

lemma arrives_entry (i j : Fin (s + 1)) (ψ : Fin (size s atoms) → ℂ) (k : Fin (size s atoms)) : arrives i j ψ k = ∑ l, (hopEntry i j k l : ℂ) * ψ l := by
  refine sum_congr rfl fun l _ => ?_
  rw [hopEntry]
  by_cases h : 0 < states atoms l j ∧ after i j (states atoms l) = states atoms k
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, (place_after h.1).2 h.2⟩]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h ⟨h1.1, (place_after h1.1).1 h1.2⟩]; simp

/-- The way back is as strong as the way there. -/
theorem hop_back (i j : Fin (s + 1)) (k l : Fin (size s atoms)) : hopEntry i j k l = hopEntry j i l k := by
  have back : ∀ {i j : Fin (s + 1)} {m n : Fin (s + 1) → ℕ}, 0 < m j ∧ after i j m = n → (0 < n i ∧ after j i n = m) ∧ strength i j m = strength j i n := by
    intro i j m n h
    have h' := after_eq.1 h
    have h2 : 0 < n i ∧ after j i n = m := ⟨h'.1, by
      rw [h'.2]; funext l
      simp only [after, Pi.add_apply, Pi.sub_apply, Function.update_apply, Pi.single_apply]
      split_ifs <;> simp_all⟩
    refine ⟨h2, ?_⟩
    obtain ⟨h1, h3⟩ := h
    subst h3
    rw [strength, strength]
    congr 1
    by_cases hij : i = j
    · subst hij
      simp only [after, Function.update_self]
      rw [Nat.sub_add_cancel h1]
    · simp only [after, Function.update_self, Function.update_of_ne hij, Function.update_of_ne (Ne.symm hij)]
      push_cast [Nat.cast_sub (show 1 ≤ m j from h1)]; ring
  rw [hopEntry, hopEntry]
  by_cases h : 0 < states atoms l j ∧ after i j (states atoms l) = states atoms k
  · rw [ite_eq_left h, ite_eq_left (back h).1, (back h).2]
  · rw [ite_eq_right h, ite_eq_right fun h1 => h (back h1).1]

/-- The matrix of `_act`. -/
noncomputable def matrix (J U : ℝ) (ring : Bool) (k l : Fin (size s atoms)) : ℝ :=
  (if k = l then levels U k else 0) - J * ((bonds s ring).map fun b => hopEntry b.1 b.2 k l + hopEntry b.2 b.1 k l).sum

lemma list_sum_mul {ι α : Type*} [Fintype α] (L : List ι) (f : ι → α → ℂ) : (L.map fun b => ∑ l, f b l).sum = ∑ l, (L.map fun b => f b l).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

theorem act_matrix (J U : ℝ) (ring : Bool) (ψ : Fin (size s atoms) → ℂ) (k : Fin (size s atoms)) :
    act J U ring ψ k = ∑ l, (matrix J U ring k l : ℂ) * ψ l := by
  simp only [act, matrix, arrives_entry, mul_sum, ← sum_add_distrib, list_sum_mul]
  have e : ∀ l, (((if k = l then levels U k else 0) - J * ((bonds s ring).map fun b => hopEntry b.1 b.2 k l + hopEntry b.2 b.1 k l).sum : ℝ) : ℂ) * ψ l
      = (if k = l then (levels U k : ℂ) * ψ l else 0) - ((bonds s ring).map fun b => J * (hopEntry b.1 b.2 k l * ψ l) + J * (hopEntry b.2 b.1 k l * ψ l)).sum := fun l => by
    have c : ∀ L : List (Fin (s + 1) × Fin (s + 1)), ((J * (L.map fun b => hopEntry b.1 b.2 k l + hopEntry b.2 b.1 k l).sum : ℝ) : ℂ) * ψ l
        = (L.map fun b => J * (hopEntry b.1 b.2 k l * ψ l) + J * (hopEntry b.2 b.1 k l * ψ l)).sum := fun L => by
      induction L with
      | nil => simp
      | cons b L ih => simp only [List.map_cons, List.sum_cons, ← ih]; push_cast; ring
    rw [← c, Complex.ofReal_sub, sub_mul]
    congr 1
    split_ifs <;> simp
  rw [sum_congr rfl fun l _ => e l, sum_sub_distrib]
  simp

/-- **The matrix is symmetric**, and it is real. -/
theorem matrix_symmetric (J U : ℝ) (ring : Bool) (k l : Fin (size s atoms)) : matrix J U ring k l = matrix J U ring l k := by
  rw [matrix, matrix]
  congr 1
  · by_cases h : k = l
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · congr 3
    funext b
    rw [hop_back b.1 b.2 k l, hop_back b.2 b.1 k l, add_comm]

/-! ### What is asked of a state -/

/-- The length squared of the amplitudes. -/
noncomputable def norm2 (ψ : Fin (size s atoms) → ℂ) : ℝ := ∑ k, ‖ψ k‖ ^ 2

/-- `_weights`: the chance of each row. -/
noncomputable def weight (ψ : Fin (size s atoms) → ℂ) (k : Fin (size s atoms)) : ℝ := ‖ψ k‖ ^ 2 / norm2 ψ

/-- `numbers`. -/
noncomputable def numbers (ψ : Fin (size s atoms) → ℂ) (i : Fin (s + 1)) : ℝ := ∑ k, weight ψ k * states atoms k i

/-- `variance`. -/
noncomputable def variance (ψ : Fin (size s atoms) → ℂ) (i : Fin (s + 1)) : ℝ := ∑ k, weight ψ k * (states atoms k i - numbers ψ i) ^ 2

/-- `psi / np.linalg.norm(psi)`. -/
noncomputable def unit (ψ : Fin (size s atoms) → ℂ) (k : Fin (size s atoms)) : ℂ := ψ k / (√(norm2 ψ) : ℝ)

/-- One entry below the diagonal in `coherence`: the sum over the hops of `conj(ψ[to])·by·ψ[start]`, taken by where they land. -/
noncomputable def under (ψ : Fin (size s atoms) → ℂ) (i j : Fin (s + 1)) : ℂ := ∑ k, (starRingEnd ℂ) (unit ψ k) * arrives i j (unit ψ) k

/-- `coherence`: the numbers on the diagonal, `under` below it, and its conjugate above. -/
noncomputable def coherence (ψ : Fin (size s atoms) → ℂ) (i j : Fin (s + 1)) : ℂ :=
  if i = j then (numbers ψ i : ℂ) else if j < i then under ψ i j else (starRingEnd ℂ) (under ψ j i)

lemma weight_sum {ψ : Fin (size s atoms) → ℂ} (h : 0 < norm2 ψ) : ∑ k, weight ψ k = 1 := by
  simp only [weight, div_eq_mul_inv]
  rw [← sum_mul]; exact mul_inv_cancel₀ h.ne'

lemma unit_weight {ψ : Fin (size s atoms) → ℂ} (h : 0 < norm2 ψ) (k : Fin (size s atoms)) : (starRingEnd ℂ) (unit ψ k) * unit ψ k = weight ψ k := by
  rw [mul_comm, Complex.mul_conj, unit, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt h.le, Complex.normSq_eq_norm_sq, weight]

/-- **The numbers add up to the atoms.** -/
theorem numbers_sum {ψ : Fin (size s atoms) → ℂ} (h : 0 < norm2 ψ) : ∑ i, numbers ψ i = atoms := by
  simp only [numbers]
  rw [sum_comm]
  simp only [← mul_sum]
  have e : ∀ k : Fin (size s atoms), ∑ i, (states atoms k i : ℝ) = atoms := fun k => by exact_mod_cast states_mem k
  simp only [e, ← sum_mul, weight_sum h, one_mul]

/-- `variance` is the mean of the squares less the square of the mean, and never negative. -/
theorem variance_eq {ψ : Fin (size s atoms) → ℂ} (h : 0 < norm2 ψ) (i : Fin (s + 1)) :
    variance ψ i = ∑ k, weight ψ k * (states atoms k i : ℝ) ^ 2 - numbers ψ i ^ 2 ∧ 0 ≤ variance ψ i := by
  constructor
  · have e : ∀ k, weight ψ k * (states atoms k i - numbers ψ i) ^ 2
        = weight ψ k * (states atoms k i : ℝ) ^ 2 - 2 * numbers ψ i * (weight ψ k * states atoms k i) + numbers ψ i ^ 2 * weight ψ k := fun k => by ring
    simp only [variance, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, weight_sum h]
    rw [← numbers]; ring
  · exact sum_nonneg fun k _ => mul_nonneg (div_nonneg (sq_nonneg _) h.le) (sq_nonneg _)

/-- The overlap of two waves, over all ways to put `M` atoms on the sites. -/
noncomputable def overlap (M : ℕ) (φ χ : (Fin (s + 1) → ℕ) → ℂ) : ℂ := ∑ n ∈ (occupations s M).toFinset, (starRingEnd ℂ) (φ n) * χ n

lemma sum_states (f : (Fin (s + 1) → ℕ) → ℂ) : ∑ k, f (states atoms k) = ∑ n ∈ (occupations s atoms).toFinset, f n := by
  refine sum_nbij (states atoms) (fun k _ => ?_) (states_injective.injOn) (fun n hn => ?_) fun _ _ => rfl
  · rw [List.mem_toFinset, mem_occupations, states_mem]
  · rw [mem_coe, List.mem_toFinset, mem_occupations] at hn
    obtain ⟨k, hk⟩ := exists_state hn
    exact ⟨k, by simp, hk⟩

/-- **`a_i†` is the adjoint of `a_i`**: an atom put on in the one wave is an atom taken off in the other. -/
theorem raise_adjoint {M : ℕ} (i : Fin (s + 1)) (φ χ : (Fin (s + 1) → ℕ) → ℂ) : overlap (M + 1) φ (raise i χ) = overlap M (lower i φ) χ := by
  rw [overlap, overlap]
  symm
  refine sum_nbij (· + Pi.single i 1) (fun n hn => ?_) (fun a _ b _ h => ?_) (fun n hn => ?_) (fun n _ => ?_) |>.trans (sum_filter_of_ne (p := fun n => 0 < n i) fun n _ hn => ?_)
  · rw [List.mem_toFinset, mem_occupations] at hn
    rw [mem_filter, List.mem_toFinset, mem_occupations]
    simp [sum_add_distrib, hn]
  · exact add_right_cancel h
  · rw [mem_coe, mem_filter, List.mem_toFinset, mem_occupations] at hn
    have e : n - Pi.single i 1 + Pi.single i 1 = n := by
      funext l
      by_cases hl : l = i
      · subst hl; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
      · simp [hl]
    refine ⟨n - Pi.single i 1, ?_, e⟩
    rw [mem_coe, List.mem_toFinset, mem_occupations]
    have : ∑ l, (n - Pi.single i 1 + Pi.single i 1 : Fin (s + 1) → ℕ) l = M + 1 := by rw [e, hn.1]
    simpa [sum_add_distrib] using this
  · simp only [lower, raise, Pi.add_apply, Pi.single_eq_same]
    rw [ite_eq_left (by omega), there_and_back, map_mul, Complex.conj_ofReal]
    push_cast; ring
  · by_contra h0
    rw [raise, ite_eq_right h0, mul_zero] at hn; exact hn rfl

lemma overlap_conj (M : ℕ) (φ χ : (Fin (s + 1) → ℕ) → ℂ) : (starRingEnd ℂ) (overlap M φ χ) = overlap M χ φ := by
  simp only [overlap, map_sum, map_mul, Complex.conj_conj]
  exact sum_congr rfl fun n _ => mul_comm _ _

/-- **`coherence` is `⟨a_i†a_j⟩`** in the state made normal, for every two sites: the overlap of what is left when an atom is taken from `i` and from `j`. -/
theorem coherence_is {N : ℕ} {ψ : Fin (size s (N + 1)) → ℂ} (h : 0 < norm2 ψ) (i j : Fin (s + 1)) :
    coherence ψ i j = overlap N (lower i (wave (unit ψ))) (lower j (wave (unit ψ))) := by
  have u : ∀ i j, under ψ i j = overlap N (lower i (wave (unit ψ))) (lower j (wave (unit ψ))) := fun i j => by
    rw [← raise_adjoint, overlap, ← sum_states, under]
    exact sum_congr rfl fun k _ => by rw [hop_is, wave_states]
  rw [coherence]
  split_ifs with h1 h2
  · subst h1
    rw [← u, under, numbers]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    rw [hop_is, raise_lower_self, wave_states, ← unit_weight h]; ring
  · exact u i j
  · rw [u, overlap_conj]

/-- **`coherence` is Hermitian.** -/
theorem coherence_hermitian (ψ : Fin (size s atoms) → ℂ) (i j : Fin (s + 1)) : coherence ψ j i = (starRingEnd ℂ) (coherence ψ i j) := by
  rcases lt_trichotomy i j with h | h | h
  · simp [coherence, h, h.ne, h.ne', h.not_gt]
  · subst h; simp [coherence]
  · simp [coherence, h, h.ne, h.ne', h.not_gt]

/-- What `coherence` gives for atoms in one wave `v` over the sites: how much is left when an atom is taken from that wave. -/
theorem coherence_quad {N : ℕ} {ψ : Fin (size s (N + 1)) → ℂ} (h : 0 < norm2 ψ) (v : Fin (s + 1) → ℂ) :
    ∑ i, ∑ j, (starRingEnd ℂ) (v i) * coherence ψ i j * v j = (∑ m ∈ (occupations s N).toFinset, ‖∑ j, v j * lower j (wave (unit ψ)) m‖ ^ 2 : ℝ) := by
  have e : ∀ m, ((‖∑ j, v j * lower j (wave (unit ψ)) m‖ ^ 2 : ℝ) : ℂ)
      = ∑ i, ∑ j, (starRingEnd ℂ) (v i) * ((starRingEnd ℂ) (lower i (wave (unit ψ)) m) * lower j (wave (unit ψ)) m) * v j := fun m => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, map_sum, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [map_mul]; ring
  simp only [Complex.ofReal_sum, e]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [coherence_is h, overlap, mul_sum, sum_mul]

/-- **`coherence` is positive**: no wave over the sites holds fewer than no atoms. -/
theorem coherence_positive {N : ℕ} {ψ : Fin (size s (N + 1)) → ℂ} (h : 0 < norm2 ψ) (v : Fin (s + 1) → ℂ) :
    0 ≤ (∑ i, ∑ j, (starRingEnd ℂ) (v i) * coherence ψ i j * v j).re ∧ (∑ i, ∑ j, (starRingEnd ℂ) (v i) * coherence ψ i j * v j).im = 0 := by
  rw [coherence_quad h]
  exact ⟨by rw [Complex.ofReal_re]; exact sum_nonneg fun _ _ => sq_nonneg _, Complex.ofReal_im _⟩

/-- `trace coherence` is the number of atoms. -/
theorem coherence_trace {ψ : Fin (size s atoms) → ℂ} (h : 0 < norm2 ψ) : ∑ i, coherence ψ i i = atoms := by
  simp only [coherence, ite_true]
  exact_mod_cast numbers_sum h

/-- `momentum(psi, k)`. -/
noncomputable def momentum (ψ : Fin (size s atoms) → ℂ) (k : ℝ) : ℝ :=
  (∑ i : Fin (s + 1), ∑ j : Fin (s + 1), Complex.exp (Complex.I * (k * ((i : ℕ) - (j : ℕ) : ℝ))) * coherence ψ i j).re / (s + 1 : ℕ)

/-- **There are never fewer than no atoms at a momentum.** -/
theorem momentum_nonneg {N : ℕ} {ψ : Fin (size s (N + 1)) → ℂ} (h : 0 < norm2 ψ) (k : ℝ) : 0 ≤ momentum ψ k := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  refine (coherence_positive h fun j => Complex.exp (-(Complex.I * (k * (j : ℕ))))).1.trans_eq (congrArg Complex.re ?_)
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_right_comm, ← Complex.exp_conj, ← Complex.exp_add]
  congr 2
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
  push_cast; ring

/-- **Over the momenta of a ring they add up to the atoms.** -/
theorem momentum_sum {ψ : Fin (size s atoms) → ℂ} (h : 0 < norm2 ψ) : ∑ q ∈ range (s + 1), momentum ψ (2 * π * q / (s + 1 : ℕ)) = atoms := by
  have turn : ∀ i j : Fin (s + 1), ∑ q ∈ range (s + 1), Complex.exp (Complex.I * (((2 * π * q / (s + 1 : ℕ) : ℝ) : ℂ) * ((i : ℕ) - (j : ℕ) : ℝ))) = if i = j then ((s + 1 : ℕ) : ℂ) else 0 := by
    intro i j
    have hs : ((s + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero s)
    set w := Complex.exp (2 * π * Complex.I * (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) / (s + 1 : ℕ)) with hw
    have e : ∀ q ∈ range (s + 1), Complex.exp (Complex.I * (((2 * π * q / (s + 1 : ℕ) : ℝ) : ℂ) * ((i : ℕ) - (j : ℕ) : ℝ))) = w ^ q := fun q _ => by
      rw [hw, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [sum_congr rfl e]
    split_ifs with hij
    · subst hij; simp [hw]
    · have h1 : w ≠ 1 := fun h1 => by
        rw [hw, Complex.exp_eq_one_iff] at h1
        obtain ⟨n, hn⟩ := h1
        have h2 : ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) : ℤ) : ℂ) = (n * ((s + 1 : ℕ) : ℤ) : ℤ) := by
          have := Complex.two_pi_I_ne_zero
          field_simp at hn
          push_cast at hn ⊢
          linear_combination hn
        have h3 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = n * ((s + 1 : ℕ) : ℤ) := by exact_mod_cast h2
        have hi := i.2; have hj := j.2
        have h4 : n = 0 := by
          by_contra hn0
          rcases lt_or_gt_of_ne hn0 with h5 | h5
          · have : n * ((s + 1 : ℕ) : ℤ) ≤ -1 * ((s + 1 : ℕ) : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
            omega
          · have : 1 * ((s + 1 : ℕ) : ℤ) ≤ n * ((s + 1 : ℕ) : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by positivity)
            omega
        rw [h4, zero_mul] at h3
        exact hij (Fin.ext (by omega))
      have h2 : w ^ (s + 1) = 1 := by
        rw [hw, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hs, mul_comm]
        exact Complex.exp_int_mul_two_pi_mul_I _
      have := mul_neg_geom_sum w (s + 1)
      rw [h2, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm h1))
  have hs : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero s)
  simp only [momentum]
  simp only [div_eq_mul_inv (Complex.re _)]
  rw [← sum_mul, ← div_eq_mul_inv, div_eq_iff hs, ← Complex.re_sum]
  have e : (∑ q ∈ range (s + 1), ∑ i : Fin (s + 1), ∑ j : Fin (s + 1), Complex.exp (Complex.I * (((2 * π * q / (s + 1 : ℕ) : ℝ) : ℂ) * ((i : ℕ) - (j : ℕ) : ℝ))) * coherence ψ i j)
      = ((atoms * (s + 1 : ℕ) : ℝ) : ℂ) := by
    rw [sum_comm]
    have : ∀ i : Fin (s + 1), (∑ q ∈ range (s + 1), ∑ j : Fin (s + 1), Complex.exp (Complex.I * (((2 * π * q / (s + 1 : ℕ) : ℝ) : ℂ) * ((i : ℕ) - (j : ℕ) : ℝ))) * coherence ψ i j)
        = coherence ψ i i * (s + 1 : ℕ) := fun i => by
      rw [sum_comm]
      simp only [← sum_mul, turn, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
      ring
    rw [sum_congr rfl fun i _ => this i, ← sum_mul, coherence_trace h]; push_cast; ring
  rw [e, Complex.ofReal_re]

/-! ### The ground state is positive everywhere -/

section positive
variable {κ : Type*} [Fintype κ] {A : κ → κ → ℝ} {E : ℝ}

/-- `ψ·Aψ`. -/
def energy (A : κ → κ → ℝ) (ψ : κ → ℝ) : ℝ := ∑ k, ∑ l, ψ k * A k l * ψ l

/-- `ψ` solves `Aψ = Eψ`. -/
def Solves (A : κ → κ → ℝ) (E : ℝ) (ψ : κ → ℝ) : Prop := ∀ k, ∑ l, A k l * ψ l = E * ψ k

/-- `E` is the lowest energy: no state has less. -/
def Lowest (A : κ → κ → ℝ) (E : ℝ) : Prop := ∀ ψ, E * ∑ k, ψ k ^ 2 ≤ energy A ψ

/-- With no entry above 0 beside the diagonal, a state without its signs has no more energy than with them. -/
theorem energy_abs (h : ∀ k l, k ≠ l → A k l ≤ 0) (ψ : κ → ℝ) : energy A (fun k => |ψ k|) ≤ energy A ψ := by
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  by_cases hkl : k = l
  · subst hkl
    have := abs_mul_abs_self (ψ k)
    exact le_of_eq (by linear_combination A k k * this)
  · have h1 := h k l hkl
    have h2 : ψ k * ψ l ≤ |ψ k| * |ψ l| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [mul_le_mul_of_nonpos_left h2 h1]

lemma energy_solves {ψ : κ → ℝ} (h : Solves A E ψ) : energy A ψ = E * ∑ k, ψ k ^ 2 := by
  rw [energy, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have := h k
  calc _ = ψ k * ∑ l, A k l * ψ l := by rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
    _ = _ := by rw [this]; ring

/-- A state with the least energy solves the equation. -/
theorem solves_of_least [DecidableEq κ] (hA : ∀ k l, A k l = A l k) (hE : Lowest A E) {ψ : κ → ℝ} (h : energy A ψ = E * ∑ k, ψ k ^ 2) : Solves A E ψ := by
  intro k
  set c := ∑ l, A k l * ψ l - E * ψ k with hc
  suffices c = 0 by linarith
  have q : ∀ t : ℝ, 0 ≤ 2 * t * c + t ^ 2 * (A k k - E) := fun t => by
    have h1 := hE fun l => ψ l + t * if l = k then 1 else 0
    have e1 : energy A (fun l => ψ l + t * if l = k then 1 else 0) = energy A ψ + 2 * t * ∑ l, A k l * ψ l + t ^ 2 * A k k := by
      have e : ∀ i l, (ψ i + t * if i = k then 1 else 0) * A i l * (ψ l + t * if l = k then 1 else 0)
          = ψ i * A i l * ψ l + (if l = k then t * (A k i * ψ i) else 0) + (if i = k then t * (A k l * ψ l) else 0) + (if i = k then if l = k then t ^ 2 * A k k else 0 else 0) := fun i l => by
        by_cases h1 : i = k <;> by_cases h2 : l = k <;> simp [h1, h2, hA i k] <;> ring
      have o : ∀ f : κ → ℝ, (∑ i, ∑ l, if i = k then f l else 0) = ∑ l, f l := fun f => by rw [sum_comm]; simp
      simp only [energy, e, sum_add_distrib, o]
      simp only [sum_ite_eq', mem_univ, ite_true, ← mul_sum]; ring
    have e2 : ∑ l, (ψ l + t * if l = k then 1 else 0) ^ 2 = ∑ l, ψ l ^ 2 + 2 * t * ψ k + t ^ 2 := by
      have e : ∀ l, (ψ l + t * if l = k then 1 else 0) ^ 2 = ψ l ^ 2 + (if l = k then 2 * t * ψ k + t ^ 2 else 0) := fun l => by split_ifs with h <;> [(subst h; ring); ring]
      simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]; ring
    rw [e1, e2, h] at h1
    rw [hc]; linarith
  by_contra h0
  have p : 0 < c ^ 2 := by positivity
  have r : 0 < |A k k - E| + 1 := by positivity
  have h1 := q (-c / (|A k k - E| + 1))
  have h2 : 2 * (-c / (|A k k - E| + 1)) * c + (-c / (|A k k - E| + 1)) ^ 2 * (A k k - E) = c ^ 2 * ((A k k - E) - 2 * (|A k k - E| + 1)) / (|A k k - E| + 1) ^ 2 := by
    field_simp; ring
  rw [h2] at h1
  have h3 : c ^ 2 * ((A k k - E) - 2 * (|A k k - E| + 1)) / (|A k k - E| + 1) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p (by linarith [le_abs_self (A k k - E), abs_nonneg (A k k - E)])) (by positivity)
  linarith

/-- One state leads to another over entries below 0. -/
def Linked (A : κ → κ → ℝ) : Prop := ∀ k l, Relation.ReflTransGen (fun k l => A k l < 0) k l

/-- A solution without negative amplitudes that is 0 in one place is 0 everywhere. -/
lemma zero_spreads (h : ∀ k l, k ≠ l → A k l ≤ 0) (hc : Linked A) {ψ : κ → ℝ} (hs : Solves A E ψ) (h0 : ∀ k, 0 ≤ ψ k) {k : κ} (hk : ψ k = 0) (l : κ) : ψ l = 0 := by
  induction hc k l with
  | refl => exact hk
  | @tail m l _ hml ih =>
    have h1 := hs m
    rw [ih, mul_zero] at h1
    have h2 : ∀ i ∈ univ, A m i * ψ i ≤ 0 := fun i _ => by
      by_cases hi : m = i
      · rw [← hi, ih, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (h m i hi) (h0 i)
    exact (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonpos h2).1 h1 l (mem_univ l))).resolve_left hml.ne

/-- **The ground state is positive everywhere**, up to its sign as a whole (Perron and Frobenius). -/
theorem positive_everywhere (hA : ∀ k l, A k l = A l k) (h : ∀ k l, k ≠ l → A k l ≤ 0) (hc : Linked A) (hE : Lowest A E) {ψ : κ → ℝ} (hs : Solves A E ψ)
    (h0 : ψ ≠ 0) : (∀ k, 0 < ψ k) ∨ ∀ k, ψ k < 0 := by
  classical
  have h1 : Solves A E fun k => |ψ k| := solves_of_least hA hE <| le_antisymm (by
    have := energy_abs h ψ
    rw [energy_solves hs] at this
    simpa [sq_abs] using this) (hE _)
  have h2 : ∀ k, 0 < |ψ k| := fun k => (abs_nonneg _).lt_of_ne' fun hk => h0 <| funext fun l => abs_eq_zero.1 (zero_spreads h hc h1 (fun _ => abs_nonneg _) hk l)
  have h3 : Solves A E fun k => |ψ k| - ψ k := fun k => by simp only [mul_sub, sum_sub_distrib]; rw [h1 k, hs k]
  by_cases hz : ∃ k, |ψ k| - ψ k = 0
  · obtain ⟨k, hk⟩ := hz
    refine Or.inl fun l => ?_
    have := zero_spreads h hc h3 (fun l => sub_nonneg.2 (le_abs_self _)) hk l
    have := h2 l
    linarith
  · refine Or.inr fun k => ?_
    by_contra! hk
    exact hz ⟨k, by rw [abs_of_nonneg hk, sub_self]⟩

/-- **There is only one ground state**: any two are the same up to a factor. -/
theorem one_ground (hA : ∀ k l, A k l = A l k) (h : ∀ k l, k ≠ l → A k l ≤ 0) (hc : Linked A) (hE : Lowest A E) {ψ χ : κ → ℝ} (hs : Solves A E ψ)
    (h0 : ψ ≠ 0) (hχ : Solves A E χ) : ∃ c : ℝ, χ = c • ψ := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 h0
  refine ⟨χ k / ψ k, ?_⟩
  have h1 : Solves A E (χ - (χ k / ψ k) • ψ) := fun l => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib, hχ l, mul_left_comm _ (χ k / ψ k), ← mul_sum, hs l]
  by_contra h2
  have h3 := positive_everywhere hA h hc hE h1 (sub_ne_zero.2 h2)
  have h4 : (χ - (χ k / ψ k) • ψ) k = 0 := by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; rw [div_mul_cancel₀ _ hk, sub_self]
  rcases h3 with h3 | h3 <;> exact absurd h4 (by have := h3 k; first | exact this.ne' | exact this.ne)

end positive

lemma hopEntry_nonneg (i j : Fin (s + 1)) (k l : Fin (size s atoms)) : 0 ≤ hopEntry i j k l := by
  rw [hopEntry]; split_ifs <;> [exact Real.sqrt_nonneg _; exact le_rfl]

lemma matrix_beside {J : ℝ} (hJ : 0 ≤ J) (U : ℝ) (ring : Bool) (k l : Fin (size s atoms)) (h : k ≠ l) : matrix J U ring k l ≤ 0 := by
  rw [matrix, ite_eq_right h, zero_sub, neg_nonpos]
  exact mul_nonneg hJ (List.sum_nonneg fun x hx => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    exact add_nonneg (hopEntry_nonneg _ _ _ _) (hopEntry_nonneg _ _ _ _))

/-- An atom one site down the row leads to a state that stands earlier on the list. -/
lemma step_down {J : ℝ} (hJ : 0 < J) (U : ℝ) (ring : Bool) (k : Fin (size s atoms)) {i : Fin s} (hi : 0 < states atoms k i.succ) :
    ∃ l < k, matrix J U ring l k < 0 := by
  obtain ⟨l, hl⟩ := exists_state (atoms := atoms) (n := after i.castSucc i.succ (states atoms k)) (by rw [after_sum hi, states_mem])
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  have before : Before (states atoms l) (states atoms k) := by
    refine ⟨i.castSucc, ?_, fun j hj => ?_⟩
    · rw [hl]; simp [after, Function.update_of_ne hne]
    · have h2 : j < i.succ := hj.trans Fin.castSucc_lt_succ
      rw [hl]; simp only [after]; rw [Function.update_of_ne hj.ne, Function.update_of_ne h2.ne]
  have hlk : l < k := by
    by_contra! hkl
    obtain ⟨a, ha, ha'⟩ := before
    rcases hkl.eq_or_lt with e | hkl
    · rw [e] at ha; exact lt_irrefl _ ha
    · obtain ⟨b, hb, hb'⟩ := List.pairwise_iff_get.1 (occupations_order s atoms) k l hkl
      change states atoms l b < states atoms k b at hb
      rcases lt_trichotomy a b with hab | hab | hab
      · have : states atoms k a = states atoms l a := hb' a hab
        omega
      · subst hab; omega
      · have := ha' b hab; omega
  refine ⟨l, hlk, ?_⟩
  rw [matrix, ite_eq_right hlk.ne, zero_sub, neg_lt_zero]
  refine mul_pos hJ ?_
  have hb : (i.castSucc, i.succ) ∈ bonds s ring := by simp [bonds]
  have h1 : 0 < hopEntry i.castSucc i.succ l k := by
    rw [hopEntry, ite_eq_left ⟨hi, hl.symm⟩, strength, Real.sqrt_pos]
    exact mul_pos (Nat.cast_pos.2 hi) (by positivity)
  have h2 := List.single_le_sum (l := (bonds s ring).map fun b => hopEntry b.1 b.2 l k + hopEntry b.2 b.1 l k) (fun x hx => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    exact add_nonneg (hopEntry_nonneg _ _ _ _) (hopEntry_nonneg _ _ _ _)) _ (List.mem_map.2 ⟨_, hb, rfl⟩)
  exact (add_pos_of_pos_of_nonneg h1 (hopEntry_nonneg _ _ _ _)).trans_le h2

/-- With `J > 0` the atoms get from every state to every other, by single hops. -/
theorem all_linked {J : ℝ} (hJ : 0 < J) (U : ℝ) (ring : Bool) : Linked (matrix (s := s) (atoms := atoms) J U ring) := by
  have hsym : ∀ {k l : Fin (size s atoms)}, matrix J U ring k l < 0 → matrix J U ring l k < 0 := fun {k l} h => by rwa [matrix_symmetric]
  have rev : ∀ {k l : Fin (size s atoms)}, Relation.ReflTransGen (fun k l => matrix J U ring k l < 0) k l → Relation.ReflTransGen (fun k l => matrix J U ring k l < 0) l k :=
    fun {k l} h => by
      induction h with
      | refl => exact .refl
      | tail _ h2 ih => exact .head (hsym h2) ih
  -- from every state down to the one with all atoms on the first site
  have home : ∀ {k z : Fin (size s atoms)}, (∀ i : Fin s, states atoms z i.succ = 0) → Relation.ReflTransGen (fun k l => matrix J U ring k l < 0) k z := by
    intro k z hz
    induction hk : (k : ℕ) using Nat.strong_induction_on generalizing k with
    | _ m ih =>
      by_cases hd : ∀ i : Fin s, states atoms k i.succ = 0
      · have : k = z := states_injective <| funext fun i => by
          have a := states_mem k; have b := states_mem z
          rw [Fin.sum_univ_succ, sum_eq_zero fun i _ => hd i] at a
          rw [Fin.sum_univ_succ, sum_eq_zero fun i _ => hz i] at b
          induction i using Fin.cases with
          | zero => omega
          | succ i => rw [hd, hz]
        rw [this]
      · push Not at hd
        obtain ⟨i, hi⟩ := hd
        obtain ⟨l, hl, h1⟩ := step_down hJ U ring k (Nat.pos_of_ne_zero hi)
        exact .head (hsym h1) (ih l (by rw [← hk]; exact hl) rfl)
  obtain ⟨z, hz⟩ := exists_state (atoms := atoms) (n := (Fin.cons atoms fun _ => 0 : Fin (s + 1) → ℕ)) (by simp [Fin.sum_univ_succ])
  have hz' : ∀ i : Fin s, states atoms z i.succ = 0 := fun i => by rw [hz, Fin.cons_succ]
  exact fun k l => (home hz').trans (rev (home hz'))

/-- **The start of `ground` always holds some of the ground state.** With `J > 0` the ground state has one sign everywhere, there is only one, and its overlap with the even
sum of all states is not 0. -/
theorem even_start {J : ℝ} (hJ : 0 < J) (U : ℝ) (ring : Bool) {E : ℝ} (hE : Lowest (matrix (s := s) (atoms := atoms) J U ring) E) {ψ : Fin (size s atoms) → ℝ}
    (hs : Solves (matrix J U ring) E ψ) (h0 : ψ ≠ 0) : ((∀ k, 0 < ψ k) ∨ ∀ k, ψ k < 0) ∧ (∀ χ, Solves (matrix J U ring) E χ → ∃ c : ℝ, χ = c • ψ) ∧ ∑ k, ψ k ≠ 0 := by
  have h1 := positive_everywhere (matrix_symmetric J U ring) (matrix_beside hJ.le U ring) (all_linked hJ U ring) hE hs h0
  obtain ⟨k, _⟩ := Function.ne_iff.1 h0
  refine ⟨h1, fun χ hχ => one_ground (matrix_symmetric J U ring) (matrix_beside hJ.le U ring) (all_linked hJ U ring) hE hs h0 hχ, ?_⟩
  rcases h1 with h1 | h1
  · exact (sum_pos (fun k _ => h1 k) ⟨k, mem_univ k⟩).ne'
  · exact (sum_neg (fun k _ => h1 k) ⟨k, mem_univ k⟩).ne

/-! ### Where the insulator ends -/

/-- `lobe(mu, filling)`. -/
noncomputable def lobe (μ : ℝ) (filling : ℕ) : ℝ := if filling - 1 ≤ μ ∧ μ ≤ filling then (filling - μ) * (μ - filling + 1) / (1 + μ) else 0

/-- The energy of `m` atoms on a site that no atom comes to or leaves, in units of `U`: `m(m − 1)/2 − μm`. -/
noncomputable def still (μ : ℝ) (m : ℕ) : ℝ := (m : ℝ) * (m - 1) / 2 - μ * m

/-- What is left of one atom when it is taken from the site: `⟨a⟩` in the state with the real amplitudes `c`, over the rows up to `M`. -/
noncomputable def taken (c : ℕ → ℝ) (M : ℕ) : ℝ := ∑ m ∈ range M, √(m + 1) * c m * c (m + 1)

/-- The energy of a site in mean field, in units of `U`: the neighbours, `z` of them, each stand for their mean `φ`, so that `−J a_i†a_j` summed over them becomes
`−zJ(φ a† + φ a − φ²)`. `j` is `zJ/U`. -/
noncomputable def meanField (j μ : ℝ) (M : ℕ) (c : ℕ → ℝ) (φ : ℝ) : ℝ := ∑ m ∈ range (M + 1), still μ m * c m ^ 2 - 2 * j * φ * taken c M + j * φ ^ 2

/-- A state next to `n + 1` atoms on the site: a share `x` with one less, and a share `y` with one more. -/
def nearly (n : ℕ) (x c y : ℝ) (m : ℕ) : ℝ := if m = n then x else if m = n + 1 then c else if m = n + 2 then y else 0

lemma meanField_nearly (j μ x c y φ : ℝ) (n : ℕ) (h : x ^ 2 + c ^ 2 + y ^ 2 = 1) : meanField j μ (n + 2) (nearly n x c y) φ
    = still μ (n + 1) + (μ - n) * x ^ 2 + (n + 1 - μ) * y ^ 2 - 2 * j * φ * (c * (√(n + 1 : ℝ) * x + √(n + 2 : ℝ) * y)) + j * φ ^ 2 := by
  have z : ∀ m < n, nearly n x c y m = 0 := fun m hm => by simp only [nearly]; split_ifs <;> first | rfl | omega
  have v0 : nearly n x c y n = x := by simp [nearly]
  have v1 : nearly n x c y (n + 1) = c := by simp [nearly]
  have v2 : nearly n x c y (n + 2) = y := by simp [nearly]
  have t : taken (nearly n x c y) (n + 2) = c * (√(n + 1 : ℝ) * x + √(n + 2 : ℝ) * y) := by
    rw [taken, sum_range_succ, sum_range_succ, sum_eq_zero fun m hm => by rw [z m (mem_range.1 hm)]; ring, v0, v1, v2]
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]; ring
  have e : ∑ m ∈ range (n + 2 + 1), still μ m * nearly n x c y m ^ 2 = still μ n * x ^ 2 + still μ (n + 1) * c ^ 2 + still μ (n + 2) * y ^ 2 := by
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_eq_zero fun m hm => by rw [z m (mem_range.1 hm)]; ring, v0, v1, v2]; ring
  rw [meanField, t, e, show c ^ 2 = 1 - x ^ 2 - y ^ 2 by linarith]
  simp only [still]; push_cast; ring

/-- **What perturbation theory gives.** To second order in the mean `φ` of the neighbours, the energy of a site changes by `jφ²(1 − j·S)`, where `S` is the sum over the
two states that one atom more or less leads to, of its matrix element squared over the energy that it costs. The insulator ends at `j = 1/S`, and that is `lobe`. -/
theorem lobe_second_order {μ : ℝ} {n : ℕ} (h0 : (n : ℝ) < μ) (h1 : μ < n + 1) :
    1 / lobe μ (n + 1) = (n + 1) / (still μ n - still μ (n + 1)) + (n + 2) / (still μ (n + 2) - still μ (n + 1)) := by
  have a : 0 < μ - n := by linarith
  have b : 0 < n + 1 - μ := by linarith
  have c : 0 < 1 + μ := by linarith [n.cast_nonneg (α := ℝ)]
  have e1 : still μ n - still μ (n + 1) = μ - n := by simp only [still]; push_cast; ring
  have e2 : still μ (n + 2) - still μ (n + 1) = n + 1 - μ := by simp only [still]; push_cast; ring
  rw [e1, e2, lobe, ite_eq_left (by push_cast; constructor <;> linarith)]
  push_cast
  rw [show μ - ((n : ℝ) + 1) + 1 = μ - n by ring]
  field_simp; ring

/-- **Inside the lobe the insulator holds.** For `zJ/U` up to `lobe(mu)`, no share of a state with one atom more or one less, however large, and no mean `φ` of the neighbours,
takes the energy of a site below that of exactly `n + 1` atoms. -/
theorem lobe_inside {j μ : ℝ} {n : ℕ} (h0 : (n : ℝ) < μ) (h1 : μ < n + 1) (hj : 0 ≤ j) (hl : j ≤ lobe μ (n + 1)) {x c y : ℝ} (h : x ^ 2 + c ^ 2 + y ^ 2 = 1) (φ : ℝ) :
    still μ (n + 1) ≤ meanField j μ (n + 2) (nearly n x c y) φ := by
  have a : 0 < μ - n := by linarith
  have b : 0 < n + 1 - μ := by linarith
  have d : 0 < 1 + μ := by linarith [n.cast_nonneg (α := ℝ)]
  rw [lobe, ite_eq_left (by push_cast; constructor <;> linarith)] at hl
  push_cast at hl
  rw [show μ - ((n : ℝ) + 1) + 1 = μ - n by ring, le_div_iff₀ d] at hl
  rw [meanField_nearly _ _ _ _ _ _ _ h]
  set p := √(n + 1 : ℝ) with hp
  set q := √(n + 2 : ℝ) with hq
  have hp2 : p ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = n + 2 := Real.sq_sqrt (by positivity)
  set w := p * x + q * y with hw
  -- Cauchy and Schwarz, with the energies for weights
  have cs : (μ - n) * (n + 1 - μ) * w ^ 2 ≤ (1 + μ) * ((μ - n) * x ^ 2 + (n + 1 - μ) * y ^ 2) := by
    have e : (1 + μ) * ((μ - n) * x ^ 2 + (n + 1 - μ) * y ^ 2) - (μ - n) * (n + 1 - μ) * w ^ 2 = (q * (μ - n) * x - p * (n + 1 - μ) * y) ^ 2 := by
      rw [hw]; linear_combination ((n + 1 - μ) * (-(μ - n) * x ^ 2 - (n + 1 - μ) * y ^ 2)) * hp2 + ((μ - n) * (-(μ - n) * x ^ 2 - (n + 1 - μ) * y ^ 2)) * hq2
    nlinarith [sq_nonneg (q * (μ - n) * x - p * (n + 1 - μ) * y)]
  have hc : c ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have k : j * w ^ 2 ≤ (μ - n) * x ^ 2 + (n + 1 - μ) * y ^ 2 := by
    have := mul_le_mul_of_nonneg_right hl (sq_nonneg w)
    refine le_of_mul_le_mul_left ?_ d
    nlinarith
  have k2 : j * (c * w) ^ 2 ≤ j * w ^ 2 := by
    rw [mul_pow]; nlinarith [mul_nonneg hj (sq_nonneg w)]
  nlinarith [mul_nonneg hj (sq_nonneg (φ - c * w))]

/-- **Outside it does not.** Above `lobe(mu)` there are states as near to exactly `n + 1` atoms as one likes that have less energy, once the neighbours do the same. -/
theorem lobe_outside {j μ : ℝ} {n : ℕ} (h0 : (n : ℝ) < μ) (h1 : μ < n + 1) (hl : lobe μ (n + 1) < j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x c y φ : ℝ, x ^ 2 + c ^ 2 + y ^ 2 = 1 ∧ 1 - δ < c ^ 2 ∧ φ = taken (nearly n x c y) (n + 2) ∧ meanField j μ (n + 2) (nearly n x c y) φ < still μ (n + 1) := by
  have a : 0 < μ - n := by linarith
  have b : 0 < n + 1 - μ := by linarith
  have d : 0 < 1 + μ := by linarith [n.cast_nonneg (α := ℝ)]
  rw [lobe, ite_eq_left (by push_cast; constructor <;> linarith)] at hl
  push_cast at hl
  rw [show μ - ((n : ℝ) + 1) + 1 = μ - n by ring] at hl
  have hj : 0 < j := (div_pos (mul_pos b a) d).trans hl
  rw [div_lt_iff₀ d] at hl
  set p := √(n + 1 : ℝ) with hp
  set q := √(n + 2 : ℝ) with hq
  have hp2 : p ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
  have hq2 : q ^ 2 = n + 2 := Real.sq_sqrt (by positivity)
  -- the direction in which the energy falls first: `x : y = p/(μ − n) : q/(n + 1 − μ)`
  set u := p * (n + 1 - μ) with hu
  set v := q * (μ - n) with hv
  have R : 0 < u ^ 2 + v ^ 2 := by
    have : 0 < u := mul_pos (Real.sqrt_pos.2 (by positivity)) b
    positivity
  set G := j * (1 + μ) - (n + 1 - μ) * (μ - n) with hG
  have hG0 : 0 < G := by linarith
  -- how far to go
  obtain ⟨r, hr0, hr1, hr2, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r < δ ∧ r < 1 ∧ r * (j * (1 + μ)) < G :=
    ⟨min (min (δ / 2) (1 / 2)) (G / (2 * (j * (1 + μ)))), by positivity, (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)),
      (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)), by
        have hjd : 0 < j * (1 + μ) := mul_pos hj d
        have := mul_le_mul_of_nonneg_right (min_le_right (min (δ / 2) (1 / 2)) (G / (2 * (j * (1 + μ))))) hjd.le
        have e : G / (2 * (j * (1 + μ))) * (j * (1 + μ)) = G / 2 := by field_simp
        linarith⟩
  set t := √(r / (u ^ 2 + v ^ 2)) with ht
  have ht2 : t ^ 2 * (u ^ 2 + v ^ 2) = r := by rw [ht, Real.sq_sqrt (by positivity)]; exact div_mul_cancel₀ _ R.ne'
  have ht0 : 0 < t ^ 2 := by have : 0 < t := Real.sqrt_pos.2 (by positivity); positivity
  have hc : √(1 - r) ^ 2 = 1 - r := Real.sq_sqrt (by linarith)
  have hs : (t * u) ^ 2 + √(1 - r) ^ 2 + (t * v) ^ 2 = 1 := by rw [hc]; linarith
  refine ⟨t * u, √(1 - r), t * v, taken (nearly n (t * u) √(1 - r) (t * v)) (n + 2), hs, by rw [hc]; linarith, rfl, ?_⟩
  have tk : taken (nearly n (t * u) √(1 - r) (t * v)) (n + 2) = √(1 - r) * (p * (t * u) + q * (t * v)) := by
    -- read off from the energy, which is linear in `φ·taken`
    have e1 := meanField_nearly 1 μ (t * u) √(1 - r) (t * v) 1 n hs
    have e0 := meanField_nearly 0 μ (t * u) √(1 - r) (t * v) 1 n hs
    simp only [meanField] at e1 e0
    linarith
  rw [meanField_nearly _ _ _ _ _ _ _ hs, tk]
  have w1 : p * u + q * v = 1 * ((n + 1) * (n + 1 - μ) + (n + 2) * (μ - n)) := by rw [hu, hv]; linear_combination (n + 1 - μ) * hp2 + (μ - n) * hq2
  have w2 : p * u + q * v = 1 + μ := by rw [w1]; ring
  have w3 : (μ - n) * u ^ 2 + (n + 1 - μ) * v ^ 2 = (μ - n) * (n + 1 - μ) * (1 + μ) := by
    rw [hu, hv]; linear_combination (μ - n) * (n + 1 - μ) ^ 2 * hp2 + (n + 1 - μ) * (μ - n) ^ 2 * hq2
  have w4 : p * (t * u) + q * (t * v) = t * (1 + μ) := by rw [← w2]; ring
  rw [w4]
  have goal : (μ - n) * (t * u) ^ 2 + (n + 1 - μ) * (t * v) ^ 2 - j * (√(1 - r) * (t * (1 + μ))) ^ 2 = -(t ^ 2 * (1 + μ) * (G - r * (j * (1 + μ)))) := by
    rw [mul_pow √(1 - r), hc, hG]; linear_combination t ^ 2 * w3
  have := mul_pos (mul_pos ht0 d) (sub_pos.2 hr3)
  linarith

/-- Outside `[n, n + 1]` there is no insulator with `n + 1` atoms on a site: another number has less energy even without hops. There `lobe` is 0. -/
theorem lobe_none {μ : ℝ} {n : ℕ} (h : μ < n ∨ (n : ℝ) + 1 < μ) : lobe μ (n + 1) = 0 ∧ (still μ n < still μ (n + 1) ∨ still μ (n + 2) < still μ (n + 1)) := by
  constructor
  · rw [lobe, ite_eq_right]
    push_cast
    rintro ⟨h1, h2⟩
    rcases h with h | h <;> linarith
  · rcases h with h | h
    · left; simp only [still]; push_cast; nlinarith
    · right; simp only [still]; push_cast; nlinarith

end QMKitChecks.Chain
