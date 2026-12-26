/-
Sending many qubits one by one, and swapping entanglement: `register`, `swap` and `intact` of `python/qmkit/teleport.py`, the same in `js/qmkit.js`, and the
teleportation lab (`demos/parts/teleport-cat.js`, `demos/parts/swapping.js`).
-/
import QMKitChecks.Teleport
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# A register of qubits, and two pairs

Each qubit goes with a perfect pair and an answer of its own. `E` stands for anything else that the register may be entangled with, and nothing is done to it.

* `register_goes` : whatever state the qubits are in together, with each other and with `E`, Bob's then have that state up to `there`, a half turn for each.
  So entanglement comes along. `register_eq` : `there` is what `register` works out, and `register_twice` : doing it again undoes it.
* `register_chance` : every list of answers has the chance `4⁻ⁿ`, so it tells nothing about the state. `register_early` : without the answers Bob's qubits are an
  even mixture, and whatever is in `E` has not noticed.
* `swapped` : two worn pairs, and the middle two qubits found in one of the four entangled states, each with the chance ¼. The outer two are then in the same
  state, worn by both. `swap_eq` : how they come out along x, y and z is `swap`. `swap_unsorted` : over all answers they are two separate coins.
* `apart_eq` : if the middle two are looked at one by one, only z is left. `separate_le` : without entanglement the three add up to 1 at most.
* `pair_lost` : a pair of which a half may get lost, and is made up for with a coin, is a worn one, and `pair_none` : with nothing left it is two coins.
* `intact_eq` : the chance that all pairs do what perfect ones would. `digit_flips` : what a worn pair does to a digit of a pixel's number.
-/

namespace QMKitChecks.TeleportRegister

open Complex Matrix Teleport
open scoped ComplexConjugate

/-! ### One qubit, whatever it is entangled with -/

/-- A phase that nobody can see. -/
noncomputable def phase : Fin 4 → ℂ := ![1, 1, 1, -I]

/-- What a qubit with the digit `s` leaves at Bob's digit `b`, when Alice finds `answer` on it and her half of the pair. -/
noncomputable def passed (answer : Fin 4) (b s : Fin 2) : ℂ := ∑ a, conj (bell answer s a) * bell 0 a b / 2

theorem passed_eq (answer : Fin 4) (b s : Fin 2) : passed answer b s = phase answer / 2 * undo answer b s := by
  fin_cases answer <;> fin_cases b <;> fin_cases s <;> simp [passed, phase, undo, bell, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> norm_num

/-! ### A register -/

variable {n : ℕ} {E : Type*}

/-- `there ψ answers`: each qubit of `ψ` after the half turn of its answer. -/
noncomputable def there (ψ : (Fin n → Fin 2) → E → ℂ) (answers : Fin n → Fin 4) (b : Fin n → Fin 2) (e : E) : ℂ :=
  ∑ s : Fin n → Fin 2, (∏ k, undo (answers k) (b k) (s k)) * ψ s e

/-- **All of it arrives.** The left side is the amplitude of Bob's digits `b` once Alice has found `answers`: her qubits `s` and her halves `a` of the pairs,
projected on the entangled state that each answer names. -/
theorem register_goes (ψ : (Fin n → Fin 2) → E → ℂ) (answers : Fin n → Fin 4) (b : Fin n → Fin 2) (e : E) :
    ∑ s : Fin n → Fin 2, ∑ a : Fin n → Fin 2, (∏ k, conj (bell (answers k) (s k) (a k)) * bell 0 (a k) (b k) / 2) * ψ s e =
      (∏ k, phase (answers k) / 2) * there ψ answers b e := by
  rw [there, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) (fun k a => conj (bell (answers k) (s k) a) * bell 0 a (b k) / 2)]
  exact Finset.prod_congr rfl fun k _ => passed_eq _ _ _

/-- Whether an answer flips the digit. -/
def flip : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- What it multiplies the amplitude by, at the digit `b`. -/
noncomputable def factor : Fin 4 → Fin 2 → ℂ := ![![1, 1], ![1, -1], ![1, 1], ![-I, I]]

theorem undo_eq (answer : Fin 4) (b s : Fin 2) : undo answer b s = if s = b + flip answer then factor answer b else 0 := by
  fin_cases answer <;> fin_cases b <;> fin_cases s <;> simp [undo, flip, factor]

theorem there_eq (ψ : (Fin n → Fin 2) → E → ℂ) (answers : Fin n → Fin 4) (b : Fin n → Fin 2) (e : E) :
    there ψ answers b e = (∏ k, factor (answers k) (b k)) * ψ (fun k => b k + flip (answers k)) e := by
  rw [there, Finset.sum_eq_single (fun k => b k + flip (answers k))]
  · congr 1; exact Finset.prod_congr rfl fun k _ => by rw [undo_eq, ite_eq_left rfl]
  · intro s _ hs
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hs
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [undo_eq, ite_eq_right hk]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **`register`**: the answers 2 and 3 flip a digit of the place, 1 and 3 change the sign where it is 1, and each 3 brings a `−i`. -/
theorem register_eq (ψ : (Fin n → Fin 2) → E → ℂ) (answers : Fin n → Fin 4) (b : Fin n → Fin 2) (e : E) :
    there ψ answers b e = (-I) ^ (∑ k, if answers k = 3 then 1 else 0) * (-1) ^ (∑ k, if (answers k = 1 ∨ answers k = 3) ∧ b k = 1 then 1 else 0) *
      ψ (fun k => b k + flip (answers k)) e := by
  rw [there_eq, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  generalize answers k = a, b k = d
  fin_cases a <;> fin_cases d <;> simp [factor]

/-- **The same half turns again undo it.** -/
theorem register_twice (ψ : (Fin n → Fin 2) → E → ℂ) (answers : Fin n → Fin 4) : there (there ψ answers) answers = ψ := by
  funext b e
  rw [there_eq, there_eq, ← mul_assoc, ← Finset.prod_mul_distrib]
  have h : ∀ (a : Fin 4) (d : Fin 2), factor a d * factor a (d + flip a) = 1 := by
    intro a d; fin_cases a <;> fin_cases d <;> simp [factor, flip]
  have h' : ∀ (a : Fin 4) (d : Fin 2), d + flip a + flip a = d := by decide
  simp only [h, h', Finset.prod_const_one, one_mul]

/-- **Every list of answers is as likely as any other**, `4⁻ⁿ`, whatever was sent: at each place of `E`, what is left has that share of what was there. -/
theorem register_chance (ψ : (Fin n → Fin 2) → E → ℂ) (answers : Fin n → Fin 4) (e : E) :
    ∑ b, normSq ((∏ k, phase (answers k) / 2) * there ψ answers b e) = (1 / 4) ^ n * ∑ s, normSq (ψ s e) := by
  have hp : ∀ a : Fin 4, normSq (phase a / 2) = 1 / 4 := by intro a; fin_cases a <;> simp [phase, normSq_apply] <;> norm_num
  have hf : ∀ (a : Fin 4) (d : Fin 2), normSq (factor a d) = 1 := by intro a d; fin_cases a <;> fin_cases d <;> simp [factor, normSq_apply]
  simp only [there_eq, map_mul, map_prod, hp, hf, Finset.prod_const_one, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight fun k => flip (answers k)) _ _ fun _ => rfl

/-- **Without the answers there is nothing at Bob's end.** Added up over all of them, his qubits are an even mixture, and what `E` is in, seen by itself, is what it was. -/
theorem register_early (ψ : (Fin n → Fin 2) → E → ℂ) (b b' : Fin n → Fin 2) (e e' : E) :
    ∑ answers : Fin n → Fin 4, ((∏ k, phase (answers k) / 2) * there ψ answers b e) * conj ((∏ k, phase (answers k) / 2) * there ψ answers b' e') =
      if b = b' then (1 / 2) ^ n * ∑ s, ψ s e * conj (ψ s e') else 0 := by
  have one : ∀ (d d' s s' : Fin 2), ∑ a : Fin 4, (phase a / 2 * undo a d s) * conj (phase a / 2 * undo a d' s') = if d = d' ∧ s = s' then 1 / 2 else 0 := by
    intro d d' s s'
    have two : conj (2 : ℂ) = 2 := Complex.conj_ofNat 2
    fin_cases d <;> fin_cases d' <;> fin_cases s <;> fin_cases s' <;> simp [Fin.sum_univ_four, phase, undo, two] <;> ring_nf <;> simp <;> norm_num
  have expand : ∀ (answers : Fin n → Fin 4) (c : Fin n → Fin 2) (x : E),
      (∏ k, phase (answers k) / 2) * there ψ answers c x = ∑ s : Fin n → Fin 2, (∏ k, phase (answers k) / 2 * undo (answers k) (c k) (s k)) * ψ s x := by
    intro answers c x
    rw [there, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [Finset.prod_mul_distrib, mul_assoc]
  have all : ∀ s s' : Fin n → Fin 2,
      ∑ answers : Fin n → Fin 4, (∏ k, phase (answers k) / 2 * undo (answers k) (b k) (s k)) * conj (∏ k, phase (answers k) / 2 * undo (answers k) (b' k) (s' k)) =
        if b = b' ∧ s = s' then (1 / 2) ^ n else 0 := by
    intro s s'
    simp only [map_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) (fun k a => phase a / 2 * undo a (b k) (s k) * conj (phase a / 2 * undo a (b' k) (s' k)))]
    simp only [one]
    by_cases h : b = b' ∧ s = s'
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right h]
      obtain ⟨k, hk⟩ : ∃ k, ¬(b k = b' k ∧ s k = s' k) := by
        by_contra hall; push Not at hall
        exact h ⟨funext fun k => (hall k).1, funext fun k => (hall k).2⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)
  calc _ = ∑ s : Fin n → Fin 2, ∑ s' : Fin n → Fin 2, (if b = b' ∧ s = s' then (1 / 2 : ℂ) ^ n else 0) * (ψ s e * conj (ψ s' e')) := by
        simp only [expand, map_sum, Finset.sum_mul_sum]
        simp only [← all, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun answers _ => ?_
        simp only [map_mul]; ring
    _ = _ := by
        by_cases h : b = b'
        · simp [h, Finset.mul_sum]
        · simp [h]

/-! ### Two pairs, and the middle -/

/-- Two qubits in the entangled state that `answer` names, with a share `quality` of their correlation left. -/
noncomputable def worn (answer : Fin 4) (quality : ℝ) (a b a' b' : Fin 2) : ℂ :=
  quality * (bell answer a b * conj (bell answer a' b') / 2) + (1 - quality) * (if a = a' ∧ b = b' then 1 / 4 else 0)

theorem worn_zero (quality : ℝ) : worn 0 quality = pair quality := rfl

/-- The outer two of two pairs, `a, m` and `m', b`, when the middle two are found in the state `answer`, times the chance of that. -/
noncomputable def outer (first second : ℝ) (answer : Fin 4) (a b a' b' : Fin 2) : ℂ :=
  ∑ m, ∑ k, ∑ m', ∑ k', conj (bell answer m k) * (pair first a m a' m' * pair second k b k' b') * bell answer m' k' / 2

/-- **Swapping**: each answer has the chance ¼, and leaves the two that never met in the entangled state it names. The two wears multiply. -/
theorem swapped (first second : ℝ) (answer : Fin 4) (a b a' b' : Fin 2) : outer first second answer a b a' b' = 1 / 4 * worn answer (first * second) a b a' b' := by
  fin_cases answer <;> fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp [outer, worn, pair, bell, Fin.sum_univ_two] <;> ring

/-- The measurements along x, y and z. -/
def along : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := ![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]]

/-- How alike two qubits come out along the axis `i`: the mean of the product of what is found, 1 for always alike. -/
noncomputable def alike (ρ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) (i : Fin 3) : ℂ := ∑ a, ∑ b, ∑ a', ∑ b', ρ a b a' b' * along i a' a * along i b' b

/-- `swap(first, second)[answer]`. -/
def swap (first second : ℝ) (answer : Fin 4) (i : Fin 3) : ℝ := first * second * turns answer i * ![1, -1, 1] i

theorem alike_worn (answer : Fin 4) (quality : ℝ) (i : Fin 3) : alike (worn answer quality) i = ((quality * turns answer i * ![1, -1, 1] i : ℝ) : ℂ) := by
  fin_cases answer <;> fin_cases i <;> simp [alike, worn, bell, along, turns, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq]

/-- **`swap`**, from the outer two over their chance. -/
theorem swap_eq (first second : ℝ) (answer : Fin 4) (i : Fin 3) : alike (fun a b a' b' => 4 * outer first second answer a b a' b') i = (swap first second answer i : ℂ) := by
  have h : (fun a b a' b' => 4 * outer first second answer a b a' b') = worn answer (first * second) := by
    funext a b a' b'; rw [swapped]; ring
  rw [h, alike_worn, swap]

/-- **All runs in one heap show nothing**: over the four answers the outer two are an even mixture. -/
theorem swap_unsorted (first second : ℝ) (a b a' b' : Fin 2) : ∑ answer, outer first second answer a b a' b' = if a = a' ∧ b = b' then 1 / 4 else 0 := by
  simp only [swapped, Fin.sum_univ_four]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp [worn, bell] <;> ring

/-- **One by one**: the middle finds `m` and `k` along z. Each has the chance ¼, and the outer two are then alike along z if `m = k` and opposite if not, as far as
the wear leaves it, and even odds along x and y. -/
theorem apart_eq (first second : ℝ) (m k : Fin 2) (i : Fin 3) :
    alike (fun a b a' b' => 4 * (pair first a m a' m * pair second k b k b')) i = ((first * second * (if m = k then 1 else -1) * ![0, 0, 1] i : ℝ) : ℂ) := by
  fin_cases m <;> fin_cases k <;> fin_cases i <;> simp [alike, pair, bell, along, Fin.sum_univ_two] <;> ring

/-- Two qubits with arrows of their own come out alike as the parts of the arrows multiply. -/
theorem alike_separate (u v : Fin 3 → ℝ) (i : Fin 3) : alike (fun a b a' b' => qubit u a a' * qubit v b b') i = ((u i * v i : ℝ) : ℂ) := by
  fin_cases i <;> simp [alike, qubit, along, Fin.sum_univ_two] <;> ring_nf; simp

/-- **Without entanglement the three add up to 1 at most**, for any mixture of qubits with arrows of their own. In this lab they reach 3. -/
theorem separate_le {ι : Type*} [Fintype ι] (p : ι → ℝ) (u v : ι → Fin 3 → ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1)
    (hu : ∀ j, ∑ i, u j i ^ 2 ≤ 1) (hv : ∀ j, ∑ i, v j i ^ 2 ≤ 1) : ∑ i, |∑ j, p j * (u j i * v j i)| ≤ 1 := by
  calc ∑ i, |∑ j, p j * (u j i * v j i)| ≤ ∑ i, ∑ j, p j * ((u j i ^ 2 + v j i ^ 2) / 2) := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (hp j)]
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (hp j) <;> nlinarith [sq_nonneg (u j i + v j i), sq_nonneg (u j i - v j i)]
    _ = ∑ j, p j * ((∑ i, u j i ^ 2 + ∑ i, v j i ^ 2) / 2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fin.sum_univ_three]; ring
    _ ≤ ∑ j, p j * 1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith [hu j, hv j]) (hp j)
    _ = 1 := by simpa using h1

/-! ### Worn pairs, and many of them -/

/-- `intact(quality, qubits)`. -/
noncomputable def intact (quality : ℝ) (qubits : ℕ) : ℝ := ((1 + 3 * quality) / 4) ^ qubits

/-- A worn pair is a perfect one with the chance `intact quality 1`, and otherwise one of the other three entangled states, which are as likely as each other. -/
theorem pair_mix (quality : ℝ) (a b a' b' : Fin 2) :
    pair quality a b a' b' = intact quality 1 * worn 0 1 a b a' b' + (1 - quality) / 4 * (worn 1 1 a b a' b' + worn 2 1 a b a' b' + worn 3 1 a b a' b') := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp [pair, worn, bell, intact] <;> ring_nf <;> simp

/-- A pair of which Bob's half is lost with the chance `loss`, and a coin taken in its place, is a pair of the quality `(1 − loss) · quality`: it is the worn one,
or one of the quality 0, which is two separate coins (`pair_none`). -/
theorem pair_lost (quality loss : ℝ) (a b a' b' : Fin 2) :
    (1 - loss) * pair quality a b a' b' + loss * pair 0 a b a' b' = pair ((1 - loss) * quality) a b a' b' := by
  simp only [pair]; push_cast; ring

/-- A pair of the quality 0 is an even mixture: two separate coins. -/
theorem pair_none (a b a' b' : Fin 2) : pair 0 a b a' b' = if a = a' ∧ b = b' then 1 / 4 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> simp [pair]

/-- **`intact`**: how much of `qubits` perfect pairs is in as many worn ones, `⟨Φ…Φ|ρ ⊗ … ⊗ ρ|Φ…Φ⟩`. A place of all pairs is `x k = (a, b, a', b')`. -/
theorem intact_eq (quality : ℝ) (qubits : ℕ) :
    ∑ x : Fin qubits → Fin 2 × Fin 2 × Fin 2 × Fin 2, ∏ k, conj (bell 0 (x k).1 (x k).2.1) * pair quality (x k).1 (x k).2.1 (x k).2.2.1 (x k).2.2.2 * bell 0 (x k).2.2.1 (x k).2.2.2 / 2 =
      (intact quality qubits : ℂ) := by
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    (fun _ (y : Fin 2 × Fin 2 × Fin 2 × Fin 2) => conj (bell 0 y.1 y.2.1) * pair quality y.1 y.2.1 y.2.2.1 y.2.2.2 * bell 0 y.2.2.1 y.2.2.2 / 2)]
  have h : ∑ y : Fin 2 × Fin 2 × Fin 2 × Fin 2, conj (bell 0 y.1 y.2.1) * pair quality y.1 y.2.1 y.2.2.1 y.2.2.2 * bell 0 y.2.2.1 y.2.2.2 / 2 = (1 + 3 * quality) / 4 := by
    simp [Fintype.sum_prod_type, Fin.sum_univ_two, pair, bell]; ring
  simp [h, intact, div_pow]

/-- **`blurred`**: a qubit sent with a worn pair and put right shows each digit with the chance `(1 + quality)/2` of what it had there, and `(1 − quality)/2` of
what it had at the other. -/
theorem digit_flips (v : Fin 3 → ℝ) (quality : ℝ) (answer : Fin 4) (d : Fin 2) :
    qubit (fix (arrows v quality answer) answer) d d = (1 + quality) / 2 * qubit v d d + (1 - quality) / 2 * qubit v (d + 1) (d + 1) := by
  rw [fixed]
  fin_cases d <;> simp [qubit] <;> ring

/-- **`alone`**: the wave that is drawn for a register of which the qubits `ι` are gone is never more than what is there. -/
theorem wave_le {ι : Type*} [Fintype ι] [Nonempty ι] (ψ : ι → ℂ) : normSq ((∑ j, ψ j) / Fintype.card ι) ≤ (∑ j, normSq (ψ j)) / Fintype.card ι := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : normSq (∑ j, ψ j) ≤ Fintype.card ι * ∑ j, normSq (ψ j) := by
    have hr := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => (ψ j).re)
    have hi := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => (ψ j).im)
    simp only [normSq_apply, re_sum, im_sum, Finset.sum_add_distrib, mul_add]
    simp only [Finset.card_univ, sq] at hr hi
    linarith
  rw [map_div₀, normSq_natCast, div_le_div_iff₀ (by positivity) hc]
  nlinarith

end QMKitChecks.TeleportRegister
