/-
The branches of many worlds in `demos/parts/branches.js`: the weights of stretches of the screen, all branches with as many dots in the bright ones, and how
many of them show Born's rule.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The weight of a branch

* `stretch_iff` : a place on the screen is in the stretch `k` exactly when it lies between the edges `k` and `k + 1`.
* `weigh_whole`, `weigh_nonneg`, `weigh_even`, `weigh_near` : the weights of the stretches add up to the whole chance and are never negative. They are exact
  where the edges are places of the table, and elsewhere off by at most twice the largest chance of a step of the table.
* `log10_weight` : `log10` of `branch` belongs to the product of the weights of all its dots.
* `histories`, `histories_counted` : **all branches with `k` of `N` dots in the bright stretches** weigh `C(N, k) pᵏ (1 - p)ᴺ⁻ᵏ` together, and there are `C(N,
  k) mᵏ (n - m)ᴺ⁻ᵏ` of them.
* `bright_more` : the bright stretches hold more than their even share, so the two piles stand apart wherever a stretch is bright.
* `pile_eq`, `pile_left` : `pile` gives these binomial chances, divided by their sum, for a run of `k` round the likeliest one. What it leaves out is no more
  than `(N + 1) · 10⁻¹⁶`.
* `born_rule`, `count_elsewhere` : **within `by` of Born's rule** lies all of the weight but `p(1 - p)/(N by²)`. Of the branches counted one each it is at most
  `q(1 - q)/(N (|q - p| - by)²)`, with `q` the share of stretches that are bright. So with more dots the first goes to 1 and the second to 0 if `q` is further
  than `by` from `p`.
-/

open Finset

namespace QMKitChecks.Branches

/-! ### Stretches of the screen -/

/-- `stretch(y, reach, n)`. -/
noncomputable def stretch (y reach : ℝ) (n : ℕ) : ℤ := min (n - 1) (max 0 ⌊(y + reach) / (2 * reach) * n⌋)

/-- The edge below the stretch `k`, of `n` from `-reach` to `reach`. -/
noncomputable def edge (reach : ℝ) (n : ℕ) (k : ℤ) : ℝ := reach * (2 * k / n - 1)

/-- **A place on the screen is in the stretch between whose edges it lies.** The lower edge is part of it. -/
theorem stretch_iff {y reach : ℝ} (hr : 0 < reach) {n : ℕ} (hn : 0 < n) (h0 : -reach ≤ y) (h1 : y < reach) (k : ℤ) :
    stretch y reach n = k ↔ edge reach n k ≤ y ∧ y < edge reach n (k + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set v := (y + reach) / (2 * reach) * n with hv
  have v0 : 0 ≤ v := by rw [hv]; have : 0 ≤ y + reach := by linarith
                        positivity
  have v1 : v < n := by
    rw [hv]
    have : (y + reach) / (2 * reach) < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  have e : stretch y reach n = ⌊v⌋ := by
    have a : 0 ≤ ⌊v⌋ := Int.floor_nonneg.2 v0
    have b : ⌊v⌋ < n := by rw [Int.floor_lt]; exact_mod_cast v1
    rw [stretch, ← hv]; omega
  have back : ∀ m : ℝ, reach * (2 * m / n - 1) ≤ y ↔ m ≤ v := fun m => by
    rw [hv, div_mul_eq_mul_div, le_div_iff₀ (by positivity), show reach * (2 * m / n - 1) = (m * (2 * reach) - reach * n) / n by field_simp, div_le_iff₀ hn']
    constructor <;> intro h <;> linarith
  rw [e, Int.floor_eq_iff, edge, edge, ← not_le (b := y), back, back, not_le]
  push_cast; rfl

/-- Beyond the screen, a place counts for the first or the last stretch. -/
theorem stretch_mem (y reach : ℝ) {n : ℕ} (hn : 0 < n) : 0 ≤ stretch y reach n ∧ stretch y reach n < n := by
  rw [stretch]; omega

/-- `at(v)` in `weigh`: the table `sums` of `last + 1` numbers, read between its places along straight lines. -/
noncomputable def read (sums : ℕ → ℝ) (last : ℕ) (v : ℝ) : ℝ :=
  sums (min ⌊v⌋₊ (last - 1)) + (sums (min ⌊v⌋₊ (last - 1) + 1) - sums (min ⌊v⌋₊ (last - 1))) * (v - (min ⌊v⌋₊ (last - 1) : ℕ))

/-- `weigh(sums, n)[i]`. -/
noncomputable def weigh (sums : ℕ → ℝ) (last n i : ℕ) : ℝ := read sums last (last * (i + 1) / n) - read sums last (last * i / n)

/-- Where a number between 0 and `last` stands in the table: between the place that the code takes and the next one. -/
theorem place {last : ℕ} (hl : 0 < last) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ last) :
    ((min ⌊v⌋₊ (last - 1) : ℕ) : ℝ) ≤ v ∧ v ≤ (min ⌊v⌋₊ (last - 1) : ℕ) + 1 := by
  constructor
  · exact (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)
  · rcases le_total ⌊v⌋₊ (last - 1) with h | h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one v).le
    · rw [min_eq_right h]
      have : ((last - 1 : ℕ) : ℝ) + 1 = last := by exact_mod_cast Nat.sub_add_cancel hl
      rw [this]; exact h1

/-- At a place of the table it gives what stands there, the last one included. -/
theorem read_nat (sums : ℕ → ℝ) {last k : ℕ} (hl : 0 < last) (hk : k ≤ last) : read sums last k = sums k := by
  rw [read, Nat.floor_natCast]
  rcases Nat.lt_or_ge k last with h | h
  · rw [min_eq_left (by omega)]; ring
  · obtain rfl : k = last := le_antisymm hk h
    rw [min_eq_right (Nat.sub_le _ _), Nat.sub_add_cancel hl]
    have : ((k - 1 : ℕ) : ℝ) = k - 1 := by push_cast [Nat.cast_sub hl]; ring
    rw [this]; ring

/-- Between two places of a table that rises it lies between what stands there. -/
theorem read_between {sums : ℕ → ℝ} (hs : Monotone sums) {last : ℕ} (hl : 0 < last) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ last) :
    sums (min ⌊v⌋₊ (last - 1)) ≤ read sums last v ∧ read sums last v ≤ sums (min ⌊v⌋₊ (last - 1) + 1) := by
  obtain ⟨a, b⟩ := place hl h0 h1
  have h := hs (Nat.le_succ (min ⌊v⌋₊ (last - 1)))
  rw [Nat.succ_eq_add_one] at h
  rw [read]
  constructor <;> nlinarith

theorem read_mono {sums : ℕ → ℝ} (hs : Monotone sums) {last : ℕ} (hl : 0 < last) {u v : ℝ} (h0 : 0 ≤ u) (huv : u ≤ v) (h1 : v ≤ last) :
    read sums last u ≤ read sums last v := by
  rcases Nat.lt_or_ge (min ⌊u⌋₊ (last - 1)) (min ⌊v⌋₊ (last - 1)) with h | h
  · exact (read_between hs hl h0 (huv.trans h1)).2.trans ((hs h).trans (read_between hs hl (h0.trans huv) h1).1)
  · have e : min ⌊u⌋₊ (last - 1) = min ⌊v⌋₊ (last - 1) := le_antisymm (min_le_min_right _ (Nat.floor_mono huv)) h
    have hs' := hs (Nat.le_succ (min ⌊v⌋₊ (last - 1)))
    rw [Nat.succ_eq_add_one] at hs'
    rw [read, read, e]; nlinarith

theorem share_mem {last n i : ℕ} (hn : 0 < n) (hi : i ≤ n) : 0 ≤ (last * i / n : ℝ) ∧ (last * i / n : ℝ) ≤ last := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ this]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (Nat.cast_nonneg _)

/-- **The weights add up to the whole chance** of the table, whatever `n` is. -/
theorem weigh_whole (sums : ℕ → ℝ) {last n : ℕ} (hl : 0 < last) (hn : 0 < n) : ∑ i ∈ range n, weigh sums last n i = sums last - sums 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h := sum_range_sub (fun i : ℕ => read sums last (last * i / n)) n
  simp only [Nat.cast_add, Nat.cast_one] at h
  simp only [weigh]
  rw [h, mul_div_cancel_right₀ _ hn', read_nat sums hl le_rfl, Nat.cast_zero, mul_zero, zero_div, ← Nat.cast_zero, read_nat sums hl (Nat.zero_le _)]

theorem weigh_nonneg {sums : ℕ → ℝ} (hs : Monotone sums) {last n i : ℕ} (hl : 0 < last) (hi : i < n) : 0 ≤ weigh sums last n i := by
  have hn : 0 < n := by omega
  have b := share_mem (last := last) hn (show i + 1 ≤ n from hi)
  push_cast at b
  refine sub_nonneg.2 (read_mono hs hl (share_mem hn hi.le).1 ?_ b.2)
  gcongr; linarith

/-- With edges that are places of the table nothing is lost to the straight lines. -/
theorem weigh_even (sums : ℕ → ℝ) {q n i : ℕ} (hq : 0 < q) (hi : i < n) : weigh sums (n * q) n i = sums ((i + 1) * q) - sums (i * q) := by
  have hn : (n : ℝ) ≠ 0 := by have : 0 < n := by omega
                              positivity
  have hl : 0 < n * q := Nat.mul_pos (by omega) hq
  have e : ∀ j : ℕ, ((n * q : ℕ) : ℝ) * j / n = ((j * q : ℕ) : ℝ) := fun j => by push_cast; field_simp
  have e1 := e (i + 1)
  push_cast at e1
  rw [weigh, e i]
  rw [show ((n * q : ℕ) : ℝ) * (i + 1) / n = (((i + 1) * q : ℕ) : ℝ) by push_cast; exact e1,
    read_nat _ hl (Nat.mul_le_mul_right q hi), read_nat _ hl (Nat.mul_le_mul_right q hi.le)]

/-- **Elsewhere a weight is off by at most twice the largest chance of one step.** `C` is the true chance of being below a place, counted in steps. -/
theorem weigh_near {C : ℝ → ℝ} (hC : Monotone C) {last n i : ℕ} (hl : 0 < last) (hi : i < n) {most : ℝ} (hm : ∀ k : ℕ, C (k + 1) - C k ≤ most) :
    |weigh (fun k => C k) last n i - (C (last * (i + 1) / n) - C (last * i / n))| ≤ 2 * most := by
  have hn : 0 < n := by omega
  have hs : Monotone fun k : ℕ => C k := fun a b h => hC (by exact_mod_cast h)
  have near : ∀ v : ℝ, 0 ≤ v → v ≤ last → ∃ a b, b - a ≤ most ∧ a ≤ read (fun k => C k) last v ∧ read (fun k => C k) last v ≤ b ∧ a ≤ C v ∧ C v ≤ b := by
    intro v h0 h1
    obtain ⟨a, b⟩ := place hl h0 h1
    obtain ⟨c, d⟩ := read_between hs hl h0 h1
    refine ⟨_, _, hm (min ⌊v⌋₊ (last - 1)), c, ?_, hC a, hC b⟩
    simpa using d
  have b := share_mem (last := last) hn (show i + 1 ≤ n from hi)
  push_cast at b
  obtain ⟨a1, b1, h1, h2, h3, h4, h5⟩ := near _ b.1 b.2
  obtain ⟨a2, b2, k1, k2, k3, k4, k5⟩ := near _ (share_mem hn hi.le).1 (share_mem hn hi.le).2
  rw [weigh, abs_le]
  constructor <;> linarith

/-! ### One branch -/

/-- `bright[i]` of `branch`: a stretch with more than its even share. -/
def bright {n : ℕ} (w : Fin n → ℝ) (i : Fin n) : Prop := 1 / n + 1e-9 < w i

/-- **The bright stretches hold more than their even share** `m/n` together, if there are any. So `born` is above `even`, and the two piles have different
middles. -/
theorem bright_more {n : ℕ} (w : Fin n → ℝ) [DecidablePred (bright w)] (h : ∃ i, bright w i) :
    ∑ i, (if bright w i then (1 / n : ℝ) else 0) < ∑ i, if bright w i then w i else 0 := by
  obtain ⟨i, hi⟩ := h
  have le : ∀ j, bright w j → (1 / n : ℝ) < w j := fun j hj => by have : 1 / (n : ℝ) + 1e-9 < w j := hj
                                                                  linarith
  refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
  · split_ifs with hj
    · exact (le j hj).le
    · exact le_rfl
  · rw [ite_eq_left hi, ite_eq_left hi]; exact le i hi

/-- **`log10` is that of the branch's weight**, the product of the weights of all its dots. `tally` counts the dots in each stretch, and no dot is in a stretch
without weight. -/
theorem log10_weight {n : ℕ} (w : Fin n → ℝ) (tally : Fin n → ℕ) (h : ∀ i, tally i ≠ 0 → 0 < w i) :
    ∑ i, (if tally i ≠ 0 then tally i * Real.logb 10 (w i) else 0) = Real.logb 10 (∏ i, w i ^ tally i) := by
  rw [Real.logb_prod]
  · refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [Real.logb_pow]
    · rw [not_not.1 hi]; simp
  · intro i _
    by_cases hi : tally i = 0
    · simp [hi]
    · exact pow_ne_zero _ (h i hi).ne'

/-! ### All branches together -/

section histories
variable {n : ℕ} (w : Fin n → ℝ) (b : Fin n → Prop) [DecidablePred b]

/-- **All the branches with `k` of `N` dots in the bright stretches**, each with the product of the weights of its dots, weigh `C(N, k) pᵏ rᴺ⁻ᵏ` together, `p`
being the weight of the bright stretches and `r` that of the others. A branch is a list of `N` stretches, one for each dot. -/
theorem histories (N k : ℕ) :
    ∑ f : Fin N → Fin n with #{i | b (f i)} = k, ∏ i, w (f i) = N.choose k * (∑ j with b j, w j) ^ k * (∑ j with ¬b j, w j) ^ (N - k) := by
  have e : ∀ S : Finset (Fin N), (∑ f : Fin N → Fin n with ({i | b (f i)} : Finset (Fin N)) = S, ∏ i, w (f i))
      = (∑ j with b j, w j) ^ #S * (∑ j with ¬b j, w j) ^ (N - #S) := by
    intro S
    have h := prod_univ_sum (fun i : Fin N => if i ∈ S then ({j | b j} : Finset (Fin n)) else ({j | ¬b j} : Finset (Fin n))) fun _ j => w j
    have t : (Fintype.piFinset fun i : Fin N => if i ∈ S then ({j | b j} : Finset (Fin n)) else ({j | ¬b j} : Finset (Fin n)))
        = ({f | ({i | b (f i)} : Finset (Fin N)) = S} : Finset (Fin N → Fin n)) := by
      ext f
      simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and, Finset.ext_iff]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ S <;> simp [hi]
    rw [← t, ← h]
    have : ∀ i : Fin N, (∑ j ∈ if i ∈ S then ({j | b j} : Finset (Fin n)) else ({j | ¬b j} : Finset (Fin n)), w j) = if i ∈ S then ∑ j with b j,
        w j else ∑ j with ¬b j, w j :=
      fun i => by split_ifs <;> rfl
    simp only [this]
    have c : #({x | x ∉ S} : Finset (Fin N)) = N - #S := by
      rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
    rw [prod_ite, prod_const, prod_const, c, filter_mem_eq_inter, univ_inter]
  have split : (∑ f : Fin N → Fin n with #{i | b (f i)} = k, ∏ i, w (f i))
      = ∑ S ∈ powersetCard k (univ : Finset (Fin N)), ∑ f : Fin N → Fin n with ({i | b (f i)} : Finset (Fin N)) = S, ∏ i, w (f i) := by
    rw [← sum_fiberwise_of_maps_to (g := fun f : Fin N → Fin n => ({i | b (f i)} : Finset (Fin N))) (t := powersetCard k univ)]
    · refine sum_congr rfl fun S hS => sum_congr ?_ fun _ _ => rfl
      ext f
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact (mem_powersetCard.1 hS).2
    · intro f hf
      exact mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hf).2⟩
  rw [split, sum_congr rfl fun S hS => by rw [e S, (mem_powersetCard.1 hS).2], sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Counted one each** there are `C(N, k) mᵏ (n - m)ᴺ⁻ᵏ` of them, with `m` bright stretches of `n`. -/
theorem histories_counted (N k : ℕ) :
    #{f : Fin N → Fin n | #{i | b (f i)} = k} = N.choose k * #{j | b j} ^ k * (n - #{j | b j}) ^ (N - k) := by
  have h := histories (fun _ => (1 : ℝ)) b N k
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at h
  have c : #{j | ¬b j} = n - #{j | b j} := by
    rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin]
  rw [← c]
  exact_mod_cast h

end histories

/-! ### The pile -/

/-- The chance of `k` out of `N`, each with the chance `p`. -/
noncomputable def chance (N : ℕ) (p : ℝ) (k : ℕ) : ℝ := N.choose k * p ^ k * (1 - p) ^ (N - k)

/-- `1e-16` of the code: the run ends once a value is no larger. -/
noncomputable def faint : ℝ := 1e-16

/-- The first loop of `pile`, from `k` down, with the value `v` at `k`. What it pushes, in that order. -/
noncomputable def down (N : ℕ) (odds : ℝ) : ℕ → ℝ → List ℝ
  | 0, _ => []
  | k + 1, v => if faint < v then v * ((k + 1) / ((N - (k + 1) + 1) * odds)) :: down N odds k (v * ((k + 1) / ((N - (k + 1) + 1) * odds))) else []

/-- The second loop, from `k = N - m` up. -/
noncomputable def up (N : ℕ) (odds : ℝ) : ℕ → ℝ → List ℝ
  | 0, _ => []
  | m + 1, v => if faint < v then v * ((m + 1) * odds / (N - (m + 1) + 1)) :: up N odds m (v * ((m + 1) * odds / (N - (m + 1) + 1))) else []

/-- The likeliest `k`, as the code finds it. -/
noncomputable def top (N : ℕ) (p : ℝ) : ℕ := min N ⌊(N + 1) * p⌋₊

/-- All values of `pile` before they are made to add up to 1, for `0 < p < 1`. The first one belongs to `k = first N p`. -/
noncomputable def raw (N : ℕ) (p : ℝ) : List ℝ := (down N (p / (1 - p)) (top N p) 1).reverse ++ 1 :: up N (p / (1 - p)) (N - top N p) 1

/-- `from` of `pile`. -/
noncomputable def first (N : ℕ) (p : ℝ) : ℕ := top N p - (down N (p / (1 - p)) (top N p) 1).length

/-- `chances` of `pile`. -/
noncomputable def pile (N : ℕ) (p : ℝ) : List ℝ := (raw N p).map (· / (raw N p).sum)

variable {N : ℕ} {p : ℝ}

theorem chance_pos (h0 : 0 < p) (h1 : p < 1) {k : ℕ} (hk : k ≤ N) : 0 < chance N p k := by
  have := sub_pos.2 h1
  have : (0 : ℝ) < N.choose k := by exact_mod_cast Nat.choose_pos hk
  rw [chance]; positivity

theorem chance_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) : 0 ≤ chance N p k := by
  have := sub_nonneg.2 h1
  rw [chance]; positivity

/-- Each value from its neighbour. -/
theorem chance_step (h0 : 0 < p) (h1 : p < 1) {k : ℕ} (hk : k < N) :
    chance N p k = chance N p (k + 1) * ((k + 1) / ((N - (k + 1) + 1) * (p / (1 - p)))) ∧ chance N p (k + 1) =
        chance N p k * ((N - k) * (p / (1 - p)) / (k + 1)) := by
  have h2 := sub_pos.2 h1
  have h3 : (0 : ℝ) < N - k := by rw [sub_pos]; exact_mod_cast hk
  have c : (N.choose (k + 1) : ℝ) * (k + 1) = N.choose k * (N - k) := by
    have := Nat.choose_succ_right_eq N k
    have h4 : ((N - k : ℕ) : ℝ) = N - k := by push_cast [Nat.cast_sub hk.le]; ring
    rw [← h4]; exact_mod_cast this
  have e : N - k = (N - (k + 1)) + 1 := by omega
  have key : chance N p (k + 1) * ((k + 1) * (1 - p)) = chance N p k * ((N - k) * p) := by
    rw [chance, chance, e]; linear_combination p ^ (k + 1) * (1 - p) ^ (N - (k + 1)) * (1 - p) * c
  constructor
  · rw [show (N : ℝ) - (k + 1) + 1 = N - k by ring]
    field_simp
    linear_combination -key
  · field_simp
    linear_combination key

theorem top_le : top N p ≤ N := min_le_left _ _

/-- Below the likeliest `k` the chances rise, and above it they fall. -/
theorem chance_up (h0 : 0 < p) (h1 : p < 1) {k : ℕ} (hk : k < top N p) : chance N p k ≤ chance N p (k + 1) := by
  have hN : k < N := hk.trans_le top_le
  have h2 := sub_pos.2 h1
  have h3 : (0 : ℝ) < N - k := by rw [sub_pos]; exact_mod_cast hN
  rw [(chance_step h0 h1 hN).1, show (N : ℝ) - (k + 1) + 1 = N - k by ring]
  refine mul_le_of_le_one_right (chance_pos h0 h1 hN).le ?_
  have : ((k + 1 : ℕ) : ℝ) ≤ (N + 1) * p := (Nat.cast_le.2 (hk.trans_le (min_le_right _ _))).trans (Nat.floor_le (by positivity))
  push_cast at this
  rw [div_le_one (by positivity), mul_div_assoc', le_div_iff₀ h2]
  nlinarith

theorem chance_down (h0 : 0 < p) (h1 : p < 1) {k : ℕ} (hk : top N p ≤ k) (hN : k < N) : chance N p (k + 1) ≤ chance N p k := by
  have h2 := sub_pos.2 h1
  rw [(chance_step h0 h1 hN).2]
  refine mul_le_of_le_one_right (chance_pos h0 h1 hN.le).le ?_
  have h4 : ⌊(N + 1) * p⌋₊ ≤ k := by
    rcases le_total N ⌊(N + 1) * p⌋₊ with h | h
    · rw [top, min_eq_left h] at hk; omega
    · rwa [top, min_eq_right h] at hk
  have : (N + 1) * p < k + 1 := by
    have := Nat.lt_floor_add_one ((N + 1 : ℝ) * p)
    have h5 : ((⌊(N + 1 : ℝ) * p⌋₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast h4
    linarith
  rw [div_le_one (by positivity), mul_div_assoc', div_le_iff₀ h2]
  nlinarith

theorem chance_le_top (h0 : 0 < p) (h1 : p < 1) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ top N p) : chance N p j ≤ chance N p k := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (chance_up h0 h1 (by omega))

theorem chance_from_top (h0 : 0 < p) (h1 : p < 1) {j k : ℕ} (hj : top N p ≤ j) (hjk : j ≤ k) (hk : k ≤ N) : chance N p k ≤ chance N p j := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk' ih => exact (chance_down h0 h1 (hj.trans hk') (by omega)).trans (ih (by omega))

/-- What the first loop pushes: the chances of the `k` below in turn, on the scale on which it began. If it ends before 0, the last one is no more than `1e-16`. -/
theorem down_eq (h0 : 0 < p) (h1 : p < 1) (r : ℝ) (k : ℕ) (hk : k ≤ N) : ∃ l ≤ k,
    down N (p / (1 - p)) k (r * chance N p k) = (List.range l).map (fun i => r * chance N p (k - 1 - i)) ∧ (l < k → r * chance N p (k - l) ≤ faint) := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp [down], by simp⟩
  | succ k ih =>
    rw [down]
    split_ifs with h
    · obtain ⟨l, hl, e, hf⟩ := ih (by omega)
      refine ⟨l + 1, by omega, ?_, fun h2 => ?_⟩
      · push_cast
        rw [mul_assoc, ← (chance_step h0 h1 (show k < N by omega)).1, e, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.sub_zero, List.cons.injEq, true_and]
        refine List.map_congr_left fun i _ => ?_
        rw [Function.comp_apply, show k - (i + 1) = k - 1 - i by omega]
      · rw [show k + 1 - (l + 1) = k - l by omega]; exact hf (by omega)
    · exact ⟨0, by omega, by simp, fun _ => by simpa using not_lt.1 h⟩

/-- And what the second one pushes. -/
theorem up_eq (h0 : 0 < p) (h1 : p < 1) (r : ℝ) (m : ℕ) (hm : m ≤ N) : ∃ l ≤ m,
    up N (p / (1 - p)) m (r * chance N p (N - m)) = (List.range l).map (fun i => r * chance N p (N - m + 1 + i)) ∧ (l < m → r * chance N p (N - m + l) ≤ faint) := by
  induction m with
  | zero => exact ⟨0, le_rfl, by simp [up], by simp⟩
  | succ m ih =>
    rw [up]
    split_ifs with h
    · obtain ⟨l, hl, e, hf⟩ := ih (by omega)
      have en : N - (m + 1) + 1 = N - m := by omega
      have c : ((N - (m + 1) : ℕ) : ℝ) = N - (m + 1) := by push_cast [Nat.cast_sub hm]; ring
      have s := (chance_step h0 h1 (show N - (m + 1) < N by omega)).2
      rw [en, c, show (N : ℝ) - (N - (m + 1)) = m + 1 by ring] at s
      refine ⟨l + 1, by omega, ?_, fun h2 => ?_⟩
      · rw [mul_assoc, ← s, e, List.range_succ_eq_map, List.map_cons, List.map_map, en]
        simp only [List.cons.injEq, true_and]
        refine List.map_congr_left fun i _ => ?_
        rw [Function.comp_apply, show N - m + (i + 1) = N - m + 1 + i by omega]
      · rw [show N - (m + 1) + (l + 1) = N - m + l by omega]; exact hf (by omega)
    · exact ⟨0, by omega, by simp, fun _ => by simpa using not_lt.1 h⟩

/-- The sum of the binomial chances that `pile` keeps. -/
noncomputable def kept (N : ℕ) (p : ℝ) : ℝ := ∑ i ∈ range (raw N p).length, chance N p (first N p + i)

theorem reverse_range (f : ℕ → ℝ) (l : ℕ) : ((List.range l).map f).reverse = (List.range l).map fun i => f (l - 1 - i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem list_sum (f : ℕ → ℝ) (l : ℕ) : ((List.range l).map f).sum = ∑ i ∈ range l, f i := by
  induction l with
  | zero => simp
  | succ l ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- What the two loops leave: a run of `k` that holds the likeliest one, and nothing outside it has more than `1e-16`. -/
theorem shape (h0 : 0 < p) (h1 : p < 1) :
    raw N p = (List.range (raw N p).length).map (fun i => (chance N p (top N p))⁻¹ * chance N p (first N p + i)) ∧ first N p ≤ top N p ∧
      top N p < first N p + (raw N p).length ∧ first N p + (raw N p).length ≤ N + 1 ∧ (∀ k < first N p, chance N p k ≤ faint) ∧
      ∀ k ≤ N, first N p + (raw N p).length ≤ k → chance N p k ≤ faint := by
  have ht : top N p ≤ N := top_le
  have c0 := chance_pos h0 h1 ht
  have cle : chance N p (top N p) ≤ 1 := by
    have h := (add_pow p (1 - p) N).symm
    rw [add_sub_cancel, one_pow] at h
    have e : ∀ k ∈ range (N + 1), p ^ k * (1 - p) ^ (N - k) * N.choose k = chance N p k := fun k _ => by rw [chance]; ring
    rw [sum_congr rfl e] at h
    rw [← h]
    exact single_le_sum (f := chance N p) (fun k _ => chance_nonneg h0.le h1.le k) (mem_range.2 (by omega))
  set r := (chance N p (top N p))⁻¹ with hr
  have r1 : r * chance N p (top N p) = 1 := inv_mul_cancel₀ c0.ne'
  obtain ⟨l, hl, e, hf⟩ := down_eq h0 h1 r (top N p) ht
  obtain ⟨m, hm, e', hf'⟩ := up_eq h0 h1 r (N - top N p) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self ht] at e' hf'
  rw [r1] at e e'
  have hfirst : first N p = top N p - l := by rw [first, e]; simp
  have hlen : (raw N p).length = l + (1 + m) := by simp [raw, e, e']; omega
  have small : ∀ {x}, 0 ≤ x → r * x ≤ faint → x ≤ faint := fun {x} hx h => by
    have : x ≤ r * x := le_mul_of_one_le_left hx ((one_le_inv₀ c0).2 cle)
    exact this.trans h
  refine ⟨?_, by omega, by omega, by omega, fun k hk => ?_, fun k hk hk' => ?_⟩
  · rw [hlen, raw, e, e', reverse_range, List.range_add, List.map_append, List.map_map, List.range_add, List.map_append, List.map_map, hfirst]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      rw [show top N p - 1 - (l - 1 - i) = top N p - l + i by have := List.mem_range.1 hi; omega]
    · rw [show List.range 1 = [0] from rfl, List.map_singleton, List.singleton_append, Function.comp_apply, show top N p - l + (l + 0) = top N p by omega, r1]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [Function.comp_apply, Function.comp_apply, show top N p - l + (l + (1 + i)) = top N p + 1 + i by omega]
  · exact (chance_le_top h0 h1 (by omega) (Nat.sub_le _ _)).trans (small (chance_nonneg h0.le h1.le _) (hf (by omega)))
  · exact (chance_from_top h0 h1 (by omega) (by omega) hk).trans (small (chance_nonneg h0.le h1.le (top N p + m)) (hf' (by omega)))

/-- **`pile` gives the binomial chances** of a run of `k`, starting at `from`, each divided by the sum of those in the run. -/
theorem pile_eq (h0 : 0 < p) (h1 : p < 1) : pile N p = (List.range (raw N p).length).map fun i => chance N p (first N p + i) / kept N p := by
  have h := (shape h0 h1 (N := N)).1
  have c := chance_pos h0 h1 (top_le (N := N) (p := p))
  have hs : (raw N p).sum = (chance N p (top N p))⁻¹ * kept N p := by
    conv_lhs => rw [h]
    rw [kept, mul_sum, list_sum]
  rw [pile, hs]
  conv_lhs => rw [h]
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, mul_div_mul_left _ _ (inv_ne_zero c.ne')]

theorem chance_whole (N : ℕ) (p : ℝ) : ∑ k ∈ range (N + 1), chance N p k = 1 := by
  have h := (add_pow p (1 - p) N).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  exact sum_congr rfl fun k _ => by rw [chance]; ring

theorem kept_eq : kept N p = ∑ k ∈ Ico (first N p) (first N p + (raw N p).length), chance N p k := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, kept]

/-- **What it leaves out** is at most `(N + 1) · 10⁻¹⁶` of the whole. -/
theorem pile_left (h0 : 0 < p) (h1 : p < 1) : 1 - (N + 1) * faint ≤ kept N p ∧ kept N p ≤ 1 := by
  obtain ⟨-, a, b, c, d, e⟩ := shape h0 h1 (N := N)
  have sub : Ico (first N p) (first N p + (raw N p).length) ⊆ range (N + 1) := fun k hk => by
    rw [mem_Ico] at hk; rw [mem_range]; omega
  have h := sum_sdiff (f := chance N p) sub
  rw [chance_whole, ← kept_eq] at h
  have out : ∑ k ∈ range (N + 1) \ Ico (first N p) (first N p + (raw N p).length), chance N p k ≤ (N + 1) * faint := by
    refine (sum_le_card_nsmul _ _ faint fun k hk => ?_).trans ?_
    · rw [mem_sdiff, mem_range, mem_Ico] at hk
      rcases Nat.lt_or_ge k (first N p) with h2 | h2
      · exact d k h2
      · exact e k (by omega) (by omega)
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by rw [faint]; norm_num)
      have := card_le_card (sdiff_subset (s := range (N + 1)) (t := Ico (first N p) (first N p + (raw N p).length)))
      rw [card_range] at this
      exact_mod_cast this
  have := sum_nonneg fun k (_ : k ∈ range (N + 1) \ Ico (first N p) (first N p + (raw N p).length)) => chance_nonneg h0.le h1.le (N := N) k
  constructor <;> linarith

/-- Where `p` is 0 or 1 the code gives one value, 1, at `k = 0` or `k = N`: all the others have no chance. -/
theorem pile_sure (N : ℕ) {k : ℕ} (hk : k ≤ N) : chance N 0 k = (if k = 0 then 1 else 0) ∧ chance N 1 k = if k = N then 1 else 0 := by
  constructor
  · by_cases h : k = 0 <;> simp [chance, h]
  · rcases hk.eq_or_lt with rfl | h
    · simp [chance]
    · rw [ite_eq_right h.ne, chance, sub_self, zero_pow (by omega), mul_zero]

/-! ### How many branches show Born's rule -/

/-- `within({ from, chances }, N, at, by)`. -/
noncomputable def within (start : ℕ) (chances : List ℝ) (N : ℕ) (at' by' : ℝ) : ℝ :=
  ∑ i ∈ range chances.length, if |((start + i : ℕ) : ℝ) / N - at'| ≤ by' + 1e-12 then chances.getD i 0 else 0

/-- Of a pile it is the share of what the pile holds with `k/N` that close. -/
theorem within_eq (h0 : 0 < p) (h1 : p < 1) (at' by' : ℝ) : within (first N p) (pile N p) N at' by'
    = (∑ k ∈ Ico (first N p) (first N p + (raw N p).length) with |((k : ℕ) : ℝ) / N - at'| ≤ by' + 1e-12, chance N p k) / kept N p := by
  rw [within, pile_eq h0 h1, List.length_map, List.length_range, sum_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  split_ifs
  · simp [List.getD, List.getElem?_range (mem_range.1 hi), div_eq_mul_inv]
  · rw [zero_mul]

/-- The mean of `(k/N - p)²` is `p(1 - p)/N`, so not much lies `d` or more away. -/
theorem far (h0 : 0 ≤ p) (h1 : p ≤ 1) (hN : 0 < N) {d : ℝ} (hd : 0 < d) {s : Finset ℕ} (hs : s ⊆ range (N + 1)) (h : ∀ k ∈ s, d ≤ |(k : ℝ) / N - p|) :
    ∑ k ∈ s, chance N p k ≤ p * (1 - p) / (N * d ^ 2) := by
  have v := bernstein.variance hN.ne' ⟨p, h0, h1⟩
  simp only [bernstein_apply, bernstein.z] at v
  rw [Fin.sum_univ_eq_sum_range (fun k => (p - k / N) ^ 2 * (N.choose k * p ^ k * (1 - p) ^ (N - k))) (N + 1)] at v
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← div_div, ← v, le_div_iff₀ (by positivity), sum_mul]
  refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset_of_nonneg hs fun k _ _ => mul_nonneg (sq_nonneg _) (chance_nonneg h0 h1 k))
  rw [mul_comm, chance]
  refine mul_le_mul_of_nonneg_right ?_ (chance_nonneg h0 h1 k)
  rw [← sq_abs (p - k / N), abs_sub_comm]
  exact pow_le_pow_left₀ hd.le (h k hk) 2

theorem in_range (h0 : 0 < p) (h1 : p < 1) : Ico (first N p) (first N p + (raw N p).length) ⊆ range (N + 1) := fun k hk => by
  have := (shape h0 h1 (N := N)).2.2.2.1
  rw [mem_Ico] at hk; rw [mem_range]; omega

/-- **Almost all of the weight is in branches that show Born's rule**: what lies further than `by` from it is at most `p(1 - p)/(N by²)`, but for the little
that `pile` leaves out. -/
theorem born_rule (h0 : 0 < p) (h1 : p < 1) (hN : 0 < N) (hs : (N + 1) * faint < 1) {by' : ℝ} (hb : 0 < by') :
    1 - p * (1 - p) / (N * by' ^ 2) / (1 - (N + 1) * faint) ≤ within (first N p) (pile N p) N p by' := by
  have hk := (pile_left h0 h1 (N := N)).1
  have k0 : 0 < kept N p := by linarith
  have h := sum_filter_add_sum_filter_not (Ico (first N p) (first N p + (raw N p).length)) (fun k => |(k : ℝ) / N - p| ≤ by' + 1e-12) (chance N p)
  rw [← kept_eq] at h
  have f := far h0.le h1.le hN hb ((filter_subset (fun k : ℕ => ¬|(k : ℝ) / N - p| ≤ by' + 1e-12) _).trans (in_range h0 h1 (N := N)))
    fun k hk => by have := not_le.1 (mem_filter.1 hk).2
                   linarith
  rw [within_eq h0 h1, sub_le_comm]
  have e : 1 - (∑ k ∈ Ico (first N p) (first N p + (raw N p).length) with |((k : ℕ) : ℝ) / N - p| ≤ by' + 1e-12, chance N p k) / kept N p
      = (∑ k ∈ Ico (first N p) (first N p + (raw N p).length) with ¬|((k : ℕ) : ℝ) / N - p| ≤ by' + 1e-12, chance N p k) / kept N p := by
    rw [eq_div_iff k0.ne', sub_mul, div_mul_cancel₀ _ k0.ne']; linarith
  have q : 0 ≤ p * (1 - p) := mul_nonneg h0.le (sub_nonneg.2 h1.le)
  rw [e]
  exact div_le_div₀ (by positivity) f (by linarith) hk

/-- **Counted one each, the branches pile up somewhere else.** `q` is then the share of stretches that are bright, and `p` what the wave gives them. If the two
are further apart than `by`, the share of the branches that show Born's rule goes to 0 as `1/N`. -/
theorem count_elsewhere {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (hN : 0 < N) (hs : (N + 1) * faint < 1) {by' : ℝ} (hb : by' + 1e-12 < |q - p|) :
    within (first N q) (pile N q) N p by' ≤ q * (1 - q) / (N * (|q - p| - (by' + 1e-12)) ^ 2) / (1 - (N + 1) * faint) := by
  have hk := (pile_left h0 h1 (N := N)).1
  have f := far h0.le h1.le hN (sub_pos.2 hb) ((filter_subset (fun k : ℕ => |(k : ℝ) / N - p| ≤ by' + 1e-12) _).trans (in_range h0 h1 (N := N)))
    fun k hk => by
      have := (mem_filter.1 hk).2
      have t := abs_sub_le q ((k : ℝ) / N) p
      rw [abs_sub_comm q ((k : ℝ) / N)] at t
      linarith
  rw [within_eq h0 h1]
  have := mul_nonneg h0.le (sub_nonneg.2 h1.le)
  exact div_le_div₀ (by positivity) f (by linarith) hk

end QMKitChecks.Branches
