/-
A few bosons or fermions on the levels of a harmonic trap along a line, as in demos/parts/fillings.js.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-!
# Atoms on levels at equal distances

The levels are `0, 1, 2, …` in units of `ħω`. A filling with `N` fermions is a strictly rising list of `N` levels, one with `N` bosons a list that never goes down.

* `staircase` : take `0, 1, …, N − 1` off the fermions' list, and what is left is a list for bosons. Each comes up exactly once. `staircase_energy` : the energy falls by
  `N(N − 1)/2`, whatever the list.
* `steps` : a list for bosons is a number `c` for each `k ≤ N`, the quanta that just the `k` highest atoms share, and any numbers will do. `steps_energy` : the energy is
  `Σ k·c`.
* `sum_bosons`, `sum_fermions` : so the sums over all fillings are `∏ 1/(1 − qᵏ)`, and the same times `q^{N(N−1)/2}`. That is why the two have one heat capacity.
* `chance_product` : the chance of a filling is the product of the chances `(1 − qᵏ) q^{kc}`, each by itself. `chance_whole`, `chance_mean` : these add up to 1, and the mean
  of `k·c` is `k qᵏ/(1 − qᵏ)`, which `heat` adds up.
* `draw_iff`, `draw_length` : the formula of `above` gives `c` for just that share of all the numbers from 0 to 1. `draw_mono` : cooling never makes it larger, so no atom rises.
-/

namespace QMKitChecks.TrapLine

open Finset

/-! ### The staircase -/

/-- The fermions' list for a list of bosons. -/
def raise {N : ℕ} (g : Fin N → ℕ) (i : Fin N) : ℕ := g i + i

lemma raise_strict {N : ℕ} {g : Fin N → ℕ} (h : Monotone g) : StrictMono (raise g) := fun i j hij => by
  have := h hij.le
  have : (i : ℕ) < j := hij
  unfold raise; omega

lemma step_le {N : ℕ} {f : Fin N → ℕ} (h : StrictMono f) (i : Fin N) : (i : ℕ) ≤ f i := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h1 := ih (by omega)
    have h2 : f ⟨i, by omega⟩ < f ⟨i + 1, hi⟩ := h (Fin.mk_lt_mk.2 (Nat.lt_succ_self i))
    simp only at h1 ⊢; omega

lemma lower_mono {N : ℕ} {f : Fin N → ℕ} (h : StrictMono f) : Monotone fun i => f i - i := by
  have key : ∀ (d : ℕ) (i j : Fin N), (j : ℕ) = i + d → f i + d ≤ f j := by
    intro d
    induction d with
    | zero => intro i j hij; rw [show j = i from Fin.ext (by omega)]; exact le_rfl
    | succ d ih =>
      intro i j hij
      have h1 := ih i ⟨i + d, by omega⟩ rfl
      have h2 : f ⟨i + d, by omega⟩ < f j := h (Fin.lt_def.2 (by simp only; omega))
      omega
  intro i j hij
  have h0 : (i : ℕ) ≤ j := hij
  have h1 := key (j - i) i j (by omega)
  have h2 := step_le h i
  simp only; omega

/-- **Fillings of fermions are fillings of bosons on a staircase.** -/
def staircase (N : ℕ) : {g : Fin N → ℕ // Monotone g} ≃ {f : Fin N → ℕ // StrictMono f} where
  toFun g := ⟨raise g.1, raise_strict g.2⟩
  invFun f := ⟨fun i => f.1 i - i, lower_mono f.2⟩
  left_inv g := Subtype.ext (funext fun i => by simp [raise])
  right_inv f := Subtype.ext (funext fun i => by
    have := step_le f.2 i
    simp only [raise]; omega)

/-- **The staircase costs `N(N − 1)/2`** in every filling. -/
theorem staircase_energy {N : ℕ} (g : {g : Fin N → ℕ // Monotone g}) : ∑ i, (staircase N g).1 i = ∑ i, g.1 i + N * (N - 1) / 2 := by
  change ∑ i, (g.1 i + (i : ℕ)) = _
  rw [sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i => i) N, sum_range_id]

/-! ### Steps -/

/-- The list whose `i`-th step up is `c i`. The step `i` is shared by the `N − i` atoms from there on. -/
def climb {N : ℕ} (c : Fin N → ℕ) (i : Fin N) : ℕ := ∑ j ∈ Iic i, c j

lemma climb_mono {N : ℕ} (c : Fin N → ℕ) : Monotone (climb c) := fun _ _ h => sum_le_sum_of_subset (Iic_subset_Iic.2 h)

lemma climb_zero {N : ℕ} (c : Fin (N + 1) → ℕ) : climb c 0 = c 0 := by
  have : (Iic (0 : Fin (N + 1))) = {0} := by ext j; simp
  rw [climb, this, sum_singleton]

lemma climb_succ {N : ℕ} (c : Fin (N + 1) → ℕ) (i : Fin N) : climb c i.succ = climb c i.castSucc + c i.succ := by
  have : Iic i.succ = insert i.succ (Iic i.castSucc) := by
    ext j
    simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  rw [climb, this, sum_insert (by simp [Fin.le_def]), add_comm, climb]

/-- **A filling of bosons is any choice of steps.** -/
def steps : (N : ℕ) → (Fin N → ℕ) ≃ {g : Fin N → ℕ // Monotone g}
  | 0 => ⟨fun c => ⟨c, fun i => i.elim0⟩, fun g => g.1, fun _ => rfl, fun _ => rfl⟩
  | N + 1 =>
    { toFun := fun c => ⟨climb c, climb_mono c⟩
      invFun := fun g => Fin.cons (g.1 0) fun i => g.1 i.succ - g.1 i.castSucc
      left_inv := fun c => by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [climb_zero]
        · simp [climb_succ]
      right_inv := fun g => by
        refine Subtype.ext (funext fun i => ?_)
        induction i using Fin.induction with
        | zero => simp [climb_zero]
        | succ i ih =>
          have h := g.2 (Fin.castSucc_lt_succ (i := i)).le
          simp only [climb_succ, Fin.cons_succ] at ih ⊢
          rw [ih]; omega }

lemma steps_apply {N : ℕ} (c : Fin N → ℕ) (i : Fin N) : (steps N c).1 i = climb c i := by
  cases N with
  | zero => exact i.elim0
  | succ N => rfl

/-- **The energy is `Σ k·c`**, with `k = N − i` the number of atoms that share the step `i`. -/
theorem steps_energy {N : ℕ} (c : Fin N → ℕ) : ∑ i, (steps N c).1 i = ∑ j : Fin N, (N - (j : ℕ)) * c j := by
  simp only [steps_apply, climb]
  rw [sum_comm' (t' := univ) (s' := fun j => Ici j) (by intro i j; simp)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const, Fin.card_Ici, smul_eq_mul]

/-! ### The sums over all fillings -/

/-- A sum over all lists of numbers of a product of powers is the product of the geometric series. -/
theorem hasSum_lists : ∀ {N : ℕ} {x : Fin N → ℝ}, (∀ i, 0 ≤ x i) → (∀ i, x i < 1) → HasSum (fun c : Fin N → ℕ => ∏ i, x i ^ c i) (∏ i, (1 - x i)⁻¹) := by
  intro N
  induction N with
  | zero =>
    intro x _ _
    have h := hasSum_unique fun c : Fin 0 → ℕ => ∏ i, x i ^ c i
    rw [univ_eq_empty, prod_empty] at h ⊢
    exact h
  | succ N ih =>
    intro x h0 h1
    have a := hasSum_geometric_of_lt_one (h0 0) (h1 0)
    have b := ih (x := fun i => x i.succ) (fun i => h0 _) fun i => h1 _
    have hs : Summable fun c : ℕ × (Fin N → ℕ) => x 0 ^ c.1 * ∏ i, x i.succ ^ c.2 i :=
      Summable.mul_of_nonneg (f := fun n : ℕ => x 0 ^ n) (g := fun c : Fin N → ℕ => ∏ i, x i.succ ^ c i) a.summable b.summable
        (fun n => pow_nonneg (h0 0) n) fun c => prod_nonneg fun i _ => pow_nonneg (h0 i.succ) (c i)
    have hab := HasSum.mul (f := fun n : ℕ => x 0 ^ n) (g := fun c : Fin N → ℕ => ∏ i, x i.succ ^ c i) a b hs
    rw [Fin.prod_univ_succ, ← (Fin.consEquiv fun _ : Fin (N + 1) => ℕ).hasSum_iff]
    have e : (fun c : Fin (N + 1) → ℕ => ∏ i, x i ^ c i) ∘ (Fin.consEquiv fun _ : Fin (N + 1) => ℕ) = fun c => x 0 ^ c.1 * ∏ i, x i.succ ^ c.2 i := by
      funext c
      rw [Function.comp_apply, Fin.prod_univ_succ]; rfl
    rw [e]; exact hab

variable {q : ℝ}

/-- **All fillings with `N` bosons**: `Σ q^E = ∏ 1/(1 − qᵏ)`, `k` from 1 to `N`. -/
theorem sum_bosons (N : ℕ) (h0 : 0 ≤ q) (h1 : q < 1) : HasSum (fun g : {g : Fin N → ℕ // Monotone g} => q ^ ∑ i, g.1 i) (∏ i : Fin N, (1 - q ^ (N - (i : ℕ)))⁻¹) := by
  have h := hasSum_lists (x := fun i : Fin N => q ^ (N - (i : ℕ))) (fun i => pow_nonneg h0 _) fun i => pow_lt_one₀ h0 h1 (by have := i.2; omega)
  rw [← (steps N).hasSum_iff]
  have e : (fun g : {g : Fin N → ℕ // Monotone g} => q ^ ∑ i, g.1 i) ∘ steps N = fun c => ∏ i : Fin N, (q ^ (N - (i : ℕ))) ^ c i := by
    funext c
    rw [Function.comp_apply, steps_energy, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i _ => pow_mul _ _ _
  rw [e]; exact h

/-- **All fillings with `N` fermions**: the same, times what the staircase costs. -/
theorem sum_fermions (N : ℕ) (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun f : {f : Fin N → ℕ // StrictMono f} => q ^ ∑ i, f.1 i) (q ^ (N * (N - 1) / 2) * ∏ i : Fin N, (1 - q ^ (N - (i : ℕ)))⁻¹) := by
  rw [← (staircase N).hasSum_iff]
  have e : (fun f : {f : Fin N → ℕ // StrictMono f} => q ^ ∑ i, f.1 i) ∘ staircase N = fun g => q ^ (N * (N - 1) / 2) * q ^ ∑ i, g.1 i := by
    funext g
    rw [Function.comp_apply, staircase_energy, pow_add, mul_comm]
  rw [e]; exact (sum_bosons N h0 h1).mul_left _

/-! ### The chance of a filling, and how it is drawn -/

/-- The chance of `c` quanta that `k` atoms share, where `x = qᵏ`. -/
noncomputable def chance (x : ℝ) (c : ℕ) : ℝ := (1 - x) * x ^ c

/-- **Each step by itself**: `q^E` over the sum of all of them is the product of the chances of its steps. -/
theorem chance_product {N : ℕ} (c : Fin N → ℕ) : q ^ (∑ i, (steps N c).1 i) / ∏ i : Fin N, (1 - q ^ (N - (i : ℕ)))⁻¹ = ∏ i : Fin N, chance (q ^ (N - (i : ℕ))) (c i) := by
  simp only [chance]
  rw [steps_energy, ← prod_pow_eq_pow_sum, prod_mul_distrib, prod_inv_distrib, div_inv_eq_mul, mul_comm]
  congr 1
  exact prod_congr rfl fun i _ => pow_mul _ _ _

theorem chance_whole {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : HasSum (chance x) 1 := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - x)
  rwa [mul_inv_cancel₀ (by linarith)] at h
theorem chance_mean {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ∑' c : ℕ, (c : ℝ) * chance x c = x / (1 - x) := by
  have hn : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have h : ∀ c : ℕ, (c : ℝ) * chance x c = (1 - x) * (c * x ^ c) := fun c => by rw [chance]; ring
  have h2 : 1 - x ≠ 0 := by linarith
  rw [tsum_congr h, tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hn]
  field_simp

/-- What `above` makes of the number `u` from 0 to 1, for `k` atoms. -/
noncomputable def draw (q : ℝ) (k : ℕ) (u : ℝ) : ℕ := ⌊Real.log (1 - u) / (k * Real.log q)⌋₊

/-- **The number drawn is `c` for the `u` between `1 − q^{kc}` and `1 − q^{k(c + 1)}`.** -/
theorem draw_iff {k : ℕ} (hk : 0 < k) (h0 : 0 < q) (h1 : q < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (c : ℕ) :
    draw q k u = c ↔ 1 - (q ^ k) ^ c ≤ u ∧ u < 1 - (q ^ k) ^ (c + 1) := by
  have hl : (k : ℝ) * Real.log q < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hk) (Real.log_neg h0 h1)
  have hu : 0 < 1 - u := by linarith
  have hx : 0 < q ^ k := pow_pos h0 k
  have hpow : ∀ m : ℕ, Real.log ((q ^ k) ^ m) = m * (k * Real.log q) := fun m => by rw [Real.log_pow, Real.log_pow]
  have hnn : 0 ≤ Real.log (1 - u) / (k * Real.log q) := div_nonneg_of_nonpos (Real.log_nonpos hu.le (by linarith)) hl.le
  rw [draw, Nat.floor_eq_iff hnn, le_div_iff_of_neg hl, div_lt_iff_of_neg hl]
  have e : ((c : ℝ) + 1) * (k * Real.log q) = Real.log ((q ^ k) ^ (c + 1)) := by rw [hpow]; push_cast; ring
  rw [e, ← hpow, Real.log_le_log_iff hu (pow_pos hx c), Real.log_lt_log_iff (pow_pos hx _) hu]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-- **So `c` comes up with its chance**: these `u` are as many as that. -/
theorem draw_length (k c : ℕ) : (1 - (q ^ k) ^ (c + 1)) - (1 - (q ^ k) ^ c) = chance (q ^ k) c := by rw [chance, pow_succ]; ring

/-- **Colder, the same `u` gives no more quanta.** -/
theorem draw_mono {k : ℕ} (hk : 0 < k) {p : ℝ} (h0 : 0 < p) (h : p ≤ q) (h1 : q < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : draw p k u ≤ draw q k u := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hq := Real.log_neg (h0.trans_le h) h1
  have hle := Real.log_le_log h0 h
  have hu := Real.log_nonpos (by linarith : (0 : ℝ) ≤ 1 - u) (by linarith)
  refine Nat.floor_le_floor ?_
  rw [← neg_div_neg_eq, ← neg_div_neg_eq (Real.log (1 - u)) (k * Real.log q)]
  exact div_le_div_of_nonneg_left (by linarith) (by nlinarith) (by nlinarith)

end QMKitChecks.TrapLine
