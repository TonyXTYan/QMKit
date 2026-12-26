/-
Bosons and fermions on levels: how full a level is, the filling of least energy, and the limit in which the two are alike.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Bose's and Fermi's statistics

One level in touch with a large gas: `x = (E − μ)/kT`, and each atom in the level costs a factor `e^{−x}`. A fermion is there or not. Bosons can be there in any number.

* `fermi_mean`, `bose_mean` : the mean numbers are `1/(e^x + 1)` and `1/(e^x − 1)`.
* `fermi_level` : with any number of levels, and a sum over all fillings with at most one atom in each, the mean of every level is still `1/(e^x + 1)`.
* `fermi_lt_one`, `bose_unbounded` : a level never holds more than one fermion on average, and bosons without limit as `x` goes to 0.
* `fermi_step_below`, `fermi_step_above` : as the temperature goes to 0 the levels below `μ` get full and those above it empty.
* `fermi_lt_classical`, `classical_lt_bose`, `alike` : both are the classical `e^{−x}` in the limit of a thin or warm gas, one from below and one from above. The share by
  which they differ from it is their own mean number.
* `lowest_filling`, `lowest_unique` : of all ways to put `N` fermions on levels in rising order, one in each of the lowest `N` has the least energy, and if no two levels are
  equal no other way has it. `bosons_lowest` : for bosons it is all of them in the lowest level.
* `free_energy_least`, `free_energy_unique` : `1/(e^x + 1)` is also where energy less temperature times entropy is least, and nowhere else.
-/

namespace QMKitChecks.Statistics

open Real Finset Filter Topology

/-- The mean number of fermions in a level at `x = (E − μ)/kT`. -/
noncomputable def fermi (x : ℝ) : ℝ := 1 / (exp x + 1)
/-- The mean number of bosons, for `x > 0`. -/
noncomputable def bose (x : ℝ) : ℝ := 1 / (exp x - 1)

/-! ### One level -/

/-- **Fermi's mean number**, from the weights `1` and `e^{−x}` of an empty and a full level. -/
theorem fermi_mean (x : ℝ) : (∑ n ∈ range 2, (n : ℝ) * exp (-x) ^ n) / ∑ n ∈ range 2, exp (-x) ^ n = fermi x := by
  have h := exp_pos x
  simp only [sum_range_succ, sum_range_zero, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, fermi, exp_neg]
  field_simp
  ring

/-- **Bose's mean number**, from the weights `e^{−nx}` of a level with `n` atoms, `n = 0, 1, 2, …`. -/
theorem bose_mean {x : ℝ} (hx : 0 < x) : (∑' n : ℕ, (n : ℝ) * exp (-x) ^ n) / ∑' n : ℕ, exp (-x) ^ n = bose x := by
  have h1 : exp (-x) < 1 := exp_lt_one_iff.2 (by linarith)
  have h0 := exp_pos (-x)
  have hn : ‖exp (-x)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos h0]
  have h2 : 1 < exp x := one_lt_exp_iff.2 hx
  rw [tsum_coe_mul_geometric_of_norm_lt_one hn, tsum_geometric_of_lt_one h0.le h1, bose, exp_neg]
  have h3 : exp x - 1 ≠ 0 := by linarith
  have h4 : exp x ≠ 0 := (exp_pos x).ne'
  have h5 : 1 - (exp x)⁻¹ ≠ 0 := by
    rw [exp_neg] at h1; linarith
  field_simp

theorem fermi_pos (x : ℝ) : 0 < fermi x := by unfold fermi; positivity
/-- **Never more than one fermion in a level.** -/
theorem fermi_lt_one (x : ℝ) : fermi x < 1 := by
  have := exp_pos x
  rw [fermi, div_lt_one (by linarith)]; linarith
theorem bose_pos {x : ℝ} (hx : 0 < x) : 0 < bose x := by
  have : 1 < exp x := one_lt_exp_iff.2 hx
  unfold bose; exact one_div_pos.2 (by linarith)

/-- **Bosons crowd without limit** as `μ` comes up to the level. -/
theorem bose_unbounded : Tendsto bose (𝓝[>] 0) atTop := by
  have h : Tendsto (fun x : ℝ => exp x - 1) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => exp x - 1) (𝓝 0) (𝓝 (exp 0 - 1)) := (continuous_exp.sub continuous_const).tendsto 0
      rw [exp_zero, sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : 1 < exp x := one_lt_exp_iff.2 hx
      simpa using this
  refine (tendsto_inv_nhdsGT_zero.comp h).congr fun x => ?_
  rw [Function.comp_apply, bose, one_div]

/-! ### The classical limit -/

/-- What a fermion's mean number lacks of the classical one is that number times the classical one. -/
theorem classical_sub_fermi (x : ℝ) : exp (-x) - fermi x = exp (-x) * fermi x := by
  have := exp_pos x
  rw [fermi, exp_neg]; field_simp; ring
/-- And a boson's is above it by its own mean number times the classical one. -/
theorem bose_sub_classical {x : ℝ} (hx : 0 < x) : bose x - exp (-x) = exp (-x) * bose x := by
  have h : 1 < exp x := one_lt_exp_iff.2 hx
  have h3 : exp x - 1 ≠ 0 := by linarith
  rw [bose, exp_neg]; field_simp; ring
theorem fermi_lt_classical (x : ℝ) : fermi x < exp (-x) := by
  have := classical_sub_fermi x
  have := mul_pos (exp_pos (-x)) (fermi_pos x)
  linarith
theorem classical_lt_bose {x : ℝ} (hx : 0 < x) : exp (-x) < bose x := by
  have := bose_sub_classical hx
  have := mul_pos (exp_pos (-x)) (bose_pos hx)
  linarith
/-- **Thin or warm enough, the two are alike**: each over the classical number tends to 1. -/
theorem alike : Tendsto (fun x => fermi x / exp (-x)) atTop (𝓝 1) ∧ Tendsto (fun x => bose x / exp (-x)) atTop (𝓝 1) := by
  have he : Tendsto (fun x : ℝ => exp (-x)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
  constructor
  · have h : (fun x => fermi x / exp (-x)) = fun x => 1 / (1 + exp (-x)) := by
      funext x; have := exp_pos x; rw [fermi, exp_neg]; field_simp
    rw [h]
    have := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.add he) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    rwa [add_zero, div_one] at this
  · have h : (fun x => bose x / exp (-x)) =ᶠ[atTop] fun x => 1 / (1 - exp (-x)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      have h : 1 < exp x := one_lt_exp_iff.2 hx
      have h3 : exp x - 1 ≠ 0 := by linarith
      rw [bose, exp_neg]
      have h5 : 1 - (exp x)⁻¹ ≠ 0 := by
        have := inv_lt_one_of_one_lt₀ h; linarith
      field_simp
    refine Tendsto.congr' h.symm ?_
    have := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_const_nhds.sub he) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rwa [sub_zero, div_one] at this

/-! ### The step at absolute zero -/

/-- **A level below `μ` gets full as the temperature goes to 0.** -/
theorem fermi_step_below {E μ : ℝ} (h : E < μ) : Tendsto (fun T => fermi ((E - μ) / T)) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun T : ℝ => (E - μ) / T) (𝓝[>] 0) atBot := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.2 h)
  have h2 := (tendsto_exp_atBot.comp h1).add_const 1
  simpa [fermi, Function.comp_def] using h2.inv₀ (by norm_num)
/-- **And one above it empty.** -/
theorem fermi_step_above {E μ : ℝ} (h : μ < E) : Tendsto (fun T => fermi ((E - μ) / T)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => (E - μ) / T) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (sub_pos.2 h)
  have h2 := tendsto_atTop_add_const_right _ (1 : ℝ) (tendsto_exp_atTop.comp h1)
  refine h2.inv_tendsto_atTop.congr fun T => ?_
  rw [Pi.inv_apply, Function.comp_apply, fermi, one_div]

/-! ### Many levels -/

/-- **With any set `L` of levels, each fermion's level goes by itself.** The sum over all fillings `S` with at most one atom in each level, of the weight of `S` if `i` is
in it, over the sum of all weights, is `1/(e^x + 1)`. -/
theorem fermi_level {ι : Type*} [DecidableEq ι] (L : Finset ι) (x : ι → ℝ) {i : ι} (hi : i ∈ L) :
    (∑ S ∈ L.powerset with i ∈ S, ∏ j ∈ S, exp (-x j)) / ∑ S ∈ L.powerset, ∏ j ∈ S, exp (-x j) = fermi (x i) := by
  have hall : ∀ M : Finset ι, ∑ S ∈ M.powerset, ∏ j ∈ S, exp (-x j) = ∏ j ∈ M, (1 + exp (-x j)) := fun M => (prod_one_add M).symm
  have hni : i ∉ L.erase i := notMem_erase i L
  have hin : ∑ S ∈ L.powerset with i ∈ S, ∏ j ∈ S, exp (-x j) = exp (-x i) * ∏ j ∈ L.erase i, (1 + exp (-x j)) := by
    rw [← hall, mul_sum]
    refine sum_nbij' (fun S => S.erase i) (fun S => insert i S) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_filter, mem_powerset] at hS
      exact mem_powerset.2 (erase_subset_erase i hS.1)
    · intro S hS
      rw [mem_powerset] at hS
      exact mem_filter.2 ⟨mem_powerset.2 (insert_subset hi (hS.trans (erase_subset i L))), mem_insert_self i S⟩
    · intro S hS; exact insert_erase (mem_filter.1 hS).2
    · intro S hS; exact erase_insert fun h => hni (mem_powerset.1 hS h)
    · intro S hS; exact (mul_prod_erase S (fun j => exp (-x j)) (mem_filter.1 hS).2).symm
  have hpos : 0 < ∏ j ∈ L.erase i, (1 + exp (-x j)) := prod_pos fun j _ => by positivity
  rw [hin, hall, ← mul_prod_erase L _ hi, fermi, exp_neg]
  have := exp_pos (x i)
  field_simp

/-! ### The filling of least energy -/

/-- **One fermion in each of the lowest levels has the least energy** of all ways to put as many on levels in rising order. -/
theorem lowest_filling {E : ℕ → ℝ} (hE : Monotone E) (S : Finset ℕ) : ∑ i ∈ range S.card, E i ≤ ∑ i ∈ S, E i := by
  set R := range S.card
  have hc : (R \ S).card = (S \ R).card := by
    have h1 := card_sdiff_add_card_inter R S
    have h2 := card_sdiff_add_card_inter S R
    rw [inter_comm] at h2
    have h3 : R.card = S.card := card_range _
    omega
  have h1 : ∑ i ∈ R \ S, E i ≤ (R \ S).card • E S.card := sum_le_card_nsmul _ _ _ fun i hi => hE (mem_range.1 (mem_sdiff.1 hi).1).le
  have h2 : (S \ R).card • E S.card ≤ ∑ i ∈ S \ R, E i := card_nsmul_le_sum _ _ _ fun i hi => hE (by simpa [R] using (mem_sdiff.1 hi).2)
  have h3 := sum_inter_add_sum_sdiff R S E
  have h4 := sum_inter_add_sum_sdiff S R E
  rw [inter_comm] at h4
  rw [hc] at h1
  linarith

/-- **And if no two levels are equal it is the only one.** -/
theorem lowest_unique {E : ℕ → ℝ} (hE : StrictMono E) {S : Finset ℕ} (h : ∑ i ∈ S, E i = ∑ i ∈ range S.card, E i) : S = range S.card := by
  set R := range S.card with hR
  have h0 : R.card = S.card := card_range _
  by_contra hne
  have hsub : (R \ S).Nonempty := by
    rw [sdiff_nonempty]
    exact fun hs => hne (eq_of_subset_of_card_le hs h0.ge).symm
  have hc : (R \ S).card = (S \ R).card := by
    have h1 := card_sdiff_add_card_inter R S
    have h2 := card_sdiff_add_card_inter S R
    rw [inter_comm] at h2
    omega
  have h1 : ∑ i ∈ R \ S, E i < (R \ S).card • E S.card := by
    rw [← sum_const]
    exact sum_lt_sum_of_nonempty hsub fun i hi => hE (mem_range.1 (mem_sdiff.1 hi).1)
  have h2 : (S \ R).card • E S.card ≤ ∑ i ∈ S \ R, E i := card_nsmul_le_sum _ _ _ fun i hi => hE.monotone (by simpa [R] using (mem_sdiff.1 hi).2)
  have h3 := sum_inter_add_sum_sdiff R S E
  have h4 := sum_inter_add_sum_sdiff S R E
  rw [inter_comm] at h4
  rw [hc] at h1
  linarith

/-- For bosons, who may share, the least is all of them in the lowest level. -/
theorem bosons_lowest {E : ℕ → ℝ} (hE : Monotone E) {N : ℕ} (level : Fin N → ℕ) : N * E 0 ≤ ∑ i, E (level i) := by
  have h := card_nsmul_le_sum univ (fun i => E (level i)) (E 0) fun i _ => hE (Nat.zero_le _)
  simpa using h

/-! ### The least free energy -/

/-- A level's energy less `kT` times its entropy, over `kT`, if it holds a fermion with the chance `n`. -/
noncomputable def free (x n : ℝ) : ℝ := n * x + n * log n + (1 - n) * log (1 - n)

private lemma free_gap {x n : ℝ} (h0 : 0 < n) (h1 : n < 1) :
    free x n + log (1 + exp (-x)) = n * log (n / fermi x) + (1 - n) * log ((1 - n) / (1 - fermi x)) := by
  have he := exp_pos x
  have hf : fermi x = exp (-x) / (1 + exp (-x)) := by rw [fermi, exp_neg]; field_simp
  have hg : 1 - fermi x = 1 / (1 + exp (-x)) := by rw [hf]; field_simp; ring
  have hp : 0 < 1 + exp (-x) := by positivity
  rw [hg, hf, log_div h0.ne' (by positivity), log_div (exp_pos _).ne' hp.ne', log_exp, log_div (by linarith) (by positivity), log_div one_ne_zero hp.ne', log_one, free]
  ring

private lemma gap_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : a - b ≤ a * log (a / b) := by
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  rw [log_div ha.ne' hb.ne']
  have h2 := mul_le_mul_of_nonneg_left h ha.le
  have h3 : a * (b / a - 1) = b - a := by field_simp
  rw [h3] at h2
  linarith

/-- **No chance gives less free energy than Fermi's**, which gives `−log(1 + e^{−x})`. -/
theorem free_energy_least (x : ℝ) {n : ℝ} (h0 : 0 < n) (h1 : n < 1) : free x (fermi x) = -log (1 + exp (-x)) ∧ free x (fermi x) ≤ free x n := by
  have hf := fermi_pos x
  have hg := fermi_lt_one x
  have e : free x (fermi x) = -log (1 + exp (-x)) := by
    have h := free_gap (x := x) hf hg
    rw [div_self hf.ne', div_self (by linarith), log_one, mul_zero, mul_zero] at h
    linarith
  refine ⟨e, ?_⟩
  have h := free_gap (x := x) h0 h1
  have a := gap_ge h0 hf
  have b := gap_ge (a := 1 - n) (b := 1 - fermi x) (by linarith) (by linarith)
  linarith

/-- **And every other chance gives more.** -/
theorem free_energy_unique (x : ℝ) {n : ℝ} (h0 : 0 < n) (h1 : n < 1) (h : free x n = free x (fermi x)) : n = fermi x := by
  have hf := fermi_pos x
  by_contra hne
  have e := (free_energy_least x h0 h1).1
  have g := free_gap (x := x) h0 h1
  have b := gap_ge (a := 1 - n) (b := 1 - fermi x) (by linarith) (by linarith [fermi_lt_one x])
  have hr : fermi x / n ≠ 1 := fun hr => hne ((div_eq_one_iff_eq h0.ne').1 hr).symm
  have a := log_lt_sub_one_of_pos (div_pos hf h0) hr
  rw [log_div hf.ne' h0.ne'] at a
  have a2 := mul_lt_mul_of_pos_left a h0
  have a3 : n * (fermi x / n - 1) = fermi x - n := by field_simp
  rw [a3] at a2
  rw [log_div h0.ne' hf.ne'] at g
  linarith

end QMKitChecks.Statistics
