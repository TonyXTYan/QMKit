/-
The two other users of the power series of `Series.lean`: `Chain.evolve` in `hubbard` and `spin.evolve`, each with the matrix that its loop applies.
-/
import QMKitChecks.Series
import QMKitChecks.SpinTwist

/-!
# `Chain.evolve` and `spin.evolve`

* `hop_eq`, `rowsum_hop` : the hops of a chain are a matrix, and the code's `rate` is no less than its largest row sum.
* `chain_error` : `Chain.evolve` is `e^{-iHT/ħ}ψ` to about `N√n · 10⁻¹⁶`, in `N` parts on `n` states. That each hop has one back as strong is asked for here.
* `act_eq` : the three bands of `spin.evolve` are `Σ field_a J_a + Σ twist_ab J_a J_b`, for any spin and any symmetric twist.
* `spinEvolve_error` : `spin.evolve` is `e^{-iHt}ψ` to `2 · 10⁻¹²` of its length over the 100000 radians that it takes at most.
-/

namespace QMKitChecks.Series

open NormedSpace Finset Matrix WithLp
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [local instance] matrixReal matrixRat matrixComplete

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The chain of `hubbard` -/

section Chain
variable {κ : Type*} [Fintype κ] (levels : ι → ℝ) (into from' : κ → ι) (by' : κ → ℝ)

/-- `_act`: the levels, less every hop, which brings what is at `from` to `into` with the factor `by`, which has the `J` in it here. -/
noncomputable def hop (ψ : ι → ℂ) (i : ι) : ℂ := levels i * ψ i - ∑ h, if into h = i then by' h * ψ (from' h) else 0

/-- Its matrix. -/
noncomputable def hopM : Matrix ι ι ℂ := diagonal (fun i => (levels i : ℂ)) - ∑ h, Matrix.single (into h) (from' h) (by' h : ℂ)

lemma hop_eq (ψ : ι → ℂ) : hop levels into from' by' ψ = hopM levels into from' by' *ᵥ ψ := by
  funext i
  rw [hop, hopM, sub_mulVec, sum_mulVec, Pi.sub_apply, mulVec_diagonal, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Matrix.single_mulVec]
  by_cases e : into h = i
  · subst e; simp
  · simp [e, Function.update_of_ne (Ne.symm e)]

omit [Fintype ι] in
/-- It is Hermitian, because every hop has one back that is as strong: `√(n_j (n_i + 1))` there, and the same from the other end. -/
lemma hopM_hermitian (back : κ ≃ κ) (h1 : ∀ h, into (back h) = from' h) (h2 : ∀ h, from' (back h) = into h) (h3 : ∀ h, by' (back h) = by' h) :
    (hopM levels into from' by').IsHermitian := by
  rw [IsHermitian, hopM, conjTranspose_sub, diagonal_conjTranspose, conjTranspose_sum]
  have e1 : (diagonal (star fun i => (levels i : ℂ)) : Matrix ι ι ℂ) = diagonal fun i => (levels i : ℂ) := by
    congr 1
  rw [e1, ← Equiv.sum_comp back]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [conjTranspose_single, h1, h2, h3]; simp

/-- The code's `rate·ħ`, `max(|levels| + Σ J·by)` over the states, is no less than the largest row sum. -/
lemma rowsum_hop (hb : ∀ h, 0 ≤ by' h) : rowsum (hopM levels into from' by') ≤ ⨆ i, (|levels i| + ∑ h, if into h = i then by' h else 0) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [rowsum]
  refine ciSup_mono (Set.finite_range _).bddAbove fun i => ?_
  have h1 : ∀ j, ‖hopM levels into from' by' i j‖ ≤ (if i = j then |levels i| else 0) + ∑ h, if into h = i ∧ from' h = j then by' h else 0 := by
    intro j
    rw [hopM, Matrix.sub_apply, Matrix.sum_apply]
    refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_sum_le_of_le _ fun h _ => ?_))
    · rw [diagonal_apply]; split_ifs <;> simp
    · rw [Matrix.single_apply]; split_ifs <;> simp [abs_of_nonneg (hb h)]
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), Finset.sum_comm]
  refine add_le_add le_rfl (Finset.sum_le_sum fun h _ => ?_)
  by_cases e : into h = i <;> simp [e]

/-- **`Chain.evolve` over a time `T = until - now`**, with its middle `m` out of the levels: `e^{-iHT/ħ}ψ` to `(1 + 10⁻¹⁶√n)^N - 1` of its length, in `N` parts. -/
theorem chain_error (hb : ∀ h, 0 ≤ by' h) (back : κ ≃ κ) (h1 : ∀ h, into (back h) = from' h) (h2 : ∀ h, from' (back h) = into h)
    (h3 : ∀ h, by' (back h) = by' h) (m T : ℝ) {hbar : ℝ} (hbar0 : 0 < hbar) (hn : √(Fintype.card ι) ≤ 1e15) (ψ : ι → ℂ) :
    let rate := (⨆ i, (|levels i - m| + ∑ h, if into h = i then by' h else 0)) / hbar
    let N := ⌈rate * |T| / 3⌉₊
    len (byParts (hopM levels into from' by') m (T / hbar) N ψ - exp ((-(Complex.I * (T / hbar : ℝ))) • hopM levels into from' by') *ᵥ ψ)
      ≤ ((1 + 1e-16 * √(Fintype.card ι)) ^ N - 1) * len ψ := by
  intro rate N
  refine byParts_error (hopM_hermitian levels into from' by' back h1 h2 h3) m _ ?_ hn ψ
  have e : hopM levels into from' by' - (m : ℂ) • 1 = hopM (fun i => levels i - m) into from' by' := by
    ext i j; simp only [hopM, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring
  rw [e]
  refine le_trans ?_ (parts_enough (a := rate * |T|) (r := 3) (by norm_num)).1
  rw [abs_div, abs_of_pos hbar0]
  calc _ ≤ (⨆ i, (|levels i - m| + ∑ h, if into h = i then by' h else 0)) * (|T| / hbar) :=
        mul_le_mul_of_nonneg_right (rowsum_hop (fun i => levels i - m) into from' by' hb) (by positivity)
    _ = _ := by simp only [rate]; ring

end Chain

/-! ### `spin.evolve` -/

section Spin
open Twist (ladder height upward downward turned vec J)

variable (n : ℕ) (b : Fin 3 → ℝ) (x : Fin 3 → Fin 3 → ℝ)

/-- `flat` of `spin.evolve`, before its middle is taken out: what stands on the diagonal. -/
noncomputable def flat (k : ℕ) : ℝ :=
  x 2 2 * height n k ^ 2 + (x 0 0 + x 1 1) / 2 * (n / 2 * (n / 2 + 1) - height n k ^ 2) + b 2 * height n k

/-- `one`: what joins a state to the next. -/
noncomputable def one (k : ℕ) : ℂ := ladder n k * ((b 0 - b 1 * Complex.I) + (x 0 2 - x 1 2 * Complex.I) * (2 * height n (k + 1) + 1)) / 2

/-- `two`: what joins it to the one after that. -/
noncomputable def two (k : ℕ) : ℂ := ladder n k * ladder n (k + 1) * ((x 0 0 - x 1 1) - 2 * x 0 1 * Complex.I) / 4

/-- What a turn of the inner loop does to the states before the factor: `new` in the code. -/
noncomputable def act (ψ : ℕ → ℂ) (k : ℕ) : ℂ :=
  flat n b x k * ψ k + (if k < n then one n b x k * ψ (k + 1) else 0) + (if 1 ≤ k then conj (one n b x (k - 1)) * ψ (k - 1) else 0)
    + (if k + 1 < n then two n x k * ψ (k + 2) else 0) + (if 2 ≤ k then conj (two n x (k - 2)) * ψ (k - 2) else 0)

/-- `H = Σ field_a J_a + Σ twist_ab J_a J_b`. -/
noncomputable def spinH : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ∑ i, (b i : ℂ) • J n i + ∑ i, ∑ j, (x i j : ℂ) • (J n i * J n j)

lemma ladder_mul {k : ℕ} (h : k ≤ n) : (ladder n k : ℂ) * ladder n k = (k + 1) * (n - k) := by
  have := Twist.ladder_sq h
  rw [pow_two] at this
  exact_mod_cast this

lemma twice (ψ : ℕ → ℂ) (i j : Fin 3) (a : Fin (n + 1)) : ((J n i * J n j) *ᵥ vec n ψ) a = turned n (turned n ψ j) i a := by
  rw [Twist.turned_eq, ← mulVec_mulVec]
  congr 2
  funext c
  exact (Twist.turned_eq n ψ j c).symm

lemma up_eq (ψ : ℕ → ℂ) {k : ℕ} (h : k ≤ n) : upward n ψ k = ladder n k * ψ (k + 1) := by
  rw [upward]; split_ifs with h1
  · rfl
  · have : k = n := by omega
    simp [this, ladder]

lemma up_up (ψ : ℕ → ℂ) {k : ℕ} (h : k ≤ n) : upward n (upward n ψ) k = ladder n k * ladder n (k + 1) * ψ (k + 2) := by
  rw [up_eq n _ h]
  rcases h.eq_or_lt with h1 | h1
  · simp [h1, ladder]
  · rw [up_eq n _ (by omega)]; ring

lemma up_down (ψ : ℕ → ℂ) {k : ℕ} (h : k ≤ n) : upward n (downward n ψ) k = (k + 1) * (n - k) * ψ k := by
  rw [up_eq n _ h, downward, ite_eq_right (by omega), Nat.add_sub_cancel, ← mul_assoc, ladder_mul n h]

lemma down_up (ψ : ℕ → ℂ) {k : ℕ} (h : k ≤ n) : downward n (upward n ψ) k = k * (n - k + 1) * ψ k := by
  rw [downward]
  rcases k with _ | k
  · simp
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel, up_eq n _ (by omega), ← mul_assoc, ladder_mul n (by omega)]; push_cast; ring

lemma conj_one (k : ℕ) : conj (one n b x k) = ladder n k * ((b 0 + b 1 * Complex.I) + (x 0 2 + x 1 2 * Complex.I) * (2 * height n (k + 1) + 1)) / 2 := by
  simp only [one, map_div₀, map_mul, map_add, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_one]; ring

lemma conj_two (k : ℕ) : conj (two n x k) = ladder n k * ladder n (k + 1) * ((x 0 0 - x 1 1) + 2 * x 0 1 * Complex.I) / 4 := by
  simp only [two, map_div₀, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

/-- **The three bands of `spin.evolve` are the Hamiltonian that its docs give.** -/
theorem act_eq (sym : ∀ i j, x i j = x j i) (ψ : ℕ → ℂ) (a : Fin (n + 1)) : act n b x ψ a = (spinH n b x *ᵥ vec n ψ) a := by
  have h0 : (spinH n b x *ᵥ vec n ψ) a = ∑ i, (b i : ℂ) * turned n ψ i a + ∑ i, ∑ j, (x i j : ℂ) * turned n (turned n ψ j) i a := by
    simp only [spinH, add_mulVec, sum_mulVec, smul_mulVec, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, twice, ← Twist.turned_eq]
  rw [h0]
  obtain ⟨k, hk⟩ := a
  have hk' : k ≤ n := by omega
  have hd : ∀ z w : ℂ, (z - w) / (2 * Complex.I) = -(Complex.I * (z - w) / 2) := fun z w => by
    have := Complex.I_ne_zero
    field_simp; rw [Complex.I_sq]; ring
  -- each operator is linear
  have uadd : ∀ (f g : ℕ → ℂ) (c d : ℂ), upward n (fun j => c * f j + d * g j) k = c * upward n f k + d * upward n g k := fun f g c d => by
    rw [up_eq n _ hk', up_eq n _ hk', up_eq n _ hk']; ring
  have dadd : ∀ (f g : ℕ → ℂ) (c d : ℂ), downward n (fun j => c * f j + d * g j) k = c * downward n f k + d * downward n g k := fun f g c d => by
    simp only [downward]; split_ifs <;> ring
  have t0 : turned n ψ 0 = fun j => 1 / 2 * upward n ψ j + 1 / 2 * downward n ψ j := by funext j; rw [Twist.turned_x]; ring
  have t1 : turned n ψ 1 = fun j => -(Complex.I / 2) * upward n ψ j + Complex.I / 2 * downward n ψ j := by funext j; rw [Twist.turned_y, hd]; ring
  have t2 : turned n ψ 2 = fun j => height n j * ψ j := by funext j; rw [Twist.turned_z]
  simp only [Fin.sum_univ_three, Twist.turned_x, Twist.turned_y, Twist.turned_z, hd]
  rw [sym 1 0, sym 2 0, sym 2 1]
  simp only [t0, t1, t2, uadd, dadd, up_up n ψ hk', up_down n ψ hk', down_up n ψ hk', up_eq n ψ hk', up_eq n (fun j => height n j * ψ j) hk']
  have e1 : (if k < n then one n b x k * ψ (k + 1) else 0) = one n b x k * ψ (k + 1) := by
    split_ifs with h
    · rfl
    · have : k = n := by omega
      simp [this, one, ladder]
  have e2 : (if k + 1 < n then two n x k * ψ (k + 2) else 0) = two n x k * ψ (k + 2) := by
    split_ifs with h
    · rfl
    · rcases hk'.eq_or_lt with h1 | h1
      · simp [h1, two, ladder]
      · have : k + 1 = n := by omega
        simp [this, two, ladder]
  have hI := Complex.I_sq
  rw [act, e1, e2]
  simp only [conj_one, conj_two]
  rcases k with _ | _ | k
  · simp only [downward, height, flat, one, two]
    push_cast
    simp
    linear_combination (-(x 1 1 : ℂ) / 4 * (ladder n 0 * ladder n (0 + 1) * ψ (0 + 2) - (0 + 1) * (n - 0) * ψ (0) - 0 * (n - 0 + 1) * ψ (0))) * hI
  · simp only [downward, height, flat, one, two]
    push_cast
    simp
    linear_combination (-(x 1 1 : ℂ) / 4 * (ladder n 1 * ladder n (1 + 1) * ψ (1 + 2) - (1 + 1) * (n - 1) * ψ (1) - 1 * (n - 1 + 1) * ψ (1))) * hI
  · simp only [downward, height, flat, one, two]
    push_cast
    simp
    linear_combination (-(x 1 1 : ℂ) / 4 * (ladder n (k + 2) * ladder n ((k + 2) + 1) * ψ ((k + 2) + 2) - (((k : ℂ) + 2) + 1) * (n - ((k : ℂ) + 2)) * ψ ((k + 2)) - ((k : ℂ) + 2) * (n - ((k : ℂ) + 2) + 1) * ψ ((k + 2)) + ladder n k * ladder n (k + 1) * ψ k)) * hI

/-- `H` without its middle, which the code puts back at the end. -/
noncomputable def spinK (m : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := spinH n b x - (m : ℂ) • 1

/-- `reach` of the code: what stands on the diagonal, and what joins a state to the two before it and the two after. -/
noncomputable def reach (m : ℝ) (k : ℕ) : ℝ :=
  |flat n b x k - m| + (if k < n then ‖one n b x k‖ else 0) + (if 1 ≤ k then ‖one n b x (k - 1)‖ else 0)
    + (if k + 1 < n then ‖two n x k‖ else 0) + (if 2 ≤ k then ‖two n x (k - 2)‖ else 0)

lemma spinH_hermitian (sym : ∀ i j, x i j = x j i) : (spinH n b x).IsHermitian := by
  have h1 : ∀ i, (J n i)ᴴ = J n i := fun i => Twist.J_hermitian n i
  have h2 : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  rw [IsHermitian, spinH, conjTranspose_add]
  simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, h1, h2]
  refine congrArg (_ + ·) ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [sym j i]

/-- An entry of `H`, from the bands. -/
lemma spinH_entry (sym : ∀ i j, x i j = x j i) (a c : Fin (n + 1)) : spinH n b x a c = act n b x (fun k => if k = c then 1 else 0) a := by
  rw [act_eq n b x sym]
  have : Twist.vec n (fun k => if k = c then (1 : ℂ) else 0) = Pi.single c 1 := by
    funext k; simp only [Twist.vec, Pi.single_apply, Fin.ext_iff]
  rw [this, mulVec_single_one]; rfl

/-- The largest of them is no less than the largest row sum. -/
lemma rowsum_spin (sym : ∀ i j, x i j = x j i) (m : ℝ) : rowsum (spinK n b x m) ≤ ⨆ k : Fin (n + 1), reach n b x m k := by
  refine ciSup_mono (Set.finite_range _).bddAbove fun a => ?_
  have pick : ∀ (r : ℝ) (k : ℕ), 0 ≤ r → ∑ c : Fin (n + 1), (if k = (c : ℕ) then r else 0) ≤ r := fun r k hr => by
    by_cases hk : k < n + 1
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (n + 1)) (fun c _ hc => ite_eq_right fun e => hc (Fin.ext e.symm)) (by simp)]; simp
    · rw [Finset.sum_eq_zero fun c _ => ite_eq_right (by omega)]; exact hr
  have h1 : ∀ c, ‖spinK n b x m a c‖ ≤ (if (a : ℕ) = c then |flat n b x a - m| else 0)
      + (if (a : ℕ) + 1 = c then (if (a : ℕ) < n then ‖one n b x a‖ else 0) else 0)
      + (if (a : ℕ) - 1 = c then (if 1 ≤ (a : ℕ) then ‖one n b x (a - 1)‖ else 0) else 0)
      + (if (a : ℕ) + 2 = c then (if (a : ℕ) + 1 < n then ‖two n x a‖ else 0) else 0)
      + (if (a : ℕ) - 2 = c then (if 2 ≤ (a : ℕ) then ‖two n x (a - 2)‖ else 0) else 0) := by
    intro c
    have e : spinK n b x m a c = (if (a : ℕ) = c then ((flat n b x a - m : ℝ) : ℂ) else 0)
        + (if (a : ℕ) + 1 = c then (if (a : ℕ) < n then one n b x a else 0) else 0)
        + (if (a : ℕ) - 1 = c then (if 1 ≤ (a : ℕ) then conj (one n b x (a - 1)) else 0) else 0)
        + (if (a : ℕ) + 2 = c then (if (a : ℕ) + 1 < n then two n x a else 0) else 0)
        + (if (a : ℕ) - 2 = c then (if 2 ≤ (a : ℕ) then conj (two n x (a - 2)) else 0) else 0) := by
      rw [spinK, Matrix.sub_apply, spinH_entry n b x sym, act, Matrix.smul_apply, Matrix.one_apply]
      simp only [Fin.ext_iff, smul_eq_mul]
      by_cases h : (a : ℕ) = c
      · simp only [h, ite_true]; push_cast; simp only [mul_ite, mul_one, mul_zero]
        split_ifs <;> ring
      · simp only [ite_eq_right h, mul_ite, mul_one, mul_zero]
        split_ifs <;> ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)) ?_)
    · split_ifs
      · exact (Complex.norm_real _).le
      · simp
    all_goals split_ifs <;> simp
  refine (Finset.sum_le_sum fun c _ => h1 c).trans ?_
  simp only [Finset.sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_ <;> refine pick _ _ ?_ <;> positivity

/-- **`spin.evolve`**, with any middle `m`: `steps` parts of the series that ends at one small term, and the phase of the middle. -/
noncomputable def spinEvolve (m t : ℝ) (ψ : Fin (n + 1) → ℂ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  let steps := max 1 ⌈(⨆ k : Fin (n + 1), reach n b x m k) * |t| / 2⌉₊
  Complex.exp (-(Complex.I * (m * t))) • (series59 (asMap (spinK n b x m) : EuclideanSpace ℂ _ →ₗ[ℂ] _) (-(Complex.I * t) / steps))^[steps] (toLp 2 ψ)

/-- **It is `e^{-iHt}` of the state to `2·10⁻¹² ` of its length**, up to the 100000 radians that it takes, and to `(1 + 3.2·10⁻¹⁷)^steps - 1` in general. No
term past the 25th is ever asked for. Rounding is not in this, and is larger. -/
theorem spinEvolve_error (sym : ∀ i j, x i j = x j i) (m t : ℝ) (ψ : Fin (n + 1) → ℂ) :
    let steps := max 1 ⌈(⨆ k : Fin (n + 1), reach n b x m k) * |t| / 2⌉₊
    ‖spinEvolve n b x m t ψ - toLp 2 (exp ((-(Complex.I * t)) • spinH n b x) *ᵥ ψ)‖ ≤ ((1 + 3.2e-17) ^ steps - 1) * ‖toLp 2 ψ‖
      ∧ ((⨆ k : Fin (n + 1), reach n b x m k) * |t| ≤ 1e5 → ‖spinEvolve n b x m t ψ - toLp 2 (exp ((-(Complex.I * t)) • spinH n b x) *ᵥ ψ)‖ ≤ 2e-12 * ‖toLp 2 ψ‖) := by
  intro steps
  have h0 : steps ≠ 0 := by have := le_max_left 1 ⌈(⨆ k : Fin (n + 1), reach n b x m k) * |t| / 2⌉₊; omega
  have hz := norm_part (hermitian_shift (spinH_hermitian n b x sym) m) t h0 (r := 2)
    ((mul_le_mul_of_nonneg_right (rowsum_spin n b x sym m) (abs_nonneg t)).trans (parts_enough (by norm_num)).2)
  have main : ‖spinEvolve n b x m t ψ - toLp 2 (exp ((-(Complex.I * t)) • spinH n b x) *ᵥ ψ)‖ ≤ ((1 + 3.2e-17) ^ steps - 1) * ‖toLp 2 ψ‖ :=
    whole_way (spinH_hermitian n b x sym) m t (N := steps) (by norm_num) (pow_part _ t h0) (fun u => by
      obtain ⟨-, -, -, h⟩ := series59_error (asMap (spinK n b x m)) hz u
      exact h) ψ
  refine ⟨main, fun h5 => main.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  have hs : steps ≤ 50000 := max_le (by norm_num) (Nat.ceil_le.2 (by push_cast; linarith))
  have h1 : (1 + 3.2e-17 : ℝ) ^ steps ≤ Real.exp (steps * 3.2e-17) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (3.2e-17 : ℝ)]) _
  have h2 : (steps : ℝ) * 3.2e-17 ≤ 1.6e-12 := by
    have : (steps : ℝ) ≤ 50000 := by exact_mod_cast hs
    nlinarith
  have h3 : Real.exp 1.6e-12 ≤ 1 + 2e-12 := by
    have h4 : Real.exp 1.6e-12 * Real.exp (-1.6e-12) = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.add_one_le_exp (-1.6e-12 : ℝ), Real.exp_pos 1.6e-12]
  linarith [Real.exp_le_exp.2 h2]

end Spin

end QMKitChecks.Series
