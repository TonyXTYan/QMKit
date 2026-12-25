/-
The arithmetic round Shor's algorithm in `shor`: from a reading to the period, and from the period to a factor.
-/
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# From a reading to the period

The register gives a whole number `c` below `Q = 2^qubits`, mostly one next to `k Q / r`, with `r` the period of the powers of `a` modulo `N`. `shor.convergents`
works out the convergents of `c / Q` with a denominator below `N`, by Euclid's algorithm, and `shor.period` takes the first denominator `q` with `a^q ≡ 1`.

* `period_found` : that is the period, if `c` is the whole number next to `k Q / r`, `k` and `r` have no factor in common, and `Q ≥ N²`, which
  `shor.qubits` sees to.
* `period_multiple` : whatever the reading, what comes out is 0 or a multiple of the period.
* `factor_found` : if the period is even and `a^(r/2)` is not `-1`, then `a^(r/2) - 1` and `N` have a common factor between 1 and `N`, and `shor.factors` finds it.

That the right convergent is there is Legendre's theorem, which Mathlib has (`Real.exists_rat_eq_convergent`). `loop_convergent` shows that the loop makes the same fractions.
-/

namespace QMKitChecks.Shor

/-- The loop in `shor.convergents`: `a / b` is still to be done, and `p1 / q1` was the last fraction. -/
def loop (N : ℕ) (p0 q0 p1 q1 a b : ℕ) : List (ℕ × ℕ) :=
  if _h : b = 0 then [] else
    if N ≤ a / b * q1 + q0 then [] else (a / b * p1 + p0, a / b * q1 + q0) :: loop N p1 q1 (a / b * p1 + p0) (a / b * q1 + q0) b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-- `shor.convergents` for the reading `c` of a register with `Q` states. -/
def convergents (N c Q : ℕ) : List (ℕ × ℕ) := loop N 0 1 1 0 c Q

/-- `shor.period`: the first denominator that is a period, or 0. -/
def period (a N c Q : ℕ) : ℕ := match (convergents N c Q).find? (fun e => a ^ e.2 % N = 1) with
  | some e => e.2
  | none => 0

lemma convergent_nonneg (k : ℕ) : ∀ {ξ : ℝ}, 0 ≤ ξ → 0 ≤ ξ.convergent k := by
  induction k with
  | zero => intro ξ h; rw [Real.convergent_zero]; exact_mod_cast Int.floor_nonneg.mpr h
  | succ k ih =>
    intro ξ h
    rw [Real.convergent_succ]
    have h1 : (0 : ℚ) ≤ ⌊ξ⌋ := by exact_mod_cast Int.floor_nonneg.mpr h
    exact add_nonneg h1 (inv_nonneg.mpr (ih (inv_nonneg.mpr (Int.fract_nonneg _))))

lemma convergent_pos (k : ℕ) {ξ : ℝ} (h : 1 ≤ ξ) : 0 < ξ.convergent k := by
  have h1 : (1 : ℚ) ≤ ⌊ξ⌋ := by exact_mod_cast Int.le_floor.mpr (by exact_mod_cast h)
  cases k with
  | zero => rw [Real.convergent_zero]; linarith
  | succ k =>
    rw [Real.convergent_succ]
    have := inv_nonneg.mpr (convergent_nonneg k (inv_nonneg.mpr (Int.fract_nonneg ξ)))
    linarith

/-- **The loop makes the convergents**, in lowest terms, as long as their denominators are below `N`. -/
lemma loop_convergent (N : ℕ) (b : ℕ) : ∀ a p0 q0 p1 q1 : ℕ, b ≠ 0 → ((p1 * q0 : ℤ) - p0 * q1 = 1 ∨ (p1 * q0 : ℤ) - p0 * q1 = -1) → 0 < a / b * q1 + q0 →
    ∀ k, let X := ((a : ℝ) / b).convergent k
      let Y : ℚ := (p1 * X + p0) / (q1 * X + q0)
      a / b * q1 + q0 ≤ Y.den ∧ (Y.den < N → ∃ p, (p, Y.den) ∈ loop N p0 q0 p1 q1 a b) := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a p0 q0 p1 q1 hb hdet hq k X Y
    have hb' : 0 < b := Nat.pos_of_ne_zero hb
    set n := a / b with hn
    have hfl : ⌊(a : ℝ) / b⌋ = (n : ℤ) := by rw [hn, ← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]
    -- the fraction that this turn writes down is in lowest terms
    have hcop : Nat.Coprime (n * p1 + p0) (n * q1 + q0) := by
      rw [← Nat.isCoprime_iff_coprime]
      rcases hdet with h | h
      · exact ⟨-q1, p1, by push_cast; linear_combination h⟩
      · exact ⟨q1, -p1, by push_cast; linear_combination -h⟩
    have hden : ∀ Z : ℚ, Z = ((n * p1 + p0 : ℕ) : ℤ) / ((n * q1 + q0 : ℕ) : ℤ) → Z.den = n * q1 + q0 := fun Z hZ => by
      have := Rat.den_div_eq_of_coprime (a := ((n * p1 + p0 : ℕ) : ℤ)) (b := ((n * q1 + q0 : ℕ) : ℤ)) (by exact_mod_cast hq) (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop)
      rw [hZ]; exact_mod_cast this
    have here : X = n → n * q1 + q0 ≤ Y.den ∧ (Y.den < N → ∃ p, (p, Y.den) ∈ loop N p0 q0 p1 q1 a b) := fun hX => by
      have hY : Y.den = n * q1 + q0 := hden Y (by simp only [Y, hX]; push_cast; ring)
      refine ⟨hY.ge, fun h => ⟨n * p1 + p0, ?_⟩⟩
      rw [hY] at h
      rw [loop, dite_eq_right hb, ite_eq_right (not_le.mpr h), hY]
      exact List.mem_cons_self
    cases k with
    | zero => exact here (by simp only [X, Real.convergent_zero, hfl]; push_cast; rfl)
    | succ k =>
      by_cases hr : a % b = 0
      · refine here ?_
        have : (a : ℝ) / b = ((n : ℤ) : ℝ) := by
          have h1 := Nat.div_add_mod a b
          rw [hr, add_zero] at h1
          have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
          rw [div_eq_iff hbR]
          push_cast
          rw [mul_comm]; exact_mod_cast h1.symm
        simp only [X, this, Real.convergent_of_int]; push_cast; rfl
      · have hr' : 0 < a % b := Nat.pos_of_ne_zero hr
        have hlt : a % b < b := Nat.mod_lt _ hb'
        have hn' : 1 ≤ b / (a % b) := (Nat.one_le_div_iff hr').mpr hlt.le
        have next := ih (a % b) hlt b p1 q1 (n * p1 + p0) (n * q1 + q0) hr
          (by push_cast; rcases hdet with h | h
              · right; linear_combination -h
              · left; linear_combination -h)
          (Nat.lt_of_lt_of_le hq ((Nat.le_mul_of_pos_left _ hn').trans (Nat.le_add_right _ _))) k
        simp only at next
        have hX : X = n + (((b : ℝ) / (a % b : ℕ)).convergent k)⁻¹ := by
          simp only [X, Real.convergent_succ, hfl]
          have : (Int.fract ((a : ℝ) / b))⁻¹ = (b : ℝ) / (a % b : ℕ) := by rw [Int.fract_div_natCast_eq_div_natCast_mod, inv_div]
          rw [this]; push_cast; rfl
        have hpos : 0 < ((b : ℝ) / (a % b : ℕ)).convergent k := by
          refine convergent_pos k ?_
          rw [le_div_iff₀ (by exact_mod_cast hr'), one_mul]; exact_mod_cast hlt.le
        set X' := ((b : ℝ) / (a % b : ℕ)).convergent k
        have hY : Y = (((n * p1 + p0 : ℕ) : ℚ) * X' + p1) / (((n * q1 + q0 : ℕ) : ℚ) * X' + q1) := by
          have h1 : (p1 : ℚ) * X + p0 = (((n * p1 + p0 : ℕ) : ℚ) * X' + p1) / X' := by rw [hX]; push_cast; field_simp; ring
          have h2 : (q1 : ℚ) * X + q0 = (((n * q1 + q0 : ℕ) : ℚ) * X' + q1) / X' := by rw [hX]; push_cast; field_simp; ring
          simp only [Y]
          rw [h1, h2, div_div_div_cancel_right₀ hpos.ne']
        rw [← hY] at next
        have grow : n * q1 + q0 ≤ Y.den := ((Nat.le_mul_of_pos_left _ hn').trans (Nat.le_add_right _ _)).trans next.1
        refine ⟨grow, fun h => ?_⟩
        obtain ⟨p, hp⟩ := next.2 h
        refine ⟨p, ?_⟩
        rw [loop, dite_eq_right hb, ite_eq_right (not_le.mpr (grow.trans_lt h))]
        exact List.mem_cons_of_mem _ hp

/-- The denominators never get smaller. -/
lemma loop_sorted (N : ℕ) (b : ℕ) : ∀ a p0 q0 p1 q1 : ℕ, (b ≠ 0 → 0 < a / b * q1 + q0) →
    (loop N p0 q0 p1 q1 a b).Pairwise (fun e e' => e.2 ≤ e'.2) ∧ ∀ e ∈ loop N p0 q0 p1 q1 a b, 0 < e.2 ∧ a / b * q1 + q0 ≤ e.2 := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro a p0 q0 p1 q1 hq
    rw [loop]
    by_cases hb : b = 0
    · simp [hb]
    rw [dite_eq_right hb]
    split_ifs with h
    · simp
    have hlt : a % b < b := Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
    have grow : a % b ≠ 0 → a / b * q1 + q0 ≤ b / (a % b) * (a / b * q1 + q0) + q1 := fun hr =>
      (Nat.le_mul_of_pos_left _ ((Nat.one_le_div_iff (Nat.pos_of_ne_zero hr)).mpr hlt.le)).trans (Nat.le_add_right _ _)
    obtain ⟨h1, h2⟩ := ih (a % b) hlt b p1 q1 (a / b * p1 + p0) (a / b * q1 + q0) fun hr => Nat.lt_of_lt_of_le (hq hb) (grow hr)
    have h3 : ∀ e ∈ loop N p1 q1 (a / b * p1 + p0) (a / b * q1 + q0) b (a % b), a / b * q1 + q0 ≤ e.2 := fun e he => by
      by_cases hr : a % b = 0
      · rw [loop, dite_eq_left hr] at he; exact absurd he (List.not_mem_nil)
      · exact (grow hr).trans (h2 e he).2
    refine ⟨List.pairwise_cons.mpr ⟨h3, h1⟩, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hq hb, le_rfl⟩
    · exact ⟨(h2 e he).1, h3 e he⟩

lemma pow_mod_iff {a N : ℕ} (hN : 2 ≤ N) (q : ℕ) : a ^ q % N = 1 ↔ (a : ZMod N) ^ q = 1 := by
  have h1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
  rw [← Nat.cast_pow, show (1 : ZMod N) = ((1 : ℕ) : ZMod N) by simp, ZMod.natCast_eq_natCast_iff, Nat.ModEq, h1]

/-- **What comes out is 0 or a multiple of the period**, whatever the reading was. -/
theorem period_multiple {a N : ℕ} (hN : 2 ≤ N) (c Q : ℕ) : orderOf (a : ZMod N) ∣ period a N c Q := by
  rw [period]
  split
  · next e he =>
    have := List.find?_some he
    simp only [decide_eq_true_eq] at this
    exact orderOf_dvd_of_pow_eq_one ((pow_mod_iff hN _).mp this)
  · exact dvd_zero _

/-- **The first denominator that is a period is the period.** `r` is the least one, and the reading `c` is the whole number next to `k Q / r`. -/
theorem period_found {a N c Q k : ℕ} (hN : 2 ≤ N) (ha : Nat.Coprime a N) (hQ : N ^ 2 ≤ Q) (hk : Nat.Coprime k (orderOf (a : ZMod N)))
    (hc : |(c : ℝ) / Q - k / orderOf (a : ZMod N)| ≤ 1 / (2 * Q)) : period a N c Q = orderOf (a : ZMod N) := by
  set r := orderOf (a : ZMod N) with hr
  have hφ : (a : ZMod N) ^ N.totient = 1 := by
    have := Nat.ModEq.pow_totient ha
    rw [← ZMod.natCast_eq_natCast_iff] at this
    simpa using this
  have hrφ : r ∣ N.totient := orderOf_dvd_of_pow_eq_one hφ
  have hφ0 : 0 < N.totient := Nat.totient_pos.mpr (by omega)
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hrφ hφ0
  have hrN : r < N := (Nat.le_of_dvd hφ0 hrφ).trans_lt (Nat.totient_lt N (by omega))
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ
  -- `k / r` is a convergent
  set y : ℚ := ((k : ℤ) : ℚ) / ((r : ℤ) : ℚ) with hy
  have hyd : y.den = r := by
    have := Rat.den_div_eq_of_coprime (a := (k : ℤ)) (b := (r : ℤ)) (by exact_mod_cast hr0) (by simpa using hk)
    rw [← hy] at this
    exact Int.natCast_inj.mp this
  obtain ⟨m, hm⟩ : ∃ m, y = ((c : ℝ) / Q).convergent m := by
    refine Real.exists_rat_eq_convergent ?_
    rw [hyd]
    have h1 : ((y : ℚ) : ℝ) = k / r := by rw [hy]; push_cast; rfl
    rw [h1]
    refine hc.trans_lt ?_
    have h2 : (r : ℝ) ^ 2 < Q := by exact_mod_cast (Nat.pow_lt_pow_left hrN two_ne_zero).trans_le hQ
    have h3 : (0 : ℝ) < r := by exact_mod_cast hr0
    gcongr
  have first : 0 < c / Q * 0 + 1 := by omega
  obtain ⟨-, h4⟩ := loop_convergent N Q c 0 1 1 0 hQ0.ne' (.inl (by norm_num)) first m
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero, zero_mul, zero_add, div_one] at h4
  rw [← hm, hyd] at h4
  obtain ⟨p, hp⟩ := h4 hrN
  obtain ⟨sorted, pos⟩ := loop_sorted N Q c 0 1 1 0 fun _ => first
  have good : a ^ r % N = 1 := (pow_mod_iff hN r).mpr (pow_orderOf_eq_one _)
  -- the search stops there, or before it at one that is no larger
  rw [period]
  split
  · next e he =>
    have h5 := List.find?_some he
    simp only [decide_eq_true_eq] at h5
    have h6 : r ∣ e.2 := orderOf_dvd_of_pow_eq_one ((pow_mod_iff hN _).mp h5)
    obtain ⟨-, l1, l2, hl, hbefore⟩ := List.find?_eq_some_iff_append.mp he
    have h7 : 0 < e.2 := (pos e (by change e ∈ convergents N c Q; rw [hl]; simp)).1
    have h8 : e.2 ≤ r := by
      have hp' : (p, r) ∈ convergents N c Q := hp
      rw [hl, List.mem_append, List.mem_cons] at hp'
      rcases hp' with h | h | h
      · have := hbefore _ h; simp [good] at this
      · rw [← h]
      · have : (convergents N c Q).Pairwise (fun e e' => e.2 ≤ e'.2) := sorted
        rw [hl, List.pairwise_append] at this
        exact (List.pairwise_cons.mp this.2.1).1 _ h
    exact le_antisymm h8 (Nat.le_of_dvd h7 h6)
  · next he =>
    have := List.find?_eq_none.mp he (p, r) hp
    simp [good] at this

/-- **From the period to a factor.** With `h = a^(r/2) mod N`, the greatest common divisor of `h - 1` and `N` is a proper factor of `N`, if `r` is even and `h` is not `N - 1`. -/
theorem factor_found {a N : ℕ} (hN : 2 ≤ N) (he : 2 ∣ orderOf (a : ZMod N)) (h0 : 0 < orderOf (a : ZMod N)) (h1 : a ^ (orderOf (a : ZMod N) / 2) % N ≠ N - 1) :
    1 < Nat.gcd (a ^ (orderOf (a : ZMod N) / 2) % N - 1) N ∧ Nat.gcd (a ^ (orderOf (a : ZMod N) / 2) % N - 1) N < N := by
  set r := orderOf (a : ZMod N) with hr
  set h := a ^ (r / 2) % N with hh
  have hNe : NeZero N := ⟨by omega⟩
  have hlt : h < N := Nat.mod_lt _ (by omega)
  have cast : (h : ZMod N) = (a : ZMod N) ^ (r / 2) := by rw [hh, ZMod.natCast_mod]; push_cast; rfl
  have sq1 : (h : ZMod N) ^ 2 = 1 := by rw [cast, ← pow_mul, Nat.div_mul_cancel he, hr, pow_orderOf_eq_one]
  have ne1 : (h : ZMod N) ≠ 1 := fun e => by
    rw [cast] at e
    have h2 := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one e)
    rw [← hr] at h2; omega
  have pos : 1 < h := by
    rcases Nat.lt_or_ge 1 h with h2 | h2
    · exact h2
    interval_cases h
    · rw [← sq1] at ne1
      exact absurd sq1 (by simp only [Nat.cast_zero]; have : Fact (1 < N) := ⟨by omega⟩; simp)
    · simp at ne1
  refine ⟨?_, ?_⟩
  · -- if they had none, `N` would divide `h + 1`
    by_contra! hle
    have hg : Nat.gcd (h - 1) N = 1 := le_antisymm hle (Nat.gcd_pos_of_pos_right _ (by omega))
    have hdvd : N ∣ (h - 1) * (h + 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast [Nat.cast_sub pos.le]
      linear_combination sq1
    have := (Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_comm.mp hg) hdvd)
    have := Nat.le_of_dvd (by omega) this
    omega
  · exact (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)).trans_lt (by omega)

end QMKitChecks.Shor
