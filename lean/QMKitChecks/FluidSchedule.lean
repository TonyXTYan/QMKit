import QMKitChecks.FluidSampling

/-!
# Choosing observation times as pictures arrive

A block has a fixed number of intervals of each length. At each saved
picture the caller says which length it prefers. A depleted allowance
forces the other choice. No preferences at skipped times are needed.
-/

namespace QMKitChecks.FluidSchedule

structure Step where
  gap : ℕ
  short : ℕ
  long : ℕ
  deriving Repr, DecidableEq

/-- The public step, including the end marker when no intervals remain. -/
def nextGap (m n : ℕ) (preferLong : Bool) : Step :=
  if n > 0 ∧ (preferLong = true ∨ m = 0) then ⟨2, m, n - 1⟩
  else if m > 0 then ⟨1, m - 1, n⟩
  else ⟨0, 0, 0⟩

theorem stop (m n : ℕ) (b : Bool) : (nextGap m n b).gap = 0 ↔ m + n = 0 := by
  unfold nextGap
  split_ifs <;> simp <;> omega

theorem honours_choice {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (b : Bool) :
    (nextGap m n b).gap = if b then 2 else 1 := by
  cases b <;> simp [nextGap, hm, hn, Nat.ne_of_gt hm]

/-- Exactly one interval is consumed and no time is gained or lost. -/
theorem spend {m n : ℕ} (h : m + n ≠ 0) (b : Bool) :
    let s := nextGap m n b
    s.short + s.long + 1 = m + n ∧ s.gap + (s.short + 2*s.long) = m + 2*n ∧
    ((s.gap = 1 ∧ s.short + 1 = m ∧ s.long = n) ∨
     (s.gap = 2 ∧ s.short = m ∧ s.long + 1 = n)) := by
  unfold nextGap
  split_ifs <;> simp <;> omega

/-- For a fixed history, the flag is indexed by time. Only currently
observed flags are read, so the next query depends on this answer. -/
def gaps (p : ℕ → Bool) (t m n : ℕ) : List ℕ :=
  if _h : m + n = 0 then []
  else
    let s := nextGap m n (p t)
    s.gap :: gaps p (t + s.gap) s.short s.long
termination_by m + n
decreasing_by
  have := (spend _h (p t)).1
  omega

/-- The number of new pictures, elapsed time and both counts are independent
of the decisions, even when they depend on the times chosen so far. -/
theorem budget (p : ℕ → Bool) (t m n : ℕ) :
    let gs := gaps p t m n
    gs.length = m + n ∧ gs.sum = m + 2*n ∧ gs.count 1 = m ∧ gs.count 2 = n ∧
      ∀ g ∈ gs, g = 1 ∨ g = 2 := by
  induction t, m, n using gaps.induct p with
  | case1 t m n h =>
    rw [gaps, dite_eq_left h]
    simp [show m = 0 by omega, show n = 0 by omega]
  | case2 t m n h s ih =>
    rw [gaps, dite_eq_right h]
    obtain ⟨count, time, step⟩ := spend h (p t)
    dsimp only [s] at ih
    obtain ⟨len, sum, one, two, mem⟩ := ih
    simp only [List.length_cons, List.sum_cons, List.count_cons, List.forall_mem_cons,
      len, sum, one, two]
    refine ⟨count, by omega, ?_, ?_, ?_, mem⟩ <;>
      rcases step with ⟨gap, hm, hn⟩ | ⟨gap, hm, hn⟩ <;> simp [gap] <;> omega

/-- Count decisions satisfying a test of the observation time and chosen gap. -/
def tally (test : ℕ → ℕ → Bool) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | t, g :: gs => (if test t g then 1 else 0) + tally test (t + g) gs

private theorem tally_le (test : ℕ → ℕ → Bool) (t : ℕ) (gs : List ℕ) :
    tally test t gs ≤ gs.length := by
  induction gs generalizing t with
  | nil => exact le_rfl
  | cons g gs ih =>
    rw [tally, List.length_cons]
    have := ih (t + g)
    split <;> omega

private theorem forced_step (m n r : ℕ) (b : Bool)
    (h : r ≤ (nextGap m n b).short + (nextGap m n b).long) :
    (if !b && (nextGap m n b).gap == 2 then 1 else 0) + ((nextGap m n b).long - r)
    = n - ((if b then 1 else 0) + r) := by
  cases m <;> cases n <;> cases b <;> simp [nextGap] at h ⊢ <;> omega

/-- The long gaps taken against preference equal the shortfall in requests
for long gaps, counted at the actual decision times. The subtraction on
natural numbers gives zero when there were more than enough requests. -/
theorem forced_long (p : ℕ → Bool) (t m n : ℕ) :
    let gs := gaps p t m n
    tally (fun u g => !p u && g == 2) t gs = n - tally (fun u _ => p u) t gs := by
  induction t, m, n using gaps.induct p with
  | case1 t m n h =>
    rw [gaps, dite_eq_left h]
    simp [tally, show n = 0 by omega]
  | case2 t m n h s ih =>
    have bound := tally_le (fun u _ => p u) (t + s.gap) (gaps p (t + s.gap) s.short s.long)
    rw [(budget p _ _ _).1] at bound
    rw [gaps, dite_eq_right h]
    dsimp only [s] at ih bound
    simp only [tally, ih]
    exact forced_step m n _ (p t) bound

/-- Times after the initial picture, in the order supplied to the tracker. -/
def times : ℕ → List ℕ → List ℕ
  | _, [] => []
  | t, g :: gs => (t + g) :: times (t + g) gs

theorem last_time (t : ℕ) (gs : List ℕ) :
    (times t gs).getLastD t = t + gs.sum := by
  induction gs generalizing t with
  | nil => rfl
  | cons g gs ih => simp only [times, List.getLastD_cons, ih, List.sum_cons, Nat.add_assoc]

/-- Changing the flags elsewhere, including on skipped pictures, cannot
change the first k chosen gaps. The premise uses just the times sampled
under the first policy, before each decision. -/
theorem causal (p q : ℕ → Bool) (t m n k : ℕ) (hk : k ≤ m + n)
    (agree : ∀ u ∈ (t :: times t (gaps p t m n)).take k, p u = q u) :
    (gaps p t m n).take k = (gaps q t m n).take k := by
  induction k generalizing t m n with
  | zero => simp
  | succ k ih =>
    have h : m + n ≠ 0 := by omega
    rw [gaps, dite_eq_right h] at agree ⊢
    conv_rhs => rw [gaps, dite_eq_right h]
    simp only [List.take_succ_cons, times] at agree ⊢
    rw [← agree t List.mem_cons_self]
    congr 1
    exact ih _ _ _ (by have := (spend h (p t)).1; omega)
      fun u hu => agree u (List.mem_cons_of_mem _ hu)

open FluidSampling

/-- On a block satisfying the geometric hypotheses at each chosen gap,
the tracker returns the index of the same vortex at a predetermined time. -/
theorem endpoint {size : ℕ} (box : Box) (frames : ℕ → Frame size) (reach : ℕ → ℕ → ℝ)
    (k : Fin size) (p : ℕ → Bool) (t m n : ℕ)
    (safe : (t :: times t (gaps p t m n)).IsChain (covered box frames reach k)) :
    follow box frames reach t ((frames t).slot k) (times t (gaps p t m n)) =
      some ((frames (t + (m + 2*n))).slot k) := by
  rw [follow_correct box frames reach safe, last_time, (budget p t m n).2.1]

end QMKitChecks.FluidSchedule
