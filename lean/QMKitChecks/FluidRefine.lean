import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive sampling of a phase along an edge

Use turns throughout. For a subinterval from `a` to `b`, obtain an independent
upper bound `r` on the absolute phase rate. An error of up to `ε` turns at
each end costs `2ε` of the half-turn margin. If the test fails, request a
real midpoint sample and pass it to both halves. No interpolation is used.

`measure` reports the positions requested, in spatial order. The two
endpoints are read at the start. Each subdivision adds just one position.
The fuel is the maximum depth of the bisection tree.
-/

namespace QMKitChecks.FluidRefine
open Set

inductive Failure where
  | invalid
  | missingRate
  | missingSample
  | exhausted
  deriving Repr, DecidableEq

structure Report (R : Type*) where
  result : Except Failure R
  asked : List R
  deriving Repr, DecidableEq

section
variable {R : Type*} [Field R] [LinearOrder R] [FloorRing R]

/-- A phase change in turns, reduced modulo a whole turn. -/
def step (p q : R) : R := (q - p) - round (q - p)

/-- The single-interval decision. The caller checks the spacing and
the noise budget before asking for the first two samples. -/
def test (rate : R → R → Option R) (ε a b p q : R) : Except Failure R :=
  match rate a b with
  | none => .error .missingRate
  | some r =>
    if r < 0 then .error .invalid
    else if r * (b - a) + 2 * ε < 1/2 then .ok (step p q)
    else .error .exhausted

private def join (u v : Except Failure R) : Except Failure R :=
  match u, v with
  | .ok x, .ok y => .ok (x + y)
  | .error f, _ => .error f
  | _, .error f => .error f

/-- Cached endpoint readings `p,q` are passed down. The internal report
lists only new positions. On subdivision run both children, returning
the leftmost failure if either child fails. -/
def run (read : R → Option R) (rate : R → R → Option R) (ε : R) :
    ℕ → R → R → R → R → Report R
  | 0, a, b, p, q => ⟨test rate ε a b p q, []⟩
  | d + 1, a, b, p, q =>
    let t := test rate ε a b p q
    if t = .error .exhausted then
      let m := (a + b) / 2
      match read m with
      | none => ⟨.error .missingSample, [m]⟩
      | some w =>
        let l := run read rate ε d a m p w
        let r := run read rate ε d m b w q
        ⟨join l.result r.result, l.asked ++ m :: r.asked⟩
    else ⟨t, []⟩

/-- Measure a lifted change on a nonempty edge, with an explicit maximum
subdivision depth. Either missing endpoint prevents a measurement. -/
def measure (read : R → Option R) (rate : R → R → Option R) (ε : R)
    (fuel : ℕ) (a b : R) : Report R :=
  if a < b ∧ 0 ≤ ε then
    match read a, read b with
    | some p, some q =>
      let inner := run read rate ε fuel a b p q
      ⟨inner.result, a :: (inner.asked ++ [b])⟩
    | _, _ => ⟨.error .missingSample, [a, b]⟩
  else ⟨.error .invalid, []⟩

end

variable {read : ℝ → Option ℝ} {rate : ℝ → ℝ → Option ℝ}
  {a b p q ε v r : ℝ} {fuel : ℕ}

/-- A positive result at a leaf certifies the strict half-turn test
for a supplied nonnegative rate bound. -/
theorem test_iff : test rate ε a b p q = .ok v ↔
    (∃ r, rate a b = some r ∧ 0 ≤ r ∧ r * (b-a) + 2 * ε < 1/2) ∧ step p q = v := by
  unfold test
  cases h : rate a b with
  | none => simp
  | some c =>
    by_cases hc : c < 0
    · simp [hc, hc.not_ge]
    · simp [hc, not_lt.mp hc]
      split <;> simp_all

private theorem join_iff {u w : Except Failure ℝ} :
    join u w = .ok v ↔ ∃ x y, u = .ok x ∧ w = .ok y ∧ x + y = v := by
  cases u <;> cases w <;> simp [join]

/-- A missing rate bound always ends the search on that interval. -/
theorem missing_rate (hm : rate a b = none) :
    (run read rate ε fuel a b p q).result = .error .missingRate := by
  cases fuel <;> simp [run, test, hm]

/-- On a failed half-turn test with no remaining depth, report exhaustion. -/
theorem exhausted (hr : rate a b = some r) (hr0 : 0 ≤ r)
    (big : 1/2 ≤ r * (b-a) + 2 * ε) :
    (run read rate ε 0 a b p q).result = .error .exhausted := by
  simp only [run, test, hr, ite_eq_right (not_lt.mpr hr0), ite_eq_right (not_lt.mpr big)]

/-- A missing midpoint cannot be reconstructed from the endpoints. -/
theorem missing_midpoint (need : test rate ε a b p q = .error .exhausted)
    (hm : read ((a+b)/2) = none) :
    (run read rate ε (fuel + 1) a b p q).result = .error .missingSample := by
  simp [run, need, hm]

/-- The hypotheses on one accepted interval. -/
def Safe (rate : ℝ → ℝ → Option ℝ) (ε a b : ℝ) : Prop :=
  ∃ r, rate a b = some r ∧ 0 ≤ r ∧ r * (b-a) + 2 * ε < 1/2

private theorem run_chain (ok : (run read rate ε fuel a b p q).result = .ok v) :
    (a :: ((run read rate ε fuel a b p q).asked ++ [b])).IsChain (Safe rate ε) := by
  induction fuel generalizing a b p q v with
  | zero =>
    simp only [run, List.nil_append, List.isChain_pair] at *
    exact (test_iff.mp ok).1
  | succ d ih =>
    rw [run] at ok ⊢
    dsimp only at ok ⊢
    split at ok
    · rename_i h
      rw [ite_eq_left h]
      split at ok
      · contradiction
      · rename_i w hw
        obtain ⟨x, y, hl, hr, _⟩ := join_iff.mp ok
        have left := ih hl
        have right := ih hr
        have both := List.IsChain.append_overlap
          (l₁ := a :: (run read rate ε d a ((a+b)/2) p w).asked)
          (l₂ := [(a+b)/2])
          (l₃ := (run read rate ε d ((a+b)/2) b w q).asked ++ [b]) left right (by simp)
        simpa only [List.cons_append, List.append_assoc, List.nil_append] using both
    · rename_i h
      rw [ite_eq_right h]
      exact List.isChain_pair.mpr (test_iff.mp ok).1

/-- Every consecutive pair in a successful report satisfies the strict test. -/
theorem accepted_edges (ok : (measure read rate ε fuel a b).result = .ok v) :
    (measure read rate ε fuel a b).asked.IsChain (Safe rate ε) := by
  unfold measure at *
  split at ok
  · rename_i h
    rw [ite_eq_left h]
    cases hp : read a <;> cases hq : read b <;> simp [hp, hq] at ok
    exact run_chain ok
  · contradiction

private def Inside (a b : ℝ) (xs : List ℝ) : Prop :=
  (∀ x ∈ xs, a < x ∧ x < b) ∧ xs.Pairwise (· < ·)

private theorem splice {m : ℝ} {xs ys : List ℝ} (am : a < m) (mb : m < b)
    (left : Inside a m xs) (right : Inside m b ys) : Inside a b (xs ++ m :: ys) := by
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hl | hr
    · exact ⟨(left.1 x hl).1, (left.1 x hl).2.trans mb⟩
    rcases List.mem_cons.mp hr with rfl | hy
    · exact ⟨am, mb⟩
    exact ⟨am.trans (right.1 x hy).1, (right.1 x hy).2⟩
  · refine List.pairwise_append.mpr ⟨left.2, List.pairwise_cons.mpr
      ⟨fun y hy => (right.1 y hy).1, right.2⟩, ?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl | h
    · exact (left.1 x hx).2
    · exact (left.1 x hx).2.trans (right.1 y h).1

private theorem run_cost (ab : a < b) :
    Inside a b (run read rate ε fuel a b p q).asked ∧
    (run read rate ε fuel a b p q).asked.length + 1 ≤ 2 ^ fuel := by
  induction fuel generalizing a b p q with
  | zero => simp [run, Inside]
  | succ d ih =>
    have am : a < (a+b)/2 := by linarith
    have mb : (a+b)/2 < b := by linarith
    have one : 1 ≤ 2^d := Nat.one_le_pow d 2 (by decide)
    rw [run]
    simp only [pow_succ]
    split
    · split
      · simp [Inside, am, mb]
        omega
      · rename_i w _
        obtain ⟨hl, cl⟩ := ih (p := p) (q := w) am
        obtain ⟨hr, cr⟩ := ih (p := w) (q := q) mb
        refine ⟨splice am mb hl hr, ?_⟩
        simp only [List.length_append, List.length_cons]
        omega
    · simp [Inside]
      omega

/-- A bound on requests including missing samples and failed runs.
Every position is queried at most once. -/
theorem requests (read : ℝ → Option ℝ) (rate : ℝ → ℝ → Option ℝ) (ε : ℝ)
    (fuel : ℕ) (a b : ℝ) :
    (measure read rate ε fuel a b).asked.Nodup ∧
    (measure read rate ε fuel a b).asked.length ≤ 2 ^ fuel + 1 := by
  unfold measure
  have one : 1 ≤ 2^fuel := Nat.one_le_pow fuel 2 (by decide)
  split
  · rename_i h
    have ab := h.1
    cases hp : read a <;> cases hq : read b
    · simp [ab.ne, one]
    · simp [ab.ne, one]
    · simp [ab.ne, one]
    · rename_i p q
      obtain ⟨s, c⟩ := run_cost (read := read) (rate := rate) (ε := ε)
        (p := p) (q := q) (fuel := fuel) ab
      constructor
      · apply List.Pairwise.nodup (r := (· < ·))
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨s.2, by simp, ?_⟩⟩
        · intro x hx
          rcases List.mem_append.mp hx with hi | hi
          · exact (s.1 x hi).1
          · exact (List.mem_singleton.mp hi).symm ▸ ab
        · intro x hx y hy
          exact (List.mem_singleton.mp hy).symm ▸ (s.1 x hx).2
      · simp only [List.length_cons, List.length_append, List.length_nil]
        omega
  · simp

variable {φ err : ℝ → ℝ}

/-- The true phase `φ` is lifted to the real line. Each supplied reading
equals the phase plus a bounded error, up to an integer number of turns.
A rate need only control the net change on its own interval. -/
structure Accurate (read : ℝ → Option ℝ) (rate : ℝ → ℝ → Option ℝ)
    (φ err : ℝ → ℝ) (ε a b : ℝ) : Prop where
  data : ∀ x ∈ Icc a b, ∀ p, read x = some p →
    |err x| ≤ ε ∧ ∃ k : ℤ, p = φ x + err x + k
  change : ∀ x y, a ≤ x → x < y → y ≤ b → ∀ r, rate x y = some r →
    |φ y - φ x| ≤ r * (y - x)

/-- A derivative bound on one subinterval suffices for `Accurate.change`. -/
theorem change_of_rate {ω : ℝ → ℝ} (ab : a < b)
    (diff : ∀ x ∈ Icc a b, HasDerivWithinAt φ (ω x) (Icc a b) x)
    (bound : ∀ x ∈ Ico a b, |ω x| ≤ r) :
    |φ b - φ a| ≤ r * (b-a) := by
  simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
    diff (fun x hx => by rw [Real.norm_eq_abs]; exact bound x hx)
    b (right_mem_Icc.mpr ab.le)

private theorem Accurate.restrict (acc : Accurate read rate φ err ε a b)
    {l u : ℝ} (hl : a ≤ l) (hu : u ≤ b) : Accurate read rate φ err ε l u :=
  ⟨fun x hx => acc.data x (Icc_subset_Icc hl hu hx),
   fun x y h1 h2 h3 => acc.change x y (hl.trans h1) h2 (h3.trans hu)⟩

private theorem leaf_value (ab : a < b) (acc : Accurate read rate φ err ε a b)
    (ra : read a = some p) (rb : read b = some q) (ok : test rate ε a b p q = .ok v) :
    v = φ b - φ a + (err b - err a) := by
  obtain ⟨⟨r, hr, _, h⟩, rfl⟩ := test_iff.mp ok
  obtain ⟨ea, j, pa⟩ := acc.data a (left_mem_Icc.mpr ab.le) p ra
  obtain ⟨eb, k, qb⟩ := acc.data b (right_mem_Icc.mpr ab.le) q rb
  have exactBranch : round (q-p) = k-j := by
    rw [round_eq_iff, mem_Ico, Int.cast_sub]
    have d := abs_le.mp (acc.change a b le_rfl ab le_rfl r hr)
    constructor <;> linarith [abs_le.mp ea, abs_le.mp eb]
  rw [step, exactBranch, Int.cast_sub]
  linarith

private theorem run_value (ab : a < b) (acc : Accurate read rate φ err ε a b)
    (ra : read a = some p) (rb : read b = some q)
    (ok : (run read rate ε fuel a b p q).result = .ok v) :
    v = φ b - φ a + (err b - err a) := by
  induction fuel generalizing a b p q v with
  | zero => exact leaf_value ab acc ra rb ok
  | succ d ih =>
    rw [run] at ok
    dsimp only at ok
    split at ok
    · split at ok
      · contradiction
      · rename_i w hw
        obtain ⟨x, y, hl, hr, rfl⟩ := join_iff.mp ok
        have am : a < (a+b)/2 := by linarith
        have mb : (a+b)/2 < b := by linarith
        rw [ih am (acc.restrict le_rfl mb.le) ra hw hl,
          ih mb (acc.restrict am.le le_rfl) hw rb hr]
        ring
    · exact leaf_value ab acc ra rb ok

/-- On success the internal sampling errors cancel in pairs. Only endpoint
errors remain, no matter how many subdivisions were needed. -/
theorem sound (acc : Accurate read rate φ err ε a b)
    (ok : (measure read rate ε fuel a b).result = .ok v) :
    v = φ b - φ a + (err b - err a) ∧ |v - (φ b - φ a)| ≤ 2 * ε := by
  unfold measure at ok
  split at ok
  · rename_i h
    cases hp : read a <;> cases hq : read b <;> simp [hp, hq] at ok
    have eq := run_value h.1 acc hp hq ok
    refine ⟨eq, ?_⟩
    rw [eq, add_sub_cancel_left]
    exact (abs_sub _ _).trans ((add_le_add
      (acc.data b (right_mem_Icc.mpr h.1.le) _ hq).1
      (acc.data a (left_mem_Icc.mpr h.1.le) _ hp).1).trans (le_of_eq (two_mul ε).symm))
  · contradiction


variable {R : ℝ}

/-- A uniform ceiling on the local rate bounds, with all samples and
local bounds available. This guarantees completion at sufficient depth.
Accuracy of the supplied data is the separate hypothesis of `sound`. -/
structure Available (read : ℝ → Option ℝ) (rate : ℝ → ℝ → Option ℝ)
    (R a b : ℝ) : Prop where
  data : ∀ x ∈ Icc a b, ∃ p, read x = some p
  rates : ∀ x y, a ≤ x → x < y → y ≤ b → ∃ r, rate x y = some r ∧ 0 ≤ r ∧ r ≤ R

private theorem Available.restrict (full : Available read rate R a b)
    {l u : ℝ} (hl : a ≤ l) (hu : u ≤ b) : Available read rate R l u :=
  ⟨fun x hx => full.data x (Icc_subset_Icc hl hu hx),
   fun x y h1 h2 h3 => full.rates x y (hl.trans h1) h2 (h3.trans hu)⟩

private theorem run_success (ab : a < b) (full : Available read rate R a b)
    (deep : R * (b-a) / 2^fuel + 2 * ε < 1/2) (p q : ℝ) :
    ∃ v, (run read rate ε fuel a b p q).result = .ok v := by
  induction fuel generalizing a b p q with
  | zero =>
    obtain ⟨r, hr, hr0, hrR⟩ := full.rates a b le_rfl ab le_rfl
    simp only [pow_zero, div_one] at deep
    refine ⟨step p q, test_iff.mpr ⟨⟨r, hr, hr0, ?_⟩, rfl⟩⟩
    linarith [mul_le_mul_of_nonneg_right hrR (sub_nonneg.mpr ab.le)]
  | succ d ih =>
    rw [run]
    dsimp only
    split
    · have am : a < (a+b)/2 := by linarith
      have mb : (a+b)/2 < b := by linarith
      obtain ⟨w, hw⟩ := full.data _ ⟨am.le, mb.le⟩
      have l : R * ((a+b)/2-a) / 2^d + 2 * ε < 1/2 := by
        rw [show R * ((a+b)/2-a) / 2^d = R * (b-a) / 2^(d+1) by rw [pow_succ]; ring]
        exact deep
      have r : R * (b-(a+b)/2) / 2^d + 2 * ε < 1/2 := by
        rw [show b-(a+b)/2 = (a+b)/2-a by ring]
        exact l
      obtain ⟨x, hl⟩ := ih am (full.restrict le_rfl mb.le) l p w
      obtain ⟨y, hr⟩ := ih mb (full.restrict am.le le_rfl) r w q
      refine ⟨x+y, ?_⟩
      rw [hw]
      exact join_iff.mpr ⟨x, y, hl, hr, rfl⟩
    · rename_i h
      obtain ⟨r, hr, hr0, _⟩ := full.rates a b le_rfl ab le_rfl
      have enough : r * (b-a) + 2 * ε < 1/2 := by
        by_contra hn
        apply h
        simp only [test, hr, ite_eq_right (not_lt.mpr hr0), ite_eq_right hn]
      exact ⟨step p q, test_iff.mpr ⟨⟨r, hr, hr0, enough⟩, rfl⟩⟩

/-- Local tests can stop early. The uniform bound supplies an upper
limit on how far any branch needs to descend. -/
theorem sufficient_depth (ab : a < b) (he : 0 ≤ ε) (full : Available read rate R a b)
    (deep : R * (b-a) / 2^fuel + 2 * ε < 1/2) :
    ∃ v, (measure read rate ε fuel a b).result = .ok v := by
  obtain ⟨p, hp⟩ := full.data a (left_mem_Icc.mpr ab.le)
  obtain ⟨q, hq⟩ := full.data b (right_mem_Icc.mpr ab.le)
  simpa [measure, ab, he, hp, hq] using run_success ab full deep p q

/-- A positive margin after accounting for the endpoint errors suffices
for a finite dyadic depth, for any finite uniform rate bound. -/
theorem depth_exists (R a b : ℝ) (he : ε < 1/4) :
    ∃ d : ℕ, R * (b-a) / 2^d + 2 * ε < 1/2 := by
  have margin : 0 < 1/2 - 2 * ε := by linarith
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (R * (b-a) / (1/2 - 2 * ε))
    (show (1 : ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ margin] at hd
  refine ⟨d, ?_⟩
  rw [← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
  linarith


/-- Nonpositive spacing or a negative noise budget is rejected before sampling. -/
theorem invalid (bad : b ≤ a ∨ ε < 0) :
    measure read rate ε fuel a b = ⟨.error .invalid, []⟩ := by
  have h : ¬(a < b ∧ 0 ≤ ε) := by rintro ⟨ab, he⟩; rcases bad with h | h <;> linarith
  simp [measure, h]

theorem missing_endpoint (ab : a < b) (he : 0 ≤ ε) (hm : read a = none ∨ read b = none) :
    (measure read rate ε fuel a b).result = .error .missingSample := by
  rcases hm with h | h <;> cases hp : read a <;> simp_all [measure]

theorem negative_rate (hr : rate a b = some r) (bad : r < 0) :
    (run read rate ε fuel a b p q).result = .error .invalid := by
  cases fuel <;> simp [run, test, hr, bad]

private theorem run_margin (ab : a < b)
    (ok : (run read rate ε fuel a b p q).result = .ok v) : ε < 1/4 := by
  have leaf : ∀ x y : ℝ, x < y → Safe rate ε x y → ε < 1/4 := by
    rintro x y xy ⟨s, _, hs, h⟩
    linarith [mul_nonneg hs (sub_nonneg.mpr xy.le)]
  induction fuel generalizing a b p q v with
  | zero => exact leaf a b ab (test_iff.mp ok).1
  | succ d ih =>
    rw [run] at ok
    dsimp only at ok
    split at ok
    · split at ok
      · contradiction
      · obtain ⟨_, _, hl, _, _⟩ := join_iff.mp ok
        exact ih (by linarith : a < (a+b)/2) hl
    · exact leaf a b ab (test_iff.mp ok).1

/-- No fuel can compensate for a quarter turn of uncertainty at each end. -/
theorem noise_limit (large : 1/4 ≤ ε) :
    (measure read rate ε fuel a b).result ≠ .ok v := by
  intro ok
  unfold measure at ok
  split at ok
  · rename_i h
    cases hp : read a <;> cases hq : read b <;> simp [hp, hq] at ok
    exact large.not_gt (run_margin h.1 ok)
  · contradiction

/-- A constant lift and a linear one-turn lift on the unit interval have
identical wrapped endpoint samples. Any estimate using just those samples
has at least half a turn of error on one of the two inputs. -/
theorem endpoint_ambiguity (estimate : ℝ → ℝ → ℝ) :
    1/2 ≤ |estimate (Int.fract 0) (Int.fract 0) - 0| ∨
    1/2 ≤ |estimate (Int.fract 0) (Int.fract 1) - 1| := by
  norm_num
  by_contra! h
  linarith [abs_lt.mp h.1, abs_lt.mp h.2]

/-- The wrapped one-turn ramp defeats the endpoint difference. Bisection
once lands exactly on the forbidden half-turn tie. At depth two, four
quarter turns recover the lift from five distinct samples. -/
theorem hidden_turn :
    let f := fun x : ℚ => some (if x = 1 then 0 else x)
    let t := measure f (fun _ _ => some 1) 0
    f 0 = f 1 ∧ step (0 : ℚ) 0 = 0 ∧
    (t 0 0 1).result = .error .exhausted ∧ (t 1 0 1).result = .error .exhausted ∧
    (t 2 0 1).result = .ok 1 ∧ (t 2 0 1).asked = [0, 1/4, 1/2, 3/4, 1] := by
  decide +kernel

end QMKitChecks.FluidRefine
