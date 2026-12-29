/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibColdAtoms.Simulation.TrackingBudget
import QMKitChecks.FluidStream
import QMKitChecks.FluidAllocation

/-!
# From measured fields to the streaming tracker

Standalone compatibility check for physlib_ColdAtoms #101 and QMKit #201.
Neither library needs to depend on the other. After building both, include
both libraries on LEAN_PATH and run Lean on this file.

Use a certified moving square for each persistent zero. Use its measured
iteration to make a detection and its correction matrix to sign it.
Pictures can have arbitrary permutations. The input spacing test uses
the periodic metric, so it still checks competitors across a seam.
A bound in the maximum norm becomes a periodic Euclidean bound with
a factor of √2. Only the tracking work is charged by the report.

* `uniform` gives the minimum certified uniform count and continuous accuracy.
* `scheduled` proves recovery and work on any covered schedule.
* `allocated` instantiates this for the optimal plan from any score table.
  Every used gap is one or two ticks. A per-tick motion allowance and a
  measurement at the start of each step suffice. No future spacing data
  is used by the matching algorithm.
-/

noncomputable section

namespace TrackingBudgetBridge

open PhyslibColdAtoms PhyslibColdAtoms.Simulation PhyslibColdAtoms.ZeroMotion
open NoisyTracking QMKitChecks

variable {p : Parameters} {f : FieldSampling.Field} {g : FieldSampling.Grid}
  {I : Set ℝ} {n : ℕ} (a : Fin n → Patch p f g I) (k : ℕ)
  (time : ℕ → I) (slot : ℕ → Equiv.Perm (Fin n)) (box : FluidSampling.Box)

def point (x : Plane) (label : Bool) : FluidSampling.Point := ⟨x.1,x.2,label⟩

/-- An upper bound works on every periodic box. Spacing needs its own
lower bound, measured after periodic wrapping. -/
theorem gap_le (x y : Plane) (r s : Bool) :
    FluidSampling.gap box (point x r) (point y s) ≤ Real.sqrt 2 * dist x y := by
  have axis (d L D : ℝ) (hl : 0 < L) (hd : |d| ≤ D) : FluidPeriodic.step d L ^ 2 ≤ D^2 := by
    have h : |FluidPeriodic.step d L| ≤ |d| := by
      simpa using FluidPeriodic.shortest d hl 0
    exact sq_le_sq.mpr ((h.trans hd).trans (le_abs_self _))
  have h1 : |y.1 - x.1| ≤ dist x y := by
    rw [dist_comm, Prod.dist_eq, Real.dist_eq]
    exact le_max_left _ _
  have h2 : |y.2 - x.2| ≤ dist x y := by
    rw [dist_comm, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact (add_le_add (axis _ _ _ box.hx h1) (axis _ _ _ box.hy h2)).trans
    (by rw [two_mul])

def measured (t : ℕ) (i : Fin n) : FluidSampling.Point :=
  point ((a i).locate k (time t)) (decide (0 < jacobian (a i).B))

def frames (t : ℕ) : FluidSampling.Frame n :=
  ⟨fun j => measured a k time t ((slot t).symm j), slot t⟩

theorem reading (t : ℕ) (i : Fin n) :
    (frames a k time slot t).reading i = measured a k time t i := by
  simp [FluidSampling.Frame.reading, frames]

theorem signed (t : ℕ) (i : Fin n) :
    ((frames a k time slot t).reading i).sign = true ↔
    0 < jacobian (fderiv ℝ (f (time t)) ((a i).path (time t))) := by
  rw [reading, ← (a i).sign (time t).property]
  simp [measured, point]

def radius (p : Parameters) (k : ℕ) (d : ℝ) :=
  Real.sqrt 2 * (p.speed*d + 2 * p.error k)

/-- A statement entirely in the units of the two libraries. -/
def Good (d : ℝ) (i : Fin n) (s t : ℕ) : Prop :=
  dist (time s : ℝ) (time t) ≤ d ∧
  FluidSampling.isolated box (radius p k d) (measured a k time s) i

theorem safe {d : ℝ} {i : Fin n} {s t : ℕ} (h : Good a k time box d i s t) :
    FluidSampling.Safe box (radius p k d) (frames a k time slot s) (frames a k time slot t) i := by
  have hv := p.speed_nonneg
  have he := p.error_nonneg k
  have hd := dist_nonneg.trans h.1
  refine FluidSampling.safe_of_observed (by unfold radius; positivity) ?_ ?_
  · simpa only [show (frames a k time slot s).reading = measured a k time s
      from funext (reading a k time slot s)] using h.2
  intro l
  rw [reading, reading]
  refine ⟨rfl, (gap_le box _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))⟩
  have left := (a l).locate_error (time s).property k
  have right := (a l).locate_error (time t).property k
  have move := ((a l).motion _ (time s).property _ (time t).property).trans
    (mul_le_mul_of_nonneg_left h.1 hv)
  rw [dist_comm] at right
  refine (dist_triangle _ ((a l).path (time s)) _).trans
    ((add_le_add left ((dist_triangle _ ((a l).path (time t)) _).trans
      (add_le_add move right))).trans ?_)
  linarith

/-- A report for a single starting index, including all matching work.
Both the counts and the endpoint refer to the same streaming execution. -/
def Certified (d : ℝ) (i : Fin n) (ts : List ℕ) (budget last : ℕ) : Prop :=
  let reach := fun (_ _ : ℕ) => radius p k d
  let pics := frames a k time slot
  let out := FluidStream.report box pics reach 0 (slot 0 i) ts
  out.current = some (slot last i) ∧
  out.usage.calls = budget * n^2 ∧
  out.usage.calls + out.usage.rows + out.usage.checks + out.probes ≤ budget * (n^2 + 3*n) ∧
  FluidStream.buffered box pics reach 0 ts ≤ 3*n

theorem scheduled {d : ℝ} {i : Fin n} {ts : List ℕ}
    (ok : (0 :: ts).IsChain (Good a k time box d i)) :
    Certified a k time slot box d i ts ts.length (ts.getLastD 0) := by
  let reach := fun (_ _ : ℕ) => radius p k d
  let pics := frames a k time slot
  have cov : (0 :: ts).IsChain (FluidSampling.covered box pics reach i) :=
    ok.imp fun _ _ h => safe a k time slot box h
  have endpoint := FluidSampling.follow_correct (box := box) (frames := pics) (reach := reach) (k := i) cov
  obtain ⟨matchEq, usage, _⟩ := FluidStream.report_eq box pics reach 0 (slot 0 i) ts
  exact ⟨matchEq.trans endpoint,
    (congrArg FluidStream.Usage.calls usage).trans (FluidStream.budget box pics reach 0 ts).1,
    FluidStream.report_cost box pics reach 0 (slot 0 i) ts, FluidStream.storage box pics reach 0 ts⟩

private theorem on_steps {R P : ℕ → ℕ → Prop} {s : ℕ} {ts : List ℕ}
    (steps : (s :: ts).IsChain R)
    (test : ∀ j ∈ s :: ts, ∀ l ∈ ts, R j l → P j l) :
    (s :: ts).IsChain P := by
  induction ts generalizing s with
  | nil => exact List.isChain_singleton _
  | cons u us ih =>
    obtain ⟨one,rest⟩ := List.isChain_cons_cons.mp steps
    exact List.isChain_cons_cons.mpr ⟨test s (by simp) u (by simp) one,
      ih rest fun j hj l hl => test j (List.mem_cons_of_mem _ hj) l (List.mem_cons_of_mem _ hl)⟩

private theorem le_end {s t : ℕ} {ts : List ℕ}
    (h : (s :: ts).IsChain (· ≤ ·)) (ht : t ∈ s :: ts) : t ≤ ts.getLastD s := by
  induction ts generalizing s t with
  | nil => simpa using (List.mem_singleton.mp ht).le
  | cons u us ih =>
    obtain ⟨one, rest⟩ := List.isChain_cons_cons.mp h
    rw [List.getLastD_cons]
    rcases List.mem_cons.mp ht with rfl | hj
    · exact one.trans (ih rest (List.mem_cons_self ..))
    · exact ih rest hj

/-- Use the actual chosen schedule. The score table can be an arbitrary
list of integer forecasts. Identity recovery still needs geometric evidence.
Only starts of observed steps are tested. -/
theorem allocated {ms : List (FluidAllocation.Menu ℤ)} {b : ℕ} {v : ℤ} {plan : FluidAllocation.Plan} {τ : ℝ}
    (i : Fin n) (chosen : FluidAllocation.choose (FluidAllocation.compress ms) b = some (v,plan)) (unit : 0 ≤ τ)
    (clock : ∀ s t : ℕ, s < t → dist (time s : ℝ) (time t) ≤ τ * ((t:ℝ)-s))
    (spacing : ∀ s ∈ 0 :: FluidAllocation.order_times ms plan, s < 4 * ms.length →
      FluidSampling.isolated box (radius p k (2*τ)) (measured a k time s) i) :
    Certified a k time slot box (2*τ) i (FluidAllocation.order_times ms plan) b (4 * ms.length) := by
  obtain ⟨_, _, _, len, steps, last⟩ := FluidAllocation.order_schedule chosen
  have bounded (t : ℕ) (ht : t ∈ FluidAllocation.order_times ms plan) : t ≤ 4 * ms.length := by
    have h := steps.imp (S := fun s t => s ≤ t) (fun _ _ a => a.1.le)
    rw [← last]
    exact le_end h (List.mem_cons_of_mem _ ht)
  have ok : (0 :: FluidAllocation.order_times ms plan).IsChain (Good a k time box (2*τ) i) := by
    apply on_steps steps
    intro s hs t ht rel
    have h : (t : ℝ) ≤ s + 2 := by exact_mod_cast rel.2
    refine ⟨(clock s t rel.1).trans ?_, spacing s hs (rel.1.trans_le (bounded t ht))⟩
    linarith only [mul_le_mul_of_nonneg_left h unit]
  simpa only [len, last] using scheduled a k time slot box ok

/-- At a fixed iteration count use the smallest number of uniform intervals
passing the two strict tests. Here ρ is a bound on observed periodic
spacing divided by √2. A shorter gap only improves the estimates.
The interpolation result is in the original plane, using a consistent lift. -/
theorem uniform {H ρ tol : ℝ} (i : Fin n) (hH : 0 ≤ H)
    (margin : 4*p.error k < ρ) (accuracy : p.error k < tol)
    (clock : ∀ j < TrackingBudget.count p k H ρ tol,
      dist (time j : ℝ) (time (j+1)) ≤ H / TrackingBudget.count p k H ρ tol)
    (spacing : ∀ j < TrackingBudget.count p k H ρ tol, ∀ l, l ≠ i →
      (measured a k time j i).sign = (measured a k time j l).sign →
      Real.sqrt 2 * ρ ≤ FluidSampling.gap box (measured a k time j i) (measured a k time j l)) :
    let N := TrackingBudget.count p k H ρ tol
    Certified a k time slot box (H/N) i (List.range' 1 N) N N ∧
    (∀ m, TrackingBudget.Pass p k H ρ tol m → N ≤ m) ∧
    ∀ j < N, ∀ u ∈ Set.Icc (0:ℝ) 1,
      let s := (time j : ℝ)
      let t := (time (j+1) : ℝ)
      s ≤ t → (1-u)*s + u*t ∈ I →
        dist (TrackingBudget.chord ((a i).locate k s) ((a i).locate k t) u)
          ((a i).path ((1-u)*s + u*t)) < tol := by
  intro N
  have pass : TrackingBudget.Pass p k H ρ tol N :=
    (TrackingBudget.count_iff k hH).mpr ⟨margin,accuracy,le_rfl⟩
  refine ⟨?_, fun m h => ((TrackingBudget.count_iff k hH).mp h).2.2, ?_⟩
  · have steps : (0 :: List.range' 1 N).IsChain (fun s t => t = s+1) :=
      List.isChain_range' 0 (N+1) 1
    have ok : (0 :: List.range' 1 N).IsChain (Good a k time box (H/N) i) := by
      apply on_steps steps
      intro s _ t ht eq
      obtain ⟨j, hj, hjt⟩ := List.mem_range'.mp ht
      have hs : s < N := by omega
      subst t
      refine ⟨clock s hs, ?_⟩
      intro l hl sign
      refine lt_of_lt_of_le ?_ (spacing s hs l hl sign)
      unfold radius
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left pass.2.1 (by positivity)
    have endTime : (List.range' 1 N).getLastD 0 = N := by
      cases N with
      | zero => rfl
      | succ m => rw [List.range'_1_concat, List.getLastD_concat, Nat.add_comm]
    simpa only [List.length_range', endTime] using scheduled a k time slot box ok
  · intro j hj u hu s t order inside
    refine lt_of_le_of_lt (TrackingBudget.chord_error k (a i) (time j).property
      (time (j+1)).property order hu inside) ?_
    have h : t - s ≤ H/N := by
      have d := clock j hj
      rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr order)] at d
      exact d
    exact lt_of_le_of_lt (add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h p.speed_nonneg) (by norm_num))) pass.2.2

#print axioms uniform
#print axioms allocated

end TrackingBudgetBridge
