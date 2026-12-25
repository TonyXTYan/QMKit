/-
The theories against which `js/gauge.js` is tested: the Standard Model for any number of generations, SU(5), and what goes wrong without a part of them.
-/
import QMKitChecks.Anomalies
import QMKitChecks.GaugeReps
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# The Standard Model and SU(5)

The sums here are those of `conditions_iff` and `gravity_iff`, with the numbers from `GaugeReps`.

* `sm_free` : the Standard Model has no anomaly, whatever the number of its generations, and with an even number of doublets it has none of Witten's kind either.
* `sm_only` : **its hypercharges are the only ones**. If five fields with these colours and weak charges are to have no anomaly, and the quark doublet has the charge `x ≠ 0`, the others are fixed:
  `−4x`, `2x`, `−3x` and `6x`, up to which of the two antiquarks is called `u`.
* `sm_beta` : with `n` generations and one Higgs doublet, `b` is `4n/3 − 11` for colour, `4n/3 − 43/6` for the weak force and `20n/9 + 1/6` for hypercharge.
* `su5_free`, `su5_beta` : the same for 5̄ + 10 in SU(5), whose `4n/3` is the same for the whole group.
* `su5_holds_sm` : the ten and the five have the states of one generation, with its hypercharges.
* `b_minus_l` : `B − L` has an anomaly of `−n` for `n` generations, which `n` neutrinos without other charges take away.
-/

namespace QMKitChecks.GaugeTheories

/-- A Weyl fermion with charges under SU(3), SU(2) and U(1): how many copies, the states of its two representations, `A` of the first, `T` of each, and the charge. -/
structure Fermion where
  copies : ℚ
  d₃ : ℚ
  d₂ : ℚ
  A : ℚ
  T₃ : ℚ
  T₂ : ℚ
  q : ℚ

/-- A sum over the fermions, each with its copies. -/
def total (l : List Fermion) (f : Fermion → ℚ) : ℚ := (l.map fun x => x.copies * f x).sum

/-- One generation, `n` times, with any hypercharges: the quark doublet, the two antiquarks, the lepton doublet and the antilepton. -/
def matter (n q u d l e : ℚ) : List Fermion :=
  [⟨n, 3, 2, 1, 1 / 2, 1 / 2, q⟩, ⟨n, 3, 1, -1, 1 / 2, 0, u⟩, ⟨n, 3, 1, -1, 1 / 2, 0, d⟩, ⟨n, 1, 2, 0, 0, 1 / 2, l⟩, ⟨n, 1, 1, 0, 0, 0, e⟩]

/-- The six conditions: three gluons, two gluons or W bosons and a B, three Bs, two gravitons and a B. The first is about colour alone, and `witten` counts doublets. -/
structure Free (l : List Fermion) : Prop where
  cubic : total l (fun f => f.A * f.d₂) = 0
  colour : total l (fun f => f.T₃ * f.q * f.d₂) = 0
  weak : total l (fun f => f.T₂ * f.q * f.d₃) = 0
  charges : total l (fun f => f.q * f.q * f.q * (f.d₃ * f.d₂)) = 0
  gravity : total l (fun f => f.q * (f.d₃ * f.d₂)) = 0

theorem sm_free (n : ℚ) : Free (matter n (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1) := by
  constructor <;> simp [total, matter] <;> ring

/-- Four doublets to a generation. -/
theorem sm_witten (n q u d l e : ℚ) : total (matter n q u d l e) (fun f => 2 * f.T₂ * f.d₃) = 4 * n := by
  simp [total, matter]; ring

theorem sm_only {n q u d l e : ℚ} (hn : n ≠ 0) (hq : q ≠ 0) (h : Free (matter n q u d l e)) : l = -3 * q ∧ e = 6 * q ∧ (u = -4 * q ∧ d = 2 * q ∨ u = 2 * q ∧ d = -4 * q) := by
  obtain ⟨_, c, w, t, g⟩ := h
  simp only [total, matter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c w t g
  have c' : d = -2 * q - u := by
    apply mul_left_cancel₀ hn; linear_combination 2 * c
  have w' : l = -3 * q := by
    apply mul_left_cancel₀ hn; linear_combination 2 * w
  subst c' w'
  have g' : e = 6 * q := by
    apply mul_left_cancel₀ hn; linear_combination g
  subst g'
  refine ⟨rfl, rfl, ?_⟩
  have : n * q * ((u + 4 * q) * (u - 2 * q)) = 0 := by linear_combination (-1 / 18 : ℚ) * t
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero hn hq)
  · rcases mul_eq_zero.1 h with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith

/-- `b` from `T` of the adjoint, the sum over the fermions and that over complex scalars. -/
def beta (adjoint fermions scalars : ℚ) : ℚ := -11 / 3 * adjoint + 2 / 3 * fermions + 1 / 3 * scalars

/-- One Higgs doublet with the charge 1/2: one doublet for the weak force, and `2 · 1/4` for hypercharge. For `n = 3` these are −7, −19/6 and 41/6, or 41/10 with the scale 3/5. -/
theorem sm_beta (n : ℚ) :
    beta 3 (total (matter n (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1) fun f => f.T₃ * f.d₂) 0 = 4 * n / 3 - 11 ∧
      beta 2 (total (matter n (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1) fun f => f.T₂ * f.d₃) (1 / 2) = 4 * n / 3 - 43 / 6 ∧
        beta 0 (total (matter n (1 / 6) (-2 / 3) (1 / 3) (-1 / 2) 1) fun f => f.q * f.q * (f.d₃ * f.d₂)) (1 / 2) = 20 * n / 9 + 1 / 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [beta, total, matter] <;> ring

/-- `A` of the 5̄ is −1, and that of the 10 is `5 − 4`, by `GaugeReps.pairs`. -/
theorem su5_free (n : ℚ) : n * -1 + n * (5 - 4) = 0 := by ring

/-- With a 5 of complex and a 24 of real scalars, each of which counts half. For `n = 3` this is −40/3. -/
theorem su5_beta (n : ℚ) : beta 5 (n * (1 / 2) + n * ((5 - 2) / 2)) (1 / 2 + 5 / 2) = 4 * n / 3 - 52 / 3 := by
  simp only [beta]; ring

/-- The hypercharges of the five are `y = (−1/3, −1/3, −1/3, 1/2, 1/2)`. The 5̄ has their opposites, and the 10 the sums of two different ones. -/
theorem su5_holds_sm :
    let y : Fin 5 → ℚ := ![-1 / 3, -1 / 3, -1 / 3, 1 / 2, 1 / 2]
    ((List.finRange 5).map (fun i => -y i) ++ ((List.finRange 5).flatMap fun i => ((List.finRange 5).filter (i < ·)).map fun j => y i + y j)).Perm
      (List.replicate 6 (1 / 6) ++ List.replicate 3 (-2 / 3) ++ List.replicate 3 (1 / 3) ++ List.replicate 2 (-1 / 2) ++ [1]) := by
  decide +kernel

/-- `B − L` over `n` generations: 1/3 for quarks, −1 for leptons, and the opposite for their antiparticles. -/
theorem b_minus_l (n : ℚ) :
    total (matter n (1 / 3) (-1 / 3) (-1 / 3) (-1) 1) (fun f => f.q * (f.d₃ * f.d₂)) = -n ∧ total (matter n (1 / 3) (-1 / 3) (-1 / 3) (-1) 1) (fun f => f.q * f.q * f.q * (f.d₃ * f.d₂)) = -n ∧
      Free (⟨n, 1, 1, 0, 0, 0, 1⟩ :: matter n (1 / 3) (-1 / 3) (-1 / 3) (-1) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [total, matter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · simp only [total, matter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  · constructor <;> simp only [total, matter, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> ring

end QMKitChecks.GaugeTheories
