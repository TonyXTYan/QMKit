import QMKitChecks.FluidIntervalTime
import Mathlib.Topology.Order.IntermediateValue

/-!
# Timing a crossing of a measured level

The readings at the ends of a unit time interval have error at most ε.
Require strict opposite signs after accounting for that error. Continuity
then forces at least one contact. With a temporal Taylor bound T, every
contact lies within (ε + T/8) divided by the absolute change in readings
of the zero of their linear interpolant. Strict monotonicity is an extra
hypothesis for uniqueness. Losing a track alone supplies no level reading.
-/

namespace QMKitChecks.FluidContact
open FluidInterval (Reading mix)
open Set

section
variable {R : Type*} [Field R] [LinearOrder R]

def check (x y ε T : R) : Bool :=
  decide (0 ≤ ε ∧ 0 ≤ T ∧
    ((x + ε < 0 ∧ ε < y) ∨ (y + ε < 0 ∧ ε < x)))

def centre (x y : R) := -x / (y-x)

def radius (x y ε T : R) := (ε + T/8) / |y-x|

theorem check_iff {x y ε T : R} :
    check x y ε T ↔ 0 ≤ ε ∧ 0 ≤ T ∧
      ((x + ε < 0 ∧ ε < y) ∨ (y + ε < 0 ∧ ε < x)) := by simp [check]
end

theorem cast (x y ε T : ℚ) :
    check (x:ℝ) y ε T = check x y ε T ∧
    centre (x:ℝ) y = (↑(centre x y) : ℝ) ∧
    radius (x:ℝ) y ε T = (↑(radius x y ε T) : ℝ) := by
  refine ⟨?_, by simp [centre], by simp [radius]⟩
  rw [Bool.eq_iff_iff, check_iff, check_iff]
  norm_cast

variable {g : ℝ → ℝ} {x y ε T t : ℝ}

/-- A rising observed crossing has the same direction in the true
endpoint levels. A falling crossing has the reverse signs. -/
theorem signs (r : Reading g x y ε T) (ok : check x y ε T) :
    (x < y ∧ g 0 < 0 ∧ 0 < g 1) ∨ (y < x ∧ g 1 < 0 ∧ 0 < g 0) := by
  obtain ⟨e,_,h|h⟩ := check_iff.mp ok
  · left
    obtain ⟨_,_⟩ := h
    obtain ⟨_,_⟩ := abs_le.mp r.start
    obtain ⟨_,_⟩ := abs_le.mp r.finish
    exact ⟨by linarith, by linarith, by linarith⟩
  · right
    obtain ⟨_,_⟩ := h
    obtain ⟨_,_⟩ := abs_le.mp r.start
    obtain ⟨_,_⟩ := abs_le.mp r.finish
    exact ⟨by linarith, by linarith, by linarith⟩

theorem exists_contact (r : Reading g x y ε T) (ok : check x y ε T)
    (cont : ContinuousOn g (Icc 0 1)) : ∃ t ∈ Ioo (0:ℝ) 1, g t = 0 := by
  rcases signs r ok with ⟨_,a,b⟩ | ⟨_,a,b⟩
  · exact intermediate_value_Ioo zero_le_one cont ⟨a,b⟩
  · exact intermediate_value_Ioo' zero_le_one cont ⟨a,b⟩

theorem locates (r : Reading g x y ε T) (ok : check x y ε T)
    (ht : t ∈ Icc (0:ℝ) 1) (hit : g t = 0) :
    |t - centre x y| ≤ radius x y ε T := by
  have d : y-x ≠ 0 := sub_ne_zero.mpr (by
    rcases signs r ok with ⟨a,_⟩ | ⟨a,_⟩
    · exact a.ne'
    · exact a.ne)
  have err := r.interpolation ht (check_iff.mp ok).2.1
  rw [hit, sub_zero] at err
  rw [radius, le_div_iff₀ (abs_pos.mpr d), ← abs_mul]
  convert err using 2
  unfold centre mix
  field_simp
  ring

/-- The affine family with a constant bias reaches the bound exactly. -/
theorem sharp (e : ℝ) (he : 0 ≤ e) (small : e < 1/2) :
    Reading (fun t => t - 1/2 - e) (-1/2) (1/2) e 0 ∧
    check (-1/2) (1/2) e 0 ∧
    (1/2+e:ℝ) ∈ Ioo 0 1 ∧ (1/2+e:ℝ) - 1/2 - e = 0 ∧
    |1/2+e - centre (-1/2) (1/2)| = radius (-1/2) (1/2) e 0 := by
  refine ⟨⟨?_,?_,?_⟩,check_iff.mpr ⟨he,le_rfl,Or.inl ⟨by linarith,small⟩⟩,
    ⟨by linarith,by linarith⟩,by ring,?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · intro t _
    refine ⟨1, ?_, ?_⟩ <;> ring_nf <;> simp
  · norm_num [centre, radius, abs_of_nonneg he, add_sub_cancel_left]

end QMKitChecks.FluidContact
