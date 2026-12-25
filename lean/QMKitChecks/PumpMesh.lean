/-
`berryIndex` of `js/rice-mele.js`: the band index from the overlaps of neighbouring states on a mesh over `k` and `θ`.
-/
import QMKitChecks.RiceMele

/-!
# The index on a mesh

The code takes the state of the lower level at every point of a mesh that closes on itself both ways, the phase that the four overlaps round each small square
add up to, brought between `-π` and `π`,
and adds these up over all squares.

* `lower_state` : the two formulas of the code for the state of the lower level are right: it has the energy `-|d|`, the norm 1 and the Bloch vector `-d/|d|`.
* `mesh_whole` : the sum over `2π` is a whole number, for every mesh and every choice of states. So what the code gives next to one is rounding.
* `mesh_gauge` : the phases that the states happen to have make no difference, as long as no overlap is 0. The two formulas may change over anywhere.
* `mesh_reverse` : a loop the other way round gives the opposite number, as long as no square turns by exactly half a turn.

That the whole number is `idealIndex` is proved for the integral, in `PumpWinding.lean`, and not for a mesh with a given number of points.
-/

namespace QMKitChecks.RiceMele

open Finset Matrix Adiabatic
open scoped ComplexConjugate

/-- `lower`: the state of the lower level, with one formula for `z ≥ 0` and another below. -/
noncomputable def lower (d : Fin 3 → ℝ) : ℂ × ℂ :=
  let x := 1 / size d * d 0
  let y := 1 / size d * d 1
  let z := 1 / size d * d 2
  if 0 ≤ z then (⟨-x / (2 * √((1 + z) / 2)), y / (2 * √((1 + z) / 2))⟩, (√((1 + z) / 2) : ℝ))
  else ((√((1 - z) / 2) : ℝ), ⟨-x / (2 * √((1 - z) / 2)), -y / (2 * √((1 - z) / 2))⟩)

/-- **`lower` is the state of the lower level**, of norm 1, and its Bloch vector is the one that the pump starts from. -/
theorem lower_state {d : Fin 3 → ℝ} (h : size d ≠ 0) :
    upA d (lower d).1 (lower d).2 = (-size d : ℝ) * (lower d).1 ∧ upB d (lower d).1 (lower d).2 = (-size d : ℝ) * (lower d).2
    ∧ Complex.normSq (lower d).1 + Complex.normSq (lower d).2 = 1 ∧ bloch (lower d).1 (lower d).2 = lowest d := by
  have hN : size d ^ 2 = d 0 * d 0 + d 1 * d 1 + d 2 * d 2 := by rw [size_sq, dot3]
  obtain ⟨x, hx⟩ : ∃ x, x = 1 / size d * d 0 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / size d * d 1 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 1 / size d * d 2 := ⟨_, rfl⟩
  have x' : d 0 = size d * x := by rw [hx]; field_simp
  have y' : d 1 = size d * y := by rw [hy]; field_simp
  have z' : d 2 = size d * z := by rw [hz]; field_simp
  have u : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    rw [x', y', z'] at hN
    have : size d ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) = size d ^ 2 * 1 := by linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 h) this
  have low : lowest d = ![-x, -y, -z] := by
    funext i; rw [lowest]
    induction i using each
    · simp only [Pi.smul_apply, smul_eq_mul, x']; simp; field_simp
    · simp only [Pi.smul_apply, smul_eq_mul, y']; simp; field_simp
    · simp only [Pi.smul_apply, smul_eq_mul, z']; simp; field_simp
  rw [low, lower]
  simp only [← hx, ← hy, ← hz]
  by_cases h0 : 0 ≤ z
  · rw [ite_eq_left h0]
    have ha := Real.sq_sqrt (by linarith : 0 ≤ (1 + z) / 2)
    have hp : 0 < √((1 + z) / 2) := Real.sqrt_pos.2 (by linarith)
    generalize √((1 + z) / 2) = a at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [upA, x', y', z'] <;> field_simp <;> rw [ha] <;> ring
    · apply Complex.ext <;> simp [upB, x', y', z'] <;> field_simp
      · rw [ha]; linear_combination -u
      · ring
    · simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]; field_simp
      linear_combination u + (4 * a ^ 2 + 2 * (1 + z) - 4) * ha
    · funext i
      induction i using each <;> simp [bloch, Complex.normSq_apply] <;> field_simp
      linear_combination u - (4 * a ^ 2 + 2 * (1 + z) - 4 * z) * ha
  · rw [ite_eq_right h0]
    push Not at h0
    have ha := Real.sq_sqrt (by linarith : 0 ≤ (1 - z) / 2)
    have hp : 0 < √((1 - z) / 2) := Real.sqrt_pos.2 (by linarith)
    generalize √((1 - z) / 2) = a at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [upA, x', y', z'] <;> field_simp
      · rw [ha]; linear_combination -u
      · ring
    · apply Complex.ext <;> simp [upB, x', y', z'] <;> field_simp <;> rw [ha] <;> ring
    · simp only [Complex.normSq_apply, Complex.ofReal_re, Complex.ofReal_im]; field_simp
      linear_combination u + (4 * a ^ 2 + 2 * (1 - z) - 4) * ha
    · funext i
      induction i using each <;> simp [bloch, Complex.normSq_apply] <;> field_simp
      linear_combination -u + (4 * a ^ 2 + 2 * (1 - z) + 4 * z) * ha

/-! ### The sum over the squares -/

/-- `overlap`: the phase of `⟨a|b⟩`. -/
noncomputable def overlap (a b : ℂ × ℂ) : ℝ := Complex.arg (conj a.1 * b.1 + conj a.2 * b.2)

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- `ph` of the code: round the square at `(j, l)`, first along `k`, then along `θ`. In `Fin` the last point is followed by the first. -/
noncomputable def square (u : Fin m → Fin n → ℂ × ℂ) (j : Fin m) (l : Fin n) : ℝ :=
  overlap (u j l) (u (j + 1) l) + overlap (u (j + 1) l) (u (j + 1) (l + 1)) + overlap (u (j + 1) (l + 1)) (u j (l + 1)) + overlap (u j (l + 1)) (u j l)

/-- `Math.atan2(Math.sin(ph), Math.cos(ph))`. -/
noncomputable def wrap (r : ℝ) : ℝ := Complex.arg (Real.cos r + Real.sin r * Complex.I)

/-- `berryIndex`, for any states `u`. -/
noncomputable def meshIndex (u : Fin m → Fin n → ℂ × ℂ) : ℝ := (∑ j, ∑ l, wrap (square u j l)) / (2 * Real.pi)

lemma wrap_arg (r : ℝ) : wrap r = Complex.arg (Complex.exp (r * Complex.I)) := by rw [wrap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

lemma wrap_whole (r : ℝ) : ∃ q : ℤ, wrap r = r + q * (2 * Real.pi) := by
  have h : Complex.exp (wrap r * Complex.I) = Complex.exp (r * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (Complex.exp (r * Complex.I))
    rwa [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul, ← wrap_arg] at this
  obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨q, ?_⟩
  have h2 : ((wrap r : ℝ) : ℂ) * Complex.I = ((r + q * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hq]; push_cast; ring
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2

lemma overlap_back (a b : ℂ × ℂ) : ∃ q : ℤ, overlap b a = -overlap a b + q * (2 * Real.pi) := by
  have e : conj b.1 * a.1 + conj b.2 * a.2 = conj (conj a.1 * b.1 + conj a.2 * b.2) := by simp only [map_add, map_mul, Complex.conj_conj]; ring
  rw [overlap, e, Complex.arg_conj, overlap]
  split_ifs with h
  · exact ⟨1, by rw [h]; push_cast; ring⟩
  · exact ⟨0, by simp⟩

/-- **`berryIndex` is a whole number**, for every mesh and whatever the states are. -/
theorem mesh_whole (u : Fin m → Fin n → ℂ × ℂ) : ∃ q : ℤ, meshIndex u = q := by
  have hpi := Real.pi_pos
  choose f hf using fun j l => wrap_whole (square u j l)
  choose a ha using fun j l => overlap_back (u j l) (u (j + 1) l)
  choose b hb using fun j l => overlap_back (u j l) (u j (l + 1))
  have s1 : ∑ j, ∑ l, overlap (u (j + 1) (l + 1)) (u j (l + 1)) = ∑ j, ∑ l, overlap (u (j + 1) l) (u j l) :=
    sum_congr rfl fun j _ => Equiv.sum_comp (Equiv.addRight (1 : Fin n)) fun l => overlap (u (j + 1) l) (u j l)
  have s2 : ∑ j, ∑ l, overlap (u (j + 1) l) (u (j + 1) (l + 1)) = ∑ j, ∑ l, overlap (u j l) (u j (l + 1)) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin m)) fun j => ∑ l, overlap (u j l) (u j (l + 1))
  refine ⟨∑ j, ∑ l, (a j l + b j l + f j l), ?_⟩
  have e : ∑ j, ∑ l, wrap (square u j l) = (∑ j, ∑ l, ((a j l + b j l + f j l : ℤ) : ℝ)) * (2 * Real.pi) := by
    simp only [hf]
    simp only [square, sum_add_distrib]
    rw [s1, s2]
    simp only [ha, hb, sum_add_distrib, sum_neg_distrib, ← sum_mul, Int.cast_add]
    ring
  rw [meshIndex, e]; push_cast; field_simp

/-! ### What does not matter -/

lemma exp_arg {z : ℂ} (h : z ≠ 0) : Complex.exp (Complex.arg z * Complex.I) = z / ‖z‖ := by
  have := Complex.norm_mul_exp_arg_mul_I z
  have h2 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
  rw [eq_div_iff h2, mul_comm]; exact this

/-- The inner product of two states. -/
noncomputable def inner2 (a b : ℂ × ℂ) : ℂ := conj a.1 * b.1 + conj a.2 * b.2

/-- What a square turns by, as a number on the unit circle: the four inner products multiplied. -/
lemma square_exp (u : Fin m → Fin n → ℂ × ℂ) (h1 : ∀ j l, inner2 (u j l) (u (j + 1) l) ≠ 0) (h2 : ∀ j l, inner2 (u j l) (u j (l + 1)) ≠ 0) (j : Fin m) (l : Fin n) :
    Complex.exp (square u j l * Complex.I) = inner2 (u j l) (u (j + 1) l) / ‖inner2 (u j l) (u (j + 1) l)‖
        * (inner2 (u (j + 1) l) (u (j + 1) (l + 1)) / ‖inner2 (u (j + 1) l) (u (j + 1) (l + 1))‖)
      * conj (inner2 (u j (l + 1)) (u (j + 1) (l + 1)) / ‖inner2 (u j (l + 1)) (u (j + 1) (l + 1))‖)
          * conj (inner2 (u j l) (u j (l + 1)) / ‖inner2 (u j l) (u j (l + 1))‖) := by
  have back : ∀ a b, inner2 b a = conj (inner2 a b) := fun a b => by simp only [inner2, map_add, map_mul, Complex.conj_conj]; ring
  have o : ∀ a b, inner2 a b ≠ 0 → Complex.exp (overlap a b * Complex.I) = inner2 a b / ‖inner2 a b‖ := fun a b h => exp_arg h
  have o' : ∀ a b, inner2 a b ≠ 0 → Complex.exp (overlap b a * Complex.I) = conj (inner2 a b / ‖inner2 a b‖) := fun a b h => by
    have h' : inner2 b a ≠ 0 := by rw [back a b]; exact (map_ne_zero _).2 h
    rw [o b a h', back a b, map_div₀, Complex.conj_ofReal, Complex.norm_conj]
  rw [square, Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_add,
    o _ _ (h1 j l), o _ _ (h2 (j + 1) l), o' _ _ (h1 j (l + 1)), o' _ _ (h2 j l)]

/-- **The phases of the states make no difference**, as long as no two neighbours are orthogonal: each state may be multiplied by any number of size 1. -/
theorem mesh_gauge (u : Fin m → Fin n → ℂ × ℂ) (c : Fin m → Fin n → ℂ) (hc : ∀ j l, ‖c j l‖ = 1) (h1 : ∀ j l, inner2 (u j l) (u (j + 1) l) ≠ 0)
    (h2 : ∀ j l, inner2 (u j l) (u j (l + 1)) ≠ 0) : meshIndex (fun j l => (c j l * (u j l).1, c j l * (u j l).2)) = meshIndex u := by
  have e : ∀ (x y : ℂ) (a b : ℂ × ℂ), inner2 (x * a.1, x * a.2) (y * b.1, y * b.2) = conj x * y * inner2 a b := fun x y a b => by simp only [inner2, map_mul]; ring
  have nz : ∀ j l, c j l ≠ 0 := fun j l => norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)
  have one : ∀ j l, conj (c j l) * c j l = 1 := fun j l => by rw [Complex.conj_mul', hc]; simp
  rw [meshIndex, meshIndex]
  refine congrArg (· / (2 * Real.pi)) (sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_)
  rw [wrap_arg, wrap_arg]
  refine congrArg _ ?_
  rw [square_exp _ (fun j l => by rw [e]; exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (nz _ _)) (nz _ _)) (h1 j l))
    (fun j l => by rw [e]; exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (nz _ _)) (nz _ _)) (h2 j l)), square_exp u h1 h2]
  simp only [e, norm_mul, Complex.norm_conj, hc, one_mul, mul_div_assoc, map_mul, Complex.conj_conj]
  generalize inner2 (u j l) (u (j + 1) l) / _ = z1
  generalize inner2 (u (j + 1) l) (u (j + 1) (l + 1)) / _ = z2
  generalize conj (inner2 (u j (l + 1)) (u (j + 1) (l + 1)) / _) = z3
  generalize conj (inner2 (u j l) (u j (l + 1)) / _) = z4
  calc _ = (conj (c j l) * c j l) * (conj (c (j + 1) l) * c (j + 1) l) * (conj (c (j + 1) (l + 1)) * c (j + 1) (l + 1)) * (conj (c j (l + 1)) * c j (l + 1))
      * (z1 * z2 * z3 * z4) := by ring
    _ = _ := by rw [one, one, one, one]; ring

/-- **The other way round the loop gives the opposite number**: with the points of `θ` taken backwards, as `direction = -1` takes them, if no square turns by
exactly half a turn. -/
theorem mesh_reverse (u : Fin m → Fin n → ℂ × ℂ) (h1 : ∀ j l, inner2 (u j l) (u (j + 1) l) ≠ 0) (h2 : ∀ j l, inner2 (u j l) (u j (l + 1)) ≠ 0)
    (h3 : ∀ j l, wrap (square u j l) ≠ Real.pi) : meshIndex (fun j l => u j (-l)) = -meshIndex u := by
  have back : ∀ a b, inner2 b a = conj (inner2 a b) := fun a b => by simp only [inner2, map_add, map_mul, Complex.conj_conj]; ring
  have g2 : ∀ (j : Fin m) (l : Fin n), inner2 (u j (-l)) (u j (-(l + 1))) = conj (inner2 (u j (-(l + 1))) (u j (-(l + 1) + 1))) := fun j l => by
    rw [back]; congr 2; rw [neg_add, neg_add_cancel_right]
  have one : ∀ j l, wrap (square (fun j l => u j (-l)) j l) = -wrap (square u j (-(l + 1))) := fun j l => by
    have hz : (-(l + 1) + 1 : Fin n) = -l := by rw [neg_add, neg_add_cancel_right]
    have e : Complex.exp (square (fun j l => u j (-l)) j l * Complex.I) = conj (Complex.exp (square u j (-(l + 1)) * Complex.I)) := by
      rw [square_exp _ (fun j l => h1 j (-l)) (fun j l => by rw [g2]; exact (map_ne_zero _).2 (h2 _ _)), square_exp u h1 h2]
      simp only [g2, hz, map_mul, map_div₀, Complex.conj_conj, Complex.conj_ofReal, Complex.norm_conj]
      ring
    have h := h3 j (-(l + 1))
    rw [wrap_arg] at h
    rw [wrap_arg, e, Complex.arg_conj, ite_eq_right h, ← wrap_arg]
  rw [meshIndex, meshIndex, ← neg_div, ← sum_neg_distrib]
  refine congrArg (· / (2 * Real.pi)) (sum_congr rfl fun j _ => ?_)
  simp only [one]
  rw [← sum_neg_distrib]
  exact Equiv.sum_comp ((Equiv.addRight (1 : Fin n)).trans (Equiv.neg (Fin n))) fun l => -wrap (square u j l)

end QMKitChecks.RiceMele
