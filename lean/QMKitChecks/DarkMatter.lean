/-
Dark matter in the lab of universes: that what the lab puts in tips no scale, which particles have a state without electric charge, and the mass of an axion. For
`demos/parts/universe-dark.js`.
-/
import QMKitChecks.GaugeTheories
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# What dark matter could be

* `pair_free` : a fermion and its mirror image add nothing to any triangle, in any representation of any group, so neither does the pair under a new SU(3) tip that one. `kinds_free` : all that `DARK`
  puts in leaves the five sums of the Standard Model's groups as they were, whatever matter there is, and `kinds_even` the number of doublets even or odd as it was.
* `triplet_runs` : the triplet takes `b` of the weak force from −19/6 to −11/6.
* `tipped` : the symmetry on which an axion rests does tip the scale with two gluons, unless the heavy quarks have opposite charges under it.
* `neutral_iff`, `neutral_z` : of the `n` states of a weak multiplet one has no electric charge exactly if `|Y| ≤ T` and `T − Y` is whole, and that one feels the Z boson exactly if `Y ≠ 0`. This is
  the rule of `darkness` for what has no colour.
* `pions_settle` : the energy that pions and an axion have together, at the pion's best place, is `−m_π²f_π² √(1 − 4m_u m_d/(m_u+m_d)² sin²(θ/2))`. `axion_rests` : it is lowest at `θ = 0`, so the strong
  force doesn't tell left from right there. `axion_mass` : **the axion's mass** is `m_a f_a = √(m_u m_d)/(m_u + m_d) · m_π f_π`, and `axion_scale` that it goes as `1/f_a`, as `axionMass` does.

The lab's number, 5.70 µeV for `f_a = 10¹² GeV`, has the next order besides, which is calculated by Grilli di Cortona and others and taken from there. How heavy a particle has to be to make up all dark
matter, and all limits, are from the literature too.
-/

namespace QMKitChecks.DarkMatter

open Real QMKitChecks.GaugeTheories QMKitChecks.Anomalies

/-! ### Nothing tips -/

/-- **A particle and its mirror image** add nothing to a triangle, nor to two gravitons with one boson: `A` is what a generator does to the particle. -/
theorem pair_free {K : Type*} [Field K] (A : Act K) : (A.beside A.conj).cube = 0 ∧ A.line + A.conj.line = 0 :=
  ⟨Act.beside_conj A, by rw [Act.conj_line, add_neg_cancel]⟩

/-- The kinds of dark matter as `DARK` has them, with `y` for the hypercharge of the heavy quark. The new force of the last kind isn't one of these three, so its pair is six singlets here. -/
inductive Kind (y : ℚ) : List Fermion → Prop
  | none : Kind y []
  | triplet : Kind y [⟨1, 1, 3, 0, 0, 2, 0⟩]
  | doublet : Kind y [⟨1, 1, 2, 0, 0, 1 / 2, 1 / 2⟩, ⟨1, 1, 2, 0, 0, 1 / 2, -1 / 2⟩]
  | sterile : Kind y [⟨1, 1, 1, 0, 0, 0, 0⟩]
  | axion : Kind y [⟨1, 3, 1, 1, 1 / 2, 0, -y⟩, ⟨1, 3, 1, -1, 1 / 2, 0, y⟩]
  | hidden : Kind y [⟨6, 1, 1, 0, 0, 0, 0⟩]

lemma total_append (l m : List Fermion) (f : Fermion → ℚ) : total (l ++ m) f = total l f + total m f := by simp [total]

/-- **Dark matter tips nothing**: with each kind a universe holds together exactly if it did without, whatever its matter is. The scalars of two kinds have no triangles at all. -/
theorem kinds_free {y : ℚ} {d : List Fermion} (h : Kind y d) (l : List Fermion) : Free (l ++ d) ↔ Free l := by
  have z : ∀ f ∈ [fun f : Fermion => f.A * f.d₂, fun f => f.T₃ * f.q * f.d₂, fun f => f.T₂ * f.q * f.d₃, fun f => f.q * f.q * f.q * (f.d₃ * f.d₂), fun f => f.q * (f.d₃ * f.d₂)], total d f = 0 := by
    cases h <;> norm_num [total]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at z
  obtain ⟨a, b, c, e, g⟩ := z
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    rw [total_append, a, add_zero] at h1; rw [total_append, b, add_zero] at h2; rw [total_append, c, add_zero] at h3
    rw [total_append, e, add_zero] at h4; rw [total_append, g, add_zero] at h5
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    constructor <;> rw [total_append] <;> simp [*]

/-- And with Witten's condition: the sum that has to be even changes by an even number. -/
theorem kinds_even {y : ℚ} {d : List Fermion} (h : Kind y d) (l : List Fermion) : ∃ k : ℤ, total (l ++ d) (fun f => 2 * f.T₂ * f.d₃) = total l (fun f => 2 * f.T₂ * f.d₃) + 2 * k := by
  rw [total_append]
  cases h
  · exact ⟨0, by simp [total]⟩
  · exact ⟨2, by norm_num [total]⟩
  · exact ⟨1, by norm_num [total]⟩
  · exact ⟨0, by simp [total]⟩
  · exact ⟨0, by simp [total]⟩
  · exact ⟨0, by simp [total]⟩

/-- The triplet makes the weak force fade more slowly at high energies: `b = −11/6` in place of `−19/6`. -/
theorem triplet_runs : beta 2 (3 * (3 * (1 / 2) + 1 / 2)) (1 / 2) = -19 / 6 ∧ beta 2 (3 * (3 * (1 / 2) + 1 / 2) + 2) (1 / 2) = -11 / 6 := by constructor <;> norm_num [beta]

/-- **An axion's symmetry tips the scale with two gluons**: with the charges `x` and `x'` for `Q` and `Qᶜ`, each with `T = ½`, the sum is `(x + x')/2`. It is 0 only if a mass `Q Qᶜ` keeps the symmetry, and
then nothing breaks it and there is no axion. -/
theorem tipped (x x' : ℚ) : 1 / 2 * x + 1 / 2 * x' = 0 ↔ x + x' = 0 := by constructor <;> intro h <;> linarith

/-! ### Without electric charge -/

/-- **Which particles have a dark state**: a weak multiplet with `n` states has `T₃ = (n − 1)/2 − k`, and one of them has the electric charge `T₃ + Y = 0` exactly if `Y = k − (n − 1)/2` for such a `k`. -/
theorem neutral_iff (n : ℕ) (Y : ℚ) : (∃ k < n, ((n : ℚ) - 1) / 2 - k + Y = 0) ↔ |Y| ≤ ((n : ℚ) - 1) / 2 ∧ ∃ z : ℤ, ((n : ℚ) - 1) / 2 + Y = z := by
  constructor
  · rintro ⟨k, hk, h⟩
    have h1 : (k : ℚ) + 1 ≤ n := by exact_mod_cast hk
    have h2 : (0 : ℚ) ≤ k := by positivity
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, k, by push_cast; linarith⟩
  · rintro ⟨h, z, hz⟩
    have ⟨h1, h2⟩ := abs_le.1 h
    have z0 : (0 : ℚ) ≤ z := by linarith
    have z1 : (z : ℚ) < n := by linarith
    have z0' : 0 ≤ z := by exact_mod_cast z0
    lift z to ℕ using z0'
    exact ⟨z, by exact_mod_cast z1, by push_cast at hz; linarith⟩

/-- The Z boson goes by `T₃ − Q sin²θ`. For a state without electric charge that is `−Y`, whatever the angle. -/
theorem neutral_z {T₃ Y s : ℚ} (h : T₃ + Y = 0) : T₃ - (T₃ + Y) * s = -Y ∧ (T₃ - (T₃ + Y) * s = 0 ↔ Y = 0) := by
  have e : T₃ - (T₃ + Y) * s = -Y := by rw [h]; linarith
  exact ⟨e, by rw [e, neg_eq_zero]⟩

/-! ### The axion -/

/-- How the energy of the pion's field at the angle `φ` and the axion's at `θ` goes, in units of `m_π²f_π²/(u + d)`, with `u` and `d` the masses of the two light quarks. -/
noncomputable def tilt (u d θ φ : ℝ) : ℝ := -(u * cos (φ - θ / 2) + d * cos (φ + θ / 2))

/-- What is left once the pion is at its best. -/
noncomputable def settled (u d θ : ℝ) : ℝ := -((u + d) * √(1 - 4 * u * d / (u + d) ^ 2 * sin (θ / 2) ^ 2))

/-- **The pion settles** wherever the axion is, and no angle does better. -/
theorem pions_settle {u d : ℝ} (hu : 0 < u) (hd : 0 < d) (θ : ℝ) : (∀ φ, settled u d θ ≤ tilt u d θ φ) ∧ ∃ φ, tilt u d θ φ = settled u d θ := by
  have hs : 0 < u + d := by positivity
  set A := (u + d) * cos (θ / 2) with hA
  set B := (u - d) * sin (θ / 2) with hB
  have t (φ) : tilt u d θ φ = -(A * cos φ + B * sin φ) := by rw [tilt, cos_sub, cos_add, hA, hB]; ring
  have sq : A ^ 2 + B ^ 2 = (u + d) ^ 2 * (1 - 4 * u * d / (u + d) ^ 2 * sin (θ / 2) ^ 2) := by
    have c := sin_sq_add_cos_sq (θ / 2)
    rw [hA, hB]; field_simp
    linear_combination (u + d) ^ 2 * c
  have r : settled u d θ = -√(A ^ 2 + B ^ 2) := by rw [sq, sqrt_mul (by positivity), sqrt_sq hs.le, settled]
  constructor
  · intro φ
    rw [t, r, neg_le_neg_iff]
    refine le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (A * sin φ - B * cos φ), sin_sq_add_cos_sq φ]
  · rcases eq_or_ne (A ^ 2 + B ^ 2) 0 with h | h
    · have a : A = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
      have b : B = 0 := by nlinarith [sq_nonneg A, sq_nonneg B]
      exact ⟨0, by rw [t, r, h, a, b]; simp⟩
    · have p : 0 < √(A ^ 2 + B ^ 2) := sqrt_pos.2 (lt_of_le_of_ne (by positivity) h.symm)
      have s := sq_sqrt (show 0 ≤ A ^ 2 + B ^ 2 by positivity)
      obtain ⟨φ, h1, h2⟩ : ∃ φ, cos φ = A / √(A ^ 2 + B ^ 2) ∧ sin φ = B / √(A ^ 2 + B ^ 2) := by
        have one : ‖(⟨A / √(A ^ 2 + B ^ 2), B / √(A ^ 2 + B ^ 2)⟩ : ℂ)‖ = 1 := by
          rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one]; field_simp; linarith
        refine ⟨Complex.arg ⟨A / √(A ^ 2 + B ^ 2), B / √(A ^ 2 + B ^ 2)⟩, ?_, ?_⟩
        · rw [Complex.cos_arg (by rw [← norm_ne_zero_iff, one]; norm_num), one, div_one]
        · rw [Complex.sin_arg, one, div_one]
      refine ⟨φ, ?_⟩
      rw [t, r, h1, h2, neg_inj]
      field_simp
      linarith

/-- **The axion rests where the strong force has no preferred direction of time**, at `θ = 0`. -/
theorem axion_rests {u d : ℝ} (hu : 0 < u) (hd : 0 < d) (θ : ℝ) : settled u d 0 ≤ settled u d θ := by
  have hs : 0 < u + d := by positivity
  rw [settled, settled, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) hs.le
  have : 0 ≤ 4 * u * d / (u + d) ^ 2 * sin (θ / 2) ^ 2 := by positivity
  simpa using this

/-- **The axion's mass**: with `θ = a/f`, the energy `m_π²f_π² settled/(u + d)` has the slope 0 at `a = 0` and there bends by `u d/(u + d)² · m_π²f_π²/f²`, which is the square of the mass. -/
theorem axion_mass {u d f mπ fπ : ℝ} (hu : 0 < u) (hd : 0 < d) (hf : f ≠ 0) :
    let V := fun a : ℝ => mπ ^ 2 * fπ ^ 2 / (u + d) * settled u d (a / f)
    deriv V 0 = 0 ∧ deriv (deriv V) 0 = u * d / (u + d) ^ 2 * (mπ * fπ / f) ^ 2 := by
  intro V
  have hs : 0 < u + d := by positivity
  set k := 4 * u * d / (u + d) ^ 2 with hk
  have k1 : k ≤ 1 := by rw [hk, div_le_one (by positivity)]; nlinarith [sq_nonneg (u - d)]
  set C := mπ ^ 2 * fπ ^ 2 with hC
  set g : ℝ → ℝ := fun a => 1 - k * sin (a / f / 2) ^ 2 with hg
  have g0 : g 0 = 1 := by simp [hg]
  have hV : V = fun a => -C * √(g a) := by
    funext a; simp only [V, settled, hg, hC, ← hk]; field_simp
  have dg (a) : HasDerivAt g (-(k * (sin (a / f / 2) * cos (a / f / 2) / f))) a := by
    have h1 : HasDerivAt (fun a : ℝ => a / f / 2) (1 / f / 2) a := ((hasDerivAt_id a).div_const f).div_const 2
    refine (((h1.sin.pow 2).const_mul k).const_sub 1).congr_deriv ?_
    field_simp; ring
  have near : ∀ᶠ a in nhds (0 : ℝ), 0 < g a := by
    have : ContinuousAt g 0 := (dg 0).continuousAt
    exact this.eventually (lt_mem_nhds (by rw [g0]; exact one_pos))
  have dV : ∀ᶠ a in nhds (0 : ℝ), deriv V a = C * k / (2 * f) * (sin (a / f / 2) * cos (a / f / 2)) / √(g a) := by
    filter_upwards [near] with a ha
    rw [hV]
    refine (((dg a).sqrt ha.ne').const_mul (-C)).deriv.trans ?_
    have : 0 < √(g a) := sqrt_pos.2 ha
    field_simp
  constructor
  · rw [dV.self_of_nhds]; simp
  · rw [(show deriv V =ᶠ[nhds 0] _ from dV).deriv_eq]
    have h1 : HasDerivAt (fun a : ℝ => a / f / 2) (1 / f / 2) 0 := ((hasDerivAt_id (0 : ℝ)).div_const f).div_const 2
    have h2 := ((h1.sin.mul h1.cos).const_mul (C * k / (2 * f))).div ((dg 0).sqrt (by rw [g0]; exact one_ne_zero)) (by rw [g0]; simp)
    refine h2.deriv.trans ?_
    simp [g0, hk, hC]
    field_simp; ring

/-- `axionMass`: a mass times its scale is the same for every scale. -/
theorem axion_scale {c f f' : ℝ} (hf : f ≠ 0) (hf' : f' ≠ 0) : c / f * f = c / f' * f' := by field_simp

end QMKitChecks.DarkMatter
