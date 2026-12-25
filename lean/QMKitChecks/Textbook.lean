/-
From the spinors and rules of `demos/parts/feynman.js` to rates that stand in textbooks: the pieces of the other files put together.
-/
import QMKitChecks.Colour
import QMKitChecks.HiggsDecays
import QMKitChecks.Loops
import QMKitChecks.Reactions
import QMKitChecks.Traces

/-!
# From spinors to the numbers in textbooks

`Traces.lean` has `|ℳ|²` for the diagrams of the code, and `Kinematics.lean`, `ThreeBody.lean` and `Reactions.lean` what a rate is. Here both are put together, so that each theorem
starts from the waves and rules of the code and ends at a formula. `sigma` and `gamma` are `|ℳ|²` over the phase space of two, for a collision and for a decay, with the momenta of
`collide` put in.

* `sigma_eq` : if `|ℳ|²` comes to a function of `cos θ`, then `sigma` is the code's `angular` over all directions.
* `muon_pairs` : **`e⁻e⁺ → μ⁻μ⁺`**, `σ = 4πα²/(3s) · √(1 − 4n²/s)/√(1 − 4m²/s) · (1 + 2m²/s)(1 + 2n²/s)` with both masses.
* `neutral_pairs` : **`pairs` in `rates.js`**, photon and Z together with the width of the Z, for any charge, isospin and number of colours. So what `Loops.lean` begins with is derived.
* `muon_rate` : **the muon's rate** `G²M⁵/(192π³)`, from the diagram with a heavy W, for an electron without mass.
* `two_ways_sum`, `moller_square`, `bhabha_square` : two diagrams with swapped fermions and the sign between them, for any colours in front of them.
* `moller_bhabha`, `moller_bhabha_angular` : **Møller and Bhabha scattering** without masses, by `s, t, u` and as `dσ/dΩ`.
* `quarks_alike`, `quarks_unlike` : **quarks by a gluon**, of one kind, quark and antiquark, and of two kinds with any masses, `(4/9) g⁴ (s² + u²)/t²` without.
* `boson_rate`, `boson_rates`, `higgs_rate` : **the widths** of Z and W into fermions, `N G M³/(3√2π) [(T₃ − Q sin²θ)² + (Q sin²θ)²]` and `N |V|² G M³/(6√2π)`, and `toFermions` for the
  Higgs.
* `compton_rest`, `klein_nishina`, `klein_total` : **Klein and Nishina's formula** about an electron at rest, and that the code's sum about the common middle is the same rate.
* `thomson` : for soft light it tends to `8πα²/(3m²)`.
* `line_ward`, `annihilate_square`, `into_light` : **`e⁻e⁺ → γγ`** with the electron's mass, `|ℳ|²` and the whole rate.

Not here: that the diagrams named are all there are, a charge that runs, and the `t` diagram of `e⁻e⁺ → e⁻e⁺` with a Z. The spins that come in are averaged over and those that go out
summed, as `squared` does. An overall sign or phase of `ℳ` is not kept where nothing depends on it.
-/

namespace QMKitChecks.Textbook

open Matrix hiding row vec
open MeasureTheory Set
open Minkowski Spinors Polarisation Traces Kinematics
open Reactions (rdot collide angular rdot_cast)
open Complex (I)
open scoped ComplexConjugate ENNReal Real

/-! ### The momenta of a collision -/

section Collision

variable {a b c d E : ℝ}

/-- What the proofs about `|ℳ|²` ask of four momenta, for those of `collide`: on shell, what goes in comes out, and `s`, `t`, `u`. -/
theorem collision (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a + b < E) (hcd : c + d < E) (θ : ℝ) :
    let p := collide a b c d E θ
    (OnShell (p 0) a ∧ OnShell (p 1) b ∧ OnShell (p 2) c ∧ OnShell (p 3) d) ∧ vec (p 0) + vec (p 1) = vec (p 2) + vec (p 3)
      ∧ dot (vec (p 0) + vec (p 1)) (vec (p 0) + vec (p 1)) = (E ^ 2 : ℝ) ∧ dot (vec (p 0) - vec (p 2)) (vec (p 0) - vec (p 2)) = (rdot (p 0 - p 2) (p 0 - p 2) : ℝ)
      ∧ dot (vec (p 0) - vec (p 3)) (vec (p 0) - vec (p 3)) = (rdot (p 0 - p 3) (p 0 - p 3) : ℝ) := by
  intro p
  have hp := momentum_pos ha hb hab
  have hq := momentum_pos hc hd hcd
  have sh := fun i => Reactions.collide_shell a b c d E θ i
  have pos : ∀ i, 0 < p i 0 := by
    intro i
    fin_cases i <;> simp only [p, collide, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val] <;> exact energy_pos _ ‹_›
  have on : ∀ i, OnShell (p i) (![a, b, c, d] i) := fun i => ⟨pos i, by have := sh i; simp only [rdot] at this; simp only [p]; linarith⟩
  obtain ⟨h1, h2⟩ := Reactions.collide_adds ha hb hc hd hab hcd θ
  have m := (Reactions.mandelstam ha hb hc hd hab hcd θ).1
  have add : ∀ q r : Real4, vec q + vec r = vec (q + r) := fun q r => by ext; simp [vec]
  have sub : ∀ q r : Real4, vec q - vec r = vec (q - r) := fun q r => by ext; simp [vec]
  refine ⟨⟨on 0, on 1, on 2, on 3⟩, ?_, ?_, ?_, ?_⟩
  · rw [add, add]; exact congrArg vec (h1.trans h2.symm)
  · rw [add, ← m, rdot_cast]; rfl
  · rw [sub, rdot_cast]; rfl
  · rw [sub, rdot_cast]; rfl

/-- `σ = 1/(4√((p₁·p₂)² − a²b²)) ∫ |ℳ|² dΦ₂`, the rate for the flux of one pair, where `|ℳ|²` is any number that the four momenta fix. The momenta are those of `collide`. -/
noncomputable def sigma (a b c d E : ℝ) (M2 : (Fin 4 → Real4) → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (4 * √(rdot (collide a b c d E 0 0) (collide a b c d E 0 1) ^ 2 - a ^ 2 * b ^ 2)))
    * lipsTwo E c d fun x => ENNReal.ofReal (M2 (collide a b c d E (Real.arccos x.2)))

/-- If `|ℳ|²` comes to `f(cos θ)`, then `σ` is the code's `angular` over all directions. -/
theorem sigma_eq (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : a + b < E) (hcd : c + d < E) {M2 : (Fin 4 → Real4) → ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (h0 : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 ≤ f x) (h : ∀ x ∈ Ioo (-1 : ℝ) 1, M2 (collide a b c d E (Real.arccos x)) = f x) :
    sigma a b c d E M2 = ENNReal.ofReal (2 * π * ∫ x in (-1 : ℝ)..1, angular a b c d E (f x)) := by
  have hp := momentum_pos ha hb hab
  have hq := momentum_pos hc hd hcd
  have hE : 0 < E := by linarith
  have e := Reactions.cross_section ha hb hc hd hab hcd (fun x => M2 (collide a b c d E (Real.arccos x))) 0
  have g : ∀ x ∈ Ioo (-1 : ℝ) 1, 0 ≤ angular a b c d E (f x) := fun x hx => mul_nonneg (h0 x hx) (by positivity)
  have cont : ContinuousOn (fun x => angular a b c d E (f x)) (Icc (-1) 1) := hf.mul continuousOn_const
  have same : ∀ x ∈ Ioo (-1 : ℝ) 1, ENNReal.ofReal (angular a b c d E (M2 (collide a b c d E (Real.arccos x)))) = ENNReal.ofReal (angular a b c d E (f x)) := fun x hx => by rw [h x hx]
  rw [sigma, e, setLIntegral_congr_fun measurableSet_Ioo same, ← ofReal_integral_eq_lintegral_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num), ENNReal.ofReal_mul (p := 2 * π) (by positivity)]
  · exact (cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall g)

/-- `∫ (a + bx + cx²) dx` from −1 to 1. -/
theorem parabola (a b c : ℝ) : ∫ x in (-1 : ℝ)..1, (a + b * x + c * x ^ 2) = 2 * a + 2 * c / 3 := by
  have d : ∀ x : ℝ, HasDerivAt (fun x => a * x + b * x ^ 2 / 2 + c * x ^ 3 / 3) (a + b * x + c * x ^ 2) x := by
    intro x
    have := (((hasDerivAt_id x).const_mul a).add (((hasDerivAt_pow 2 x).const_mul b).div_const 2)).add (((hasDerivAt_pow 3 x).const_mul c).div_const 3)
    refine this.congr_deriv ?_
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => d x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- `t` and `u` for two of one mass in and two of one mass out: `m² + n² − t = s/2 − 2pq cos θ`, and with `+` for `u`. -/
theorem even_masses {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (h : m + m < E) (h' : n + n < E) (θ : ℝ) :
    let p := collide m m n n E θ
    rdot (p 0 - p 2) (p 0 - p 2) - m ^ 2 - n ^ 2 = -(E ^ 2 / 2 - 2 * momentum E m m * momentum E n n * Real.cos θ)
      ∧ rdot (p 0 - p 3) (p 0 - p 3) - m ^ 2 - n ^ 2 = -(E ^ 2 / 2 + 2 * momentum E m m * momentum E n n * Real.cos θ) := by
  have hE : 0 < E := by linarith
  have e : ∀ m, 0 ≤ m → m + m < E → energy m (momentum E m m) = E / 2 ∧ momentum E m m ^ 2 = E ^ 2 / 4 - m ^ 2 := by
    intro m hm h
    constructor
    · rw [energy_share hm hm h]; field_simp; ring
    · rw [momentum_sq hm hm h]; field_simp; ring
  obtain ⟨e₁, q₁⟩ := e m hm h
  obtain ⟨e₂, q₂⟩ := e n hn h'
  have x := Real.sin_sq_add_cos_sq θ
  constructor <;> simp only [collide, rdot, cons_val, Pi.sub_apply, e₁, e₂]
  · linear_combination -q₁ - q₂ - momentum E n n ^ 2 * x
  · linear_combination -q₁ - q₂ - momentum E n n ^ 2 * x

/-- Without masses `t = −s(1 − cos θ)/2` and `u = −s(1 + cos θ)/2`. -/
theorem no_masses (hE : 0 < E) (θ : ℝ) :
    let p := collide 0 0 0 0 E θ
    rdot (p 0 - p 2) (p 0 - p 2) = -(E ^ 2 * (1 - Real.cos θ) / 2) ∧ rdot (p 0 - p 3) (p 0 - p 3) = -(E ^ 2 * (1 + Real.cos θ) / 2) ∧ momentum E 0 0 = E / 2 := by
  have q : momentum E 0 0 = E / 2 := by
    rw [momentum, ite_eq_right (by linarith), show (E ^ 2 - (0 + 0) ^ 2) * (E ^ 2 - (0 - 0) ^ 2) = (E ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    field_simp
  obtain ⟨h1, h2⟩ := even_masses (m := 0) (n := 0) le_rfl le_rfl (by simpa using hE) (by simpa using hE) θ
  rw [q] at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2, q⟩

end Collision

/-! ### A pair into another pair -/

/-- `Σ|ℳ|²` of `e⁻e⁺ → μ⁻μ⁺` through a photon, averaged over the four choices of spins that come in. -/
noncomputable def photonMean (c c' m n s : ℝ) (p : Fin 4 → Real4) : ℝ := 1 / 4 * ∑ i, ∑ j, ∑ f, ∑ g, ‖photonPair c c' (p 0) (p 1) (p 2) (p 3) m n s i j f g‖ ^ 2

/-- **`e⁻e⁺ → μ⁻μ⁺`**, from the spinors to the whole rate, with both masses: `σ = 4πα²/(3s) · √(1 − 4n²/s)/√(1 − 4m²/s) · (1 + 2m²/s)(1 + 2n²/s)`. -/
theorem muon_pairs {m n E α c c' : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (h : 2 * m < E) (h' : 2 * n < E) (hc : c * c' = 4 * π * α) :
    sigma m m n n E (photonMean c c' m n (E ^ 2)) = ENNReal.ofReal (4 * π * α ^ 2 / (3 * E ^ 2) * (√(1 - 4 * n ^ 2 / E ^ 2) / √(1 - 4 * m ^ 2 / E ^ 2))
      * ((1 + 2 * m ^ 2 / E ^ 2) * (1 + 2 * n ^ 2 / E ^ 2))) := by
  have hE : 0 < E := by linarith
  have h : m + m < E := by linarith
  have h' : n + n < E := by linarith
  have e : ∀ m, 0 ≤ m → m + m < E → momentum E m m = E / 2 * √(1 - 4 * m ^ 2 / E ^ 2) ∧ momentum E m m ^ 2 = E ^ 2 / 4 - m ^ 2 := by
    intro m hm h
    have e : momentum E m m ^ 2 = E ^ 2 / 4 - m ^ 2 := by rw [momentum_sq hm hm h]; field_simp; ring
    refine ⟨?_, e⟩
    have r : 0 ≤ 1 - 4 * m ^ 2 / E ^ 2 := by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    rw [← Real.sqrt_sq (momentum_nonneg hm hm E), ← Real.sqrt_sq (by positivity : 0 ≤ E / 2 * √(1 - 4 * m ^ 2 / E ^ 2)), e, mul_pow, Real.sq_sqrt r]
    congr 1; field_simp; ring
  obtain ⟨e₁, q₁⟩ := e m hm h
  obtain ⟨e₂, q₂⟩ := e n hn h'
  have p1 := momentum_pos hm hm h
  have p2 := momentum_pos hn hn h'
  have r1 : √(1 - 4 * m ^ 2 / E ^ 2) ≠ 0 := fun z => by rw [z, mul_zero] at e₁; linarith
  let A := 2 * momentum E m m * momentum E n n
  rw [sigma_eq (f := fun x => 1 / 4 * (8 * (c * c') ^ 2 * ((E ^ 2 / 2 - A * x) ^ 2 + (E ^ 2 / 2 + A * x) ^ 2 + 2 * E ^ 2 * (m ^ 2
      + n ^ 2)) / (E ^ 2) ^ 2)) hm hm hn hn h h' (Continuous.continuousOn (by fun_prop))
    (fun x _ => by positivity)]
  · congr 1
    have : ∀ x, angular m m n n E (1 / 4 * (8 * (c * c') ^ 2 * ((E ^ 2 / 2 - A * x) ^ 2 + (E ^ 2 / 2 + A * x) ^ 2 + 2 * E ^ 2 * (m ^ 2 + n ^ 2)) / (E ^ 2) ^ 2))
        = momentum E n n / (64 * π * π * E * E * momentum E m m) * (2 * (c * c') ^ 2 / E ^ 4) * (E ^ 4 / 2 + 2 * E ^ 2 * (m ^ 2 + n ^ 2)) + 0 * x
          + momentum E n n / (64 * π * π * E * E * momentum E m m) * (2 * (c * c') ^ 2 / E ^ 4) * (2 * A ^ 2) * x ^ 2 := by
      intro x; rw [angular]; field_simp; ring
    simp only [this]
    rw [parabola, hc]
    have hA : A ^ 2 = 4 * (E ^ 2 / 4 - m ^ 2) * (E ^ 2 / 4 - n ^ 2) := by simp only [A]; rw [mul_pow, mul_pow, q₁, q₂]; ring
    rw [hA, show momentum E n n / (64 * π * π * E * E * momentum E m m) = √(1 - 4 * n ^ 2 / E ^ 2) / √(1 - 4 * m ^ 2 / E ^ 2) / (64 * π * π * E * E) by rw [e₁, e₂]; field_simp]
    generalize √(1 - 4 * n ^ 2 / E ^ 2) / √(1 - 4 * m ^ 2 / E ^ 2) = w
    field_simp; ring
  · intro x hx
    obtain ⟨⟨o₁, o₂, o₃, o₄⟩, keep, hs, ht, hu⟩ := collision hm hm hn hn h h' (Real.arccos x)
    obtain ⟨t, u⟩ := even_masses hm hn h h' (Real.arccos x)
    rw [Real.cos_arccos hx.1.le hx.2.le] at t u
    rw [photonMean, photon_pair c c' o₁ o₂ o₃ o₄ keep hs ht hu (by positivity), t, u, neg_sq, neg_sq]

/-- `Σ|ℳ|²` of `e⁻e⁺ → f f̄` through photon and Z, with no masses but that of the Z, averaged over the spins that come in and summed over the `N` colours of a pair of quarks, which are
those of one quark, `δ_ab`. -/
noncomputable def neutralMean (N : ℕ) (c c' l r l' r' s MZ width : ℝ) (p : Fin 4 → Real4) : ℝ :=
  1 / 4 * ∑ a : Fin N, ∑ b : Fin N, ∑ i, ∑ j, ∑ f, ∑ g,
    ‖(if a = b then 1 else 0) * neutralPair c c' l r l' r' (share (s - 0 * 0) 0) (share (s - MZ * MZ) (MZ * width)) MZ (p 0) (p 1) (p 2) (p 3) i j f g‖ ^ 2

/-- **`pairs` in `rates.js`** is what the two diagrams give, with the strengths that `hands` in the code has: `−eQ` for the photon, `−(g/cos θ)(T₃ − Q sin²θ)` and `(g/cos θ) Q sin²θ` for
the two hands at the Z. The width of the Z is in its propagator, and at the energy `m_Z` that is all that keeps the rate finite. -/
theorem neutral_pairs {E : ℝ} (hE : 0 < E) (N : ℕ) (e gz MZ width T₃ Q s2 : ℝ) :
    sigma 0 0 0 0 E (neutralMean N (-e * -1) (-e * Q) (-gz * (-1 / 2 - -1 * s2)) (gz * -1 * s2) (-gz * (T₃ - Q * s2)) (gz * Q * s2) (E ^ 2) MZ width)
      = ENNReal.ofReal (Loops.pairs (e ^ 2) (gz ^ 2) (E ^ 2) MZ width N T₃ Q s2) := by
  have h : (0 : ℝ) + 0 < E := by simpa using hE
  let A : Fin 2 → Fin 2 → ℝ := fun i j => (-e ^ 2 * Q + gz ^ 2 * Loops.near (-1 / 2) (-1) s2 i * Loops.near T₃ Q s2 j * (E ^ 2 * (E ^ 2 - MZ * MZ) / ((E ^ 2 - MZ * MZ) * (E ^ 2
      - MZ * MZ) + MZ * width * (MZ * width)))) ^ 2
    + (gz ^ 2 * Loops.near (-1 / 2) (-1) s2 i * Loops.near T₃ Q s2 j * (-E ^ 2 * (MZ * width) / ((E ^ 2 - MZ * MZ) * (E ^ 2 - MZ * MZ) + MZ * width * (MZ * width)))) ^ 2
  have n : ∀ l r : ℝ, ‖((-e * -1 : ℝ) : ℂ) * ((-e * Q : ℝ) : ℂ) * share (E ^ 2 - 0 * 0) 0 + (l : ℂ) * (r : ℂ) * share (E ^ 2 - MZ * MZ) (MZ * width)‖ ^ 2
      = ((-e ^ 2 * Q + l * r * (E ^ 2 * (E ^ 2 - MZ * MZ) / ((E ^ 2 - MZ * MZ) * (E ^ 2 - MZ * MZ) + MZ * width * (MZ * width)))) ^ 2
        + (l * r * (-E ^ 2 * (MZ * width) / ((E ^ 2 - MZ * MZ) * (E ^ 2 - MZ * MZ) + MZ * width * (MZ * width)))) ^ 2) / E ^ 4 := by
    intro l r
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [share, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [← sq (E ^ 2 - MZ * MZ), ← sq (MZ * width)]
    generalize E ^ 2 - MZ * MZ = a
    generalize MZ * width = b
    rcases eq_or_ne (a ^ 2 + b ^ 2) 0 with z | z
    · simp only [z, div_zero]; field_simp; ring
    · field_simp; ring
  have q := (no_masses hE 0).2.2
  rw [sigma_eq (f := fun x => N * (1 / 4 * ∑ i, ∑ j, A i j * (if i = j then (1 + x) ^ 2 else (1 - x) ^ 2))) le_rfl le_rfl le_rfl le_rfl h h
    (Continuous.continuousOn (by simp only [Fin.sum_univ_two]; simp only [Fin.isValue, ite_true, zero_ne_one, one_ne_zero, ite_false]; fun_prop))
    (fun x _ => by have : ∀ i j, 0 ≤ A i j := fun i j => by positivity
                   exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (this i j) (by split_ifs <;> positivity))))]
  · congr 1
    have := Loops.four_hands A N (E ^ 2)
    rw [Loops.pairs, show Loops.handsSum (e ^ 2) (gz ^ 2) (E ^ 2) MZ width T₃ Q s2 = ∑ i, ∑ j, A i j from rfl, ← this]
    congr 2
    funext x
    rw [angular, q]; field_simp
  · intro x hx
    obtain ⟨⟨o₁, o₂, o₃, o₄⟩, keep, hs, ht, hu⟩ := collision (a := 0) (b := 0) (c := 0) (d := 0) le_rfl le_rfl le_rfl le_rfl h h (Real.arccos x)
    obtain ⟨t, u, -⟩ := no_masses hE (Real.arccos x)
    rw [Real.cos_arccos hx.1.le hx.2.le] at t u
    have k := neutral_pair (-e * -1) (-e * Q) (-gz * (-1 / 2 - -1 * s2)) (gz * -1 * s2) (-gz * (T₃ - Q * s2)) (gz * Q * s2) (share (E ^ 2 - 0 * 0) 0) (share (E ^ 2 - MZ * MZ) (MZ * width)) MZ
      o₁ o₂ o₃ o₄ keep hs ht hu
    rw [n, n, n, n, t, u] at k
    rw [neutralMean]
    generalize neutralPair (-e * -1) (-e * Q) _ _ _ _ _ _ _ _ _ _ _ = P at k ⊢
    have col : ∀ a b : Fin N, ∑ i, ∑ j, ∑ f, ∑ g, ‖(if a = b then 1 else 0) * P i j f g‖ ^ 2 = if a = b then ∑ i, ∑ j, ∑ f, ∑ g, ‖P i j f g‖ ^ 2 else 0 := by
      intro a b
      split_ifs <;> simp
    simp only [col, k, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_two, Fin.isValue, zero_ne_one, one_ne_zero,
      ite_false, A, Loops.near, cons_val_zero, cons_val_one]
    field_simp
    ring

/-! ### The muon's decay -/

/-- `rdot` for the vectors that the amplitudes have. -/
theorem rdot_cast' (p q : Real4) : ((rdot p q : ℝ) : ℂ) = dot (Spinors.vec p) (Spinors.vec q) := rdot_cast p q

/-- The four-momentum of a particle with the mass `m` that flies with `p⃗`. -/
noncomputable def fly (m : ℝ) (p : QMKitChecks.Collapse.Space) : Real4 := ![energy m ‖p‖, p 0, p 1, p 2]

/-- `Σ|ℳ|²` of `μ⁻ → ν_μ e⁻ ν̄_e`, averaged over the muon's two spins, for a muon of the mass `M` at rest and an electron without mass. The three have the momenta `p`, `−p − q` and `q`. -/
noncomputable def muonMean (g W M : ℝ) (p q : QMKitChecks.Collapse.Space) : ℝ :=
  1 / 2 * ∑ i, ∑ f, ‖muonDecay g W ![M, 0, 0, 0] (fly 0 p) (fly 0 (-p - q)) (fly 0 q) M 0 i f‖ ^ 2

theorem fly_shell {p : QMKitChecks.Collapse.Space} (h : p ≠ 0) : OnShell (fly 0 p) 0 ∧ fly 0 p 0 = ‖p‖ ∧ ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  have e : energy 0 ‖p‖ = ‖p‖ := by rw [energy, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  have n : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  exact ⟨⟨by simp [fly, e, h], by simp [fly, e, n]⟩, by simp [fly, e], n⟩

/-- Which is what `Reactions.muon` takes from Fermi. -/
theorem muon_mean {g W G : ℝ} (hW : W ≠ 0) (hG : G / √2 = g ^ 2 / (8 * W ^ 2)) {p q : QMKitChecks.Collapse.Space} (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p + q ≠ 0) :
    let M := ‖p‖ + ‖p + q‖ + ‖q‖
    ENNReal.ofReal (muonMean g W M p q) = Reactions.fermi G M (‖p‖, ‖p + q‖, ‖q‖) := by
  intro M
  have r0 : -p - q ≠ 0 := by rw [← neg_add']; exact neg_ne_zero.2 hpq
  have rn : ‖-p - q‖ = ‖p + q‖ := by rw [← neg_add', norm_neg]
  obtain ⟨o₁, e₁, n₁⟩ := fly_shell hp
  obtain ⟨o₂, e₂, n₂⟩ := fly_shell r0
  obtain ⟨o₃, e₃, n₃⟩ := fly_shell hq
  have M0 : 0 < M := by have := norm_pos_iff.2 hp; positivity
  have o : OnShell ![M, 0, 0, 0] M := ⟨by simpa using M0, by simp⟩
  have h := muon_decay o o₁ o₂ o₃ hW hG
  rw [← rdot_cast' , ← rdot_cast'] at h
  have h : ∑ i, ∑ f, ‖muonDecay g W ![M, 0, 0, 0] (fly 0 p) (fly 0 (-p - q)) (fly 0 q) M 0 i f‖ ^ 2 = 128 * G ^ 2 * (rdot ![M, 0, 0, 0] (fly 0 q) * rdot (fly 0 (-p - q)) (fly 0 p)) := by
    exact_mod_cast h
  rw [muonMean, h, Reactions.fermi]
  congr 1
  rw [rn] at e₂ n₂
  have a : rdot ![M, 0, 0, 0] (fly 0 q) = M * ‖q‖ := by simp [rdot, e₃]
  have b : rdot (fly 0 (-p - q)) (fly 0 p) = (M ^ 2 - 2 * M * ‖q‖) / 2 := by
    rw [rdot, e₁, e₂]
    simp only [PiLp.sub_apply, PiLp.neg_apply] at n₂
    simp only [fly, cons_val, PiLp.sub_apply, PiLp.neg_apply, M]
    linear_combination -(n₁ + n₂ - n₃) / 2
  rw [a, b]; ring

/-- **The muon's rate**, from the spinors to `G²M⁵/(192π³)`: the sum of the averaged `|ℳ|²` over all momenta of the three, `(2π)⁴ δ⁴(P − Σp) Π d³p/((2π)³ 2E)`, is `2M` times that. As in
`ThreeBody.lean` any function `h` of the whole energy stands for its delta function, so this holds for a muon of every mass. -/
theorem muon_rate {g W G : ℝ} (hW : W ≠ 0) (hG : G / √2 = g ^ 2 / (8 * W ^ 2)) {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ q : QMKitChecks.Collapse.Space, ∫⁻ p : QMKitChecks.Collapse.Space, ENNReal.ofReal ((2 * π) ^ 4 / (((2 * π) ^ 3 * (2 * ‖p‖)) * ((2 * π) ^ 3 * (2 * ‖p + q‖)) * ((2 * π) ^ 3 * (2 * ‖q‖))))
      * ENNReal.ofReal (muonMean g W (‖p‖ + ‖p + q‖ + ‖q‖) p q) * h (‖p‖ + ‖p + q‖ + ‖q‖)
      = ∫⁻ M in Ioi (0 : ℝ), h M * (ENNReal.ofReal (2 * M) * ENNReal.ofReal (G ^ 2 * M ^ 5 / (192 * π ^ 3))) := by
  let F : ℝ × ℝ × ℝ → ℝ≥0∞ := fun e => Reactions.fermi G (e.1 + e.2.1 + e.2.2) e
  have hF : Measurable F := by unfold F Reactions.fermi; fun_prop
  have en : ∀ p : QMKitChecks.Collapse.Space, energy 0 ‖p‖ = ‖p‖ := fun p => by rw [energy, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  have ne : ∀ c : QMKitChecks.Collapse.Space, ∀ᵐ p : QMKitChecks.Collapse.Space, p ≠ c := fun c => (measure_eq_zero_iff_ae_notMem (s := {c})).1 (measure_singleton c)
  trans ThreeBody.threeBody 0 0 0 F h
  · refine lintegral_congr_ae ((ne 0).mono fun q hq => lintegral_congr_ae ?_)
    filter_upwards [ne 0, ne (-q)] with p hp hpq
    simp only [en]
    rw [muon_mean hW hG hp hq fun z => hpq (eq_neg_of_add_eq_zero_left z)]
  rw [ThreeBody.three_body le_rfl le_rfl le_rfl hF hh]
  simp only [add_zero]
  refine setLIntegral_congr_fun measurableSet_Ioi fun M hM => ?_
  have hM : 0 < M := hM
  have l : ThreeBody.lipsThree M 0 0 0 F = ThreeBody.lipsThree M 0 0 0 (Reactions.fermi G M) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have s0 : 0 < s := by simpa using hs.1
    have s1 : s < M ^ 2 := by simpa using hs.2
    have r0 := Real.sqrt_pos.2 s0
    have r1 : √s + 0 < M := by rw [add_zero]; exact (Real.sqrt_lt' hM).2 s1
    have a := energies_add (E := √s) le_rfl le_rfl (by simpa using r0)
    have b := energies_add r0.le le_rfl r1
    have sum : ∀ c, ThreeBody.moved √s (momentum M √s 0) 0 (momentum √s 0 0) c + ThreeBody.moved √s (momentum M √s 0) 0 (momentum √s 0 0) (-c) + energy 0 (momentum M √s 0) = M := by
      intro c
      rw [ThreeBody.moved, ThreeBody.moved]
      generalize energy √s (momentum M √s 0) = x at *
      field_simp
      linear_combination x * a + √s * b
    simp only [F, sum]
  have m := Reactions.muon hM G
  simp only [l]
  rw [← m, ← mul_assoc (ENNReal.ofReal (2 * M)), ← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity), ENNReal.ofReal_one, one_mul]

/-! ### Two fermions of one kind: diagrams with a sign between them -/

/-- A wave that has one hand only. All waves without mass do. -/
def OneHand (w : Spin → ℂ) : Prop := w ∘ Sum.inl = 0 ∨ w ∘ Sum.inr = 0

theorem one_hand_waves (p : Real4) (h : Bool) : OneHand (u p 0 h) ∧ OneHand (v p 0 h) := by
  have e : ∀ a χ, halves a 0 χ ∘ Sum.inr = 0 ∧ halves 0 a χ ∘ Sum.inl = 0 := by intro a χ; constructor <;> ext i <;> simp [halves]
  have n : minus p 0 = 0 := by simp [minus]
  cases h
  · exact ⟨.inr (by simp [u, n, e]), .inl (by simp [v, n, e])⟩
  · exact ⟨.inl (by simp [u, n, e]), .inr (by simp [v, n, e])⟩

/-- With the two rows, or the two columns, swapped, the product of two currents of one hand changes its sign: the sign between the two diagrams makes them add up. -/
theorem swap_rows (χ ψ χ' ψ' : Spin → ℂ) :
    dot (current 1 0 χ' ψ) (current 1 0 χ ψ') = -dot (current 1 0 χ ψ) (current 1 0 χ' ψ') ∧ dot (current 0 1 χ' ψ) (current 0 1 χ ψ') = -dot (current 0 1 χ ψ) (current 0 1 χ' ψ') := by
  constructor <;> simp only [current_eq, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, zero_add, (fierz _ _ _ _).1, (fierz _ _ _ _).2.1, Function.comp_apply] <;> ring

/-- Two ways to join two lines, for waves of one hand each. Where all four hands are the same both ways are open, and add up. Else one of them is, or none. -/
theorem two_ways (x y : ℂ) (c : ℝ) {A B A' B' : Spin → ℂ} (hA : OneHand A) (hB : OneHand B) (hA' : OneHand A') (hB' : OneHand B') :
    ((‖x * dot (current c c (row A) B) (current c c (row A') B') - y * dot (current c c (row A') B) (current c c (row A) B')‖ ^ 2 : ℝ) : ℂ)
      = c ^ 4 * ((‖x + y‖ : ℂ) ^ 2 * (dot (current 1 0 (row A) B) (current 1 0 (row A') B') * conj (dot (current 1 0 (row A) B) (current 1 0 (row A') B')))
        + (‖x + y‖ : ℂ) ^ 2 * (dot (current 0 1 (row A) B) (current 0 1 (row A') B') * conj (dot (current 0 1 (row A) B) (current 0 1 (row A') B')))
        + (‖x‖ : ℂ) ^ 2 * (dot (current 1 0 (row A) B) (current 0 1 (row A') B') * conj (dot (current 1 0 (row A) B) (current 0 1 (row A') B')))
        + (‖x‖ : ℂ) ^ 2 * (dot (current 1 0 (row A') B') (current 0 1 (row A) B) * conj (dot (current 1 0 (row A') B') (current 0 1 (row A) B)))
        + (‖y‖ : ℂ) ^ 2 * (dot (current 1 0 (row A') B) (current 0 1 (row A) B') * conj (dot (current 1 0 (row A') B) (current 0 1 (row A) B')))
        + (‖y‖ : ℂ) ^ 2 * (dot (current 1 0 (row A) B') (current 0 1 (row A') B) * conj (dot (current 1 0 (row A) B') (current 0 1 (row A') B)))) := by
  have z : ∀ s (f : Fin 2 → ℂ), half s 0 f = 0 ∧ half s f 0 = 0 := by intro s f; constructor <;> ext μ <;> fin_cases μ <;> simp [half]
  have rL : ∀ A ψ, A ∘ Sum.inl = (0 : Fin 2 → ℂ) → current 1 0 (row A) ψ = 0 := by
    intro A ψ h
    have : row A ∘ Sum.inr = 0 := by ext i; have := congrFun h i; simp only [Function.comp_apply, Pi.zero_apply] at this; simp [row, this]
    simp [current_eq, this, z]
  have rR : ∀ A ψ, A ∘ Sum.inr = (0 : Fin 2 → ℂ) → current 0 1 (row A) ψ = 0 := by
    intro A ψ h
    have : row A ∘ Sum.inl = 0 := by ext i; have := congrFun h i; simp only [Function.comp_apply, Pi.zero_apply] at this; simp [row, this]
    simp [current_eq, this, z]
  have cL : ∀ χ B, B ∘ Sum.inl = (0 : Fin 2 → ℂ) → current 1 0 χ B = 0 := fun χ B h => by simp [current_eq, h, z]
  have cR : ∀ χ B, B ∘ Sum.inr = (0 : Fin 2 → ℂ) → current 0 1 χ B = 0 := fun χ B h => by simp [current_eq, h, z]
  have nn : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * conj z := fun z => by rw [← Complex.ofReal_pow, norm_sq]
  obtain ⟨sL, sR⟩ := swap_rows (row A) B (row A') B'
  rw [norm_sq, current_hands c c (row A) B, current_hands c c (row A') B', current_hands c c (row A') B, current_hands c c (row A) B']
  simp only [dot_add_left, dot_add_right, dot_smul_left, dot_smul_right, sL, sR, nn]
  rw [dot_comm (current 0 1 (row A) B) (current 1 0 (row A') B'), dot_comm (current 0 1 (row A') B) (current 1 0 (row A) B')]
  rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hA' with hA' | hA' <;> rcases hB' with hB' | hB' <;>
    simp only [rL, rR, cL, cR, hA, hB, hA', hB', dot_zero_left, dot_zero_right, mul_zero, map_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, map_mul, map_add, map_sub,
      map_neg, Complex.conj_ofReal] <;> ring

/-- Summed over all waves: `32c⁴ [|x + y|² (a·a′)(b·b′) + |x|² (a·b′)(b·a′) + |y|² (a·b)(a′·b′)]`. -/
theorem two_ways_sum (x y : ℂ) (c : ℝ) {U V U' V' : Bool → Spin → ℂ} (oU : ∀ i, OneHand (U i)) (oV : ∀ i, OneHand (V i)) (oU' : ∀ i, OneHand (U' i)) (oV' : ∀ i, OneHand (V' i))
    {a b a' b' : Vec} (hU : ∑ i, vecMulVec (U i) (row (U i)) = slash a) (hV : ∑ i, vecMulVec (V i) (row (V i)) = slash b) (hU' : ∑ i, vecMulVec (U' i) (row (U' i)) = slash a')
    (hV' : ∑ i, vecMulVec (V' i) (row (V' i)) = slash b') :
    ((∑ i, ∑ j, ∑ f, ∑ g, ‖x * dot (current c c (row (U i)) (V j)) (current c c (row (U' f)) (V' g)) - y * dot (current c c (row (U' f)) (V j)) (current c c (row (U i)) (V' g))‖ ^ 2 : ℝ) : ℂ)
      = 32 * c ^ 4 * (‖x + y‖ ^ 2 * (dot a a' * dot b b') + ‖x‖ ^ 2 * (dot a b' * dot a' b) + ‖y‖ ^ 2 * (dot a b * dot a' b')) := by
  have hU : ∑ i, vecMulVec (U i) (row (U i)) = slash a + (0 : ℂ) • 1 := by simpa using hU
  have hV : ∑ i, vecMulVec (V i) (row (V i)) = slash b + (0 : ℂ) • 1 := by simpa using hV
  have hU' : ∑ i, vecMulVec (U' i) (row (U' i)) = slash a' + (0 : ℂ) • 1 := by simpa using hU'
  have hV' : ∑ i, vecMulVec (V' i) (row (V' i)) = slash b' + (0 : ℂ) • 1 := by simpa using hV'
  have h1 := left_left U V U' V' hU hV hU' hV'
  have h2 := right_right U V U' V' hU hV hU' hV'
  have h3 := left_right U V U' V' hU hV hU' hV'
  have h4 := left_right U' V' U V hU' hV' hU hV
  have h5 := left_right U' V U V' hU' hV hU hV'
  have h6 := left_right U V' U' V hU hV' hU' hV
  push_cast
  simp only [← Complex.ofReal_pow, two_ways x y c (oU _) (oV _) (oU' _) (oV' _)]
  simp only [Complex.ofReal_pow, Fintype.sum_bool] at h1 h2 h3 h4 h5 h6 ⊢
  linear_combination (c : ℂ) ^ 4 * ((‖x + y‖ : ℂ) ^ 2 * h1 + (‖x + y‖ : ℂ) ^ 2 * h2 + (‖x‖ : ℂ) ^ 2 * h3 + (‖x‖ : ℂ) ^ 2 * h4 + (‖y‖ : ℂ) ^ 2 * h5 + (‖y‖ : ℂ) ^ 2 * h6)

theorem light_waves {p : Real4} (o : OnShell p 0) : ∑ h, vecMulVec (u p 0 h) (row (u p 0 h)) = slash (vec p) ∧ ∑ h, vecMulVec (v p 0 h) (row (v p 0 h)) = slash (vec p) := by
  constructor
  · rw [u_sum o]; simp
  · rw [v_sum o]; simp

/-- What `travel` divides by for something without mass. -/
theorem light_share {s : ℝ} (h : s ≠ 0) : share (s - 0 * 0) 0 = 1 / s := by rw [share_eq _ _ (.inl (by simpa using h))]; simp

/-- Two alike that meet, `e⁻e⁻ → e⁻e⁻`, by a photon or gluon with the strength `c`: the two diagrams of the code, with its signs. Fermions that swap places make the sign. `C₁` and `C₂`
are the colours of the two, 1 for electrons. -/
noncomputable def moller (C₁ C₂ : ℂ) (c t w : ℝ) (p₁ p₂ k₁ k₂ : Real4) (i j f g : Bool) : ℂ :=
  -(C₁ * exchange c c c c (share (t - 0 * 0) 0) (vec p₁ - vec k₁) 0 (row (u k₁ 0 f)) (u p₁ 0 i) (row (u k₂ 0 g)) (u p₂ 0 j))
    + C₂ * exchange c c c c (share (w - 0 * 0) 0) (vec p₂ - vec k₁) 0 (row (u k₁ 0 f)) (u p₂ 0 j) (row (u k₂ 0 g)) (u p₁ 0 i)

/-- One and its antiparticle, `e⁻e⁺ → e⁻e⁺`: they can vanish and be made again, or pass by. -/
noncomputable def bhabha (C₁ C₂ : ℂ) (c s t : ℝ) (p₁ p₂ k₁ k₂ : Real4) (i j f g : Bool) : ℂ :=
  -(C₁ * exchange c c c c (share (s - 0 * 0) 0) (vec p₁ + vec p₂) 0 (row (v p₂ 0 j)) (u p₁ 0 i) (row (u k₁ 0 f)) (v k₂ 0 g))
    + C₂ * exchange c c c c (share (t - 0 * 0) 0) (vec p₁ - vec k₁) 0 (row (u k₁ 0 f)) (u p₁ 0 i) (row (v p₂ 0 j)) (v k₂ 0 g)

section Alike

variable {p₁ p₂ k₁ k₂ : Real4} {s t w : ℝ} (c : ℝ) (o₁ : OnShell p₁ 0) (o₂ : OnShell p₂ 0) (o₃ : OnShell k₁ 0) (o₄ : OnShell k₂ 0) (keep : vec p₁ + vec p₂ = vec k₁ + vec k₂)
  (hs : dot (vec p₁ + vec p₂) (vec p₁ + vec p₂) = s) (ht : dot (vec p₁ - vec k₁) (vec p₁ - vec k₁) = t) (hu : dot (vec p₁ - vec k₂) (vec p₁ - vec k₂) = w)

include o₁ o₂ o₃ o₄ keep hs ht hu

theorem moller_square (C₁ C₂ : ℂ) (t0 : t ≠ 0) (w0 : w ≠ 0) :
    ∑ i, ∑ j, ∑ f, ∑ g, ‖moller C₁ C₂ c t w p₁ p₂ k₁ k₂ i j f g‖ ^ 2 = 8 * c ^ 4 * (‖C₁ / t + C₂ / w‖ ^ 2 * s ^ 2 + ‖C₁‖ ^ 2 * w ^ 2 / t ^ 2 + ‖C₂‖ ^ 2 * t ^ 2 / w ^ 2) := by
  apply Complex.ofReal_injective
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := products o₁ o₂ o₃ o₄ keep hs ht hu
  have k := two_ways_sum (C₁ / t) (C₂ / w) c (fun i => (one_hand_waves k₁ i).1) (fun i => (one_hand_waves p₁ i).1) (fun i => (one_hand_waves k₂ i).1) (fun i => (one_hand_waves p₂ i).1)
    (light_waves o₃).1 (light_waves o₁).1 (light_waves o₄).1 (light_waves o₂).1
  have e : ∀ i j f g, ‖moller C₁ C₂ c t w p₁ p₂ k₁ k₂ i j f g‖ ^ 2 = ‖C₁ / t * dot (current c c (row (u k₁ 0 f)) (u p₁ 0 i)) (current c c (row (u k₂ 0 g)) (u p₂ 0 j))
      - C₂ / w * dot (current c c (row (u k₂ 0 g)) (u p₁ 0 i)) (current c c (row (u k₁ 0 f)) (u p₂ 0 j))‖ ^ 2 := by
    intro i j f g
    rw [← norm_neg]
    refine congrArg (‖·‖ ^ 2) ?_
    rw [moller, exchange_eq _ _ _ _ _ _ _ _ _ _ _ (.inl rfl), exchange_eq _ _ _ _ _ _ _ _ _ _ _ (.inl rfl), light_share t0, light_share w0, dot_comm (current c c (row (u k₂ 0 g)) (u p₁ 0 i))]
    generalize dot _ _ = X
    generalize dot _ _ = Y
    ring
  have swap : ∀ F : Bool → Bool → Bool → Bool → ℝ, ∑ i, ∑ j, ∑ f, ∑ g, F i j f g = ∑ f, ∑ i, ∑ g, ∑ j, F i j f g := by intro F; simp only [Fintype.sum_bool]; ring
  simp only [e]
  rw [swap, k, dot_comm (vec k₁) (vec p₂), dot_comm (vec k₂) (vec p₁), dot_comm (vec k₁) (vec p₁), dot_comm (vec k₂) (vec p₂), a₅, a₆, a₁, a₂, a₃, a₄, norm_div, norm_div, Complex.norm_real,
    Complex.norm_real]
  have T : (‖t‖ : ℂ) ^ 2 = t ^ 2 := by rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; rfl
  have W : (‖w‖ : ℂ) ^ 2 = w ^ 2 := by rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; rfl
  push_cast
  rw [div_pow, div_pow, T, W]
  ring

theorem bhabha_square (C₁ C₂ : ℂ) (s0 : s ≠ 0) (t0 : t ≠ 0) :
    ∑ i, ∑ j, ∑ f, ∑ g, ‖bhabha C₁ C₂ c s t p₁ p₂ k₁ k₂ i j f g‖ ^ 2 = 8 * c ^ 4 * (‖C₁ / s + C₂ / t‖ ^ 2 * w ^ 2 + ‖C₁‖ ^ 2 * t ^ 2 / s ^ 2 + ‖C₂‖ ^ 2 * s ^ 2 / t ^ 2) := by
  apply Complex.ofReal_injective
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆⟩ := products o₁ o₂ o₃ o₄ keep hs ht hu
  have k := two_ways_sum (C₁ / s) (C₂ / t) c (fun i => (one_hand_waves p₂ i).2) (fun i => (one_hand_waves p₁ i).1) (fun i => (one_hand_waves k₁ i).1) (fun i => (one_hand_waves k₂ i).2)
    (light_waves o₂).2 (light_waves o₁).1 (light_waves o₃).1 (light_waves o₄).2
  have e : ∀ i j f g, ‖bhabha C₁ C₂ c s t p₁ p₂ k₁ k₂ i j f g‖ ^ 2 = ‖C₁ / s * dot (current c c (row (v p₂ 0 j)) (u p₁ 0 i)) (current c c (row (u k₁ 0 f)) (v k₂ 0 g))
      - C₂ / t * dot (current c c (row (u k₁ 0 f)) (u p₁ 0 i)) (current c c (row (v p₂ 0 j)) (v k₂ 0 g))‖ ^ 2 := by
    intro i j f g
    rw [← norm_neg]
    refine congrArg (‖·‖ ^ 2) ?_
    rw [bhabha, exchange_eq _ _ _ _ _ _ _ _ _ _ _ (.inl rfl), exchange_eq _ _ _ _ _ _ _ _ _ _ _ (.inl rfl), light_share s0, light_share t0]
    generalize dot _ _ = X
    generalize dot _ _ = Y
    ring
  have swap : ∀ F : Bool → Bool → Bool → Bool → ℝ, ∑ i, ∑ j, ∑ f, ∑ g, F i j f g = ∑ j, ∑ i, ∑ f, ∑ g, F i j f g := by intro F; simp only [Fintype.sum_bool]; ring
  simp only [e]
  rw [swap, k, dot_comm (vec k₁) (vec p₁), dot_comm (vec p₂) (vec p₁), a₅, a₆, a₁, a₂, a₃, a₄, norm_div, norm_div, Complex.norm_real, Complex.norm_real]
  have T : (‖t‖ : ℂ) ^ 2 = t ^ 2 := by rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; rfl
  have W : (‖s‖ : ℂ) ^ 2 = s ^ 2 := by rw [← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]; push_cast; rfl
  push_cast
  rw [div_pow, div_pow, T, W]
  ring

end Alike

/-- **Møller**, two electrons, and **Bhabha**, an electron and a positron, for `s`, `t` and `u` of any momenta: the means of `|ℳ|²` over the spins that come in are `2e⁴[(s² + u²)/t² +
2s²/(tu) + (s² + t²)/u²]` and `2e⁴[(s² + u²)/t² + 2u²/(st) + (u² + t²)/s²]`. -/
theorem moller_bhabha {p₁ p₂ k₁ k₂ : Real4} {s t w : ℝ} (e : ℝ) (o₁ : OnShell p₁ 0) (o₂ : OnShell p₂ 0) (o₃ : OnShell k₁ 0) (o₄ : OnShell k₂ 0) (keep : vec p₁ + vec p₂ = vec k₁ + vec k₂)
    (hs : dot (vec p₁ + vec p₂) (vec p₁ + vec p₂) = s) (ht : dot (vec p₁ - vec k₁) (vec p₁ - vec k₁) = t) (hu : dot (vec p₁ - vec k₂) (vec p₁ - vec k₂) = w)
    (s0 : s ≠ 0) (t0 : t ≠ 0) (w0 : w ≠ 0) :
    1 / 4 * ∑ i, ∑ j, ∑ f, ∑ g, ‖moller 1 1 e t w p₁ p₂ k₁ k₂ i j f g‖ ^ 2 = 2 * e ^ 4 * ((s ^ 2 + w ^ 2) / t ^ 2 + 2 * s ^ 2 / (t * w) + (s ^ 2 + t ^ 2) / w ^ 2)
      ∧ 1 / 4 * ∑ i, ∑ j, ∑ f, ∑ g, ‖bhabha 1 1 e s t p₁ p₂ k₁ k₂ i j f g‖ ^ 2 = 2 * e ^ 4 * ((s ^ 2 + w ^ 2) / t ^ 2 + 2 * w ^ 2 / (s * t) + (w ^ 2 + t ^ 2) / s ^ 2) := by
  have n : ∀ x y : ℝ, ‖(1 : ℂ) / x + 1 / y‖ ^ 2 = (1 / x + 1 / y) ^ 2 := by
    intro x y
    rw [show (1 : ℂ) / x + 1 / y = ((1 / x + 1 / y : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [moller_square e o₁ o₂ o₃ o₄ keep hs ht hu 1 1 t0 w0, bhabha_square e o₁ o₂ o₃ o₄ keep hs ht hu 1 1 s0 t0, n, n, norm_one]
  constructor <;> field_simp <;> ring

/-- And the rates about the common middle, `dσ/dΩ` of `angular`: `α²(3 + cos²θ)²/(s sin⁴θ)` and `α²(3 + cos²θ)²/(4s (1 − cos θ)²)`. -/
theorem moller_bhabha_angular {E α e θ : ℝ} (hE : 0 < E) (he : e ^ 2 = 4 * π * α) (h1 : Real.cos θ ≠ 1) (h2 : Real.cos θ ≠ -1) :
    let p := collide 0 0 0 0 E θ
    let t := rdot (p 0 - p 2) (p 0 - p 2)
    let w := rdot (p 0 - p 3) (p 0 - p 3)
    angular 0 0 0 0 E (1 / 4 * ∑ i, ∑ j, ∑ f, ∑ g, ‖moller 1 1 e t w (p 0) (p 1) (p 2) (p 3) i j f g‖ ^ 2) = α ^ 2 * (3 + Real.cos θ ^ 2) ^ 2 / (E ^ 2 * (1 - Real.cos θ ^ 2) ^ 2)
      ∧ angular 0 0 0 0 E (1 / 4 * ∑ i, ∑ j, ∑ f, ∑ g, ‖bhabha 1 1 e (E ^ 2) t (p 0) (p 1) (p 2) (p 3) i j f g‖ ^ 2)
        = α ^ 2 * (3 + Real.cos θ ^ 2) ^ 2 / (4 * E ^ 2 * (1 - Real.cos θ) ^ 2) := by
  intro p t w
  have h : (0 : ℝ) + 0 < E := by simpa using hE
  obtain ⟨⟨o₁, o₂, o₃, o₄⟩, keep, hs, ht, hu⟩ := collision (a := 0) (b := 0) (c := 0) (d := 0) le_rfl le_rfl le_rfl le_rfl h h θ
  obtain ⟨T, W, q⟩ := no_masses hE θ
  have c1 : 1 - Real.cos θ ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have c2 : 1 + Real.cos θ ≠ 0 := fun z => h2 (by linarith)
  have t0 : t ≠ 0 := by simp only [t, p, T]; exact neg_ne_zero.2 (by positivity)
  have w0 : w ≠ 0 := by simp only [w, p, W]; exact neg_ne_zero.2 (by positivity)
  obtain ⟨m, b⟩ := moller_bhabha e o₁ o₂ o₃ o₄ keep hs ht hu (by positivity) t0 w0
  have e4 : e ^ 4 = (4 * π * α) ^ 2 := by rw [← he]; ring
  rw [m, b, e4, T, W, angular, angular, q, show 1 - Real.cos θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) by ring]
  have hπ := Real.pi_ne_zero
  constructor <;> field_simp <;> ring

/-! ### Quarks and a gluon between them -/

open Colour in
/-- The colours of the two diagrams for two quarks `j`, `m` that become `i`, `l`, as `colourOf` in the code goes through them: `Σ_a T^a_ij T^a_lm` and `Σ_a T^a_im T^a_lj`. -/
noncomputable def pairColours (i j l m : Fin 3) : ℂ × ℂ := (toQuark (unit m) (toGluon (unit i) (unit j)) l, toQuark (unit j) (toGluon (unit i) (unit m)) l)

open Colour in
/-- And for a quark `j` and an antiquark `m` that become `i` and `l`, where the gluon comes from the two that come in, or passes between: `Σ_a T^a_mj T^a_il` and `Σ_a T^a_ij T^a_ml`. -/
noncomputable def antiColours (i j l m : Fin 3) : ℂ × ℂ := (toAntiquark (unit i) (toGluon (unit m) (unit j)) l, toAntiquark (unit m) (toGluon (unit i) (unit j)) l)

/-- What they add up to: 2 for the square of each, and −2/3 for the two together. -/
theorem colour_square (x y : ℝ) :
    ∑ i, ∑ j, ∑ l, ∑ m, ‖(pairColours i j l m).1 * x + (pairColours i j l m).2 * y‖ ^ 2 = 2 * x ^ 2 + 2 * y ^ 2 - 4 / 3 * (x * y)
      ∧ ∑ i, ∑ j, ∑ l, ∑ m, ‖(antiColours i j l m).1 * x + (antiColours i j l m).2 * y‖ ^ 2 = 2 * x ^ 2 + 2 * y ^ 2 - 4 / 3 * (x * y) := by
  have k : ∀ C D : ℂ, ∀ a b : ℚ, C = a → D = b → ‖C * x + D * y‖ ^ 2 = (a * x + b * y : ℝ) ^ 2 := by
    intro C D a b hC hD
    rw [hC, hD, show (a : ℂ) * x + b * y = ((a * x + b * y : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let d : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℚ := fun i j l m => 1 / 2 * ((if i = m ∧ j = l then 1 else 0) - 1 / 3 * if i = j ∧ l = m then 1 else 0)
  have F : ∀ i j l m, ∑ a, Colour.T a i j * Colour.T a l m = (d i j l m : ℚ) := fun i j l m => by rw [Colour.fierz]; simp only [d]; split_ifs <;> norm_num
  have h1 : ∀ i j l m, ‖(pairColours i j l m).1 * x + (pairColours i j l m).2 * y‖ ^ 2 = (d i j l m * x + d i m l j * y : ℝ) ^ 2 := fun i j l m =>
    k _ _ _ _ ((Colour.exchange i j l m).1.trans (F _ _ _ _)) ((Colour.exchange i m l j).1.trans (F _ _ _ _))
  have h2 : ∀ i j l m, ‖(antiColours i j l m).1 * x + (antiColours i j l m).2 * y‖ ^ 2 = (d m j i l * x + d i j m l * y : ℝ) ^ 2 := fun i j l m =>
    k _ _ _ _ ((Colour.exchange m j i l).2.trans (F _ _ _ _)) ((Colour.exchange i j m l).2.trans (F _ _ _ _))
  simp only [h1, h2]
  constructor <;> simp [d, Fin.sum_univ_three] <;> ring

/-- **Two quarks of one kind**, or a quark and its antiquark, by gluons, averaged over 4 choices of spins and 9 of colours: `g⁴ [(4/9)((s² + u²)/t² + (s² + t²)/u²) − (8/27) s²/(tu)]`,
and `g⁴ [(4/9)((s² + u²)/t² + (t² + u²)/s²) − (8/27) u²/(st)]`. -/
theorem quarks_alike {p₁ p₂ k₁ k₂ : Real4} {s t w : ℝ} (gs : ℝ) (o₁ : OnShell p₁ 0) (o₂ : OnShell p₂ 0) (o₃ : OnShell k₁ 0) (o₄ : OnShell k₂ 0) (keep : vec p₁ + vec p₂ = vec k₁ + vec k₂)
    (hs : dot (vec p₁ + vec p₂) (vec p₁ + vec p₂) = s) (ht : dot (vec p₁ - vec k₁) (vec p₁ - vec k₁) = t) (hu : dot (vec p₁ - vec k₂) (vec p₁ - vec k₂) = w)
    (s0 : s ≠ 0) (t0 : t ≠ 0) (w0 : w ≠ 0) :
    1 / 36 * ∑ a, ∑ b, ∑ a', ∑ b', ∑ i, ∑ j, ∑ f, ∑ g, ‖moller (pairColours a b a' b').1 (pairColours a b a' b').2 gs t w p₁ p₂ k₁ k₂ i j f g‖ ^ 2
        = gs ^ 4 * (4 / 9 * ((s ^ 2 + w ^ 2) / t ^ 2 + (s ^ 2 + t ^ 2) / w ^ 2) - 8 / 27 * s ^ 2 / (t * w))
      ∧ 1 / 36 * ∑ a, ∑ b, ∑ a', ∑ b', ∑ i, ∑ j, ∑ f, ∑ g, ‖bhabha (antiColours a b a' b').1 (antiColours a b a' b').2 gs s t p₁ p₂ k₁ k₂ i j f g‖ ^ 2
        = gs ^ 4 * (4 / 9 * ((s ^ 2 + w ^ 2) / t ^ 2 + (t ^ 2 + w ^ 2) / s ^ 2) - 8 / 27 * w ^ 2 / (s * t)) := by
  have one : ∀ C D : ℂ, ∀ x y : ℝ, ‖C / x + D / y‖ = ‖C * ((1 / x : ℝ) : ℂ) + D * ((1 / y : ℝ) : ℂ)‖ ∧ ‖C‖ = ‖C * ((1 : ℝ) : ℂ) + D * ((0 : ℝ) : ℂ)‖ ∧ ‖D‖ = ‖C * ((0 : ℝ) : ℂ)
      + D * ((1 : ℝ) : ℂ)‖ := by
    intro C D x y
    push_cast
    exact ⟨by congr 1; ring, by simp, by simp⟩
  have A : ∀ a b a' b', _ := fun a b a' b' => moller_square gs o₁ o₂ o₃ o₄ keep hs ht hu (pairColours a b a' b').1 (pairColours a b a' b').2 t0 w0
  have B : ∀ a b a' b', _ := fun a b a' b' => bhabha_square gs o₁ o₂ o₃ o₄ keep hs ht hu (antiColours a b a' b').1 (antiColours a b a' b').2 s0 t0
  have cA := fun a b a' b' => one (pairColours a b a' b').1 (pairColours a b a' b').2 t w
  have cB := fun a b a' b' => one (antiColours a b a' b').1 (antiColours a b a' b').2 s t
  simp only [A, B, (cA _ _ _ _).1, (cB _ _ _ _).1]
  have sA : ∀ x y z : ℝ, ∑ a, ∑ b, ∑ a', ∑ b', 8 * gs ^ 4 * (‖(pairColours a b a' b').1 * ((1 / t : ℝ) : ℂ) + (pairColours a b a' b').2 * ((1 / w : ℝ) : ℂ)‖ ^ 2 * x
      + ‖(pairColours a b a' b').1‖ ^ 2 * y / t ^ 2 + ‖(pairColours a b a' b').2‖ ^ 2 * z / w ^ 2)
      = 8 * gs ^ 4 * ((2 * (1 / t) ^ 2 + 2 * (1 / w) ^ 2 - 4 / 3 * (1 / t * (1 / w))) * x + 2 * y / t ^ 2 + 2 * z / w ^ 2) := by
    intro x y z
    have c1 := (colour_square 1 0).1
    have c2 := (colour_square 0 1).1
    simp only [← (cA _ _ _ _).2.1, ← (cA _ _ _ _).2.2] at c1 c2
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, (colour_square _ _).1, c1, c2]
    ring
  have sB : ∀ x y z : ℝ, ∑ a, ∑ b, ∑ a', ∑ b', 8 * gs ^ 4 * (‖(antiColours a b a' b').1 * ((1 / s : ℝ) : ℂ) + (antiColours a b a' b').2 * ((1 / t : ℝ) : ℂ)‖ ^ 2 * x
      + ‖(antiColours a b a' b').1‖ ^ 2 * y / s ^ 2 + ‖(antiColours a b a' b').2‖ ^ 2 * z / t ^ 2)
      = 8 * gs ^ 4 * ((2 * (1 / s) ^ 2 + 2 * (1 / t) ^ 2 - 4 / 3 * (1 / s * (1 / t))) * x + 2 * y / s ^ 2 + 2 * z / t ^ 2) := by
    intro x y z
    have c1 := (colour_square 1 0).2
    have c2 := (colour_square 0 1).2
    simp only [← (cB _ _ _ _).2.1, ← (cB _ _ _ _).2.2] at c1 c2
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, (colour_square _ _).2, c1, c2]
    ring
  rw [sA, sB]
  constructor <;> field_simp <;> ring

/-- Two quarks of different kinds with a gluon between them, as the one diagram of the code, with any masses `m` and `n` and with its colour. -/
noncomputable def quarkPair (gs m n t : ℝ) (p₁ p₂ k₁ k₂ : Real4) (a b a' b' : Fin 3) (i j f g : Bool) : ℂ :=
  (pairColours a b a' b').1 * exchange gs gs gs gs (share (t - 0 * 0) 0) (vec p₁ - vec k₁) 0 (row (u k₁ m f)) (u p₁ m i) (row (u k₂ n g)) (u p₂ n j)

/-- **`q q′ → q q′`** by a gluon, averaged over 4 choices of spins and 9 of colours: `(4/9) g⁴ [(s − m² − n²)² + (u − m² − n²)² + 2t(m² + n²)]/t²`, so `(4/9) g⁴ (s² + u²)/t²` without masses. -/
theorem quarks_unlike {p₁ p₂ k₁ k₂ : Real4} {m n s t w : ℝ} (gs : ℝ) (o₁ : OnShell p₁ m) (o₂ : OnShell p₂ n) (o₃ : OnShell k₁ m) (o₄ : OnShell k₂ n)
    (keep : vec p₁ + vec p₂ = vec k₁ + vec k₂) (hs : dot (vec p₁ + vec p₂) (vec p₁ + vec p₂) = s) (ht : dot (vec p₁ - vec k₁) (vec p₁ - vec k₁) = t)
    (hu : dot (vec p₁ - vec k₂) (vec p₁ - vec k₂) = w) (t0 : t ≠ 0) :
    1 / 36 * ∑ a, ∑ b, ∑ a', ∑ b', ∑ i, ∑ j, ∑ f, ∑ g, ‖quarkPair gs m n t p₁ p₂ k₁ k₂ a b a' b' i j f g‖ ^ 2
        = 4 / 9 * gs ^ 4 * ((s - m ^ 2 - n ^ 2) ^ 2 + (w - m ^ 2 - n ^ 2) ^ 2 + 2 * t * (m ^ 2 + n ^ 2)) / t ^ 2
      ∧ (m = 0 → n = 0 → 1 / 36 * ∑ a, ∑ b, ∑ a', ∑ b', ∑ i, ∑ j, ∑ f, ∑ g, ‖quarkPair gs m n t p₁ p₂ k₁ k₂ a b a' b' i j f g‖ ^ 2 = 4 / 9 * gs ^ 4 * ((s ^ 2 + w ^ 2) / t ^ 2)) := by
  have spins : ∑ i, ∑ j, ∑ f, ∑ g, ‖dot (current gs gs (row (u k₁ m f)) (u p₁ m i)) (current gs gs (row (u k₂ n g)) (u p₂ n j))‖ ^ 2
      = 8 * gs ^ 4 * ((s - m ^ 2 - n ^ 2) ^ 2 + (w - m ^ 2 - n ^ 2) ^ 2 + 2 * t * (m ^ 2 + n ^ 2)) := by
    apply Complex.ofReal_injective
    have k := photon_square _ _ _ _ (u_sum o₃) (u_sum o₁) (u_sum o₄) (u_sum o₂) gs gs
    have swap : ∀ F : Bool → Bool → Bool → Bool → ℂ, ∑ i, ∑ j, ∑ f, ∑ g, F i j f g = ∑ g, ∑ j, ∑ f, ∑ i, F i j f g := by intro F; simp only [Fintype.sum_bool]; ring
    push_cast
    simp only [← Complex.ofReal_pow, norm_sq]
    rw [swap, k]
    have e := congrArg (fun x => dot x x) keep
    have e₁ := congrArg (fun x => dot x (vec p₁)) keep
    have e₂ := congrArg (fun x => dot x (vec k₁)) keep
    have e₃ := congrArg (fun x => dot x (vec k₂)) keep
    simp only [dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, o₁.dot, o₂.dot, o₃.dot, o₄.dot, dot_comm (vec p₂) (vec p₁), dot_comm (vec k₁) (vec p₁), dot_comm (vec k₂) (vec p₁),
      dot_comm (vec k₂) (vec k₁)] at hs ht hu e e₁ e₂ e₃
    have a₁ : dot (vec p₁) (vec p₂) = (s - m ^ 2 - n ^ 2) / 2 := by linear_combination hs / 2
    have a₂ : dot (vec k₁) (vec k₂) = (s - m ^ 2 - n ^ 2) / 2 := by linear_combination hs / 2 - e / 2
    have a₃ : dot (vec p₁) (vec k₁) = m ^ 2 - t / 2 := by linear_combination -ht / 2
    have a₄ : dot (vec p₁) (vec k₂) = (m ^ 2 + n ^ 2 - w) / 2 := by linear_combination -hu / 2
    have a₅ : dot (vec p₂) (vec k₁) = (m ^ 2 + n ^ 2 - w) / 2 := by linear_combination e₂ + a₂ - a₃ + e₁ - a₁ + a₃ + a₄
    have a₆ : dot (vec p₂) (vec k₂) = n ^ 2 - t / 2 := by linear_combination e₃ + a₂ - a₄ + e₁ - a₁ + a₃ + a₄
    rw [dot_comm (vec k₁) (vec p₂), dot_comm (vec k₂) (vec p₂), dot_comm (vec k₁) (vec p₁), a₁, a₂, a₃, a₄, a₅, a₆]
    push_cast; ring
  have e : ∀ a b a' b' i j f g, ‖quarkPair gs m n t p₁ p₂ k₁ k₂ a b a' b' i j f g‖ ^ 2 = ‖(pairColours a b a' b').1 * ((1 / t : ℝ) : ℂ) + (pairColours a b a' b').2 * ((0 : ℝ) : ℂ)‖ ^ 2
      * ‖dot (current gs gs (row (u k₁ m f)) (u p₁ m i)) (current gs gs (row (u k₂ n g)) (u p₂ n j))‖ ^ 2 := by
    intro a b a' b' i j f g
    rw [quarkPair, exchange_eq _ _ _ _ _ _ _ _ _ _ _ (.inl rfl), light_share t0, ← mul_pow, ← norm_mul]
    refine congrArg (‖·‖ ^ 2) ?_
    push_cast; ring
  have main : 1 / 36 * ∑ a, ∑ b, ∑ a', ∑ b', ∑ i, ∑ j, ∑ f, ∑ g, ‖quarkPair gs m n t p₁ p₂ k₁ k₂ a b a' b' i j f g‖ ^ 2
      = 4 / 9 * gs ^ 4 * ((s - m ^ 2 - n ^ 2) ^ 2 + (w - m ^ 2 - n ^ 2) ^ 2 + 2 * t * (m ^ 2 + n ^ 2)) / t ^ 2 := by
    simp only [e, ← Finset.mul_sum, spins, ← Finset.sum_mul, (colour_square _ _).1]
    field_simp; ring
  refine ⟨main, fun hm hn => ?_⟩
  rw [main, hm, hn]; ring

/-! ### Decays into two -/

/-- The momenta of a decay into two, `width` in the code, in any direction: `M` at rest, and two that fly apart. -/
noncomputable def apart (M m n θ : ℝ) : Fin 3 → Real4 :=
  let q := momentum M m n
  ![![M, 0, 0, 0], ![energy m q, q * Real.sin θ, 0, q * Real.cos θ], ![energy n q, -q * Real.sin θ, 0, -q * Real.cos θ]]

theorem falls {M m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (h : m + n < M) (θ : ℝ) :
    let p := apart M m n θ
    OnShell (p 0) M ∧ OnShell (p 1) m ∧ OnShell (p 2) n ∧ vec (p 0) = vec (p 1) + vec (p 2) := by
  have hq := momentum_pos hm hn h
  have x := Real.sin_sq_add_cos_sq θ
  have e := energies_add hm hn h
  refine ⟨⟨by simp [apart]; linarith, by simp [apart]⟩, ⟨by simpa [apart] using energy_pos m hq, ?_⟩, ⟨by simpa [apart] using energy_pos n hq, ?_⟩, ?_⟩
  · simp only [apart, cons_val, energy_sq]; linear_combination -momentum M m n ^ 2 * x
  · simp only [apart, cons_val, energy_sq]; linear_combination -momentum M m n ^ 2 * x
  · ext μ
    fin_cases μ <;> simp [apart, vec]
    exact_mod_cast e.symm

/-- `Γ = 1/(2M) ∫ |ℳ|² dΦ₂`, where `|ℳ|²` is any number that the three momenta fix. -/
noncomputable def gamma (M m n : ℝ) (M2 : (Fin 3 → Real4) → ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * M)) * lipsTwo M m n fun x => ENNReal.ofReal (M2 (apart M m n (Real.arccos x.2)))

theorem gamma_eq {M m n K : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (h : m + n < M) {M2 : (Fin 3 → Real4) → ℝ} (e : ∀ θ, M2 (apart M m n θ) = K) :
    gamma M m n M2 = ENNReal.ofReal (Reactions.widthTwo M m n K 1) := by
  rw [← Reactions.width_two hm hn h, gamma]; simp only [e]

/-- `Σ|ℳ|²` for a Z or W into two fermions, averaged over its three spins, with `N` colours. -/
noncomputable def bosonMean (N : ℕ) (l r M m n : ℝ) (p : Fin 3 → Real4) : ℝ :=
  1 / 3 * ∑ a : Fin N, ∑ b : Fin N, ∑ h, ∑ i, ∑ j, ‖(if a = b then 1 else 0) * bosonPair l r (p 0) (p 1) (p 2) M m n h i j‖ ^ 2

theorem colours_of_one {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] (N : ℕ) (P : ι → κ → μ → ℂ) :
    ∑ a : Fin N, ∑ b : Fin N, ∑ h, ∑ i, ∑ j, ‖(if a = b then 1 else 0) * P h i j‖ ^ 2 = N * ∑ h, ∑ i, ∑ j, ‖P h i j‖ ^ 2 := by
  have : ∀ a b : Fin N, ∑ h, ∑ i, ∑ j, ‖(if a = b then 1 else 0) * P h i j‖ ^ 2 = if a = b then ∑ h, ∑ i, ∑ j, ‖P h i j‖ ^ 2 else 0 := by intro a b; split_ifs <;> simp
  simp only [this]; simp

/-- **A Z or W into two fermions of any masses**: the code's `width` with `N/3 · {(l² + r²)[2M² − m² − n² − (m² − n²)²/M²] + 12 l r m n}`. -/
theorem boson_rate {M m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (h : m + n < M) (N : ℕ) (l r : ℝ) :
    gamma M m n (bosonMean N l r M m n)
      = ENNReal.ofReal (Reactions.widthTwo M m n (N / 3 * ((l ^ 2 + r ^ 2) * (2 * M ^ 2 - m ^ 2 - n ^ 2 - (m ^ 2 - n ^ 2) ^ 2 / M ^ 2) + 12 * l * r * m * n)) 1) := by
  refine gamma_eq hm hn h fun θ => ?_
  obtain ⟨o, o₁, o₂, k⟩ := falls hm hn h θ
  rw [bosonMean, colours_of_one, boson_pair l r o o₁ o₂ (by linarith) k]; ring

/-- **The Z into light fermions**: `N G M³/(3√2 π) · [(T₃ − Q sin²θ)² + (Q sin²θ)²]`, with the strengths of the code, where `g/cos θ = 2m_Z/v`. A neutrino has `Q = 0` and its other
helicity, which the code leaves out, adds nothing (`Spinors.left_out`). **The W** gives `N |V|² G M³/(6√2 π)`, with `g = 2m_W/v` and an entry `V` of the mixing. -/
theorem boson_rates {M G : ℝ} (hM : 0 < M) (hG : 0 < G) (N : ℕ) (T₃ Q s2 V : ℝ) :
    let g := 2 * M / HiggsDecays.vev G
    gamma M 0 0 (bosonMean N (-g * (T₃ - Q * s2)) (g * Q * s2) M 0 0) = ENNReal.ofReal (N * G * M ^ 3 / (3 * √2 * π) * ((T₃ - Q * s2) ^ 2 + (Q * s2) ^ 2))
      ∧ gamma M 0 0 (bosonMean N (-g / √2 * V) 0 M 0 0) = ENNReal.ofReal (N * V ^ 2 * G * M ^ 3 / (6 * √2 * π)) := by
  intro g
  have h : (0 : ℝ) + 0 < M := by simpa using hM
  have hg : g ^ 2 = 4 * M ^ 2 * (√2 * G) := by simp only [g]; rw [div_pow, div_eq_mul_one_div, HiggsDecays.vev_sq hG]; ring
  have q := (no_masses hM 0).2.2
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : √2 ≠ 0 := by positivity
  have hπ := Real.pi_ne_zero
  have e : ∀ l r : ℝ, Reactions.widthTwo M 0 0 (N / 3 * ((l ^ 2 + r ^ 2) * (2 * M ^ 2 - 0 ^ 2 - 0 ^ 2 - (0 ^ 2 - 0 ^ 2) ^ 2 / M ^ 2) + 12 * l * r * 0 * 0)) 1 = N * (l ^ 2
      + r ^ 2) * M / (24 * π) := by
    intro l r; rw [Reactions.widthTwo, q]; field_simp; ring
  constructor <;> rw [boson_rate le_rfl le_rfl h, e] <;> congr 1
  · rw [show (-g * (T₃ - Q * s2)) ^ 2 + (g * Q * s2) ^ 2 = g ^ 2 * ((T₃ - Q * s2) ^ 2 + (Q * s2) ^ 2) by ring, hg]
    field_simp; rw [r2]; ring
  · rw [show (-g / √2 * V) ^ 2 + 0 ^ 2 = g ^ 2 / √2 ^ 2 * V ^ 2 by ring, hg, r2]
    field_simp; rw [r2]; ring

/-- `Σ|ℳ|²` for the Higgs into two fermions with `N` colours. -/
noncomputable def higgsMean (N : ℕ) (m vev : ℝ) (p : Fin 3 → Real4) : ℝ := ∑ a : Fin N, ∑ b : Fin N, ∑ _h : Unit, ∑ i, ∑ j, ‖(if a = b then 1 else 0) * higgsPair m vev (p 1) (p 2) i j‖ ^ 2

/-- **The Higgs into fermions**: `toFermions` in `rates.js`, for `N` colours and before what the strong force adds. -/
theorem higgs_rate {M m G : ℝ} (hG : 0 < G) (hm : 0 ≤ m) (h : 2 * m < M) (N : ℕ) : gamma M m m (higgsMean N m (HiggsDecays.vev G)) = ENNReal.ofReal (HiggsDecays.toFermions N G M m) := by
  rw [← (HiggsDecays.fermions (N := N) hG hm h).1]
  refine gamma_eq hm hm (by linarith) fun θ => ?_
  obtain ⟨o, o₁, o₂, k⟩ := falls hm hm (by linarith : m + m < M) θ
  have := o.dot
  rw [k] at this
  rw [higgsMean, colours_of_one, Fintype.sum_unique, higgs_pair _ o₁ o₂ this]; ring

/-! ### Light on an electron -/

/-- `|ℳ|²` of `e⁻γ → e⁻γ`, both diagrams, averaged over the two spins and the two helicities that come in. -/
noncomputable def comptonMean (e m : ℝ) (p : Fin 4 → Real4) : ℝ :=
  1 / 4 * ∑ h, ∑ h', ∑ i, ∑ f, ‖compton e m (rdot (p 0 + p 1) (p 0 + p 1)) (rdot (p 2 - p 1) (p 2 - p 1)) (p 0) (p 1) (p 2) (p 3) h h' i f‖ ^ 2

theorem compton_mean {e m : ℝ} {p : Fin 4 → Real4} (o : OnShell (p 0) m) (ok : OnShell (p 1) 0) (o' : OnShell (p 2) m) (ok' : OnShell (p 3) 0) (keep : p 0 + p 1 = p 2 + p 3)
    (x0 : rdot (p 0) (p 1) ≠ 0) (y0 : rdot (p 0) (p 3) ≠ 0) :
    comptonMean e m p = 2 * e ^ 4 * (rdot (p 0) (p 3) / rdot (p 0) (p 1) + rdot (p 0) (p 1) / rdot (p 0) (p 3) + 2 * m ^ 2 * (1 / rdot (p 0) (p 1) - 1 / rdot (p 0) (p 3))
      + m ^ 4 * (1 / rdot (p 0) (p 1) - 1 / rdot (p 0) (p 3)) ^ 2) := by
  have add : ∀ q r : Real4, vec q + vec r = vec (q + r) := fun q r => by ext; simp [vec]
  have sub : ∀ q r : Real4, vec q - vec r = vec (q - r) := fun q r => by ext; simp [vec]
  rw [comptonMean, compton_square e o ok o' ok' (by rw [add, add, keep]) (by rw [add, rdot_cast']) (by rw [sub, rdot_cast']) (rdot_cast' _ _).symm (rdot_cast' _ _).symm x0 y0]
  ring

/-- `ω′/ω` for light that an electron at rest turns by the angle with the cosine `c`: `1/(1 + (ω/m)(1 − c))`. -/
noncomputable def left (m ω c : ℝ) : ℝ := 1 / (1 + ω / m * (1 - c))

/-- **Klein and Nishina's formula**, `dσ/dΩ = (α²/2m²)(ω′/ω)²(ω′/ω + ω/ω′ − sin²θ)`. -/
noncomputable def klein (α m ω c : ℝ) : ℝ := α ^ 2 / (2 * m ^ 2) * left m ω c ^ 2 * (left m ω c + 1 / left m ω c - (1 - c ^ 2))

/-- The momenta about an electron at rest: it, the light that comes along z, the electron after it was hit, and the light that leaves at the angle `θ`. -/
noncomputable def atRest (m ω θ : ℝ) : Fin 4 → Real4 :=
  let q := ω * left m ω (Real.cos θ)
  ![![m, 0, 0, 0], ![ω, 0, 0, ω], ![m + ω - q, -q * Real.sin θ, 0, ω - q * Real.cos θ], ![q, q * Real.sin θ, 0, q * Real.cos θ]]

theorem left_pos {m ω c : ℝ} (hm : 0 < m) (hω : 0 < ω) (hc : c ≤ 1) : 0 < left m ω c ∧ left m ω c ≤ 1 := by
  have : 0 ≤ ω / m * (1 - c) := mul_nonneg (by positivity) (by linarith)
  exact ⟨by unfold left; positivity, by unfold left; rw [div_le_one (by linarith)]; linarith⟩

/-- Only with this `ω′` is the electron on its mass shell, and there the mean of `|ℳ|²` is `2e⁴(ω′/ω + ω/ω′ − sin²θ)`. -/
theorem compton_rest {m ω : ℝ} (e : ℝ) (hm : 0 < m) (hω : 0 < ω) (θ : ℝ) :
    let p := atRest m ω θ
    let r := left m ω (Real.cos θ)
    (OnShell (p 0) m ∧ OnShell (p 1) 0 ∧ OnShell (p 2) m ∧ OnShell (p 3) 0) ∧ comptonMean e m p = 2 * e ^ 4 * (r + 1 / r - Real.sin θ ^ 2) := by
  intro p r
  have hc := Real.cos_le_one θ
  obtain ⟨r0, r1⟩ := left_pos hm hω hc
  have q : r * (1 + ω / m * (1 - Real.cos θ)) = 1 := by simp only [r, left]; exact one_div_mul_cancel (by have : 0 ≤ ω / m * (1 - Real.cos θ) := mul_nonneg (by positivity) (by linarith)
                                                                                                          positivity)
  have q' : r * (m + ω * (1 - Real.cos θ)) = m := by field_simp at q; linarith
  have sc := Real.sin_sq_add_cos_sq θ
  have rω : ω * r ≤ ω := by nlinarith
  have O : OnShell (p 0) m ∧ OnShell (p 1) 0 ∧ OnShell (p 2) m ∧ OnShell (p 3) 0 := by
    refine ⟨⟨by simpa [p, atRest] using hm, by simp [p, atRest]⟩, ⟨by simpa [p, atRest] using hω, by simp [p, atRest]⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [p, atRest, cons_val]; linarith
    · simp only [p, atRest, cons_val]
      linear_combination -2 * ω * q' - (ω * r) ^ 2 * sc
    · simp only [p, atRest, cons_val]; positivity
    · simp only [p, atRest, cons_val]
      linear_combination -(ω * r) ^ 2 * sc
  refine ⟨O, ?_⟩
  have x : rdot (p 0) (p 1) = m * ω := by simp [p, atRest, rdot]
  have y : rdot (p 0) (p 3) = m * (ω * r) := by simp [p, atRest, rdot, r]
  rw [compton_mean O.1 O.2.1 O.2.2.1 O.2.2.2 (by ext μ; fin_cases μ <;> simp [p, atRest]) (by rw [x]; positivity) (by rw [y]; positivity), x, y]
  replace r0 : 0 < r := r0
  clear_value r
  have k : 1 / (m * ω) - 1 / (m * (ω * r)) = -(1 - Real.cos θ) / m ^ 2 := by field_simp; linear_combination q'
  have a : m * (ω * r) / (m * ω) = r := by field_simp
  have b : m * ω / (m * (ω * r)) = 1 / r := by field_simp
  have d : 2 * m ^ 2 * (-(1 - Real.cos θ) / m ^ 2) + m ^ 4 * (-(1 - Real.cos θ) / m ^ 2) ^ 2 = -Real.sin θ ^ 2 := by field_simp; linear_combination sc
  rw [k, a, b]
  linear_combination 2 * e ^ 4 * d

/-- How the angle about an electron at rest and the one about the common middle, that of the code, belong together: `1 − cos θ* = (s/m²)(1 − cos θ) ω′/ω`. -/
noncomputable def middleCos (m ω c : ℝ) : ℝ := 1 - (m ^ 2 + 2 * m * ω) / m ^ 2 * ((1 - c) * left m ω c)

theorem middle_deriv {m ω c : ℝ} (hm : 0 < m) (hω : 0 < ω) (hc : c ≤ 1) : HasDerivAt (middleCos m ω) ((m ^ 2 + 2 * m * ω) / m ^ 2 * left m ω c ^ 2) c := by
  have n : 1 + ω / m * (1 - c) ≠ 0 := by have : 0 ≤ ω / m * (1 - c) := mul_nonneg (by positivity) (by linarith)
                                         positivity
  have d1 : HasDerivAt (fun c => 1 - c) (-1) c := (hasDerivAt_id c).const_sub 1
  have d2 : HasDerivAt (fun c => 1 / (1 + ω / m * (1 - c))) _ c := (hasDerivAt_const c (1 : ℝ)).div ((d1.const_mul (ω / m)).const_add 1) n
  refine (((d1.mul d2).const_mul ((m ^ 2 + 2 * m * ω) / m ^ 2)).const_sub 1).congr_deriv ?_
  simp only [left]
  field_simp; ring

/-- The two frames show the same event: the products of the momenta agree. And the ends of one range are those of the other. -/
theorem middle_same {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) :
    let E := √(m ^ 2 + 2 * m * ω)
    middleCos m ω 1 = 1 ∧ middleCos m ω (-1) = -1 ∧ (∀ θ, rdot (collide m 0 m 0 E θ 0) (collide m 0 m 0 E θ 1) = m * ω)
      ∧ ∀ c ∈ Icc (-1 : ℝ) 1, middleCos m ω c ∈ Icc (-1 : ℝ) 1 ∧ rdot (collide m 0 m 0 E (Real.arccos (middleCos m ω c)) 0) (collide m 0 m 0 E (Real.arccos (middleCos m ω c)) 3) = m
          * (ω * left m ω c) := by
  intro E
  have e2 : E ^ 2 = m ^ 2 + 2 * m * ω := Real.sq_sqrt (by positivity)
  have E0 : 0 < E := Real.sqrt_pos.2 (by positivity)
  have mE : m + 0 < E := by rw [add_zero]; exact (Real.lt_sqrt hm.le).2 (by nlinarith)
  have h1 : middleCos m ω 1 = 1 := by simp [middleCos]
  have h2 : middleCos m ω (-1) = -1 := by simp only [middleCos, left]; field_simp; ring
  have q : momentum E m 0 = m * ω / E := by
    have := momentum_sq hm.le le_rfl mE
    rw [← Real.sqrt_sq (momentum_nonneg hm.le le_rfl E), this, ← Real.sqrt_sq (by positivity : 0 ≤ m * ω / E)]
    congr 1; rw [add_zero, sub_zero, e2]; field_simp; rw [e2]; ring
  have a : energy m (momentum E m 0) = (m ^ 2 + m * ω) / E := by rw [energy_share hm.le le_rfl mE, e2]; field_simp; ring
  have b : energy 0 (momentum E m 0) = m * ω / E := by
    rw [energy, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (momentum_nonneg hm.le le_rfl E), q]
  refine ⟨h1, h2, fun θ => ?_, fun c hc => ?_⟩
  · simp only [collide, rdot, cons_val]
    rw [a, b, q]
    field_simp; rw [e2]; ring
  · have mono : MonotoneOn (middleCos m ω) (Icc (-1) 1) := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (middle_deriv hm hω hx.2).continuousAt.continuousWithinAt) (fun x hx => (middle_deriv hm hω (interior_subset hx).2).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(middle_deriv hm hω (interior_subset hx).2).deriv]; positivity)
    have i : middleCos m ω c ∈ Icc (-1 : ℝ) 1 := by
      constructor
      · rw [← h2]; exact mono ⟨le_rfl, by norm_num⟩ hc hc.1
      · exact (mono hc ⟨by norm_num, le_rfl⟩ hc.2).trans h1.le
    refine ⟨i, ?_⟩
    simp only [collide, rdot, cons_val, Real.cos_arccos i.1 i.2]
    rw [a, b, q]
    have n : 1 + ω / m * (1 - c) ≠ 0 := by have : 0 ≤ ω / m * (1 - c) := mul_nonneg (by positivity) (by linarith [hc.2])
                                           positivity
    have : m + ω * (1 - c) ≠ 0 := by have := mul_nonneg hω.le (sub_nonneg.2 hc.2); positivity
    simp only [middleCos, left]
    field_simp
    rw [e2]; ring

/-- **Klein and Nishina's rate** is what the code's sum over all directions about the common middle comes to: with `E² = m² + 2mω`, `σ = ∫ dσ/dΩ dΩ` about the electron at rest. -/
theorem klein_nishina {m ω α e : ℝ} (hm : 0 < m) (hω : 0 < ω) (he : e ^ 2 = 4 * π * α) :
    sigma m 0 m 0 √(m ^ 2 + 2 * m * ω) (comptonMean e m) = ENNReal.ofReal (2 * π * ∫ c in (-1 : ℝ)..1, klein α m ω c) := by
  obtain ⟨h1, h2, h3, h4⟩ := middle_same hm hω
  have e2 : √(m ^ 2 + 2 * m * ω) ^ 2 = m ^ 2 + 2 * m * ω := Real.sq_sqrt (by positivity)
  have E0 : 0 < √(m ^ 2 + 2 * m * ω) := Real.sqrt_pos.2 (by positivity)
  have mE : m + 0 < √(m ^ 2 + 2 * m * ω) := by rw [add_zero]; exact (Real.lt_sqrt hm.le).2 (by nlinarith)
  generalize √(m ^ 2 + 2 * m * ω) = E at *
  have p0 := momentum_pos hm.le le_rfl mE
  -- What is left of the light's energy, by the angle about the common middle.
  let R : ℝ → ℝ := fun x => 1 - m * ω / E ^ 2 * (1 - x)
  let f : ℝ → ℝ := fun x => 2 * e ^ 4 * (R x + 1 / R x + 2 * m ^ 2 * (1 / (m * ω) - 1 / (m * (ω * R x))) + m ^ 4 * (1 / (m * ω) - 1 / (m * (ω * R x))) ^ 2)
  have k : m * ω / E ^ 2 < 1 / 2 := by rw [e2, div_lt_iff₀ (by positivity)]; nlinarith
  have k0 : 0 < m * ω / E ^ 2 := by positivity
  have R0 : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < R x := by intro x hx; simp only [R]; nlinarith [hx.1, hx.2]
  have Rl : ∀ c ∈ Icc (-1 : ℝ) 1, R (middleCos m ω c) = left m ω c := by
    intro c hc
    have : m + ω * (1 - c) ≠ 0 := by have := mul_nonneg hω.le (sub_nonneg.2 hc.2); positivity
    simp only [R, middleCos, left, e2]; field_simp; ring
  have Ry : ∀ x ∈ Icc (-1 : ℝ) 1, rdot (collide m 0 m 0 E (Real.arccos x) 0) (collide m 0 m 0 E (Real.arccos x) 3) = m * (ω * R x) := by
    intro x hx
    have cont : ContinuousOn (middleCos m ω) (Icc (-1) 1) := fun c hc => (middle_deriv hm hω hc.2).continuousAt.continuousWithinAt
    obtain ⟨c, hc, rfl⟩ := intermediate_value_Icc (by norm_num) cont (by rwa [h1, h2] : x ∈ Icc (middleCos m ω (-1)) (middleCos m ω 1))
    rw [(h4 c hc).2, Rl c hc]
  have mean : ∀ x ∈ Icc (-1 : ℝ) 1, comptonMean e m (collide m 0 m 0 E (Real.arccos x)) = f x := by
    intro x hx
    obtain ⟨⟨o₁, o₂, o₃, o₄⟩, -, -, -, -⟩ := collision hm.le le_rfl hm.le le_rfl mE mE (Real.arccos x)
    obtain ⟨a₁, a₂⟩ := Reactions.collide_adds hm.le le_rfl hm.le le_rfl mE mE (Real.arccos x)
    have r0 := R0 x hx
    have y0 : m * (ω * R x) ≠ 0 := by positivity
    rw [compton_mean o₁ o₂ o₃ o₄ (a₁.trans a₂.symm) (by rw [h3]; positivity) (by rw [Ry x hx]; exact y0), h3, Ry x hx]
    simp only [f]
    congr 3
    field_simp
  have cont : ContinuousOn f (Icc (-1) 1) := by
    have cR : ContinuousOn R (Icc (-1) 1) := Continuous.continuousOn (by fun_prop)
    have n1 : ∀ x ∈ Icc (-1 : ℝ) 1, R x ≠ 0 := fun x hx => (R0 x hx).ne'
    have n2 : ∀ x ∈ Icc (-1 : ℝ) 1, m * (ω * R x) ≠ 0 := fun x hx => by have := R0 x hx; positivity
    fun_prop (disch := assumption)
  rw [sigma_eq (f := f) hm.le le_rfl hm.le le_rfl mE mE cont (fun x hx => by
    rw [← mean x (Ioo_subset_Icc_self hx), comptonMean]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
    fun x hx => mean x (Ioo_subset_Icc_self hx)]
  congr 2
  have im : middleCos m ω '' uIcc (-1) 1 ⊆ Icc (-1) 1 := by
    rintro _ ⟨c, hc, rfl⟩
    rw [uIcc_of_le (by norm_num)] at hc
    exact (h4 c hc).1
  have sub := intervalIntegral.integral_comp_mul_deriv' (a := -1) (b := 1) (f := middleCos m ω) (f' := fun c => (m ^ 2
      + 2 * m * ω) / m ^ 2 * left m ω c ^ 2) (g := fun x => angular m 0 m 0 E (f x))
    (fun c hc => by rw [uIcc_of_le (by norm_num)] at hc; exact middle_deriv hm hω hc.2)
    (fun c hc => by
      rw [uIcc_of_le (by norm_num)] at hc
      have n : 1 + ω / m * (1 - c) ≠ 0 := by have : 0 ≤ ω / m * (1 - c) := mul_nonneg (by positivity) (by linarith [hc.2])
                                             positivity
      unfold left
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption)))
    ((cont.mul continuousOn_const).mono im)
  rw [h1, h2] at sub
  rw [← sub]
  refine intervalIntegral.integral_congr fun c hc => ?_
  rw [uIcc_of_le (by norm_num)] at hc
  have r0 := (left_pos hm hω hc.2).1
  have q : left m ω c * (m + ω * (1 - c)) = m := by
    have : m + ω * (1 - c) ≠ 0 := by have := mul_nonneg hω.le (sub_nonneg.2 hc.2); positivity
    simp only [left]; field_simp
  have k : 1 / (m * ω) - 1 / (m * (ω * left m ω c)) = -(1 - c) / m ^ 2 := by field_simp; linear_combination q
  have e4 : e ^ 4 = (4 * π * α) ^ 2 := by rw [← he]; ring
  simp only [Function.comp_apply, f, Rl c hc, k, angular, klein, e4]
  rw [show m ^ 2 + 2 * m * ω = E ^ 2 from e2.symm]
  have hπ := Real.pi_ne_zero
  field_simp; ring

/-- All directions together, `x = ω/m`: `2π(α/m)² {(1 + x)/x³ [2x(1 + x)/(1 + 2x) − ln(1 + 2x)] + ln(1 + 2x)/(2x) − (1 + 3x)/(1 + 2x)²}`. -/
theorem klein_total {m ω : ℝ} (α : ℝ) (hm : 0 < m) (hω : 0 < ω) :
    let x := ω / m
    2 * π * ∫ c in (-1 : ℝ)..1, klein α m ω c = 2 * π * (α / m) ^ 2 * ((1 + x) / x ^ 3 * (2 * x * (1 + x) / (1 + 2 * x) - Real.log (1 + 2 * x)) + Real.log (1 + 2 * x) / (2 * x)
      - (1 + 3 * x) / (1 + 2 * x) ^ 2) := by
  intro x
  have x0 : 0 < x := by positivity
  let G : ℝ → ℝ := fun z => -1 / (2 * z ^ 2) + Real.log z - 2 / x * (Real.log z + 1 / z) + 1 / x ^ 2 * (z - 2 * Real.log z - 1 / z)
  have z0 : ∀ c ∈ uIcc (-1 : ℝ) 1, 0 < 1 + x * (1 - c) := by
    intro c hc
    rw [uIcc_of_le (by norm_num)] at hc
    have := mul_nonneg x0.le (sub_nonneg.2 hc.2)
    linarith
  have d : ∀ c ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun c => α ^ 2 / (2 * m ^ 2) * (-G (1 + x * (1 - c)) / x)) (klein α m ω c) c := by
    intro c hc
    have hz := z0 c hc
    have hz' := hz.ne'
    have dz : HasDerivAt (fun c => 1 + x * (1 - c)) (-x) c := (((hasDerivAt_id c).const_sub 1).const_mul x |>.const_add 1).congr_deriv (by ring)
    have inv : HasDerivAt (fun z : ℝ => 1 / z) (-1 / (1 + x * (1 - c)) ^ 2) (1 + x * (1 - c)) := by simpa [div_eq_mul_inv] using hasDerivAt_inv hz'
    have inv2 : HasDerivAt (fun z : ℝ => -1 / (2 * z ^ 2)) (1 / (1 + x * (1 - c)) ^ 3) (1 + x * (1 - c)) := by
      refine ((hasDerivAt_const _ (-1 : ℝ)).div ((hasDerivAt_pow 2 (1 + x * (1 - c))).const_mul 2) (by positivity)).congr_deriv ?_
      push_cast; field_simp; ring
    have lg := Real.hasDerivAt_log hz'
    have dG := ((inv2.add lg).sub ((lg.add inv).const_mul (2 / x))).add ((((hasDerivAt_id _).sub (lg.const_mul 2)).sub inv).const_mul (1 / x ^ 2))
    refine ((((dG.comp c dz).neg).div_const x).const_mul (α ^ 2 / (2 * m ^ 2))).congr_deriv ?_
    have : left m ω c = 1 / (1 + x * (1 - c)) := rfl
    rw [klein, this]
    generalize hz2 : 1 + x * (1 - c) = z at hz hz' ⊢
    have hc' : c = 1 - (z - 1) / x := by rw [← hz2]; field_simp; ring
    rw [hc']
    field_simp; ring
  have ci : ContinuousOn (klein α m ω) (uIcc (-1) 1) := by
    have n1 : ∀ c ∈ uIcc (-1 : ℝ) 1, 1 + ω / m * (1 - c) ≠ 0 := fun c hc => (z0 c hc).ne'
    have n2 : ∀ c ∈ uIcc (-1 : ℝ) 1, 1 / (1 + ω / m * (1 - c)) ≠ 0 := fun c hc => one_div_ne_zero (n1 c hc)
    unfold klein left
    fun_prop (disch := assumption)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d ci.intervalIntegrable]
  simp only [G, sub_self, mul_zero, add_zero, Real.log_one, show 1 + x * (1 - -1) = 1 + 2 * x by ring]
  field_simp
  ring

/-- **Soft light**: Thomson's `8πα²/(3m²)` is what the rate tends to as the light's energy goes to 0. -/
theorem thomson {m α e : ℝ} (hm : 0 < m) (he : e ^ 2 = 4 * π * α) :
    Filter.Tendsto (fun ω => sigma m 0 m 0 √(m ^ 2 + 2 * m * ω) (comptonMean e m)) (nhdsWithin 0 (Ioi 0)) (nhds (ENNReal.ofReal (8 * π * α ^ 2 / (3 * m ^ 2)))) := by
  have lim : Filter.Tendsto (fun ω => ∫ c in (-1 : ℝ)..1, klein α m ω c) (nhdsWithin 0 (Ioi 0)) (nhds (∫ c in (-1 : ℝ)..1, α ^ 2 / (2 * m ^ 2) * (1 + c ^ 2))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => α ^ 2 / (2 * m ^ 2) * 3) ?_ ?_ intervalIntegrable_const ?_
    · refine Filter.Eventually.of_forall fun ω => Measurable.aestronglyMeasurable ?_
      unfold klein left; fun_prop
    · filter_upwards [self_mem_nhdsWithin] with ω hω
      refine Filter.Eventually.of_forall fun c hc => ?_
      rw [uIoc_of_le (by norm_num)] at hc
      obtain ⟨r0, r1⟩ := left_pos hm hω hc.2
      have c2 : 0 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
      have e : klein α m ω c = α ^ 2 / (2 * m ^ 2) * (left m ω c ^ 3 + left m ω c - left m ω c ^ 2 * (1 - c ^ 2)) := by rw [klein]; field_simp
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ α ^ 2 / (2 * m ^ 2))]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have r2 : left m ω c ^ 2 ≤ 1 := pow_le_one₀ r0.le r1
      have r3 : left m ω c ^ 3 ≤ 1 := pow_le_one₀ r0.le r1
      have a := mul_nonneg (sq_nonneg (left m ω c)) c2
      have b : left m ω c ^ 2 * (1 - c ^ 2) ≤ 1 := by nlinarith [sq_nonneg c, sq_nonneg (left m ω c)]
      rw [abs_le]; constructor <;> nlinarith [pow_pos r0 3]
    · refine Filter.Eventually.of_forall fun c _ => ?_
      have : ContinuousAt (fun ω => klein α m ω c) 0 := by
        have n1 : 1 + 0 / m * (1 - c) ≠ 0 := by simp
        have n2 : 1 / (1 + 0 / m * (1 - c)) ≠ 0 := by simp
        unfold klein left
        fun_prop (disch := assumption)
      have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have z : klein α m 0 c = α ^ 2 / (2 * m ^ 2) * (1 + c ^ 2) := by simp [klein, left]
      rwa [z] at h
  have v : ∫ c in (-1 : ℝ)..1, α ^ 2 / (2 * m ^ 2) * (1 + c ^ 2) = α ^ 2 / (2 * m ^ 2) * (8 / 3) := by
    have := parabola 1 0 1
    simp only [zero_mul, add_zero, one_mul] at this
    rw [intervalIntegral.integral_const_mul, this]; norm_num
  rw [v] at lim
  have := (ENNReal.continuous_ofReal.tendsto _).comp (lim.const_mul (2 * π))
  rw [show 2 * π * (α ^ 2 / (2 * m ^ 2) * (8 / 3)) = 8 * π * α ^ 2 / (3 * m ^ 2) by field_simp] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω hω
  exact (klein_nishina hm hω he).symm

/-! ### An electron and a positron into light -/

/-- `ℳ` of the code for `e⁻e⁺ → γγ`: the electron gives off `k₁` first, or the row of the positron does. -/
noncomputable def annihilate (c m t w : ℝ) (p₁ p₂ k₁ k₂ : Real4) (h h' i j : Bool) : ℂ :=
  -I * dot (I • current c c (row (v p₂ m j)) (travelColumn (share (t - m * m) 0) (vec p₁ - vec k₁) m ((I • (slash (pol k₁ 0 true (some h)) * hand c c)) *ᵥ u p₁ m i))) (pol k₂ 0 true (some h'))
    + -I * dot (I • current c c (travelRow (share (w - m * m) 0) (vec p₂ - vec k₁) m (row (v p₂ m j) ᵥ* (I • (slash (pol k₁ 0 true (some h)) * hand c c)))) (u p₁ m i))
        (pol k₂ 0 true (some h'))

theorem annihilate_eq (c m t w : ℝ) (p₁ p₂ k₁ k₂ : Real4) (h h' i j : Bool) :
    annihilate c m t w p₁ p₂ k₁ k₂ h h' i j = -c ^ 2 * (row (v p₂ m j) ⬝ᵥ middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (pol k₁ 0 true (some h))
      (pol k₂ 0 true (some h')) *ᵥ u p₁ m i) := by
  rw [annihilate, dot_smul_left, dot_smul_left, current_dot, current_dot, hand_same, travel_column, travel_row, neg_sub, middle]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_mulVec, mulVec_smul, dotProduct_smul, vecMul_smul, smul_dotProduct, add_mulVec, dotProduct_add, smul_eq_mul, mulVec_mulVec,
    ← dotProduct_mulVec, ← mul_assoc]
  generalize row (v p₂ m j) ⬝ᵥ (slash (pol k₂ 0 true (some h')) * _ * _) *ᵥ u p₁ m i = α
  generalize row (v p₂ m j) ⬝ᵥ (slash (pol k₁ 0 true (some h)) * _ * _) *ᵥ u p₁ m i = β
  linear_combination -(c : ℂ) ^ 2 * (share (t - m * m) 0 * α + share (w - m * m) 0 * β) * (I * I - 1) * Complex.I_mul_I

/-- What light's own symmetry asks for, for any two ends of the line: `p` runs into it and `p'` out of it, light brings `k` and takes `k'` away. -/
theorem line_ward {p p' k k' : Vec} {m : ℝ} {ψ χ : Spin → ℂ} (h : (slash p - (m : ℂ) • 1) *ᵥ ψ = 0) (h' : χ ᵥ* (slash p' - (m : ℂ) • 1) = 0) (keep : p + k = p' + k') {D D' : ℂ}
    (d : D * (dot (p + k) (p + k) - (m : ℂ) ^ 2) = 1) (d' : D' * (dot (p' - k) (p' - k) - (m : ℂ) ^ 2) = 1) (a : Vec) :
    χ ⬝ᵥ middle m D D' (p + k) (p' - k) k a *ᵥ ψ = 0 ∧ χ ⬝ᵥ middle m D D' (p + k) (p' - k) a k' *ᵥ ψ = 0 := by
  have r : p' - k = p - k' := by rw [sub_eq_sub_iff_add_eq_add, ← keep]
  have a₁ := ward (Q := p + k) rfl h
  have a₂ := ward_row (Q := p' - k) (k := -k) (by abel) h'
  have a₃ := ward_row (Q := p + k) keep h'
  have a₄ := ward (Q := p' - k) (k := -k') (by rw [r]; abel) h
  rw [slash_neg, neg_mul, vecMul_neg, neg_eq_iff_eq_neg] at a₂
  rw [slash_neg, mul_neg, neg_mulVec, neg_eq_iff_eq_neg] at a₄
  constructor
  · simp only [middle, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [mul_assoc (slash a), ← mulVec_mulVec, a₁, ← mulVec_mulVec _ (slash k * _), dotProduct_mulVec _ (slash k * _), a₂]
    simp only [mulVec_smul, dotProduct_smul, neg_dotProduct, smul_dotProduct, smul_eq_mul]
    linear_combination (χ ⬝ᵥ slash a *ᵥ ψ) * (d - d')
  · simp only [middle, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
    rw [← mulVec_mulVec _ (slash k' * _), dotProduct_mulVec _ (slash k' * _), a₃, mul_assoc (slash a), ← mulVec_mulVec, a₄]
    simp only [mulVec_neg, mulVec_smul, dotProduct_smul, dotProduct_neg, smul_dotProduct, smul_eq_mul]
    linear_combination (χ ⬝ᵥ slash a *ᵥ ψ) * (d - d')

/-- **`e⁻e⁺ → γγ`**, summed over all helicities, with `x = p₁·k₁` and `y = p₁·k₂`: `8c⁴ [y/x + x/y + 2m²(1/x + 1/y) − m⁴(1/x + 1/y)²]`. It is Compton's with one photon and the electron
that leaves carried over to the other side. -/
theorem annihilate_square {p₁ p₂ k₁ k₂ : Real4} {m t w x y : ℝ} (c : ℝ) (o₁ : OnShell p₁ m) (o₂ : OnShell p₂ m) (o₃ : OnShell k₁ 0) (o₄ : OnShell k₂ 0)
    (keep : vec p₁ + vec p₂ = vec k₁ + vec k₂) (ht : dot (vec p₁ - vec k₁) (vec p₁ - vec k₁) = t) (hu : dot (vec p₁ - vec k₂) (vec p₁ - vec k₂) = w)
    (hx : dot (vec p₁) (vec k₁) = x) (hy : dot (vec p₁) (vec k₂) = y) (x0 : x ≠ 0) (y0 : y ≠ 0) :
    ∑ h, ∑ h', ∑ i, ∑ j, ‖annihilate c m t w p₁ p₂ k₁ k₂ h h' i j‖ ^ 2 = 8 * c ^ 4 * (y / x + x / y + 2 * m ^ 2 * (1 / x + 1 / y) - m ^ 4 * (1 / x + 1 / y) ^ 2) := by
  have r : vec k₁ - vec p₂ = vec p₁ - vec k₂ := by rw [sub_eq_sub_iff_add_eq_add, keep]
  have r' : -vec p₂ - -vec k₁ = vec p₁ - vec k₂ := by rw [← r]; abel
  have ht' : t - m * m = -2 * x := by
    apply Complex.ofReal_injective
    rw [dot_sub_left, dot_sub_right, dot_sub_right, o₁.dot, o₃.dot, dot_comm (vec k₁) (vec p₁), hx] at ht
    push_cast at ht ⊢; linear_combination -ht
  have hw' : w - m * m = -2 * y := by
    apply Complex.ofReal_injective
    rw [dot_sub_left, dot_sub_right, dot_sub_right, o₁.dot, o₄.dot, dot_comm (vec k₂) (vec p₁), hy] at hu
    push_cast at hu ⊢; linear_combination -hu
  have hkk : dot (vec k₁) (vec k₂) = x + y := by
    have q : vec p₂ = vec k₁ + vec k₂ - vec p₁ := by rw [← keep]; abel
    have := o₂.dot
    rw [q] at this
    simp only [dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, o₁.dot, o₃.dot, o₄.dot, dot_comm (vec k₁) (vec p₁), dot_comm (vec k₂) (vec p₁), dot_comm (vec k₂) (vec k₁), hx,
        hy] at this
    push_cast at this
    linear_combination this / 2
  have cx : (x : ℂ) ≠ 0 := by exact_mod_cast x0
  have cy : (y : ℂ) ≠ 0 := by exact_mod_cast y0
  have D : share (t - m * m) 0 = ((-1 / (2 * x) : ℝ) : ℂ) := by rw [share_eq _ _ (.inl (by rw [ht']; simpa using x0)), ht']; push_cast; simp [div_eq_mul_inv]
  have D' : share (w - m * m) 0 = ((-1 / (2 * y) : ℝ) : ℂ) := by rw [share_eq _ _ (.inl (by rw [hw']; simpa using y0)), hw']; push_cast; simp [div_eq_mul_inv]
  have W := fun i j => line_ward (k := -vec k₁) (k' := vec k₂) (D := share (t - m * m) 0) (D' := share (w - m * m) 0) (u_dirac o₁ i)
    (show row (v p₂ m j) ᵥ* (slash (-vec p₂) - (m : ℂ) • 1) = 0 by
      rw [show slash (-vec p₂) - (m : ℂ) • (1 : Matrix Spin Spin ℂ) = -(slash (vec p₂) + (m : ℂ) • 1) by rw [slash_neg]; module, vecMul_neg, v_row_dirac o₂, neg_zero])
    (by rw [← sub_eq_add_neg, sub_eq_iff_eq_add, add_assoc, add_comm (vec k₂), ← keep]; abel)
    (by rw [← sub_eq_add_neg, ht, D, show (t : ℂ) - (m : ℂ) ^ 2 = -2 * x by have := congrArg Complex.ofReal ht'; push_cast at this; linear_combination this]; push_cast; field_simp)
    (by rw [r', hu, D', show (w : ℂ) - (m : ℂ) ^ 2 = -2 * y by have := congrArg Complex.ofReal hw'; push_cast at this; linear_combination this]; push_cast; field_simp)
  rw [show -vec p₂ - -vec k₁ = vec k₁ - vec p₂ by abel, ← sub_eq_add_neg] at W
  apply Complex.ofReal_injective
  have e : ∀ h h' i j, ((‖annihilate c m t w p₁ p₂ k₁ k₂ h h' i j‖ : ℝ) : ℂ) ^ 2
      = c ^ 4 * (row (v p₂ m j) ⬝ᵥ middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (pol k₁ 0 true (some h)) (pol k₂ 0 true (some h')) *ᵥ u p₁ m i
        * conj (row (v p₂ m j) ⬝ᵥ middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (pol k₁ 0 true (some h)) (pol k₂ 0 true (some h')) *ᵥ u p₁ m i)) := by
    intro h h' i j
    rw [← Complex.ofReal_pow, norm_sq, annihilate_eq, map_mul, map_neg, map_pow, Complex.conj_ofReal]; ring
  push_cast
  simp only [e, ← Finset.mul_sum]
  have q : ∀ i j, ∑ h, ∑ h', (row (v p₂ m j) ⬝ᵥ middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁
      - vec p₂) (pol k₁ 0 true (some h)) (pol k₂ 0 true (some h')) *ᵥ u p₁ m i
        * conj (row (v p₂ m j) ⬝ᵥ middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (pol k₁ 0 true (some h)) (pol k₂ 0 true (some h')) *ᵥ u p₁ m i))
      = ∑ μ, eta μ * ∑ ν, eta ν * (row (v p₂ m j) ⬝ᵥ middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (Pi.single μ 1) (Pi.single ν 1) *ᵥ u p₁ m i
        * conj (row (v p₂ m j) ⬝ᵥ middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (Pi.single μ 1) (Pi.single ν 1) *ᵥ u p₁ m i)) := by
    intro i j
    have a₁ := fun h' => light_linear o₃ (coming (row (v p₂ m j)) (u p₁ m i) m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (pol k₂ 0 true (some h')))
      (by have := (coming (row (v p₂ m j)) (u p₁ m i) m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (pol k₂ 0 true (some h'))).map_neg (vec k₁)
          rw [← neg_eq_zero, ← this]; exact (W i j _).1) true
    have a₂ := fun μ => light_linear o₄ (going (row (v p₂ m j)) (u p₁ m i) m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (Pi.single μ 1))
      (W i j _).2 true
    simp only [coming, going, LinearMap.coe_mk, AddHom.coe_mk] at a₁ a₂
    rw [Finset.sum_comm]
    simp only [a₁, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, a₂, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have T : ∀ μ ν, ∑ i, ∑ j, (row (v p₂ m j) ⬝ᵥ middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (Pi.single μ 1) (Pi.single ν 1) *ᵥ u p₁ m i
        * conj (row (v p₂ m j) ⬝ᵥ middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ - vec k₁) (vec k₁ - vec p₂) (Pi.single μ 1) (Pi.single ν 1) *ᵥ u p₁ m i))
      = -trace ((slash (vec p₁ + -vec k₁ - vec k₂) + (m : ℂ) • 1) * middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ + -vec k₁) (vec p₁ - vec k₂) (Pi.single μ 1) (Pi.single ν 1)
        * (slash (vec p₁) + (m : ℂ) • 1) * middle m (share (t - m * m) 0) (share (w - m * m) 0) (vec p₁ + -vec k₁) (vec p₁ - vec k₂) (Pi.single ν 1) (Pi.single μ 1)) := by
    intro μ ν
    have g₁ : vec p₁ - vec k₁ = vec (p₁ - k₁) := by ext; simp [vec]
    have g₂ : vec p₁ - vec k₂ = vec (p₁ - k₂) := by ext; simp [vec]
    have g₃ : slash (vec p₁ + -vec k₁ - vec k₂) + (m : ℂ) • (1 : Matrix Spin Spin ℂ) = -(slash (vec p₂) - (m : ℂ) • 1) := by
      rw [show vec p₁ + -vec k₁ - vec k₂ = -vec p₂ by rw [← sub_eq_add_neg, sub_sub, ← keep]; abel, slash_neg]; module
    rw [g₃, ← sub_eq_add_neg, Finset.sum_comm, spin_sum, v_sum o₂, u_sum o₁, r, D, D', g₁, g₂, adj_middle]
    simp only [neg_mul, trace_neg, neg_neg]
  have swap : ∀ F : Bool → Bool → Bool → Bool → ℂ, ∑ h, ∑ h', ∑ i, ∑ f, F h h' i f = ∑ i, ∑ f, ∑ h, ∑ h', F h h' i f := by
    intro F; simp only [Fintype.sum_bool]; ring
  have swap' : ∀ F : Bool → Bool → Fin 4 → Fin 4 → ℂ, ∑ i, ∑ f, ∑ μ, eta μ * ∑ ν, eta ν * F i f μ ν = ∑ μ, eta μ * ∑ ν, eta ν * ∑ i, ∑ f, F i f μ ν := by
    intro F
    simp only [Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [← mul_add, ← Finset.sum_add_distrib]
  rw [swap]
  simp only [q]
  rw [swap']
  simp only [T, mul_neg, Finset.sum_neg_distrib]
  rw [compton_trace (k := -vec k₁) (x := -x) (y := y) o₁.dot (by rw [dot_neg_left, dot_neg_right, neg_neg]; simpa using o₃.dot) (by simpa using o₄.dot) (by rw [dot_neg_right, hx]) hy
    (by rw [dot_neg_left, hkk]; ring) (neg_ne_zero.2 cx) cy (by rw [D]; push_cast; field_simp) (by rw [D']; push_cast; rfl)]
  field_simp
  ring

/-- `|ℳ|²` of `e⁻e⁺ → γγ`, averaged over the spins that come in. -/
noncomputable def annihilateMean (e m : ℝ) (p : Fin 4 → Real4) : ℝ :=
  1 / 4 * ∑ h, ∑ h', ∑ i, ∑ j, ‖annihilate e m (rdot (p 0 - p 2) (p 0 - p 2)) (rdot (p 0 - p 3) (p 0 - p 3)) (p 0) (p 1) (p 2) (p 3) h h' i j‖ ^ 2

/-- **The whole rate of `e⁻e⁺ → γγ`**, counted half because the two are alike: `πα²/(sβ²) · [(3 − β⁴) ln((1 + β)/(1 − β)) − 2β(2 − β²)]` with `β = √(1 − 4m²/s)`. -/
theorem into_light {m E α e : ℝ} (hm : 0 < m) (h : 2 * m < E) (he : e ^ 2 = 4 * π * α) :
    let β := √(1 - 4 * m ^ 2 / E ^ 2)
    sigma m m 0 0 E (annihilateMean e m) / 2 = ENNReal.ofReal (π * α ^ 2 / (E ^ 2 * β ^ 2) * ((3 - β ^ 4) * Real.log ((1 + β) / (1 - β)) - 2 * β * (2 - β ^ 2))) := by
  intro β
  have hE : 0 < E := by linarith
  have h1 : m + m < E := by linarith
  have h2 : (0 : ℝ) + 0 < E := by simpa using hE
  have r1 : 0 < 1 - 4 * m ^ 2 / E ^ 2 := by rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have b2 : β ^ 2 = 1 - 4 * m ^ 2 / E ^ 2 := Real.sq_sqrt r1.le
  have b0 : 0 < β := Real.sqrt_pos.2 r1
  have b1 : β < 1 := by have : 0 < 4 * m ^ 2 / E ^ 2 := by positivity
                        nlinarith
  have m2 : m ^ 2 = E ^ 2 * (1 - β ^ 2) / 4 := by rw [b2]; field_simp; ring
  clear_value β
  have p1 : momentum E m m = E / 2 * β := by
    rw [← Real.sqrt_sq (momentum_nonneg hm.le hm.le E), ← Real.sqrt_sq (by positivity : 0 ≤ E / 2 * β), momentum_sq hm.le hm.le h1]
    congr 1; rw [mul_pow, b2]; field_simp; ring
  have p2 := (no_masses hE 0).2.2
  have e1 : energy m (momentum E m m) = E / 2 := by rw [energy_share hm.le hm.le h1]; field_simp; ring
  have e2 : energy 0 (momentum E 0 0) = E / 2 := by rw [energy_share le_rfl le_rfl h2]; field_simp; ring
  let f : ℝ → ℝ := fun x => 2 * e ^ 4 * ((1 + β * x) / (1 - β * x) + (1 - β * x) / (1 + β * x) + 2 * m ^ 2 * (1 / (E ^ 2 / 4 * (1 - β * x)) + 1 / (E ^ 2 / 4 * (1 + β * x)))
    - m ^ 4 * (1 / (E ^ 2 / 4 * (1 - β * x)) + 1 / (E ^ 2 / 4 * (1 + β * x))) ^ 2)
  have n : ∀ x ∈ Icc (-1 : ℝ) 1, 0 < 1 - β * x ∧ 0 < 1 + β * x := fun x hx => by constructor <;> nlinarith [hx.1, hx.2]
  have mean : ∀ x ∈ Icc (-1 : ℝ) 1, annihilateMean e m (collide m m 0 0 E (Real.arccos x)) = f x := by
    intro x hx
    obtain ⟨⟨o₁, o₂, o₃, o₄⟩, keep, -, ht, hu⟩ := collision hm.le hm.le le_rfl le_rfl h1 h2 (Real.arccos x)
    obtain ⟨n1, n2⟩ := n x hx
    have hx' : rdot (collide m m 0 0 E (Real.arccos x) 0) (collide m m 0 0 E (Real.arccos x) 2) = E ^ 2 / 4 * (1 - β * x) := by
      simp only [collide, rdot, cons_val, Real.cos_arccos hx.1 hx.2]; rw [e1, e2, p1, p2]; ring
    have hy' : rdot (collide m m 0 0 E (Real.arccos x) 0) (collide m m 0 0 E (Real.arccos x) 3) = E ^ 2 / 4 * (1 + β * x) := by
      simp only [collide, rdot, cons_val, Real.cos_arccos hx.1 hx.2]; rw [e1, e2, p1, p2]; ring
    rw [annihilateMean, annihilate_square e o₁ o₂ o₃ o₄ keep ht hu (rdot_cast' _ _).symm (rdot_cast' _ _).symm (by rw [hx']; positivity) (by rw [hy']; positivity), hx', hy']
    simp only [f]
    field_simp
    ring
  have c1 : ∀ x ∈ Icc (-1 : ℝ) 1, 1 - β * x ≠ 0 := fun x hx => (n x hx).1.ne'
  have c2 : ∀ x ∈ Icc (-1 : ℝ) 1, 1 + β * x ≠ 0 := fun x hx => (n x hx).2.ne'
  have c3 : ∀ x ∈ Icc (-1 : ℝ) 1, E ^ 2 / 4 * (1 - β * x) ≠ 0 := fun x hx => mul_ne_zero (by positivity) (c1 x hx)
  have c4 : ∀ x ∈ Icc (-1 : ℝ) 1, E ^ 2 / 4 * (1 + β * x) ≠ 0 := fun x hx => mul_ne_zero (by positivity) (c2 x hx)
  have cont : ContinuousOn f (Icc (-1) 1) := by fun_prop (disch := assumption)
  rw [sigma_eq (f := f) hm.le hm.le le_rfl le_rfl h1 h2 cont (fun x hx => by
    rw [← mean x (Ioo_subset_Icc_self hx), annihilateMean]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity))
    fun x hx => mean x (Ioo_subset_Icc_self hx), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_div_of_pos two_pos]
  congr 1
  let L : ℝ → ℝ := fun x => Real.log (1 + β * x) - Real.log (1 - β * x)
  have d : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt (fun x => α ^ 2 / (4 * E ^ 2 * β) * (2 * (-1 * x + 1 / β * L x) + 4 * (1 - β ^ 2) / (2 * β) * L x
      - 4 * (1 - β ^ 2) ^ 2 * (x / (2 * ((1 - β * x) * (1 + β * x))) + L x / (4 * β)))) (angular m m 0 0 E (f x) / 2) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    obtain ⟨n1, n2⟩ := n x hx
    have a := (hasDerivAt_id x).const_mul β
    have dL : HasDerivAt L (β / (1 + β * x) + β / (1 - β * x)) x := by
      refine (((a.const_add 1).log (by simpa using n2.ne')).sub ((a.const_sub 1).log (by simpa using n1.ne'))).congr_deriv ?_
      simp only [id]; field_simp; ring
    have dQ : HasDerivAt (fun x => x / (2 * ((1 - β * x) * (1 + β * x)))) ((1 + (β * x) ^ 2) / (2 * ((1 - β * x) * (1 + β * x)) ^ 2)) x := by
      refine ((hasDerivAt_id x).div (((a.const_sub 1).mul (a.const_add 1)).const_mul 2) (by simp only [id, Pi.mul_apply]; positivity)).congr_deriv ?_
      simp only [id, Pi.mul_apply]; field_simp; ring
    have := ((((((hasDerivAt_id x).const_mul (-1)).add (dL.const_mul (1 / β))).const_mul 2).add (dL.const_mul (4 * (1 - β ^ 2) / (2 * β)))).sub
      ((dQ.add (dL.div_const (4 * β))).const_mul (4 * (1 - β ^ 2) ^ 2))).const_mul (α ^ 2 / (4 * E ^ 2 * β))
    refine this.congr_deriv ?_
    have e4 : e ^ 4 = (4 * π * α) ^ 2 := by rw [← he]; ring
    have m4 : m ^ 4 = (E ^ 2 * (1 - β ^ 2) / 4) ^ 2 := by rw [← m2]; ring
    have hπ := Real.pi_ne_zero
    simp only [f, angular, p1, p2, e4, m4, m2]
    field_simp
    ring
  have ci : ContinuousOn (fun x => angular m m 0 0 E (f x) / 2) (uIcc (-1) 1) := by
    rw [uIcc_of_le (by norm_num)]; exact (cont.mul continuousOn_const).div_const 2
  rw [mul_div_assoc, ← intervalIntegral.integral_div, intervalIntegral.integral_eq_sub_of_hasDerivAt d ci.intervalIntegrable]
  have q1 : 0 < 1 - β := by linarith
  have q2 : 0 < 1 + β := by linarith
  simp only [L, mul_one, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [Real.log_div q2.ne' q1.ne']
  field_simp
  ring

end QMKitChecks.Textbook
