/-
`levels.follow`: how `_line_up` puts the levels at a new place in the order of the old ones, and when the states that it makes stay orthonormal.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Module

/-!
# Levels that are followed

`_line_up` has the states of the last place, and the levels of the new one in groups of equal ones. One after the other it takes the largest share that a line has in a
group with room, and gives the line to that group. Then each line of a group gets what the group holds of its old state, made orthogonal to the lines before it.

* `all_placed`, `rearranged` : every line gets a group and every group as many lines as it has levels, whatever the shares are. So `values` is a rearrangement of the levels.
* `made_orthonormal` : the states of the lines of a group are orthonormal, if none of the projections lies in the span of those before it.
* `clear_enough` : that holds where what the lines of the group miss of their shares adds up to less than 1. The code asks for `CLEAR = 0.75` of each line, which is enough
  for groups of up to three levels. For larger groups it is not: with two groups of five, each line can have 0.8 of its group and the states come out far from orthogonal.

States of different groups are orthogonal because the new states are. That the search halfway finds every crossing is not claimed.
-/

namespace QMKitChecks.Lines

/-! ### Who goes where -/

section Greedy
variable {n : ℕ} {G : Type*} [Fintype G] [DecidableEq G]

/-- How many lines a group has got. -/
def got (took : Fin n → Option G) (g : G) : ℕ := (Finset.univ.filter fun line => took line = some g).card

/-- One turn of the loop: `(g, line)` is a pair with the largest share among the lines that are free and the groups with room. -/
structure Turn (size : G → ℕ) (share : G → Fin n → ℝ) (took took' : Fin n → Option G) : Prop where
  pick : ∃ g line, took line = none ∧ got took g < size g ∧ (∀ g' line', took line' = none → got took g' < size g' → share g' line' ≤ share g line)
    ∧ took' = Function.update took line (some g)

omit [Fintype G] in
lemma got_update {took : Fin n → Option G} {line : Fin n} (h : took line = none) (g g' : G) :
    got (Function.update took line (some g)) g' = got took g' + if g = g' then 1 else 0 := by
  unfold got
  split_ifs with e
  · subst e
    rw [← Finset.card_insert_of_notMem (a := line) (s := Finset.univ.filter fun l => took l = some g) (by simp [h])]
    congr 1; ext l
    by_cases hl : l = line
    · subst hl; simp
    · simp [hl]
  · rw [add_zero]; congr 1; ext l
    by_cases hl : l = line
    · subst hl; simp [h, e]
    · simp [Function.update_of_ne hl]

/-- The lines that have a group. -/
def placed (took : Fin n → Option G) : ℕ := (Finset.univ.filter fun line => took line ≠ none).card

lemma placed_eq (took : Fin n → Option G) : placed took = ∑ g, got took g := by
  unfold placed got
  rw [← Finset.card_biUnion]
  · congr 1; ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact Option.ne_none_iff_exists'
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hab (Option.some.inj (h1.symm.trans h2))

/-- **Whatever the shares are, after `n` turns every line has a group and every group is full**, and no turn before that is without a choice. -/
theorem all_placed {size : G → ℕ} (hs : ∑ g, size g = n) (share : G → Fin n → ℝ) :
    (∀ took : Fin n → Option G, (∀ g, got took g ≤ size g) → placed took < n → ∃ took', Turn size share took took')
      ∧ ∀ s : ℕ → Fin n → Option G, (∀ l, s 0 l = none) → (∀ k < n, Turn size share (s k) (s (k + 1))) →
        (∀ l, s n l ≠ none) ∧ ∀ g, got (s n) g = size g := by
  constructor
  · intro took hle hlt
    have h1 : ∃ l, took l = none := by
      by_contra h
      push Not at h
      have : placed took = n := by unfold placed; rw [Finset.filter_true_of_mem fun l _ => h l]; simp
      omega
    have h2 : ∃ g, got took g < size g := by
      by_contra h
      push Not at h
      have := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => h g
      rw [hs, ← placed_eq] at this; omega
    let F := (Finset.univ : Finset (G × Fin n)).filter fun p => took p.2 = none ∧ got took p.1 < size p.1
    have hF : F.Nonempty := by
      obtain ⟨l, hl⟩ := h1
      obtain ⟨g, hg⟩ := h2
      exact ⟨(g, l), by simp [F, hl, hg]⟩
    obtain ⟨p, hp, hmax⟩ := F.exists_max_image (fun p => share p.1 p.2) hF
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp hmax
    exact ⟨_, ⟨p.1, p.2, hp.1, hp.2, fun g' l' h3 h4 => hmax (g', l') ⟨h3, h4⟩, rfl⟩⟩
  · intro s s0 step
    have inv : ∀ k ≤ n, (∀ g, got (s k) g ≤ size g) ∧ placed (s k) = k := by
      intro k
      induction k with
      | zero => intro _; exact ⟨fun g => by simp [got, s0], by simp [placed, s0]⟩
      | succ k ih =>
        intro hk
        obtain ⟨a, b⟩ := ih (by omega)
        obtain ⟨g, l, h1, h2, -, h4⟩ := (step k (by omega)).pick
        rw [h4]
        refine ⟨fun g' => ?_, ?_⟩
        · rw [got_update h1]
          split_ifs with e
          · subst e; omega
          · rw [add_zero]; exact a g'
        · rw [placed_eq]
          simp only [got_update h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          rw [← placed_eq, b]
    obtain ⟨a, b⟩ := inv n le_rfl
    constructor
    · intro l hl
      have : placed (s n) < n := by
        have h1 : (Finset.univ.filter fun line => s n line ≠ none) ⊂ Finset.univ := by
          rw [Finset.filter_ssubset]; exact ⟨l, Finset.mem_univ _, by simp [hl]⟩
        have := Finset.card_lt_card h1
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact this
      omega
    · intro g
      refine (Finset.sum_eq_sum_iff_of_le fun g _ => a g).1 ?_ g (Finset.mem_univ g)
      rw [← placed_eq, b, hs]

omit [Fintype G] in
/-- **So the levels at the new place are rearranged, and none is lost or doubled**: line by line they are the levels of the groups that the lines went to.
`group` is the group of each new level, and `where'` that of each line. -/
theorem rearranged {group where' : Fin n → G} (h : ∀ g, (Finset.univ.filter fun l => where' l = g).card = (Finset.univ.filter fun k => group k = g).card) :
    ∃ σ : Equiv.Perm (Fin n), ∀ l, group (σ l) = where' l := by
  have e : ∀ g, Nonempty ({l // where' l = g} ≃ {k // group k = g}) := fun g => by
    rw [← Fintype.card_eq, Fintype.card_subtype, Fintype.card_subtype, h]
  exact ⟨Equiv.ofFiberEquiv fun g => (e g).some, fun l => Equiv.ofFiberEquiv_map _ l⟩

end Greedy

/-! ### The states -/

section States
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The inner loop: what the states before it have of `v` is taken off, one after the other. -/
noncomputable def takeOff (v : V) : List V → V
  | [] => v
  | u :: us => takeOff (v - ⟪u, v⟫ • u) us

/-- `v / norm(v)`. -/
noncomputable def whole (v : V) : V := ((‖v‖⁻¹ : ℝ) : ℂ) • v

/-- The states of the lines of one group, from the projections of their old states. -/
noncomputable def made (ps : List V) : List V := ps.foldl (fun us p => us ++ [whole (takeOff p us)]) []

/-- All of length 1 and at right angles. -/
def Ortho (us : List V) : Prop := (∀ u ∈ us, ‖u‖ = 1) ∧ us.Pairwise fun a b => ⟪a, b⟫ = 0

lemma takeOff_span (v : V) (us : List V) : v - takeOff v us ∈ Submodule.span ℂ {u | u ∈ us} := by
  induction us generalizing v with
  | nil => simp [takeOff]
  | cons u us ih =>
    rw [takeOff]
    have h1 := Submodule.span_mono (s := {x | x ∈ us}) (t := {x | x ∈ u :: us}) (fun x (hx : x ∈ us) => List.mem_cons_of_mem u hx) (ih (v - ⟪u, v⟫ • u))
    have h2 : ⟪u, v⟫ • u ∈ Submodule.span ℂ {x | x ∈ u :: us} := Submodule.smul_mem _ _ (Submodule.subset_span List.mem_cons_self)
    have := Submodule.add_mem _ h1 h2
    rwa [sub_right_comm, sub_add_cancel] at this

lemma takeOff_right (v : V) {us : List V} (h : Ortho us) : ∀ u ∈ us, ⟪u, takeOff v us⟫ = 0 := by
  induction us generalizing v with
  | nil => simp
  | cons a us ih =>
    obtain ⟨h1, h2⟩ := h
    rw [List.pairwise_cons] at h2
    have hus : Ortho us := ⟨fun u hu => h1 u (List.mem_cons_of_mem a hu), h2.2⟩
    intro u hu
    rw [takeOff]
    rcases List.mem_cons.1 hu with rfl | hu
    · -- the rest does not touch the first any more
      have h3 := takeOff_span (v - ⟪u, v⟫ • u) us
      have h4 : ⟪u, (v - ⟪u, v⟫ • u) - takeOff (v - ⟪u, v⟫ • u) us⟫ = 0 := by
        refine Submodule.span_induction (p := fun x _ => ⟪u, x⟫ = 0) (fun x hx => h2.1 x hx) (by simp) (fun x y _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
          (fun c x _ hx => by rw [inner_smul_right, hx, mul_zero]) h3
      have h5 : ⟪u, v - ⟪u, v⟫ • u⟫ = 0 := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1 u List.mem_cons_self]; simp
      rw [inner_sub_right, h5, zero_sub, neg_eq_zero] at h4
      exact h4
    · exact ih _ hus u hu

/-- **The states of a group come out orthonormal**, if none of the projections lies in the span of those before it. -/
theorem made_orthonormal (ps : List V) (h : ∀ l p r, ps = l ++ p :: r → p ∉ Submodule.span ℂ {x | x ∈ l}) :
    Ortho (made ps) ∧ (made ps).length = ps.length ∧ Submodule.span ℂ {x | x ∈ made ps} = Submodule.span ℂ {x | x ∈ ps} := by
  induction ps using List.reverseRecOn with
  | nil => simp [made, Ortho]
  | append_singleton ps p ih =>
    obtain ⟨a, b, c⟩ := ih fun l q r e => h l q (r ++ [p]) (by rw [e]; simp)
    have hp := h ps p [] rfl
    have e : made (ps ++ [p]) = made ps ++ [whole (takeOff p (made ps))] := by simp [made, List.foldl_append]
    set us := made ps
    set v := takeOff p us with hv
    have h1 := takeOff_span p us
    have hv0 : v ≠ 0 := fun h0 => hp (by rw [← c]; rw [← hv, h0, sub_zero] at h1; exact h1)
    have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv0
    have set2 : ∀ (l : List V) (x : V), {y | y ∈ l ++ [x]} = insert x {y | y ∈ l} := fun l x => by
      ext y; simp [or_comm]
    rw [e]
    refine ⟨⟨fun u hu => ?_, ?_⟩, by simp [b], ?_⟩
    · rcases List.mem_append.1 hu with hu | hu
      · exact a.1 u hu
      · rw [List.mem_singleton.1 hu, whole, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
    · rw [List.pairwise_append]
      refine ⟨a.2, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      rw [List.mem_singleton.1 hy, whole, inner_smul_right, takeOff_right p a x hx, mul_zero]
    · rw [set2, set2, Submodule.span_insert, Submodule.span_insert, ← c]
      -- the new state and the projection differ by what is there already
      have k1 : p = (‖v‖ : ℂ) • whole v + (p - v) := by
        rw [whole, smul_smul]; push_cast; rw [mul_inv_cancel₀ hn, one_smul]; abel
      have k2 : whole v = ((‖v‖⁻¹ : ℝ) : ℂ) • (p - (p - v)) := by rw [whole, sub_sub_cancel]
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
      · rw [Submodule.span_singleton_le_iff_mem, k2]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self p)) (Submodule.mem_sup_right h1))
      · rw [Submodule.span_singleton_le_iff_mem, k1]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))) (Submodule.mem_sup_right h1)

/-- What a group of new states holds of `x`: `vectors[:, g] @ (vectors[:, g]† @ x)`. -/
noncomputable def held {κ : Type*} (v : κ → V) (g : Finset κ) (x : V) : V := ∑ k ∈ g, ⟪v k, x⟫ • v k

/-- The share of it, `shares` in the code. -/
noncomputable def share {κ : Type*} (v : κ → V) (g : Finset κ) (x : V) : ℝ := ∑ k ∈ g, ‖⟪v k, x⟫‖ ^ 2

lemma held_right {κ : Type*} [DecidableEq κ] {v : κ → V} (hv : Orthonormal ℂ v) (g : Finset κ) (x : V) {k : κ} (hk : k ∈ g) : ⟪v k, x - held v g x⟫ = 0 := by
  rw [inner_sub_right, held, hv.inner_right_sum _ hk, sub_self]

lemma inner_self_sq (x : V) : ⟪x, x⟫ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp

/-- What it does not hold is what the share is short of. -/
lemma missed {κ : Type*} [DecidableEq κ] {v : κ → V} (hv : Orthonormal ℂ v) (g : Finset κ) (x : V) : ‖x - held v g x‖ ^ 2 = ‖x‖ ^ 2 - share v g x := by
  have h1 : ⟪held v g x, x - held v g x⟫ = 0 := by
    rw [held, sum_inner]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [inner_smul_left, show ⟪v k, x - ∑ k ∈ g, ⟪v k, x⟫ • v k⟫ = 0 from held_right hv g x hk, mul_zero]
  have h2 : ⟪x, held v g x⟫ = (share v g x : ℂ) := by
    rw [held, inner_sum, share]; push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, ← inner_conj_symm x (v k), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have h3 : ⟪x - held v g x, x - held v g x⟫ = ((‖x‖ ^ 2 - share v g x : ℝ) : ℂ) := by
    conv_lhs => rw [inner_sub_left, h1, sub_zero, inner_sub_right, h2, inner_self_sq]
    push_cast; rfl
  rw [inner_self_sq] at h3
  exact Complex.ofReal_injective h3

lemma held_linear {κ : Type*} (v : κ → V) (g : Finset κ) {ι : Type*} (T : Finset ι) (c : ι → ℂ) (o : ι → V) :
    held v g (∑ i ∈ T, c i • o i) = ∑ i ∈ T, c i • held v g (o i) := by
  simp only [held, inner_sum, inner_smul_right, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- **When the lines of a group are clear enough**: if all together they miss less than 1 of their shares in it, no projection lies in the span of the others, and
`made_orthonormal` holds. With `CLEAR = 0.75` for each that is so for up to three lines. -/
theorem clear_enough {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] {v : κ → V} (hv : Orthonormal ℂ v) {o : ι → V} (ho : Orthonormal ℂ o) (g : Finset κ) (lines : List ι)
    (hd : lines.Nodup) (hs : (lines.map fun i => 1 - share v g (o i)).sum < 1) :
    ∀ l p r, lines.map (fun i => held v g (o i)) = l ++ p :: r → p ∉ Submodule.span ℂ {x | x ∈ l} := by
  intro l p r e hp
  obtain ⟨l1, l2, e1, rfl, e2⟩ := List.map_eq_append_iff.1 e
  obtain ⟨i, l3, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e2
  have nn : ∀ j, 0 ≤ 1 - share v g (o j) := fun j => by have := missed hv g (o j); rw [ho.1 j, one_pow] at this; rw [← this]; positivity
  rw [e1] at hd
  have hi : i ∉ l1 := fun h => (List.nodup_append.1 hd).2.2 i h i List.mem_cons_self rfl
  have e3 : {x | x ∈ l1.map fun i => held v g (o i)} = (fun j => held v g (o j)) '' (l1.toFinset : Set ι) := by ext x; simp
  rw [e3, Submodule.mem_span_image_finset_iff_exists_fun] at hp
  obtain ⟨c₀, hc⟩ := hp
  let c : ι → ℂ := fun j => if h : j ∈ l1.toFinset then c₀ ⟨j, h⟩ else 0
  replace hc : ∑ j ∈ l1.toFinset, c j • held v g (o j) = held v g (o i) := by
    rw [← hc, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun j _ => by simp only [c, dite_eq_left j.2]
  -- a state of these lines of which the group holds nothing
  let c' : ι → ℂ := Function.update (fun j => -c j) i 1
  set T := insert i l1.toFinset with hT
  have hiT : i ∉ l1.toFinset := by simpa using hi
  set x := ∑ j ∈ T, c' j • o j with hx
  have none : held v g x = 0 := by
    rw [hx, held_linear, hT, Finset.sum_insert hiT]
    have : ∑ j ∈ l1.toFinset, c' j • held v g (o j) = -∑ j ∈ l1.toFinset, c j • held v g (o j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show c' j = -c j from Function.update_of_ne (fun h : j = i => hiT (h ▸ hj)) _ _, neg_smul]
    rw [this, hc]; simp [c']
  have hn : ‖x‖ ^ 2 = ∑ j ∈ T, ‖c' j‖ ^ 2 := by
    have h1 : ⟪x, x⟫ = ((∑ j ∈ T, ‖c' j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hx, ho.inner_sum]; push_cast
      exact Finset.sum_congr rfl fun j _ => by rw [Complex.conj_mul']
    rw [inner_self_sq] at h1
    exact Complex.ofReal_injective h1
  have hpos : 1 ≤ ‖x‖ ^ 2 := by
    rw [hn]
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ‖c' j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_insert_self i _))
    simp [c']
  have hsum : ∑ j ∈ T, (1 - share v g (o j)) < 1 := by
    refine lt_of_le_of_lt ?_ hs
    rw [e1, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hT, Finset.sum_insert hiT, List.sum_toFinset _ (List.nodup_append.1 hd).1]
    have : 0 ≤ (l3.map fun i => 1 - share v g (o i)).sum := List.sum_nonneg fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact nn j
    linarith
  have short : ‖x‖ ≤ ∑ j ∈ T, ‖c' j‖ * ‖o j - held v g (o j)‖ := by
    have h1 : x = ∑ j ∈ T, c' j • (o j - held v g (o j)) := by
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [← held_linear, ← hx, none, sub_zero]
    calc ‖x‖ = ‖∑ j ∈ T, c' j • (o j - held v g (o j))‖ := by rw [← h1]
      _ ≤ _ := norm_sum_le_of_le _ fun j _ => (norm_smul _ _).le
  have cs := Finset.sum_mul_sq_le_sq_mul_sq T (fun j => ‖c' j‖) fun j => ‖o j - held v g (o j)‖
  have h2 : ∑ j ∈ T, ‖o j - held v g (o j)‖ ^ 2 = ∑ j ∈ T, (1 - share v g (o j)) := Finset.sum_congr rfl fun j _ => by rw [missed hv, ho.1 j, one_pow]
  rw [h2, ← hn] at cs
  have h3 : ‖x‖ ^ 2 ≤ (∑ j ∈ T, ‖c' j‖ * ‖o j - held v g (o j)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) short 2
  nlinarith

end States

end QMKitChecks.Lines
