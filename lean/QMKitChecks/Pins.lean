/-
Ten pins: the score of a game, when the pins are set up again, and how two bodies knock: `demos/parts/pins.js`.
-/
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ten pin bowling

`score` reads a plain list of the pins that fell with each ball, and has to find out for itself where each frame begins and which later balls count twice. The
rules are stated here by frames.

* `score_game`, `total_game` : **for every whole game the code gives what the rules say**: ten frames, each with the points of all frames up to it. A strike
  counts 10 and the next two balls, a spare 10 and the next one, wherever those balls lie.
* `most`, `perfect` : no game has more than 300 points, and twelve strikes have 300.
* `fresh_iff` : `freshRack` and `marks` agree on when all ten pins are set up anew, at every moment of a game, the tenth frame included.
* `knock_momentum`, `knock_back`, `knock_energy` : two bodies that knock keep their momentum, part with `bounce` of the speed with which they came, and lose the
  energy that goes with that, never gaining any.
* `falls_once` : no pin falls twice.

The rest of `topple` is a rule of thumb: what falls when a sliding pin comes near, and its steps of 0.01 in time.
-/

namespace QMKitChecks.Pins

/-! ### The score -/

/-- A frame as `score` gives it: its balls, the points up to it if they are known by now, and whether it is over. -/
structure Frame where
  balls : List ℕ
  total : Option ℕ
  done : Bool
  deriving DecidableEq

/-- The loop of `score` with so many frames left, for the balls from the next frame on and the sum so far, which is `none` once it waits for later balls. -/
def frames : ℕ → List ℕ → Option ℕ → List Frame
  | 0, _, _ => []
  | _ + 1, [], _ => []
  | left + 1, a :: more, sum =>
    let strike := a = 10
    let spare := ¬strike ∧ ∃ b ∈ more.head?, a + b = 10
    let need := if strike ∨ spare then 3 else 2
    let take := if left = 0 then need else if strike then 1 else 2
    let sum' := if need ≤ (a :: more).length then sum.map (· + ((a :: more).take need).sum) else none
    ⟨(a :: more).take take, sum', ((a :: more).take take).length = take⟩ :: frames left ((a :: more).drop take) sum'

theorem frames_nil (left : ℕ) (sum : Option ℕ) : frames left [] sum = [] := by cases left <;> rfl

/-- `score(balls).score`: the last total that is known. -/
def total (balls : List ℕ) : ℕ := (frames 10 balls (some 0)).foldl (fun s f => f.total.getD s) 0

/-- One of the first nine frames by the rules: a strike, or two balls that take 10 pins together or fewer, the first of them not all. -/
inductive Turn where
  | strike
  | two (a b : ℕ) (first : a < 10) (both : a + b ≤ 10)

/-- Its balls. -/
def Turn.balls : Turn → List ℕ
  | .strike => [10]
  | .two a b _ _ => [a, b]

/-- **The rule for its points**, with all balls after it: a strike has 10 and the next two balls, a spare 10 and the next one, and any other frame its own pins. -/
def Turn.points (after : List ℕ) : Turn → ℕ
  | .strike => 10 + (after.take 2).sum
  | .two a b _ _ => if a + b = 10 then 10 + (after.take 1).sum else a + b

/-- The tenth frame: two balls, or three if the first two hold a strike or a spare. -/
inductive Last where
  | open (a b : ℕ) (both : a + b < 10)
  | spare (a b c : ℕ) (first : a < 10) (both : a + b = 10) (third : c ≤ 10)
  | strike (b c : ℕ) (second : b ≤ 10) (third : c ≤ 10)

def Last.balls : Last → List ℕ
  | .open a b _ => [a, b]
  | .spare a b c _ _ _ => [a, b, c]
  | .strike b c _ _ => [10, b, c]

/-- All balls of these frames, in turn. -/
def all (turns : List Turn) (last : Last) : List ℕ := (turns.map Turn.balls).flatten ++ last.balls

/-- The frames as the rules have them, from `sum` points on. -/
def ruled : List Turn → Last → ℕ → List Frame
  | [], last, sum => [⟨last.balls, some (sum + last.balls.sum), true⟩]
  | t :: turns, last, sum => ⟨t.balls, some (sum + t.points (all turns last)), true⟩ :: ruled turns last (sum + t.points (all turns last))

theorem two_more (turns : List Turn) (last : Last) : 2 ≤ (all turns last).length := by
  have : 2 ≤ last.balls.length := by cases last <;> simp [Last.balls]
  rw [all, List.length_append]; omega

/-- **For every whole game the code gives the ten frames of the rules**, each with its own balls and the points of all frames up to it. -/
theorem score_game (turns : List Turn) (last : Last) (sum : ℕ) : frames (turns.length + 1) (all turns last) (some sum) = ruled turns last sum := by
  induction turns generalizing sum with
  | nil =>
    cases last with
    | «open» a b h =>
      have h1 : ¬a = 10 := by omega
      have h2 : ¬a + b = 10 := by omega
      simp [all, Last.balls, frames, ruled, h1, h2]
    | spare a b c h1 h2 _ =>
      have h3 : ¬a = 10 := by omega
      simp [all, Last.balls, frames, ruled, h2, h3]
    | strike b c _ _ => simp [all, Last.balls, frames, ruled]
  | cons t turns ih =>
    have hl := two_more turns last
    have e : all (t :: turns) last = t.balls ++ all turns last := by simp [all]
    obtain ⟨x, y, rest, hr⟩ : ∃ x y rest, all turns last = x :: y :: rest := by
      match h : all turns last with
      | [] => rw [h] at hl; simp at hl
      | [x] => rw [h] at hl; simp at hl
      | x :: y :: rest => exact ⟨x, y, rest, rfl⟩
    have ne : ¬turns.length + 1 = 0 := by omega
    rw [e, ruled, ← ih, hr]
    cases t with
    | strike => simp [Turn.balls, Turn.points, frames, add_assoc]
    | two a b h1 h2 =>
      have h3 : ¬a = 10 := by omega
      by_cases h4 : a + b = 10
      · simp [Turn.balls, Turn.points, frames, h3, h4]
        have : a + (b + x) = 10 + x := by omega
        simp [this]
      · simp [Turn.balls, Turn.points, frames, h3, h4]

/-- The points of a game by the rules. -/
def points : List Turn → Last → ℕ
  | [], last => last.balls.sum
  | t :: turns, last => t.points (all turns last) + points turns last

/-- **The score of a whole game** is the sum of the points of its frames. -/
theorem total_game (turns : List Turn) (last : Last) (h : turns.length = 9) : total (all turns last) = points turns last := by
  have fold : ∀ (turns : List Turn) (sum s : ℕ), (ruled turns last sum).foldl (fun s f => f.total.getD s) s = sum + points turns last := by
    intro turns
    induction turns with
    | nil => intro sum s; simp [ruled, points]
    | cons t turns ih => intro sum s; rw [ruled, List.foldl_cons, ih, points, add_assoc]
  have := score_game turns last 0
  rw [h] at this
  rw [total, this, fold, zero_add]

theorem ball_most (turns : List Turn) (last : Last) : ∀ b ∈ all turns last, b ≤ 10 := by
  intro b hb
  rcases List.mem_append.1 hb with hb | hb
  · obtain ⟨l, hl, hb⟩ := List.mem_flatten.1 hb
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hl
    cases t <;> simp [Turn.balls] at hb <;> omega
  · cases last <;> simp [Last.balls] at hb <;> omega

/-- **No game has more than 300 points.** -/
theorem most (turns : List Turn) (last : Last) (h : turns.length = 9) : total (all turns last) ≤ 300 := by
  have few : ∀ (l : List ℕ) (k : ℕ), (∀ b ∈ l, b ≤ 10) → (l.take k).sum ≤ 10 * k := by
    intro l
    induction l with
    | nil => intro k _; simp
    | cons a l ih =>
      intro k h
      cases k with
      | zero => simp
      | succ k =>
        have := ih k fun b hb => h b (List.mem_cons_of_mem _ hb)
        have := h a List.mem_cons_self
        rw [List.take_succ_cons, List.sum_cons]; omega
  have each : ∀ turns : List Turn, points turns last ≤ 30 * (turns.length + 1) := by
    intro turns
    induction turns with
    | nil => cases last <;> simp [points, Last.balls] <;> omega
    | cons t turns ih =>
      have h1 := few _ 1 (ball_most turns last)
      have h2 := few _ 2 (ball_most turns last)
      rw [points, List.length_cons]
      cases t with
      | strike => rw [Turn.points]; omega
      | two a b _ hb => rw [Turn.points]; split_ifs <;> omega
  rw [total_game turns last h]
  have := each turns
  omega

/-- Twelve strikes have 300, and a spare of 5 and 5 in each frame has 150. -/
theorem perfect : total (List.replicate 12 10) = 300 ∧ total (List.replicate 21 5) = 150 := by decide

/-! ### When the pins are set up again -/

/-- What `marks` keeps from ball to ball: what the ball before took of the ten pins that stand now, and `none` if they have just been set up. -/
def rack (balls : List ℕ) : Option ℕ := balls.foldl (fun first n => if first.getD 0 + n = 10 ∨ first ≠ none then none else some n) none

/-- `freshRack(balls)`, from the last frame and whether the game is over. -/
def fresh (balls : List ℕ) : Bool :=
  let list := frames 10 balls (some 0)
  match list.getLast? with
  | none => true
  | some last =>
    if last.done then true
    else match last.balls with
      | [a] => a = 10
      | a :: b :: _ => if a = 10 then b = 10 else a + b = 10
      | [] => false

theorem frames_done (turns : List Turn) (left : ℕ) (rest : List ℕ) (sum : Option ℕ) (h : turns.length ≤ left) (hl : left - turns.length ≠ 0) :
    ∃ early sum', frames left ((turns.map Turn.balls).flatten ++ rest) sum = early ++ frames (left - turns.length) rest sum' ∧ (∀ f ∈ early, f.done) ∧
        early.length = turns.length := by
  induction turns generalizing left sum with
  | nil => exact ⟨[], sum, by simp, by simp, rfl⟩
  | cons t turns ih =>
    obtain ⟨left, rfl⟩ : ∃ k, left = k + 1 := ⟨left - 1, by simp at h; omega⟩
    have hz : ¬left = 0 := by simp at h hl; omega
    have go : ∀ sum', ∃ early sum'', frames left ((turns.map Turn.balls).flatten ++ rest) sum' = early ++ frames (left + 1 - (t :: turns).length) rest sum'' ∧
        (∀ f ∈ early, f.done) ∧
        early.length = turns.length := fun sum' => by
      have := ih left sum' (by simpa using h) (by simpa using hl)
      simpa using this
    cases t with
    | strike =>
      simp only [List.map_cons, List.flatten_cons, Turn.balls, List.cons_append, List.nil_append, frames, true_or, ite_true, hz, ite_false,
          List.take_succ_cons, List.take_zero,
        List.drop_succ_cons, List.drop_zero]
      obtain ⟨early, sum'', e, hd, hn⟩ := go _
      rw [e]
      exact ⟨_ :: early, sum'', rfl, fun f hf => by rcases List.mem_cons.1 hf with rfl | hf; · simp
                                                    · exact hd f hf, by simp [hn]⟩
    | two a b h1 h2 =>
      have h3 : ¬a = 10 := by omega
      simp only [List.map_cons, List.flatten_cons, Turn.balls, List.cons_append, List.nil_append, frames, h3, hz, ite_false, List.take_succ_cons,
          List.take_zero, List.drop_succ_cons,
        List.drop_zero]
      obtain ⟨early, sum'', e, hd, hn⟩ := go _
      rw [e]
      exact ⟨_ :: early, sum'', rfl, fun f hf => by rcases List.mem_cons.1 hf with rfl | hf; · simp
                                                    · exact hd f hf, by simp [hn]⟩

/-- After whole frames all ten stand anew. -/
theorem rack_turns (turns : List Turn) (rest : List ℕ) : rack ((turns.map Turn.balls).flatten ++ rest) = rack rest := by
  induction turns with
  | nil => rfl
  | cons t turns ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc]
    cases t with
    | strike => simpa [rack, Turn.balls] using ih
    | two a b h1 h2 =>
      have h3 : ¬a = 10 := by omega
      simpa [rack, Turn.balls, h3] using ih

/-- What can have been thrown in a frame that is not over: nothing, one ball that left some pins, or in the tenth frame a strike, a strike with one more ball,
or a spare. -/
def Begun (tenth : Prop) (balls : List ℕ) : Prop :=
  balls = [] ∨ (∃ a < 10, balls = [a]) ∨ (tenth ∧ (balls = [10] ∨ (∃ b ≤ 10, balls = [10, b]) ∨ ∃ a b, a < 10 ∧ a + b = 10 ∧ balls = [a, b]))

/-- **The two ways of the code to tell whether the pins have been set up again agree** at every moment of a game: after any whole frames and what has been
thrown of the next. -/
theorem fresh_iff (turns : List Turn) (begun : List ℕ) (h : turns.length ≤ 9) (hb : Begun (turns.length = 9) begun) :
    fresh ((turns.map Turn.balls).flatten ++ begun) = (rack ((turns.map Turn.balls).flatten ++ begun)).isNone := by
  obtain ⟨early, sum', e, hd, hn⟩ := frames_done turns 10 begun (some 0) (by omega) (by omega)
  rw [rack_turns, fresh, e]
  obtain ⟨left, hleft⟩ : ∃ k, 10 - turns.length = k + 1 := ⟨9 - turns.length, by omega⟩
  rw [hleft]
  rcases hb with rfl | ⟨a, ha, rfl⟩ | ⟨h9, rfl | ⟨b, hb, rfl⟩ | ⟨a, b, ha, hab, rfl⟩⟩
  · rcases List.eq_nil_or_concat early with rfl | ⟨l, f, rfl⟩
    · simp [frames, rack]
    · have := hd f (by simp)
      simp [frames, rack, this]
  · have h3 : ¬a = 10 := by omega
    have z : left = 0 ∨ ¬left = 0 := em _
    rcases z with z | z <;> simp [frames, frames_nil, rack, h3, z]
  · obtain rfl : left = 0 := by omega
    simp [frames, rack]
  · obtain rfl : left = 0 := by omega
    by_cases hb' : b = 10 <;> simp [frames, rack, hb']
  · obtain rfl : left = 0 := by omega
    have h3 : ¬a = 10 := by omega
    simp [frames, rack, h3, hab]

/-! ### Knocks -/

/-- `push` of `topple`, for bodies of the masses `m` and `M` that come together at the speed `closing` along the line between them. -/
noncomputable def push (m M closing bounce : ℝ) : ℝ := max closing 0 * (1 + bounce) / (1 / m + 1 / M)

/-- The two velocities after a knock along the unit vector `(nx, ny)` from the first body to the second. -/
noncomputable def knock (m M bounce nx ny : ℝ) (v w : ℝ × ℝ) : (ℝ × ℝ) × (ℝ × ℝ) :=
  let p := push m M ((v.1 - w.1) * nx + (v.2 - w.2) * ny) bounce
  ((v.1 - p / m * nx, v.2 - p / m * ny), (w.1 + p / M * nx, w.2 + p / M * ny))

variable {m M bounce nx ny : ℝ} (v w : ℝ × ℝ)

/-- **No momentum is lost.** -/
theorem knock_momentum (hm : 0 < m) (hM : 0 < M) : let k := knock m M bounce nx ny v w
    m * k.1.1 + M * k.2.1 = m * v.1 + M * w.1 ∧ m * k.1.2 + M * k.2.2 = m * v.2 + M * w.2 := by
  simp only [knock]
  constructor <;> field_simp <;> ring

/-- **They part with `bounce` times the speed** with which they came together, along the line between them. -/
theorem knock_back (hm : 0 < m) (hM : 0 < M) (hn : nx ^ 2 + ny ^ 2 = 1) (h : 0 ≤ (v.1 - w.1) * nx + (v.2 - w.2) * ny) : let k := knock m M bounce nx ny v w
    (k.1.1 - k.2.1) * nx + (k.1.2 - k.2.2) * ny = -bounce * ((v.1 - w.1) * nx + (v.2 - w.2) * ny) := by
  simp only [knock, push, max_eq_left h]
  generalize hc : (v.1 - w.1) * nx + (v.2 - w.2) * ny = c
  have e : c * (1 + bounce) / (1 / m + 1 / M) / m + c * (1 + bounce) / (1 / m + 1 / M) / M = c * (1 + bounce) := by
    have : m + M ≠ 0 := by positivity
    field_simp
  linear_combination hc - (c * (1 + bounce) / (1 / m + 1 / M) / m + c * (1 + bounce) / (1 / m + 1 / M) / M) * hn - e

/-- **The energy lost** is that of the closing speed, less what `bounce` gives back. So for `bounce` between 0 and 1 no knock makes energy. -/
theorem knock_energy (hm : 0 < m) (hM : 0 < M) (hn : nx ^ 2 + ny ^ 2 = 1) (h : 0 ≤ (v.1 - w.1) * nx + (v.2 - w.2) * ny) : let k := knock m M bounce nx ny v w
    (m * (k.1.1 ^ 2 + k.1.2 ^ 2) + M * (k.2.1 ^ 2 + k.2.2 ^ 2)) / 2 = (m * (v.1 ^ 2 + v.2 ^ 2) + M * (w.1 ^ 2 + w.2 ^ 2)) / 2
      - m * M / (m + M) * (1 - bounce ^ 2) * ((v.1 - w.1) * nx + (v.2 - w.2) * ny) ^ 2 / 2 := by
  simp only [knock, push, max_eq_left h]
  generalize hc : (v.1 - w.1) * nx + (v.2 - w.2) * ny = c
  have s : m + M ≠ 0 := by positivity
  have e : c * (1 + bounce) / (1 / m + 1 / M) = c * (1 + bounce) * (m * M / (m + M)) := by field_simp; ring
  rw [e]
  set P := c * (1 + bounce) * (m * M / (m + M)) with hP
  have h1 : m * (P / m) = P := by field_simp
  have h2 : M * (P / M) = P := by field_simp
  have h3 : P * (P / m + P / M) = P * (c * (1 + bounce)) := by rw [hP]; field_simp; ring
  have k : m * M / (m + M) * (1 - bounce ^ 2) * c ^ 2 = P * c * (1 - bounce) := by rw [hP]; ring
  rw [k]
  linear_combination (-P) * hc + ((P / m) ^ 2 * m + (P / M) ^ 2 * M) / 2 * hn + ((P / m) / 2 - (v.1 * nx + v.2 * ny)) * h1
    + ((P / M) / 2 + (w.1 * nx + w.2 * ny)) * h2 + h3 / 2

/-- What a hit does to the flags and to the list of the fallen: `down.push` only if the pin still stood, and it stands no more. -/
def hit {ι : Type*} [DecidableEq ι] (s : (ι → Bool) × List ι) (i : ι) : (ι → Bool) × List ι := if s.1 i then (Function.update s.1 i false, s.2 ++ [i]) else s

/-- **No pin falls twice**, however often it is hit. -/
theorem falls_once {ι : Type*} [DecidableEq ι] (standing : ι → Bool) (hits : List ι) : let s := hits.foldl hit (standing, [])
    s.2.Nodup ∧ ∀ i ∈ s.2, s.1 i = false ∧ standing i = true := by
  suffices h : ∀ s : (ι → Bool) × List ι, (s.2.Nodup ∧ (∀ i ∈ s.2, s.1 i = false ∧ standing i = true) ∧ ∀ i, s.1 i = true → standing i = true) →
      (hits.foldl hit s).2.Nodup ∧ (∀ i ∈ (hits.foldl hit s).2, (hits.foldl hit s).1 i = false ∧ standing i = true) by
    exact h _ ⟨List.nodup_nil, by simp, fun _ h => h⟩
  induction hits with
  | nil => exact fun s h => ⟨h.1, h.2.1⟩
  | cons j hits ih =>
    rintro s ⟨h1, h2, h3⟩
    refine ih _ ?_
    rw [hit]
    split_ifs with hj
    · have new : j ∉ s.2 := fun hm => by simp [(h2 j hm).1] at hj
      refine ⟨List.nodup_append.2 ⟨h1, by simp, fun a ha b hb => ?_⟩, fun i hi => ?_, fun i hi => ?_⟩
      · rw [List.mem_singleton.1 hb]; rintro rfl; exact new ha
      · rcases List.mem_append.1 hi with hi | hi
        · refine ⟨?_, (h2 i hi).2⟩
          by_cases hij : i = j
          · subst hij; simp
          · simp [Function.update_of_ne hij, (h2 i hi).1]
        · rw [List.mem_singleton.1 hi]; exact ⟨by simp, h3 j hj⟩
      · by_cases hij : i = j
        · subst hij; exact h3 i hj
        · simp only [Function.update_of_ne hij] at hi; exact h3 i hi
    · exact ⟨h1, h2, h3⟩

end QMKitChecks.Pins
