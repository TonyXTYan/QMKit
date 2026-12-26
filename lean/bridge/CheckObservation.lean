import QMKitChecks.FluidObservation

/-! Execute the observation rules on exact fractions from the synthetic camera. -/

open QMKitChecks.FluidObservation

private def number (s : String) : Option ℚ := do
  let [n, d] := s.splitOn "/" | none
  let denom ← d.toNat?
  guard (denom ≠ 0)
  return (← n.toInt?) / (denom : ℚ)

private def label : Option Bool → String
  | some true => "+"
  | some false => "-"
  | none => "?"

private def check (line : String) : Option String := do
  let [u, l, ub, lb, b, gain, η, β] ← (line.trimAscii.toString.splitOn " ").mapM number | none
  let p : Readings ℚ := ⟨u, l, ub, lb⟩
  return s!"{signal p} {label (observe p b gain η β)}"

def main : IO Unit := do
  let input ← IO.getStdin
  let mut n := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    n := n + 1
    let some answer := check line | throw (IO.userError s!"bad input at {n}")
    IO.println answer
