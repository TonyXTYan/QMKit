import QMKitChecks.FluidNearest
import QMKitChecks.FluidPeriodic

/-!
Each input line gives two integer periods, a reach and two pictures separated by a bar.
A picture is a list of integer triples (x, y, sign). Use rational displacements and
squared distances to compare exact minima without evaluating a square root.
-/

open QMKitChecks FluidPeriodic

private def picture : List Int → Option (List (Detection ℚ))
  | [] => some []
  | x :: y :: s :: rest => do
    guard (s = 1 ∨ s = -1)
    return ⟨x, y, decide (s = 1)⟩ :: (← picture rest)
  | _ => none

private def numbers (line : String) : Option (List Int) :=
  ((line.splitOn " ").filter (· != "")).mapM String.toInt?

private def checkLine (line : String) : Option String := do
  let [left, right] := line.splitOn "|" | none
  let lx :: ly :: r :: xs ← numbers left | none
  let a ← picture xs
  let b ← picture (← numbers right)
  let c := candidates (lx : ℚ) ly r a.get b.get
  let d := fun i j =>
    let (x, y) := displacement (lx : ℚ) ly (a.get i) (b.get j)
    x*x + y*y
  let showPairs := fun pairs : List (Fin a.length × Fin b.length) =>
    String.intercalate " " (pairs.map fun (i, j) => s!"{i.val},{j.val}")
  return showPairs (FluidLink.links c) ++ "|" ++ showPairs (FluidNearest.links c d)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some result := checkLine line.trimAscii.toString | throw (IO.userError "bad picture")
    IO.println result
