import QMKitChecks.FluidStream

/-!
Read a pair of integer pictures per line, in the format of CheckNearest.
Print the counts and unique winners at both ends, the ordered links, the
number of pair reads, row inspections, column lookups and summary slots.
The computation uses exact rational costs. A dash denotes no winner.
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

private def describe {n m : ℕ} (v : Vector (FluidNearestScan.Summary ℚ (Fin n)) m) :=
  String.intercalate " " <| v.toList.map fun s =>
    let winner := (s.winner.map fun i => toString i.val).getD "-"
    s!"{s.count},{winner}"

private def checkLine (line : String) : Option String := do
  let [left, right] := line.splitOn "|" | none
  let lx :: ly :: r :: xs ← numbers left | none
  let a := (← picture xs).toArray
  let b := (← picture (← numbers right)).toArray
  let s := FluidStream.scan (lx : ℚ) ly r (fun i : Fin a.size => a[i]) (fun j : Fin b.size => b[j])
  let out := FluidNearestScan.finish s
  let pairs := String.intercalate " " (out.pairs.map fun (i, j) => s!"{i.val},{j.val}")
  let work := s!"{s.calls} {out.rows} {out.checks} {FluidNearestScan.slots s}"
  return String.intercalate "|" [describe s.left, describe s.right, pairs, work]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some result := checkLine line.trimAscii.toString | throw (IO.userError "bad picture")
    IO.println result
