import QMKitChecks.FluidTimeSearch

/-! Replay time subdivision from a depth, a final frame index and the
list of intervals that passed the spatial test. All split intervals
necessarily failed that test. Emit every leaf, including failures. -/

open QMKitChecks.FluidTimeSearch

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let d :: n :: passed := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "expected depth and last frame index")
    let some depth := d.toNat? | throw (IO.userError "bad depth")
    let some last := n.toNat? | throw (IO.userError "bad frame")
    let result := search (fun t : ℚ => t)
      (fun _ _ a b => passed.contains s!"{a}-{b}") depth 0 last
    let spans := result.leaves.map fun p => s!"{p.lo}-{p.hi}-{p.resolved}"
    IO.println <| String.intercalate " "
      ([toString result.tests, toString result.stack] ++ result.frames.map toString ++ spans)
