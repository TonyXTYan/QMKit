import QMKitChecks.FluidSchedule

/-!
Each line gives the initial short and long counts and a flag for each
time before the end of the block. Return the times of the saved pictures.
-/

open QMKitChecks.FluidSchedule

private def checkLine (line : String) : Option String := do
  let m :: n :: bits ← (line.splitOn " ").mapM String.toNat? | none
  guard (bits.length = m + 2*n)
  guard (bits.all (· ≤ 1))
  let p := fun t => bits[t]? == some 1
  return String.intercalate " " ((times 0 (gaps p 0 m n)).map toString)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some result := checkLine line.trimAscii.toString | throw (IO.userError "bad block")
    IO.println result
