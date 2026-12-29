import QMKitChecks.FluidPopulation
import QMKitChecks.FluidContact

/-! Exact replay for a finite population, a viewing boundary or a measured level. -/

open QMKitChecks

private def number (s : String) : Option ℚ := do
  let [n,d] := s.splitOn "/" | none
  let den ← d.toNat?
  guard (den ≠ 0)
  return (← n.toInt?) / (den : ℚ)

private def check (line : String) : Option String := do
  let fields := line.trimAscii.toString.splitOn " "
  if let "member" :: values := fields then
    let [x,r,e] ← values.mapM number | none
    return match FluidPopulation.member x r e with
      | some true => "inside"
      | some false => "outside"
      | none => "unknown"
  if let "contact" :: values := fields then
    let [x,y,e,t] ← values.mapM number | none
    if !FluidContact.check x y e t then return "unknown"
    let c := FluidContact.centre x y
    let r := FluidContact.radius x y e t
    return s!"{if x < y then "rising" else "falling"} {c} {r}"
  let a :: b :: c :: values := fields | none
  let [s,t,l] ← [a,b,c].mapM String.toNat? | none
  let [x,y,e,f,m,err,d] ← values.mapM number | none
  if !FluidPopulation.valid s t l e f err d then return "unknown"
  let p := FluidPopulation.summary s t l x y e f m err d
  return String.intercalate " " ([p.change,p.changeError,p.motion,p.motionError,
    p.selection,p.selectionError,p.survivor,p.survivorError,p.lower,p.upper].map toString)

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some answer := check line | throw (IO.userError "invalid comparison input")
    IO.println answer
