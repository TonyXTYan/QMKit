import QMKitChecks.FluidResolution

/-!
Each line supplies a doubling limit, the two input bounds, the finest
spacing and nine rational readings. Select a spacing before applying the
stencil. With measured entries bounded by 3 and determinant margin at
least 1, the response rate for unit forcing gives a tolerance of 28
times the entry error.
-/

open QMKitChecks FluidCurvature FluidResponse FluidResolution

private def number (s : String) : Option ℚ := do
  let [n,d] := s.splitOn "/" | none
  let denom ← d.toNat?
  guard (denom ≠ 0)
  return (← n.toInt?) / (denom : ℚ)

private def encode (r : ℚ) := s!"{r.num}/{r.den}"

private def checkLine (line : String) : Option String := do
  let depth :: data := line.splitOn " " | none
  let d ← depth.toNat?
  let [M,η,h,a,b,c,p,q,r,x,y,z] ← data.mapM number | none
  guard (0 ≤ M ∧ 0 ≤ η ∧ 0 < h)
  let (j, calls) := plan M η h d
  let k := 2^j*h
  let patch : Fin 3 → Fin 3 → ℚ := ![![a,b,c], ![p,q,r], ![x,y,z]]
  let H := stencil k k fun i => patch i.1 i.2
  let e := bound M η k
  let values := String.intercalate " " ([k, e, H.xx, H.xy, H.yy].map encode)
  return s!"{j} {calls} {values} {accept H e 1 (28*e)}"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some result := checkLine line.trimAscii.toString | throw (IO.userError "bad patch")
    IO.println result
