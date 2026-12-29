import QMKitChecks.FluidLift

/-!
Read eight fractions per line, with positive denominators. The order is
endpoint x, y, error radius, next centre u, v, uniqueness radius, period
in x, period in y. Return the two signed shifts or `none`. A separate
command compares two swept boxes, with one record per axis.
-/

open QMKitChecks

private def number (s : String) : Option ℚ := do
  let [n,d] := s.splitOn "/" | none
  let denom ← d.toNat?
  guard (denom ≠ 0)
  return (← n.toInt?) / (denom : ℚ)

private def check (line : String) : Option String := do
  let fields := line.trimAscii.toString.splitOn " "
  if let "separate" :: args := fields then
    let [a,b,r,c,d,s,l,u,v,e,w,x,f,h] ← args.mapM number | none
    return toString (FluidLift.separate a b r c d s l || FluidLift.separate u v e w x f h)
  let [x,y,r,u,v,h,Lx,Ly] ← fields.mapM number | none
  return match FluidLift.find x y r u v h Lx Ly with
    | some (k,l) => s!"{k} {l}"
    | none => "none"

def main : IO Unit := do
  let input ← IO.getStdin
  let mut n := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    n := n + 1
    let some ok := check line | throw (IO.userError s!"bad input at {n}")
    IO.println ok
