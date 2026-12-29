import QMKitChecks.FluidRadius

/-!
Replay the window decisions and containments produced by the grid search.
All inputs are exact fractions. A window gives two anticlockwise pairs of
real and imaginary corner records, E, Lx and Ly. Recompute the
least admissible radius rather than trusting a proposed value.
-/
open QMKitChecks

private def number (s : String) : Option ℚ := do
  let [n,d] := s.splitOn "/" | none
  let denom ← d.toNat?
  guard (denom ≠ 0)
  return (← n.toInt?) / (denom : ℚ)

private def check (line : String) : Option String := do
  let fields := line.trimAscii.toString.splitOn " "
  if let "join" :: inputs := fields then
    let [x,y,r,u,v,s] ← inputs.mapM number | none
    return toString <| FluidInterval.join (x,y) r (u,v) s
  let [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,E,Lx,Ly] ← fields.mapM number | none
  let A : FluidCentre.Corners ℚ := ⟨a,b,c,d⟩
  let B : FluidCentre.Corners ℚ := ⟨e,f,g,h⟩
  let C : FluidCentre.Corners ℚ := ⟨i,j,k,l⟩
  let D : FluidCentre.Corners ℚ := ⟨m,n,o,p⟩
  if !FluidRadius.check A B C D E Lx Ly then return "false"
  let r := FluidRadius.radius A B C D E Lx Ly
  let re := FluidSlope.pool A C
  let im := FluidSlope.pool B D
  let (x,y) := FluidInclusion.trial re im
  let (u,v) := FluidInclusion.trial (FluidSlope.pool C A) (FluidSlope.pool D B)
  let sign : Int := if FluidCentre.det (FluidCentre.fit re) (FluidCentre.fit im) > 0 then 1 else -1
  return s!"true {x} {y} {u} {v} {r} {sign}"

def main : IO Unit := do
  let input ← IO.getStdin
  let mut n := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    n := n + 1
    let some ok := check line | throw (IO.userError s!"bad input at {n}")
    IO.println ok
