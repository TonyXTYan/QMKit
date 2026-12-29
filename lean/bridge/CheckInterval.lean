import QMKitChecks.FluidIntervalJoin

/-!
Read the real and imaginary corner samples at both endpoints, followed
by the error bound, the two curvature bounds and the square radius.
For accepted intervals return the final trial point and error radius
in cell widths after the Boolean decision. A line starting with `join` gives two triples (x, y, radius) in common
physical coordinates. The first is the smaller error enclosure and the
second the proposed uniqueness square. Use positive denominators.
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
    return toString (FluidInterval.join (x,y) r (u,v) s)
  let [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,E,Lx,Ly,r] ← fields.mapM number | none
  let re₀ : FluidCentre.Corners ℚ := ⟨a,b,c,d⟩
  let im₀ : FluidCentre.Corners ℚ := ⟨e,f,g,h⟩
  let re₁ : FluidCentre.Corners ℚ := ⟨i,j,k,l⟩
  let im₁ : FluidCentre.Corners ℚ := ⟨m,n,o,p⟩
  if !FluidInterval.accept re₀ im₀ re₁ im₁ E Lx Ly r then return "false"
  let (x,y) := FluidInclusion.trial re₁ im₁
  let η := FluidInterval.budget re₀ im₀ re₁ im₁ E Lx Ly
  let ρ := FluidInterval.endpointRadius re₁ im₁ η (FluidInterval.rateError E Lx Ly)
  return s!"true {x} {y} {ρ}"

def main : IO Unit := do
  let input ← IO.getStdin
  let mut n := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    n := n + 1
    let some ok := check line | throw (IO.userError s!"bad input at {n}")
    IO.println ok
