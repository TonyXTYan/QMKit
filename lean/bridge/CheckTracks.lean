import QMKitChecks.FluidStability
import QMKitChecks.FluidInclusion

/-!
Evaluate the exact grid and centre models on the numbers represented
by the Python inputs. Path keys are doubled integers. Two separate
lengths prefix the lists of masked and ambiguous cells.
-/

open QMKitChecks FluidFaces FluidTracks

private def number (s : String) : Option ℚ := do
  let [n,d] := s.splitOn "/" | none
  let denom ← d.toNat?
  guard (denom ≠ 0)
  return (← n.toInt?) / (denom : ℚ)

private def sample (s : String) : Option (Option ℚ) :=
  if s = "?" then some none else (number s).map some

private def point (p : Point) := [p.1,p.2.1,p.2.2]
private def pack (ps : List Point) := ps.length :: ps.flatMap point

private def check (line : String) : Option String := do
  let kind :: inputs := line.trimAscii.toString.splitOn " " | none
  if kind == "include" then
    let [a,b,c,d,e,f,g,h,η,κ,r] ← inputs.mapM number | none
    return toString (FluidInclusion.accept ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ η κ r)
  if kind == "centre" then
    let [a,b,c,d,e,f,g,h,η,tol] ← inputs.mapM number | none
    let re : FluidCentre.Corners ℚ := ⟨a,b,c,d⟩
    let im : FluidCentre.Corners ℚ := ⟨e,f,g,h⟩
    let (x,y) := FluidCentre.locate re im
    return s!"{x} {y} {FluidCentre.checked re im 1 1 η tol}"
  guard (kind == "grid" || kind == "stable")
  let nx :: ny :: nt :: per :: half :: tol :: data := inputs | none
  let g : Grid := ⟨← nx.toNat?, ← ny.toNat?, ← nt.toNat?, per == "1"⟩
  let (budget, data) := if kind == "stable" then (data.take 3, data.drop 3) else ([], data)
  let a := (← data.mapM sample).toArray
  guard (a.size == g.nx * g.ny * g.nt)
  let p := fun (x,y,t) => a[x + g.nx * (y + g.ny * t)]?.join
  if kind == "stable" then
    let [ε,ρ,τ] ← budget.mapM number | none
    return toString (FluidStability.certify g p (← number half) (← number tol) ⟨ε,ρ,τ⟩)
  let r := run g (← number half) (← number tol) p
  let out := pack r.masked ++ pack r.ambiguous ++ r.tracks.flatMap pack
  return String.intercalate " " (out.map toString)

def main : IO Unit := do
  let input ← IO.getStdin
  let mut n := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    n := n + 1
    let some out := check line | throw (IO.userError s!"bad input at {n}")
    IO.println out
