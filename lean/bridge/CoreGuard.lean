import QMKitChecks.FluidCore

/-!
Read Python's sampled patches as exact rational numbers. Recompute the
stencil and error allowance before applying the guard. No computed
Hessian or acceptance threshold other than the requested tolerance
is taken from the Python result. Run by `check_core.py --lean`.
-/

open QMKitChecks FluidCurvature FluidResponse FluidCore

private def number (s : String) : Option ℚ := do
  let [n,d] := s.splitOn "/" | none
  let denom ← d.toNat?
  guard (denom ≠ 0)
  return (← n.toInt?) / (denom : ℚ)

private def check (line : String) : Option Bool := do
  let expected :: inputs := line.trimAscii.toString.splitOn " " | none
  guard (expected == "1" || expected == "0")
  let [hx,hy,η,offset,xx,xy,yy,b,tol,p,q,r,u,v,w,x,y,z] ← inputs.mapM number | none
  let patch : Fin 3 → Fin 3 → ℚ := ![![p,q,r], ![u,v,w], ![x,y,z]]
  let h ← estimate 3 3 hx hy fun i => some (patch i.1 i.2)
  let e := allowance hx hy η offset ⟨xx,xy,yy⟩
  let result := accept h e b tol
  guard (result == (expected == "1"))
  return result

def main : IO Unit := do
  let input ← IO.getStdin
  let mut n := 0
  let mut passed := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    n := n + 1
    let some yes := check line | throw (IO.userError s!"invalid input or decision mismatch at {n}")
    if yes then passed := passed + 1
  unless 0 < passed && passed < n do
    throw (IO.userError "expected examples on both sides of the guard")
  IO.println s!"Lean checked {n} patches over rationals, {passed} accepted"
