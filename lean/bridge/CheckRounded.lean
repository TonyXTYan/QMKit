import QMKitChecks.FluidResponseRound

/-!
Test adapter for finite binary64 numbers. Choose the nearest multiple of
the local spacing, comparing squared midpoints for square roots. This is
an independent simulation for comparison with Python, outside the proof.
-/

open QMKitChecks FluidCurvature FluidResponse FluidResponseRound

private def nearest (root : Bool) (x : ℚ) : Option ℚ := do
  if root && x < 0 then none else
  if x = 0 then return 0
  let a := |x|
  let guess : ℤ := (a.num.natAbs.log2 : ℤ) - a.den.log2
  let exponent := if a < (2 : ℚ) ^ guess then guess - 1 else guess
  let binade := if root then exponent / 2 else exponent
  let step := (2 : ℚ) ^ max (-1074 : ℤ) (binade - 52)
  let z := a / (if root then step * step else step)
  let n := z.num.natAbs / z.den
  let k := if root then n.sqrt else n
  let mid : ℚ := k + 1/2
  let threshold := if root then mid * mid else mid
  let up := z > threshold || (z == threshold && k % 2 == 1)
  let result := step * (if up then (k : ℚ) + 1 else k)
  guard (result < (2 : ℚ) ^ (1024 : ℕ))
  return if x < 0 then -result else result

private def binary : Machine ℚ := ⟨nearest false, nearest true⟩

private def number (s : String) : Option ℚ := do
  let [n,d] := s.splitOn "/" | none
  let denom ← d.toNat?
  guard (denom ≠ 0)
  return (← n.toInt?) / (denom : ℚ)

private def check (line : String) : Option String := do
  let flag :: inputs := line.trimAscii.toString.splitOn " " | none
  if flag == "missing" then
    guard (auditInput binary none == .uncertain)
    return "uncertain"
  let xx::xy::yy::e::s::b::tol::vx::vy::rx::ry::tail ← inputs.mapM number | none
  let h : Hessian ℚ := ⟨xx,xy,yy⟩
  unless tail.isEmpty do
    let [hx,hy,η,offset,u,v,w,p,q,r,i,j,k,x,y,z] := tail | none
    let patch : Fin 3 → Fin 3 → ℚ := ![![p,q,r], ![i,j,k], ![x,y,z]]
    let exactH ← estimate 3 3 hx hy fun l => some (patch l.1 l.2)
    let base := FluidCore.allowance hx hy η offset ⟨u,v,w⟩
    guard (required exactH h base ≤ e)
  let a := evaluate binary h e s b
  if a.ready then
    let raw := e ≥ 0 && tol ≥ 0 && xx > e && a.margin.val > 0 &&
      a.rx.val ≤ tol && a.ry.val ≤ tol
    guard (raw == (flag == "accepted"))
  if flag == "accepted" && a.ready then
    guard (a.vx.val == vx && a.vy.val == vy && a.rx.val == rx && a.ry.val == ry)
  match assess binary h e s b tol with
  | .accept =>
    guard (accept h e b tol && flag == "accepted" && a.ready)
    return "accept"
  | .reject =>
    guard (!accept h e b tol)
    return "reject"
  | .uncertain =>
    if flag == "accepted" && !accept h e b tol then return "uncertain raw-only"
    if flag != "accepted" && accept h e b tol then return "uncertain exact-only"
    return "uncertain"

def main : IO Unit := do
  let input ← IO.getStdin
  let mut n := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    n := n + 1
    let some verdict := check line | throw (IO.userError s!"bad input or replay mismatch at {n}")
    IO.println verdict
