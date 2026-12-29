import QMKitChecks.FluidAllocation

/-!
Each line starts with a window count, followed by three signed integer
scores per window in order of cost (two, three, four pictures).
With no further field, return update and slot counts followed by all
optimal scores in order of total cost. With a final budget, return
the best score and a choice of cost in each window, or `none`. With
`target t`, return the first budget reaching t (or `none`) and the
number of additional comparisons needed to find it.

An optional word `orders` before the count requests five scores per
window for gaps 22, 211, 121, 112 and 1111. In this mode a witness
reports the gaps rather than just the cost.
-/

open QMKitChecks.FluidAllocation

private def triple (a b c : Int) : Window Int :=
  fun i => if i == 0 then a else if i == 1 then b else c

private def triples : List Int → Option (List (Window Int))
  | [] => some []
  | a :: b :: c :: rest => do
    let ws ← triples rest
    return triple a b c :: ws
  | _ => none

private def menus : List Int → Option (List (Menu Int))
  | [] => some []
  | a :: b :: c :: d :: e :: rest => do
    let tail ← menus rest
    return ⟨a, triple b c d, e⟩ :: tail
  | _ => none

private def gaps (m : Menu Int) (i : Fin 3) : String :=
  String.join ((block i m.preferred).map toString)

private def checkLine (line : String) : Option String := do
  let tokens := line.splitOn " "
  let full := tokens.head? == some "orders"
  let n :: data := if full then tokens.drop 1 else tokens | none
  let n ← n.toNat?
  let m := (if full then 5 else 3) * n
  let target := data[m]? == some "target"
  guard (if target then data.length == m+2 else data.length == m || data.length == m+1)
  let scores ← (data.take m).mapM String.toInt?
  let ms ← if full then menus scores else some []
  let ws ← if full then some (compress ms) else triples scores
  if target then
    let raw ← data[m+1]?
    let (b, tests) := leastBudget ws (← raw.toInt?)
    return (b.map toString).getD "none" ++ " " ++ toString tests
  else if let some raw := data[m]? then
    let b ← raw.toNat?
    match choose ws b with
    | none => return "none"
    | some (value, p) =>
      if full then
        let times := order_times ms p
        guard (times.length == b && times.getLastD 0 == 4*n)
        guard ((List.range (n+1)).all (fun i => (0 :: times).contains (4*i)))
      let plan := if full then List.zipWith gaps ms p else p.map (fun i => toString (2+i.val))
      return String.intercalate " " (toString value :: plan)
  else
    let q := table ws
    guard (q.comparisons == 2*n*(n-1))
    return String.intercalate " " (toString q.updates :: toString q.slots ::
      q.cells.map (fun cell => toString cell.1))

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some result := checkLine line.trimAscii.toString | throw (IO.userError "bad allocation")
    IO.println result
