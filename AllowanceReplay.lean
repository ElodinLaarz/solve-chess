import SolveChess.Reflect.AllowanceLoop
import SolveChess.Reflect.CheckIO

/-! Replay large defensive trees with the same test used in the kernel. -/

open SolveChess SolveChess.Reflect.Split.Develop

def main (args : List String) : IO Unit := do
  let loop := args.head? == some "--loop"
  let args := if loop then args.drop 1 else args
  let [file,input,n,b] := args |
    throw (IO.userError "Usage: allowance [--loop] START TREE TURNS NONCHECKS")
  let (some turns, some budget) := (n.toNat?, b.toNat?) |
    throw (IO.userError "Invalid limits")
  let [row] := (← IO.FS.lines file).toList | throw (IO.userError "Expected one start")
  let [clock,path] := row.splitOn "\t" | throw (IO.userError "Expected clock and opening")
  let entry ← CheckIO.pairedRequest clock path
  let words := (← IO.FS.readFile input).trimAscii.toString.splitOn " "
  if loop then
    let tip := fun word => if word == "back" then some Allowance.Loop.back else none
    let (t, []) ← CheckIO.parse Allowance.Loop.fork tip (turns+1) words |
      throw (IO.userError "Unused moves")
    unless Allowance.test (turns+1) [] budget entry.position t do
      throw (IO.userError "Invalid return or incomplete defense")
    IO.println s!"Checked {words.length / 3} replies without a deadline at budget {budget}"
    return
  let (t, []) ← CheckIO.parse Block.Tree.fork (fun _ => none) (turns+1) words |
    throw (IO.userError "Unused moves")
  unless Allowance.verify turns budget entry.position t do
    throw (IO.userError "Unanswered attack or illegal reply")
  IO.println s!"Checked {words.length / 3} replies through {turns} turns with {budget} non-checks"
