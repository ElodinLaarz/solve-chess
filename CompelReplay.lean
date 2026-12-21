import SolveChess.Reflect.Compel
import SolveChess.Reflect.CheckIO

/-! Check a tree of replies and the witnesses attached to all its leaves. -/

open SolveChess SolveChess.OpeningCertificate SolveChess.Reflect.Split
open SolveChess.Reflect.Split.Develop

private def mirror : Nat → Compel.Plan → Compel.Plan
  | 0, _ => .fork []
  | _+1, .leaf path => .leaf (path.map Reflect.move)
  | n+1, .fork es => .fork (es.map fun (a,d,t) => (Reflect.move a,Reflect.move d,mirror n t))

def main (args : List String) : IO Unit := do
  let [file,input,n,b] := args |
    throw (IO.userError "Usage: compel START TREE PAIRS NONCHECKS")
  let (some turns, some budget) := (n.toNat?, b.toNat?) |
    throw (IO.userError "Invalid limits")
  let [row] := (← IO.FS.lines file).toList | throw (IO.userError "Expected one start")
  let [clock,path] := row.splitOn "\t" | throw (IO.userError "Expected clock and opening")
  let e ← CheckIO.pairedRequest clock path
  let a :: _ :: ms ← (path.splitOn " ").mapM CheckIO.readMove | throw (IO.userError "Short opening")
  unless Reuse.pair e a ms do throw (IO.userError "Repeated or invalid opening")
  let tree :: paths := (← IO.FS.lines input).toList | throw (IO.userError "Missing plan")
  let witnesses ← paths.toArray.mapM fun line => (line.splitOn " ").mapM CheckIO.readMove
  let leaf := fun (tag : String) => do
    guard (tag.startsWith "L")
    let i ← (tag.drop 1).toString.toNat?
    return Compel.Plan.leaf (← witnesses[i]?)
  let words := tree.splitOn " "
  let (t, []) ← CheckIO.parse Compel.Plan.fork leaf (turns+1) words |
    throw (IO.userError "Unused moves")
  unless Compel.check turns budget (endOf (directLine 4 a ms)) t do
    throw (IO.userError "Failed direct proof")
  unless Compel.check turns budget (endOf (splitLine 4 a ms)) (mirror (turns+1) t) do
    throw (IO.userError "Failed reflected proof")
  IO.println s!"Checked {words.length / 3} replies in both orders to exceed a budget of {budget} in {2*turns+1} plies"
