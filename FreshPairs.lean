import SolveChess.Reflect.CheckIO
import SolveChess.Reflect.Twice

/-! Replay both histories of every provider, checking for repeated keys. -/

open SolveChess SolveChess.Bounds SolveChess.Reflect.Split
open SolveChess.OpeningCertificate SolveChess.Reflect.Split.Develop

def main (args : List String) : IO Unit := do
  let intercept := args.head? == some "--intercept"
  let twice := args.head? == some "--twice"
  let three := args.head? == some "--three"
  let [file] := (if intercept || twice || three then args.drop 1 else args) |
    throw (IO.userError "Usage: freshPairs [--intercept|--twice|--three] REQUESTS")
  let mut n := 0
  for row in ← IO.FS.lines file do
    let [clock, path] := row.splitOn "\t" | throw (IO.userError "Expected clock and moves")
    let some k := clock.toNat? | throw (IO.userError "Invalid clock")
    let a :: d :: ms ← (path.splitOn " ").mapM CheckIO.readMove |
      throw (IO.userError "Missing opening")
    let e : Entry := ⟨(endOf (directLine 4 a ms)).position,k⟩
    unless d == jump 4 && Reuse.pair e a ms do throw (IO.userError s!"Not a fresh pair at {row}")
    if intercept then
      unless e.position.sideToMove == .black && Intercept.prevent e.position do
        throw (IO.userError s!"No reply prevents promotion at {row}")
    if twice && !Intercept.twice e.position then
      throw (IO.userError s!"No two-turn promotion defense at {row}")
    if three && !Intercept.three e.position then
      throw (IO.userError s!"No three-turn promotion defense at {row}")
    n := n + 1
  if n == 0 then throw (IO.userError "No pairs")
  IO.println s!"Checked {n} pairs with no repeated key in either history"
  if intercept then IO.println s!"Can prevent the next promotion at all {n} pairs"
  if twice then IO.println s!"Can prevent promotion for two turns at all {n} pairs"
  if three then IO.println s!"Can prevent promotion for three turns at all {n} pairs"
