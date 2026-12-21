import SolveChess.CagePair
import SolveChess.Reflect.MoveIO

/-! Replay direct histories and reconstruct the other move order.
    Count a board once even if clocks and castling rights differ. -/

open SolveChess SolveChess.Square SolveChess.Cage
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop

private def finish : List Move :=
  [⟨h4,g3,none⟩, ⟨d2,d3,none⟩, ⟨g3,f2,none⟩]

private def inspectLine (g : Plan) (line : String) : IO (Option Nat) := do
  let first :: second :: tail ← (line.splitOn " ").mapM CheckIO.readMove |
    throw (IO.userError "Short opening")
  unless second == jump 4 do throw (IO.userError "Wrong second move")
  let xs := directLine 4 first tail
  let ys := splitLine 4 first tail
  let s := endOf xs
  if !g.inside s.position.board then return none
  unless (Square.all.filter fun u => (s.position.board u).isSome).length == 32 do
    throw (IO.userError "Expected full material")
  unless paired g xs ys finish do throw (IO.userError s!"Invalid pair {line}")
  return some (Replay.boardCode s.position.board)

private def batch (g : Plan) (lines : Array String) (lo hi : Nat) : IO (Array Nat) := do
  let mut keys := #[]
  for i in [lo:hi] do
    if let some k ← inspectLine g lines[i]! then keys := keys.push k
  return keys

private def scanPart (plans : List Plan) (rows : Array String) (lo hi : Nat) :
    IO (Nat × Array String) := do
  let mut hits := #[]
  let mut whiteTurns := 0
  for i in [lo:hi] do
    let line := rows[i]!
    let [clock, path] := line.splitOn "\t" | throw (IO.userError "Expected clock and moves")
    let moves ← (path.splitOn " ").mapM CheckIO.readMove
    let s := endOf moves
    unless clock.toNat? == some s.halfMoveClock do
      throw (IO.userError s!"Wrong clock at {path}")
    if s.position.sideToMove == .white then whiteTurns := whiteTurns + 1
    if plans.any fun g => g.cover s.position then hits := hits.push line
  return (whiteTurns, hits)

/-- Measure intersection with the already replayed request list. Test all
    stages of both plans, including boards with fewer than 32 pieces.
    On White's turn a single plan must cover every legal continuation.
    This diagnostic does not remove rows or certify the input histories. -/
private def scan (input : String) : IO Unit := do
  let plans := [false, true].map fun branch => (Cage.Queen.plan branch).cached
  let rows ← IO.FS.lines input
  let mut tasks := #[]
  for i in [:4] do
    let lo := rows.size * i / 4
    let hi := rows.size * (i+1) / 4
    tasks := tasks.push (← IO.asTask (scanPart plans rows lo hi))
  let mut count := 0
  let mut whiteTurns := 0
  for task in tasks do
    let (nWhite, hits) ← IO.ofExcept task.get
    count := count + hits.size
    whiteTurns := whiteTurns + nWhite
    for line in hits do IO.println line
  IO.println s!"Checked {rows.size - whiteTurns} Black turns and {whiteTurns} White turns"
  IO.println s!"Matched {count} of {rows.size} requests"

def main (args : List String) : IO Unit := do
  if let ["--scan", input] := args then return ← scan input
  let [input, output, jobs] := args |
    throw (IO.userError "Usage: cage INPUT OUTPUT JOBS | cage --scan REQUESTS")
  let some n := jobs.toNat? | throw (IO.userError "Expected worker count")
  unless n > 0 && n ≤ 64 do throw (IO.userError "Expected 1 to 64 workers")
  let lines ← IO.FS.lines input
  let g := Cage.Queen.plan false |>.cached
  let out ← IO.FS.Handle.mk output .write
  let mut boards : Std.HashSet Nat := {}
  let mut hits := 0
  let mut atRow := 0
  while atRow < lines.size do
    let mut tasks := #[]
    for _ in [:n] do
      let limit := min lines.size (atRow+1000)
      tasks := tasks.push (← IO.asTask (batch g lines atRow limit))
      atRow := limit
    for t in tasks do
      let keys ← IO.ofExcept t.get
      hits := hits + keys.size
      for k in keys do
        unless boards.contains k do
          out.putStrLn (toString k)
          boards := boards.insert k
    IO.println s!"Read {atRow} of {lines.size} rows, {hits} matches, {boards.size} boards"
    (← IO.getStdout).flush
  if boards.isEmpty then throw (IO.userError "No matches")
  out.flush
  IO.println s!"Verified {boards.size} distinct boards in both openings"
