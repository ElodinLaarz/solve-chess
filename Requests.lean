import SolveChess.Horizon.Requests
import SolveChess.Fifth.Return

/-! Check the clock requests exported by checks/direct.py.
    This run checks coverage only. Solving the requested positions
    and replaying coverage in the kernel are separate obligations. -/

open SolveChess SolveChess.Bounds SolveChess.Horizon

private def squareName (s : Square) : String :=
  String.singleton (Char.ofNat (97 + s.file.val)) ++ toString (s.rank.val + 1)

private def uci (m : Move) : String :=
  squareName m.fromSq ++ squareName m.toSq ++ match m.promotion with
    | none => ""
    | some .queen => "q"
    | some .rook => "r"
    | some .bishop => "b"
    | some .knight => "n"

private def readRow (color : Color) (clock line : String) : IO Entry := do
  let moves := line.splitOn " "
  unless moves.length = Fifth.depth color do
    throw (IO.userError s!"Wrong number of plies in {line}")
  let mut s := initialState
  for token in moves do
    let some move := (fastLegalMoves s.position).find? (fun m => uci m == token) |
      throw (IO.userError s!"Illegal move {token} in {line}")
    s := stepState s move
  unless clock.toNat? == some s.halfMoveClock do
    throw (IO.userError s!"Wrong clock after {line}")
  return ⟨{ s.position with board := s.position.board.pack }, s.halfMoveClock⟩

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Usage: lake exe requests FILE.tsv")
  let mut white := #[]
  let mut black := #[]
  for row in ← IO.FS.lines file do
    match row.splitOn "\t" with
    | ["White", clock, line] => white := white.push (← readRow .white clock line)
    | ["Black", clock, line] => black := black.push (← readRow .black clock line)
    | _ => throw (IO.userError s!"Bad row {row}")
  if white.isEmpty && black.isEmpty then throw (IO.userError "Empty request table")
  for (c, entries) in [(Color.white, white), (.black, black)] do
    if entries.isEmpty then continue
    let side := if c = .white then "White" else "Black"
    let table := Table.hashed entries
    unless covers c (Fifth.book c) table (Fifth.depth c) initialState do
      throw (IO.userError s!"Missing key or clock too high against {side}")
    IO.println s!"Covered all retained paths against {side} with {entries.size} requests"
