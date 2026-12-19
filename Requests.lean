import SolveChess.Horizon.Requests
import SolveChess.Horizon.Replies
import SolveChess.Fifth.Return

/-! Check the clock requests exported by checks/direct.py or checks/replies.py.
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

private def readRow (clock line : String) (color : Option Color := none) : IO Entry := do
  let moves := if line.isEmpty then [] else line.splitOn " "
  if let some c := color then
    unless moves.length = Fifth.depth c do
      throw (IO.userError s!"Wrong number of plies in {line}")
  let mut s := initialState
  for token in moves do
    let some move := (fastLegalMoves s.position).find? (fun m => uci m == token) |
      throw (IO.userError s!"Illegal move {token} in {line}")
    s := stepState s move
  unless clock.toNat? == some s.halfMoveClock do
    throw (IO.userError s!"Wrong clock after {line}")
  return ⟨{ s.position with board := s.position.board.pack }, s.halfMoveClock⟩

private def checkDirect (file : String) : IO Unit := do
  let mut white := #[]
  let mut black := #[]
  for row in ← IO.FS.lines file do
    match row.splitOn "\t" with
    | ["White", clock, line] => white := white.push (← readRow clock line (some .white))
    | ["Black", clock, line] => black := black.push (← readRow clock line (some .black))
    | _ => throw (IO.userError s!"Bad row {row}")
  if white.isEmpty && black.isEmpty then throw (IO.userError "Empty request table")
  for (c, entries) in [(Color.white, white), (.black, black)] do
    if entries.isEmpty then continue
    let side := if c = .white then "White" else "Black"
    let table := Table.hashed entries
    unless covers c (Fifth.book c) table (Fifth.depth c) initialState do
      throw (IO.userError s!"Missing key or clock too high against {side}")
    IO.println s!"Covered all retained paths against {side} with {entries.size} requests"

private def checkReplies (file : String) : IO Unit := do
  let mut wh := #[]
  let mut we := #[]
  let mut bh := #[]
  let mut be := #[]
  for row in ← IO.FS.lines file do
    let [side, kind, clock, line] := row.splitOn "\t" | throw (IO.userError s!"Bad row {row}")
    let entry ← readRow clock line
    match side, kind with
    | "White", "home" => wh := wh.push entry
    | "White", "exit" => we := we.push entry
    | "Black", "home" => bh := bh.push entry
    | "Black", "exit" => be := be.push entry
    | _, _ => throw (IO.userError s!"Unknown side or kind in {row}")
  for (c, rows, leaves) in [(Color.white, wh, we), (.black, bh, be)] do
    let side := if c = .white then "White" else "Black"
    let home := Table.hashed rows
    let exits := Table.hashed leaves
    unless Replies.starts c home do
      throw (IO.userError s!"Missing starting position against {side}")
    unless Replies.check c home exits do
      throw (IO.userError s!"Missing reply or bad internal row against {side}")
    IO.println s!"Against {side}, checked {rows.size} internal positions with {leaves.size} exits"

def main (args : List String) : IO Unit := do
  match args with
  | [file] => checkDirect file
  | ["--replies", file] => checkReplies file
  | _ => throw (IO.userError "Usage: lake exe requests [--replies] FILE.tsv")
