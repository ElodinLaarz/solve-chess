import SolveChess.Reflect.Paired
import SolveChess.Reflect.Protected
import SolveChess.Fifth.Return

/-! # Read and check an opening book

Keep the original exit rows in table order so that verified
continuations can be reported with their clocks and histories.
-/

namespace SolveChess.OpeningIO

open SolveChess Bounds Horizon

private def squareName (s : Square) : String :=
  String.singleton (Char.ofNat (97 + s.file.val)) ++ toString (s.rank.val + 1)

def uci (m : Move) : String :=
  squareName m.fromSq ++ squareName m.toSq ++ match m.promotion with
    | none => ""
    | some .queen => "q"
    | some .rook => "r"
    | some .bishop => "b"
    | some .knight => "n"

def readRow (clock line : String) (color : Option Color := none)
    (pair : Option (Fin 8) := none) : IO Entry := do
  let moves := if line.isEmpty then [] else line.splitOn " "
  if let some c := color then
    unless moves.length = Fifth.depth c do
      throw (IO.userError s!"Wrong number of plies in {line}")
  let mut s := initialState
  let mut played := []
  for token in moves do
    let some move := (fastLegalMoves s.position).find? (fun m => uci m == token) |
      throw (IO.userError s!"Illegal move {token} in {line}")
    s := stepState s move
    if pair.isSome then played := move :: played
  unless clock.toNat? == some s.halfMoveClock do
    throw (IO.userError s!"Wrong clock after {line}")
  let entry : Entry := ⟨{ s.position with board := s.position.board.pack }, s.halfMoveClock⟩
  if let some f := pair then
    let m :: d :: tail := played.reverse | throw (IO.userError s!"Missing opening in {line}")
    unless d == Reflect.Split.jump f && Reflect.Split.pairOK f entry m tail do
      throw (IO.userError s!"Failed to pair exit after {line}")
  return entry

open SolveChess.Square SolveChess.Reflect.Split.Develop in
def readDevelop (file : String) : IO (Reflect.Split.Develop.Book × Array String) := do
  let mut rows := #[]
  let mut home := #[]
  let mut exits := #[]
  let mut turn := #[]
  let mut guards := #[]
  for row in ← IO.FS.lines file do
    let ["White", kind, clock, line] := row.splitOn "\t" | throw (IO.userError s!"Bad row {row}")
    let n := (line.splitOn " ").length
    let entry ← readRow clock line (pair := if kind == "exit" then some 4 else none)
    match kind with
    | "home" =>
      unless n == 2 || n == 4 || n == 6 do throw (IO.userError s!"Wrong turn after {line}")
      home := home.push entry
      turn := turn.push { entry with bound := n / 2 - 1 }
    | "guard" =>
      let allClocks := { entry with bound := 0 }
      guards := guards.push allClocks
      home := home.push allClocks
      turn := turn.push allClocks
    | "exit" =>
      unless n == 8 do throw (IO.userError s!"Early exit after {line}")
      exits := exits.push entry
      rows := rows.push row
    | _ => throw (IO.userError s!"Unknown row {kind}")
  if !guards.isEmpty then
    let table := Table.hashed guards
    unless Protected.check table do
      throw (IO.userError "Counterattack escapes the all-clock table")
    IO.println s!"Checked {guards.size} positions at clock zero with no exits"
  let book : Reflect.Split.Develop.Book := {
    file := 4, home := Table.hashed home, exits := Table.hashed exits,
    turn := Table.hashed turn, rounds := 3,
    hints := [(⟨d8,h4,none⟩, e1), (⟨c6,d4,none⟩, c2)] }
  unless Reflect.Split.Develop.check book do
    throw (IO.userError "Uncovered move, early exit or bad clock in the e-file book")
  IO.println s!"Checked {home.size} internal positions and {exits.size} paired exits after four replies"
  return (book, rows)

end SolveChess.OpeningIO
