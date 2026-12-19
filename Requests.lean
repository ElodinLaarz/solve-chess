import SolveChess.Horizon.Requests
import SolveChess.Horizon.Packing
import SolveChess.Reflect.Paired
import SolveChess.Reflect.Protected
import SolveChess.Reflect.FinishData
import SolveChess.Reflect.FinishZone
import SolveChess.Fifth.Return

/-! Check the clock requests exported by the opening searches in checks/.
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

private def readRow (clock line : String) (color : Option Color := none)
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

private def checkMinimum (home : Table) (index : Std.HashMap String Nat) (file : String)
    (size : Nat) : IO Unit := do
  let mut rows : Array Packing.Attack := #[]
  let mut labels : Std.HashMap UInt64 Nat := {}
  for line in ← IO.FS.lines file do
    let token :: rest := (line.splitOn " ").reverse | throw (IO.userError "Missing attack")
    let some i := index.get? (String.intercalate " " rest.reverse) |
      throw (IO.userError s!"No internal row for {line}")
    let some entry := home.entries[i]? | throw (IO.userError "Bad source index")
    let some a := (fastLegalMoves entry.position).find? (fun m => uci m == token) |
      throw (IO.userError s!"Illegal attack in {line}")
    let p := applyMove entry.position a
    for d in fastLegalMoves p do
      labels := labels.insert (keyHash (positionKey (applyMove p d))) rows.size
    rows := rows.push ⟨i, a⟩
  unless rows.size == size do
    throw (IO.userError s!"Found {rows.size} attacks for {size} exits")
  -- A collision or shared reply can only make this check fail.
  let label := fun k => labels.getD (keyHash k) rows.size
  unless Packing.check home label rows do
    throw (IO.userError "The attacks share a reply or can return to an internal row")
  IO.println s!"Verified a minimum of {size} exits for these internal rows"

private def checkReplies (file : String) (split : Option (Fin 8) := none)
    (packing : Option String := none) : IO Unit := do
  let mut index : Std.HashMap String Nat := {}
  let mut wh := #[]
  let mut we := #[]
  let mut bh := #[]
  let mut be := #[]
  for row in ← IO.FS.lines file do
    let [side, kind, clock, line] := row.splitOn "\t" | throw (IO.userError s!"Bad row {row}")
    let entry ← readRow clock line (pair := if kind == "exit" then split else none)
    match side, kind with
    | "White", "home" =>
      if packing.isSome then index := index.insert line wh.size
      wh := wh.push entry
    | "White", "exit" => we := we.push entry
    | "Black", "home" => bh := bh.push entry
    | "Black", "exit" => be := be.push entry
    | _, _ => throw (IO.userError s!"Unknown side or kind in {row}")
  if let some f := split then
    unless bh.isEmpty && be.isEmpty do
      throw (IO.userError "Split tables should contain only White attacks")
    let home := Table.hashed wh
    unless Reflect.Split.roots f home do
      throw (IO.userError "Missing opening after the double push or clock too high")
    unless Replies.check .white home (Table.hashed we) do
      throw (IO.userError "Missing reply or bad internal row against White")
    IO.println s!"Checked the split opening with {wh.size} internal positions and {we.size} paired exits"
    if let some path := packing then checkMinimum home index path we.size
    return
  for (c, rows, leaves) in [(Color.white, wh, we), (.black, bh, be)] do
    let side := if c = .white then "White" else "Black"
    let home := Table.hashed rows
    let exits := Table.hashed leaves
    unless Replies.starts c home do
      throw (IO.userError s!"Missing starting position against {side}")
    unless Replies.check c home exits do
      throw (IO.userError s!"Missing reply or bad internal row against {side}")
    IO.println s!"Against {side}, checked {rows.size} internal positions with {leaves.size} exits"

open SolveChess.Reflect.Split.Develop in
private def playLine (book : Book) (attacker : Color) (line : List String) : IO Unit := do
  let mut s := initialState
  let mut played := #[]
  for token in line do
    if s.history.length ≥ endLength book 4 attacker then
      throw (IO.userError "The eight-turn defense has ended")
    let moves := fastLegalMoves s.position
    let m ← if s.position.sideToMove == attacker then do
        let some m := moves.find? (fun m => uci m == token) |
          throw (IO.userError s!"Illegal attack {token} after {String.intercalate " " played.toList}")
        pure m
      else do
        let .move m := play book 4 attacker s |
          throw (IO.userError "No defensive move in this position")
        unless moves.contains m do throw (IO.userError "Illegal defensive move")
        unless token == "?" || token == uci m do
          throw (IO.userError s!"Defense chose {uci m}, received {token}")
        pure m
    played := played.push (uci m)
    s := stepState s m
  IO.println (String.intercalate " " played.toList)

open SolveChess.Square SolveChess.Reflect.Split.Develop in
private def checkDevelop (file : String) (args : List String) : IO Unit := do
  let mut home := #[]
  let mut exits := #[]
  let mut turn := #[]
  let mut guards := #[]
  for row in ← IO.FS.lines file do
    let ["White", kind, clock, line] := row.splitOn "\t" | throw (IO.userError "Bad row {row}")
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
  match args with
  | [] => pure ()
  | ["--remaining"] =>
    unless Finish.cases.all Finish.Case.check do
      throw (IO.userError "Invalid e-file counterattack")
    let ps := Finish.collect Finish.cases
    let rest := Finish.remaining ps book.exits
    IO.println s!"Counterattacks cover {exits.size - rest.length} pairs, {rest.length} remaining"
  | "--play" :: "black" :: line => playLine book .white line
  | "--play" :: "white" :: line => playLine book .black line
  | _ => throw (IO.userError "Expected --remaining or --play white|black followed by UCI moves and ? for replies")

open SolveChess.Reflect.Split.Develop in
private def protect (file : String) (attacker : Color) (tokens : List String) : IO Unit := do
  let mut rows := #[]
  for row in ← IO.FS.lines file do
    let ["White", kind, clock, line] := row.splitOn "\t" |
      throw (IO.userError s!"Bad row {row}")
    if kind == "guard" then
      let e ← readRow clock line
      rows := rows.push { e with bound := 0 }
  let g := Table.hashed rows
  unless Protected.check g do
    throw (IO.userError "The protected table has an uncovered attack")
  let mut s := initialState
  let mut active := false
  let mut played := #[]
  for token in tokens do
    if token == "--" then
      if active then throw (IO.userError "Repeated start of defense")
      unless Protected.accepts g attacker s.position do
        throw (IO.userError "No protected continuation at this position")
      active := true
      continue
    let moves := fastLegalMoves s.position
    let m ← if !active || s.position.sideToMove == attacker then do
        let some m := moves.find? (fun m => uci m == token) |
          throw (IO.userError s!"Illegal move {token}")
        pure m
      else do
        let .move m := Protected.play g attacker s |
          throw (IO.userError "The defense claims a draw")
        unless moves.contains m do throw (IO.userError "Illegal protected reply")
        unless token == "?" || token == uci m do
          throw (IO.userError s!"Defense chose {uci m}, received {token}")
        pure m
    played := played.push (uci m)
    s := stepState s m
  unless active do throw (IO.userError "Mark the start of the defense with --")
  IO.println (String.intercalate " " played.toList)

def main (args : List String) : IO Unit := do
  match args with
  | [file] => checkDirect file
  | "--develop" :: file :: rest => checkDevelop file rest
  | "--protect" :: file :: "black" :: line => protect file .white line
  | "--protect" :: file :: "white" :: line => protect file .black line
  | ["--replies", file] => checkReplies file
  | "--split" :: letter :: file :: rest =>
    let packing ← match rest with
      | [] => pure none
      | ["--minimum", path] => pure (some path)
      | _ => throw (IO.userError "Expected --minimum FILE after the split table")
    let i := ["a", "b", "c", "d", "e", "f", "g", "h"].idxOf letter
    if h : i < 8 then checkReplies file (some ⟨i, h⟩) packing
    else throw (IO.userError "Expected a file letter from a to h")
  | _ => throw (IO.userError "Usage: lake exe requests [--develop | --replies | --split LETTER] FILE.tsv [--minimum FILE] or --protect FILE.tsv white|black PREFIX -- MOVES")
