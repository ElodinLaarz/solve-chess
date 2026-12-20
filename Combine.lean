import SolveChess.Reflect.Alternatives
import SolveChess.Reflect.OpeningIO
import SolveChess.Reflect.CircuitResult

/-! Report the remaining obligations for one fixed book. Input and
    output rows keep the clock and original line from the opening. -/

open SolveChess SolveChess.Bounds SolveChess.Horizon SolveChess.OpeningIO
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.OpeningReplay

private def save (path : String) (rows : Array String) : IO Unit :=
  IO.FS.withFile path .write fun out => do
    for row in rows do out.putStrLn row

private def continuation (c : Color) (play : Strategy c) (moves : List Move)
    (tokens : List String) : IO Unit := do
  let mut s := endOf moves
  let mut log := (moves.map uci).toArray
  for token in tokens do
    if repetitionCount s >= 5 || s.halfMoveClock >= 150 then
      throw (IO.userError "Automatic draw already reached")
    let legal := fastLegalMoves s.position
    let m ← if s.position.sideToMove == c then do
        let .move d := play s | throw (IO.userError "Strategy chose a draw claim")
        unless legal.contains d && (token == "?" || uci d == token) do
          throw (IO.userError s!"Expected {uci d}, got {token}")
        pure d
      else do
        let some a := legal.find? (fun d => uci d == token) |
          throw (IO.userError s!"Illegal escape {token}")
        pure a
    log := log.push (uci m)
    s := stepState s m
  IO.println (String.intercalate " " log.toList)

private def playCase (full cycles : Bool) (tokens : List String) : IO Unit := do
  let path := tokens.takeWhile (· != "--")
  let "--" :: rest := tokens.drop path.length |
    throw (IO.userError "Use -- to mark the start of the continuation")
  if cycles then
    for x in Circuit.plans do
      if path == x.direct.map uci then
        return ← continuation .black (Circuit.play .white) x.direct rest
      if path == x.split.map uci then
        return ← continuation .white (Circuit.play .black) x.split rest
    for x in Circuit.plans do
      if path == x.direct.dropLast.map uci then
        return ← continuation .black (Finish.Guard.enter x.direct (Circuit.play .white))
          x.direct.dropLast rest
      if path == x.split.dropLast.map uci then
        return ← continuation .white (Finish.Guard.enter x.split (Circuit.play .black))
          x.split.dropLast rest
    throw (IO.userError "No checked circuit starts at this history")
  for x in (if full then allPlans else library) do
    if path == x.direct.map uci then
      return ← continuation .black (if full then jointBlack else asBlack) x.direct rest
    if path == x.split.map uci then
      return ← continuation .white (if full then jointWhite else asWhite) x.split rest
  throw (IO.userError "No verified counterattack starts at this history")

def main (args : List String) : IO Unit := do
  let cycles := args.head? == some "--circuits"
  let full := cycles || args.head? == some "--joint"
  let args := if full then args.drop 1 else args
  if cycles && args == ["--library"] then
    for x in Circuit.plans do
      IO.println s!"{x.depth}\t{String.intercalate " " (x.direct.map uci)}"
    return
  if args == ["--library"] then
    for x in (if full then allPlans else library) do
      IO.println s!"{x.depth}\t{String.intercalate " " (x.direct.map uci)}"
    return
  if args == ["--batch"] then
    let input ← IO.getStdin
    let output ← IO.getStdout
    repeat
      let line ← input.getLine
      if line.isEmpty then break
      playCase full cycles (line.trimAscii.toString.splitOn " ")
      output.flush
    return
  if let ["--options", count, file] := args then
    let some n := count.toNat? | throw (IO.userError "Expected a natural number")
    let (book, _) ← readDevelop file
    unless Alternatives.check book n do throw (IO.userError "Insufficient distinct replies")
    IO.println s!"Every attack can return to the table or has at least {n} distinct reply keys"
    return
  if let "--play" :: tokens := args then return ← playCase full cycles tokens
  let extra := args.head? == some "--quiet"
  let [file, wins, rest] := (if extra then args.drop 1 else args) |
    throw (IO.userError "Usage: lake exe combine [--joint|--quiet|--circuits] BOOK.tsv SOLVED.tsv REMAINING.tsv or --play OPENING -- MOVES")
  unless file != wins && file != rest && wins != rest do
    throw (IO.userError "Use three different paths")
  let (book, rows) ← readDevelop file
  let start := scan fastGuards book
  let merged := scan shared book
  let partialResult := scan (withAnswer shared) book
  let previous := scan (combined shared) book
  let withQuiet := if extra || full then scan augmented book else previous
  let withJoint := if full then scan joint book else withQuiet
  let protectedRows := if cycles then scan withCircuits book else withJoint
  let result := if cycles then scan (expanded book) book else protectedRows
  let keys := Std.HashSet.ofList (result.map fun e => Replay.code e.position)
  let mut seen : Std.HashSet Nat := {}
  let mut solved := #[]
  let mut pending := #[]
  for e in book.exits.entries, row in rows do
    let k := Replay.code e.position
    if seen.contains k then throw (IO.userError "Duplicate exit key")
    seen := seen.insert k
    if keys.contains k then
      pending := pending.push row
    else
      solved := solved.push row
  unless pending.size == result.length && seen.size == rows.size do
    throw (IO.userError "Invalid partition of opening obligations")
  IO.println s!"With the original guards, {start.length} pairs remain"
  IO.println s!"After merging the alternate counterattacks, {merged.length} pairs remain"
  IO.println s!"After adding the answer, {partialResult.length} pairs remain"
  IO.println s!"After checking the exit, {previous.length} pairs remain"
  if extra || full then IO.println s!"After allowing a non-check, {withQuiet.length} pairs remain"
  if full then IO.println s!"After merging the joint search, {withJoint.length} pairs remain"
  if cycles then
    IO.println s!"After adding the checking circuits, {protectedRows.length} pairs remain"
    IO.println s!"After checking the remaining rows individually, {result.length} pairs remain"
  save wins solved
  save rest pending
