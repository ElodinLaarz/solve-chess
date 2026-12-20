import SolveChess.Reflect.CheckIO

/-! Replay a combined family of candidate opening replies.
    Only the checked list of fifth attacks requires further answers. -/
open SolveChess SolveChess.Bounds SolveChess.Horizon SolveChess.OpeningIO
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.OpeningReplay

private def playLine (path : String) : IO GameState := do
  let mut s := initialState
  for word in path.splitOn " " do
    let m ← CheckIO.readMove word
    unless okMove s.position m do throw (IO.userError s!"Illegal move {word} in {path}")
    s := stepState s m
  return s

private def loadGuards (stem : String) : IO Table := do
  let mut rows : Array Entry := #[]
  for path in ← IO.FS.lines (stem ++ "-guard.txt") do
    let s ← playLine path
    unless s.position.sideToMove == .white do throw (IO.userError "Expected a guard after a reply")
    rows := rows.push ⟨s.position, 0⟩
  return Table.hashed rows

/-- Input paths end just after a defensive move. Include both ends
    of each such move. The tree must also cover every legal attack. -/
private def batch (prior : Defense) (file : String) : IO (Defense × Std.HashSet Nat) := do
  let mut tree := Replay.Tree.leaf
  let mut solved : Std.HashSet Nat := {}
  for line in ← IO.FS.lines file do
    let words := line.splitOn " "
    unless words.length ≥ 10 && words.length % 2 == 0 do throw (IO.userError "Bad batch path")
    let p ← playLine (String.intercalate " " words.dropLast)
    let m ← CheckIO.readMove words.getLast!
    unless okMove p.position m do throw (IO.userError s!"Illegal reply at {line}")
    let k := Replay.code p.position
    let q := applyMove p.position m
    tree := (tree.insert k 0).insert (Replay.code q) 0
    -- At a repetition the line exporter omits the edge back to a
    -- previous node. Recreate every attack, even at a cycle boundary.
    for a in fastLegalMoves q do
      tree := tree.insert (Replay.code (applyMove q a)) 0
    if words.length == 10 then solved := solved.insert k
  if ok : passes prior tree = true then
    IO.println s!"Checked {tree.size} batch keys including {solved.size} fifth attacks"
    return (OpeningReplay.extend prior tree ok, solved)
  else throw (IO.userError "Open defense in batch")

private def loadOpen (stem : String) (prior : Defense) (solved returns : Std.HashSet Nat) :
    IO (Table × Array String) := do
  let mut kept := #[]
  let mut rows := #[]
  let mut parents : Std.HashMap String (GameState × GameState) := {}
  let mut seen : Std.HashSet Nat := {}
  for line in ← IO.FS.lines (stem ++ "-open.tsv") do
    let [clock,path] := line.splitOn "\t" | throw (IO.userError "Invalid request")
    let some n := clock.toNat? | throw (IO.userError "Invalid clock")
    let tokens := path.splitOn " "
    unless tokens.length == 9 do throw (IO.userError s!"Expected nine plies at {path}")
    let ms := String.intercalate " " (tokens.take 8)
    unless parents.contains ms do
      let a :: jumpMove :: tail ← (tokens.take 8).mapM CheckIO.readMove |
        throw (IO.userError "Missing opening moves")
      unless jumpMove == jump 4 do throw (IO.userError "Expected the double pawn push")
      let s := endOf (directLine 4 a tail)
      let t := endOf (splitLine 4 a tail)
      unless pairOK 4 ⟨s.position,s.halfMoveClock⟩ a tail do
        throw (IO.userError s!"Unpaired opening at {ms}")
      parents := parents.insert ms (s,t)
    let some (s,t) := parents[ms]? | throw (IO.userError "Missing history")
    let m ← CheckIO.readMove tokens.getLast!
    unless okMove s.position m do throw (IO.userError s!"Illegal attack at {path}")
    let q := applyMove s.position m
    let e : Entry := ⟨{q with board := q.board.pack}, n⟩
    unless Responses.nextPair s t m e do throw (IO.userError s!"Unpaired attack at {path}")
    let k := Replay.code e.position
    if seen.contains k then throw (IO.userError "Duplicate attack key")
    seen := seen.insert k
    if solved.contains k then
      unless prior.bound e.position ≤ n do throw (IO.userError "Clock not covered by batch")
    else if !returns.contains k then
      rows := rows.push e
      kept := kept.push line
  unless (solved.toList ++ returns.toList).all seen.contains do
    throw (IO.userError "Removed key missing from the original requests")
  IO.println s!"Paired {rows.size} requests from {parents.size} opening histories"
  return (Table.hashed rows, kept)

private def verify (stem : String) (initial : Defense) (guards : Table) (extra : Bool) : IO Unit := do
  let mut home := #[]
  let mut exits := 0
  for line in ← IO.FS.lines (stem ++ "-graph.tsv") do
    let [kind,clock,ms] := line.splitOn "\t" | throw (IO.userError "Invalid local row")
    let n := (ms.splitOn " ").length
    unless (kind == "home" && (n == 2 || n == 4 || n == 6)) || (kind == "exit" && n == 8) do
      throw (IO.userError s!"Wrong stage at {line}")
    let row ← readRow clock ms (pair := if kind == "exit" then some 4 else none)
    if kind == "exit" then exits := exits + 1
    home := home.push row
  IO.println s!"Loaded {home.size} local rows including {exits} fourth replies"
  let (prior, solved) ← if extra then batch initial (stem ++ "-batch.txt") else pure (initial, {})
  let mut returns : Std.HashSet Nat := {}
  if extra then
    for line in ← IO.FS.lines (stem ++ "-links.tsv") do
      let ["White", kind, clock, path] := line.splitOn "\t" | throw (IO.userError "Bad link")
      let e ← readRow clock path
      let n := (path.splitOn " ").length
      if kind == "helper" && n == 10 then home := home.push e
      else if kind == "return" && n == 9 then returns := returns.insert (Replay.code e.position)
      else throw (IO.userError s!"Bad link at {path}")
    IO.println s!"Checking {returns.size} return keys"
  let (required, kept) ← loadOpen stem prior solved returns
  let mut replies : Std.HashMap Nat Entry := {}
  for e in home do
    for a in fastLegalMoves e.position do
      let p := applyMove e.position a
      let n := Frozen.tick e.position e.bound a
      if Replies.listed required p n then continue
      let k := Replay.code p
      if let some old := replies[k]? then
        if old.bound ≤ n then continue
      replies := replies.insert k ⟨{p with board := p.board.pack}, n⟩
  let all := home ++ guards.entries ++ replies.values.toArray
  let graph := Table.hashed all
  unless (Std.HashSet.ofList (all.toList.map fun e => Replay.code e.position)).size == all.size do
    throw (IO.userError "Duplicate local row")
  unless roots 4 graph do throw (IO.userError "Missing opening move")
  unless Responses.check prior graph required do throw (IO.userError "Incomplete graph")
  if extra then
    let out ← IO.FS.Handle.mk (stem ++ "-left.tsv") .write
    for line in kept do out.putStrLn line
  IO.println s!"Checked all roots and {replies.size} local replies with {required.entries.size} remaining requests"

def main (args : List String) : IO Unit := do
  if let ["--book", file] := args then
    discard <| readDevelop file
    return
  let extra := args.head? == some "--extend"
  let [file, stem] := (if extra then args.drop 1 else args) |
    throw (IO.userError "Usage: family [--extend] CHECK_RUNS STEM | --book BOOK")
  let g ← loadGuards stem
  if pass : Protected.check g = true then
    IO.println s!"Checked {g.entries.size} independent guards"
    let d : Defense := ⟨Protected.limit g, Replies.respects _ _ (fun _ _ _ => rfl),
      Protected.valid pass⟩
    let plans ← CheckIO.readPlans file
    if ok : plans.all Circuit.Plan.check = true then
      let prior := merge (merge d Circuit.defense) (Circuit.library ok)
      let full : Defense := ⟨base prior.bound, base_key prior.respects,
        upperOK_min (Counter.valid .black [] 0) prior.valid⟩
      verify stem full g extra
    else throw (IO.userError "Invalid checking defense")
  else throw (IO.userError "Uncovered guard")
