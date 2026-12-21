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

private def loadOpen (file : String) (prior : Defense) (solved returns : Std.HashSet Nat) :
    IO (Table × Array String) := do
  let mut kept := #[]
  let mut rows := #[]
  let mut parents : Std.HashMap String (GameState × GameState) := {}
  let mut seen : Std.HashSet Nat := {}
  for line in ← IO.FS.lines file do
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

private def child (e : Entry) (m : Move) : IO Entry := do
  unless okMove e.position m do throw (IO.userError s!"Illegal move {uci m}")
  let p := applyMove e.position m
  return ⟨{p with board := p.board.pack}, Frozen.tick e.position e.bound m⟩

-- A source can also occur as a reply to an earlier source. Whichever
-- one we read first, retain the most demanding clock for each key.
private def keepEarliest (rows : Std.HashMap Nat Entry) (e : Entry) : Std.HashMap Nat Entry :=
  let k := Replay.code e.position
  match rows[k]? with
  | some prev => if prev.bound ≤ e.bound then rows else rows.insert k e
  | none => rows.insert k e

/-- Check returns and borrowed answers without enumerating every attack
    from the independent table. Each borrowed key has an explicit witness. -/
private def relay (src : Table) (paths : Array String) (links output : String) : IO Unit := do
  let mut skip : Std.HashSet Nat := {}
  let mut localRows : Std.HashMap Nat Entry := {}
  let mut borrowed := #[]
  for line in ← IO.FS.lines links do
    let tag :: number :: rest := line.splitOn " " | throw (IO.userError "Invalid link")
    let some i := number.toNat? | throw (IO.userError "Invalid row index")
    let some e := src.entries[i]? | throw (IO.userError "Missing source row")
    if tag == "via" then
      let [token] := rest | throw (IO.userError "Missing attack")
      let a ← CheckIO.readMove token
      borrowed := borrowed.push (i,a,← child e a)
      continue
    if skip.contains i then throw (IO.userError "Repeated omission")
    skip := skip.insert i
    if tag == "borrow" && rest.isEmpty then continue
    localRows := keepEarliest localRows e
    if tag == "local" && rest.isEmpty then continue
    let [token] := rest | throw (IO.userError "Missing reply")
    unless tag == "reply" && e.position.sideToMove == .black do throw (IO.userError "Wrong turn")
    let q ← child e (← CheckIO.readMove token)
    localRows := keepEarliest localRows q
  let mut retained := #[]
  let mut lines := #[]
  let mut indices : Std.HashMap Nat Nat := {}
  for h : i in [:src.entries.size] do
    if skip.contains i then continue
    let e := src.entries[i]
    indices := indices.insert i retained.size
    retained := retained.push e
    lines := lines.push s!"{e.bound}\t{paths[i]!}"
  let dst := Table.hashed retained
  let mut witnesses : Std.HashMap Nat (Nat × Move) := {}
  let mut extra := #[]
  for (i,a,e) in borrowed do
    let some j := indices[i]? | throw (IO.userError "Borrowed from an omitted row")
    let k := Replay.code e.position
    if witnesses.contains k then throw (IO.userError "Repeated witness")
    witnesses := witnesses.insert k (j,a)
    extra := extra.push e
  let grants := Table.hashed (retained ++ extra)
  -- Some attacks on the helpers call for another local defender turn.
  -- All such rows still need actual replies, verified by Responses.check.
  for e in localRows.values do
    if e.position.sideToMove != .white then continue
    for a in fastLegalMoves e.position do
      let q ← child e a
      if Replies.listed grants q.position q.bound then continue
      localRows := keepEarliest localRows q
  let prior : Defense := ⟨Counter.bound .black [] 0, Counter.respects _ _ _, Counter.valid _ _ _⟩
  let rows := Table.hashed localRows.values.toArray
  unless Responses.relay prior src rows grants dst (fun p => witnesses[Replay.code p]?) do
    throw (IO.userError "Uncovered return or invalid witness")
  IO.FS.withFile output .write fun out => do
    for line in lines do out.putStrLn line
    out.flush
  IO.println s!"Checked {rows.entries.size} local rows and {extra.size} borrowed keys, {retained.size} remaining"

/-- Move selected requests one ply forward, leaving the others at
    the defender's turn. For each new key pair the earliest actual
    history. A later visit need not be fresh to use the same bound. -/
private def foldReplies (file plan output : String) (rest : List String) : IO Unit := do
  let (before, lines) ← loadOpen file guards {} {}
  let choices ← IO.FS.lines plan
  unless choices.size == before.entries.size && !choices.isEmpty do
    throw (IO.userError "Expected one choice per request")
  let mut moves : Std.HashMap Nat Move := {}
  let mut keys : Std.HashMap Nat Nat := {}
  let mut table : Array Entry := #[]
  let mut paths : Array String := #[]
  let mut counts : Array Nat := #[]
  for i in [:choices.size] do
    let some e := before.entries[i]? | throw (IO.userError "Missing source")
    let [_,path] := lines[i]!.splitOn "\t" | throw (IO.userError "Invalid source")
    if choices[i]! == "-" then
      table := table.push e
      paths := paths.push path
      counts := counts.push 0
      continue
    let m ← CheckIO.readMove choices[i]!
    let row ← child e m
    moves := moves.insert (Replay.code e.position) m
    let k := Replay.code row.position
    let played := path ++ " " ++ uci m
    if let some j := keys[k]? then
      counts := counts.set! j (counts[j]! + 1)
      let some old := table[j]? | throw (IO.userError "Missing destination")
      if row.bound < old.bound then
        table := table.set! j row
        paths := paths.set! j played
    else
      keys := keys.insert k table.size
      table := table.push row
      paths := paths.push played
      counts := counts.push 1
  for h : i in [:table.size] do
    if counts[i]! == 0 then continue
    if counts[i]! == 1 then throw (IO.userError "Unshared destination")
    let e := table[i]
    let row ← readRow (toString e.bound) paths[i]! (pair := some 4)
    unless Replay.code row.position == Replay.code e.position do
      throw (IO.userError "Wrong destination")
  let after := Table.hashed table
  unless Responses.redirect before after (fun p => moves[Replay.code p]?) do
    throw (IO.userError "Missing reply or insufficient clock")
  IO.FS.withFile output .write fun out => do
    for h : i in [:table.size] do
      out.putStrLn s!"{table[i].bound}\t{paths[i]!}"
    out.flush
  IO.println s!"Checked {moves.size} replies to {keys.size} keys, {table.size} requests remain"

  match rest with
  | [] => pure ()
  | [links,final] => relay after paths links final
  | _ => throw (IO.userError "Expected links and final list together")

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
  let (required, kept) ← loadOpen (stem ++ "-open.tsv") prior solved returns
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
    IO.FS.withFile (stem ++ "-left.tsv") .write fun out => do
      for line in kept do out.putStrLn line
      out.flush
  IO.println s!"Checked all roots and {replies.size} local replies with {required.entries.size} remaining requests"

def main (args : List String) : IO Unit := do
  if let "--fold" :: file :: plan :: output :: rest := args then
    foldReplies file plan output rest
    return
  if let ["--book", file] := args then
    discard <| readDevelop file
    return
  let extra := args.head? == some "--extend"
  let [file, stem] := (if extra then args.drop 1 else args) |
    throw (IO.userError "Usage: family [--extend] CHECK_RUNS STEM | --book BOOK | --fold REQUESTS PLAN OUT [LINKS FINAL]")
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
