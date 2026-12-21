import SolveChess.Reflect.CheckIO
import SolveChess.Reflect.ContinuationIO
import SolveChess.Reflect.Responses

/-! Check the exported counterattacks, then group the unanswered attacks
    by repetition key at their earliest required clock. -/

open SolveChess SolveChess.Bounds SolveChess.Horizon SolveChess.OpeningIO
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.OpeningReplay

private def parseLine (line : String) : IO (List Move) := do
  let mut p := initialPosition
  let mut ms := []
  for token in line.splitOn " " do
    let some m := (fastLegalMoves p).find? (fun m => uci m == token) |
      throw (IO.userError s!"Illegal move {token} in {line}")
    p := applyMove p m
    ms := m :: ms
  return ms.reverse

private structure Branch where
  tree : Finish.Tree
  depth : Nat
  hints : List Move
  next : Nat

private def parseTree (paths : Array (List Move)) (line : List Move) (start : Nat) :
    Nat → IO Branch
  | 0 => throw (IO.userError "Tree exceeded its input length")
  | n+1 => do
    let mut i := start
    let mut edges := #[]
    let mut hints := []
    let mut depth := 0
    while h : i < paths.size do
      let child := paths[i]
      if !line.isPrefixOf child then break
      let [a,d] := child.drop line.length | throw (IO.userError "Expected an escape and a reply")
      let node ← parseTree paths child (i + 1) n
      edges := edges.push (a,d,node.tree)
      depth := max depth (node.depth + 1)
      hints := d :: (node.hints ++ hints)
      i := node.next
    return ⟨if edges.isEmpty then .mate else .fork edges.toList, depth, hints.eraseDups, i⟩

private def readPlans (file : String) : IO (List Finish.Case) := do
  let paths ← (← IO.FS.lines file).mapM parseLine
  let mut plans := #[]
  let mut i := 0
  while h : i < paths.size do
    let line := paths[i]
    let a :: jumpMove :: tail := line | throw (IO.userError "Short line")
    unless jumpMove == jump 4 && tail.length == 8 do throw (IO.userError "Invalid fifth reply")
    -- Every recursive call consumes at least one further path.
    let node ← parseTree paths line (i + 1) (paths.size - i)
    plans := plans.push (⟨a, tail, node.depth, node.hints, node.tree⟩ : Finish.Case)
    i := node.next
  if plans.isEmpty then throw (IO.userError "No plans")
  return plans.toList

private structure Request where
  e : Entry
  line : String
  move : Move

/-- Check a separate set of continuations at clock zero, without
    consulting the opening or any of its outstanding requests. -/
private def independent (file : String) : IO (Defense × Std.HashSet Nat) := do
  let mut rows : Std.HashMap Nat Entry := {}
  let mut starts := #[]
  for ms in ← IO.FS.lines file do
    let path ← parseLine ms
    let p := (endOf path).position
    unless path.length ≥ 10 && p.sideToMove == .white do throw (IO.userError "Bad tactic")
    if path.length == 10 then
      let start := endOf path.dropLast
      let pre ← readRow (toString start.halfMoveClock)
        (String.intercalate " " (path.dropLast.map uci)) (pair := some 4)
      starts := starts.push pre
    rows := rows.insert (Replay.code p) ⟨{p with board := p.board.pack}, 0⟩
  let g := Table.hashed rows.values.toArray
  if pass : Protected.check g = true then
    let library : Defense := ⟨Protected.limit g, Replies.respects _ _ (fun _ _ _ => rfl),
      Protected.valid pass⟩
    let mut keys : Std.HashSet Nat := {}
    for x in starts do
      let k := Replay.code x.position
      unless !keys.contains k && library.bound x.position == 0 do
        throw (IO.userError "Duplicate or unsupported defense")
      keys := keys.insert k
    if keys.isEmpty then throw (IO.userError "Empty defense")
    IO.println s!"{keys.size} unconditional defenses from {g.entries.size} all-clock rows"
    return (library, keys)
  else throw (IO.userError "Open continuation")

/-- Recheck all the opening moves, using the same exits and request clocks.
    The file proposes which requests to drop. It cannot add assumptions. -/
private def verifyReturns (stem : String) (prior : Defense) (rows : Array Entry)
    (requests : Array Request) (extra : Std.HashSet Nat) : IO Unit := do
  let mut home := #[]
  let mut drop : Std.HashMap String Nat := {}
  let mut helpers := 0
  for line in ← IO.FS.lines (stem ++ "-links.tsv") do
    let ["White",kind,clock,ms] := line.splitOn "\t" | throw (IO.userError "Bad local row")
    if kind == "return" then
      let some n := clock.toNat? | throw (IO.userError "Bad return clock")
      if drop.contains ms then throw (IO.userError "Repeated return")
      drop := drop.insert ms n
    else
      let e ← readRow clock ms
      unless e.position.sideToMove == .white do throw (IO.userError "Expected White on move")
      match kind with
      | "guard" => home := home.push {e with bound := 0}
      | "local" => home := home.push e
      | "helper" =>
        helpers := helpers + 1
        home := home.push e
      | _ => throw (IO.userError "Invalid local row")
  let mut left := #[]
  let mut closed := 0
  let mut overlap := 0
  let mut replies : Std.HashMap Nat Entry := {}
  for r in requests do
    let ms := s!"{r.line} {uci r.move}"
    let key := Replay.code r.e.position
    let known := extra.contains key
    if known then closed := closed + 1
    if let some n := drop[ms]? then
      unless n == r.e.bound do throw (IO.userError s!"Changed request clock at {ms}")
      if known then overlap := overlap + 1
      else replies := replies.insert key r.e
      drop := drop.erase ms
    else if !known then left := left.push r
  unless drop.isEmpty do throw (IO.userError "Return outside the request list")
  let needed := Table.hashed (left.map (·.e))
  -- A Black turn can be reached at an earlier clock from a different row.
  for e in home do
    if prior.bound e.position ≤ e.bound then continue
    for a in fastLegalMoves e.position do
      let p := applyMove e.position a
      let n := Frozen.tick e.position e.bound a
      if Replies.listed needed p n then continue
      let k := Replay.code p
      if let some old := replies[k]? then
        if old.bound ≤ n then continue
      replies := replies.insert k ⟨{p with board := p.board.pack}, n⟩
  let all := home ++ rows ++ replies.values.toArray
  let graph := Table.hashed all
  unless (Std.HashSet.ofList (all.toList.map fun e => Replay.code e.position)).size == all.size do
    throw (IO.userError "Duplicate local key")
  unless roots 4 graph do throw (IO.userError "Missing opening move")
  let full : Defense := ⟨base prior.bound, base_key prior.respects,
    upperOK_min (Counter.valid .black [] 0) prior.valid⟩
  unless Responses.check full graph needed do throw (IO.userError "Incomplete return graph")
  -- scanBook already checked pairOK for each parent. Check both histories
  -- once more at the representative that attained the minimum clock.
  let mut prefixes : Std.HashMap String (GameState × GameState) := {}
  for r in left do
    unless prefixes.contains r.line do
      let a :: _ :: tail ← parseLine r.line | throw (IO.userError "Missing opening moves")
      prefixes := prefixes.insert r.line (endOf (directLine 4 a tail), endOf (splitLine 4 a tail))
    let some (direct, reflected) := prefixes[r.line]? | throw (IO.userError "Missing prefix")
    unless Responses.nextPair direct reflected r.move r.e do
      throw (IO.userError s!"Unpaired fifth attack at {r.line} {uci r.move}")
  IO.FS.withFile (stem ++ "-after-returns.tsv") .write fun out => do
    for r in left do out.putStrLn s!"{r.e.bound}\t{r.line} {uci r.move}"
  IO.println s!"{stem} checked {rows.size} pairs, {helpers} helpers and {replies.size} defender rows"
  IO.println s!"{stem} returns {requests.size - left.size - closed + overlap} requests, {closed} independent, {overlap} overlap, {left.size} left"

private def scanBook (stem : String) (prior : Defense) (cuts : Std.HashSet Nat)
    (escapes : CheckIO.Escapes := {}) (extra : Bool := false)
    (links : Option (Defense × Std.HashSet Nat) := none) : IO (Std.HashMap Nat Nat) := do
  let mut verified : Std.HashMap Nat Nat := {}
  let mut worst := 0
  let mut rows := #[]
  let mut byKey : Std.HashMap Nat Nat := {}
  let mut requests : Array Request := #[]
  let mut count := 0
  let mut removed := 0
  let mut used : Std.HashSet Nat := {}
  let mut saved := 0
  for line in (← IO.FS.lines (stem ++ "-revised.tsv")) ++ (← IO.FS.lines (stem ++ "-circuits.tsv")) do
    let ["White","exit",clock,ms] := line.splitOn "\t" | throw (IO.userError "Bad row")
    let e ← readRow clock ms (pair := some 4)
    rows := rows.push e
    if prior.bound e.position ≤ e.bound then
      saved := saved + 1
      continue
    let mut earliest := 1000
    for a in fastLegalMoves e.position do
      count := count + 1
      let p := applyMove e.position a
      let k := Replay.code p
      if cuts.contains k then
        removed := removed + 1
        used := used.insert k
      else
        let j := Frozen.tick e.position e.bound a
        if !escapes.isEmpty then
          let some (clock,n) := escapes[k]? | throw (IO.userError s!"Unclassified attack at {ms}")
          unless clock ≤ j do throw (IO.userError "Missed a lower clock")
          earliest := min earliest n
          verified := verified.insert k (min j (verified.getD k j))
        let req : Request := ⟨⟨{p with board := p.board.pack}, j⟩, ms, a⟩
        if let some i := byKey[k]? then
          let some old := requests[i]? | throw (IO.userError "Invalid row index")
          if j < old.e.bound then requests := requests.set! i req
        else
          byKey := byKey.insert k requests.size
          requests := requests.push req
    worst := max worst earliest
  if !escapes.isEmpty then
    unless worst ≤ 7 do throw (IO.userError "Missing short escape")
    IO.println s!"{stem} can break a run at every open pair by checking turn {worst}"
  if rows.isEmpty then throw (IO.userError "No exits")
  if let some (library, keys) := links then
    verifyReturns stem (merge prior library) rows requests keys
    return verified
  let exits := Table.hashed rows
  let needed := Table.hashed (requests.map (·.e))
  unless Responses.check prior exits needed do throw (IO.userError "Uncovered fifth attack")
  let suffix := if extra then "-after-threats.tsv" else if escapes.isEmpty then "-responses.tsv"
    else "-after-checks.tsv"
  IO.FS.withFile (stem ++ suffix) .write fun out => do
    for r in requests do out.putStrLn s!"{r.e.bound}\t{r.line} {uci r.move}"
  let label := if escapes.isEmpty && !extra then "refuted" else "covered"
  IO.println s!"{stem} has {rows.size} pairs, {saved} covered, {count} attacks, {removed} {label} at {used.size} keys, {requests.size} replies needed"
  return verified

private def play (plans : List Finish.Case) (args : List String) : IO Unit := do
  let line := args.takeWhile (· != "--")
  let "--" :: more := args.drop line.length |
    throw (IO.userError "Use -- before the first defensive move")
  for x in plans do
    if x.direct.dropLast.map uci == line then
      return ← continuation .black (Finish.Guard.enter x.direct (Finish.Ranked.black [x]))
        x.direct.dropLast more
    if x.split.dropLast.map uci == line then
      return ← continuation .white (Finish.Guard.enter x.split (Finish.Ranked.white [x]))
        x.split.dropLast more
  throw (IO.userError "No checked fifth attack at this history")

private def fixed (stem : String) (base : Defense) : IO Unit := do
  let (book, rows) ← readDevelop (stem ++ "-joint-book.tsv")
  let start := scan fastGuards book
  let previous := scan withCircuits book
  let left := scan base book
  let extended := left.foldl tryRow base
  let rest := scan extended book
  IO.println s!"{stem} fixed exits at guards, circuits, fifth replies, extension"
  IO.println s!"{start.length} {previous.length} {left.length} {rest.length}"
  for e in book.exits.entries, row in rows do
    if extended.bound e.position ≤ e.bound && withCircuits.bound e.position > e.bound then
      IO.println s!"New full-game defense at {row}"

private inductive Audit where
  | escape (file : String)
  | threat (file : String) (checkBook : Bool) (file? : Option String)

private def classify (file first second : String) (data : Audit) (prior : Defense)
    (old : Std.HashSet Nat) : IO Unit := do
  let plans ← CheckIO.readPlans file
  if pass : plans.all Circuit.Plan.check = true then
    let library := Circuit.library pass
    let full := merge prior library
    let mut cuts := old
    let mut known := 0
    for x in plans do
      let p := (endOf x.direct.dropLast).position
      let key := Replay.code p
      unless !cuts.contains key && library.bound p == 0 do
        throw (IO.userError "Duplicate or unsupported checking plan")
      if prior.bound p == 0 then known := known + 1
      cuts := cuts.insert key
    IO.println s!"{plans.length} checking plans, {known} already covered"
    if let .threat threats checkBook file? := data then
      let more ← readPlans threats
      if checked : more.all Finish.Case.check = true then
        let extra := indexed _ (Finish.closed checked)
        for x in more do
          let p := (endOf x.direct.dropLast).position
          let k := Replay.code p
          unless !cuts.contains k && extra.bound p == 0 do
            throw (IO.userError "Repeated or unsupported threat")
          cuts := cuts.insert k
        IO.println s!"{more.length} additional mating replies"
        let links ← file?.mapM independent
        for stem in [first, second] do
          if checkBook then fixed stem (merge full extra)
          else discard <| scanBook stem (merge full extra) cuts (extra := true) (links := links)
        return
      else throw (IO.userError "Invalid threat")
    let .escape trees := data | throw (IO.userError "Missing escapes")
    let escapes ← CheckIO.readEscapes trees
    if escapes.isEmpty then throw (IO.userError "Missing escape certificates")
    let a ← scanBook first full cuts escapes
    let b ← scanBook second full cuts escapes
    for (key,k,n) in escapes do
      unless !cuts.contains key && min (a.getD key 150) (b.getD key 150) == k && k < 150 && n > 0 do
        throw (IO.userError "Extra escape tree or incorrect minimum clock")
    IO.println s!"{escapes.size} distinct requests still open across both books"
  else throw (IO.userError "Invalid checking certificate")

def main (args : List String) : IO Unit := do
  let file :: args := args | throw (IO.userError "Expected a certificate file")
  if args == ["--hold"] then
    discard <| independent file
    return
  if let "--run" :: tokens := args then
    let plans ← CheckIO.readPlans file
    if pass : plans.all Circuit.Plan.check = true then
      let path := tokens.takeWhile (· != "--")
      let "--" :: more := tokens.drop path.length | throw (IO.userError "Missing --")
      for x in plans do
        if x.direct.dropLast.map uci == path then
          return ← continuation .black (Finish.Guard.enter x.direct (Circuit.player pass .white))
            x.direct.dropLast more
        if x.split.dropLast.map uci == path then
          return ← continuation .white (Finish.Guard.enter x.split (Circuit.player pass .black))
            x.split.dropLast more
      throw (IO.userError "Missing checking plan")
    else throw (IO.userError "Invalid checking plan")
  let plans ← readPlans file
  if valid : plans.all Finish.Case.check = true then
    if args == ["--library"] then
      for x in plans do
        IO.println s!"{x.depth + 1}\t{String.intercalate " " (x.direct.dropLast.map uci)}"
      return
    if args == ["--batch"] then
      let input ← IO.getStdin
      let output ← IO.getStdout
      repeat
        let line ← input.getLine
        if line.isEmpty then break
        if line.trimAscii.isEmpty then continue
        play plans (line.trimAscii.toString.splitOn " ")
        output.flush
      return
    if let "--play" :: tokens := args then return ← play plans tokens
    let fresh := indexed _ (Finish.closed valid)
    let prior := merge withCircuits fresh
    let mut keys : Std.HashSet Nat := {}
    let mut known : Std.HashSet Nat := {}
    for x in plans do
      let p := (endOf x.direct.dropLast).position
      let k := Replay.code p
      keys := keys.insert k
      if withCircuits.bound p == 0 then known := known.insert k
    IO.println s!"{plans.length} checked plans, {keys.size} attack keys, {known.size} already covered"
    if let ["--classify",circuits,trees,first,second] := args then
      return ← classify circuits first second (.escape trees) prior keys
    if let ["--threats",circuits,threats,first,second] := args then
      return ← classify circuits first second (.threat threats false none) prior keys
    if let ["--returns",circuits,threats,holds,first,second] := args then
      return ← classify circuits first second (.threat threats false (some holds)) prior keys
    if let ["--fixed",circuits,threats,first,second] := args then
      return ← classify circuits first second (.threat threats true none) prior keys
    let [first, second] := args |
      throw (IO.userError "Expected STEM MATERIAL-STEM, --classify, --threats, --returns, --hold, --fixed, --library, --play or --batch")
    discard <| scanBook first prior keys
    discard <| scanBook second prior keys
  else throw (IO.userError "Invalid tactical certificate")
