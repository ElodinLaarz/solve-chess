import SolveChess.Reflect.CircuitResult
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
  | 0 => pure ⟨.mate, 0, [], start⟩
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
    let node ← parseTree paths line (i + 1) 5
    plans := plans.push (⟨a, tail, node.depth, node.hints, node.tree⟩ : Finish.Case)
    i := node.next
  if plans.isEmpty then throw (IO.userError "No plans")
  return plans.toList

private structure Request where
  e : Entry
  line : String
  move : Move

private def scanBook (stem : String) (prior : Defense) (cuts : Std.HashSet Nat) : IO Unit := do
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
    for a in fastLegalMoves e.position do
      count := count + 1
      let p := applyMove e.position a
      let k := Replay.code p
      if cuts.contains k then
        removed := removed + 1
        used := used.insert k
      else
        let j := Frozen.tick e.position e.bound a
        let req : Request := ⟨⟨{p with board := p.board.pack}, j⟩, ms, a⟩
        if let some i := byKey[k]? then
          let some old := requests[i]? | throw (IO.userError "Invalid row index")
          if j < old.e.bound then requests := requests.set! i req
        else
          byKey := byKey.insert k requests.size
          requests := requests.push req
  if rows.isEmpty then throw (IO.userError "No exits")
  let exits := Table.hashed rows
  let needed := Table.hashed (requests.map (·.e))
  unless Responses.check prior exits needed do throw (IO.userError "Uncovered fifth attack")
  IO.FS.withFile (stem ++ "-responses.tsv") .write fun out => do
    for r in requests do out.putStrLn s!"{r.e.bound}\t{r.line} {uci r.move}"
  IO.println s!"{stem} has {rows.size} pairs, {saved} covered, {count} attacks, {removed} refuted at {used.size} keys, {requests.size} replies needed"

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

def main (args : List String) : IO Unit := do
  let file :: args := args | throw (IO.userError "Expected a certificate file")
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
        play plans (line.trimAscii.toString.splitOn " ")
        output.flush
      return
    if let "--play" :: tokens := args then return ← play plans tokens
    let [first, second] := args |
      throw (IO.userError "Expected STEM MATERIAL-STEM, --library, --play or --batch")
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
    scanBook first prior keys
    scanBook second prior keys
  else throw (IO.userError "Invalid tactical certificate")
