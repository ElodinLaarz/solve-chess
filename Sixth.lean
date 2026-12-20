import SolveChess.Reflect.CheckIO
import SolveChess.Reflect.Sixth

/-! Replay all sixth attacks. The search supplies only moves to test.
    Lean constructs the tables, clocks, and final list of obligations. -/

open SolveChess SolveChess.Bounds SolveChess.Horizon SolveChess.OpeningIO
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop

private def compact (p : Position) (n : Nat) : Entry :=
  ⟨{p with board := p.board.pack}, n⟩

private def child (p : Entry) (m : Move) : Entry :=
  compact (applyMove p.position m) (Frozen.tick p.position p.bound m)

private def readSource (file : String) : IO (Array Entry × Array String) := do
  let mut entries := #[]
  let mut paths := #[]
  let mut seen : Std.HashSet Nat := {}
  for line in ← IO.FS.lines file do
    let [clock,path] := line.splitOn "\t" | throw (IO.userError "Expected clock and path")
    let words := path.splitOn " "
    unless words.length == 9 || words.length == 10 do throw (IO.userError "Wrong depth")
    let first :: jumpMove :: tail ← words.mapM CheckIO.readMove | throw (IO.userError "Short line")
    let direct := directLine 4 first tail
    let other := splitLine 4 first tail
    let s := endOf direct
    let t := endOf other
    unless jumpMove == jump 4 && Queen.legalFast initialState direct &&
        Queen.legalFast initialState other && clock.toNat? == some s.halfMoveClock &&
        t.halfMoveClock == s.halfMoveClock &&
        sameKey (positionKey (Reflect.pos t.position)) (positionKey s.position) do
      throw (IO.userError s!"Unpaired request at {line}")
    let k := Replay.code s.position
    if seen.contains k then throw (IO.userError "Duplicate request")
    seen := seen.insert k
    entries := entries.push (compact s.position s.halfMoveClock)
    paths := paths.push path
  if entries.isEmpty then throw (IO.userError "Empty input")
  return (entries,paths)

private structure Plan where
  deadline : Nat
  root : Entry
  path : String

private structure Batch where
  wins : Std.HashMap Nat Plan := {}
  scores : Std.HashMap Nat Entry := {}
  back : Std.HashMap Nat Entry := {}

private def propose (src : Array Entry) (paths : Array String) (file : String) : IO Batch := do
  let destinations := Table.hashed (src.filter (fun e => e.position.sideToMove == .white))
  let mut wins : Std.HashMap Nat Plan := {}
  let mut scores : Std.HashMap Nat Entry := {}
  let mut back : Std.HashMap Nat Entry := {}
  for line in ← IO.FS.lines file do
    let kind :: index :: attack :: rest := line.splitOn " " | throw (IO.userError "Bad plan")
    let some i := index.toNat? | throw (IO.userError "Expected row number")
    let some parent := src[i]? | throw (IO.userError "Missing row")
    let a ← CheckIO.readMove attack
    unless parent.position.sideToMove == .white && okMove parent.position a do
      throw (IO.userError s!"Illegal sixth attack at {line}")
    let root := child parent a
    let key := Replay.code root.position
    if back.contains key then throw (IO.userError "Duplicate return")
    if kind == "back" then
      let [word] := rest | throw (IO.userError "Expected a reply")
      let m ← CheckIO.readMove word
      unless okMove root.position m && !wins.contains key do throw (IO.userError "Invalid return")
      let q := child root m
      unless Replies.listed destinations q.position q.bound do throw (IO.userError "Unknown return target")
      back := back.insert key root
      continue
    let depth :: steps := rest | throw (IO.userError "Missing deadline")
    let some n := depth.toNat? | throw (IO.userError "Bad deadline")
    unless kind == "win" && steps.length ≤ n && n % 2 == 1 && root.bound + n < 100 do
      throw (IO.userError s!"Invalid deadline at {line}")
    let path := paths[i]! ++ " " ++ attack
    if let some prev := wins[key]? then
      unless prev.deadline == n && prev.path == path do throw (IO.userError "Inconsistent win")
    else
      discard <| readRow (toString root.bound) path (pair := some 4)
      wins := wins.insert key ⟨n,root,path⟩
    let mut p := root.position
    let mut v := 100 - n
    for token in steps do
      let k := Replay.code p
      if scores[k]?.all (·.bound < v) then scores := scores.insert k (compact p v)
      let m ← CheckIO.readMove token
      unless okMove p m do throw (IO.userError s!"Illegal line at {line}")
      p := applyMove p m
      v := v + 1
    unless Replay.mateB .black p do throw (IO.userError "Expected final mate")
    scores := scores.insert (Replay.code p) (compact p 100)
  return ⟨wins,scores,back⟩

private structure Frontier where
  rows : Array Entry
  paths : Array String
  index : Std.HashMap Nat Nat

private def add (f : Frontier) (e : Entry) (path : String) : Frontier := Id.run do
  let ⟨rows,paths,index⟩ := f
  let k := Replay.code e.position
  if let some j := index[k]? then
    if let some old := rows[j]? then
      if old.bound ≤ e.bound then return ⟨rows,paths,index⟩
    return ⟨rows.set! j e, paths.set! j path, index⟩
  let idx := index.insert k rows.size
  return ⟨rows.push e,paths.push path,idx⟩

def main (args : List String) : IO Unit := do
  let [input, plan, output] := args | throw (IO.userError "Usage: sixth INPUT PLAN OUTPUT")
  let (entries,paths) ← readSource input
  IO.println s!"Paired {entries.size} opening requests"
  (← IO.getStdout).flush
  let batch ← propose entries paths plan
  let t := Table.hashed batch.scores.values.toArray
  let prior ← if pass : Sixth.check t = true then pure (Sixth.defense t pass) else
    throw (IO.userError "Invalid rank table")
  for (_,w) in batch.wins do
    unless 100 - w.deadline ≤ t.lower w.root.position do throw (IO.userError "Insufficient rank")
  IO.println s!"Checked {batch.wins.size} wins in both histories at {t.entries.size} ranked keys"
  (← IO.getStdout).flush
  let home := entries.filter (fun e => e.position.sideToMove == .white)
  let mut attacks := 0
  let mut result : Frontier := ⟨#[],#[],{}⟩
  let mut used : Std.HashSet Nat := {}
  for h : i in [:entries.size] do
    if i % 25000 == 0 then
      IO.println s!"Processed {i} of {entries.size} source rows, {result.rows.size} pending"
      (← IO.getStdout).flush
    let e := entries[i]
    if e.position.sideToMove == .black then
      result := add result e paths[i]!
      continue
    for a in fastLegalMoves e.position do
      attacks := attacks + 1
      let p := child e a
      let k := Replay.code p.position
      if batch.wins.contains k || batch.back.contains k then
        used := used.insert k
      else
        result := add result p (paths[i]! ++ " " ++ uci a)
  unless used.size == batch.wins.size + batch.back.size do throw (IO.userError "Missing sixth attack")
  IO.println s!"Expanded {home.size} White turns to {attacks} attacks"
  (← IO.getStdout).flush
  let locals := Table.hashed (home ++ batch.back.values.toArray)
  let dst := Table.hashed result.rows
  unless Sixth.covers (Table.hashed entries) locals dst do throw (IO.userError "Missing source")
  unless Responses.check prior locals dst do throw (IO.userError "Missing answer or wrong clock")
  IO.FS.withFile output .write fun out => do
    for h : i in [:result.rows.size] do
      out.putStrLn s!"{result.rows[i].bound}\t{result.paths[i]!}"
    out.flush
  IO.println s!"Checked {batch.back.size} returns, {result.rows.size} Black turns remain"
