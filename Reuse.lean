import SolveChess.Reflect.CheckIO
import SolveChess.Reflect.Reuse
import SolveChess.Reflect.ReplayParts

/-! Verify a sparse reduction of an existing sixth-attack list.
    Unreferenced lines pass through byte for byte apart from line endings.
    Every provider is retained and every removed row is replayed.
    In opening mode, start from all first moves and output only the
    providers used by the new book. This need not defend omitted rows. -/

open SolveChess SolveChess.Bounds SolveChess.Horizon SolveChess.OpeningIO
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop

private abbrev Index := Std.HashMap Nat Entry

private def add (t : Index) (e : Entry) : Index :=
  let k := Replay.code e.position
  if t[k]?.any (·.bound ≤ e.bound) then t else t.insert k e

private def next (e : Entry) (m : Move) : Entry :=
  let p := applyMove e.position m
  ⟨{p with board := p.board.pack}, Frozen.tick e.position e.bound m⟩

private def play (e : Entry) (word : String) : IO Entry := do
  let m ← CheckIO.readMove word
  unless okMove e.position m do throw (IO.userError s!"Illegal move {word}")
  return next e m

private def blank : OpeningReplay.Defense :=
  ⟨fun _ => 150, fun _ _ _ => rfl, fun _ => .inl (Nat.le_refl _)⟩

def main (args : List String) : IO Unit := do
  let opening := args.head? == some "--opening"
  let [input, plan, output] := (if opening then args.drop 1 else args) |
    throw (IO.userError "Usage: reuse [--opening] INPUT PLAN OUTPUT")
  let source ← IO.FS.lines input
  let mut seen : Std.HashSet Nat := {}
  let mut removed : Std.HashSet Nat := {}
  let mut changed := #[]
  let mut kept := #[]
  let mut grants : Index := {}
  let mut holds : Index := {}
  let mut replies : Array (Entry × Entry) := #[]
  let mut linked := false
  let mut first : Std.HashSet String := {}
  let mut root : Option Entry := none
  let mut branch : Option Entry := none
  let mut independent := 0
  let mut transfers := 0
  for line in ← IO.FS.lines plan do
    let kind :: index :: tail := line.splitOn " " | throw (IO.userError "Expected hint")
    if opening then
      if kind == "root" then
        unless tail.isEmpty && !first.contains index do throw (IO.userError "Bad first move")
        let q ← CheckIO.pairedRequest "0" (index ++ " e7e5")
        first := first.insert index
        replies := replies.push (q,q)
        continue
      unless kind == "keep" || kind == "link" do throw (IO.userError "Invalid opening step")
    if kind == "link" then
      -- Refer to an earlier reply by index. The parent carries its actual
      -- clock, including any reset on the way to this transposition.
      let some i := index.toNat? | throw (IO.userError "Bad parent index")
      let some (_,q) := replies[i]? | throw (IO.userError "Missing parent reply")
      let a :: d :: [] := tail | throw (IO.userError "Expected two moves")
      let p ← play q a
      replies := replies.push (p,← play p d)
      linked := true
      branch := none
      root := none
      continue
    if kind == "via" then
      let some q := branch | throw (IO.userError "Missing reply")
      let mut e := q
      for word in index :: tail do
        let child ← play e word
        if e.position.sideToMove == .black then replies := replies.push (e,child)
        e := child
      unless e.position.sideToMove == .white do throw (IO.userError "Unpaired continuation")
      continue
    branch := none
    if kind == "line" then
      let some r := root | throw (IO.userError "Missing hold")
      let mut e := r
      for word in index :: tail do
        e := { (← play e word) with bound := 0 }
        holds := add holds e
      continue
    root := none
    let some i := index.toNat? | throw (IO.userError "Expected row number")
    let some row := source[i]? | throw (IO.userError "Missing row")
    let [clock,path] := row.splitOn "\t" | throw (IO.userError "Expected clock and path")
    if seen.contains i then throw (IO.userError s!"Duplicate row {i}")
    seen := seen.insert i
    let e ← CheckIO.pairedRequest clock path
    unless e.position.sideToMove == .black do throw (IO.userError "Expected Black turn")
    match kind, tail with
    | "keep", [] =>
      kept := kept.push e
      grants := add grants e
      continue
    | "hold", witness =>
      let a :: _ :: ms ← (path.splitOn " ").mapM CheckIO.readMove |
        throw (IO.userError "Missing opening")
      let ws ← witness.mapM CheckIO.readMove
      unless Replay.Part.live (directLine 4 a ms) ws &&
          Replay.Part.live (splitLine 4 a ms) (ws.map Reflect.move) do
        throw (IO.userError "Missing path to mate")
      let r := {e with bound := 0}
      root := some r
      holds := add holds r
      independent := independent + 1
    | "grant", [] =>
      grants := add grants e
      transfers := transfers + 1
    | "reply", [word] =>
      let q ← play e word
      branch := some q
      replies := replies.push (e,q)
    | _, _ => throw (IO.userError s!"Invalid hint {line}")
    removed := removed.insert i
    changed := changed.push e
  if opening then
    unless first.size == (fastLegalMoves initialPosition).length do
      throw (IO.userError "Missing first move")
    IO.println s!"Paired {first.size} first moves and {kept.size} retained requests"
  else
    if changed.isEmpty then throw (IO.userError "Empty reduction")
    IO.println s!"Paired {changed.size} removed and {kept.size} retained requests"
  (← IO.getStdout).flush
  let closed := Table.hashed holds.values.toArray
  unless Responses.check blank closed (Table.ofList []) do throw (IO.userError "Incomplete defense")
  IO.println s!"Checked {independent} independent defenses across {closed.entries.size} keys"
  let mut locals := holds
  for (p,q) in replies do locals := add (add locals p) q
  let rows := Table.hashed locals.values.toArray
  let dst := Table.hashed kept
  let mut attacks := 0
  -- At a shared key the earliest clock covers every later arrival.
  let destinations := if linked then rows.entries.filter (fun q => q.position.sideToMove == .white)
    else replies.map Prod.snd
  if linked then
    IO.println s!"Collected {destinations.size} distinct attack positions across {rows.entries.size} local keys"
    (← IO.getStdout).flush
  for q in destinations do
    for a in fastLegalMoves q.position do
      attacks := attacks + 1
      let p := next q a
      unless Replies.listed rows p.position p.bound do grants := add grants p
  let external := Table.hashed grants.values.toArray
  let mut ep := 0
  for e in external.entries do
    unless Reuse.castling dst e.position e.bound do
      unless Reuse.hit dst e do throw (IO.userError "Missing independent answer")
      ep := ep + 1
  IO.println s!"Checked {transfers} direct transfers, {ep} distinct grants need en passant simulation"
  if opening then
    unless roots 4 rows do throw (IO.userError "Missing opening position")
  else
    unless Sixth.covers (Table.hashed changed) rows external do throw (IO.userError "Missing source")
  unless Responses.check blank rows external do throw (IO.userError "Incomplete return")
  IO.FS.withFile output .write fun out => do
    for h : i in [:source.size] do
      if (if opening then seen.contains i else !removed.contains i) then out.putStrLn source[i]
    out.flush
  IO.println s!"Checked {replies.size} replies against {attacks} attacks"
  let remaining := if opening then kept.size else source.size - removed.size
  IO.println s!"Remaining requests {remaining}"
