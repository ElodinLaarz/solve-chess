import SolveChess.Reflect.CheckIO
import SolveChess.Reflect.Script
import SolveChess.Reflect.ForcedReset

/-! Reconstruct mating plans directly from the leaves used by the defense
    checker. Recheck the stronger conditions for winning and play the first
    moves with one shared table for both colors. -/

open SolveChess SolveChess.Horizon SolveChess.Reflect
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.Finish

private structure Branch where
  tree : Tree
  depth : Nat
  hints : List Move

/-- Paths include the reply entering the tree. All leaves below one
    opponent move must agree on that reply. -/
private def build (paths : List (List Move)) : Nat → IO (Move × Branch)
  | 0 => throw (IO.userError "Exceeded mating deadline")
  | fuel+1 => do
    let (d :: _) :: _ := paths | throw (IO.userError "Missing reply")
    if paths == [[d]] then return (d, ⟨.mate, 0, []⟩)
    let mut groups : List (Move × List (List Move)) := []
    for path in paths do
      let m :: a :: rest := path | throw (IO.userError "Unexpected leaf")
      unless d == m do throw (IO.userError "Conflicting replies")
      groups := (a, rest :: (groups.lookup a).getD []) :: groups.filter (·.1 != a)
    let mut edges := []
    let mut depth := 0
    let mut hints := []
    for (a, ps) in groups do
      let (m, child) ← build ps fuel
      edges := (a, m, child.tree) :: edges
      depth := max depth (child.depth + 1)
      hints := m :: (child.hints ++ hints)
    return (d, ⟨.fork edges, depth, hints.eraseDups⟩)

private def replay (row : String) (paths : List (List Move)) : IO Threats.Attack := do
  let [n,clock,path] := row.splitOn "\t" | throw (IO.userError "Bad request")
  let some turns := n.toNat? | throw (IO.userError "Bad deadline")
  discard <| CheckIO.pairedRequest clock path
  let a :: _ :: tail ← (path.splitOn " ").mapM CheckIO.readMove |
    throw (IO.userError "Short opening")
  let (d, result) ← build paths turns
  let plan : Case := ⟨a, tail ++ [d], result.depth, result.hints, result.tree⟩
  if pass : plan.check = true then
    if early : Ranked.timely plan = true then return ⟨plan, pass, early⟩
    throw (IO.userError "Insufficient clock before entering move")
  throw (IO.userError s!"Unverified mating plan at {path}")

private def play (c : Color) (r : Bounds.Lower) (line : List Move) (n : Nat) : Bool :=
  let s := endOf line.dropLast
  let t := Ranked.advance c r
  match Ranked.play c t s, resume c.opponent (Sixth.hold t) s with
  | .move w, .move d => okMove s.position w && okMove s.position d &&
      decide (100 - n ≤ t s.position) && decide (t s.position < t (applyMove s.position w)) &&
      Sixth.hold t (applyMove s.position d) == 0
  | _, _ => false

/-- Combine instructions by the observed opponent moves. A leaf that
    already mates on one board contributes no edges on that board. -/
private def combine (xs : List (Move × Tree)) : Nat → IO Script.Plan
  | 0 => throw (IO.userError "Exceeded script deadline")
  | n+1 => do
    let (d,_) :: _ := xs | throw (IO.userError "Empty group")
    let mut groups : List (Move × List (Move × Tree)) := []
    for (m,t) in xs do
      unless m == d do throw (IO.userError "Conflicting script moves")
      if let .fork edges := t then
        for (a,rest) in edges do
          groups := (a,rest :: (groups.lookup a).getD []) :: groups.filter (·.1 != a)
    let mut edges := []
    for (a,ps) in groups do
      edges := (a, ← combine ps n) :: edges
    return .play d edges

private def scripts (sizes : String) (xs : List Threats.Attack) : IO Unit := do
  let mut rest := xs
  for word in sizes.splitOn "," do
    let some k := word.toNat? | throw (IO.userError "Bad group size")
    unless 2 ≤ k && k ≤ rest.length do throw (IO.userError "Wrong group size")
    let members := rest.take k
    let trees ← members.mapM fun x => do
      let some d := x.plan.direct.getLast? | throw (IO.userError "Missing first move")
      return (d, x.plan.tree)
    let n := Script.budget members
    let p ← combine trees n
    unless Script.batch members p do throw (IO.userError "Unverified shared script")
    IO.println s!"One script for {k} pairs in both orders within {2*n-1} plies"
    rest := rest.drop k
  for x in rest do
    let n := x.plan.depth + 1
    let some d := x.plan.direct.getLast? | throw (IO.userError "Missing first move")
    let p ← combine [(d,x.plan.tree)] n
    let s := endOf x.plan.direct.dropLast
    let t := endOf x.plan.split.dropLast
    unless s.position.sideToMove == .black && Script.check .black n s p &&
        t.position.sideToMove == .white && Script.check .white n t (Script.mirror n p) do
      throw (IO.userError "Unverified individual script")
  IO.println s!"Verified {rest.length} individual scripts in both orders"

def main (args : List String) : IO Unit := do
  let clocks := args.head? == some "--entry-clocks"
  let (groups, files) := match (if clocks then args.drop 1 else args) with
    | "--scripts" :: sizes :: files => (some sizes, files)
    | files => (none, files)
  let [file, input] := files |
    throw (IO.userError "Usage: rankedReplay [--entry-clocks] [--scripts SIZES] TURNS_CLOCK_LINE PATHS")
  let starts ← IO.FS.lines file
  let mut paths : Array (List (List Move)) := Array.replicate starts.size []
  let mut current := starts.size
  let mut seen : Std.HashSet Nat := {}
  for row in ← IO.FS.lines input do
    match row.splitOn " " with
    | "hold" :: index :: _ =>
      let some i := index.toNat? | throw (IO.userError "Bad index")
      unless i < starts.size && !seen.contains i do throw (IO.userError "Unexpected start")
      seen := seen.insert i
      current := i
    | "line" :: moves =>
      let some ps := paths[current]? | throw (IO.userError "Expected start")
      paths := paths.set! current ((← moves.mapM CheckIO.readMove) :: ps)
    | _ => throw (IO.userError "Bad path")
  if starts.isEmpty then throw (IO.userError "Missing starts")
  let mut xs : List Threats.Attack := []
  for row in starts, leaves in paths do
    xs := (← replay row leaves) :: xs
  if let some sizes := groups then scripts sizes xs.reverse
  let book := Threats.prepare xs
  let mut reset := 0
  let mut claim := 0
  let mut mate := 0
  let mut forced := 0
  for x in xs do
    let n := 2*x.plan.depth + 1
    unless play .black book.score x.plan.direct n && play .white (book.score ∘ pos) x.plan.split n do
      throw (IO.userError "Player failed at start")
    if clocks then
      if EntryClock.resets x.plan.direct && EntryClock.resets x.plan.split then
        reset := reset + 1
      else if EntryClock.claimable x.plan.direct && EntryClock.claimable x.plan.split then
        claim := claim + 1
      else
        let p := (endOf x.plan.direct).position
        let q := (endOf x.plan.split).position
        unless EntryClock.forced p && EntryClock.forced q do
          throw (IO.userError "Could not classify both entry moves")
        if Replay.mateB .black p && Replay.mateB .white q then
          mate := mate + 1
        else
          unless !(fastLegalMoves p).isEmpty && !(fastLegalMoves q).isEmpty do
            throw (IO.userError "Missing forced reply")
          forced := forced + 1
  if clocks then
    IO.println s!"Reset in both orders at {reset} pairs, claim from clock 98 at {claim}"
    IO.println s!"Other pairs with immediate mate {mate}, with only resetting replies {forced}"
  IO.println s!"Played {xs.length} pairs with {book.byKey.size} ranked keys"
