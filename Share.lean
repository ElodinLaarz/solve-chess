import SolveChess.Reflect.CircuitResult
import SolveChess.Reflect.OpeningIO
import SolveChess.Reflect.Share

/-! Apply a proposed reduction to an existing checked book.
    Only unchanged, paired exits may remain as assumptions.
    Extra rows must pass the local support check. -/

open SolveChess SolveChess.Bounds SolveChess.Horizon SolveChess.OpeningIO
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.OpeningReplay

private structure Proposal where
  changes : Std.HashMap String Bool := {}
  added : Array (Entry × Nat) := #[]
  links : Array (String × String) := #[]

private def readPlan (path : String) (fixed : Bool) : IO Proposal := do
  let mut plan : Proposal := {}
  for line in ← IO.FS.lines path do
    match line.splitOn "\t" with
    | ["add", clock, ms] =>
      let e ← readRow clock ms (pair := some 4)
      let n := (ms.splitOn " ").length
      unless n == 4 || n == 6 || n == 8 do throw (IO.userError "Unexpected helper depth")
      plan := { plan with added := plan.added.push (e, n / 2 - 1) }
    | ["use", m, ms] =>
      plan := { plan with links := plan.links.push (m, ms) }
    | [kind, ms] =>
      unless kind == "derive" || (kind == "skip" && !fixed) do
        throw (IO.userError s!"Unexpected instruction {line}")
      if plan.changes.contains ms then throw (IO.userError s!"Duplicate change at {ms}")
      plan := { plan with changes := plan.changes.insert ms (kind == "derive") }
    | _ => throw (IO.userError s!"Invalid instruction {line}")
  return plan

private def makeIndex (plan : Proposal) (paid : Array Entry)
    (ids : Std.HashMap String Nat) : IO Share.Index := do
  let mut index : Std.HashMap Nat (Nat × Move) := {}
  for (token, ms) in plan.links do
    let some i := ids[ms]? | throw (IO.userError s!"Not an independent exit {ms}")
    let some e := paid[i]? | throw (IO.userError "Missing source")
    let some a := (fastLegalMoves e.position).find? (fun a => uci a == token) |
      throw (IO.userError s!"Illegal source move {token}")
    let k := Replay.code (applyMove e.position a)
    if index.contains k then throw (IO.userError "Duplicate attack key")
    index := index.insert k (i,a)
  return fun p => index[Replay.code p]?

private def verify (book : Book) (internals rows : Array String) (fixed : Bool)
    (path out : String) : IO Unit := do
  let plan ← readPlan path fixed
  let mut edits := plan.changes
  let mut home := #[]
  let mut timing := #[]
  let mut paid := #[]
  let mut kept := #[]
  let mut ids : Std.HashMap String Nat := {}
  let mut derived := 0
  let mut omitted := 0
  for e in book.home.entries, line in internals do
    let [_, kind, _, ms] := line.splitOn "\t" | throw (IO.userError "Invalid internal entry")
    if let some localRow := edits[ms]? then
      if localRow || kind != "home" then throw (IO.userError "Expected an opening row to skip")
      edits := edits.erase ms
    else
      home := home.push e
      timing := timing.push { e with bound := book.turn.lower e.position }
  let skipped := book.home.entries.size - home.size
  for e in book.exits.entries, line in rows do
    let [_, _, _, ms] := line.splitOn "\t" | throw (IO.userError "Invalid exit")
    if let some localRow := edits[ms]? then
      edits := edits.erase ms
      if localRow then
        home := home.push e
        timing := timing.push { e with bound := 3 }
        derived := derived + 1
      else omitted := omitted + 1
    else
      ids := ids.insert ms paid.size
      paid := paid.push e
      kept := kept.push line
  unless edits.isEmpty do throw (IO.userError "Change outside the source book")
  for (e,t) in plan.added do
    home := home.push e
    timing := timing.push { e with bound := t }
  let localRows := Table.hashed home
  let exits := Table.hashed paid
  let index ← makeIndex plan paid ids
  let all := home ++ paid
  unless (Std.HashSet.ofList (all.toList.map fun e => Replay.code e.position)).size == all.size do
    throw (IO.userError "Repeated position key")
  unless roots book.file localRows && Share.check localRows exits index do
    throw (IO.userError "Uncovered move or invalid shared response")
  if fixed then
    unless Share.preserves book.exits localRows exits && Share.preserves book.home localRows exits do
      throw (IO.userError "Lost a fixed position or weakened its clock")
  let direct := Develop.check { book with home := localRows, exits, turn := Table.hashed timing }
  let left := Share.pending withCircuits exits
  let keys := Std.HashSet.ofList (left.map fun e => Replay.code e.position)
  let mut pending := #[]
  for e in paid, line in kept do
    if keys.contains (Replay.code e.position) then pending := pending.push line
  unless pending.size == left.length do throw (IO.userError "Invalid output partition")
  IO.FS.withFile out .write fun f => do
    for line in pending do f.putStrLn line
  let name := if fixed then "Fixed" else "Revised"
  IO.println s!"{name} supports {home.size} internal positions with {plan.links.size} shared attack keys"
  IO.println s!"{name} derives {derived}, bypasses {omitted} exits and {skipped} earlier rows, adds {plan.added.size} helpers"
  IO.println s!"{name} passes the original timed test without shared attacks: {direct}"
  IO.println s!"{name} keeps {paid.size - left.length} checked defenses and {left.length} outstanding pairs"

def main (args : List String) : IO Unit := do
  let [file, fixed, one, revised, two] := args |
    throw (IO.userError "Usage: share BOOK FIXED.plan FIXED.tsv REVISED.plan REVISED.tsv")
  unless (Std.HashSet.ofList args).size == 5 do throw (IO.userError "Use five different files")
  let (book, rows) ← readDevelop file
  let internals := (← IO.FS.lines file).filter fun s => !s.startsWith "White\texit\t"
  unless internals.size == book.home.entries.size && rows.size == book.exits.entries.size do
    throw (IO.userError "Unexpected book layout")
  IO.println s!"Original has {(scan withCircuits book).length} outstanding pairs"
  verify book internals rows true fixed one
  verify book internals rows false revised two
