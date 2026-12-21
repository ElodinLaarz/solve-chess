import SolveChess.Reflect.Overlap
import SolveChess.Reflect.OpeningIO
import SolveChess.Reflect.Quiet

/-! Check a fixed opening against both a candidate table and a certificate
    ruling out smaller tables. Rebuild every list of possible replies in Lean. -/

open SolveChess SolveChess.Bounds SolveChess.OpeningIO SolveChess.Horizon
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.OpeningReplay

private def value : PieceKind → Int
  | .pawn => 1
  | .knight | .bishop => 3
  | .rook => 5
  | .queen => 9
  | .king => 0

private def net (p : Position) : Int :=
  Square.all.foldl (fun total sq =>
    match p.board sq with
    | none => total
    | some x => if x.color == .black then total + value x.kind else total - value x.kind) 0

private def material (p : Position) : Bool :=
  decide (-1 ≤ net p) && (fastLegalMoves p).all fun m =>
    let q := applyMove p m
    !Replay.mateB .white q && ((!isCapture p m && m.promotion.isNone) || decide (-1 ≤ net q) ||
      (fastLegalMoves q).any fun d =>
        d.toSq == m.toSq && isCapture q d && decide (-1 ≤ net (applyMove q d)))

private def parseMove (p : Position) (word : String) : IO Move := do
  let some m := (fastLegalMoves p).find? (fun d => uci d == word) |
    throw (IO.userError s!"Illegal certificate move {word}")
  return m

private def attack (home : Table) (s : String) : IO Cover.Attack := do
  let words := s.splitOn " "
  let mut p := initialPosition
  for word in words.take 6 do
    p := applyMove p (← parseMove p word)
  let some i := home.slot (positionKey p) | throw (IO.userError s!"No home row for {s}")
  let some row := home.entries[i]? | throw (IO.userError "Invalid home index")
  unless sameKey (positionKey p) (positionKey row.position) do
    throw (IO.userError "Home key mismatch")
  let a :: skip := words.drop 6 | throw (IO.userError "Missing fourth attack")
  let m ← parseMove row.position a
  return ⟨i, m, ← skip.mapM (parseMove (applyMove row.position m))⟩

private def readProof (home : Table) (file : String) : IO (List Cover.Batch) := do
  let lines ← IO.FS.lines file
  let mut groups := #[]
  let mut i := 0
  while i < lines.size do
    let some header := lines[i]? | throw (IO.userError "Missing group")
    let [some cost, some count] := (header.splitOn " ").map String.toNat? |
      throw (IO.userError "Expected a cost and number of attacks")
    i := i+1
    unless 0 < count && 0 < cost && cost ≤ count && i + count ≤ lines.size do
      throw (IO.userError "Invalid group size")
    let rows ← (lines.extract i (i+count)).toList.mapM (attack home)
    groups := groups.push (⟨cost, rows⟩ : Cover.Batch)
    i := i+count
  return groups.toList

private def internal (path : String) : IO (Array String) := do
  return (← IO.FS.lines path).filter fun s => !s.startsWith "White\texit\t"

def main (args : List String) : IO Unit := do
  let [mode, fixed, solved, file, cert] := args |
    throw (IO.userError "Usage: covers material|tactical|legal|queen|queen-material FIXED.tsv SOLVED.tsv|- BOOK.tsv PROOF.txt")
  let queen := Cover.avoids Cover.Overlap.attack 3
  let allow ← match mode with
    | "material" => pure material
    | "tactical" => pure Cover.tactical
    | "queen" => pure queen
    | "queen-material" => pure fun q => material q && queen q
    | "legal" => pure fun _ => true
    | _ => throw (IO.userError "Unknown reply filter")
  unless (← internal fixed) == (← internal file) do throw (IO.userError "Changed internal rows")
  let (book, lines) ← readDevelop file
  let prior ← if solved == "-" then pure #[] else IO.FS.lines solved
  let knownRows := Std.HashSet.ofList prior.toList
  let original := Std.HashSet.ofList (← IO.FS.lines fixed).toList
  unless knownRows.size == prior.size && prior.all original.contains do
    throw (IO.userError "Expected distinct prior rows from the fixed book")
  unless (Std.HashSet.ofList lines.toList).size == lines.size do
    throw (IO.userError "Duplicate exit row")
  let mut oldRows := #[]
  let mut newRows := #[]
  for e in book.exits.entries, line in lines do
    if knownRows.contains line then
      oldRows := oldRows.push e
    else
      newRows := newRows.push e
  let known := Table.hashed oldRows
  let more := Table.hashed newRows
  unless known.entries.size == prior.size && answers augmented.bound known do
    throw (IO.userError "Missing or unproved prior win")
  if mode.startsWith "queen" && !Cover.timeLeft book.home 3 then
    throw (IO.userError "Insufficient clock margin for the queen attack")
  unless roots book.file book.home && Cover.early book.home &&
      Cover.check book.home known more allow do
    throw (IO.userError "Failed upper bound")
  IO.println s!"After {known.entries.size} prior wins, {more.entries.size} new keys suffice"
  let proof ← readProof book.home cert
  unless Cover.test book.home known allow proof do throw (IO.userError "Invalid lower bound")
  unless Cover.price proof == more.entries.size do throw (IO.userError "Bounds do not meet")
  IO.println s!"{mode} minimum {Cover.price proof} new keys from {proof.length} disjoint groups"
