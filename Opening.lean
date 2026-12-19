import SolveChess.Wall.Bound

/-! Run with `lake exe opening DEPTH NODES [UCI ...]`. The node budget
    applies separately to each of four proof searches. -/

open SolveChess SolveChess.Forward SolveChess.Bounds

private def squareName (s : Square) : String :=
  String.singleton (Char.ofNat (97 + s.file.val)) ++ toString (s.rank.val + 1)

private def promotion : Option PromotionPiece → String
  | none => ""
  | some .queen => "q"
  | some .rook => "r"
  | some .bishop => "b"
  | some .knight => "n"

private def uci (m : Move) : String :=
  squareName m.fromSq ++ squareName m.toSq ++ promotion m.promotion

private def moveTerm (m : Move) : String :=
  let prom := match m.promotion with
    | none => "none"
    | some .queen => "some .queen"
    | some .rook => "some .rook"
    | some .bishop => "some .bishop"
    | some .knight => "some .knight"
  "⟨" ++ squareName m.fromSq ++ ", " ++ squareName m.toSq ++ ", " ++ prom ++ "⟩"

private def pathTerm (ms : List Move) : String :=
  "[" ++ String.intercalate ", " (ms.map moveTerm) ++ "]"

private def emit (name : String) (rows : List Row) : IO Unit := do
  let terms := rows.map fun row => "⟨" ++ pathTerm row.path ++ ", " ++ toString row.bound ++ "⟩"
  IO.println ("def " ++ name ++ " : List Row :=\n  [" ++ String.intercalate ",\n   " terms ++ "]")

private def attempt (s : GameState) (depth budget : Nat) (goal : Goal) (c : Color)
    (name : String) : IO (Option Table) := do
  let a := search goal c s depth budget
  let some rows := a.rows | do
    let stop := if a.visited == budget then "budget reached" else "no certificate at this depth"
    IO.println s!"-- {name} unresolved ({a.visited} visits, {stop})"
    return none
  let t := table s.position rows
  let accepted := match goal with
    | .win => (OpeningCertificate.win c t).check s
    | .hold => t.checkUpper noKeys c && decide (t.upper s.position ≤ s.halfMoveClock) &&
      decide (¬ Frozen.Mate c s.position)
  unless accepted do throw (IO.userError s!"{name} candidate failed its independent check")
  IO.println s!"-- {name} passed runtime checks ({a.visited} visits, {rows.length} rows)"
  emit name rows
  return some t

/-- The emitted theorem checks the actual rows without rerunning the search. -/
private def emitSolution (kind : Outcome) (opening : Bool) : IO Unit := do
  let (a, result) := match kind with
    | .whiteWins => (".win .white (table target.position whiteWin)", ".whiteWins")
    | .blackWins => (".win .black (table target.position blackWin)", ".blackWins")
    | .draw =>
      (".draw (table target.position againstWhite) (table target.position againstBlack)", ".draw")
  IO.println ("def certificate : OpeningCertificate := " ++ a)
  let replay := match kind with
    | .whiteWins => "checkAttack whiteWin"
    | .blackWins => "checkAttack blackWin"
    | .draw => "decide +kernel"
  IO.println "set_option Elab.async false in"
  IO.println ("theorem accepted : certificate.check target = true := by " ++ replay)
  if opening then
    IO.println "def solution : WeakSolution := certificate.solve accepted"
  else
    if kind != .draw then
      IO.println "theorem reachable : ReachableState target :="
      IO.println "  .replay .initial (OpeningCertificate.legal (ms := moves) (by decide +kernel) accepted)"
    else
      IO.println "-- A draw from this state alone does not certify reachability of the prefix."
    IO.println "def solution : SolutionFrom target := certificate.solveAt target accepted"
  IO.println ("theorem value : HasValue target " ++ result ++ " := solution.hasValue")
  IO.println "#print axioms certificate"
  IO.println "#print axioms solution"
  IO.println "#print axioms value"

def main (args : List String) : IO Unit := do
  let usage := IO.userError "Usage: lake exe opening DEPTH NODES [UCI moves from the start ...]"
  let d :: n :: path := args | throw usage
  let some depth := d.toNat? | throw usage
  let some budget := n.toNat? | throw usage
  let mut s := initialState
  let mut moves := []
  for u in path do
    if s.halfMoveClock ≥ 150 || Wall.region.contains s.position then
      throw (IO.userError "The game has already ended.")
    let some m := (fastLegalMoves s.position).find? (fun m => uci m == u) |
      throw (IO.userError s!"Illegal move {u}")
    s := stepState s m
    moves := m :: moves
  unless OpeningCertificate.once s do
    throw (IO.userError "A repeated key requires a separate history check for a win.")
  let locked := Wall.region.contains s.position
  IO.println (if locked then "import SolveChess.Wall.Bound" else "import SolveChess.Forward")
  IO.println "open SolveChess SolveChess.Forward SolveChess.Square"
  IO.println ("def moves : List Move := " ++ pathTerm moves.reverse)
  IO.println "def target : GameState := moves.foldl stepState initialState"
  if locked then
    IO.println "-- The draw at the target needs a separate reachability proof for the prefix."
    IO.println "set_option maxRecDepth 4096"
    IO.println "theorem locked : Wall.region.contains target.position = true := by decide +kernel"
    IO.println "def solution : SolutionFrom target := Wall.solve target locked"
    IO.println "theorem value : HasValue target .draw := solution.hasValue"
    IO.println "#print axioms solution"
    IO.println "#print axioms value"
    return
  let run := attempt s depth budget
  if (← run .win .white "whiteWin").isSome then
    return ← emitSolution .whiteWins path.isEmpty
  if (← run .win .black "blackWin").isSome then
    return ← emitSolution .blackWins path.isEmpty
  let w ← run .hold .white "againstWhite"
  let b ← run .hold .black "againstBlack"
  if let (some tw, some tb) := (w, b) then
    unless (OpeningCertificate.draw tw tb).check s do throw (IO.userError "Draw check failed")
    emitSolution .draw path.isEmpty
  else IO.println "-- Outcome unresolved."
