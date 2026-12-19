import SolveChess.Shelter.Cuts
import SolveChess.Horizon.Result
import SolveChess.Duel.Proof

/-! Run with `lake exe cuts [--shelter] [--rows]`.
    The statistics are discovery results, separate from kernel replay. -/

open SolveChess SolveChess.Horizon SolveChess.Bounds SolveChess.Forward

private def square (s : Square) : String :=
  String.singleton (Char.ofNat (97 + s.file.val)) ++ toString (s.rank.val + 1)

private def name (m : Move) : String :=
  let suffix := match m.promotion with
    | none => ""
    | some .queen => "q"
    | some .rook => "r"
    | some .bishop => "b"
    | some .knight => "n"
  square m.fromSq ++ square m.toSq ++ suffix

private def line (r : Row) : String := String.intercalate " " (r.path.map name)

/-- Merge after the third attack before generating fourth attacks.
    Shelter.check still verifies all paths, including the omitted ones. -/
private def throughFourth (c : Color) (side : String) (depth : Nat) (emit : Bool) :
    IO (List Row) := do
  let third := paths c Shelter.start (depth - 2) initialState
  let keys := combine .hold initialPosition third
  let mut out := #[]
  for r in keys do
    let s := r.path.foldl stepState initialState
    let move := Shelter.reply c s.position
    unless okMove s.position move do throw (IO.userError s!"Illegal reply after {line r}")
    if emit then IO.println s!"third\t{side}\t{r.bound}\t{line r}\t{name move}"
    for tail in paths c (Shelter.reply c) 2 s do
      out := out.push (⟨r.path ++ tail.path, tail.bound⟩ : Row)
  IO.println s!"After three attacks by {side} there are {third.length} paths and {keys.length} keys"
  return out.toList

private def report (c : Color) (depth : Nat) (emit shelter : Bool) : IO Unit := do
  let side := if c = .white then "White" else "Black"
  let all ← if shelter then throughFourth c side depth emit
            else pure (paths c shuttle depth initialState)
  let rows := combine .hold initialPosition all
  let requests := Table.hashed (rows.map (Row.entry initialPosition)).toArray
  let passedPaths := if shelter then Shelter.check c requests (depth - 3) initialState
                     else lists c shuttle requests depth initialState
  unless passedPaths do
    throw (IO.userError "An endpoint is absent or has the wrong clock")
  let passed := extended c requests
  let mut known := 0
  let mut inCheck := 0
  let mut illegal := 0
  let mut loses := 0
  let mut forced := 0
  let mut replyRequired := 0
  for r in rows do
    let p := (r.entry initialPosition).position
    let p := { p with board := p.board.pack }
    unless p.sideToMove == c.opponent do throw (IO.userError "Wrong cut parity")
    if Duel.bound c p ≤ r.bound then known := known + 1
    if Fast.fastInCheck p.board p.sideToMove then inCheck := inCheck + 1
    let moves := fastLegalMoves p
    let knight := shuttle p
    let available := moves.contains knight
    if !available then illegal := illegal + 1
    let reply := repair? c p
    if available && reply != some knight then loses := loses + 1
    if moves.isEmpty then
      unless noMate c p do throw (IO.userError "Mated endpoint")
    else
      replyRequired := replyRequired + 1
      if reply.isNone then
        forced := forced + 1
        IO.println s!"No safe reply against {side} after {line r}"
    if emit then
      IO.println s!"cut\t{side}\t{r.bound}\t{line r}\t{(reply.map name).getD "-"}"
  unless passed do throw (IO.userError s!"Extension check failed against {side}")
  IO.println s!"Against {side} after {depth} plies"
  let label := if shelter then "paths after merging at attack three" else "paths"
  IO.println s!"  {all.length} {label}, {rows.length} keys, {known} covered by endgame bounds"
  IO.println s!"  {inCheck} in check, {illegal} illegal shuttle moves, {loses} shuttle moves allowing mate"
  IO.println s!"  {replyRequired - forced}/{replyRequired} keys with a reply avoiding mate in one"

def main (args : List String) : IO Unit := do
  let shelter := args.contains "--shelter"
  let emit := args.contains "--rows"
  unless args.all (fun a => a == "--rows" || a == "--shelter") do
    throw (IO.userError "Usage: lake exe cuts [--shelter] [--rows]")
  report .white (if shelter then 7 else 5) emit shelter
  report .black (if shelter then 8 else 6) emit shelter
