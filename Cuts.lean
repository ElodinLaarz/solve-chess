import SolveChess.Horizon.Extend
import SolveChess.Horizon.Result
import SolveChess.Duel.Proof

/-! Run with `lake exe cuts` or `lake exe cuts --rows`.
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

private def report (c : Color) (depth : Nat) (emit : Bool) : IO Unit := do
  let side := if c = .white then "White" else "Black"
  let all := paths c shuttle depth initialState
  let rows := combine .hold initialPosition all
  let requests := Table.hashed (rows.map (Row.entry initialPosition)).toArray
  unless lists c shuttle requests depth initialState do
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
  IO.println s!"  {all.length} paths, {rows.length} keys, {known} covered by endgame bounds"
  IO.println s!"  {inCheck} in check, {illegal} illegal knight moves, {loses} knight moves allowing mate"
  IO.println s!"  {replyRequired - forced}/{replyRequired} keys with a reply avoiding mate in one"

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--rows"] do throw (IO.userError "Usage: lake exe cuts [--rows]")
  report .white 5 (!args.isEmpty)
  report .black 6 (!args.isEmpty)
