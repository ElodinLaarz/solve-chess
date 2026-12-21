import SolveChess.Reflect.OpeningIO

/-! Play a certified continuation from a concrete opening history. -/

namespace SolveChess.OpeningIO

open Reflect.Split

/-- A mate takes precedence over the automatic clock draw. -/
def ended (s : GameState) (legal : List Move) : Option String :=
  if legal.isEmpty then
    if decide (IsCheckmate s.position) then some "checkmate" else some "stalemate"
  else if repetitionCount s ≥ 5 || s.halfMoveClock ≥ 150 then some "automatic draw"
  else none

/-- An intended move supports a claim without changing the game state. -/
inductive TurnResult where
  | played (m : Move)
  | claimed (reason : String)

def readAction (s : GameState) (legal : List Move) (token : String)
    (a : Action) : IO TurnResult := do
  match a with
  | .move m =>
    unless legal.contains m && (token == "?" || uci m == token) do
      throw (IO.userError s!"Expected {uci m}, got {token}")
    return .played m
  | .claimDrawNow =>
    unless token == "?" && decide (CanClaimDrawNow s) do
      throw (IO.userError "Expected a valid draw claim")
    return .claimed "draw claimed"
  | .claimDrawWithMove m =>
    unless token == "?" && legal.contains m && decide (CanClaimDrawAfter s m) do
      throw (IO.userError "Expected a valid draw claim with an intended move")
    return .claimed s!"draw claimed with {uci m}"

def reportEnd (log : Array String) (reason : String) : IO Unit :=
  IO.println (String.intercalate " " (log.push reason).toList)

def continuation (c : Color) (play : Strategy c) (moves : List Move)
    (tokens : List String) : IO Unit := do
  let mut s := endOf moves
  let mut log := (moves.map uci).toArray
  for token in tokens do
    let legal := fastLegalMoves s.position
    if let some reason := ended s legal then return ← reportEnd log reason
    let action ← if s.position.sideToMove == c then pure (play s) else do
      let some a := legal.find? (fun d => uci d == token) |
        throw (IO.userError s!"Illegal escape {token}")
      pure (Action.move a)
    match ← readAction s legal token action with
    | .claimed reason => return ← reportEnd log reason
    | .played m =>
      log := log.push (uci m)
      s := stepState s m
  IO.println (String.intercalate " " log.toList)

end SolveChess.OpeningIO
