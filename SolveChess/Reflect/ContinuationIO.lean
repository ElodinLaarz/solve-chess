import SolveChess.Reflect.OpeningIO

/-! Play a certified continuation from a concrete opening history. -/

namespace SolveChess.OpeningIO

open Reflect.Split

def continuation (c : Color) (play : Strategy c) (moves : List Move)
    (tokens : List String) : IO Unit := do
  let mut s := endOf moves
  let mut log := (moves.map uci).toArray
  for token in tokens do
    if repetitionCount s >= 5 || s.halfMoveClock >= 150 then
      throw (IO.userError "Automatic draw already reached")
    let legal := fastLegalMoves s.position
    let m ← if s.position.sideToMove == c then do
        let .move d := play s | throw (IO.userError "Strategy chose a draw claim")
        unless legal.contains d && (token == "?" || uci d == token) do
          throw (IO.userError s!"Expected {uci d}, got {token}")
        pure d
      else do
        let some a := legal.find? (fun d => uci d == token) |
          throw (IO.userError s!"Illegal escape {token}")
        pure a
    log := log.push (uci m)
    s := stepState s m
  IO.println (String.intercalate " " log.toList)

end SolveChess.OpeningIO
