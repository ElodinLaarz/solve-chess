import SolveChess.Reflect.Develop
import SolveChess.Reflect.Queen

/-! # Checking both histories before a mating reply -/

namespace SolveChess.Reflect.Split.Develop

open Bounds Horizon Square

structure Line where
  first : Move
  tail : List Move
  finish : Move
  king : Square

def Line.direct (x : Line) := directLine 4 x.first x.tail
def Line.split (x : Line) := splitLine 4 x.first x.tail

/-- Distinct projections suffice to show that no repetition key
    occurs twice. The b-pawns distinguish the knight retreats. -/
def mark (key : PositionKey) :=
  (key.sideToMove, [e2,e3,e7,b1,b8,f1,f8,d2,d7,e4,e5,b4,b5].map key.board)

def fresh (s : GameState) := decide (s.history.map mark).Nodup

def lineOK (x : Line) : Bool :=
  let s := endOf x.direct
  let t := endOf x.split
  Queen.legalFast initialState x.direct && Queen.legalFast initialState x.split &&
  fresh s && fresh t && s.halfMoveClock == t.halfMoveClock &&
  decide (s.halfMoveClock + 1 < 100) &&
  sameKey (positionKey (pos t.position)) (positionKey s.position) &&
  s.position.sideToMove == .black && strike s.position (x.finish, x.king)

end SolveChess.Reflect.Split.Develop
