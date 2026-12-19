import SolveChess.Reflect.Paired
import SolveChess.Horizon.Counter

/-! # A pair of opening paths ending in a counterattack

Store the four moves by the attacker. Insert the defender's common
moves on the way to the fourth turn. Replay both histories. -/

namespace SolveChess.Reflect.Split.Queen

open Square Horizon Bounds OpeningCertificate

structure Case where
  first : Move
  second : Move
  third : Move
  fourth : Move
  plies : Nat
  hints : List Move

def row (n : Nat) (moves : List Move) (a b c d e f g h : Square) : Case :=
  ⟨⟨a,b,none⟩, ⟨c,d,none⟩, ⟨e,f,none⟩, ⟨g,h,none⟩, n, moves⟩

def Case.tail (x : Case) : List Move :=
  [x.second, ⟨c7,c6,none⟩, x.third, ⟨e7,e6,none⟩, x.fourth]

def Case.direct (x : Case) := directLine 3 x.first x.tail
def Case.split (x : Case) := splitLine 3 x.first x.tail

def legalFast : GameState → List Move → Bool
  | _, [] => true
  | s, m :: ms => decide (s.halfMoveClock < 150) && okMove s.position m &&
      legalFast (stepState s m) ms

/-- It suffices that these seven squares and the player to move
    distinguish all keys in the given history. -/
def mark (x : PositionKey) := (x.sideToMove, [c2,d2,d3,e2,c7,d7,e7].map x.board)
def unique (s : GameState) : Bool := decide ((s.history.map mark).Nodup)

def check (x : Case) : Bool :=
  let s := endOf x.direct
  let t := endOf x.split
  legalFast initialState x.direct && legalFast initialState x.split &&
  unique s && unique t && s.halfMoveClock == t.halfMoveClock &&
  decide (s.halfMoveClock + x.plies < 100) &&
  sameKey (positionKey (pos t.position)) (positionKey s.position) &&
  Counter.test .black x.hints x.plies s.position

end SolveChess.Reflect.Split.Queen
