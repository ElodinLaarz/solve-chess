import SolveChess.Reflect.Cover
import SolveChess.Reflect.Queen

/-! Three attacks can share destinations two at a time, but no
    single continuation key answers all three. -/

namespace SolveChess.Reflect.Split.Develop.Cover.Example

open Square Horizon Replay Bounds ReplyCover OpeningCertificate

def first : List Move :=
  [⟨b2,b3,none⟩, ⟨e7,e5,none⟩, ⟨c2,c3,none⟩, ⟨b8,c6,none⟩, ⟨b3,b4,none⟩, ⟨f8,b4,none⟩, ⟨d1,c2,none⟩]

def second : List Move :=
  [⟨c2,c3,none⟩, ⟨e7,e5,none⟩, ⟨d1,b3,none⟩, ⟨b8,c6,none⟩, ⟨b3,c2,none⟩, ⟨g8,f6,none⟩, ⟨b2,b4,none⟩]

def third : List Move :=
  [⟨c2,c3,none⟩, ⟨e7,e5,none⟩, ⟨d1,c2,none⟩, ⟨b8,c6,none⟩, ⟨b2,b3,none⟩, ⟨c6,b8,none⟩, ⟨b3,b4,none⟩]

def setup (ms : List Move) :=
  Queen.legalFast initialState ms && once (endOf ms) &&
    ((endOf ms).position.sideToMove == .black)

def common (a : List Move) (x : Move) (b : List Move) (y : Move) : Bool :=
  let s := endOf a
  let t := endOf b
  okMove s.position x && okMove t.position y &&
    sameKey (positionKey (applyMove s.position x)) (positionKey (applyMove t.position y))

def choices (ms : List Move) :=
  let p := (endOf ms).position
  (fastLegalMoves p).map fun d => code (applyMove p d)

def triangle := [choices first, choices second, choices third]

set_option maxRecDepth 36000
set_option maxHeartbeats 100000000

theorem pairs :
    [first, second, third].all setup = true ∧
    common first ⟨g8,f6,none⟩ second ⟨f8,b4,none⟩ = true ∧
    common first ⟨c6,b8,none⟩ third ⟨f8,b4,none⟩ = true ∧
    common second ⟨c6,b8,none⟩ third ⟨g8,f6,none⟩ = true ∧
    (stepState (endOf first) ⟨g8,f6,none⟩).halfMoveClock = 2 ∧
    (stepState (endOf second) ⟨f8,b4,none⟩).halfMoveClock = 0 := by
  repeat' first | apply And.intro | decide +kernel

theorem atLeastTwo {keys : List Nat} (hit : Hits keys triangle) : 2 ≤ keys.length :=
  need (n := 1) (by decide +kernel) hit

end SolveChess.Reflect.Split.Develop.Cover.Example
