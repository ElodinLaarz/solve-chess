import SolveChess.Reflect.Third
import SolveChess.Reflect.AdvanceBook
import Delay11
import Delay12

/-! The two checking pieces can be taken in either order. -/

namespace SolveChess.Reflect.Split.Promotion.ThirdTurn

open Square Horizon

set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option Elab.async false

def opening : List Move :=
  [⟨g1,f3,none⟩, ⟨f8,b4,none⟩, ⟨f4,f5,none⟩, ⟨b4,e7,none⟩,
   ⟨f5,f6,none⟩, ⟨e7,b4,none⟩, ⟨f6,g7,none⟩]

def direct := directLine 4 ⟨f2,f4,none⟩ opening
def other := splitLine 4 ⟨f2,f4,none⟩ opening
def queen : Move := ⟨d8,h4,none⟩
def knight : Move := ⟨f3,h4,none⟩
def bishop : Move := ⟨b4,d2,none⟩
def take : Move := ⟨c1,d2,none⟩

def paths : List (List Move) :=
  [[⟨f3,h4,none⟩, ⟨b4,e7,none⟩, ⟨g2,g4,none⟩, ⟨e7,h4,none⟩],
   [⟨h2,h3,none⟩, ⟨g5,g3,none⟩],
   [⟨b1,a3,none⟩, ⟨f6,f3,none⟩, ⟨h2,h3,none⟩, ⟨f3,g3,none⟩],
   [⟨b1,a3,none⟩, ⟨e7,g5,none⟩, ⟨h2,h3,none⟩, ⟨g5,g3,none⟩],
   [⟨f3,e5,none⟩, ⟨f6,e4,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩],
   [⟨f3,e5,none⟩, ⟨e7,d5,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩],
   [⟨b1,a3,none⟩, ⟨d8,g5,none⟩, ⟨h2,h3,none⟩, ⟨g5,g3,none⟩],
   [⟨f3,e5,none⟩, ⟨b8,a6,none⟩, ⟨g2,g4,none⟩, ⟨e7,h4,none⟩],
   [⟨f3,e5,none⟩, ⟨f6,e5,none⟩, ⟨g2,g4,none⟩, ⟨d8,h4,none⟩],
   [⟨g7,h8,some .queen⟩, ⟨e7,e6,none⟩, ⟨h8,e5,none⟩]]

theorem black : Third .black ⟨g7,h8,d1⟩ direct :=
  third (d := queen) (a := knight) (e := bishop) (b := take) (paths := paths)
    (by checkPromotion) Example11.black Example12.black
    (buys (d := queen) (e := bishop) (by decide +kernel))

theorem white : Third .white ⟨g2,h1,d8⟩ other :=
  third (d := move queen) (a := move knight) (e := move bishop) (b := move take)
    (paths := paths.map (List.map move))
    (by checkPromotion) Example11.white Example12.white
    (buys (d := move queen) (e := move bishop) (by decide +kernel))

/-- info: 'SolveChess.Reflect.Split.Promotion.ThirdTurn.black' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms black

/-- info: 'SolveChess.Reflect.Split.Promotion.ThirdTurn.white' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms white

open Develop.AdvanceBook

/-- One move earlier, capture the pawn instead. List the exact
    requirements for this replacement independently of the old book. -/
def capture : Reply :=
  ⟨⟨f2,f4,none⟩, opening.take 5, ⟨g8,f6,none⟩,
   [⟨f3,e5,none⟩, ⟨f6,e4,none⟩, ⟨g2,g4,none⟩, ⟨e7,h4,none⟩], [], []⟩

theorem replacement : (capture.usable ↔ Pending [capture]) ∧ capture.pending.length = 23 := by
  have eq := exact_requests (xs := [capture]) (by decide +kernel) (by decide +kernel)
  exact ⟨by simpa using eq, by decide +kernel⟩

/-- info: 'SolveChess.Reflect.Split.Promotion.ThirdTurn.replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms replacement

end SolveChess.Reflect.Split.Promotion.ThirdTurn
