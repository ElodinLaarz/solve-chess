import SolveChess.Reflect.Delay

/-! # A promotion no defense of this opening can prevent -/

namespace SolveChess.Reflect.Split.Promotion

open Square Horizon

set_option maxHeartbeats 100000000
set_option maxRecDepth 36000
set_option Elab.async false

def tail : List Move :=
  [⟨h2,h4,none⟩, ⟨f8,b4,none⟩, ⟨h4,h5,none⟩, ⟨d8,g5,none⟩, ⟨h5,h6,none⟩,
   ⟨g5,d8,none⟩, ⟨h6,g7,none⟩]

def direct := directLine 4 ⟨b1,c3,none⟩ tail
def other := splitLine 4 ⟨b1,c3,none⟩ tail

/-- Cooperative lines *after* a defense establish that the next position
    is live. The opponent is free to choose a promotion instead. -/
def witnesses : List (List Move) :=
  [[⟨a1,b1,none⟩, ⟨d8,g5,none⟩, ⟨f2,f3,none⟩, ⟨g5,g3,none⟩],
   [⟨g1,f3,none⟩, ⟨b4,c5,none⟩, ⟨c3,b1,none⟩, ⟨h4,f2,none⟩],
   [⟨f2,f3,none⟩, ⟨g5,g3,none⟩],
   [⟨g1,f3,none⟩, ⟨b4,c5,none⟩, ⟨f3,e5,none⟩, ⟨f6,f2,none⟩],
   [⟨c3,b1,none⟩, ⟨e7,g5,none⟩, ⟨f2,f3,none⟩, ⟨g5,g3,none⟩],
   [⟨g1,f3,none⟩, ⟨f6,e4,none⟩, ⟨c3,d5,none⟩, ⟨e4,c5,none⟩, ⟨g7,h8,some .queen⟩],
   [⟨c3,e4,none⟩, ⟨b8,a6,none⟩, ⟨e4,f6,none⟩],
   [⟨e2,e3,none⟩, ⟨f7,f5,none⟩, ⟨d1,h5,none⟩],
   [⟨e2,e3,none⟩, ⟨b4,e7,none⟩, ⟨d1,h5,none⟩],
   [⟨g1,f3,none⟩, ⟨d8,e8,none⟩, ⟨g7,h8,some .queen⟩, ⟨e7,e6,none⟩, ⟨h8,e5,none⟩]]

theorem black : Required .black ⟨g7,h8,d1⟩ direct :=
  required (paths := witnesses) (fast_ok (by checkPromotion))

theorem white : Required .white ⟨g2,h1,d8⟩ other :=
  required (paths := witnesses.map (List.map move)) (fast_ok (by checkPromotion))

end SolveChess.Reflect.Split.Promotion
