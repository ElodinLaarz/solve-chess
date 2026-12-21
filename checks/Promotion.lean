import SolveChess.Reflect.PromotionPair

namespace SolveChess.Reflect.Split.Promotion

open Square Horizon

#guard (fastLegalMoves (endOf direct).position).length == 30
#guard (fastLegalMoves (endOf other).position).length == 30
#guard (endOf direct).halfMoveClock == 0
#guard (endOf other).halfMoveClock == 0

-- Exactly one reply per board puts the promoted queen in immediate reach.
private def recaptures (ms : List Move) (t : Target) : List Move :=
  let p := (endOf ms).position
  (fastLegalMoves p).filter fun d =>
    let q := applyMove (applyMove p d) (t.take .queen)
    (fastLegalMoves q).any fun m => m.toSq == t.rook

#guard recaptures direct ⟨g7,h8,d1⟩ == [⟨d8,f6,none⟩]
#guard recaptures other ⟨g2,h1,d8⟩ == [⟨d1,f3,none⟩]

-- Missing evidence of life, a wrong corner and a wrong turn all fail.
#guard !check .black ⟨g7,h8,d1⟩ direct []
#guard !check .black ⟨g7,a8,d1⟩ direct witnesses
#guard !check .white ⟨g7,h8,d1⟩ direct witnesses

/-- info: 'SolveChess.Reflect.Split.Promotion.black' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms black

/-- info: 'SolveChess.Reflect.Split.Promotion.white' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms white

end SolveChess.Reflect.Split.Promotion
