import SolveChess.Entry.Pressure

/-! # The cost of insisting on a capture by move three

The opponent can force every available capture to take a pawn
with a queen, bishop or knight that can be taken back at once.
The tests only need a few candidate replies. The side seeking
a capture gets every legal choice.
-/

namespace SolveChess.Tempo.Price

open Contact Entry Horizon Square

def back (p : Position) : List Move :=
  if p.sideToMove = .white then
    [⟨e8, f7, none⟩, ⟨h8, h7, none⟩, ⟨b8, d7, none⟩, ⟨c8, b7, none⟩,
     ⟨f8, g7, none⟩, ⟨d8, c7, none⟩, ⟨a8, a7, none⟩, ⟨d8, e7, none⟩]
  else
    [⟨e1, f2, none⟩, ⟨b1, c3, none⟩, ⟨h1, h2, none⟩, ⟨f1, g2, none⟩,
     ⟨a1, a2, none⟩, ⟨b1, d2, none⟩, ⟨d1, e2, none⟩, ⟨c1, b2, none⟩]

def trade (p : Position) (m : Move) : Bool :=
  let c := p.sideToMove
  let q := applyMove p m
  p.board m.toSq == some ⟨c.opponent, .pawn⟩ &&
    ([PieceKind.knight, .bishop, .queen].any fun k =>
      p.board m.fromSq == some ⟨c, k⟩ && q.board m.toSq == some ⟨c, k⟩) &&
    (back p).any fun a => a.toSq == m.toSq && isCapture q a && okMove q a

def onlyTrades (p : Position) : Bool :=
  (attacks p).all fun m => !isCapture p m || trade p m || !okMove p m

def quiet (p : Position) : Bool :=
  (attacks p).all fun m => !isCapture p m || !okMove p m

def answer (p : Position) (a : Move) (next : Position → Bool) : Bool :=
  !isCapture p a && okMove p a && next (applyMove p a)

def reply (p : Position) (second : List Move) (d : Move) : Bool :=
  let q := applyMove p d
  (second.any fun a => answer q a onlyTrades) || !okMove p d

def test (p : Position) (first : Move) (second : List Move) : Bool :=
  quiet p && (attacks p).all fun d =>
    answer (applyMove p d) first (fun q => quiet q && (attacks q).all (reply q second)) ||
    !okMove p d

def afterC3 := applyMove initialPosition ⟨c2, c3, none⟩
def returns : List Move := [⟨f3, g1, none⟩, ⟨d1, a4, none⟩, ⟨c3, c4, none⟩]

end SolveChess.Tempo.Price
