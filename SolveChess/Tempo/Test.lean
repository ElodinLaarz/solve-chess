import SolveChess.Entry.Pressure

/-! # A deadline for the first defensive capture

Here c is the player trying to avoid losing a piece. Only the other
side is restricted to the policy. Count plies including the capture.
The move tree requires at least one legal move on every turn.
-/

namespace SolveChess.Tempo

open Contact Entry Horizon Square

def plan (p : Position) : Move :=
  if p.sideToMove = .white then
    if p.board e2 == some ⟨.white, .pawn⟩ then ⟨e2, e3, none⟩ else ⟨d1, f3, none⟩
  else if p.board e7 == some ⟨.black, .pawn⟩ then ⟨e7, e6, none⟩
  else if p.board b5 == some ⟨.white, .knight⟩ then ⟨f8, c5, none⟩
  else ⟨d8, f6, none⟩

def shots (p : Position) : List Move :=
  if p.sideToMove = .white then
    [⟨f3, f7, none⟩, ⟨f3, b7, none⟩, ⟨f3, f6, none⟩, ⟨f3, f5, none⟩,
     ⟨f1, a6, none⟩, ⟨d1, h5, none⟩, ⟨f1, b5, none⟩]
  else
    [⟨f6, f2, none⟩, ⟨f6, f3, none⟩, ⟨f6, f4, none⟩, ⟨f6, f5, none⟩,
     ⟨g8, f6, none⟩, ⟨e8, d7, none⟩, ⟨f6, e6, none⟩, ⟨f8, d6, none⟩,
     ⟨e8, f7, none⟩, ⟨c5, f2, none⟩, ⟨c5, d4, none⟩, ⟨c5, g1, none⟩,
     ⟨d8, c7, none⟩, ⟨c5, d6, none⟩, ⟨c5, e3, none⟩, ⟨f8, a3, none⟩,
     ⟨f8, b4, none⟩, ⟨d8, h4, none⟩, ⟨d8, g5, none⟩, ⟨e6, d5, none⟩,
     ⟨b8, a6, none⟩, ⟨g8, h6, none⟩, ⟨e6, f5, none⟩, ⟨f8, c5, none⟩]

def hit (p : Position) : Bool :=
  (shots p).any fun m => isCapture p m && okMove p m

def test (c : Color) : Nat → Position → Bool
  | 0, _ => false
  | n+1, p =>
    if p.sideToMove = c then
      (attacks p).any (okMove p) &&
      (attacks p).all fun a =>
        ((!isCapture p a || (n == 1 && c == .white)) && test c n (applyMove p a)) || !okMove p a
    else hit p || (decide (0 < n) && okMove p (plan p) && test c n (applyMove p (plan p)))

end SolveChess.Tempo
