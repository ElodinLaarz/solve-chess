import SolveChess.CageBound

/-! # A queen and bishop net with a second possible king escape -/

namespace SolveChess.Cage.Queen

open Square

def pieces (c : Color) : List Piece :=
  [.queen,.rook,.bishop,.knight,.pawn].map (fun k => ⟨c,k⟩)

/-- At fixed squares record the background pieces. A singleton empty
    square is reserved for play or for an unobstructed checking line. -/
def required (branch : Bool) (s : Square) : Option (Option Piece) :=
  if [e2, d3, d4, f2, g3, e3, h4, e1].contains s then some none
  else if [c2, d2, e8, f7, d7].contains s then some (initialPosition.board s)
  else if s == c5 then some (some ⟨.black,.bishop⟩)
  else if s == d1 then some (if branch then none else some ⟨.white,.queen⟩)
  else if branch && [c1, f1].contains s then some (initialPosition.board s)
  else if branch && s == f3 then some (some ⟨.black,.knight⟩)
  else none

def core (branch : Bool) : Board := ⟨fun s => (required branch s).join⟩

/-- Outside the fixed squares, any other black officer or pawn is
    allowed. White pieces must leave the checking squares and Black's
    king alone, even after all optional blockers disappear. -/
def field (branch : Bool) (s : Square) : List (Option Piece) :=
  match required branch s with
  | some v => [v]
  | none =>
    let xs := if branch then [f2, d4, e8, e1] else [f2, d4, e8]
    none :: ((pieces .black) ++ ((pieces .white).filter fun p =>
      xs.all fun t => !decide (PieceAttacks (core branch) p s t))).map some

def plan (branch : Bool) : Plan :=
  ⟨field branch, .queen,
    [⟨e2,h4,f2⟩, ⟨d3,f2,d4⟩, ⟨e2,d4,f2⟩] ++ if branch then [⟨d1,f2,e1⟩] else []⟩

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem single : (plan false).check = true := by decide +kernel
theorem fork : (plan true).check = true := by decide +kernel

end SolveChess.Cage.Queen
