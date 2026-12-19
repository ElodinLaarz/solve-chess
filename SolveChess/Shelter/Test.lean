import SolveChess.Shelter.Motion

/-! # A playable defense through the fourth attacking move

Check the mask once before the third attack. Most moves can only
erase a piece and put it on a square the mask accepts. If this shortcut
fails, verify the actual reply and all final attacks directly.
-/

namespace SolveChess.Shelter

open Horizon Square

def matchesBoard (c : Color) (b : Board) : Bool :=
  Square.all.all fun s =>
    (ready c s).accepts c (b s) && (s == home c || b s != some ⟨c.opponent, .king⟩)

def preserves (c : Color) (p : Position) (m : Move) : Bool :=
  match ready c m.toSq with
  | .free => true
  | .fixed _ => false
  | cell => (p.board m.fromSq).any fun x => cell.accepts c (some ⟨c, arrival m x.kind⟩)

/-- Find the disrupted square and try a recapture. This is only a
    proposal. The slow branch verifies it even if the mask was broken
    before the last attack. -/
def reply (c : Color) (p : Position) : Move :=
  if matchesBoard c p.board then flank c else
  match Square.all.find? fun s => !(ready c s).accepts c (p.board s) with
  | none => shuttle p
  | some t =>
    match answer c t with
    | .take src _ =>
      if src = (flank c).toSq then ⟨home c, t, none⟩ else ⟨src, t, none⟩
    | _ => shuttle p

def third (c : Color) (p : Position) : Bool :=
  let intact := p.enPassant.isNone && matchesBoard c p.board
  p.sideToMove == c && (attacks p).all fun m =>
    (intact && preserves c p m) || test c (reply c) 2 (applyMove p m)

/-- White begins with a tempo move when defending. For the next two
    replies each defender sends the knight out and back. -/
def start (p : Position) : Move :=
  if p.sideToMove == .white && p.board a2 == some ⟨.white, .pawn⟩ then ⟨a2, a3, none⟩
  else shuttle p

def route (c : Color) : Nat → Position → Bool
  | 0, p => third c p
  | n + 1, p =>
    if p.sideToMove = c then (attacks p).all fun m => route c n (applyMove p m)
    else okMove p (start p) && route c n (applyMove p (start p))

end SolveChess.Shelter
