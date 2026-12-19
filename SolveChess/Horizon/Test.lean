import SolveChess.Support

/-! # Checking a defense through a finite number of plies

The attacker gets every pseudo-legal move. This superset saves testing
the attacker's king after every move. The defense must give an actual
legal reply. At the horizon we still rule out mate, including on the
very last move.
-/

namespace SolveChess.Horizon

open Frozen Square

/-- The trial policy alternates the king's knight between two squares.
    The test rejects the policy if either square becomes unavailable. -/
def shuttle (p : Position) : Move :=
  let (src, dst) := if p.sideToMove = .white then (g1, f3) else (g8, f6)
  if p.board src == some ⟨p.sideToMove, .knight⟩ then ⟨src, dst, none⟩
  else ⟨dst, src, none⟩

def attacks (p : Position) : List Move := Square.all.flatMap (Sparse.pseudo p)

def noMate (c : Color) (p : Position) : Bool :=
  p.sideToMove == c || !Fast.fastInCheck p.board p.sideToMove || !(fastLegalMoves p).isEmpty

def okMove (p : Position) (m : Move) : Bool :=
  decide (IsPseudoLegalMove p m) && !Fast.fastInCheck (applyBoard p.board m) p.sideToMove

open Fast

/-- Every neighboring square has a defending piece and no attacking
    knight is one jump away. Here `c` is the attacking color. -/
def ring (b : Board) (c : Color) (k : Square) : Bool :=
  (kingSquares k).all (fun s => (b s).any fun x => x.color != c) &&
  (knightSquares k).all (fun s => b s != some ⟨c, .knight⟩)

def home (c : Color) : Square :=
  if c = .white then e8 else e1

/-- All defending kings must lie on the indicated square. -/
def covered (p : Position) (k : Square) : Bool :=
  let c := p.sideToMove
  ring p.board c k &&
    Square.all.all (fun s => s == k || p.board s != some ⟨c.opponent, .king⟩)

/-- Skip a full attack scan when a normal move cannot breach the ring
    or bring a knight into checking range. Castling and en passant
    always fall back to the full test. -/
def quiet (p : Position) (k : Square) (m : Move) : Bool :=
  let b := p.board
  match b m.fromSq with
  | none => false
  | some x =>
    !decide (x.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2) &&
    !decide (x.kind = .pawn ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 1 ∧ b m.toSq = none) &&
    !(kingSquares k).contains m.toSq &&
    (!(knightSquares k).contains m.toSq || (x.kind != .knight && m.promotion.isNone))

/-- The home square is a hint. If coverage fails, test every child. -/
def last (p : Position) : Bool :=
  let c := p.sideToMove
  let k := home c
  let closed := covered p k
  (attacks p).all fun m => (closed && quiet p k m) || noMate c (applyMove p m)

def test (c : Color) (d : Position → Move) : Nat → Position → Bool
  | 0, p => noMate c p
  | n + 1, p =>
    if p.sideToMove = c then
      if n = 0 then last p else (attacks p).all fun m => test c d n (applyMove p m)
    else okMove p (d p) && test c d n (applyMove p (d p))

end SolveChess.Horizon
