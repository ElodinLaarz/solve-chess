import SolveChess.Cells.Moves
import SolveChess.BoundRules

/-! # Defending every placement of the kings at once

A cell holds a background of pieces, the side to move, an en passant target
and a set of king placements. One entry of a `Replay.Tree` stores a cell.
The key describes the background and the value is the set.

`check` tests each cell with operations on whole sets. An attacker's move
must take every pair of the cell into a cell of the certificate. A defender
needs some move for each pair, and different pairs may use different moves.
`sound` turns an accepted certificate into valid upper bounds everywhere,
so `Bounds.defend` can play from it.

A set of pairs is a relation between the kings with exact material. It
cannot mix two boards into a third with other pawns.
-/

namespace SolveChess.Cells

open Bounds Frozen Replay Fast

abbrev Certificate := Tree

/-- The number of a cell. It is a position code with no kings and no
    castling rights. -/
def key (S : Board) (c : Color) (ep : Option Square) : Nat :=
  keyCode ⟨S, c, .none, ep⟩

/-- Whether side `a` has no piece in the background. -/
def gone (S : Board) (a : Color) : Bool :=
  (men S).all fun s => match S s with
    | some q => q.color != a
    | none => true

/-- The pairs held in one situation. With only a king the attacker can
    never win, so every pair is held. -/
def held (t : Certificate) (a : Color) (S : Board) (c : Color) (ep : Option Square) : Nat :=
  bif gone S a then full else (t.find (key S c ep)).getD 0

/-- Moves of a background piece worth testing. -/
def tries (q : Piece) (s : Square) : List Move :=
  match q.kind with
  | .pawn => pawnCandidates q.color s
  | _ => (aims q s).map fun t => ⟨s, t, none⟩

/-- Every move of the background that some pair of kings may allow,
    with the kind of the moving piece. -/
def moves (S : Board) (c : Color) (ep : Option Square) : List (PieceKind × Move) :=
  (men S).flatMap fun s => match S s with
    | some q => bif q.color == c then
        ((tries q s).filter fun m => decide (IsPseudoLegalMove (bare S c ep) m)).map (q.kind, ·)
      else []
    | none => []

/-- The pairs that rule a background move out. -/
def barred (S : Board) (c : Color) (k : PieceKind) (m : Move) : Nat :=
  touching (lane k m) ||| checked (after S m) c (men (after S m))

/-- The pairs for which side `c` has a legal en passant capture. -/
def passing (S : Board) (c : Color) (ep : Option Square) : Nat :=
  (enPassantCandidates (bare S c ep)).foldr (fun m X =>
    bif decide (IsPseudoLegalMove (bare S c ep) m) && decide (IsEnPassantMove (bare S c ep) m) then
      diff full (barred S c .pawn m) ||| X else X) 0

/-- The target square a double pawn step leaves behind. -/
def jumped (S : Board) (m : Move) : Option Square := (applyMove (bare S .white none) m).enPassant

/-- The pairs for which a move of the background arrives in a held cell.
    After a double step the cell depends on whether a capture en passant
    is legal, which depends on the kings. -/
def arrive (look : Board → Option Square → Nat) (S : Board) (c : Color) (m : Move) : Nat :=
  match jumped S m with
  | none => look (after S m) none
  | some e =>
    let can := passing (after S m) c.opponent (some e)
    (look (after S m) (some e) &&& can) ||| diff (look (after S m) none) can

/-- The king of color `c` captures something. -/
def grabs (look : Board → Option Square → Nat) (S : Board) (c : Color) : Nat :=
  (men S).foldr (fun s X => match S s with
    | some q => bif q.color == c.opponent then
        (at_ c s &&& diff (look (S.set s none) none)
          (checked (S.set s none) c (men (S.set s none)))) ||| X else X
    | none => X) 0

/-- The pairs from which side `c` has a legal move into `look`. -/
def reach (look : Board → Option Square → Nat) (S : Board) (c : Color) (ep : Option Square) : Nat :=
  around c (diff (look S none) (on c (men S) ||| checked S c (men S)) ||| grabs look S c) |||
    (moves S c ep).foldr (fun km X => diff (arrive look S c km.2) (barred S c km.1 km.2) ||| X) 0

/-- One cell with the defender to move. A pair with no legal move is fine
    when it is stalemate. That costlier test runs only if needed. -/
def answers (t : Certificate) (a : Color) (S : Board) (ep : Option Square) (X : Nat) : Bool :=
  let c := a.opponent
  let left := diff X (reach (fun B e => held t a B a e) S c ep)
  Nat.beq left 0 || (sub left (diff full (reach (fun _ _ => full) S c ep)) &&
    Nat.beq (left &&& checked S c (men S)) 0)

/-- One cell with the attacker to move. -/
def survives (t : Certificate) (a : Color) (S : Board) (ep : Option Square) (X : Nat) : Bool :=
  let look := fun B e => held t a B a.opponent e
  let N := around a X
  sub (diff N (on a (men S) ||| checked S a (men S))) (look S none) &&
  ((men S).all fun s => match S s with
    | some q => q.color == a || sub (diff (N &&& at_ a s)
        (checked (S.set s none) a (men (S.set s none)))) (look (S.set s none) none)
    | none => true) &&
  (moves S a ep).all fun km => sub (diff X (barred S a km.1 km.2)) (arrive look S a km.2)

def noKingB (S : Board) : Bool := (men S).all fun s => match S s with
  | some q => q.kind != .king
  | none => true

/-- Test one stored cell. -/
def cellOK (t : Certificate) (a : Color) (k X : Nat) : Bool :=
  let p := decode k
  let S := p.board.pack
  Nat.beq (key S p.sideToMove p.enPassant) k && noKingB S &&
    if p.sideToMove = a then survives t a S p.enPassant X else answers t a S p.enPassant X

def check (a : Color) (t : Certificate) : Bool := t.all (cellOK t a)

/-! ## Reading a position -/

def kingAt (B : Board) (c : Color) : Option Square :=
  Square.all.find? fun s => decide (B s = some ⟨c, .king⟩)

/-- Take both kings off the board. -/
def strip (B : Board) (K : Kings) : Board := (B.set (K .white) none).set (K .black) none

/-- Whether the certificate holds a position. -/
def covers (a : Color) (t : Certificate) (p : Position) : Bool :=
  match kingAt p.board .white, kingAt p.board .black with
  | some w, some b =>
    let K : Kings := fun | .white => w | .black => b
    let S := strip p.board K
    noKingB S && decide (effectiveCastling p = .none) &&
      mem (held t a S p.sideToMove (effectiveEnPassant p)) K
  | _, _ => false

/-- Zero on the positions of the certificate and the rule elsewhere. -/
def bound (a : Color) (rule : Upper) (t : Certificate) : Upper := fun p =>
  bif covers a t p then 0 else rule p

theorem respects (a : Color) {rule : Upper} (r : Respects rule) (t : Certificate) :
    Respects (bound a rule t) := by
  intro p q eq
  have board : p.board = q.board := congrArg PositionKey.board eq
  have turn : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  have rights : effectiveCastling p = effectiveCastling q := congrArg PositionKey.castling eq
  have target : effectiveEnPassant p = effectiveEnPassant q :=
    congrArg PositionKey.effectiveEnPassant eq
  simp only [bound, covers, board, turn, rights, target, r p q eq]

end SolveChess.Cells
