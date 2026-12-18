/-!
# Basic Chess Types and Board Representation

Core data structures for 2023 FIDE chess: colors, pieces, board squares,
board state, castling rights, positions, moves, and the standard starting position.
-/

namespace SolveChess

/-- The two players in chess. -/
inductive Color where
  | white
  | black
  deriving DecidableEq, Repr

namespace Color

def opponent : Color → Color
  | .white => .black
  | .black => .white

@[simp] theorem opponent_opponent (c : Color) : c.opponent.opponent = c := by
  cases c <;> rfl

@[simp] theorem opponent_ne_self (c : Color) : c.opponent ≠ c := by
  cases c <;> decide

@[simp] theorem self_ne_opponent (c : Color) : c ≠ c.opponent := by
  cases c <;> decide

end Color

/-- The six chess piece kinds. -/
inductive PieceKind where
  | king
  | queen
  | rook
  | bishop
  | knight
  | pawn
  deriving DecidableEq, Repr

/-- The four piece kinds a pawn may promote to (FIDE Art. 3.7.3.3). -/
inductive PromotionPiece where
  | queen
  | rook
  | bishop
  | knight
  deriving DecidableEq, Repr

namespace PromotionPiece

def toPieceKind : PromotionPiece → PieceKind
  | .queen => .queen
  | .rook => .rook
  | .bishop => .bishop
  | .knight => .knight

def all : List PromotionPiece := [.queen, .rook, .bishop, .knight]

theorem mem_all (p : PromotionPiece) : p ∈ all := by
  cases p <;> simp [all]

theorem toPieceKind_ne_pawn (p : PromotionPiece) : p.toPieceKind ≠ .pawn := by
  cases p <;> decide

theorem toPieceKind_ne_king (p : PromotionPiece) : p.toPieceKind ≠ .king := by
  cases p <;> decide

end PromotionPiece

/-- A chess piece: a color and a piece kind. -/
structure Piece where
  color : Color
  kind : PieceKind
  deriving DecidableEq, Repr

/-- A square on the 8×8 chessboard.
    `file = 0..7` corresponds to files `a..h`.
    `rank = 0..7` corresponds to ranks `1..8`. -/
structure Square where
  file : Fin 8
  rank : Fin 8
  deriving DecidableEq, Repr

namespace Square

/-- All 8 coordinates in `Fin 8`. -/
def allCoords : List (Fin 8) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩,
   ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩]

theorem mem_allCoords (i : Fin 8) : i ∈ allCoords := by
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ =>
    simp [allCoords]

theorem nodup_allCoords : allCoords.Nodup := by
  decide

/-- All 64 squares on the chessboard, in deterministic order without duplicates. -/
def all : List Square :=
  allCoords.flatMap fun r => allCoords.map fun f => ⟨f, r⟩

theorem mem_all (sq : Square) : sq ∈ all := by
  rcases sq with ⟨f, r⟩
  simp [all, mem_allCoords]

theorem nodup_all : all.Nodup := by
  decide

/-- Construct a square from integer coordinates if they lie on the 8×8 board. -/
def ofInt? (f r : Int) : Option Square :=
  if hf : 0 ≤ f ∧ f < 8 then
    if hr : 0 ≤ r ∧ r < 8 then
      some ⟨⟨f.toNat, by omega⟩, ⟨r.toNat, by omega⟩⟩
    else none
  else none

/-- File difference `to.file - from.file` as a signed integer. -/
def fileDiff (fromSq toSq : Square) : Int :=
  (toSq.file.val : Int) - (fromSq.file.val : Int)

/-- Rank difference `to.rank - from.rank` as a signed integer. -/
def rankDiff (fromSq toSq : Square) : Int :=
  (toSq.rank.val : Int) - (fromSq.rank.val : Int)

-- Standard algebraic square constants used in rules and examples.
def a1 : Square := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
def b1 : Square := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
def c1 : Square := ⟨⟨2, by decide⟩, ⟨0, by decide⟩⟩
def d1 : Square := ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩
def e1 : Square := ⟨⟨4, by decide⟩, ⟨0, by decide⟩⟩
def f1 : Square := ⟨⟨5, by decide⟩, ⟨0, by decide⟩⟩
def g1 : Square := ⟨⟨6, by decide⟩, ⟨0, by decide⟩⟩
def h1 : Square := ⟨⟨7, by decide⟩, ⟨0, by decide⟩⟩

def a2 : Square := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
def b2 : Square := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
def c2 : Square := ⟨⟨2, by decide⟩, ⟨1, by decide⟩⟩
def d2 : Square := ⟨⟨3, by decide⟩, ⟨1, by decide⟩⟩
def e2 : Square := ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩
def f2 : Square := ⟨⟨5, by decide⟩, ⟨1, by decide⟩⟩
def g2 : Square := ⟨⟨6, by decide⟩, ⟨1, by decide⟩⟩
def h2 : Square := ⟨⟨7, by decide⟩, ⟨1, by decide⟩⟩

def a3 : Square := ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
def b3 : Square := ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩
def c3 : Square := ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩
def d3 : Square := ⟨⟨3, by decide⟩, ⟨2, by decide⟩⟩
def e3 : Square := ⟨⟨4, by decide⟩, ⟨2, by decide⟩⟩
def f3 : Square := ⟨⟨5, by decide⟩, ⟨2, by decide⟩⟩
def g3 : Square := ⟨⟨6, by decide⟩, ⟨2, by decide⟩⟩
def h3 : Square := ⟨⟨7, by decide⟩, ⟨2, by decide⟩⟩

def a4 : Square := ⟨⟨0, by decide⟩, ⟨3, by decide⟩⟩
def b4 : Square := ⟨⟨1, by decide⟩, ⟨3, by decide⟩⟩
def c4 : Square := ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩
def d4 : Square := ⟨⟨3, by decide⟩, ⟨3, by decide⟩⟩
def e4 : Square := ⟨⟨4, by decide⟩, ⟨3, by decide⟩⟩
def f4 : Square := ⟨⟨5, by decide⟩, ⟨3, by decide⟩⟩
def g4 : Square := ⟨⟨6, by decide⟩, ⟨3, by decide⟩⟩
def h4 : Square := ⟨⟨7, by decide⟩, ⟨3, by decide⟩⟩

def a5 : Square := ⟨⟨0, by decide⟩, ⟨4, by decide⟩⟩
def b5 : Square := ⟨⟨1, by decide⟩, ⟨4, by decide⟩⟩
def c5 : Square := ⟨⟨2, by decide⟩, ⟨4, by decide⟩⟩
def d5 : Square := ⟨⟨3, by decide⟩, ⟨4, by decide⟩⟩
def e5 : Square := ⟨⟨4, by decide⟩, ⟨4, by decide⟩⟩
def f5 : Square := ⟨⟨5, by decide⟩, ⟨4, by decide⟩⟩
def g5 : Square := ⟨⟨6, by decide⟩, ⟨4, by decide⟩⟩
def h5 : Square := ⟨⟨7, by decide⟩, ⟨4, by decide⟩⟩

def a6 : Square := ⟨⟨0, by decide⟩, ⟨5, by decide⟩⟩
def b6 : Square := ⟨⟨1, by decide⟩, ⟨5, by decide⟩⟩
def c6 : Square := ⟨⟨2, by decide⟩, ⟨5, by decide⟩⟩
def d6 : Square := ⟨⟨3, by decide⟩, ⟨5, by decide⟩⟩
def e6 : Square := ⟨⟨4, by decide⟩, ⟨5, by decide⟩⟩
def f6 : Square := ⟨⟨5, by decide⟩, ⟨5, by decide⟩⟩
def g6 : Square := ⟨⟨6, by decide⟩, ⟨5, by decide⟩⟩
def h6 : Square := ⟨⟨7, by decide⟩, ⟨5, by decide⟩⟩

def a7 : Square := ⟨⟨0, by decide⟩, ⟨6, by decide⟩⟩
def b7 : Square := ⟨⟨1, by decide⟩, ⟨6, by decide⟩⟩
def c7 : Square := ⟨⟨2, by decide⟩, ⟨6, by decide⟩⟩
def d7 : Square := ⟨⟨3, by decide⟩, ⟨6, by decide⟩⟩
def e7 : Square := ⟨⟨4, by decide⟩, ⟨6, by decide⟩⟩
def f7 : Square := ⟨⟨5, by decide⟩, ⟨6, by decide⟩⟩
def g7 : Square := ⟨⟨6, by decide⟩, ⟨6, by decide⟩⟩
def h7 : Square := ⟨⟨7, by decide⟩, ⟨6, by decide⟩⟩

def a8 : Square := ⟨⟨0, by decide⟩, ⟨7, by decide⟩⟩
def b8 : Square := ⟨⟨1, by decide⟩, ⟨7, by decide⟩⟩
def c8 : Square := ⟨⟨2, by decide⟩, ⟨7, by decide⟩⟩
def d8 : Square := ⟨⟨3, by decide⟩, ⟨7, by decide⟩⟩
def e8 : Square := ⟨⟨4, by decide⟩, ⟨7, by decide⟩⟩
def f8 : Square := ⟨⟨5, by decide⟩, ⟨7, by decide⟩⟩
def g8 : Square := ⟨⟨6, by decide⟩, ⟨7, by decide⟩⟩
def h8 : Square := ⟨⟨7, by decide⟩, ⟨7, by decide⟩⟩

end Square

/-- Decidability of universal and existential quantifiers over the 64 squares,
    factored by `Fin 8 × Fin 8` to keep kernel reduction shallow. -/
instance decidableForallSquare (p : Square → Prop) [DecidablePred p] :
    Decidable (∀ sq : Square, p sq) :=
  decidable_of_iff (∀ r : Fin 8, ∀ f : Fin 8, p ⟨f, r⟩)
    ⟨fun h ⟨f, r⟩ => h r f, fun h r f => h ⟨f, r⟩⟩

instance decidableExistsSquare (p : Square → Prop) [DecidablePred p] :
    Decidable (∃ sq : Square, p sq) :=
  decidable_of_iff (∃ r : Fin 8, ∃ f : Fin 8, p ⟨f, r⟩)
    ⟨fun ⟨r, f, h⟩ => ⟨⟨f, r⟩, h⟩, fun ⟨⟨f, r⟩, h⟩ => ⟨r, f, h⟩⟩

/-- A board maps each square to the piece occupying it, if any. -/
structure Board where
  /-- Wrapping the lookup function lets compiled code evaluate a move once.
      A function alias can defer the move until every subsequent lookup. -/
  get : Square → Option Piece

instance : CoeFun Board (fun _ => Square → Option Piece) := ⟨Board.get⟩

namespace Board

@[ext] theorem ext {a b : Board} (h : ∀ sq, a sq = b sq) : a = b := by
  cases a
  cases b
  exact congrArg Board.mk (funext h)

def empty : Board := ⟨fun _ => none⟩

/-- Update the contents of a single square on the board. -/
def set (b : Board) (sq : Square) (p : Option Piece) : Board :=
  ⟨fun s => if s = sq then p else b s⟩

@[simp] theorem set_same (b : Board) (sq : Square) (p : Option Piece) :
    b.set sq p sq = p := by
  simp [set]

@[simp] theorem set_ne (b : Board) {sq s : Square} (p : Option Piece) (h : s ≠ sq) :
    b.set sq p s = b s := by
  simp [set, h]

/-- Decidable equality on boards, checking all 64 squares. -/
instance : DecidableEq Board := fun b₁ b₂ =>
  if h : ∀ sq : Square, b₁ sq = b₂ sq then
    isTrue (Board.ext h)
  else
    isFalse fun heq => h (fun sq => congrArg (fun b : Board => b sq) heq)

/-- The standard back-rank piece arrangement (files a..h). -/
def backRankKind (f : Fin 8) : PieceKind :=
  match f.val with
  | 0 => .rook
  | 1 => .knight
  | 2 => .bishop
  | 3 => .queen
  | 4 => .king
  | 5 => .bishop
  | 6 => .knight
  | _ => .rook

/-- The standard starting board layout (FIDE Art. 2.3). -/
def initial : Board := Board.mk fun sq =>
  match sq.rank.val with
  | 0 => some ⟨.white, backRankKind sq.file⟩
  | 1 => some ⟨.white, .pawn⟩
  | 6 => some ⟨.black, .pawn⟩
  | 7 => some ⟨.black, backRankKind sq.file⟩
  | _ => none

end Board

/-- Remaining castling rights for both sides.
    A right is permanently lost once the corresponding king or rook moves
    from (or is captured on) its starting square (FIDE Art. 3.8.2.1). -/
structure CastlingRights where
  whiteKingSide : Bool
  whiteQueenSide : Bool
  blackKingSide : Bool
  blackQueenSide : Bool
  deriving DecidableEq, Repr

namespace CastlingRights

def all : CastlingRights :=
  { whiteKingSide := true
    whiteQueenSide := true
    blackKingSide := true
    blackQueenSide := true }

def none : CastlingRights :=
  { whiteKingSide := false
    whiteQueenSide := false
    blackKingSide := false
    blackQueenSide := false }

end CastlingRights

/-- A chess position without move-history counters:
    board placement, side to move, castling rights, and potential en passant target square. -/
structure Position where
  board : Board
  sideToMove : Color
  castling : CastlingRights
  /-- If the previous move was a two-square pawn advance, `some sq` is the square
      the pawn passed over (e.g. `e3` after `1. e4`). Otherwise `none`. -/
  enPassant : Option Square
  deriving DecidableEq

/-- The standard starting position, with White to move and all castling rights intact. -/
def initialPosition : Position where
  board := Board.initial
  sideToMove := .white
  castling := CastlingRights.all
  enPassant := none

/-- A chess move specified by origin square, destination square, and optional promotion piece.
    Castling is represented by the king's move (`e1→g1`, `e1→c1`, `e8→g8`, `e8→c8`).
    En passant is represented by the capturing pawn moving diagonally to the target square. -/
structure Move where
  fromSq : Square
  toSq : Square
  promotion : Option PromotionPiece := none
  deriving DecidableEq, Repr

namespace Move

/-- All possible `Option PromotionPiece` values. -/
def allPromotions : List (Option PromotionPiece) :=
  [none, some .queen, some .rook, some .bishop, some .knight]

theorem mem_allPromotions (p : Option PromotionPiece) : p ∈ allPromotions := by
  cases p with
  | none => simp [allPromotions]
  | some pk => cases pk <;> simp [allPromotions]

end Move

end SolveChess
