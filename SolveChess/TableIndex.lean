import SolveChess.BoundTable
import Std.Data.HashMap

/-! # A hash index for tables

The index maps a hash of the repetition key to a row number. `Table.find?`
accepts a row only when its key matches, so nothing here needs a proof.
Two keys with the same hash would lose one entry and the table check
would then fail.
-/

namespace SolveChess.Bounds

def squareIndex (s : Square) : Nat := s.rank.val * 8 + s.file.val

def pieceCode : Option Piece → UInt64
  | none => 0
  | some ⟨color, kind⟩ =>
    (match color with | .white => 1 | .black => 7) +
    (match kind with
      | .king => 0 | .queen => 1 | .rook => 2 | .bishop => 3 | .knight => 4 | .pawn => 5)

@[inline] def mix (h x : UInt64) : UInt64 :=
  let y := (h ^^^ x) * 0x100000001b3
  y ^^^ (y >>> 31)

/-- Hash the board, turn, effective castling rights and en passant target. -/
def keyHash (k : PositionKey) : UInt64 :=
  let board := Square.all.foldl (fun h sq => mix h (pieceCode (k.board sq))) 0xcbf29ce484222325
  let turn : UInt64 := match k.sideToMove with | .white => 1 | .black => 2
  let rights : UInt64 :=
    (if k.castling.whiteKingSide then 1 else 0) + (if k.castling.whiteQueenSide then 2 else 0) +
    (if k.castling.blackKingSide then 4 else 0) + (if k.castling.blackQueenSide then 8 else 0)
  let target : UInt64 := match k.effectiveEnPassant with
    | none => 0
    | some sq => (squareIndex sq).toUInt64 + 1
  mix (mix (mix board turn) rights) target

/-- Row numbers by key hash. -/
def hashIndex (entries : Array Entry) : Std.HashMap UInt64 Nat := Id.run do
  let mut map : Std.HashMap UInt64 Nat := Std.HashMap.emptyWithCapacity entries.size
  for h : i in [0:entries.size] do
    map := map.insert (keyHash (positionKey entries[i].position)) i
  return map

/-- A table with constant-time lookups. -/
def Table.hashed (entries : Array Entry) : Table :=
  let map := hashIndex entries
  { entries, slot := fun key => map.get? (keyHash key) }

end SolveChess.Bounds
