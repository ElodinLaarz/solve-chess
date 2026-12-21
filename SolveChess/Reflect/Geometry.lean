import SolveChess.Rules

/-! # Reverse ranks and exchange colors

Files stay fixed, so both kings retain their castling destinations
on the same wing. The side to move changes too.
-/

namespace SolveChess.Reflect

def sq (s : Square) : Square := ⟨s.file, s.rank.rev⟩
def piece (x : Piece) : Piece := ⟨x.color.opponent, x.kind⟩
def board (b : Board) : Board := ⟨fun s => (b (sq s)).map piece⟩
def rights (r : CastlingRights) : CastlingRights :=
  ⟨r.blackKingSide, r.blackQueenSide, r.whiteKingSide, r.whiteQueenSide⟩
def pos (p : Position) : Position :=
  ⟨board p.board, p.sideToMove.opponent, rights p.castling, p.enPassant.map sq⟩
def move (m : Move) : Move := ⟨sq m.fromSq, sq m.toSq, m.promotion⟩

variable {s t : Square} {c : Color} {b : Board} {x : Piece} {p : Position} {m : Move}

@[simp] theorem sq_sq (a : Square) : sq (sq a) = a := by simp [sq]
@[simp] theorem piece_piece (a : Piece) : piece (piece a) = a := by simp [piece]
@[simp] theorem get (a : Square) : board b (sq a) = (b a).map piece := by simp [board]
@[simp] theorem board_board (a : Board) : board (board a) = a := by
  apply Board.ext
  intro t
  change ((board a) (sq t)).map piece = a t
  rw [get]
  cases a t <;> simp
@[simp] theorem rights_rights (a : CastlingRights) : rights (rights a) = a := rfl
@[simp] theorem pos_pos (a : Position) : pos (pos a) = a := by
  cases a with
  | mk b c r e => cases e <;> simp [pos]
@[simp] theorem move_move (a : Move) : move (move a) = a := by simp [move]
@[simp] theorem sq_inj : sq s = sq t ↔ s = t :=
  ⟨fun h => by simpa using congrArg sq h, congrArg sq⟩
@[simp] theorem color_inj {d : Color} : c.opponent = d.opponent ↔ c = d :=
  ⟨fun h => by simpa using congrArg Color.opponent h, congrArg Color.opponent⟩

theorem exists_sq {P : Square → Prop} : (∃ a, P a) ↔ ∃ a, P (sq a) :=
  ⟨fun ⟨a, h⟩ => ⟨sq a, by simpa⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩

theorem exists_move {P : Move → Prop} : (∃ a, P a) ↔ ∃ a, P (move a) :=
  ⟨fun ⟨a, h⟩ => ⟨move a, by simpa⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩

theorem every_move {P : Move → Prop} : (∀ a, P a) ↔ ∀ a, P (move a) :=
  ⟨fun h a => h _, fun h a => by simpa using h (move a)⟩

theorem set (a : Square) (v : Option Piece) :
    board (b.set a v) = (board b).set (sq a) (v.map piece) := by
  apply Board.ext
  intro t
  have eq : sq t = a ↔ t = sq a := by rw [← sq_inj (s := t), sq_sq]
  simp only [board, Board.set, eq]
  split <;> rfl

theorem col (a d : Square) : Square.fileDiff (sq a) (sq d) = Square.fileDiff a d := rfl

theorem row (a d : Square) : Square.rankDiff (sq a) (sq d) = -Square.rankDiff a d := by
  simp only [sq, Square.rankDiff, Fin.val_rev]
  omega

private theorem coord (f r : Int) :
    Square.ofInt? f (7-r) = (Square.ofInt? f r).map sq := by
  unfold Square.ofInt?
  split
  · split <;> split
    · simp only [Option.map_some, sq, Option.some.injEq, Square.mk.injEq, true_and]
      apply Fin.ext
      simp only [Fin.val_rev]
      omega
    · omega
    · omega
    · rfl
  · rfl

theorem ray (a d : Square) (k : Nat) :
    raySquare? (sq a) (sq d) k = (raySquare? a d k).map sq := by
  have neg (x : Int) : stepSign (-x) = -stepSign x := by
    unfold stepSign
    split <;> split <;> first | omega | split <;> omega
  rw [raySquare?, col, row, neg, Int.mul_neg, raySquare?, ← coord]
  have flip : ((sq a).rank.val : Int) = 7 - (a.rank.val : Int) := by
    simp only [sq, Fin.val_rev]
    omega
  rw [flip, show (sq a).file = a.file from rfl]
  congr 1
  omega

theorem clear : PathClear (board b) (sq s) (sq t) ↔ PathClear b s t := by
  unfold PathClear
  dsimp only
  rw [col, row, Int.natAbs_neg]
  simp only [ray]
  apply forall_congr'
  intro k
  cases raySquare? s t k.val <;> simp

theorem direction (a : Color) : pawnDir a.opponent = -pawnDir a := by cases a <;> rfl

theorem attacks : PieceAttacks (board b) (piece x) (sq s) (sq t) ↔ PieceAttacks b x s t := by
  cases x with
  | mk side kind =>
    cases kind <;> simp [PieceAttacks, piece, col, row, clear, direction]

theorem attacked : IsAttacked (board b) c.opponent (sq t) ↔ IsAttacked b c t := by
  rw [IsAttacked, exists_sq, IsAttacked]
  apply exists_congr
  intro a
  rw [get]
  cases b a <;> simp [attacks, show ∀ x, (piece x).color = x.color.opponent from fun _ => rfl]

theorem has_piece {kind : PieceKind} :
    board b (sq s) = some ⟨c.opponent, kind⟩ ↔ b s = some ⟨c, kind⟩ := by
  rw [get]
  rcases b s with _ | ⟨_, _⟩ <;> simp [piece]

theorem check : InCheck (board b) c.opponent ↔ InCheck b c := by
  rw [InCheck, exists_sq, InCheck]
  simp only [has_piece, attacked]

end SolveChess.Reflect
