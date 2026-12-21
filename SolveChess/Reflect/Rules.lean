import SolveChess.Reflect.Geometry

/-! # Reflection preserves move legality and execution -/

namespace SolveChess.Reflect

open Square

variable {p : Position} {m : Move} {c : Color} {s t : Square} {b : Board}

private theorem sq_a1 : sq a1 = a8 := rfl
private theorem sq_a8 : sq a8 = a1 := rfl
private theorem sq_b1 : sq b1 = b8 := rfl
private theorem sq_b8 : sq b8 = b1 := rfl
private theorem sq_c1 : sq c1 = c8 := rfl
private theorem sq_c8 : sq c8 = c1 := rfl
private theorem sq_d1 : sq d1 = d8 := rfl
private theorem sq_d8 : sq d8 = d1 := rfl
private theorem sq_e1 : sq e1 = e8 := rfl
private theorem sq_e8 : sq e8 = e1 := rfl
private theorem sq_f1 : sq f1 = f8 := rfl
private theorem sq_f8 : sq f8 = f1 := rfl
private theorem sq_g1 : sq g1 = g8 := rfl
private theorem sq_g8 : sq g8 = g1 := rfl
private theorem sq_h1 : sq h1 = h8 := rfl
private theorem sq_h8 : sq h8 = h1 := rfl

private theorem white : Color.white.opponent = .black := rfl
private theorem black : Color.black.opponent = .white := rfl

private theorem eq_home : sq s = t ↔ s = sq t := by rw [← sq_inj (s := s) (t := sq t), sq_sq]

private theorem at_home {k : PieceKind} :
    board b s = some ⟨c, k⟩ ↔ b (sq s) = some ⟨c.opponent, k⟩ := by
  simpa only [sq_sq, Color.opponent_opponent] using
    (has_piece (s := sq s) (c := c.opponent) (b := b) (kind := k))

private theorem empty : board b s = none ↔ b (sq s) = none := by simp [board]

private theorem danger : IsAttacked (board b) c s ↔ IsAttacked b c.opponent (sq s) := by
  simpa only [sq_sq, Color.opponent_opponent] using
    (attacked (t := sq s) (c := c.opponent) (b := b))

theorem castle_rights (q : Position) : effectiveCastling (pos q) = rights (effectiveCastling q) := by
  simp only [effectiveCastling, pos, rights, at_home, white, black,
    sq_a1, sq_a8, sq_e1, sq_e8, sq_h1, sq_h8]

theorem castle : IsCastleMove (pos p) (move m) ↔ IsCastleMove p m := by
  unfold IsCastleMove
  rw [castle_rights]
  cases p with
  | mk b side r e =>
    cases side <;>
      simp only [pos, move, rights, eq_home, empty, danger, white, black,
        sq_b1, sq_b8, sq_c1, sq_c8, sq_d1, sq_d8,
        sq_e1, sq_e8, sq_f1, sq_f8, sq_g1, sq_g8]

private theorem mid (d : Color) : pawnDoubleMidRank d.opponent = (pawnDoubleMidRank d).rev := by
  cases d <;> rfl

private theorem start (d : Color) : pawnStartRank d.opponent = (pawnStartRank d).rev := by
  cases d <;> rfl

private theorem endRank (d : Color) : pawnPromoRank d.opponent = (pawnPromoRank d).rev := by
  cases d <;> rfl

private theorem passing (a : Option Square) : a.map sq = some (sq s) ↔ a = some s := by
  cases a <;> simp

theorem ep : IsEnPassantMove (pos p) (move m) ↔ IsEnPassantMove p m := by
  have cap : (⟨(sq m.toSq).file, (sq m.fromSq).rank⟩ : Square) =
      sq ⟨m.toSq.file, m.fromSq.rank⟩ := rfl
  have landing : (sq m.toSq).rank = m.toSq.rank.rev := rfl
  simp only [IsEnPassantMove, pos, move, cap, col, row, direction, mid, has_piece,
    passing, landing, Fin.rev_inj, Int.neg_inj]
  simp

theorem pawn : IsPseudoLegalPawnMove (pos p) (move m) ↔ IsPseudoLegalPawnMove p m := by
  unfold IsPseudoLegalPawnMove
  rw [ep]
  have step : (⟨(sq m.fromSq).file, pawnDoubleMidRank p.sideToMove.opponent⟩ : Square) =
      sq ⟨m.fromSq.file, pawnDoubleMidRank p.sideToMove⟩ := by rw [mid]; rfl
  have rank (s : Square) : (sq s).rank = s.rank.rev := rfl
  simp only [pos, move, step, has_piece, col, row, rank, endRank, start, direction,
    Fin.rev_inj, Int.mul_neg, Int.neg_inj]
  simp only [get, Option.map_eq_none_iff]
  cases p.board m.toSq <;>
    simp only [Option.map_none, Option.map_some, show ∀ v, (piece v).color = v.color.opponent from
      fun _ => rfl, show ∀ v, (piece v).kind = v.kind from fun _ => rfl, color_inj]

theorem pseudo : IsPseudoLegalMove (pos p) (move m) ↔ IsPseudoLegalMove p m := by
  have source : (pos p).board (move m).fromSq = (p.board m.fromSq).map piece := get _
  have dest : (pos p).board (move m).toSq = (p.board m.toSq).map piece := get _
  have turn : (pos p).sideToMove = p.sideToMove.opponent := rfl
  have kind (x : Piece) : (piece x).kind = x.kind := rfl
  have color (x : Piece) : (piece x).color = x.color.opponent := rfl
  unfold IsPseudoLegalMove
  dsimp only
  rw [source, dest]
  rcases p.board m.fromSq with _ | ⟨c, k⟩
  · simp
  cases k <;> cases p.board m.toSq <;>
    simp only [show (pos p).board = board p.board from rfl, Option.map_some, Option.map_none, turn, kind, color, color_inj, pawn, castle,
      show (move m).fromSq = sq m.fromSq from rfl, show (move m).toSq = sq m.toSq from rfl,
      show (move m).promotion = m.promotion from rfl, ne_eq, sq_inj, attacks]

private theorem updated (r : CastlingRights) :
    updateCastlingRights (rights r) (move m) = rights (updateCastlingRights r m) := by
  have ne (s t : Square) : (sq s != t) = (s != sq t) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, ne_eq, eq_home]
  simp only [updateCastlingRights, move, rights, ne,
    sq_a1, sq_a8, sq_e1, sq_e8, sq_h1, sq_h8]

theorem applied (b : Board) (a : Move) :
    applyBoard (board b) (move a) = board (applyBoard b a) := by
  rw [applyBoard, applyBoard]
  simp only [move, get, col]
  cases b a.fromSq with
  | none => rfl
  | some v =>
    simp only [Option.map_some, piece, Option.map_eq_none_iff]
    split
    · by_cases g : a.toSq = g1
      · simp +decide [g, set, sq_g1, sq_h1, sq_f1, piece, white]
      by_cases c : a.toSq = c1
      · simp +decide [c, set, sq_c1, sq_a1, sq_d1, piece, white]
      by_cases h : a.toSq = g8
      · simp +decide [h, set, sq_g8, sq_h8, sq_f8, piece, black]
      by_cases d : a.toSq = c8
      · simp +decide [d, set, sq_c8, sq_a8, sq_d8, piece, black]
      simp [eq_home, sq_g1, sq_g8, sq_c1, sq_c8, g, c, h, d, set, piece]
    · split <;> simp [set, piece, sq]

theorem apply_move (q : Position) (a : Move) :
    applyMove (pos q) (move a) = pos (applyMove q a) := by
  unfold applyMove
  rw [castle_rights, updated]
  rw [show (pos q).board = board q.board from rfl, applied]
  simp only [pos, move, get, row, Int.natAbs_neg]
  cases q.board a.fromSq with
  | none => rfl
  | some v =>
    simp only [Option.map_some, piece, mid]
    split <;> rfl

theorem legal : IsLegalMove (pos p) (move m) ↔ IsLegalMove p m := by
  rw [IsLegalMove, pseudo, apply_move, IsLegalMove]
  exact and_congr_right fun _ => not_congr check

theorem movable : HasLegalMove (pos p) ↔ HasLegalMove p := by
  rw [HasLegalMove, exists_move, HasLegalMove]
  simp only [legal]

theorem mate : IsCheckmate (pos p) ↔ IsCheckmate p := by
  rw [IsCheckmate, IsCheckmate, movable]
  exact and_congr check Iff.rfl

end SolveChess.Reflect
