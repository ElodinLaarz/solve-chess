import SolveChess.Bounds

/-! # A side with only a king never wins

A king that attacks the opposing king is attacked by it in turn. A side
with no other piece therefore cannot give check after a legal move of its
own, and no legal move by either side gives it another piece. The bound
is zero at every clock.

Nothing here assumes a reachable position. The board may hold several
kings of one color, adjacent kings or no king at all.
-/

namespace SolveChess.Bounds

open Frozen

/-- `c` has no piece except kings. -/
def OnlyKing (c : Color) (board : Board) : Prop :=
  ∀ sq piece, board sq = some piece → piece.color = c → piece.kind = .king

/-- The test is written out by hand so that `loneKing` needs no axioms. -/
instance (c : Color) (board : Board) : Decidable (OnlyKing c board) :=
  decidable_of_iff
    (∀ sq, (board sq).all (fun piece => decide (piece.color = c → piece.kind = .king)) = true)
    ⟨fun h sq piece eq => of_decide_eq_true (by have := h sq; rwa [eq] at this),
     fun h sq => by
      cases eq : board sq with
      | none => rfl
      | some piece => exact decide_eq_true (h sq piece eq)⟩

/-- Emptying a square adds no piece. -/
theorem OnlyKing.clear {c : Color} {board : Board} (only : OnlyKing c board) (sq : Square) :
    OnlyKing c (board.set sq none) := by
  intro s piece hs col
  by_cases eq : s = sq
  · subst eq
    rw [Board.set_same] at hs
    contradiction
  · rw [Board.set_ne _ _ eq] at hs
    exact only s piece hs col

/-- A new piece is harmless if it is a king or belongs to the other side. -/
theorem OnlyKing.put {c : Color} {board : Board} (only : OnlyKing c board) (sq : Square)
    {new : Piece} (king : new.color = c → new.kind = .king) :
    OnlyKing c (board.set sq (some new)) := by
  intro s piece hs col
  by_cases eq : s = sq
  · subst eq
    rw [Board.set_same] at hs
    cases hs
    exact king col
  · rw [Board.set_ne _ _ eq] at hs
    exact only s piece hs col

/-- Castling needs a rook of the moving side. The destination names that side. -/
private theorem castle_rook {pos : Position} {m : Move} (castle : IsCastleMove pos m) :
    ∃ sq, pos.board sq = some ⟨pos.sideToMove, .rook⟩ ∧
      (pos.sideToMove = .white ∧ (m.toSq = Square.g1 ∨ m.toSq = Square.c1) ∨
        pos.sideToMove = .black ∧ (m.toSq = Square.g8 ∨ m.toSq = Square.c8)) := by
  obtain ⟨-, ways⟩ := castle
  cases side : pos.sideToMove <;>
    simp only [side, effectiveCastling, decide_eq_true_eq] at ways <;>
    rcases ways with ⟨⟨-, -, rook⟩, -, to, -⟩ | ⟨⟨-, -, rook⟩, -, to, -⟩
  · exact ⟨_, rook, .inl ⟨rfl, .inl to⟩⟩
  · exact ⟨_, rook, .inl ⟨rfl, .inr to⟩⟩
  · exact ⟨_, rook, .inr ⟨rfl, .inl to⟩⟩
  · exact ⟨_, rook, .inr ⟨rfl, .inr to⟩⟩

/-- No legal move of either side gives `c` a second kind of piece. A king
    does not promote, and castling would need a rook that `c` lacks. -/
theorem OnlyKing.step {c : Color} {pos : Position} {m : Move}
    (only : OnlyKing c pos.board) (legal : IsLegalMove pos m) :
    OnlyKing c (applyMove pos m).board := by
  obtain ⟨⟨-, -, spec⟩, -⟩ := legal
  show OnlyKing c (applyBoard pos.board m)
  unfold applyBoard
  cases src : pos.board m.fromSq with
  | none => simp [src] at spec
  | some piece =>
    simp only [src] at spec
    obtain ⟨-, kindSpec⟩ := spec
    have moved : piece.color = c → piece.kind = .king := only _ _ src
    dsimp only
    split
    · rename_i far
      have castle : IsCastleMove pos m := by
        simp only [far.1] at kindSpec
        rcases kindSpec with ⟨-, att⟩ | castle
        · have two := far.2
          simp only [PieceAttacks, far.1] at att
          omega
        · exact castle
      obtain ⟨sq, rook, dest⟩ := castle_rook castle
      have other : pos.sideToMove ≠ c := fun eq => nomatch only sq _ rook eq
      rcases dest with ⟨side, to | to⟩ | ⟨side, to | to⟩ <;>
        simp +decide only [to, ↓reduceIte] <;>
        exact (((only.clear _).put _ moved).clear _).put _ (fun eq => absurd (side.trans eq) other)
    · split
      · exact ((only.clear _).clear _).put _ moved
      · refine (only.clear _).put _ (fun col => ?_)
        have king : piece.kind = .king := moved col
        have plain : m.promotion = none := by
          simp only [king] at kindSpec
          rcases kindSpec with ⟨plain, -⟩ | ⟨plain, -⟩ <;> exact plain
        rw [plain]
        exact king

/-- Two kings attack each other or neither attacks. -/
private theorem kingAttacks_symm (board : Board) (c₁ c₂ : Color) (s₁ s₂ : Square) :
    PieceAttacks board ⟨c₁, .king⟩ s₁ s₂ → PieceAttacks board ⟨c₂, .king⟩ s₂ s₁ := by
  rintro ⟨ne, df, dr⟩
  refine ⟨Ne.symm ne, ?_, ?_⟩ <;> simp only [Square.fileDiff, Square.rankDiff] at df dr ⊢ <;> omega

/-- A lone king cannot give check without standing in check itself. -/
theorem OnlyKing.no_check {c : Color} {board : Board} (only : OnlyKing c board)
    (safe : ¬ InCheck board c) : ¬ InCheck board c.opponent := by
  rintro ⟨target, king, attacker, att⟩
  cases src : board attacker with
  | none => simp [src] at att
  | some piece =>
    simp only [src, Color.opponent_opponent] at att
    obtain ⟨col, att⟩ := att
    have kind := only attacker piece src col
    obtain rfl : piece = ⟨c, .king⟩ := by
      cases piece
      cases col
      cases kind
      rfl
    refine safe ⟨attacker, src, target, ?_⟩
    rw [king]
    exact ⟨rfl, kingAttacks_symm _ _ _ _ _ att⟩

/-- A side with only a king never wins: the bound is zero at every clock. -/
def loneKing (c : Color) : Upper := fun p => if OnlyKing c p.board then 0 else 150

/-- info: 'SolveChess.Bounds.loneKing' does not depend on any axioms -/
#guard_msgs in
#print axioms loneKing

theorem loneKing_eq_zero {c : Color} {p : Position} (only : OnlyKing c p.board) :
    loneKing c p = 0 := if_pos only

theorem loneKing_respects (c : Color) : Respects (loneKing c) := by
  intro p q eq
  have board : p.board = q.board := congrArg PositionKey.board eq
  simp only [loneKing, board]

/-- The defender may play any legal move. The attacker's own move cannot
    mate, because the check would leave its king in check. -/
theorem loneKing_ok (b : Blocked) (c : Color) (p : Position) : UpperOK b c (loneKing c) p := by
  by_cases only : OnlyKing c p.board
  · by_cases legal : HasLegalMove p
    · have stops (m : Move) (hm : IsLegalMove p m) (nm : ¬ Mate c (applyMove p m)) :
          Stops b c (loneKing c) p m := by
        refine ⟨.inr ?_, nm⟩
        rw [loneKing_eq_zero (only.step hm)]
        split
        · rfl
        · exact .inr (Nat.zero_le _)
      refine .inr (.inr (.inr (.inr ?_)))
      split
      · rename_i side
        subst side
        exact fun m hm => stops m hm (fun mate => (only.step hm).no_check hm.2 mate.1.1)
      · rename_i side
        obtain ⟨m, hm⟩ := legal
        exact ⟨m, hm, stops m hm
          (fun mate => side ((Color.opponent_opponent _).symm.trans mate.2))⟩
    · exact .inr (.inr (.inl legal))
  · exact .inl (Nat.le_of_eq (if_neg only).symm)

/-- The search fails at every clock and for every set of blocked keys. -/
theorem loneKing_never_wins {b : Blocked} {c : Color} {p : Position} (k : Nat)
    (only : OnlyKing c p.board) (nm : ¬ Mate c p) : wins b c p k = false :=
  upper_sound b c (loneKing_ok b c)
    (Nat.le_trans (Nat.le_of_eq (loneKing_eq_zero only)) (Nat.zero_le k)) nm

end SolveChess.Bounds
