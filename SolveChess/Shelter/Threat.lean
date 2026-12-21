import SolveChess.Shelter.Sound

/-! # Two attacking turns against an unthreatened shelter

Look back from the few squares that matter. A fixed piece must be
safe from capture, a knight must not be able to jump to either
forbidden square and the opposing king must not reach the landing
square. The defender can then play the same reply against every move.
-/

namespace SolveChess.Shelter

open Fast Horizon

variable {c : Color} {p : Position} {m : Move} {t : Square} {k : PieceKind}

def clearAt (c : Color) (b : Board) (t : Square) : Bool :=
  match ready c t with
  | .fixed _ => (b t).isSome && !fastIsAttacked b c t
  | .noKnight =>
    t.rank != pawnPromoRank c &&
      (knightSquares t).all fun s => b s != some ⟨c, .knight⟩
  | .landing => (kingSquares t).all fun s => b s != some ⟨c, .king⟩
  | .free => true

def clear (c : Color) (b : Board) : Bool :=
  Square.all.all (clearAt c b)

private theorem no_promotion (side : p.sideToMove = c) (leg : IsLegalMove p m)
    (src : p.board m.fromSq = some ⟨c, k⟩) (normal : ¬ IsCastleMove p m)
    (far : m.toSq.rank ≠ pawnPromoRank c) : m.promotion = none := by
  have h := leg.1.2.2
  simp only [src] at h
  cases k with
  | pawn =>
    have pawn : IsPseudoLegalPawnMove p m := h.2
    rw [← side] at far
    exact Option.not_isSome_iff_eq_none.mp fun yes => far (pawn.2.1.mpr yes)
  | king => exact (h.2.resolve_right normal).1
  | _ => exact h.2.1

theorem clear_preserves (side : p.sideToMove = c) (leg : IsLegalMove p m)
    (normal : ¬ IsCastleMove p m) (ok : clearAt c p.board m.toSq = true) :
    preserves c p m = true := by
  obtain ⟨k, src⟩ := source side leg
  have h := leg.1.2.2
  simp only [src] at h
  unfold clearAt at ok
  unfold preserves
  cases rule : ready c m.toSq <;> rw [rule] at ok
  · simp only [Bool.and_eq_true, Option.isSome_iff_ne_none, Bool.not_eq_true',
      ← Bool.not_eq_true, fastIsAttacked_iff] at ok
    exact (ok.2 ⟨m.fromSq, by rw [src]; exact ⟨rfl, (capture side leg src ok.1).1⟩⟩).elim
  · simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at ok
    have ne : k ≠ .knight := by
      rintro rfl
      exact ok.2 _ (mem_knightSquares'.mpr h.2.2) src
    simp [src, arrival, no_promotion side leg src normal ok.1, Cell.accepts, ne]
  · simp only [List.all_eq_true, bne_iff_ne] at ok
    have ne : k ≠ .king := by
      rintro rfl
      exact ok _ (mem_kingSquares'.mpr (h.2.resolve_right normal).2) src
    have notKing : arrival m k ≠ .king := by
      unfold arrival
      split
      · exact PromotionPiece.toPieceKind_ne_king _
      · exact ne
    simp [src, Cell.accepts, notKing]

theorem unthreatened (side : p.sideToMove = c) (ep : p.enPassant = none)
    (before : matchesBoard c p.board = true) (free : clear c p.board = true) :
    Holds c (fun _ => flank c) 3 p := by
  rw [Holds, if_pos side]
  intro m leg
  have after : Fits c (applyMove p m).board (ready c) ∧ Located c (applyMove p m).board := by
    by_cases big : IsCastleMove p m
    · obtain ⟨fit, loc⟩ := matches_iff.mp before
      apply castle fit loc side big
      intro s rank
      have far : ∀ t ∈ Square.all, t.rank = pawnPromoRank c.opponent → ready c t = .free := by
        cases c <;> decide +kernel
      exact far _ (Square.mem_all _) rank
    have keep := clear_preserves side leg big
      (List.all_eq_true.mp free _ (Square.mem_all _))
    exact matches_iff.mp (preserves_sound side ep before keep leg)
  exact defend after.1 after.2 (by simp [applyMove, side])

end SolveChess.Shelter
