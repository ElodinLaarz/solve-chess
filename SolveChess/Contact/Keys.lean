import SolveChess.Contact.Policy
import SolveChess.Contact.Count

/-! # Detecting a change of defense from the recorded history

A repetition key drops unusable castling rights and en passant targets.
The exact legal successors and the capture test on legal moves are
unchanged, so the key suffices to recognize this defense.
-/

namespace SolveChess.Contact

open Horizon Frozen

variable {c : Color} {p q : Position} {m : Move}

def restore (key : PositionKey) : Position :=
  ⟨key.board, key.sideToMove, key.castling, key.effectiveEnPassant⟩

private theorem rights (p : Position) :
    effectiveCastling (restore (positionKey p)) = effectiveCastling p := by
  simp [effectiveCastling, restore, positionKey]

private theorem target (p : Position) :
    effectiveEnPassant (restore (positionKey p)) = effectiveEnPassant p := by
  by_cases live : HasLegalEnPassant p
  · have some : HasLegalEnPassant (restore (positionKey p)) := by
      obtain ⟨a, legal, ep⟩ := live
      have same : effectiveEnPassant p = p.enPassant := if_pos ⟨a, legal, ep⟩
      refine ⟨a, ?_, ?_⟩
      · refine ⟨?_, legal.2⟩
        have spec := legal.1
        simpa [restore, positionKey, IsPseudoLegalMove, ep.1, IsPseudoLegalPawnMove,
          IsEnPassantMove, same] using spec
      · simpa [restore, positionKey, IsEnPassantMove, same] using ep
    rw [effectiveEnPassant, if_pos some]
    rfl
  · have none : effectiveEnPassant p = none := if_neg live
    rw [effectiveEnPassant]
    split <;> simp [restore, positionKey, none]

theorem key_restore (p : Position) :
    positionKey (restore (positionKey p)) = positionKey p := by
  rw [positionKey, rights, target]
  rfl

theorem capture_eq (key : positionKey p = positionKey q) (legal : IsLegalMove p m) :
    isCapture p m = isCapture q m := by
  have a := count_move legal
  have b := count_move ((isLegalMove_iff_of_positionKey_eq key m).mp legal)
  rw [applyMove_eq_of_positionKey_eq key, show p.board = q.board from
      congrArg PositionKey.board key] at a
  cases hp : isCapture p m <;> cases hq : isCapture q m <;>
    simp [hp, hq] at a b ⊢ <;> omega

private theorem reply_key (key : positionKey p = positionKey q) (h : CanReply c p) :
    CanReply c q := by
  obtain ⟨a, legal, ok⟩ := h
  refine ⟨a, (isLegalMove_iff_of_positionKey_eq key a).mp legal, ?_⟩
  rwa [← capture_eq key legal, ← applyMove_eq_of_positionKey_eq key]

theorem Active.key (key : positionKey p = positionKey q) (h : Active c p) : Active c q := by
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove key
  rw [Active, side] at h
  rw [Active]
  split at h <;> rename_i turn
  · rw [if_pos turn]
    intro a legal
    have leg := (isLegalMove_iff_of_positionKey_eq key a).mpr legal
    rw [← applyMove_eq_of_positionKey_eq key, ← capture_eq key leg]
    exact h a leg
  · rw [if_neg turn]
    exact reply_key key h

def canReply (c : Color) (p : Position) : Bool :=
  (fastLegalMoves p).any (good c p)

theorem canReply_iff : canReply c p = true ↔ CanReply c p := by
  simp [canReply, CanReply, List.any_eq_true, mem_fastLegalMoves_iff, good_iff]

theorem noMate_iff : noMate c p = true ↔ ¬ Mate c p := by
  refine ⟨noMate_sound, fun safe => ?_⟩
  by_cases turn : p.sideToMove = c
  · simp [noMate, turn]
  by_cases checked : InCheck p.board p.sideToMove
  · have move : HasLegalMove p := by
      apply Classical.byContradiction
      intro stuck
      exact safe ⟨⟨checked, stuck⟩, by rw [opponent turn, Color.opponent_opponent]⟩
    obtain ⟨a, leg⟩ := move
    have mem := (mem_fastLegalMoves_iff _ _).mpr leg
    cases eq : fastLegalMoves p with
    | nil => simp [eq] at mem
    | cons => simp [noMate, eq]
  · simp [noMate, ← Bool.not_eq_true, Fast.fastInCheck_iff, checked]

/-- Prefer the constant-size mask test. The slower local test can also
    recognize positions where a capture has disturbed the guard. -/
def active (c : Color) (p : Position) : Bool :=
  guarded c p ||
    if p.sideToMove = c then
      (fastLegalMoves p).all fun a =>
        let child := applyMove p a
        noMate c child && (isCapture p a || canReply c child)
    else canReply c p

theorem active_iff : active c p = true ↔ Active c p := by
  rw [active, Bool.or_eq_true, guarded_iff]
  have exactTest : (if p.sideToMove = c then
      (fastLegalMoves p).all fun a =>
        noMate c (applyMove p a) && (isCapture p a || canReply c (applyMove p a))
      else canReply c p) = true ↔ Active c p := by
    rw [Active]
    split
    · simp only [List.all_eq_true, mem_fastLegalMoves_iff, Bool.and_eq_true, noMate_iff,
        Bool.or_eq_true, canReply_iff]
      apply forall_congr'
      intro a
      cases isCapture p a <;> simp
    · exact canReply_iff
  exact (or_iff_right_of_imp (fun h => exactTest.mpr h.active)).trans exactTest

def accepts (c : Color) (key : PositionKey) : Bool := active c (restore key)

theorem accepts_iff : accepts c (positionKey p) = true ↔ Active c p := by
  rw [accepts, active_iff]
  exact ⟨Active.key (key_restore p), Active.key (key_restore p).symm⟩

/-- A quiet deviation from the guard is allowed when every attacking
    move still meets the local test. Captures remain available even
    when the subsequent position requires the continuation. -/
def prefer (c : Color) (hint : Hint) (p : Position) : Move :=
  let d := hint p
  if okMove p d && active c (applyMove p d) then d else pick c hint p

theorem Active.preferred (h : Active c p) (turn : p.sideToMove = c.opponent) (hint : Hint) :
    IsLegalMove p (prefer c hint p) := by
  unfold prefer
  dsimp only
  split
  · rename_i ok
    exact legal_ok ((Bool.and_eq_true _ _).mp ok).1
  · exact h.reply turn hint

theorem Active.keep (h : Active c p) (hint : Hint) (legal : IsLegalMove p m)
    (play : p.sideToMove = c.opponent → prefer c hint p = m) :
    ¬ Mate c (applyMove p m) ∧ (isCapture p m = false → Active c (applyMove p m)) := by
  by_cases turn : p.sideToMove = c.opponent
  · have eq := play turn
    unfold prefer at eq
    dsimp only at eq
    split at eq
    · rename_i ok
      subst m
      have next := active_iff.mp ((Bool.and_eq_true _ _).mp ok).2
      exact ⟨next.safe, fun _ => next⟩
    · exact h.advance hint legal (fun _ => eq)
  · exact h.advance hint legal (fun bad => (turn bad).elim)

end SolveChess.Contact
