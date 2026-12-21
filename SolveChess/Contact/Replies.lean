import SolveChess.Contact.Trap

/-! # Short witnesses for keeping a position inside the defense

A list of suggested captures saves enumerating a full reply list
for every quiet move. The replay still checks legality on the
precise board where each capture is needed.
-/

namespace SolveChess.Contact

open Horizon

variable {c : Color} {p : Position} {s : GameState} {h : Hint} {m : Move}

def replies (p : Position) (ds : List Move) : Bool :=
  ds.any fun d => isCapture p d && okMove p d

def readyAfter (c : Color) (p : Position) (ds : List Move) : Bool :=
  (fastLegalMoves p).all fun a =>
    let q := applyMove p a
    if isCapture p a then noMate c q else replies q ds

theorem ready_after {ds : List Move} (side : p.sideToMove = c)
    (ok : readyAfter c p ds = true) : Active c p := by
  rw [Active, if_pos side]
  intro a legal
  have next := List.all_eq_true.mp ok a ((mem_fastLegalMoves_iff _ _).mpr legal)
  dsimp only at next
  split at next
  · rename_i hit
    exact ⟨noMate_iff.mp next, fun quiet => by simp [quiet] at hit⟩
  · obtain ⟨d, _, answer⟩ := List.any_eq_true.mp next
    obtain ⟨take, safe⟩ := (Bool.and_eq_true _ _).mp answer
    have move := legal_ok safe
    exact ⟨fun mate => mate.1.2 ⟨d, move⟩, fun _ => ⟨d, move, .inl take⟩⟩

theorem stays_by (ds : List Move)
    (side : s.position.sideToMove = c.opponent)
    (leg : IsLegalMove s.position m)
    (chosen : (if okMove s.position (h s.position) then h s.position else pick c h s.position) = m)
    (now : ¬ CanClaimDrawNow s) (later : ¬ CanClaimDrawAfter s m)
    (ok : readyAfter c (applyMove s.position m) ds = true) :
    stays c h s m = true := by
  have post := ready_after (by simp [applyMove, side]) ok
  have selected : prefer c h s.position = m := by
    split at chosen
    · exact prefer_hint chosen leg (.inr post)
    · rename_i invalid
      simpa [prefer, invalid] using chosen
  simp [stays, act, now, selected, later, active_iff.mpr post]

end SolveChess.Contact
