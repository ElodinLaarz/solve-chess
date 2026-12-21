import SolveChess.Contact.Join

/-! # A necessary condition for a forced win from the opening

Against every choice of defensive preferences, a winning strategy
must reach a live exit. Its own continuation must still win there.
-/

namespace SolveChess.Contact

open Horizon Frozen OpeningCertificate

variable {c : Color} {hint : Hint} {s : GameState} {m : Move} {f : Strategy c}

private theorem live (safe : ¬ Mate c s.position) (win : ForcesWin c f s) :
    Ongoing s := by
  have h : Holds c (suggest c) 0 s.position := safe
  obtain ⟨ms, len, _, _, _, going, _⟩ := h.continuation win
  rw [List.length_eq_zero_iff.mp len] at going
  exact going

def Reaches (c : Color) (f : Strategy c) (hint : Hint) (s : GameState) : Prop :=
  ∃ ms : List Move, LegalLine s ms ∧ Permits c f s ms ∧
    Permits c.opponent (act c hint) s ms ∧
    Exit c hint (ms.foldl stepState s) ∧ ForcesWin c f (ms.foldl stepState s)

private theorem prepend (inside : Inside c hint s) (move : Follows c hint s m)
    (attack : s.position.sideToMove = c → f s = .move m)
    (win : ForcesWin c f (stepState s m))
    (next : Inside c hint (stepState s m) → Reaches c f hint (stepState s m)) :
    Reaches c f hint s := by
  by_cases keep : Active c (applyMove s.position m)
  · obtain ⟨ms, line, ours, theirs, exit, force⟩ := next (.next inside move keep)
    exact ⟨m :: ms, ⟨⟨move.live, move.legal⟩, line⟩, ⟨attack, ours⟩,
      ⟨move.choice, theirs⟩, exit, force⟩
  · have ongoing := live (inside.advance move).1 win
    exact ⟨[m], ⟨⟨move.live, move.legal⟩, trivial⟩, ⟨attack, trivial⟩,
      ⟨move.choice, trivial⟩, .leave inside move keep ongoing, win⟩

theorem required (win : ForcesWin c f s) (inside : Inside c hint s) :
    Reaches c f hint s := by
  induction win with
  | terminal done result =>
    exact (live inside.active.safe (f := f) (.terminal done result) ⟨_, done⟩).elim
  | ownDrawNow _ _ _ _ result | ownDrawWithMove _ _ _ _ _ result =>
    exact (winnerOf_ne_draw c (Eq.symm result)).elim
  | ownMove ongoing side pick legal tail ih =>
    exact prepend inside ⟨ongoing, legal, fun bad =>
      (Color.self_ne_opponent c (side.symm.trans bad)).elim⟩ (fun _ => pick) tail ih
  | oppTurn ongoing side now after all ih =>
    have legal := inside.active.preferred side hint
    have noNow : ¬ CanClaimDrawNow _ := fun claim => winnerOf_ne_draw c (Eq.symm (now claim))
    have noAfter := fun claim => winnerOf_ne_draw c (Eq.symm (after _ legal claim))
    exact prepend inside ⟨ongoing, legal, fun _ => by simp [act, noNow]; exact noAfter⟩
      (fun bad => (Color.opponent_ne_self c (side.symm.trans bad)).elim)
      (all _ legal) (ih _ legal)

/-- This holds for every proposed win, not just a sampled line of
    play. The exit's clock is zero and its key has occurred once. -/
theorem must_capture (hint : Hint) (win : ForcesWin c f initialState) :
    ∃ ms : List Move, LegalLine initialState ms ∧ Permits c f initialState ms ∧
      Permits c.opponent (act c hint) initialState ms ∧
      let t := ms.foldl stepState initialState
      Exit c hint t ∧ Ongoing t ∧ count t.position.board < 32 ∧
      t.halfMoveClock = 0 ∧ repetitionCount t = 1 ∧ ForcesWin c f t := by
  obtain ⟨ms, path, ours, theirs, exit, tail⟩ := required win (Inside.start (hint := hint))
  obtain ⟨smaller, zero, first⟩ := exit.fresh
  exact ⟨ms, path, ours, theirs, exit, exit.ongoing, smaller, zero, first, tail⟩

end SolveChess.Contact
