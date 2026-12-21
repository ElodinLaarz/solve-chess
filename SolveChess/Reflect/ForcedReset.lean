import SolveChess.Reflect.EntryClock

/-! # Transfer a win when every legal reply resets the clock

This test starts immediately after the proposed first move. If the
opponent can only reset the clock, the only remaining obstacle is a
draw claim on that very turn. Checkmate takes precedence over it.
-/

namespace SolveChess.Reflect.Split.Develop.Finish.EntryClock

open Horizon OpeningCertificate Contact

variable {s t : GameState} {c : Color} {f : Strategy c} {n : Nat}

def forced (p : Position) := (fastLegalMoves p).all (resetsHalfMoveClock p)

private theorem necessary (turn : t.position.sideToMove = c.opponent) (won : ForcesWin c f t) :
    IsCheckmate t.position ∨ ¬ CanClaimDrawNow t := by
  cases won with
  | terminal done result =>
    cases done with
    | checkmate mate => exact .inl mate
    | _ => exact (winnerOf_ne_draw c result.symm).elim
  | oppTurn _ _ now => exact .inr fun claim => winnerOf_ne_draw c (now claim).symm
  | ownMove _ own | ownDrawWithMove _ own | ownDrawNow _ own =>
    exact (Color.self_ne_opponent c (own.symm.trans turn)).elim

private theorem mateBy (mate : IsCheckmate t.position) (turn : t.position.sideToMove = c.opponent) :
    ForcesBy c f t n := by
  have stopped : ¬ Ongoing t := fun h => h.not_checkmate mate
  refine ⟨.terminal (.checkmate mate) ?_, ?_⟩
  · change winnerOf t.position.sideToMove.opponent = winnerOf c
    simp [turn]
  rintro (_ | ⟨a,ms⟩) line _ live
  · exact (stopped live).elim
  · exact (stopped line.1.1).elim

/-- At another reachable arrival at the same position, the original
    deadline holds exactly when some player for c can still force a win.
    The test needs only the immediate claim, even for a repeated key. -/
theorem forcedDeadline (first : ReachableState s) (second : ReachableState t)
    (pos : s.position = t.position) (side : s.position.sideToMove = c.opponent)
    (only : forced s.position = true)
    (play : ∀ u v, u.position = v.position → f u = f v) (win : ForcesBy c f s n) :
    (ForcesBy c f t n ↔ IsCheckmate t.position ∨ ¬ CanClaimDrawNow t) ∧
    ((∃ g, ForcesWin c g t) ↔ ForcesBy c f t n) := by
  have turn : t.position.sideToMove = c.opponent := pos ▸ side
  suffices copy : IsCheckmate t.position ∨ ¬ CanClaimDrawNow t → ForcesBy c f t n from
    ⟨⟨fun h => necessary turn h.1, copy⟩,
      ⟨fun ⟨_,h⟩ => copy (necessary turn h), fun h => ⟨_, h.1⟩⟩⟩
  rintro (mate | claim)
  · exact mateBy mate turn
  have same (a : Move) (leg : IsLegalMove t.position a) :
      SameGame (stepState s a) (stepState t a) := by
    have reset := List.all_eq_true.mp only a ((mem_fastLegalMoves_iff _ _).mpr (pos.symm ▸ leg))
    have old := reset_same first (pos.symm ▸ leg) reset
    have new := reset_same second leg (pos ▸ reset)
    rw [pos] at old
    exact old.trans new.symm
  obtain ⟨won,limit⟩ := win
  cases won with
  | terminal done result =>
    cases done with
    | checkmate mate => exact mateBy (pos ▸ mate) turn
    | _ => exact (winnerOf_ne_draw c result.symm).elim
  | ownMove _ own | ownDrawWithMove _ own | ownDrawNow _ own =>
    exact (Color.self_ne_opponent c (own.symm.trans side)).elim
  | oppTurn live _ _ after next =>
    have going : Ongoing t := by
      unfold CanClaimDrawNow at claim
      rintro ⟨_,out⟩
      cases out with
      | checkmate mate => exact live.not_checkmate (pos.symm ▸ mate)
      | stalemate stale => exact live.not_stalemate (pos.symm ▸ stale)
      | deadPosition dead => exact live.not_deadPosition (pos.symm ▸ dead)
      | _ => omega
    have zero := limit [] trivial trivial live
    have response (a : Move) (leg : IsLegalMove t.position a) : ForcesBy c f (stepState t a) (n-1) := by
      have legal : IsLegalMove s.position a := pos.symm ▸ leg
      refine (same a leg).deadline play ⟨next a legal, ?_⟩
      intro ms path permit alive
      have len := limit (a :: ms) ⟨⟨live,legal⟩,path⟩
        ⟨fun own => (Color.self_ne_opponent c (own.symm.trans side)).elim, permit⟩ alive
      simp only [List.length_cons] at len
      omega
    refine ⟨.oppTurn going turn (fun h => (claim h).elim)
      (fun a leg h => after a (pos.symm ▸ leg) ((same a leg).now.mpr h))
      (fun a leg => (response a leg).1), ?_⟩
    rintro (_ | ⟨a,ms⟩) path permit alive
    · exact zero
    · have len := (response a path.1.2).2 ms path.2 permit.2 alive
      simp only [List.length_cons]
      omega

end SolveChess.Reflect.Split.Develop.Finish.EntryClock
