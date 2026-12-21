import SolveChess.Contact.Keys
import SolveChess.FastClaims

/-! # Replay a forced sequence with a deadline

The opponent has exactly one legal reply on each turn and cannot
claim a draw. A final checkmate witnesses life throughout the path.
-/

namespace SolveChess.Horizon

open OpeningCertificate Frozen

def sequence (c : Color) : GameState → List Move → Bool
  | s, [] => !noMate c s.position
  | s, m :: ms =>
    !claimNowB s && okMove s.position m &&
      (decide (s.position.sideToMove = c) ||
        (decide (fastLegalMoves s.position = [m]) && !claimAfterB s m)) &&
      sequence c (stepState s m) ms

theorem forced_sequence {c : Color} {s : GameState} {f : Strategy c} {ms : List Move}
    (ok : sequence c s ms = true) (kept : Permits c f s ms) :
    ForcesBy c f s ms.length ∧ ¬ IsDeadPosition s.position := by
  induction ms generalizing s with
  | nil =>
    have mate : Mate c s.position := by
      simpa only [sequence, Bool.not_eq_true', ← Bool.not_eq_true, Contact.noMate_iff,
        Classical.not_not] using ok
    refine ⟨⟨mate_end mate f, ?_⟩, fun dead => not_checkmate_of_deadPosition dead mate.1⟩
    rintro (_ | ⟨m, ms⟩) path _ live
    · exact (live.not_checkmate mate.1).elim
    · exact (path.1.1.not_checkmate mate.1).elim
  | cons m ms ih =>
    simp only [sequence, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', ← Bool.not_eq_true, claimNowB_iff, claimAfterB_iff] at ok
    obtain ⟨⟨⟨now, move⟩, turn⟩, tail⟩ := ok
    obtain ⟨⟨win, bound⟩, alive⟩ := ih tail kept.2
    have leg := Contact.legal_ok move
    have live : Ongoing s := by
      unfold CanClaimDrawNow at now
      exact .of_legalMove leg alive (by omega) (by omega)
    have only (a : Move) (valid : IsLegalMove s.position a)
        (pick : s.position.sideToMove = c → f s = .move a) : a = m := by
      rcases turn with own | ⟨one, _⟩
      · exact Action.move.inj ((pick own).symm.trans (kept.1 own))
      · simpa only [one, List.mem_singleton] using (mem_fastLegalMoves_iff _ _).mpr valid
    refine ⟨⟨?_, ?_⟩, live.not_deadPosition⟩
    · by_cases own : s.position.sideToMove = c
      · exact .ownMove live own (kept.1 own) leg win
      have later := (turn.resolve_left own).2
      refine .oppTurn live (opponent own) (fun h => (now h).elim) ?_ ?_
      · intro a valid claim
        cases only a valid (fun h => (own h).elim)
        exact (later claim).elim
      · intro a valid
        cases only a valid (fun h => (own h).elim)
        exact win
    · rintro (_ | ⟨a, moves⟩) path allowed ongoing
      · exact Nat.zero_lt_succ _
      cases only a path.1.2 allowed.1
      exact Nat.succ_lt_succ (bound moves path.2 allowed.2 ongoing)

end SolveChess.Horizon
