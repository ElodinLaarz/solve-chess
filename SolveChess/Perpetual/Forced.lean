import SolveChess.Perpetual.Knights
import SolveChess.FastClaims

/-! # Both white moves are forced

The four-position proof works at any clock. For uniqueness we need
the actual history. A claim, including one made with an intended move,
can be as good as checking.
-/

namespace SolveChess.Perpetual

open Frozen Horizon

def early (s : GameState) : Bool :=
  !claimNowB s &&
    (fastLegalMoves s.position).all fun a => !claimAfterB s a

theorem forced {c : Color} {s : GameState} {d : Position → Move} {f : Strategy c}
    (ok : test d s.position = true) (live : Ongoing s) (turn : s.position.sideToMove = c)
    (no : early s = true) (safe : ForcesAtLeastDraw c f s) : f s = .move (d s.position) := by
  simp only [early, Bool.and_eq_true, List.all_eq_true, mem_fastLegalMoves_iff,
    Bool.not_eq_true', ← Bool.not_eq_true, claimNowB_iff, claimAfterB_iff] at no
  cases safe with
  | terminal out _ => exact (live ⟨_, out⟩).elim
  | ownDrawNow _ _ _ claim _ => exact (no.1 claim).elim
  | ownDrawWithMove _ _ _ leg claim _ => exact (no.2 _ leg claim).elim
  | oppTurn _ wrong _ _ _ => exact (Color.opponent_ne_self c (wrong.symm.trans turn)).elim
  | @ownMove _ a _ _ act leg rest =>
    by_cases eq : a = d s.position
    · exact act.trans (congrArg Action.move eq)
    let t := stepState s a
    have black : t.position.sideToMove = c.opponent := by simp [t, stepState, applyMove, turn]
    have hit : IsLegalMove t.position (d t.position) ∧
        Mate t.position.sideToMove (applyMove t.position (d t.position)) := punish ok leg eq
    rw [black] at hit
    have limits : ¬ (repetitionCount t ≥ 3 ∨ t.halfMoveClock ≥ 100) := no.2 a leg
    have now : Ongoing t := .of_legalMove hit.1
      (fun dead => not_checkmate_of_deadPosition dead hit.2.1) (by omega) (by omega)
    have win : ForcesWin c.opponent (play c.opponent d) t := .ownMove now black rfl hit.1
      (mate_end (s := stepState t (d t.position)) hit.2 _)
    cases c with
    | white =>
      obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees rest win
      rcases w with e | e <;> cases b.symm.trans e
    | black =>
      obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees win rest
      rcases b with e | e <;> cases w.symm.trans e

namespace Knights

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

theorem choices :
    (fastLegalMoves first.position).length = 27 ∧
    fastLegalMoves second.position = [right] ∧
    (fastLegalMoves third.position).length = 30 ∧
    fastLegalMoves fourth.position = [left] := by decide +kernel

theorem strike {s : GameState} (whereAt : s = first ∨ s = third) {a : Move}
    (leg : IsLegalMove s.position a) (other : a ≠ move s.position) :
    IsLegalMove (applyMove s.position a) finish ∧
    Frozen.Mate .black (applyMove (applyMove s.position a) finish) := by
  have testAt : test move s.position = true := by
    rcases whereAt with rfl | rfl
    · exact check1
    · exact check3
  have always : (fastLegalMoves s.position).all (fun m =>
      m == move s.position || move (applyMove s.position m) == finish) = true := by
    rcases whereAt with rfl | rfl <;> decide +kernel
  have choices := List.all_eq_true.mp always a ((mem_fastLegalMoves_iff _ _).mpr leg)
  have pick := beq_iff_eq.mp (((Bool.or_eq_true _ _).mp choices).resolve_left
    (fun yes => other (beq_iff_eq.mp yes)))
  have side : (applyMove s.position a).sideToMove = .black := by
    rcases whereAt with rfl | rfl <;> rfl
  have result := punish testAt leg other
  change IsLegalMove (applyMove s.position a) (move (applyMove s.position a)) ∧
    Frozen.Mate (applyMove s.position a).sideToMove
      (applyMove (applyMove s.position a) (move (applyMove s.position a))) at result
  rwa [pick, side] at result

theorem third_live : Ongoing third :=
  .of_legalMove (m := ⟨Square.a2, Square.a3, none⟩) (by decide +kernel)
    (OpeningCertificate.live_of_path (ms := [finish]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem second_live : Ongoing second :=
  .of_legalMove (m := right) (by decide +kernel)
    third_live.not_deadPosition (by decide +kernel) (by decide +kernel)

theorem forced_checks {f : Strategy .white} (safe : ForcesAtLeastDraw .white f first) :
    f first = .move outMove ∧ f third = .move back := by
  have one : f first = .move outMove := forced check1 live rfl (by decide +kernel) safe
  have trace : LegalLine first [outMove, right] :=
    ⟨⟨live, legal check1⟩, ⟨second_live, legal check2⟩, trivial⟩
  have more : ForcesAtLeastDraw .white f third :=
    OpeningCertificate.restrict safe trace ⟨(fun _ => one), (fun h => by cases h), trivial⟩
  exact ⟨one, forced check3 third_live rfl (by decide +kernel) more⟩

end Knights

end SolveChess.Perpetual
