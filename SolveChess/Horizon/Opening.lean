import SolveChess.Horizon.Test

/-! # Replaying the two opening tests

Each kernel reduction handles one initial attacking move and all
continuations below it. The last one covers all remaining moves.
-/

namespace SolveChess.Horizon

set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem splitFirst {f : Move → Bool} {ms : List Move}
    (front : (ms.take 1).all f = true)
    (rest : (ms.drop 1).all f = true) : ms.all f = true := by
  rw [← List.take_append_drop 1 ms, List.all_append, front, rest]
  rfl

private theorem first {c : Color} {p : Position} (side : p.sideToMove = c)
    (all : (attacks p).all (fun m => test c shuttle 4 (applyMove p m)) = true) :
    test c shuttle 5 p = true := by
  rw [test, if_pos side, if_neg (show (4 : Nat) ≠ 0 by decide)]
  exact all

theorem againstWhite : test .white shuttle 5 initialPosition = true := by
  apply first rfl
  iterate 19
    apply splitFirst
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem againstBlack : test .black shuttle 6 initialPosition = true := by
  change (okMove initialPosition (shuttle initialPosition) &&
    test .black shuttle 5 (applyMove initialPosition (shuttle initialPosition))) = true
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, ?_⟩
  apply first rfl
  iterate 19
    apply splitFirst
    · as_aux_lemma => decide +kernel
  decide +kernel

end SolveChess.Horizon
