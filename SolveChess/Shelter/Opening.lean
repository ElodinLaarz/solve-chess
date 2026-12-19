import SolveChess.Shelter.Test

/-! # Replaying the opening through the shelter

Each kernel reduction handles one initial attacking move and all
continuations below it. The last one covers all remaining moves.
-/

namespace SolveChess.Shelter

open Horizon

set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem splitFirst {f : Move → Bool} {ms : List Move}
    (front : (ms.take 1).all f = true)
    (rest : (ms.drop 1).all f = true) : ms.all f = true := by
  rw [← List.take_append_drop 1 ms, List.all_append, front, rest]
  rfl

private theorem first {c : Color} {p : Position} (side : p.sideToMove = c)
    (all : (attacks p).all (fun m => route c 3 (applyMove p m)) = true) :
    route c 4 p = true := by
  rw [route, if_pos side]
  exact all

theorem againstWhite : route .white 4 initialPosition = true := by
  apply first rfl
  iterate 19
    apply splitFirst
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem againstBlack : route .black 5 initialPosition = true := by
  change (okMove initialPosition (start initialPosition) &&
    route .black 4 (applyMove initialPosition (start initialPosition))) = true
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, ?_⟩
  apply first rfl
  iterate 19
    apply splitFirst
    · as_aux_lemma => decide +kernel
  decide +kernel

end SolveChess.Shelter
