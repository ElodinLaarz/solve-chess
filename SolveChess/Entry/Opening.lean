import SolveChess.Entry.Watch

/-! # Establishing the formation from move one

Black must consider two attacking turns before its second move.
White has to handle only one. Each branch ends in the intact
formation or gives the defender a legal capture.
-/

namespace SolveChess.Entry

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private theorem part {ms : List Move} {f : Move → Bool}
    (someMoves : (ms.take 4).all f = true)
    (rest : (ms.drop 4).all f = true) : ms.all f = true := by
  rw [← List.take_append_drop 4 ms, List.all_append, someMoves, rest]
  rfl

theorem white_setup : setup .white 4 initialPosition = true := by
  rw [setup, if_pos (by rfl)]
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, ?_⟩
  iterate 4
    apply part
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem black_setup : setup .black 3 initialPosition = true := by decide +kernel

theorem opening (c : Color) : Watch c initialPosition := by
  cases c with
  | white => exact setup_sound white_setup
  | black => exact setup_sound black_setup

end SolveChess.Entry
