import SolveChess.Tempo.Test

/-! # Checking the capture plan from the standard opening -/

namespace SolveChess.Tempo

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem white_test : test .black 5 initialPosition = true := by decide +kernel

private theorem part {ms : List Move} {f : Move → Bool}
    (first : (ms.take 1).all f = true)
    (rest : (ms.drop 1).all f = true) : ms.all f = true := by
  rw [← List.take_append_drop 1 ms, List.all_append, first, rest]
  rfl

theorem black_test : test .white 6 initialPosition = true := by
  rw [test, if_pos (by rfl)]
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, ?_⟩
  iterate 19
    apply part
    · as_aux_lemma => decide +kernel
  decide +kernel

end SolveChess.Tempo
