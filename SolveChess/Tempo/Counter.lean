import SolveChess.Tempo.Cost

/-! # Checking both replies to a demand for an early capture -/

namespace SolveChess.Tempo.Price

open Square

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

private theorem part {ms : List Move} {f : Move → Bool}
    (first : (ms.take 4).all f = true)
    (rest : (ms.drop 4).all f = true) : ms.all f = true := by
  rw [← List.take_append_drop 4 ms, List.all_append, first, rest]
  rfl

theorem against_white : test initialPosition ⟨g8, f6, none⟩ [⟨f6, g8, none⟩] = true := by
  rw [test]
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, ?_⟩
  iterate 4
    apply part
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem against_black : test afterC3 ⟨g1, f3, none⟩ returns = true := by
  rw [test]
  refine (Bool.and_eq_true _ _).mpr ⟨by decide +kernel, ?_⟩
  iterate 4
    apply part
    · as_aux_lemma => decide +kernel
  decide +kernel

end SolveChess.Tempo.Price
