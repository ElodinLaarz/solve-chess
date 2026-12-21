import SolveChess.Reflect.FinishData

/-! # Kernel replay of the closing counterattacks

Split the largest proof at the first two decisions so each kernel
reduction checks only a small subtree.
-/

namespace SolveChess.Reflect.Split.Develop.Finish

open Horizon

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

private theorem longest : exit11.check = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
  · as_aux_lemma => decide +kernel
  apply fork
  · as_aux_lemma => decide +kernel
  iterate 3
    apply cons
    · as_aux_lemma => decide +kernel
    · apply fork
      · as_aux_lemma => decide +kernel
      repeat
        apply cons
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      rfl
  rfl

theorem passed : cases.all Case.check = true := by
  iterate 11
    apply one
    · as_aux_lemma => decide +kernel
  apply one longest
  apply one
  · as_aux_lemma => decide +kernel
  decide +kernel

end SolveChess.Reflect.Split.Develop.Finish
