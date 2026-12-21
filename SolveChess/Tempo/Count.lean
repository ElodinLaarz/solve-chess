import SolveChess.Tempo.Frontier

/-! # Counting the histories at the first opportunity

Count each line once, even if it reaches a position already seen
by another move order. Split the larger tree at White's first move.
-/

namespace SolveChess.Tempo

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

theorem white_count : (offers .black 5 initialPosition).length = 368 := by decide +kernel

private theorem splitCount {ms : List Move} {f : Move → List Position}
    {n : Nat} (k : Nat) (first : ((ms.take 1).flatMap f).length = k)
    (rest : ((ms.drop 1).flatMap f).length = n - k) (le : k ≤ n) :
    (ms.flatMap f).length = n := by
  rw [← List.take_append_drop 1 ms, List.flatMap_append, List.length_append, first, rest]
  omega

theorem black_count : (offers .white 6 initialPosition).length = 7648 := by
  rw [offers, if_pos (by rfl)]
  refine splitCount 86 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 439 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 400 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 368 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 39 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 403 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 385 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 41 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 425 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 438 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 588 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 626 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 781 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 782 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 332 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 350 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 408 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 381 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  refine splitCount 334 ?_ ?_ (by decide)
  · as_aux_lemma => decide +kernel
  decide +kernel

end SolveChess.Tempo
