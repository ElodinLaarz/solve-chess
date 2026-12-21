import SolveChess.Fifth.Split

/-! # Kernel replay in small groups

Use a separate reduction for each group of third moves to bound
peak memory. The pair count must fit the actual list. Asking for an
extra pair would replay the default move. The final check covers
any moves left after the requested chunks.
-/

namespace SolveChess.Fifth

macro "fifth_replay " pairs:num " by " chunks:num " of " size:num : tactic =>
  `(tactic |
    (unfold branch
     dsimp only
     iterate $pairs
       apply one
       · try dsimp only
         iterate $chunks
           apply Fifth.next $size
           · as_aux_lemma => decide +kernel
         as_aux_lemma => decide +kernel
     decide +kernel))

end SolveChess.Fifth
