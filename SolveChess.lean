import SolveChess.Basic
import SolveChess.Rules
import SolveChess.Game
import SolveChess.Termination
import SolveChess.Solution
import SolveChess.Examples

/-!
# SolveChess: A Lean 4 Formalization of Weakly Solving Chess

This library formalizes what it means to **weakly solve chess** under the
2023 FIDE Laws of Chess (excluding clocks, resignations, agreed draws, and
tournament procedures):

- `SolveChess.Basic`: Board, pieces, squares, castling rights, positions, moves.
- `SolveChess.Rules`: 2023 FIDE move legality (including castling, en passant,
  promotion), check, checkmate (Art. 5.1.1), stalemate (Art. 5.2.1), dead positions
  (Art. 5.2.2), and position repetition identity (Art. 9.2.3).
- `SolveChess.Game`: Full `GameState` with half-move clock and repetition history,
  automatic game endings (fivefold repetition Art. 9.6.1, 75-move rule Art. 9.6.2
  with checkmate precedence), and claimable draws with or without a declared move
  (Art. 9.2, 9.3).
- `SolveChess.Termination`: Proof that every legal move from an ongoing state
  strictly decreases `stateMeasure`, establishing finite termination of chess.
- `SolveChess.Solution`: `Strategy`, `Guarantees`, `WeakSolution`, `UltraWeakSolution`,
  `StrongSolution`, head-to-head soundness (`guarantees_vs_guarantees`), uniqueness of
  the solved outcome (`WeakSolution.outcome_unique`), and Zermelo's determinacy theorem
  for 2023 FIDE chess (`exists_weakSolution`, `exists_strongSolution`).
- `SolveChess.Examples`: Kernel-verified sanity checks of the rules (20 opening moves,
  Fool's Mate, `Ongoing initialState`, pinned en passant, castling through check,
  threefold repetition claims, and King vs. King dead position).
-/
