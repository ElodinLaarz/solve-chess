import SolveChess.Duel
import SolveChess.SparseBands

/-! Local tests of the compact format. These rows depend on other bands.
    Checking a few groups is insufficient to conclude a draw. -/

namespace SolveChess.Duel

open Bands

example : hit againstWhite (positionKey start) = true := by decide +kernel
example : hit againstBlack (positionKey start) = true := by decide +kernel
example : hit againstWhite (positionKey initialPosition) = false := by decide +kernel

example : checkBand .white againstWhite g0 = true := by decide +kernel
example : checkBand .white againstWhite g1 = true := by decide +kernel
example : checkBand .white againstWhite g21 = true := by decide +kernel

-- Only the start is present in the first group. Its replies are missing.
example : checkBand .white [g0] g0 = false := by decide +kernel
example : Local.chunk .white [g0] g0 Square.all = false := by decide +kernel

-- A candidate with the same material on the stored squares can still
-- have an extra piece elsewhere. Check both directions of comparison.
open Square

private def extra : Position :=
  { start with board := start.board.set a3 (some ⟨.white, .rook⟩) }

example : Local.lookup [a3, e1, e8, d2, d7] extra againstWhite e1 e8 = false := by
  decide +kernel

example : Local.same [a3, e1, e8, d2, d7] [e1, e8, d2, d7]
    (positionKey extra) (positionKey start) = false := by decide +kernel

-- A spare square on the list is harmless. A second white king is not.
example : Local.lookup [a3, e1, e8, d2, d7] start againstWhite e1 e8 = true := by
  decide +kernel

example : Local.uniqueKing [a3, e1, e8, d2, d7]
    (start.board.set a3 (some ⟨.white, .king⟩)) .white e1 = false := by decide +kernel

end SolveChess.Duel

/-- info: 'SolveChess.Bands.upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Bands.upper

/-- info: 'SolveChess.Bands.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Bands.draw

/-- info: 'SolveChess.Duel.againstWhite' does not depend on any axioms -/
#guard_msgs in #print axioms SolveChess.Duel.againstWhite

/-- info: 'SolveChess.Duel.againstBlack' does not depend on any axioms -/
#guard_msgs in #print axioms SolveChess.Duel.againstBlack
