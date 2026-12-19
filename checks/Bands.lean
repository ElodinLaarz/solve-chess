import SolveChess.Duel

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

end SolveChess.Duel

/-- info: 'SolveChess.Bands.upper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Bands.upper

/-- info: 'SolveChess.Bands.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Bands.draw

/-- info: 'SolveChess.Duel.againstWhite' does not depend on any axioms -/
#guard_msgs in #print axioms SolveChess.Duel.againstWhite

/-- info: 'SolveChess.Duel.againstBlack' does not depend on any axioms -/
#guard_msgs in #print axioms SolveChess.Duel.againstBlack
