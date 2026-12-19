import SolveChess.Tempo.Choice
import SolveChess.Tempo.Counter
import SolveChess.Tempo.Result

/-! # Any forced win must face a choice between waiting and a sacrifice -/

namespace SolveChess.Tempo.Price

open Square

/-- The side c wants to make the first capture. Its opponent
    can keep all 32 pieces through the first two turns of c and
    leave only defended pawn targets for the third. -/
theorem opening (c : Color) : Restricts c (deadline c.opponent - 1) initialPosition := by
  cases c with
  | white => exact sound rfl against_white
  | black =>
    change Restricts .black 5 initialPosition
    rw [Restricts, if_neg (by decide +kernel)]
    exact ⟨⟨c2, c3, none⟩, by decide +kernel, by decide +kernel, sound rfl against_black⟩

theorem third_turn {c : Color} {f : Strategy c} (win : ForcesWin c f initialState) :
    ReachesChoice c f (deadline c.opponent - 1) initialState :=
  follow win (opening c)

end SolveChess.Tempo.Price
