import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem white_d2d3 : branch .white ⟨d2, d3, none⟩ = true := by
  fifth_replay 27 by 10 of 3

end SolveChess.Fifth
