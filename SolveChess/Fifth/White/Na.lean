import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem white_b1a3 : branch .white ⟨b1, a3, none⟩ = true := by
  fifth_replay 20 by 9 of 3

end SolveChess.Fifth
