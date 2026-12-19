import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem white_b2b3 : branch .white ⟨b2, b3, none⟩ = true := by
  fifth_replay 21 by 7 of 4

theorem white_b2b4 : branch .white ⟨b2, b4, none⟩ = true := by
  fifth_replay 21 by 7 of 4

end SolveChess.Fifth
