import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem white_c2c3 : branch .white ⟨c2, c3, none⟩ = true := by
  fifth_replay 21 by 8 of 4

theorem white_c2c4 : branch .white ⟨c2, c4, none⟩ = true := by
  fifth_replay 22 by 7 of 4

end SolveChess.Fifth
