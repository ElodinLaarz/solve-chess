import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem white_h2h3 : branch .white ⟨h2, h3, none⟩ = true := by
  fifth_replay 19 by 7 of 4

theorem white_h2h4 : branch .white ⟨h2, h4, none⟩ = true := by
  fifth_replay 21 by 7 of 4

end SolveChess.Fifth
