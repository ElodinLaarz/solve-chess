import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem white_e2e3 : branch .white ⟨e2, e3, none⟩ = true := by
  fifth_replay 30 by 22 of 2

end SolveChess.Fifth
