import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem black_d7d5 : branch .black ⟨d7, d5, none⟩ = true := by
  fifth_replay 28 by 14 of 3

end SolveChess.Fifth
