import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem black_b8c6 : branch .black ⟨b8, c6, none⟩ = true := by
  fifth_replay 22 by 10 of 3

end SolveChess.Fifth
