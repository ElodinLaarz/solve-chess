import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem black_g8h6 : branch .black ⟨g8, h6, none⟩ = true := by
  fifth_replay 20 by 9 of 3

end SolveChess.Fifth
