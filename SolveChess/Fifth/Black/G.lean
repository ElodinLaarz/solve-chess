import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem black_g7g6 : branch .black ⟨g7, g6, none⟩ = true := by
  fifth_replay 21 by 7 of 4

theorem black_g7g5 : branch .black ⟨g7, g5, none⟩ = true := by
  fifth_replay 21 by 7 of 4

end SolveChess.Fifth
