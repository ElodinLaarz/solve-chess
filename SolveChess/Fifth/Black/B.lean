import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem black_b7b6 : branch .black ⟨b7, b6, none⟩ = true := by
  fifth_replay 21 by 7 of 4

theorem black_b7b5 : branch .black ⟨b7, b5, none⟩ = true := by
  fifth_replay 21 by 7 of 4

end SolveChess.Fifth
