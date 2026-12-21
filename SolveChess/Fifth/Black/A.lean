import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem black_a7a6 : branch .black ⟨a7, a6, none⟩ = true := by
  fifth_replay 19 by 7 of 4

theorem black_a7a5 : branch .black ⟨a7, a5, none⟩ = true := by
  fifth_replay 21 by 7 of 4

end SolveChess.Fifth
