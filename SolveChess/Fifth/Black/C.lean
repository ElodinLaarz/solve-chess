import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem black_c7c6 : branch .black ⟨c7, c6, none⟩ = true := by
  fifth_replay 21 by 8 of 4

theorem black_c7c5 : branch .black ⟨c7, c5, none⟩ = true := by
  fifth_replay 22 by 7 of 4

end SolveChess.Fifth
