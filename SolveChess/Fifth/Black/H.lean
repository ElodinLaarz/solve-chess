import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem black_h7h6 : branch .black ⟨h7, h6, none⟩ = true := by
  fifth_replay 19 by 7 of 4

theorem black_h7h5 : branch .black ⟨h7, h5, none⟩ = true := by
  fifth_replay 21 by 7 of 4

end SolveChess.Fifth
