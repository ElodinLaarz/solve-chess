import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem black_e7e5 : branch .black ⟨e7, e5, none⟩ = true := by
  fifth_replay 30 by 21 of 2

end SolveChess.Fifth
