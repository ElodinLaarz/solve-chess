import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem black_f7f6 : branch .black ⟨f7, f6, none⟩ = true := by
  fifth_replay 19 by 6 of 4

theorem black_f7f5 : branch .black ⟨f7, f5, none⟩ = true := by
  fifth_replay 20 by 7 of 4

end SolveChess.Fifth
