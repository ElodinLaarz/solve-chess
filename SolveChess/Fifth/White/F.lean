import SolveChess.Fifth.Replay

namespace SolveChess.Fifth

open Square Horizon

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 120000000

theorem white_f2f3 : branch .white ⟨f2, f3, none⟩ = true := by
  fifth_replay 19 by 6 of 4

theorem white_f2f4 : branch .white ⟨f2, f4, none⟩ = true := by
  fifth_replay 20 by 7 of 4

end SolveChess.Fifth
