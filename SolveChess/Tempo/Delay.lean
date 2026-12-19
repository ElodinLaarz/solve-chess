import SolveChess.Tempo.Route
import SolveChess.Entry.Delay

/-! # Either side can prevent a capture through the opponent's second turn -/

namespace SolveChess.Tempo

open Entry Square

variable {c : Color} {p : Position}

private theorem last (turn : p.sideToMove = c.opponent)
    (can : CanCaptureBy c 2 p) : HasCapture p := by
  rw [CanCaptureBy, if_neg (by simp [turn])] at can
  obtain ⟨d, leg, cap | next⟩ := can
  · exact ⟨d, leg, cap⟩
  rw [CanCaptureBy, if_pos (by simp [applyMove, turn])] at next
  obtain ⟨⟨a, legal⟩, all⟩ := next
  exact (show False from all a legal).elim

private theorem delay (ds : List Move) (turn : p.sideToMove = c.opponent)
    (quiet : available p = false) (ok : (fastLegalMoves p).all (denies p ds) = true) :
    ¬ CanCaptureBy c 4 p := by
  intro can
  rw [CanCaptureBy, if_neg (by simp [turn])] at can
  obtain ⟨d, leg, cap | next⟩ := can
  · exact Bool.false_ne_true (quiet.symm.trans (available_iff.mpr ⟨d, leg, cap⟩))
  rw [CanCaptureBy, if_pos (by simp [applyMove, turn])] at next
  apply Bool.false_ne_true ((denied ok d).symm.trans (pressure_iff.mpr ?_))
  exact ⟨leg, fun a legal => last (by simp [applyMove, turn]) (next.2 a legal)⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem white_delay : ¬ CanCaptureBy .black 4 initialPosition := by
  apply delay [⟨g8, f6, none⟩] rfl
  all_goals decide +kernel

theorem black_delay : ¬ CanCaptureBy .white 5 initialPosition := by
  intro can
  rw [CanCaptureBy, if_pos (by rfl)] at can
  apply delay (c := .white) (p := applyMove initialPosition ⟨c2, c3, none⟩)
    [⟨g1, f3, none⟩] rfl _ _ (can.2 _ _)
  all_goals decide +kernel

end SolveChess.Tempo
