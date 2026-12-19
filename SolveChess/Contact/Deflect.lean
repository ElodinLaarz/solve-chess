import SolveChess.Contact.Escape
import SolveChess.Contact.Failure

/-! # Avoiding the mates on moves six and nine

Each defender has exactly one capture that avoids mate on the next
turn. Quiet defenses may also exist. These are local results only.
-/

namespace SolveChess.Contact.Counter

open Square

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def whiteSave : Move := ⟨g5, h7, none⟩
def blackSave : Move := ⟨d7, e6, none⟩

theorem white_captures :
    escapes .black (reached blackPath).position = [whiteSave] := by decide +kernel

theorem black_captures :
    escapes .white (reached whitePath).position = [blackSave] := by decide +kernel

theorem white_parried : Parried .black (counter .black) (reached blackPath) whiteSave :=
  black_ambush.replace (by rw [white_captures]; rfl)

theorem black_parried : Parried .white (counter .white) (reached whitePath) blackSave :=
  white_ambush.replace (by rw [black_captures]; rfl)

end SolveChess.Contact.Counter
