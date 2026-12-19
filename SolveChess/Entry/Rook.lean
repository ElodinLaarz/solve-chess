import SolveChess.Entry.Replay

/-! # Both attacks on the rook moves without an earlier deviation -/

namespace SolveChess.Entry.Rook

open Contact Square

/-- The proposed move is always illegal, leaving the two knight
    moves and the rook schedule unchanged. -/
def fixed : Hint := fun _ => ⟨a1, a1, none⟩

set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000

def whiteMoves : List Move :=
  [⟨e2, e4, none⟩, ⟨g8, h6, none⟩, ⟨f1, c4, none⟩, ⟨b8, c6, none⟩,
   ⟨g1, h3, none⟩, ⟨a8, b8, none⟩, ⟨h3, g5, none⟩, ⟨b8, a8, none⟩,
   ⟨d1, h5, none⟩, ⟨a8, b8, none⟩, ⟨h5, f7, none⟩]

def whiteOffer := whiteMoves.foldl stepState initialState

theorem white_attack :
    Failed .white fixed whiteOffer ⟨h6, f7, none⟩ ⟨c4, f7, none⟩ := by
  apply failed (ms := whiteMoves) _ _ _ rfl
  all_goals as_aux_lemma => decide +kernel

def blackMoves : List Move :=
  [⟨g1, h3, none⟩, ⟨e7, e5, none⟩, ⟨b1, c3, none⟩, ⟨f8, c5, none⟩,
   ⟨a1, b1, none⟩, ⟨g8, h6, none⟩, ⟨b1, a1, none⟩, ⟨h6, g4, none⟩,
   ⟨a1, b1, none⟩, ⟨d8, h4, none⟩, ⟨b1, a1, none⟩, ⟨h4, f2, none⟩]

def blackOffer := blackMoves.foldl stepState initialState

theorem black_attack :
    Failed .black fixed blackOffer ⟨h3, f2, none⟩ ⟨c5, f2, none⟩ := by
  apply failed (ms := blackMoves) _ _ _ rfl
  all_goals as_aux_lemma => decide +kernel

end SolveChess.Entry.Rook
