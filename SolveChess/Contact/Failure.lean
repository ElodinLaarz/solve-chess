import SolveChess.Contact.Counter
import SolveChess.Contact.Replies

/-! # Two decisive attacks on the developing knight policy

Each proof reaches a first exit and gives a forced win there.
The defender could still choose a different earlier policy.
-/

namespace SolveChess.Contact.Counter

open Square

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def blackPath : List Move :=
  [⟨g1, h3, none⟩, ⟨e7, e5, none⟩, ⟨b1, c3, none⟩, ⟨f8, c5, none⟩,
   ⟨c3, b5, none⟩, ⟨e8, f8, none⟩, ⟨b5, c7, none⟩, ⟨g7, g5, none⟩,
   ⟨h3, g5, none⟩, ⟨d8, f6, none⟩]

def whiteError : Move := ⟨g5, f7, none⟩
def blackMate : Move := ⟨c5, f2, none⟩

theorem black_path : track .black (counter .black) initialState blackPath = true := by
  unfold blackPath
  iterate 6
    apply track_step
    · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨c7, a8, none⟩]
    all_goals as_aux_lemma => decide +kernel
  iterate 3
    apply track_step
    · as_aux_lemma => decide +kernel
  rfl

theorem black_ambush :
    Ambush .black (counter .black) (reached blackPath) whiteError blackMate := by
  apply ambush black_path
  all_goals as_aux_lemma => decide +kernel

theorem white_loses (tail : Strategy .white) :
    ¬ ForcesAtLeastDraw .white (play .black (counter .black) tail) initialState :=
  black_ambush.no_tail tail

def whitePath : List Move :=
  [⟨e2, e4, none⟩, ⟨g8, h6, none⟩, ⟨d1, h5, none⟩, ⟨b8, c6, none⟩,
   ⟨f1, c4, none⟩, ⟨c6, b4, none⟩, ⟨e1, d1, none⟩, ⟨b4, c2, none⟩,
   ⟨h5, f7, none⟩, ⟨h6, f7, none⟩, ⟨e4, e5, none⟩, ⟨c2, a1, none⟩,
   ⟨b2, b3, none⟩, ⟨a1, b3, none⟩, ⟨e5, e6, none⟩]

def blackError : Move := ⟨b3, c1, none⟩
def whiteMate : Move := ⟨e6, f7, none⟩

theorem white_path : track .white (counter .white) initialState whitePath = true := by
  unfold whitePath
  iterate 15
    apply track_step
    · as_aux_lemma => decide +kernel
  rfl

theorem white_ambush :
    Ambush .white (counter .white) (reached whitePath) blackError whiteMate := by
  apply ambush white_path
  all_goals as_aux_lemma => decide +kernel

theorem black_loses (tail : Strategy .black) :
    ¬ ForcesAtLeastDraw .black (play .white (counter .white) tail) initialState :=
  white_ambush.no_tail tail

end SolveChess.Contact.Counter
