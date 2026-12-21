import SolveChess.Entry.Delay

/-! # Two attacks against every pressure suggestion

The c-pawn and e-pawn each advance one square. At every earlier
turn the defender has no capture and no way to guarantee a capture
on the next turn. The only legal reply at the first opportunity
then allows immediate mate.
-/

namespace SolveChess.Entry.Delay

open Contact Square

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

def whiteLine : List Move :=
  [⟨c2, c3, none⟩, ⟨g8, h6, none⟩, ⟨e2, e3, none⟩, ⟨b8, c6, none⟩,
   ⟨g1, h3, none⟩, ⟨a8, b8, none⟩, ⟨h3, g5, none⟩, ⟨b8, a8, none⟩,
   ⟨f1, c4, none⟩, ⟨a8, b8, none⟩, ⟨d1, h5, none⟩, ⟨b8, a8, none⟩,
   ⟨h5, f7, none⟩]

def whiteOffer := whiteLine.foldl stepState initialState

theorem white_forced (h : Hint) : follows .white h initialState whiteLine = true := by
  unfold whiteLine
  apply free_step
  · rfl
  apply forced_step [⟨g1, f3, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨g1, f3, none⟩, ⟨e3, e4, none⟩, ⟨d1, g4, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨h3, g1, none⟩, ⟨e3, e4, none⟩, ⟨d1, g4, none⟩, ⟨c3, b4, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨g5, e4, none⟩, ⟨a2, a3, none⟩, ⟨e3, e4, none⟩, ⟨d1, g4, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨c4, f1, none⟩, ⟨g5, e4, none⟩, ⟨c4, f7, none⟩, ⟨c3, b4, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨c4, f1, none⟩, ⟨h5, f7, none⟩, ⟨g5, e4, none⟩, ⟨c3, b4, none⟩, ⟨h5, h4, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  rfl

theorem white_attack (h : Hint) :
    Failed .white h whiteOffer ⟨h6, f7, none⟩ ⟨c4, f7, none⟩ := by
  apply failed (white_forced h) _ _ rfl
  all_goals as_aux_lemma => decide +kernel

def blackLine : List Move :=
  [⟨g1, h3, none⟩, ⟨e7, e6, none⟩, ⟨b1, c3, none⟩, ⟨c7, c6, none⟩,
   ⟨a1, b1, none⟩, ⟨g8, h6, none⟩, ⟨b1, a1, none⟩, ⟨h6, g4, none⟩,
   ⟨a1, b1, none⟩, ⟨f8, c5, none⟩, ⟨b1, a1, none⟩, ⟨d8, h4, none⟩,
   ⟨a1, b1, none⟩, ⟨h4, f2, none⟩]

def blackOffer := blackLine.foldl stepState initialState

theorem black_forced (h : Hint) : follows .black h initialState blackLine = true := by
  unfold blackLine
  apply forced_step [⟨g8, f6, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨g8, e7, none⟩, ⟨d8, g5, none⟩, ⟨e6, e5, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨g7, g6, none⟩, ⟨d8, g5, none⟩, ⟨e6, e5, none⟩, ⟨c6, b5, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨h6, g8, none⟩, ⟨d8, g5, none⟩, ⟨e6, e5, none⟩, ⟨c6, b5, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨g4, h6, none⟩, ⟨a7, a6, none⟩, ⟨d8, g5, none⟩, ⟨e6, e5, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨c5, f8, none⟩, ⟨g4, h6, none⟩, ⟨c5, f2, none⟩, ⟨c6, b5, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  apply forced_step [⟨c5, f8, none⟩, ⟨c5, f2, none⟩, ⟨g4, h6, none⟩, ⟨c6, b5, none⟩, ⟨h4, d8, none⟩]
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  apply free_step
  · rfl
  rfl

theorem black_attack (h : Hint) :
    Failed .black h blackOffer ⟨h3, f2, none⟩ ⟨c5, f2, none⟩ := by
  apply failed (black_forced h) _ _ rfl
  all_goals as_aux_lemma => decide +kernel

end SolveChess.Entry.Delay
