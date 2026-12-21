import SolveChess.Contact.Corners
import SolveChess.Contact.Replies

/-! # Reaching the two critical decisions from the opening -/

namespace SolveChess.Contact.Counter

open Square

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem white_track : track .black (counter .black) initialState whiteRoute = true := by
  unfold whiteRoute
  iterate 6
    apply track_step
    · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨c7, a8, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨g5, f7, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨f7, h8, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨f7, h8, none⟩, ⟨c2, d3, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  rfl

theorem white_inside_corner : Inside .black (counter .black) whiteCorner :=
  track_inside .start white_corner_line white_track

theorem black_track : track .white (counter .white) initialState beforeSwitch = true := by
  unfold beforeSwitch
  iterate 5
    apply track_step
    · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨b4, c2, none⟩, ⟨b4, a2, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨c2, a1, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨c2, a1, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨h8, h7, none⟩, ⟨h8, h2, none⟩, ⟨g7, h6, none⟩, ⟨h8, h5, none⟩, ⟨h8, h3, none⟩, ⟨h8, h4, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨h2, h1, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨g2, f2, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  apply track_step
  · apply stays_by [⟨f2, d2, none⟩]
    all_goals as_aux_lemma => decide +kernel
  apply track_step
  · as_aux_lemma => decide +kernel
  rfl

end SolveChess.Contact.Counter
