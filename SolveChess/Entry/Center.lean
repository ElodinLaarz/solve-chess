import SolveChess.Entry.Pressure
import SolveChess.Contact.Tactics

/-! # A central pawn move before the rook moves

A short list of captures covers every legal reply. After the
chosen capture the opponent has no immediate mate.
-/

namespace SolveChess.Entry

open Contact Square Horizon

def answers (c : Color) (ds : List Move) (p : Position) (a : Move) : Bool :=
  let q := applyMove p a
  ds.any fun d => isCapture q d && okMove q d && !mateNext c (applyMove q d)

theorem answers_sound {c : Color} {ds : List Move} {p : Position}
    (checked : (fastLegalMoves p).all (answers c ds p) = true) (a : Move)
    (legal : IsLegalMove p a) :
    ∃ d ∈ ds, IsLegalMove (applyMove p a) d ∧ isCapture (applyMove p a) d = true ∧
      ∀ m, IsLegalMove (applyMove (applyMove p a) d) m →
        ¬ Frozen.Mate c (applyMove (applyMove (applyMove p a) d) m) := by
  have next := List.all_eq_true.mp checked a ((mem_fastLegalMoves_iff _ _).mpr legal)
  obtain ⟨d, mem, test⟩ := List.any_eq_true.mp next
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at test
  exact ⟨d, mem, legal_ok test.1.2, test.1.1, fun m leg mate =>
    test.2 (mateNext_iff.mpr ⟨m, leg, mate⟩)⟩

namespace Center

def whiteLine : List Move :=
  [⟨e2, e4, none⟩, ⟨g8, h6, none⟩, ⟨f1, c4, none⟩, ⟨b8, c6, none⟩,
   ⟨g1, h3, none⟩]

def blackLine : List Move :=
  [⟨g1, h3, none⟩, ⟨e7, e5, none⟩, ⟨b1, c3, none⟩, ⟨f8, c5, none⟩]

def whiteStart := whiteLine.foldl stepState initialState
def blackStart := blackLine.foldl stepState initialState

def advance (c : Color) (s : GameState) := stepState s (center c s.position)

def whiteReplies : List Move := [⟨d5, e4, none⟩, ⟨c8, h3, none⟩]
def blackReplies : List Move := [⟨d4, e5, none⟩, ⟨d1, d4, none⟩, ⟨c3, e4, none⟩]

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

private theorem batch {ms : List Move} {f : Move → Bool}
    (front : (ms.take 4).all f = true)
    (rest : (ms.drop 4).all f = true) : ms.all f = true := by
  rw [← List.take_append_drop 4 ms, List.all_append, front, rest]
  rfl

theorem white_checked :
    let p := (advance .white whiteStart).position
    (fastLegalMoves p).all (answers .white whiteReplies p) = true := by
  dsimp only
  iterate 8
    apply batch
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem white_press :
    pressure whiteStart.position (center .white whiteStart.position) = true := by
  refine pressure_iff.mpr ⟨by decide +kernel, fun a leg => ?_⟩
  obtain ⟨d, _, move, cap, _⟩ := answers_sound white_checked a leg
  exact ⟨d, move, cap⟩

theorem black_checked :
    let p := (advance .black blackStart).position
    (fastLegalMoves p).all (answers .black blackReplies p) = true := by
  dsimp only
  iterate 8
    apply batch
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem black_press :
    pressure blackStart.position (center .black blackStart.position) = true := by
  refine pressure_iff.mpr ⟨by decide +kernel, fun a leg => ?_⟩
  obtain ⟨d, _, move, cap, _⟩ := answers_sound black_checked a leg
  exact ⟨d, move, cap⟩

end Center
end SolveChess.Entry
