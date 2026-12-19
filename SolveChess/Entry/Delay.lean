import SolveChess.Entry.Replay

/-! # Rejecting every proposed deviation at once

Give one legal reply to each possible suggestion. If it leaves no
capture, that suggestion cannot pass the pressure test. The replies
are witnesses for the test and need not appear in the actual game.
-/

namespace SolveChess.Entry

open Contact Horizon

variable {c : Color} {h : Hint} {s : GameState} {p : Position} {m : Move} {ms : List Move}

def denies (p : Position) (candidates : List Move) (d : Move) : Bool :=
  let q := applyMove p d
  candidates.any fun a => okMove q a && !available (applyMove q a)

theorem denied {ds : List Move}
    (ok : (fastLegalMoves p).all (denies p ds) = true) (d : Move) :
    pressure p d = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨leg, all⟩ := pressure_iff.mp pass
  have test := List.all_eq_true.mp ok d ((mem_fastLegalMoves_iff _ _).mpr leg)
  obtain ⟨a, _, good⟩ := List.any_eq_true.mp test
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, available_iff] at good
  exact good.2 (all a (legal_ok good.1))

theorem forced_step (ds : List Move)
    (ok : (fastLegalMoves s.position).all (denies s.position ds) = true)
    (no : available s.position = false) (planned : plan c s.position = m)
    (rest : follows c h (stepState s m) ms = true) :
    follows c h s (m :: ms) = true := by
  simp [follows, choose, denied ok, no, planned, rest]

theorem free_step (turn : s.position.sideToMove = c)
    (rest : follows c h (stepState s m) ms = true) :
    follows c h s (m :: ms) = true := by
  simp [follows, turn, rest]

end SolveChess.Entry
