import SolveChess.Contact.Preserve

/-! # Two verified tests for losing exits

The first test asks whether a legal move mates immediately. The
second reuses any checked table of wins. A position on the inside
is left to the opening policy even if the table would also win it.
-/

namespace SolveChess.Contact

open Bounds Frozen Horizon

variable {p : Position} {c : Color} {h : Hint} {s : GameState}

/-- Exact test, including discoveries and illegal moves by pinned pieces. -/
def mateNext (c : Color) : Reject := fun p =>
  (fastLegalMoves p).any fun m => !noMate c (applyMove p m)

theorem mateNext_iff : mateNext c p = true ↔
    ∃ a, IsLegalMove p a ∧ Mate c (applyMove p a) := by
  simp only [mateNext, List.any_eq_true, mem_fastLegalMoves_iff,
    Bool.not_eq_true', ← Bool.not_eq_true, noMate_iff, Classical.not_not]

theorem mateNext_sound (c : Color) : Sound c (mateNext c) := by
  intro q yes
  obtain ⟨a, legal, mate⟩ := mateNext_iff.mp yes
  have turn : q.sideToMove = c := by simpa [applyMove] using mate.2
  constructor
  · intro onBoard
    rw [Active, if_pos turn] at onBoard
    exact (onBoard a legal).1 mate
  · rw [← fresh_test, Frozen.test_iff]
    have live : Ongoing (freshState q) := .of_legalMove (m := a) legal
      (fun dead => not_checkmate_of_deadPosition dead mate.1)
      (by simp [freshState, repetitionCount]) (by simp [freshState])
    exact ⟨fun _ => .move a, .ownMove live turn rfl legal
      (mate_end (s := stepState (freshState q) a) mate _)⟩

def known (c : Color) (t : Table) : Reject := fun q =>
  decide (0 < t.lower q) && !active c q

theorem known_sound {t : Table} (checked : t.checkLower noKeys c = true) :
    Sound c (known c t) := by
  intro q flag
  simp only [known, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, active_iff] at flag
  exact ⟨flag.2, Table.lower_wins checked flag.1⟩

theorem Sound.combine {a b : Reject} (ha : Sound c a) (hb : Sound c b) :
    Sound c (fun p => a p || b p) := by
  intro q hit
  exact ((Bool.or_eq_true _ _).mp hit).elim (ha q) (hb q)

/-- Change a preferred capture only to avoid an immediate mate. -/
def parry (c : Color) : Hint → Hint := repair c (mateNext c)

/-- If the revised policy hands over a mate in one, even a different
    choice among *all* legal captures at that turn would allow mate.
    Any quiet alternative must go beyond the current opening policy. -/
theorem forced_error (out : Exit c (parry c h) s) (hit : mateNext c s.position = true) :
    ∃ t d, Inside c (parry c h) t ∧ Follows c (parry c h) t d ∧
      s = stepState t d ∧ ∀ m, IsLegalMove t.position m →
        ¬ Active c (applyMove t.position m) ∧
          (isCapture t.position m = true →
            ∃ a, IsLegalMove (applyMove t.position m) a ∧
              Mate c (applyMove (applyMove t.position m) a)) := by
  obtain ⟨_, _, mate⟩ := mateNext_iff.mp hit
  have turn : s.position.sideToMove = c := by simpa [applyMove] using mate.2
  obtain ⟨t, d, path, move, eq, all⟩ := no_alternative out turn hit
  exact ⟨t, d, path, move, eq, fun m leg =>
    ⟨(all m leg).1, fun cap => mateNext_iff.mp ((all m leg).2 cap)⟩⟩

end SolveChess.Contact
