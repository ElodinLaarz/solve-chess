import SolveChess.Replay

/-! Clock boundaries for the region checker, with the opening's empty blocked set.
These tests examine the existing local rule. Run the same cases through Cells.check. -/

namespace ClockEdges

open SolveChess SolveChess.Bounds SolveChess.Frozen

variable {hi : Upper} {p : Position} {m : Move} {c : Color}

theorem reset (hr : resetsHalfMoveClock p m = true) :
    Stops noKeys c hi p m ↔ hi (applyMove p m) = 0 ∧ ¬ Mate c (applyMove p m) := by
  simp [Stops, noKeys, hr]

theorem quiet (hr : resetsHalfMoveClock p m = false) (he : hi p < 99) :
    Stops noKeys c hi p m ↔
      hi (applyMove p m) ≤ hi p + 1 ∧ ¬ Mate c (applyMove p m) := by
  simp [Stops, noKeys, hr, Nat.not_le.mpr he]

theorem noJump (hr : resetsHalfMoveClock p m = false) (h0 : hi p = 0)
    (h98 : hi (applyMove p m) = 98) : ¬ Stops noKeys c hi p m := by
  rw [quiet hr (by omega), h0, h98]
  simp

theorem oneAllowed (hr : resetsHalfMoveClock p m = false) (h0 : hi p = 0)
    (h1 : hi (applyMove p m) = 1) (nm : ¬ Mate c (applyMove p m)) :
    Stops noKeys c hi p m := by
  rw [quiet hr (by omega), h0, h1]
  exact ⟨by decide, nm⟩

theorem lateQuiet (hr : resetsHalfMoveClock p m = false) (hl : 99 ≤ hi p) :
    Stops noKeys c hi p m ↔ ¬ Mate c (applyMove p m) := by
  simp [Stops, noKeys, hr, hl]

theorem neverMate (hm : Mate c (applyMove p m)) : ¬ Stops noKeys c hi p m :=
  fun h => h.2 hm

#print axioms noJump
#print axioms lateQuiet

end ClockEdges
