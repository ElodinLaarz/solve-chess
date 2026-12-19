import SolveChess.Tempo.Delay
import SolveChess.Tempo.Opening
import SolveChess.Tempo.Count
import SolveChess.Tempo.Play

/-! # Sharp opening deadlines and the remaining continuation tests

The player trying to force mate is c. The other player is trying to
make a capture. Only the second task has been solved here.
-/

namespace SolveChess.Tempo

open Bounds

variable {c : Color} {f : Strategy c} {hi : Upper}

def deadline (c : Color) : Nat := if c = .white then 6 else 5

theorem opening (c : Color) : Route c (deadline c) initialPosition := by
  cases c with
  | white => exact sound black_test
  | black => exact sound white_test

/-- Against arbitrary legal moves a capture can be guaranteed by the
    third turn of the player seeking it, and no earlier. -/
theorem sharp (c : Color) :
    CanCaptureBy c (deadline c) initialPosition ∧
    ¬ CanCaptureBy c (deadline c - 1) initialPosition := by
  refine ⟨(opening c).can, ?_⟩
  cases c with
  | white => exact black_delay
  | black => exact white_delay

def frontier (c : Color) := offers c (deadline c) initialPosition

theorem count (c : Color) :
    (frontier c).length = if c = .white then 7648 else 368 := by
  cases c with
  | white => exact black_count
  | black => exact white_count

/-- The same winning strategy must still win after every legal
    capture at one of the listed positions, with exactly 15 attackers. -/
theorem must_lose_piece (win : ForcesWin c f initialState) :
    Reaches c f (deadline c) initialState :=
  required (opening c) win

theorem exclude (clear : ∀ p ∈ frontier c,
    ∃ d, IsLegalMove p d ∧ isCapture p d = true ∧
      Frozen.wins noKeys c (applyMove p d) 0 = false) (f : Strategy c) :
    ¬ ForcesWin c f initialState := by
  intro win
  obtain ⟨_, _, _, _, _, mem, final⟩ := must_lose_piece win
  obtain ⟨d, leg, cap, safe⟩ := clear _ mem
  exact Bool.false_ne_true (safe.symm.trans (final.all d leg cap).2.2.2.2)

/-- The table must itself be sound. Passing the opening checks alone
    does not establish any bound on a continuation. -/
theorem defense (ok : ∀ p, UpperOK noKeys c hi p) (cover : covers hi (frontier c) = true) :
    ForcesAtLeastDraw c.opponent (play c hi) initialState :=
  defend ok (opening c) (Entry.opening_size _) cover

end SolveChess.Tempo
