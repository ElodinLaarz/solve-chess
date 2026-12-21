import SolveChess.Fifth.Result
import SolveChess.Fifth.Return
import SolveChess.Horizon.Requests

/-! # Reduced openings after four replies

Stop one ply before the fifth attack. Remove every attacking
move that would allow a legal return to a previous key. When several
retained paths reach the same key, keep the smallest clock.
-/

namespace SolveChess.Fifth

open Horizon

theorem guarded (c : Color) : Guards c (book c) (depth c) initialState := by
  cases c with
  | white => exact (black_guards _).shorten (by decide)
  | black => exact (white_guards _).shorten (by decide)

/-- A solution of one test for each retained key would suffice.
    Conversely, a win at any retained minimum forces an earlier
    change to a decision that the filter kept. -/
theorem criterion (c : Color) :
    Clear c (book c) (depth c) ↔
      ∃ f, ForcesAtLeastDraw c.opponent f initialState ∧ Agrees c (book c) f (depth c) :=
  clear_iff (guarded c)

theorem filtered_safe (c : Color) (ok : Clear c (book c) (depth c)) :
    ForcesAtLeastDraw c.opponent (filtered c) initialState :=
  ok.reduced.defend (guarded c)

theorem finish_filtered (w : Clear .white (book .white) 8) (b : Clear .black (book .black) 9) :
    HasValue initialState .draw :=
  ⟨⟨_, filtered_safe .black b⟩, ⟨_, filtered_safe .white w⟩⟩

/-- A checked covering table for each attacker and a proof for every
    requested clock suffice. No assumption about completeness or minimality
    of an external generator is necessary. -/
theorem finish_requests (white black : Bounds.Table)
    (coverWhite : covers .white (book .white) white 8 initialState = true)
    (coverBlack : covers .black (book .black) black 9 initialState = true)
    (stopWhite : ∀ e ∈ white.entries, Frozen.wins Bounds.noKeys .white e.position e.bound ≠ true)
    (stopBlack : ∀ e ∈ black.entries, Frozen.wins Bounds.noKeys .black e.position e.bound ≠ true) :
    HasValue initialState .draw :=
  finish_filtered (covers_clear coverWhite stopWhite) (covers_clear coverBlack stopBlack)

/-- info: 'SolveChess.Fifth.criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms criterion

/-- info: 'SolveChess.Fifth.finish_filtered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finish_filtered

/-- info: 'SolveChess.Fifth.finish_requests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finish_requests

end SolveChess.Fifth
