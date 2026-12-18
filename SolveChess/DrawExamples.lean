import SolveChess.BoundRules
import SolveChess.BoundExamples
import SolveChess.Corner

/-! # Two complete draws

A draw needs a guarantee for each side. In both endings below Black has
only a king, so the lone-king rule gives White's guarantee with no table.
Black's guarantee comes from a bound table in the queen ending and from
the corner defense in the pawn ending.
-/

namespace SolveChess.BoundExamples

open Bounds Frozen

theorem lone : OnlyKing .black root.board := by decide +kernel

/-- From halfmove 98 the queen ending is a draw after any history. White
    plays any legal move and claims at 100. Black declares a king move. -/
def drawFrom98 {s : GameState} (here : s.position = root) (clock : 98 ≤ s.halfMoveClock) :
    SolutionFrom s :=
  Bounds.draw (white := drawTable.upper) (black := loneKing .black)
    (Table.upper_ok drawTable_ok) (loneKing_ok _ .black)
    (by rw [here, show drawTable.upper root = 98 by decide +kernel]; exact clock)
    (by rw [here, loneKing_eq_zero lone]; exact Nat.zero_le _)
    (by rw [here]; decide) (by rw [here]; decide)

theorem drawFrom98_outcome {s : GameState} (here : s.position = root)
    (clock : 98 ≤ s.halfMoveClock) : (drawFrom98 here clock).outcome = .draw := rfl

/-- The same position is a win one halfmove earlier. -/
def winThrough97 {s : GameState} (here : s.position = root) (clock : s.halfMoveClock ≤ 97)
    (reps : repetitionCount s < 5)
    (seen : ∀ p ∈ [afterCheck, corner, edge], s.history.count (positionKey p) < 2) :
    SolutionFrom s :=
  .whiteWins _ (win here clock reps seen)

-- The proofs inside a solution are erased and may use classical choice.
-- The strategies it plays are audited separately in BoundExamples.
/-- info: 'SolveChess.BoundExamples.drawFrom98' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms drawFrom98

end SolveChess.BoundExamples

namespace SolveChess.Corner

open Bounds Frozen

theorem board_lone (w k a : Square) : OnlyKing .black (board w k a) := by
  intro sq piece h color
  rcases occupant h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · cases color
  · rfl
  · cases color

private theorem lone {p : Position} (hp : Inside p) : OnlyKing .black p.board := by
  obtain ⟨w, k, a, hb, _⟩ := hp
  rw [hb]
  exact board_lone w k a

private theorem alive {p : Position} (hp : Inside p) : ¬ Mate .black p := by
  rintro ⟨mate, turn⟩
  obtain ⟨w, k, a, hb, h⟩ := hp
  have side : p.sideToMove = .white := by
    cases hs : p.sideToMove <;> simp_all [Color.opponent]
  rw [side] at h
  have safe : ¬ InCheck (board w k a) .black := (admissible_iff.mp h).2.2.2.2.2
  have check := mate.1
  rw [hb, side] at check
  exact OnlyKing.no_check (board_lone w k a) safe check

/-- Every admitted corner position is a draw at every clock and after
    every history. Black holds the corner. White cannot lose to a lone king. -/
def solution {s : GameState} (hs : Inside s.position) : SolutionFrom s :=
  .draw (Bounds.defend (fun _ => false) .black (loneKing .black) (claimLimit s))
    (Bounds.defend_safe (loneKing_ok _ .black) (fun _ h => by simp at h)
      (by rw [loneKing_eq_zero (lone hs)]; exact Nat.zero_le _) (alive hs))
    defend (non_losing hs)

theorem solution_outcome {s : GameState} (hs : Inside s.position) :
    (solution hs).outcome = .draw := rfl

/-- info: 'SolveChess.Corner.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms solution

/-- The corner defense is also an upper bound of zero for White. -/
theorem upper (b : Blocked) (p : Position) : UpperOK b .white (ofDefense table) p :=
  ofDefense_ok valid b p

end SolveChess.Corner
