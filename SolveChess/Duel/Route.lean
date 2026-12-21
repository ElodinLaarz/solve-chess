import SolveChess.Duel
import SolveChess.OpeningCertificate

/-! # A legal route from the opening to the two-pawn game

Both sides cooperate to make these exchanges. Reaching the position
once gives no player the power to force it.
-/

namespace SolveChess.Duel

open Square OpeningCertificate

def exchanges : List Move :=
  [⟨e2, e4, none⟩, ⟨e7, e5, none⟩, ⟨a2, a3, none⟩, ⟨a7, a6, none⟩,
   ⟨f1, a6, none⟩, ⟨f8, a3, none⟩, ⟨a6, b7, none⟩, ⟨a3, b2, none⟩,
   ⟨c1, b2, none⟩, ⟨c8, b7, none⟩, ⟨b2, e5, none⟩, ⟨b7, e4, none⟩,
   ⟨e5, c7, none⟩, ⟨e4, c2, none⟩, ⟨c7, b8, none⟩, ⟨c2, b1, none⟩,
   ⟨d1, b1, none⟩, ⟨d8, b8, none⟩, ⟨b1, h7, none⟩, ⟨b8, h2, none⟩,
   ⟨h7, Square.g7, none⟩, ⟨h2, Square.g2, none⟩, ⟨Square.g7, h8, none⟩, ⟨Square.g2, h1, none⟩,
   ⟨f2, f3, none⟩, ⟨f7, f6, none⟩, ⟨h8, f6, none⟩, ⟨h1, f3, none⟩,
   ⟨Square.g1, f3, none⟩, ⟨Square.g8, f6, none⟩, ⟨a1, a4, none⟩, ⟨a8, a5, none⟩,
   ⟨a4, Square.g4, none⟩, ⟨a5, Square.g5, none⟩, ⟨f3, Square.g5, none⟩, ⟨f6, Square.g4, none⟩,
   ⟨Square.g5, f7, none⟩, ⟨Square.g4, f2, none⟩, ⟨e1, f2, none⟩, ⟨e8, f7, none⟩,
   ⟨f2, e1, none⟩, ⟨f7, e8, none⟩]

def reached : GameState := exchanges.foldl stepState initialState

/-- This continuation witnesses possible mate, even though the defender
    has alternatives. It is only used to exclude dead positions. -/
def continuation : List Move :=
  [⟨e1, f2, none⟩, ⟨e8, f8, none⟩, ⟨f2, e3, none⟩, ⟨f8, Square.g8, none⟩,
   ⟨e3, d4, none⟩, ⟨Square.g8, h8, none⟩, ⟨d4, d5, none⟩, ⟨h8, Square.g8, none⟩,
   ⟨d5, d6, none⟩, ⟨Square.g8, h8, none⟩, ⟨d6, d7, none⟩, ⟨h8, Square.g8, none⟩,
   ⟨d2, d4, none⟩, ⟨Square.g8, h8, none⟩, ⟨d4, d5, none⟩, ⟨h8, Square.g8, none⟩,
   ⟨d5, d6, none⟩, ⟨Square.g8, h8, none⟩, ⟨d7, e7, none⟩, ⟨h8, Square.g8, none⟩,
   ⟨d6, d7, none⟩, ⟨Square.g8, h8, none⟩, ⟨d7, d8, some .queen⟩, ⟨h8, h7, none⟩,
   ⟨e7, f6, none⟩, ⟨h7, h6, none⟩, ⟨d8, h8, none⟩]

set_option Elab.async false
set_option maxRecDepth 4096

private theorem samePosition (p q : Position) (pieces : p.board = q.board)
    (turn : p.sideToMove = q.sideToMove) (castling : p.castling = q.castling)
    (ep : p.enPassant = q.enPassant) : p = q := by
  cases p
  cases q
  simp_all

theorem board : reached.position = start := by
  apply samePosition <;> decide +kernel

theorem clock : reached.halfMoveClock = 2 := by decide +kernel
theorem unique : once reached = true := by decide +kernel
theorem live : ¬ IsDeadPosition start :=
  live_of_path (ms := continuation) (by decide +kernel)

theorem line : LegalLine initialState exchanges :=
  legal_to_live (by decide +kernel) unique (by
    change ¬ IsDeadPosition reached.position
    rw [board]
    exact live)

theorem reachable : ReachableState reached := .replay .initial line

/-- info: 'SolveChess.Duel.reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reachable

end SolveChess.Duel
