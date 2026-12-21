import SolveChess.BoundTable

/-! Repetition checks that reduce in the kernel even on equal boards. -/

namespace SolveChess

open Bounds

namespace Perpetual

def copies (s : GameState) :=
  (s.history.filter (sameKey (positionKey s.position))).length

theorem copies_eq (s : GameState) : repetitionCount s = copies s := by
  have eq (x : PositionKey) : sameKey x = fun y => y == x := by
    funext y
    apply Bool.eq_iff_iff.mpr
    rw [sameKey_iff, beq_iff_eq, eq_comm]
  simp [copies, eq, repetitionCount, List.count, List.countP_eq_length_filter]

end Perpetual

def claimNowB (s : GameState) : Bool :=
  decide (Perpetual.copies s ≥ 3 ∨ s.halfMoveClock ≥ 100)

def claimAfterB (s : GameState) (m : Move) : Bool := claimNowB (stepState s m)

@[simp] theorem claimNowB_iff {s : GameState} : claimNowB s = true ↔ CanClaimDrawNow s := by
  simp only [claimNowB, decide_eq_true_eq, CanClaimDrawNow, Perpetual.copies_eq]

@[simp] theorem claimAfterB_iff {s : GameState} {m : Move} :
    claimAfterB s m = true ↔ CanClaimDrawAfter s m :=
  claimNowB_iff

end SolveChess
