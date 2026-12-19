import SolveChess.Replay
import SolveChess.BoundExamples

/-! # The queen ending replayed from trees

The two tables of `BoundExamples` are stored here as search trees of
position codes. The kernel accepts both. Four damaged copies are
rejected, each for a different reason.
-/

namespace SolveChess.ReplayExamples

open Bounds Frozen Replay BoundExamples

/-- The four-entry win of `BoundExamples.winTable`. -/
def winTree : Tree :=
  .ofList [(code root, 98), (code afterCheck, 99), (code corner, 150), (code edge, 150)]

theorem winTree_ok : winTree.all (Tree.lowerEntry .white winTree) = true := by decide +kernel

/-- White wins through halfmove 97 when the game starts at the root. -/
theorem win {clock : Nat} (early : clock ≤ 97) :
    ForcesWin .white (attack noKeys .white winTree.lower) ⟨root, clock, [positionKey root]⟩ :=
  attack_wins_fresh (Tree.lower_ok winTree_ok) (Tree.lower_respects _)
    (by rw [show winTree.lower root = 98 by decide +kernel]; omega)

/-- The root and its 27 successors, as in `BoundExamples.drawTable`. -/
def drawTree : Tree :=
  .ofList ((code root, 98) :: (legalMoves root).map fun m => (code (applyMove root m), 99))

theorem drawTree_ok : drawTree.all (Tree.upperEntry .white noRule drawTree) = true := by
  decide +kernel

/-- From halfmove 98 Black holds the draw after any history. -/
theorem hold {s : GameState} (here : s.position = root) (clock : 98 ≤ s.halfMoveClock) :
    ForcesAtLeastDraw .black (defend noKeys .white (drawTree.upper noRule) (claimLimit s)) s := by
  refine defend_safe (Tree.upper_ok (noRule_ok .white) noRule_respects drawTree_ok)
    (fun _ h => by simp [noKeys] at h) ?_ ?_
  · rw [here, show drawTree.upper noRule root = 98 by decide +kernel]
    exact clock
  · rw [here]
    exact fun mate => absurd (mateB_iff.mpr mate) (by decide +kernel)

/-! ## Damaged copies -/

/-- A bound one too high. From 98 the quiet move arrives at 99 and Black
    then reaches 100. -/
def tooHigh : Tree :=
  .ofList [(code root, 99), (code afterCheck, 99), (code corner, 150), (code edge, 150)]

/-- A reply is missing. After `Qc7+` Black can go to a6, which no entry covers. -/
def missing : Tree :=
  .ofList [(code root, 98), (code afterCheck, 99), (code corner, 150)]

/-- The same four entries with the root on top and the other three on the
    wrong side of it. `find` never reaches the position after `Qc7+`, so
    the root's own check fails. A hidden entry claims nothing. It can only
    cost the entries that need it. -/
def unordered : Tree :=
  let rest := Tree.ofList [(code afterCheck, 99), (code corner, 150), (code edge, 150)]
  if code afterCheck < code root then .node .leaf (code root) 98 rest
  else .node rest (code root) 98 .leaf

/-- A number that is the code of no position. Its top square holds the
    digit 13, which stands for no piece. -/
def noPosition : Tree := winTree.insert (code root + 4096 * 13 * 16 ^ 63) 98

#guard winTree.all (Tree.lowerEntry .white winTree)
#guard drawTree.all (Tree.upperEntry .white noRule drawTree)
#guard !tooHigh.all (Tree.lowerEntry .white tooHigh)
#guard !missing.all (Tree.lowerEntry .white missing)
#guard !unordered.all (Tree.lowerEntry .white unordered)
#guard !noPosition.all (Tree.lowerEntry .white noPosition)

-- The strategies read the trees and play the moves of `BoundExamples`.
#guard attack noKeys .white winTree.lower ⟨root, 97, [positionKey root]⟩ ==
  .move ⟨Square.h2, Square.c7, none⟩
#guard winTree.lower root == 98 && drawTree.upper noRule root == 98

/-- info: 'SolveChess.ReplayExamples.winTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms winTree

end SolveChess.ReplayExamples
