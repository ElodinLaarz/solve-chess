import SolveChess.Wall.Route

/-! # Identical placement and clock, different terminal status

Two king moves replace a king move and the earlier single pawn push.
The last push now travels two squares. Black can open the wall by
capturing en passant and can reach mate with White's cooperation.
-/

namespace SolveChess.Wall

open Square OpeningCertificate

def delayed : List Move :=
  exchanges.take 44 ++ [⟨d2, c2, none⟩, ⟨d7, d5, none⟩, ⟨c2, d1, none⟩] ++
  exchanges.drop 47 ++ [⟨a2, a4, none⟩]

def openWall : GameState := delayed.foldl stepState initialState
def breakWall : Move := ⟨b4, a3, none⟩

def afterBreak : List Move :=
  [⟨f2, g2, none⟩, ⟨a3, a2, none⟩, ⟨g2, h2, none⟩, ⟨a2, a1, some .queen⟩,
   ⟨h2, g2, none⟩, ⟨a1, b1, none⟩, ⟨g2, h2, none⟩, ⟨a5, a4, none⟩,
   ⟨h2, g2, none⟩, ⟨a4, a3, none⟩, ⟨g2, h2, none⟩, ⟨a3, a2, none⟩,
   ⟨h2, g2, none⟩, ⟨a2, a1, some .queen⟩, ⟨g2, h2, none⟩, ⟨f8, g7, none⟩,
   ⟨f1, g2, none⟩, ⟨b1, g1, none⟩]

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem stillPlaying : Ongoing openWall :=
  Ongoing.of_legalMove (m := breakWall) (by decide +kernel)
    (live_of_path (ms := afterBreak) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem alsoReachable : ReachableState openWall :=
  .replay .initial (ms := delayed) (legal_to_live (by decide +kernel)
    (by decide +kernel) stillPlaying.not_deadPosition)

theorem contrast :
    reached.position.board = openWall.position.board ∧
    reached.position.sideToMove = openWall.position.sideToMove ∧
    reached.position.castling = openWall.position.castling ∧
    reached.halfMoveClock = openWall.halfMoveClock ∧
    effectiveEnPassant reached.position = none ∧
    effectiveEnPassant openWall.position = some a3 ∧
    IsDeadPosition reached.position ∧ ¬ IsDeadPosition openWall.position := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, region.dead locked, stillPlaying.not_deadPosition⟩ <;>
    decide +kernel

theorem rejected : region.contains openWall.position = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => stillPlaying.not_deadPosition (region.dead h)

/-- info: 'SolveChess.Wall.alsoReachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms alsoReachable

/-- info: 'SolveChess.Wall.contrast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms contrast

end SolveChess.Wall
