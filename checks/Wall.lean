import SolveChess.Wall.Choice

/-! Test the material-independent stopping rule and its boundary. -/

namespace WallChecks

open SolveChess Wall Square Forward

def base := region.add Defenses.material

-- This board still has king and bishop moves. None of them can
-- prevent the automatic draw. A depth-zero proof needs no new rows.
#guard (fastLegalMoves reached.position).length == 9
#guard (fastLegalMoves openWall.position).length == 10
#guard !Defenses.material.covers reached
#guard base.covers reached
#guard !base.covers openWall
#guard (base.solve? reached 0 1).isSome
#guard (base.solve? openWall 0 1).isNone

example : HasValue reached .draw :=
  base.draw reached (region.covers Defenses.material locked)

-- An irrelevant raw en passant target changes neither the key nor
-- the verdict. A real one does, as proved by Wall.contrast.
def stale := { reached.position with enPassant := some h6 }
#guard region.contains stale
#guard !region.contains broken.position

-- The shape alone is insufficient. Bishops have to travel on their
-- own pawn color. A knight can jump over the wall.
def put (s : Square) (x : Piece) : Position :=
  { reached.position with board := reached.position.board.set s (some x) }
#guard !region.contains (put d2 ⟨.white, .bishop⟩)
#guard !region.contains (put b1 ⟨.white, .knight⟩)

-- Each player can stop at the wall with one defensive move.
def one (c : Color) (s : GameState) : Bool :=
  match (searchWith c (base.bound c) s 1 100).rows with
  | none => false
  | some rows =>
    let t := table s.position rows
    rows.length == 1 && t.checkUpperWith Bounds.noKeys c (base.bound c) &&
      t.upperWith (base.bound c) s.position == 0

#guard one .black before
#guard one .white openWall

end WallChecks

/-- info: 'SolveChess.DeadRegion.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.DeadRegion.add

/-- info: 'SolveChess.Wall.otherDraw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Wall.otherDraw

/-- info: 'SolveChess.Wall.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Wall.reduce

-- Audit the executable definitions separately from their proofs.

/-- info: 'SolveChess.Wall.takeFirst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Wall.takeFirst
