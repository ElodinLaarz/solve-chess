import SolveChess.Prune

/-! A king takes the last pawn, leaving a knight that cannot mate. -/

namespace MaterialChecks

open SolveChess SolveChess.Bounds Square

def board (extra : PieceKind) : Board :=
  ((Board.empty.set a1 (some ⟨.white, .king⟩)).set b1 (some ⟨.white, extra⟩)).set
    h8 (some ⟨.black, .king⟩)

def start : Position :=
  ⟨(board .knight).set h7 (some ⟨.white, .pawn⟩), .black, .none, none⟩

def state : GameState := ⟨start, 0, [positionKey start]⟩
def take : Move := ⟨h8, h7, none⟩
def row : Table := .ofList [⟨start, 0⟩]
def empty : Table := .ofList []

theorem dead : IsDeadPosition (applyMove start take) :=
  MinorMaterial.dead (by decide +kernel) (by decide +kernel)

def solution : SolutionFrom state :=
  Table.materialDraw state row empty (by decide +kernel) (by decide +kernel)

example : HasValue state .draw := solution.hasValue

#guard row.defense .white state state == .move take
#guard !row.checkUpperWith noKeys .white (loneKing .white)
#guard !(empty.holds .white start)
#guard decide (MinorMaterial (board .bishop))
#guard !decide (MinorMaterial (board .queen))
#guard !decide (MinorMaterial (board .rook))
#guard !decide (MinorMaterial ((board .knight).set c1 (some ⟨.black, .bishop⟩)))
#guard !decide (MinorMaterial ((board .knight).set c1 (some ⟨.black, .king⟩)))

-- Dropping a required reply causes a cascade through its parents.
-- The rollback must also restore the shared parent of two alternatives.
def graph : Prune.Graph :=
  ⟨#[1, 2, 1, 1, 1], #[[], [0], [1], [1], []]⟩
#guard Prune.trim graph 0 #[1, 2, 3, 4] == #[1, 1, 0, 1, 0]
#guard Prune.trim graph 0 #[4, 3, 2, 1] == #[1, 1, 1, 0, 0]

end MaterialChecks

/-- info: 'SolveChess.MinorMaterial.dead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.MinorMaterial.dead

/-- info: 'SolveChess.Bounds.materialBound' does not depend on any axioms -/
#guard_msgs in #print axioms SolveChess.Bounds.materialBound

/-- info: 'SolveChess.Bounds.Table.defense' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Bounds.Table.defense

/-- info: 'SolveChess.Bounds.Table.materialDraw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Bounds.Table.materialDraw

namespace PruneChecks

open SolveChess Bounds

private def collision : Table :=
  ⟨#[⟨MaterialChecks.start, 0⟩, ⟨initialPosition, 0⟩], fun _ => some 0⟩

example : (Prune.smaller .white initialPosition collision 1).entries.size = 2 := by
  decide +kernel

#guard Prune.trim ⟨#[1], #[[]]⟩ 1 #[0] == #[1]
#guard Prune.trim ⟨#[1], #[[]]⟩ 0 #[2] == #[1]
#guard Prune.trim ⟨#[1, 1], #[[], [2]]⟩ 0 #[1] == #[1, 1]

-- A compiled lookup must skip the fallback after finding a zero bound.
private def unexpected : Upper := fun _ => panic! "unexpected fallback"

#guard (Table.ofList [⟨initialPosition, 0⟩]).upperWith unexpected initialPosition == 0
#guard preferZero (fun _ => 0) unexpected initialPosition == 0
#guard preferZero (fun _ => 3) (fun _ => 1) initialPosition == 1

end PruneChecks
