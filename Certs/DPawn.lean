import Certs.DPawn.White

/-! # White wins with one pawn, replayed by the kernel

White has a king on e1 and a pawn on d2. Black has a king on e8. White is
to move. `lake exe endings P --start "4k3/8/8/8/8/8/3P4/4K3 w" --export Certs/DPawn`
wrote the entries in `Certs.DPawn.White`, each a position with a lower
bound on the last clock at which White still wins. The kernel checked
every entry in `White.ok`. No compiled check is trusted here.

The strategy reads the tree and never searches. It plays the first legal
move that keeps the bound.
-/

namespace Certs.DPawn

open SolveChess SolveChess.Bounds SolveChess.Frozen SolveChess.Replay SolveChess.Square

/-- White king e1 and pawn d2 against a black king on e8, White to move. -/
def start : Position :=
  ⟨((Board.empty.set e1 (some ⟨.white, .king⟩)).set d2 (some ⟨.white, .pawn⟩)).set
    e8 (some ⟨.black, .king⟩), .white, .none, none⟩

/-- Lower bounds on the last clock at which White wins. -/
def whiteBound : Lower := White.root.lower

theorem white_ok (p : Position) : LowerOK noKeys .white whiteBound p :=
  Tree.lower_ok White.ok p

theorem whiteBound_start : whiteBound start = 92 := by decide +kernel

/-- White forces mate from the start at any clock up to 91, when the game
    begins there. -/
theorem white_wins {clock : Nat} (early : clock < 92) :
    ForcesWin .white (attack noKeys .white whiteBound) ⟨start, clock, [positionKey start]⟩ :=
  attack_wins_fresh white_ok (Tree.lower_respects _) (by rw [whiteBound_start]; exact early)

/-- The start is a win for White at clock zero. -/
def solution : SolutionFrom ⟨start, 0, [positionKey start]⟩ :=
  .whiteWins _ (white_wins (by decide))

theorem solution_outcome : solution.outcome = .whiteWins := rfl

/-- info: 'Certs.DPawn.whiteBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms whiteBound

-- The proof inside a solution is erased and may use classical choice.
/-- info: 'Certs.DPawn.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms solution

-- White's first move from the tree, with no search.
#guard attack noKeys .white whiteBound ⟨start, 0, [positionKey start]⟩ == .move ⟨e1, e2, none⟩

end Certs.DPawn
