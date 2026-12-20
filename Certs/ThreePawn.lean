import Certs.ThreePawn.White

/-! # White wins with two pawns against one, replayed by the kernel

White has a king on e1 and pawns on d2 and e2. Black has a king on e8 and
a pawn on d7. White is to move.
`lake exe endings --from "4k3/3p4/8/8/8/8/3PP3/4K3 w" --win-for white --export Certs/ThreePawn`
wrote the entries in `Certs.ThreePawn.White`, each a position with a lower
bound on the last clock at which White still wins. The kernel checked
every entry in `White.ok`. No compiled check is trusted here.

The pawns of this start can capture and pass each other, so both sides
can promote with pawns still on the board. The search that found the
entries looked for White's win alone. White never underpromotes, never
makes a second queen, and gives up wherever Black promotes. Those limits
shaped the search. The theorem below has none of them. Black may play any
legal move, and the entries answer every one.

This is a specified start. Nothing here says the ordinary opening can
reach it.
-/

namespace Certs.ThreePawn

open SolveChess SolveChess.Bounds SolveChess.Frozen SolveChess.Replay SolveChess.Square

/-- White king e1 and pawns d2 and e2 against a black king on e8 and a
    pawn on d7, White to move. -/
def start : Position :=
  ⟨((((Board.empty.set e1 (some ⟨.white, .king⟩)).set d2 (some ⟨.white, .pawn⟩)).set
    e2 (some ⟨.white, .pawn⟩)).set e8 (some ⟨.black, .king⟩)).set d7 (some ⟨.black, .pawn⟩),
    .white, .none, none⟩

/-- Lower bounds on the last clock at which White wins. -/
def whiteBound : Lower := White.root.lower

theorem white_ok (p : Position) : LowerOK noKeys .white whiteBound p :=
  Tree.lower_ok White.ok p

theorem whiteBound_start : whiteBound start = 150 := by decide +kernel

/-- White forces mate from the start at any clock below the bound, when
    the game begins there. -/
theorem white_wins {clock : Nat} (early : clock < 150) :
    ForcesWin .white (attack noKeys .white whiteBound) ⟨start, clock, [positionKey start]⟩ :=
  attack_wins_fresh white_ok (Tree.lower_respects _) (by rw [whiteBound_start]; exact early)

/-- The start is a win for White at clock zero. -/
def solution : SolutionFrom ⟨start, 0, [positionKey start]⟩ :=
  .whiteWins _ (white_wins (by decide))

theorem solution_outcome : solution.outcome = .whiteWins := rfl

/-- info: 'Certs.ThreePawn.whiteBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms whiteBound

-- The proof inside a solution is erased and may use classical choice.
/-- info: 'Certs.ThreePawn.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms solution

end Certs.ThreePawn
