import Certs.FourPawn.White
import Certs.FourPawn.Black

/-! # Two pawns each is a draw, replayed by the kernel

Kings stand on e1 and e8, white pawns on d2 and e2 and black pawns on d7
and e7. White is to move.
`lake exe endings --from "4k3/3pp3/8/8/8/8/3PP3/4K3 w" --hold-for black --export Certs/FourPawn` and
the same command with `--hold-for white` each searched for one side's
defense and wrote its certificate. The kernel checked every entry in
`White.ok` and `Black.ok`. No compiled check is trusted here.

Each certificate bounds one attacker at zero. Black's defense reads the
tree in `Certs.FourPawn.White`, and White's defense reads the tree in
`Certs.FourPawn.Black`. Where the attacker has only a king, the lone-king
rule gives the bound and the tree needs no entry.

The pawns can capture and pass each other, and both sides can promote
with pawns still on the board. The searches that found the entries let the
defender give up. It never promotes, and it counts a position as lost
once the attacker has a piece other than its king and pawns. Those limits
shaped the search. The theorems below have none of them. The attacker may
play any legal move, every promotion included, and the entries answer
each one.

This is a specified start. Nothing here says the ordinary opening can
reach it.
-/

namespace Certs.FourPawn

open SolveChess SolveChess.Bounds SolveChess.Frozen SolveChess.Replay SolveChess.Square

/-- Kings on e1 and e8, white pawns on d2 and e2, black pawns on d7 and e7,
    White to move. -/
def start : Position :=
  ⟨(((((Board.empty.set e1 (some ⟨.white, .king⟩)).set d2 (some ⟨.white, .pawn⟩)).set e2 (some ⟨.white, .pawn⟩)).set e8 (some ⟨.black, .king⟩)).set d7 (some ⟨.black, .pawn⟩)).set e7 (some ⟨.black, .pawn⟩),
    .white, .none, none⟩

/-- Upper bounds on a White win: Black's defense. -/
def whiteBound : Upper := White.root.upper (loneKing .white)

/-- Upper bounds on a Black win: White's defense. -/
def blackBound : Upper := Black.root.upper (loneKing .black)

theorem white_ok (p : Position) : UpperOK noKeys .white whiteBound p :=
  Tree.upper_ok (loneKing_ok _ .white) (loneKing_respects .white) White.ok p

theorem black_ok (p : Position) : UpperOK noKeys .black blackBound p :=
  Tree.upper_ok (loneKing_ok _ .black) (loneKing_respects .black) Black.ok p

theorem whiteBound_start : whiteBound start = 0 := by decide +kernel

theorem blackBound_start : blackBound start = 0 := by decide +kernel

theorem not_mate (c : Color) : ¬ Mate c start := fun mate =>
  absurd (mateB_iff.mpr mate) (by cases c <;> decide +kernel)

/-- Black never loses from the start, at any clock and after any history. -/
theorem black_holds (clock : Nat) (history : List PositionKey) :
    ForcesAtLeastDraw .black (defend noKeys .white whiteBound (claimLimit ⟨start, clock, history⟩))
      ⟨start, clock, history⟩ :=
  defend_safe white_ok (fun _ h => by simp [noKeys] at h)
    (by rw [whiteBound_start]; exact Nat.zero_le _) (not_mate .white)

/-- White never loses from the start, at any clock and after any history. -/
theorem white_holds (clock : Nat) (history : List PositionKey) :
    ForcesAtLeastDraw .white (defend noKeys .black blackBound (claimLimit ⟨start, clock, history⟩))
      ⟨start, clock, history⟩ :=
  defend_safe black_ok (fun _ h => by simp [noKeys] at h)
    (by rw [blackBound_start]; exact Nat.zero_le _) (not_mate .black)

/-- The start is a draw at every clock and after every history. -/
def solution (clock : Nat) (history : List PositionKey) : SolutionFrom ⟨start, clock, history⟩ :=
  .draw _ (white_holds clock history) _ (black_holds clock history)

theorem solution_outcome (clock : Nat) (history : List PositionKey) :
    (solution clock history).outcome = .draw := rfl

/-- info: 'Certs.FourPawn.whiteBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms whiteBound

/-- info: 'Certs.FourPawn.blackBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms blackBound

-- The proofs inside a solution are erased and may use classical choice.
/-- info: 'Certs.FourPawn.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms solution

end Certs.FourPawn
