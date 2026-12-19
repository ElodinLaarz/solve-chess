import Certs.Corner.White

/-! # The corner draw from one start, replayed by the kernel

White has a king on e1 and a pawn on a4. Black has a king on a8 and is to
move. `lake exe endings P --start "k7/8/8/8/P7/8/8/4K3 b" --export Certs/Corner`
wrote the 183 entries in `Certs.Corner.White`. The kernel checked each of
them in `White.ok`. No compiled check is trusted here.

Black's guarantee reads the tree, and where White has only a king it
reads the lone-king rule. White's guarantee is the lone-king rule alone.
-/

namespace Certs.Corner

open SolveChess SolveChess.Bounds SolveChess.Frozen SolveChess.Replay SolveChess.Square

/-- White king e1 and pawn a4 against a black king on a8, Black to move. -/
def start : Position :=
  ⟨((Board.empty.set e1 (some ⟨.white, .king⟩)).set a4 (some ⟨.white, .pawn⟩)).set
    a8 (some ⟨.black, .king⟩), .black, .none, none⟩

/-- Upper bounds on a White win: the tree beside the lone-king rule. -/
def whiteBound : Upper := White.root.upper (loneKing .white)

theorem white_ok (p : Position) : UpperOK noKeys .white whiteBound p :=
  Tree.upper_ok (loneKing_ok _ .white) (loneKing_respects .white) White.ok p

theorem whiteBound_start : whiteBound start = 0 := by decide +kernel

theorem lone : OnlyKing .black start.board := by decide +kernel

theorem not_mate (c : Color) : ¬ Mate c start := fun mate =>
  absurd (mateB_iff.mpr mate) (by cases c <;> decide +kernel)

/-- The start is a draw at every clock and after every history. Black
    plays from the tree. White cannot lose to a lone king. -/
def solution (clock : Nat) (history : List PositionKey) : SolutionFrom ⟨start, clock, history⟩ :=
  Bounds.draw (white := whiteBound) (black := loneKing .black) white_ok (loneKing_ok _ .black)
    (by rw [whiteBound_start]; exact Nat.zero_le _)
    (by rw [loneKing_eq_zero lone]; exact Nat.zero_le _)
    (not_mate .white) (not_mate .black)

theorem solution_outcome (clock : Nat) (history : List PositionKey) :
    (solution clock history).outcome = .draw := rfl

/-- info: 'Certs.Corner.whiteBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms whiteBound

-- The proofs inside a solution are erased and may use classical choice.
/-- info: 'Certs.Corner.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms solution

-- Black's first move from the tree, with no search.
#guard defend noKeys .white whiteBound 100 ⟨start, 0, [positionKey start]⟩ == .move ⟨a8, a7, none⟩

end Certs.Corner
