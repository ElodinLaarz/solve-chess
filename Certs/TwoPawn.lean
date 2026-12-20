import Certs.TwoPawn.White
import Certs.TwoPawn.Black

/-! # The two-pawn start is a draw, replayed by the kernel

Kings stand on e1 and e8 and pawns on d2 and d7, with White to move.
`lake exe endings --from "4k3/3p4/8/8/8/8/3P4/4K3 w" --hold-for black --export Certs/TwoPawn`
and the same command with `--hold-for white` each searched for one side's
defense and wrote its certificate. Without `--hold-for` the command
solves every position play can reach and writes the same entries. The
kernel checked every entry in `White.ok` and `Black.ok`. No compiled
check is trusted here.

Each certificate bounds one attacker at zero. Black's defense reads the
tree in `Certs.TwoPawn.White`, and White's defense reads the tree in
`Certs.TwoPawn.Black`. Where the attacker has only a king, the lone-king
rule gives the bound and the tree needs no entry.

Both sides can promote here, so neither guarantee comes from the
lone-king rule alone. This is a specified start. Nothing here says the
ordinary opening can reach it.
-/

namespace Certs.TwoPawn

open SolveChess SolveChess.Bounds SolveChess.Frozen SolveChess.Replay SolveChess.Square

/-- Kings on e1 and e8, pawns on d2 and d7, White to move. -/
def start : Position :=
  ⟨(((Board.empty.set e1 (some ⟨.white, .king⟩)).set d2 (some ⟨.white, .pawn⟩)).set
    e8 (some ⟨.black, .king⟩)).set d7 (some ⟨.black, .pawn⟩), .white, .none, none⟩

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

/-- info: 'Certs.TwoPawn.whiteBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms whiteBound

/-- info: 'Certs.TwoPawn.blackBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms blackBound

-- The proofs inside a solution are erased and may use classical choice.
/-- info: 'Certs.TwoPawn.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms solution

/-- Let the two defenses play each other and say how the game ends. This
    is a test of the strategies. The guarantees above cover every game. -/
def playOut (white : Strategy .white) (black : Strategy .black) : Nat → Nat → GameState → String
  | 0, plies, _ => s!"still playing after {plies} plies"
  | fuel + 1, plies, s =>
    if IsCheckmate s.position then s!"checkmate after {plies} plies"
    else if ¬ HasLegalMove s.position then s!"stalemate after {plies} plies"
    else if OnlyNonAdjacentKings s.position.board then s!"bare kings after {plies} plies"
    else
      match (if s.position.sideToMove = .white then white s else black s) with
      | .move m =>
        if IsLegalMove s.position m then
          let t := stepState s m
          playOut white black fuel (plies + 1)
            { t with position := { t.position with board := t.position.board.pack } }
        else s!"illegal move after {plies} plies"
      | .claimDrawNow =>
        if CanClaimDrawNow s then s!"draw claimed after {plies} plies" else "invalid claim"
      | .claimDrawWithMove m =>
        if IsLegalMove s.position m ∧ CanClaimDrawAfter s m then
          s!"draw claimed with a declared move after {plies} plies"
        else "invalid claim"

/-- The start with no earlier position. -/
def fresh : GameState := ⟨start, 0, [positionKey start]⟩

-- White's first move from the tree, with no search.
#guard defend noKeys .black blackBound (claimLimit fresh) fresh == .move ⟨e1, e2, none⟩

-- Against each other the two defenses trade down to bare kings.
#guard playOut (defend noKeys .black blackBound (claimLimit fresh))
  (defend noKeys .white whiteBound (claimLimit fresh)) 400 0 fresh == "bare kings after 20 plies"

end Certs.TwoPawn
