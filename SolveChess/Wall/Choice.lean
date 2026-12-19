import SolveChess.Wall.Contrast
import SolveChess.Horizon.Join

/-! # The only move that can keep the game going

On the board with a live en passant target Black can choose a draw.
For the value of the game only the en passant branch remains. A
winning continuation there wins here. Otherwise White can defend
here and both players have a non-losing strategy.
-/

namespace SolveChess.Wall

open Square

set_option Elab.async false
set_option maxRecDepth 4096

theorem canClose : ForcesAtLeastDraw .white (fun _ => .move close) before :=
  .ownMove ongoing rfl rfl (by decide +kernel) (.terminal automatic (.inr rfl))

theorem otherDraw {m : Move} (legal : IsLegalMove openWall.position m) (diff : m ≠ breakWall) :
    AutomaticOutcome (stepState openWall m) .draw := by
  obtain ⟨g, _, ok⟩ := List.any_eq_true.mp locked
  have fits := (show g.Locked reached.position from of_decide_eq_true ok).1
  rw [contrast.1] at fits
  apply AutomaticOutcome.deadPosition
  apply Locked.dead (g := g)
  apply fits.step legal
  intro ep
  have target : openWall.position.enPassant = some a3 := by decide +kernel
  have side : openWall.position.sideToMove = .black := by rfl
  obtain ⟨_, df, dr, _, dest, _, _, promo⟩ := ep
  rw [target] at dest
  have toA := Option.some.inj dest
  rw [← toA] at df dr
  rcases m with ⟨⟨f, r⟩, t, promotion⟩
  simp only [side, pawnDir, Square.fileDiff, Square.rankDiff, a3] at df dr
  apply diff
  have hf : f = 1 := by omega
  have hr : r = 3 := by omega
  simp only [breakWall, b4, hf, hr, Move.mk.injEq]
  exact ⟨rfl, toA.symm, promo⟩

def wait : Move := ⟨c8, d8, none⟩

theorem canWait : ForcesAtLeastDraw .black (fun _ => .move wait) openWall := by
  have legal : IsLegalMove openWall.position wait := by decide +kernel
  exact .ownMove stillPlaying rfl rfl legal (.terminal (otherDraw legal (by decide)) (.inr rfl))

def broken := stepState openWall breakWall

theorem breakLegal : IsLegalMove openWall.position breakWall := by decide +kernel

/-- The witness after the capture also survives the history and clock
    checks for an actual game. Both players cooperate in this line. -/
theorem mateLine : LegalLine broken afterBreak ∧
    IsCheckmate (afterBreak.foldl stepState broken).position := by
  have mate : IsCheckmate (afterBreak.foldl stepState broken).position := by decide +kernel
  exact ⟨OpeningCertificate.legal_to_live (by decide +kernel) (by decide +kernel)
    (fun dead => not_checkmate_of_deadPosition dead mate), mate⟩

theorem onlyContinuation {m : Move} (legal : IsLegalMove openWall.position m) :
    Ongoing (stepState openWall m) ↔ m = breakWall := by
  constructor
  · intro live
    exact Classical.byContradiction fun ne => live ⟨_, otherDraw legal ne⟩
  · rintro rfl
    exact mateLine.1.1.1

theorem whiteDefense {w : Strategy .white} (safe : ForcesAtLeastDraw .white w broken) :
    ForcesAtLeastDraw .white w openWall := by
  refine .oppTurn stillPlaying rfl (fun _ => .inr rfl) (fun _ _ _ => .inr rfl) ?_
  intro m leg
  by_cases eq : m = breakWall
  · subst m
    exact safe
  exact .terminal (otherDraw leg eq) (.inr rfl)

def takeFirst (b : Strategy .black) : Strategy .black :=
  fun s => if s.history.length = openWall.history.length then .move breakWall else b s

theorem blackAttack {b : Strategy .black} (win : ForcesWin .black b broken) :
    ForcesWin .black (takeFirst b) openWall := by
  refine .ownMove stillPlaying rfl (by simp [takeFirst]) breakLegal ?_
  apply Horizon.keepLaterActions win
  intro t later
  change openWall.history.length + 1 ≤ t.history.length at later
  exact (if_neg (show t.history.length ≠ openWall.history.length by omega)).symm

def reduce (tail : SolutionFrom broken) : SolutionFrom openWall :=
  match tail with
  | .whiteWins w win => .draw w (whiteDefense win.toForcesAtLeastDraw) _ canWait
  | .blackWins b win => .blackWins (takeFirst b) (blackAttack win)
  | .draw w safe _ _ => .draw w (whiteDefense safe) _ canWait

end SolveChess.Wall
