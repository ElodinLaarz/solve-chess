import Certs.FourPawn.Black
import SolveChess.Regions.Credit

/-! # White's defense of the four-pawn start, without Black's

`Certs.FourPawn.Black` bounds the attacker Black, so it holds White's defense.
Importing `Certs.FourPawn` would replay both sides. The guarantee is the one
`Certs.FourPawn.white_holds` states. -/

namespace Certs.Regions.Explicit.FourPawn

open SolveChess SolveChess.Regions SolveChess.Replay SolveChess.Square

def start : Position :=
  ⟨(((((Board.empty.set e1 (some ⟨.white, .king⟩)).set d2 (some ⟨.white, .pawn⟩)).set
    e2 (some ⟨.white, .pawn⟩)).set e8 (some ⟨.black, .king⟩)).set
    d7 (some ⟨.black, .pawn⟩)).set e7 (some ⟨.black, .pawn⟩),
    .white, .none, none⟩

def bound : Bounds.Upper := explicit Certs.FourPawn.Black.root

theorem start_ok : startOK bound start 0 = true := by decide +kernel

/-- White never loses from the start, at any clock and after any history. -/
theorem white_holds (clock : Nat) (history : List PositionKey) :
    ForcesAtLeastDraw .white (whitePlay bound ⟨start, clock, history⟩)
      ⟨start, clock, history⟩ := by
  have h := start_ok
  simp only [startOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Regions.white_holds (explicit_ok Certs.FourPawn.Black.ok)
    (by simp only [startOK, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.le_trans h.1 (Nat.zero_le _), h.2⟩)

/-- info: 'Certs.Regions.Explicit.FourPawn.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bound

/-- info: 'Certs.Regions.Explicit.FourPawn.white_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms white_holds

end Certs.Regions.Explicit.FourPawn
