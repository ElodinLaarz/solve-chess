import SolveChess.Duel.White
import SolveChess.Duel.Black
import SolveChess.Duel.Route
import SolveChess.Frontier

/-! # Solving the two-pawn start

Neither strategy uses the other player's chosen replies as assumptions.
The clock and the history are taken from the actual game.
-/

namespace SolveChess.Duel

open Bands Bounds Frozen

/-- The opening search can reuse either defense wherever its bound
    applies, including positions far from the original target. -/
def bound : Color → Upper
  | .white => upper .white againstWhite
  | .black => upper .black againstBlack

def defenses : Forward.Defenses where
  bound := bound
  respects := by intro c; cases c <;> exact Bands.respects _ _
  valid := by
    intro c
    cases c
    · exact Bands.ok ((Bool.and_eq_true _ _).mp whiteChecked).2
    · exact Bands.ok ((Bool.and_eq_true _ _).mp blackChecked).2

def solution {s : GameState} (here : s.position = start) : SolutionFrom s :=
  Bands.draw s againstWhite againstBlack
    (by rw [here]; exact whiteChecked) (by rw [here]; exact blackChecked)

theorem draw {s : GameState} (here : s.position = start) : HasValue s .draw :=
  (solution here).hasValue

theorem initial_draw : HasValue initial .draw := draw rfl

theorem reached_draw : ReachableState reached ∧ HasValue reached .draw :=
  ⟨reachable, draw board⟩

theorem must_deviate {c : Color} {f : Strategy c} (win : ForcesWin c f initialState) :
    ¬ OpeningCertificate.Permits c f initialState exchanges :=
  OpeningCertificate.must_deviate line reached_draw.2 win

def white (s : GameState) : Strategy .white :=
  defend noKeys .black (upper .black againstBlack) (claimLimit s)

def black (s : GameState) : Strategy .black :=
  defend noKeys .white (upper .white againstWhite) (claimLimit s)

theorem plays {s : GameState} (here : s.position = start) :
    ForcesAtLeastDraw .white (white s) s ∧ ForcesAtLeastDraw .black (black s) s := by
  have proof (c : Color) (gs : Region) (ok : accepts c gs start = true) :
      ForcesAtLeastDraw c.opponent (defend noKeys c (upper c gs) (claimLimit s)) s := by
    simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact defend_safe (Bands.ok ok.2) (fun _ h => by contradiction)
      (by rw [here, upper, if_pos ok.1.1]; exact Nat.zero_le _) (by rw [here]; exact ok.1.2)
  exact ⟨proof .black _ blackChecked, proof .white _ whiteChecked⟩

private def firstMoves (s : GameState) (sol : SolutionFrom s) : Bool := Id.run do
  let .draw w _ b _ := sol | return false
  let .move m := w s | return false
  let t := stepState s m
  let .move n := b t | return false
  return w s == white s s && b t == black s t &&
    decide (IsLegalMove s.position m) && decide (IsLegalMove t.position n)

#guard firstMoves initial (solution rfl)
#guard firstMoves reached (solution board)

/-- info: 'SolveChess.Duel.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bound

/-- info: 'SolveChess.Duel.white' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms white

/-- info: 'SolveChess.Duel.black' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms black

/-- info: 'SolveChess.Duel.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms solution

/-- info: 'SolveChess.Duel.reached_draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reached_draw

end SolveChess.Duel
