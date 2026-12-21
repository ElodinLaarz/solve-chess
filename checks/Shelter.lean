import SolveChess.Shelter.Result
import SolveChess.Shelter.Cuts

/-! Regression tests for both opening policies and their handoff. -/

namespace ShelterChecks

open SolveChess SolveChess.Shelter Square

set_option Elab.async false

def threat : GameState :=
  ([⟨e2, e4, none⟩, ⟨g8, f6, none⟩, ⟨f1, c4, none⟩, ⟨f6, g8, none⟩,
    ⟨d1, h5, none⟩] : List Move).foldl stepState initialState

def protectedKing := stepState threat (flank .white)
def checkedKing := stepState protectedKing ⟨h5, f7, none⟩
def black := play .white 4 initialState (fun _ => 0)
def white := play .black 5 initialState (fun _ => 0)

#guard white initialState == .move ⟨a2, a3, none⟩
#guard black (stepState initialState ⟨e2, e4, none⟩) == .move ⟨g8, f6, none⟩
#guard black threat == .move ⟨g8, h6, none⟩
#guard matchesBoard .white threat.position.board

example : IsLegalMove protectedKing.position ⟨h5, f7, none⟩ := by decide +kernel
example : InCheck checkedKing.position.board .black := by decide +kernel
example : IsLegalMove checkedKing.position ⟨h6, f7, none⟩ := by decide +kernel

-- A landing square may hold a capturable piece. An extra defending
-- king or a checking knight invalidates the shortcut.
def alter (s : Square) (x : Piece) := threat.position.board.set s (some x)
#guard matchesBoard .white (alter h6 ⟨.white, .bishop⟩)
#guard !matchesBoard .white (alter h6 ⟨.white, .king⟩)
#guard !matchesBoard .white (alter d6 ⟨.white, .knight⟩)
#guard !matchesBoard .white (alter a4 ⟨.black, .king⟩)

-- A third-move knight check requires a different defense.
def beforeCheck :=
  ([⟨b1, c3, none⟩, ⟨g8, f6, none⟩, ⟨c3, d5, none⟩, ⟨f6, g8, none⟩] :
    List Move).foldl stepState initialState
def fork : Move := ⟨d5, c7, none⟩
def afterCheck := stepState beforeCheck fork
#guard !preserves .white beforeCheck.position fork
#guard black afterCheck == .move ⟨d8, c7, none⟩
example : Horizon.Holds .white (reply .white) 2 afterCheck.position :=
  Horizon.sound (by decide +kernel)

-- Both phases must be included. Even a legal opening route cannot
-- discharge an empty table of continuation requests.
#guard !Shelter.check .white (Bounds.Table.ofList []) 4 initialState

end ShelterChecks

/-- info: 'SolveChess.Shelter.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Shelter.play

/-- info: 'SolveChess.Shelter.noMateInOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Shelter.noMateInOne

/-- info: 'SolveChess.Shelter.coverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Shelter.coverage

/-- info: 'SolveChess.Shelter.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Shelter.extend
