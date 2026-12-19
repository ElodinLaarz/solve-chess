import SolveChess.ForwardExamples
import SolveChess.BoundExamples
import SolveChess.Examples
import SolveChess.PawnDefense
import SolveChess.ExactComplete

/-! Regression checks for the forward search and the independent checker. -/

open SolveChess SolveChess.Bounds SolveChess.Forward SolveChess.Square

namespace ForwardChecks

def fresh (p : Position) (k : Nat) : GameState := ⟨p, k, [positionKey p]⟩

def found (s : GameState) (d budget : Nat) : Option Outcome := do
  let a ← candidate s d budget
  guard (a.check s)
  return a.outcome

-- A depth cut and an exhausted budget both leave the result open.
#guard (solve 0 1000).isNone
#guard (solve 10 0).isNone
#guard (found initialState 2 2000).isNone
#guard (found ForwardExamples.target 2 2000).isNone
#guard found ForwardExamples.target 3 2000 == some .whiteWins
#guard (found ForwardExamples.target 3 10).isNone
#guard found Examples.foolsState3 1 200 == some .blackWins

-- Attack at 99 can still mate. A nonmating move to 100 permits a claim.
#guard found (fresh Examples.foolsPos3 99) 1 200 == some .blackWins
#guard found (fresh BoundExamples.root 98) 2 2000 == some .draw
#guard found (fresh BoundExamples.root 97) 3 10000 == some .whiteWins

def empty : Table := Table.ofList []
def wrongRoot : OpeningCertificate := .win .white BoundExamples.winTable
#guard !wrongRoot.check initialState
#guard !(OpeningCertificate.win .black empty).check initialState
#guard !(OpeningCertificate.draw empty empty).check initialState
#guard !(OpeningCertificate.draw BoundExamples.drawTable empty).check
  (fresh BoundExamples.root 98)

-- Removing support, assigning the wrong side or replaying with repetition
-- must never turn the extracted proof into an opening result.
open ForwardExamples
#guard !(OpeningCertificate.win .white (table target.position (whiteWin.take 2))).check target
#guard !(OpeningCertificate.win .black (table target.position whiteWin)).check target
#guard !certificate.check initialState
#guard !certificate.check {target with history := positionKey initialPosition :: target.history}
#guard !OpeningCertificate.prefixOK initialState [⟨d1, h5, none⟩]

-- Stronger claims survive duplicate paths. The starting key is reached
-- again after four knight moves.
def cycleRows : List Row :=
  [⟨[], 1⟩, ⟨[⟨g1, f3, none⟩, ⟨g8, f6, none⟩, ⟨f3, g1, none⟩, ⟨f6, g8, none⟩], 5⟩]
#guard (combine .win initialPosition cycleRows).map Row.bound == [5]
#guard (combine .hold initialPosition cycleRows.reverse).map Row.bound == [1]

-- The strategy returned by the proof plays both winning moves.
def white : Strategy .white := Bounds.attack noKeys .white
  (table target.position whiteWin).lower
#guard white target == .move ⟨d1, h5, none⟩
#guard white (stepState (stepState target ⟨d1, h5, none⟩) ⟨g7, g6, none⟩) ==
  .move ⟨h5, g6, none⟩

-- Run the two strategies packaged in the draw. The extracted defense
-- starts with Ka7, unlike the separate 1,910-row corner defense.
def playDraw : Bool :=
  let s := fresh PawnDefense.root 0
  match PawnDefense.solution (s := s) rfl with
  | .draw white _ black _ =>
    let move : Move := ⟨a8, a7, none⟩
    let t := stepState s move
    black s == .move move &&
      (match white t with
      | .move m => decide (IsLegalMove t.position m) &&
          PawnDefense.table.upper (stepState t m).position == 0
      | _ => false)
  | _ => false

#guard playDraw

end ForwardChecks

/-- info: 'SolveChess.OpeningCertificate.check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.OpeningCertificate.check

/-- info: 'SolveChess.Forward.candidate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Forward.candidate

/-- info: 'SolveChess.Forward.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Forward.solve

/-- info: 'SolveChess.Bounds.Table.accepted_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Bounds.Table.accepted_iff
