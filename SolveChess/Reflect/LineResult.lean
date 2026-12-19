import SolveChess.Reflect.LineData
import SolveChess.Reflect.LineSound

/-! # Solved games in the e-file opening -/

namespace SolveChess.Reflect.Split.Develop

open Horizon

variable {x : Line}

theorem solved (mem : x ∈ lines) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black x.black (endOf x.direct) 1) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white x.white (endOf x.split) 1) :=
  both (passed x mem)

def directSolution (mem : x ∈ lines) : SolutionFrom (endOf x.direct) :=
  .blackWins _ (solved mem).1.2.1

def splitSolution (mem : x ∈ lines) : SolutionFrom (endOf x.split) :=
  .whiteWins _ (solved mem).2.2.1

end SolveChess.Reflect.Split.Develop
