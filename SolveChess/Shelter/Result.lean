import SolveChess.Shelter.Join
import SolveChess.Shelter.Opening

/-! # Neither player can force checkmate by their fourth move -/

namespace SolveChess.Shelter

open Horizon

theorem white_minimum {f : Strategy .white} {n : Nat}
    (win : ForcesBy .white f initialState n) : 9 ≤ n := by
  apply Nat.le_of_not_lt
  intro short
  exact excludes (s := initialState) (f := f) (k := n) againstWhite (by omega) win

theorem black_minimum {f : Strategy .black} {n : Nat}
    (win : ForcesBy .black f initialState n) : 10 ≤ n := by
  apply Nat.le_of_not_lt
  intro short
  exact excludes (s := initialState) (f := f) (k := n) againstBlack (by omega) win

/-- Both coverage hypotheses remain open. The policies are only
    certified through the fourth attack without these hypotheses. -/
def finish (base : Forward.Defenses)
    (w : Covered .white 4 initialState (base.bound .white))
    (b : Covered .black 5 initialState (base.bound .black)) : WeakSolution :=
  .draw _ (join (c := .black) (n := 5) (s := initialState) (hi := base.bound .black)
    againstBlack (base.valid .black) b)
    _ (join (c := .white) (n := 4) (s := initialState) (hi := base.bound .white)
      againstWhite (base.valid .white) w)

/-- info: 'SolveChess.Shelter.white_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms white_minimum

/-- info: 'SolveChess.Shelter.black_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms black_minimum

/-- info: 'SolveChess.Shelter.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finish

end SolveChess.Shelter
