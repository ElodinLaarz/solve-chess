import SolveChess.Shelter.Opening
import SolveChess.Fifth.Join
import SolveChess.Fifth.Black.A
import SolveChess.Fifth.Black.B
import SolveChess.Fifth.Black.C
import SolveChess.Fifth.Black.D3
import SolveChess.Fifth.Black.D4
import SolveChess.Fifth.Black.E3
import SolveChess.Fifth.Black.E4
import SolveChess.Fifth.Black.F
import SolveChess.Fifth.Black.G
import SolveChess.Fifth.Black.H
import SolveChess.Fifth.Black.Na
import SolveChess.Fifth.Black.Nc
import SolveChess.Fifth.Black.Nf
import SolveChess.Fifth.Black.Nh
import SolveChess.Fifth.White.A
import SolveChess.Fifth.White.B
import SolveChess.Fifth.White.C
import SolveChess.Fifth.White.D3
import SolveChess.Fifth.White.D4
import SolveChess.Fifth.White.E3
import SolveChess.Fifth.White.E4
import SolveChess.Fifth.White.F
import SolveChess.Fifth.White.G
import SolveChess.Fifth.White.H
import SolveChess.Fifth.White.Na
import SolveChess.Fifth.White.Nc
import SolveChess.Fifth.White.Nf
import SolveChess.Fifth.White.Nh

/-! # Neither side can force mate through its fifth attack -/

namespace SolveChess.Fifth

open Horizon Square

theorem white_test : check .white 4 initialPosition = true := by
  apply join (c := .white)
  have initial : attacks (root .white) =
      [⟨b1, a3, none⟩, ⟨b1, c3, none⟩, ⟨g1, f3, none⟩, ⟨g1, h3, none⟩,
       ⟨a2, a3, none⟩, ⟨a2, a4, none⟩, ⟨b2, b3, none⟩, ⟨b2, b4, none⟩,
       ⟨c2, c3, none⟩, ⟨c2, c4, none⟩, ⟨d2, d3, none⟩, ⟨d2, d4, none⟩,
       ⟨e2, e3, none⟩, ⟨e2, e4, none⟩, ⟨f2, f3, none⟩, ⟨f2, f4, none⟩,
       ⟨g2, g3, none⟩, ⟨g2, g4, none⟩, ⟨h2, h3, none⟩, ⟨h2, h4, none⟩] := by decide +kernel
  rw [initial]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    white_b1a3, white_b1c3, white_g1f3, white_g1h3, white_a2a3,
    white_a2a4, white_b2b3, white_b2b4, white_c2c3, white_c2c4,
    white_d2d3, white_d2d4, white_e2e3, white_e2e4, white_f2f3,
    white_f2f4, white_g2g3, white_g2g4, white_h2h3, white_h2h4]

theorem black_test : check .black 5 initialPosition = true := by
  apply join (c := .black)
  have initial : attacks (root .black) =
      [⟨a7, a6, none⟩, ⟨a7, a5, none⟩, ⟨b7, b6, none⟩, ⟨b7, b5, none⟩,
       ⟨c7, c6, none⟩, ⟨c7, c5, none⟩, ⟨d7, d6, none⟩, ⟨d7, d5, none⟩,
       ⟨e7, e6, none⟩, ⟨e7, e5, none⟩, ⟨f7, f6, none⟩, ⟨f7, f5, none⟩,
       ⟨g7, g6, none⟩, ⟨g7, g5, none⟩, ⟨h7, h6, none⟩, ⟨h7, h5, none⟩,
       ⟨b8, a6, none⟩, ⟨b8, c6, none⟩, ⟨g8, f6, none⟩, ⟨g8, h6, none⟩] := by decide +kernel
  rw [initial]
  simp only [List.all_cons, List.all_nil, Bool.and_true,
    black_a7a6, black_a7a5, black_b7b6, black_b7b5, black_c7c6,
    black_c7c5, black_d7d6, black_d7d5, black_e7e6, black_e7e5,
    black_f7f6, black_f7f5, black_g7g6, black_g7g5, black_h7h6,
    black_h7h5, black_b8a6, black_b8c6, black_g8f6, black_g8h6]

/-- A White win by force needs at least six White turns on some line. -/
theorem white_minimum {f : Strategy .white} {n : Nat}
    (win : ForcesBy .white f initialState n) : 11 ≤ n := by
  apply Nat.le_of_not_lt
  intro short
  exact excludes (s := initialState) (f := f) (k := n)
    Shelter.againstWhite white_test (by omega) win

/-- Black has to handle a first move by White as well. -/
theorem black_minimum {f : Strategy .black} {n : Nat}
    (win : ForcesBy .black f initialState n) : 12 ≤ n := by
  apply Nat.le_of_not_lt
  intro short
  exact excludes (s := initialState) (f := f) (k := n)
    Shelter.againstBlack black_test (by omega) win

/-- The policy can use any continuation after the fifth attack. -/
theorem black_guards (tail : Strategy .black) :
    Guards .white (play .white 4 initialState tail) 9 initialState :=
  guards Shelter.againstWhite rfl white_test

theorem white_guards (tail : Strategy .white) :
    Guards .black (play .black 5 initialState tail) 10 initialState :=
  guards Shelter.againstBlack rfl black_test

/-- These two sets of continuation bounds are still open. -/
def finish (base : Forward.Defenses)
    (w : Covered .white 4 initialState (base.bound .white))
    (b : Covered .black 5 initialState (base.bound .black)) : WeakSolution :=
  .draw _ (continueWith (white_guards _) (base.valid .black) b)
    _ (continueWith (black_guards _) (base.valid .white) w)

/-- A loss at any one live endpoint rules out every possible tail
    for that particular prefix. Conversely each endpoint can be
    tested independently, with its actual clock and repetitions. -/
def Remaining (c : Color) (n : Nat) : Prop :=
  Defensible c (play c n initialState (restart c)) (n+5) initialState

theorem black_criterion :
    (∃ tail, ForcesAtLeastDraw .black (play .white 4 initialState tail) initialState) ↔
      Remaining .white 4 :=
  can_extend (black_guards _)

theorem white_criterion :
    (∃ tail, ForcesAtLeastDraw .white (play .black 5 initialState tail) initialState) ↔
      Remaining .black 5 :=
  can_extend (white_guards _)

theorem finish_exact (w : Remaining .white 4) (b : Remaining .black 5) : HasValue initialState .draw :=
  ⟨⟨_, restart_from (white_guards _) b⟩, ⟨_, restart_from (black_guards _) w⟩⟩

/-- info: 'SolveChess.Fifth.white_test' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms white_test

/-- info: 'SolveChess.Fifth.black_test' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms black_test

/-- info: 'SolveChess.Fifth.white_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms white_minimum

/-- info: 'SolveChess.Fifth.black_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms black_minimum

/-- info: 'SolveChess.Fifth.white_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms white_guards

/-- info: 'SolveChess.Fifth.black_guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms black_guards

/-- info: 'SolveChess.Fifth.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finish

/-- info: 'SolveChess.Fifth.black_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms black_criterion

/-- info: 'SolveChess.Fifth.white_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms white_criterion

/-- info: 'SolveChess.Fifth.finish_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finish_exact

end SolveChess.Fifth
