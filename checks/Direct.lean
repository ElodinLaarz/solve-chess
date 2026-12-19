import SolveChess.Fifth.Return
import SolveChess.Horizon.Requests

open SolveChess SolveChess.Bounds SolveChess.Horizon SolveChess.Square

private def start : Strategy .white := fun _ => .move ⟨a2, a3, none⟩
private def first := applyMove initialPosition ⟨a2, a3, none⟩
private def test (rows : Array Entry) :=
  covers .black start (Table.hashed rows) 1 initialState

#guard test #[⟨first, 0⟩]
#guard !test #[]
#guard !test #[⟨first, 1⟩]
#guard !test #[⟨initialPosition, 0⟩]

#guard [Color.white, .black].all fun c =>
  !again (Fifth.Return.here c) && again (Fifth.Return.after c) &&
  Fifth.book c (Fifth.Return.here c) == .move (Shelter.flank c)

/-- info: 'SolveChess.Horizon.direct_win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.direct_win

/-- info: 'SolveChess.Horizon.Reduced.all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Reduced.all

/-- info: 'SolveChess.Horizon.reduced_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.reduced_iff

/-- info: 'SolveChess.Horizon.clear_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.clear_iff

/-- info: 'SolveChess.Horizon.covers_clear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.covers_clear

/-- info: 'SolveChess.Horizon.keepStep_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.keepStep_iff

/-- info: 'SolveChess.Horizon.avoid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Horizon.avoid

/-- info: 'SolveChess.Fifth.Return.played' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fifth.Return.played

/-- info: 'SolveChess.Fifth.Return.takes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fifth.Return.takes

/-- info: 'SolveChess.Fifth.Return.offers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fifth.Return.offers

/-- info: 'SolveChess.Fifth.Return.excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fifth.Return.excluded

/-- info: 'SolveChess.Fifth.Return.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fifth.Return.reachable

/-- info: 'SolveChess.Fifth.Return.twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Fifth.Return.twice
