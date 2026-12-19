import SolveChess.Fifth.Return
import SolveChess.Horizon.Requests
import SolveChess.Horizon.Replies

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

private def initial : Table := Table.hashed #[⟨initialPosition, 0⟩]
private def empty : Table := Table.hashed #[]
private def knights (late : Nat) : Table := Table.hashed <|
  ((fastLegalMoves initialPosition).map fun a =>
    let s := stepState (stepState initialState a) ⟨g8, f6, none⟩
    ⟨s.position, s.halfMoveClock + late⟩).toArray

#guard Replies.starts .white initial
#guard !Replies.starts .black initial
#guard Replies.starts .black (Table.hashed #[⟨first, 0⟩])
#guard !Replies.starts .black (Table.hashed #[⟨first, 1⟩])
#guard Replies.check .white initial (knights 0)
#guard !Replies.check .white initial empty
#guard !Replies.check .white initial (knights 1)
#guard !Replies.check .black initial (knights 0)
#guard Replies.cost (fun _ => 150) initialPosition ⟨b1, c3, none⟩ == 99
#guard Replies.cost (fun _ => 7) initialPosition ⟨b1, c3, none⟩ == 6
#guard Replies.cost (fun _ => 1) initialPosition ⟨a2, a3, none⟩ == 100
#guard Replies.cost (fun _ => 0) initialPosition ⟨a2, a3, none⟩ == 0

/-- info: 'SolveChess.Horizon.Replies.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Replies.valid

/-- info: 'SolveChess.Horizon.Replies.needed_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Replies.needed_key

/-- info: 'SolveChess.Horizon.Replies.start_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Replies.start_ok

/-- info: 'SolveChess.Horizon.Replies.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Replies.finish
