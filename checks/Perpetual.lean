import SolveChess.Perpetual.Bound
import SolveChess.Perpetual.Forced
import SolveChess.Perpetual.Repetition
import SolveChess.Perpetual.Search

open SolveChess SolveChess.Perpetual

/-- info: 'SolveChess.Perpetual.check_closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.check_closed

/-- info: 'SolveChess.Perpetual.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.solve

/-- info: 'SolveChess.Perpetual.Knights.strike' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.strike

open Knights in
#guard discover first.position 4 == some (lap, [finish])

open Knights in
#guard (discover first.position 3).isNone

open Knights in
#guard !check first.position lap [outMove]

open Knights in
#guard !check first.position [outMove, right, back] [finish]

#guard (discover initialPosition 4).isNone

/-- info: 'SolveChess.Perpetual.Closed.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Closed.safe

/-- info: 'SolveChess.Perpetual.Stored.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Stored.valid

/-- info: 'SolveChess.Perpetual.Knights.reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.reachable

/-- info: 'SolveChess.Perpetual.Knights.live' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.live

/-- info: 'SolveChess.Perpetual.Knights.full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.full

/-- info: 'SolveChess.Perpetual.Knights.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.closed

/-- info: 'SolveChess.Perpetual.Knights.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.draw

/-- info: 'SolveChess.Perpetual.Knights.must_deviate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.must_deviate

/-- info: 'SolveChess.Perpetual.Knights.choices' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.choices

/-- info: 'SolveChess.Perpetual.Knights.forced_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.forced_checks

/-- info: 'SolveChess.Perpetual.Knights.played' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.played

/-- info: 'SolveChess.Perpetual.Knights.claims' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.claims

/-- info: 'SolveChess.Perpetual.Knights.last_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.last_reachable

/-- info: 'SolveChess.Perpetual.Knights.automatic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.automatic

/-- info: 'SolveChess.Perpetual.Knights.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Perpetual.Knights.covered

open Knights in
#guard [first, second, third, fourth].all (add Forward.Defenses.material).covers

open Knights in
#guard ((add Forward.Defenses.material).solve? first 0 1).isSome

open Knights in
#guard !(add Forward.Defenses.material).covers initialState
