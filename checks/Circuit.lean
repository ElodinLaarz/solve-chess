import SolveChess.Reflect.CircuitResult

open SolveChess SolveChess.Horizon SolveChess.Replay SolveChess.Square
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.OpeningReplay
open SolveChess.Reflect.Split.Develop.Circuit

#guard plans.length == 54
#guard (keysFor plans).size == 401

/-- info: 'SolveChess.Reflect.Split.Develop.Circuit.player' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Circuit.player

/-- info: 'SolveChess.Reflect.Split.Develop.Circuit.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Circuit.play
#guard (Std.HashSet.ofList (plans.map fun x => code x.position)).size == 54
#guard (Std.HashSet.ofList (plans.map fun x => code (endOf x.direct.dropLast).position)).size == 52
#guard plans.all fun x =>
  joint.bound x.position == 150 && withCircuits.bound x.position == 0 &&
  joint.bound (endOf x.direct.dropLast).position == 150 &&
  withCircuits.bound (endOf x.direct.dropLast).position == 0

private def region := Circuit.collect plans
#guard (Std.HashSet.ofList (region.map code)).size == 401
#guard (Std.HashSet.ofList ((region.filter (noMate .black)).map code)).size == 269
#guard region.all fun p => joint.bound p == 150 && withCircuits.bound p == 0

-- The extension takes account of both the prior library and the exact clock.
#guard (tryRow empty ⟨lastExit.position, 1⟩).bound lastExit.position == 150
#guard (tryRow (withAnswer empty) ⟨lastExit.position, 1⟩).bound lastExit.position == 1
#guard (tryRow (withAnswer empty) ⟨lastExit.position, 0⟩).bound lastExit.position == 0

-- A return must be local to this branch. A second occurrence
-- suffices to reuse the answers, even before a claim is legal.
#guard Circuit.test 0 [plan2.position] plan2.position .back
#guard !Circuit.test 0 [plan3.position] plan2.position .back
#guard !Circuit.test 0 [] plan2.position .back
#guard !Circuit.test 0 [] plan2.position .mate
#guard !Circuit.test 0 [] plan2.position plan2.tree
#guard !Circuit.test 5 [] plan2.position (.fork [])
#guard !Circuit.test 5 [] plan2.position (.fork [(⟨f3,e3,none⟩, ⟨f5,f4,none⟩, .mate)])
#guard !({ plan2 with witness := [] } : Plan).paths

private def badEdge (a d : Move) : Circuit.Tree :=
  match plan2.tree with
  | .fork es => .fork ((a, d, .mate) :: es)
  | t => t

#guard !Circuit.test 5 [] plan2.position (badEdge ⟨f3,f1,none⟩ ⟨f5,f4,none⟩)
#guard !Circuit.test 5 [] plan2.position (badEdge ⟨f3,e3,none⟩ ⟨f5,h8,none⟩)

/-- info: 'SolveChess.Reflect.Split.Develop.Circuit.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Circuit.closed

/-- info: 'SolveChess.Reflect.Split.Develop.Circuit.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Circuit.both

/-- info: 'SolveChess.Reflect.Split.Develop.Circuit.enterBoth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Circuit.enterBoth

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.finishCircuits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.finishCircuits

/-- info: 'SolveChess.Reflect.Split.Develop.Circuit.fromKeys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Circuit.fromKeys

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.circuitBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.OpeningReplay.circuitBound

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.expandedBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.OpeningReplay.expandedBound
