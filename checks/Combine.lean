import SolveChess.Reflect.Alternatives
import SolveChess.Reflect.Combine

open SolveChess SolveChess.Bounds SolveChess.Horizon SolveChess.Replay
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.OpeningReplay

#guard Finish.Alternate.plans.length == 32
#guard Finish.Alternate.plans.all fun c => c.direct != lastExit.direct
#guard lastExit.check
#guard !passes empty entry
#guard !passes shared entry
#guard passes (withAnswer shared) entry
#guard shared.bound lastExit.position == 150
#guard (withAnswer shared).bound lastExit.position == 150
#guard (combined shared).bound lastExit.position == 0

-- Same position in both requests. A bound of one suffices at clock
-- one, but leaves the request at zero outstanding.
private def delayed : Replay.Tree := .node .leaf (code lastExit.position) 1 .leaf
private def base := withAnswer empty
private def later := OpeningReplay.extend base delayed (by decide +kernel)
private def probe : Book :=
  ⟨4, .ofList [], .ofList [⟨lastExit.position, 0⟩, ⟨lastExit.position, 1⟩], .ofList [], 3, []⟩

#guard (scan base probe).length == 2
#guard (scan later probe).map Entry.bound == [0]
#guard (scan (combined shared) probe).isEmpty

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.original

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.merge_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.merge_sub

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.shrinks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.shrinks

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.alternateWins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.alternateWins

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.lastWins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.lastWins

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.entryOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.entryOK

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.rescued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.rescued

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.finishBook' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.finishBook

-- A forced escape cannot be counted twice.
#guard Alternatives.options 1 lastExit.position
#guard !Alternatives.options 2 lastExit.position
#guard !Alternatives.check probe 4

/-- info: 'SolveChess.Reflect.Split.Develop.Alternatives.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Alternatives.solve

/-- info: 'SolveChess.Reflect.Split.Develop.Alternatives.decisive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Alternatives.decisive

-- Audit the executable definitions separately from their proofs.

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.indexBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.OpeningReplay.indexBound

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.bookBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.OpeningReplay.bookBound
