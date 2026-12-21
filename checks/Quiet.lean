import SolveChess.Reflect.Quiet
import SolveChess.Reflect.BlockData

open SolveChess SolveChess.Square SolveChess.Horizon SolveChess.Replay
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.OpeningReplay
open SolveChess.Reflect.Split.Develop.Finish

#guard library.length == 378
#guard Quiet.plans.map Case.depth == [7, 5]
#guard Quiet.plans.map (fun x => (endOf x.direct).halfMoveClock) == [0, 6]
#guard Quiet.plans.map (fun x => (endOf x.split).halfMoveClock) == [0, 6]
#guard Quiet.plans.all fun x => (combined shared).bound x.position == 150
#guard Quiet.plans.all fun x => augmented.bound x.position == 0
#guard Quiet.plans.all fun x => !accepts x.hints (x.depth - 1) x.position x.tree

-- Every legal check needs an escape, even on the last turn.
private def afterEscape := applyMove Quiet.plan1.position ⟨f3,g3,none⟩
#guard !Block.test 1 afterEscape (.fork [])
#guard !Block.test 5 afterEscape Block.defense0
#guard Block.test 5 afterEscape Block.defense1
#guard !Block.test 6 afterEscape Block.defense1
#guard !Block.test 8 (applyMove Quiet.plan0.position ⟨g3,h3,none⟩) Block.defense0

-- Reversing two copies of a key cannot lengthen its deadline.
#guard Ranked.lookup 1 [(1,90), (2,100), (1,96)] == 96
#guard Ranked.lookup 1 [(1,96), (2,100), (1,90)] == 96
#guard Ranked.lookup 3 [(1,96), (2,100), (1,90)] == 0
#guard Ranked.table library initialPosition == 0

private def requests : Book :=
  ⟨4, .ofList [], .ofList (Quiet.plans.map fun x =>
    ⟨x.position, (endOf x.direct).halfMoveClock⟩), .ofList [], 3, []⟩
#guard (scan (combined shared) requests).length == 2
#guard (scan augmented requests).isEmpty

#guard index.length == 2052
#guard (Std.HashSet.ofList (index.map Prod.fst)).size == 1934
#guard (Std.HashSet.ofList ((index.filter fun e => e.2 == 100).map Prod.fst)).size == 646
#guard (Std.HashSet.ofList ((index.filter fun e => e.2 < Ranked.lookup e.1 index).map Prod.fst)).size == 4
#guard library.all fun x =>
  rate .black x.position ≥ 100 - 2*x.depth &&
  rate .black x.position == rate .white (endOf x.split).position
#guard (Std.HashSet.ofList (library.map fun x => code x.position)).size == 378
#guard (index.map Prod.snd).min? == some 86

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Ranked.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ranked.both

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.libraryWins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.libraryWins

/-- info: 'SolveChess.Reflect.Split.Develop.Block.needed0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Block.needed0

/-- info: 'SolveChess.Reflect.Split.Develop.Block.needed1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Block.needed1

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.inside

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.avoid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.avoid

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.fewer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.fewer

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.finishAugmented' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms OpeningReplay.finishAugmented

-- Audit the executable definitions separately from their proofs.

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Ranked.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Finish.Ranked.play

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Ranked.black' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Finish.Ranked.black

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Ranked.white' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Finish.Ranked.white

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.augmentedBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.OpeningReplay.augmentedBound

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.asBlack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.OpeningReplay.asBlack

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.asWhite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.OpeningReplay.asWhite
