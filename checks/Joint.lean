import SolveChess.Reflect.Joint
import SolveChess.Reflect.Overlap

open SolveChess SolveChess.Horizon SolveChess.Bounds SolveChess.Replay
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.OpeningReplay SolveChess.Reflect.Split.Develop.Cover
open SolveChess.Reflect.Split.Develop.Finish

-- Histories can meet either before or after the first reply.
#guard allPlans.length == 479
#guard (Std.HashSet.ofList (allPlans.map fun x => code x.position)).size == 478
#guard (Std.HashSet.ofList (allPlans.map fun x => code (endOf x.direct.dropLast).position)).size == 477
#guard (Std.HashSet.ofList (library.map fun x => code (endOf x.direct.dropLast).position)).size == 378
#guard (Std.HashSet.ofList (jointIndex.map Prod.fst)).size == 2143
#guard (Std.HashSet.ofList ((jointIndex.filter fun e => e.2 < 100).map Prod.fst)).size == 1386
#guard (Std.HashSet.ofList (Joint.plans.map fun x => code (endOf x.direct.dropLast).position)).size == 101
#guard Joint.plans.all fun x => augmented.bound x.position == 150 && joint.bound x.position == 0
#guard Joint.plans.all fun x => x.depth ≤ 3
#guard Joint.plans.all fun x =>
  jointRating x.position ≥ 100 - 2*x.depth &&
  jointRating x.position == jointRating (SolveChess.Reflect.pos (endOf x.split).position)

-- A clock of 95 at home can become 97 after two moves, leaving
-- insufficient room for the three-ply certificate.
#guard timeLeft (.ofList [⟨initialPosition, 94⟩]) 3
#guard !timeLeft (.ofList [⟨initialPosition, 95⟩]) 3
#guard !timeLeft (.ofList [⟨initialPosition, 0⟩]) 100
#guard !Cover.test Overlap.homes Overlap.empty tactical Overlap.attempts
#guard !Cover.test Overlap.homes Overlap.empty (avoids [Overlap.capture] 3) Overlap.attempts
#guard !Cover.test Overlap.homes Overlap.empty (avoids Overlap.attack 2) Overlap.attempts
#guard Cover.test Overlap.homes Overlap.empty (avoids Overlap.attack 3) Overlap.attempts
#guard Overlap.long.all fun ds => tactical (Overlap.entry ds).position
#guard Overlap.short.all fun ds => !tactical (Overlap.entry ds).position
#guard !Overlap.verify 1 Overlap.long[0]
#guard !Overlap.verify 2 Overlap.long[1]
#guard !Overlap.verify 3 Overlap.a

/-- info: 'SolveChess.Reflect.Split.Develop.Cover.required' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cover.required
/-- info: 'SolveChess.Reflect.Split.Develop.Cover.Overlap.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Overlap.two
/-- info: 'SolveChess.Reflect.Split.Develop.Cover.Overlap.punish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Overlap.punish
/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.jointWins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jointWins
/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.jointAttack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jointAttack
/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.finishJoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finishJoint

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.jointBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.OpeningReplay.jointBound

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.jointBlack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.OpeningReplay.jointBlack

/-- info: 'SolveChess.Reflect.Split.Develop.OpeningReplay.jointWhite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.OpeningReplay.jointWhite
