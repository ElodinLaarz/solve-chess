import SolveChess.Reflect.EscapeData
import SolveChess.Reflect.Responses
import SolveChess.Reflect.FamilyExample

open SolveChess SolveChess.Square SolveChess.Bounds SolveChess.Replay
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop

#guard Escape.choices.length == 18
#guard Finish.Sole.plans.length == 28

private def sample : Escape.Choice :=
  ⟨⟨d2,d4,none⟩,
   [⟨e1,d2,none⟩, ⟨f8,b4,none⟩, ⟨d2,d3,none⟩, ⟨e5,e4,none⟩, ⟨d3,e3,none⟩, ⟨d8,g5,none⟩],
   ⟨f2,f4,none⟩, [Finish.Sole.plan22]⟩

#guard sample.check
#guard !({sample with answers := []} : Escape.Choice).check
#guard !({sample with answers := [Finish.Sole.plan0]} : Escape.Choice).check
#guard !({sample with keep := ⟨e3,e4,none⟩} : Escape.Choice).check

private def p := (endOf sample.direct).position
private def pushed := applyMove p sample.keep
private def taken := applyMove p ⟨e3,e4,none⟩

#guard pushed.enPassant == some f3
#guard (fastLegalMoves pushed).contains ⟨e4,f3,none⟩
#guard !sameKey (positionKey pushed) (positionKey {pushed with enPassant := none})

private def exits := Table.ofList [⟨p, 2⟩]
private def both := Table.ofList [⟨pushed,0⟩, ⟨taken,0⟩]
private def empty : OpeningReplay.Defense := ⟨noRule, noRule_respects, noRule_ok .white⟩
#guard Responses.check empty exits both
#guard !Responses.check empty exits (.ofList [⟨pushed,1⟩, ⟨taken,0⟩])
#guard !Responses.check empty exits (.ofList [⟨{pushed with enPassant := none},0⟩, ⟨taken,0⟩])
#guard !Responses.check empty exits (.ofList [⟨pushed,0⟩])
#guard Responses.check (OpeningReplay.indexed _ (Finish.closed Finish.Sole.passed))
  exits (.ofList [⟨pushed,0⟩])

-- An entry for a terminal position cannot pay for allowing mate.
private def exposed := (endOf [⟨e2,e4,none⟩, ⟨f7,f6,none⟩,
  ⟨d2,d4,none⟩, ⟨g7,g5,none⟩]).position
private def attack : Move := ⟨d1,h5,none⟩
private def terminal := applyMove exposed attack
#guard mateB .white terminal
#guard !Responses.edge empty (.ofList [⟨terminal,0⟩]) (.ofList []) ⟨exposed,0⟩ attack
#guard !Responses.edge empty (.ofList []) (.ofList [⟨terminal,0⟩]) ⟨exposed,0⟩ attack

-- All attacks other than the two knight moves need outside answers.
-- After the four moves, the same key has clock 4 instead of 0.
private def out := applyMove initialPosition ⟨g1,f3,none⟩
private def across := applyMove out ⟨g8,f6,none⟩
private def back := applyMove across ⟨f3,g1,none⟩
private def lone (p : Position) (k : Nat) := Table.ofList [⟨p,k⟩]
#guard Responses.redirect (lone out 1) (lone across 2) (fun _ => some ⟨g8,f6,none⟩)
#guard !Responses.redirect (lone out 1) (lone across 3) (fun _ => some ⟨g8,f6,none⟩)
#guard !Responses.redirect (lone out 1) (lone across 2) (fun _ => some ⟨g8,f5,none⟩)
#guard !Responses.redirect (lone initialPosition 0) (lone out 1) (fun _ => some ⟨g1,f3,none⟩)
#guard Responses.relay empty (lone out 1) (.ofList []) (lone out 1) (lone initialPosition 0)
  (fun _ => some (0, ⟨g1,f3,none⟩))
#guard !Responses.relay empty (lone out 1) (.ofList []) (lone out 1) (.ofList [])
  (fun _ => some (0, ⟨g1,f3,none⟩))
#guard !Responses.relay empty (lone out 1) (.ofList []) (lone out 1) (lone initialPosition 1)
  (fun _ => some (0, ⟨g1,f3,none⟩))

private def ring (k : Nat) :=
  Table.ofList [⟨initialPosition,k⟩, ⟨out,1⟩, ⟨across,2⟩, ⟨back,3⟩]
private def others (p : Position) (skip : Move) :=
  ((fastLegalMoves p).filter (· != skip)).map fun m => (⟨applyMove p m, 0⟩ : Entry)
private def remaining :=
  others initialPosition ⟨g1,f3,none⟩ ++ others across ⟨f3,g1,none⟩

#guard Responses.check empty (ring 0) (.ofList remaining)
#guard Responses.check empty (ring 4) (.ofList remaining)
#guard !Responses.check empty (ring 5) (.ofList remaining)
#guard !Responses.check empty (ring 0) (.ofList remaining.tail)
#guard !Responses.check empty (ring 0) (.ofList [])

private def directStart := endOf (directLine 4 sample.first sample.tail)
private def splitStart := endOf (splitLine 4 sample.first sample.tail)
#guard Responses.nextPair directStart splitStart sample.keep ⟨pushed,0⟩
#guard !Responses.nextPair directStart splitStart sample.keep ⟨pushed,1⟩
#guard !Responses.nextPair directStart splitStart sample.keep ⟨taken,0⟩
#guard !Responses.nextPair directStart directStart sample.keep ⟨pushed,0⟩

/-- info: 'SolveChess.Reflect.Split.Develop.Escape.preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Escape.preserve

/-- info: 'SolveChess.Reflect.Split.Develop.Escape.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Escape.both

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.win

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.finish

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.close

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.closePairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.closePairs

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.decisive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.decisive

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.paired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.paired

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.FamilyExample.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Finish.FamilyExample.both

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.closeAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.closeAfter

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.decisiveAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.decisiveAfter

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.relayTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.relayTo

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.redirectTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.redirectTo

-- Audit the executable definitions separately from their proofs.

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Responses.bound
