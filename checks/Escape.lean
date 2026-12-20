import SolveChess.Reflect.EscapeData
import SolveChess.Reflect.Responses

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

/-- info: 'SolveChess.Reflect.Split.Develop.Escape.preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Escape.preserve

/-- info: 'SolveChess.Reflect.Split.Develop.Escape.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Escape.both

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.win' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.win

/-- info: 'SolveChess.Reflect.Split.Develop.Responses.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Responses.finish
