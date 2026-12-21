import SolveChess.Reflect.Sixth
import SolveChess.Reflect.QuietSixth

open SolveChess SolveChess.Square SolveChess.Bounds
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop

#guard Escape.AfterFive.choices.length == 2
#guard Finish.SixthSole.plans.length == 5
#guard Escape.AfterFive.choices.map (·.keep) == [⟨e4,f3,none⟩, ⟨e2,d2,none⟩]

-- In the second example, advancing the f-pawn permits immediate mate.
private def exampleLine : List Move :=
  [⟨g1,f3,none⟩, ⟨e7,e5,none⟩, ⟨f3,h4,none⟩, ⟨f8,b4,none⟩, ⟨e2,e3,none⟩,
   ⟨d8,h4,none⟩, ⟨f1,d3,none⟩, ⟨b4,d2,none⟩, ⟨e1,e2,none⟩, ⟨h4,g4,none⟩, ⟨f2,f3,none⟩]

private def beforeMate := (endOf exampleLine).position
private def afterMate := applyMove beforeMate ⟨g4,g2,none⟩
private def tiny := Table.ofList [⟨beforeMate,99⟩, ⟨afterMate,100⟩]
#guard Sixth.check tiny
#guard Finish.Ranked.play .black tiny.lower (endOf exampleLine) == .move ⟨g4,g2,none⟩
#guard Finish.Ranked.play .white (tiny.lower ∘ Reflect.pos)
  (endOf Finish.SixthSole.plan4.split.dropLast) == .move ⟨g5,g7,none⟩
#guard !Sixth.check (.ofList [⟨beforeMate,99⟩])
#guard !Sixth.check (.ofList [⟨beforeMate,99⟩, ⟨afterMate,99⟩])
#guard !Sixth.check (.ofList [⟨beforeMate,100⟩, ⟨afterMate,100⟩])
#guard Sixth.hold tiny.lower beforeMate == 0
#guard Sixth.hold tiny.lower initialPosition == 150

private def src := Table.ofList [⟨beforeMate,2⟩]
private def empty := Table.ofList []
#guard Sixth.covers src empty (.ofList [⟨beforeMate,1⟩])
#guard !Sixth.covers src empty (.ofList [⟨beforeMate,3⟩])
#guard !Sixth.covers src empty empty

/-- info: 'SolveChess.Reflect.Split.Develop.Sixth.check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Sixth.check

/-- info: 'SolveChess.Reflect.Split.Develop.Sixth.safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Sixth.safe

/-- info: 'SolveChess.Reflect.Split.Develop.Sixth.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sixth.sound

/-- info: 'SolveChess.Reflect.Split.Develop.Sixth.winPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sixth.winPair

/-- info: 'SolveChess.Reflect.Split.Develop.Sixth.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sixth.reduce

/-- info: 'SolveChess.Reflect.Split.Develop.Escape.AfterFive.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Escape.AfterFive.both

private def checkCount (p : Position) : Nat :=
  ((fastLegalMoves p).filter fun m =>
    let q := applyMove p m
    Fast.fastInCheck q.board q.sideToMove).length

#guard (fastLegalMoves QuietSixth.direct).length == 37
#guard (fastLegalMoves QuietSixth.other).length == 37
#guard checkCount QuietSixth.direct == 7
#guard checkCount QuietSixth.other == 7

private def escapeCounts (c : Color) (p : Position) : List Nat :=
  (QuietSixth.replies c).map fun a =>
    ((fastLegalMoves p).filter fun d => QuietSixth.saves c (applyMove p d) a).length

#guard escapeCounts .black QuietSixth.direct == [33, 6]
#guard escapeCounts .white QuietSixth.other == [33, 6]
#guard fastLegalMoves (applyMove QuietSixth.direct QuietSixth.finish) == [⟨d5,c4,none⟩]
#guard fastLegalMoves (applyMove QuietSixth.other (Reflect.move QuietSixth.finish)) == [⟨d4,c5,none⟩]

/-- info: 'SolveChess.Reflect.Split.Develop.QuietSixth.black' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QuietSixth.black

/-- info: 'SolveChess.Reflect.Split.Develop.QuietSixth.white' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QuietSixth.white
