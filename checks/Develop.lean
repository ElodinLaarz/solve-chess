import SolveChess.Reflect.LineResult
import SolveChess.Reflect.EarlyResult
import SolveChess.Reflect.FirstCheck

open SolveChess SolveChess.Square SolveChess.Bounds SolveChess.Horizon
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop

private def keys := lines.flatMap fun x =>
  [keyHash (positionKey (endOf x.direct).position), keyHash (positionKey (endOf x.split).position)]

#guard keys.eraseDups.length == 298
#guard (lines.filter fun x => x.finish.fromSq == d8).length == 148
#guard (lines.filter fun x => x.finish.fromSq == c6).length == 1

private def exposed := (endOf [⟨f2,f3,none⟩, ⟨e7,e5,none⟩, ⟨g2,g4,none⟩]).position
private def queenCheck : Move := ⟨d8,h4,none⟩
private def afterCheck := applyMove exposed queenCheck

#guard strike exposed (queenCheck, e1)
#guard Close.test afterCheck e1 h4
#guard !Close.test afterCheck e1 h3
#guard !Close.test { afterCheck with enPassant := some g3 } e1 h4
#guard rush .black 1 exposed
#guard !rush .black 0 exposed
#guard !rush .white 1 afterCheck

-- An unfinished attack counts at the horizon. Earlier mate wins immediately.
#guard !sustain 1 0 initialPosition
#guard sustain 1 1 initialPosition
#guard sustain 9 0 exposed
#guard !sustain 1 1 afterCheck
#guard sustain 0 0 afterCheck
#guard firstCheck 1 exposed
#guard !firstCheck 0 exposed
#guard !firstCheck 1 afterCheck
#guard !openingCheck .white 1
#guard !openingCheck .black 1

-- A g-pawn can block. A knight can take the queen or interpose.
private def restore (s : Square) (kind : PieceKind) :=
  { afterCheck with board := afterCheck.board.set s (some ⟨.white, kind⟩) }

#guard !Close.test (restore g2 .pawn) e1 h4
#guard !Close.test (restore f5 .knight) e1 h4
#guard !Close.test (restore h5 .knight) e1 h4

private def start := direct 4 ⟨e2,e4,none⟩
private def playKnight : Move := ⟨b8,c6,none⟩
private def attack := applyMove start ⟨g1,f3,none⟩
private def dest := applyMove attack playKnight
private def sample : Book :=
  ⟨4, Table.hashed #[⟨start,0⟩], Table.hashed #[⟨dest,2⟩], Table.hashed #[⟨start,0⟩], 1, []⟩

-- A shortcut or an insufficient clock fails even when the key is present.
#guard edge sample attack 1 1
#guard !edge sample attack 0 1
#guard !edge sample attack 1 0
#guard !Develop.check sample
#guard accept sample 4 4 dest
#guard !accept sample 4 5 dest
#guard select? sample 4 4 .white attack == some playKnight
#guard select? sample 4 5 .white attack == none
#guard play sample 4 .black initialState == .move (one 4)
#guard play sample 4 .white (stepState initialState ⟨e2,e4,none⟩) == .move (jump 4)

/-- info: 'SolveChess.Horizon.Close.mate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Close.mate

/-- info: 'SolveChess.Reflect.Split.Develop.check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.check

/-- info: 'SolveChess.Reflect.Split.Develop.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.valid

/-- info: 'SolveChess.Reflect.Split.Develop.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.finish

/-- info: 'SolveChess.Reflect.Split.Develop.opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.opening

/-- info: 'SolveChess.Reflect.Split.Develop.eighth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.eighth

/-- info: 'SolveChess.Reflect.Split.Develop.ninth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.ninth

/-- info: 'SolveChess.Reflect.Split.Develop.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.play

/-- info: 'SolveChess.Reflect.Split.Develop.guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.guards

/-- info: 'SolveChess.Reflect.Split.Develop.reachExit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.reachExit

/-- info: 'SolveChess.Reflect.Split.Develop.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.necessary

/-- info: 'SolveChess.Reflect.Split.Develop.Early.three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Early.three

/-- info: 'SolveChess.Reflect.Split.Develop.delayedCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.delayedCheck

/-- info: 'SolveChess.Reflect.Split.Develop.passed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.passed

/-- info: 'SolveChess.Reflect.Split.Develop.solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.solved

/-- info: 'SolveChess.Reflect.Split.Develop.directSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.directSolution

/-- info: 'SolveChess.Reflect.Split.Develop.splitSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.splitSolution
