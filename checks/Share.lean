import SolveChess.Reflect.ShareExample

open SolveChess SolveChess.Bounds SolveChess.Square
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.Share Share.Example

-- The index cannot cite a derived row as an independently solved exit.
#guard Share.check home exits index
#guard !Share.check home exits (fun _ => none)
#guard !Share.check home (.ofList []) index
#guard !Share.check home exits (fun _ => some (0,single))
#guard !Share.check home exits (fun _ => some (1,double))
#guard !Share.preserves home (.ofList []) exits

-- Same clock after a reset, with an irrelevant raw en passant target.
private def blocked := applyMove (branch double).position block
private def pushed := applyMove original.position double
#guard blocked.enPassant == none
#guard pushed.enPassant == some f3
#guard sameKey (positionKey pushed) (positionKey blocked)
#guard via original double blocked 0
#guard !via original single blocked 0
#guard !via original double blocked 99

-- Moving a knight leaves the clock running. Neither a later threshold
-- nor a different castling right can support the earlier request.
private def knight : Move := ⟨g1,f3,none⟩
private def afterKnight := applyMove initialPosition knight
#guard via ⟨initialPosition, 4⟩ knight afterKnight 5
#guard via ⟨initialPosition, 4⟩ knight afterKnight 6
#guard !via ⟨initialPosition, 4⟩ knight afterKnight 4
#guard !via ⟨initialPosition, 4⟩ knight
  { afterKnight with castling := ⟨false,true,true,true⟩ } 5
#guard !via ⟨initialPosition, 0⟩ ⟨g1,g3,none⟩ afterKnight 1

/-- info: 'SolveChess.Reflect.Split.Develop.Share.restore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Share.restore

/-- info: 'SolveChess.Reflect.Split.Develop.Share.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Share.finish

/-- info: 'SolveChess.Reflect.Split.Develop.Share.decisive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Share.decisive

/-- info: 'SolveChess.Reflect.Split.Develop.Share.Example.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Share.Example.both

/-- info: 'SolveChess.Reflect.Split.Develop.Share.Example.bothOrders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Share.Example.bothOrders

-- Audit the executable definitions separately from their proofs.

/-- info: 'SolveChess.Reflect.Split.Develop.Share.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Share.bound
