import SolveChess.Reflect.Choice
import SolveChess.Reflect.Paired
import SolveChess.Reflect.Trap

open SolveChess SolveChess.Bounds SolveChess.Reflect SolveChess.Reflect.Split

private def row (f : Fin 8) (m : Move) : Entry := ⟨direct f m, 0⟩
private def allRows (f : Fin 8) := (fastLegalMoves initialPosition).map (row f)

#guard Square.allCoords.all fun f => roots f (Table.hashed (allRows f).toArray)
#guard !roots 2 (Table.hashed (allRows 3).toArray)
#guard !roots 3 (Table.hashed (allRows 3).tail.toArray)
#guard !roots 3 (Table.hashed ((allRows 3).map fun e => {e with bound := 1}).toArray)

-- No legal en passant capture, despite the raw target on the direct route.
private def e4 : Move := ⟨Square.e2, Square.e4, none⟩
#guard (direct 3 e4).enPassant == some Square.d6
#guard (delayed 3 (move e4)).enPassant == none
#guard sameKey (positionKey (direct 3 e4)) (positionKey (pos (delayed 3 (move e4))))
#guard (endOf (before 3 e4)).halfMoveClock == 0 && (endOf (after 3 e4)).halfMoveClock == 0

open Square in
private def develop : List Move := [⟨g1, f3, none⟩, ⟨g8, f6, none⟩]
open Square in
private def repeatKey := develop ++ [⟨f3, g1, none⟩, ⟨f6, g8, none⟩]
private def exitAt (ms : List Move) (k : Nat) : Entry :=
  ⟨(endOf (directLine 3 e4 ms)).position, k⟩

#guard pairOK 3 (exitAt develop 2) e4 develop
#guard !pairOK 3 (exitAt develop 1) e4 develop
#guard !pairOK 3 (exitAt [] 2) e4 develop
#guard !pairOK 3 (exitAt repeatKey 4) e4 repeatKey

/-- info: 'SolveChess.Reflect.apply_move' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reflect.apply_move

/-- info: 'SolveChess.Reflect.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.legal

/-- info: 'SolveChess.Reflect.position_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.position_key

/-- info: 'SolveChess.Reflect.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.upper

/-- info: 'SolveChess.Reflect.wins_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.wins_iff

/-- info: 'SolveChess.Reflect.Split.routes_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.routes_ok

/-- info: 'SolveChess.Reflect.Split.all_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.all_ready

/-- info: 'SolveChess.Reflect.Split.same_game' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.same_game

/-- info: 'SolveChess.Reflect.Split.equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.equivalent

/-- info: 'SolveChess.Reflect.Split.SafeFile.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.SafeFile.draw

/-- info: 'SolveChess.Reflect.Split.decisive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.decisive

/-- info: 'SolveChess.Reflect.Split.white_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.white_choice

/-- info: 'SolveChess.Reflect.Split.black_choice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.black_choice

/-- info: 'SolveChess.Reflect.Split.finish_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.finish_table

/-- info: 'SolveChess.Reflect.Split.decisive_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.decisive_exit

/-- info: 'SolveChess.Reflect.Split.Trap.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Trap.reachable

/-- info: 'SolveChess.Reflect.Split.Trap.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Trap.forced

/-- info: 'SolveChess.Reflect.Split.Trap.must_deviate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Trap.must_deviate

/-- info: 'SolveChess.Reflect.Split.pairOK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.pairOK

/-- info: 'SolveChess.Reflect.Split.pair_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.pair_wins

/-- info: 'SolveChess.Reflect.Split.decisive_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.decisive_pair

/-- info: 'SolveChess.Reflect.Split.solve_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.solve_pairs

-- Audit the executable definitions separately from their proofs.

/-- info: 'SolveChess.Reflect.Split.Trap.punish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Trap.punish
