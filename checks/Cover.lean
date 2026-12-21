import SolveChess.Reflect.CoverExample

open SolveChess SolveChess.Square SolveChess.Horizon SolveChess.Bounds SolveChess.ReplyCover
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop SolveChess.Reflect.Split.Develop.Cover
open SolveChess.Reflect.Split.Develop.Cover.Example

-- Disjoint groups can count their keys separately. Reusing a key
-- inside a group is allowed. Counting it for two groups must fail.
#guard passes [⟨2, [[1,2],[2,3],[1,3]]⟩, ⟨1, [[4,5]]⟩] {}
#guard !passes [⟨2, [[1,2],[2,3],[1,3]]⟩, ⟨1, [[3,4]]⟩] {}
#guard !passes [⟨3, [[1,2],[2,3],[1,3]]⟩] {}
#guard !passes [⟨1, []⟩] {}
#guard !passes [⟨0, [[1]]⟩] {}

private def prior (ms : List Move) : Entry :=
  let s := endOf ms.dropLast
  ⟨s.position, s.halfMoveClock⟩

private def home := Table.hashed #[prior first, prior second, prior third]
private def empty : Table := .ofList []
private def allMoves (_ : Position) := true
private def a : Attack := ⟨0, ⟨d1,c2,none⟩, [⟨g8,f6,none⟩, ⟨c6,b8,none⟩]⟩
private def b : Attack := ⟨1, ⟨b2,b4,none⟩, []⟩
private def c : Attack := ⟨2, ⟨b3,b4,none⟩, []⟩

#guard (group home allMoves ⟨2,[a,b,c]⟩).rows == triangle
#guard test home empty allMoves [⟨2,[a,b,c]⟩]
#guard !test home empty allMoves [⟨3,[a,b,c]⟩]
#guard !test home empty allMoves [⟨1,[a]⟩, ⟨1,[b]⟩]
#guard !test home empty allMoves [⟨1,[{a with index := 3}]⟩]
#guard !test home empty allMoves [⟨1,[{a with move := ⟨d1,d8,none⟩}]⟩]

-- The same key is available to the first attack at clock two and
-- to the second at zero. A later bound cannot pay for an earlier visit.
private def fixedAt (n : Nat) := Table.hashed #[
  ⟨applyMove (endOf first).position ⟨g8,f6,none⟩, n⟩]
#guard !needed home (fixedAt 2) a
#guard needed home (fixedAt 3) a
#guard needed home (fixedAt 1) b
#guard !needed home (fixedAt 0) b
#guard !test home (fixedAt 0) allMoves [⟨2,[a,b,c]⟩]
#guard !Cover.early (Table.hashed #[⟨initialPosition, 148⟩])
#guard Cover.early (Table.hashed #[⟨initialPosition, 147⟩])

/-- info: 'SolveChess.ReplyCover.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ReplyCover.lower
/-- info: 'SolveChess.Reflect.Split.Develop.Cover.minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cover.minimum
/-- info: 'SolveChess.Reflect.Split.Develop.Cover.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cover.necessary
/-- info: 'SolveChess.Reflect.Split.Develop.Cover.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cover.solve
/-- info: 'SolveChess.Reflect.Split.Develop.Cover.Example.pairs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Example.pairs
/-- info: 'SolveChess.Reflect.Split.Develop.Cover.Example.atLeastTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Example.atLeastTwo
