import SolveChess.Reflect.FinishFirst
import SolveChess.Reflect.Protected

open SolveChess SolveChess.Square SolveChess.Horizon SolveChess.Bounds
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop
open SolveChess.Reflect.Split.Develop.Finish

private def hashes (xs : List Position) := xs.map fun p => keyHash (positionKey p)
private def keys (xs : List Case) :=
  hashes (xs.flatMap fun x => [x.position, (endOf x.split).position])

#guard cases.length == 14
#guard (keys cases).eraseDups.length == 28
#guard cases.map Case.depth == [1,1,1,1,1,1,1,1,3,2,0,5,2,0]
#guard Guard.plans.length == 343
#guard (keys Guard.plans).eraseDups.length == 686
#guard (hashes (collect Guard.plans)).eraseDups.length == 820

-- On the first exit there is just one escape, followed by mate.
private def block : Move := ⟨g2,g3,none⟩
private def take : Move := ⟨h4,g3,none⟩
private def target := applyMove (applyMove exit0.position block) take

#guard exit0.check
#guard !accepts [take] 1 exit0.position (.fork [])
#guard !accepts [take] 2 exit0.position (.fork [(block, take, .fork [])])
#guard !accepts [] 1 exit0.position exit0.tree
#guard !accepts [take] 1 exit0.position (.fork [(block, block, .mate)])
#guard !accepts [take] 0 exit0.position exit0.tree
#guard accepts [take] 0 target .mate
#guard !accepts [] 0 initialPosition .mate

private def partialTable := Table.hashed #[⟨exit0.position, 0⟩]
private def complete := Table.hashed #[⟨exit0.position, 0⟩, ⟨target, 0⟩]
#guard !Protected.check partialTable
#guard Protected.check complete
#guard Protected.accepts complete .white exit0.position
#guard Protected.accepts complete .black (endOf exit0.split).position
#guard !Protected.accepts complete .white initialPosition
#guard Protected.play complete .white (stepState (endOf exit0.direct) block) == .move take
#guard Protected.play complete .black (stepState (endOf exit0.split) (Reflect.move block)) ==
  .move (Reflect.move take)
#guard (remaining (collect cases) complete).isEmpty
#guard (remaining [] complete).length == 2

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.sound

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.both

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.valid

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.solve

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.directSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.directSolution

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.splitSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.splitSolution

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.solved

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.excluded

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.allClocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.allClocks

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.solve

/-- info: 'SolveChess.Reflect.Split.Develop.Protected.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Protected.holds


/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.blackWins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.blackWins

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.whiteWins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.whiteWins

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.pair

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.solveDirect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.solveDirect

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.solveReflected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.solveReflected

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.attack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.attack

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.enterPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Develop.Finish.Guard.enterPair

#guard Guard.enter exit0.direct exit0.black (endOf exit0.direct.dropLast) ==
  .move (exit0.direct.getLast (by decide))
#guard Guard.enter exit0.split exit0.white (endOf exit0.split.dropLast) ==
  .move (exit0.split.getLast (by decide))

-- These certificates contain only four-character moves. pairOK checks
-- move legality and the actual history in both orders, including clocks.
private def decode (token : String) : Option Move := do
  let [a,b,c,d] := token.toList | none
  let coord (lo ch : Char) : Option (Fin 8) :=
    if h : lo ≤ ch ∧ ch.toNat - lo.toNat < 8 then some ⟨_, h.2⟩ else none
  return ⟨⟨← coord 'a' a, ← coord '1' b⟩, ⟨← coord 'a' c, ← coord '1' d⟩, none⟩

/-- Check the hypotheses of Guard.pair and Guard.enterPair on every exported guard row.
    The lookup compares full keys. Hashes alone give a lower bound on
    distinct positions, so a collision would fail the count check. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected the guarded opening table")
  let ps := collect Guard.plans
  let table := Table.hashed (ps.map fun p => (⟨p, 0⟩ : Entry)).toArray
  unless cases.all (fun x => (table.find? x.position).isSome) do
    throw (IO.userError "Missing a solved exit from the original opening")
  let mut count := 0
  let mut seen : Std.HashSet UInt64 := {}
  let mut mates := 0
  for row in ← IO.FS.lines file do
    let ["White", "guard", clock, text] := row.splitOn "\t" | continue
    let some k := clock.toNat? | throw (IO.userError s!"Bad clock in {row}")
    let some line := (text.splitOn " ").mapM decode | throw (IO.userError s!"Bad line in {row}")
    let m :: d :: tail := line | throw (IO.userError s!"Missing opening in {row}")
    let p := (endOf line).position
    unless d == jump 4 && k < 90 && p.sideToMove == .white &&
        pairOK 4 ⟨p, k⟩ m tail && (table.find? p).isSome do
      throw (IO.userError s!"Failed to verify both wins after {text}")
    if !noMate .black p then mates := mates + 1
    let second := splitLine 4 m tail
    count := count + 1
    for q in [p, (endOf line.dropLast).position, (endOf second).position,
        (endOf second.dropLast).position] do
      seen := seen.insert (keyHash (positionKey q))
  unless count == 820 && seen.size == 4 * count && mates == 460 do
    throw (IO.userError "Expected 820 distinct pairs before and after the replies, including 460 mate pairs")
  IO.println s!"Verified {seen.size} distinct positions before and after the replies in both colors"

-- Audit the executable definitions separately from their proofs.

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.lead' does not depend on any axioms -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Finish.Guard.lead

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.enter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Finish.Guard.enter

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.asBlack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Finish.Guard.asBlack

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Guard.asWhite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Finish.Guard.asWhite

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Case.white' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Finish.Case.white

/-- info: 'SolveChess.Reflect.Split.Develop.Finish.Case.black' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Finish.Case.black
