import SolveChess.Reflect.CheckRun
import SolveChess.Reflect.CircuitResult

open SolveChess SolveChess.Square
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Develop

private def quiet := (endOf [⟨e2,e4,none⟩]).position

#guard CheckRun.stops 1 quiet (.fork [])
#guard !CheckRun.stops 0 quiet (.fork [])

private def attack := (endOf Circuit.plan0.direct.dropLast).position

#guard !CheckRun.stops 10 attack (.fork [])
#guard Circuit.plans.all CheckRun.starts

example (n : Nat) : sustain n 0 attack = true := by
  exact (CheckRun.runs Circuit.passed (x := Circuit.plan0)
    (by simp [Circuit.plans]) (by decide +kernel) n).1

-- A legal capture answers the only check. An illegal escape and a
-- truncated tree must fail, even if the same check appears in both.
private def line := (endOf [⟨d2,d3,none⟩, ⟨e7,e5,none⟩, ⟨a2,a3,none⟩]).position

private def tree (m : Move) : Block.Tree :=
  .fork [(⟨f8,b4,none⟩, m, .fork [])]

#guard CheckRun.stops 2 line (tree ⟨a3,b4,none⟩)
#guard !CheckRun.stops 2 line (tree ⟨a3,a4,none⟩)
#guard !CheckRun.stops 1 line (tree ⟨a3,b4,none⟩)
#guard !CheckRun.stops 2 line (.fork [])

-- After taking the pawn without check, the same queen move mates
-- against every legal answer. Trying either available check first
-- lets White end the checking run within four turns.
private def attackLine : List Move :=
  [⟨f3,e5,none⟩, ⟨f8,b4,none⟩, ⟨e5,g4,none⟩, ⟨d8,h4,none⟩,
   ⟨g4,f6,none⟩, ⟨g8,f6,none⟩, ⟨g2,g4,none⟩, ⟨f6,g4,none⟩]

private def threat : Finish.Case :=
  let start := (endOf (directLine 4 ⟨g1,f3,none⟩ attackLine)).position
  let reply : Move := ⟨h4,f2,none⟩
  ⟨⟨g1,f3,none⟩, attackLine, 1, [reply],
   .fork ((fastLegalMoves start).map fun a => (a,reply,.mate))⟩

private def escape : Block.Tree :=
  .fork [
    (⟨h4,f2,none⟩, ⟨e1,f2,none⟩, .fork [
      (⟨f6,g4,none⟩, ⟨f2,e1,none⟩, .fork [(⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [])]),
      (⟨f6,e4,none⟩, ⟨f2,g2,none⟩, .fork []),
      (⟨b4,c5,none⟩, ⟨f2,g2,none⟩, .fork [])]),
    (⟨b4,d2,none⟩, ⟨d1,d2,none⟩, .fork [
      (⟨h4,f2,none⟩, ⟨e1,f2,none⟩, .fork [
        (⟨f6,g4,none⟩, ⟨f2,e1,none⟩, .fork []),
        (⟨f6,e4,none⟩, ⟨f2,e1,none⟩, .fork [])])])]

#guard (fastLegalMoves threat.position).length == 13
#guard !Fast.fastInCheck threat.position.board .white

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 36000 in
example : CheckRun.Threat threat 4 := by
  apply CheckRun.threat (t := escape)
  all_goals as_aux_lemma => decide +kernel

/-- info: 'SolveChess.Reflect.Split.Develop.CheckRun.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CheckRun.necessary
/-- info: 'SolveChess.Reflect.Split.Develop.CheckRun.runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CheckRun.runs
/-- info: 'SolveChess.Reflect.Split.Develop.CheckRun.threat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CheckRun.threat
/-- info: 'SolveChess.Reflect.Split.Develop.Circuit.enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Circuit.enter
