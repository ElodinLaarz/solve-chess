import SolveChess.Reflect.QueenResult
import SolveChess.Horizon.Packing

open SolveChess SolveChess.Square SolveChess.Bounds SolveChess.Horizon
open SolveChess.Reflect.Split SolveChess.Reflect.Split.Queen

-- Exercise the actual player, including its tie breaking, against every reply.
private def plays (c : Color) (g : Strategy c) : Nat → GameState → Bool
  | 0, s => !noMate c s.position
  | n+1, s =>
    if s.position.sideToMove = c then
      match g s with
      | .move m => okMove s.position m && plays c g n (stepState s m)
      | _ => false
    else
      let replies := fastLegalMoves s.position
      if replies.isEmpty then !noMate c s.position
      else replies.all fun m => plays c g n (stepState s m)

def main : IO Unit := do
  let mut n := 0
  for x in casesFound do
    unless plays .black (blackPlayer x) x.plies (endOf x.direct) do
      throw (IO.userError s!"Black failed on case {n+1}")
    unless plays .white (whitePlayer x) x.plies (endOf x.split) do
      throw (IO.userError s!"White failed on case {n+1}")
    n := n + 1
  IO.println s!"Played {n} pairs of forced wins against every legal reply"

-- Every key and its reflected partner should be new.
private def keys := casesFound.flatMap fun x =>
  [keyHash (positionKey (endOf x.direct).position), keyHash (positionKey (endOf x.split).position)]
#guard keys.eraseDups.length == 578

private def countsAt (n : Nat) := (casesFound.filter fun x => x.plies == n).length
#guard countsAt 1 == 143 && countsAt 3 == 127 && countsAt 5 == 19

-- A queen check alone is insufficient. The second move is needed
-- even though the king cannot escape without an interposition.
private def probe := row 3 [⟨d8, h4, none⟩, ⟨h4, g3, none⟩] g1 h3 h3 f4 h2 h3 f2 f3
#guard Queen.check probe
#guard !Queen.check { probe with hints := [⟨d8, h4, none⟩] }
#guard !Queen.check { probe with plies := 1 }
#guard !Queen.check { probe with third := ⟨h2, h1, none⟩ }
#guard Counter.bound .black probe.hints 3 (endOf probe.direct).position == 0
#guard Counter.score .black probe.hints 5 (endOf probe.direct).position == 97

private def base : Entry := ⟨initialPosition, 0⟩
private def home := Table.hashed #[base]
private def choices : Array Packing.Attack :=
  #[⟨0, ⟨e2, e4, none⟩⟩, ⟨0, ⟨d2, d4, none⟩⟩]
private def label : Packing.Labels := fun k => if (k.board e4).isSome then 0 else 1
private def back (clock : Nat) : Table := Table.hashed
  #[base, ⟨(endOf [⟨e2, e4, none⟩, ⟨e7, e5, none⟩]).position, clock⟩]

#guard Packing.check home label choices
#guard !Packing.check home (fun _ => 0) choices
#guard !Packing.check home label #[⟨0, ⟨e2, e4, none⟩⟩, ⟨0, ⟨e2, e4, none⟩⟩]
#guard !Packing.check home label #[⟨2, ⟨e2, e4, none⟩⟩]
#guard !Packing.check home label #[⟨0, ⟨e2, e5, none⟩⟩]
#guard !Packing.check (back 0) label choices
#guard Packing.check (back 1) label choices

/-- info: 'SolveChess.Horizon.Packing.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Packing.lower

/-- info: 'SolveChess.Horizon.Counter.test' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Counter.test

/-- info: 'SolveChess.Horizon.Counter.respects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Counter.respects

/-- info: 'SolveChess.Horizon.Counter.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Counter.valid

/-- info: 'SolveChess.Horizon.Counter.wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Counter.wins

/-- info: 'SolveChess.Horizon.Counter.score_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Counter.score_ok

/-- info: 'SolveChess.Horizon.Counter.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Counter.play

/-- info: 'SolveChess.Horizon.Counter.forces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Horizon.Counter.forces

/-- info: 'SolveChess.Reflect.Split.Queen.check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Queen.check

/-- info: 'SolveChess.Reflect.Split.Queen.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Queen.both

/-- info: 'SolveChess.Reflect.Split.Queen.passed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Queen.passed

/-- info: 'SolveChess.Reflect.Split.Queen.solved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Queen.solved

/-- info: 'SolveChess.Reflect.Split.Queen.excluded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Queen.excluded

/-- info: 'SolveChess.Reflect.Split.Queen.directSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Queen.directSolution

/-- info: 'SolveChess.Reflect.Split.Queen.splitSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Reflect.Split.Queen.splitSolution
