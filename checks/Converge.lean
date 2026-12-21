import Combined
import SolveChess.Reflect.ConvergePlay
import SolveChess.Reflect.ConvergeData

/-! Check the assembled reduction and the first group's two histories. -/

namespace SolveChess.Reflect.Split.Develop.Converge.Batch

open Bounds Horizon Frozen OpeningReplay

def reduction := reduce verified

theorem both {d : Defense} (paid : answers d.bound (targets verified) = true)
    (x : Link) (mem : x ∈ links verified) :
    ForcesAtLeastDraw .black (resume .white (together paid).bound)
      (endOf x.branch.root.direct) ∧
    ForcesAtLeastDraw .white (resume .black ((together paid).bound ∘ pos))
      (endOf x.branch.root.other) :=
  players paid mem

/-- info: 'SolveChess.Reflect.Split.Develop.Converge.Batch.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms both

/-- info: 'SolveChess.Reflect.Split.Develop.Converge.QueenBlock.sufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms QueenBlock.sufficient

def sameExample : Bool :=
  let rs := group0.branches
  let xs := QueenBlock.lines
  match group0.goals with
  | [req] =>
    req.clock == 1 && req.direct == (QueenBlock.queenCheck Square.f3).direct.start ++
      [(QueenBlock.queenCheck Square.f3).checkMove, (QueenBlock.queenCheck Square.f3).block] &&
      rs.length == 15 && xs.length == 15 && (rs.zip xs).all fun (b, r) =>
        b.root.direct == r.direct.start && b.root.other == r.other.start &&
          b.reply == r.checkMove
  | _ => false

/-- info: true -/
#guard_msgs in #eval sameExample

def counts : Bool :=
  let s := ((sources verified).entries.toList).map fun e => Replay.code e.position
  let t := ((targets verified).entries.toList).map fun e => Replay.code e.position
  (s ++ t).eraseDups.length == s.length + t.length &&
    ((s.length == 15 && t.length == 1) || (s.length == 1316 && t.length == 590))

/-- info: true -/
#guard_msgs in #eval counts

end SolveChess.Reflect.Split.Develop.Converge.Batch
