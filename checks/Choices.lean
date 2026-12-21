import Combined
import Multiple
import SolveChess.Reflect.ConvergePlay

/-! Combine the groups with one, two and three surviving replies. -/

namespace SolveChess.Reflect.Split.Develop.Converge.Choices

open Bounds Horizon Frozen OpeningReplay

def allGroups := Batch.verified ++ verified

def reduction := reduce allGroups

/-- info: true -/
#guard_msgs in #eval histories allGroups

/-- info: 'SolveChess.Reflect.Split.Develop.Converge.individual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms individual

theorem both {d : Defense} (paid : answers d.bound (targets allGroups) = true)
    (x : Link) (mem : x ∈ links allGroups) :
    ForcesAtLeastDraw .black (resume .white (together paid).bound)
      (endOf x.branch.root.direct) ∧
    ForcesAtLeastDraw .white (resume .black ((together paid).bound ∘ pos))
      (endOf x.branch.root.other) :=
  players paid mem

/-- info: 'SolveChess.Reflect.Split.Develop.Converge.Choices.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms both

def counts : Bool :=
  let s := ((sources allGroups).entries.toList).map fun e => Replay.code e.position
  let t := ((targets allGroups).entries.toList).map fun e => Replay.code e.position
  verified.length == 32 && (sources verified).entries.size == 128 &&
    (targets verified).entries.size == 83 &&
    (s ++ t).eraseDups.length == s.length + t.length &&
    ((s.length == 143 && t.length == 84) || (s.length == 1444 && t.length == 673))

/-- info: true -/
#guard_msgs in #eval counts

end SolveChess.Reflect.Split.Develop.Converge.Choices
