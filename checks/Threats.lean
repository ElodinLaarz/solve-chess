import Collection

/-! Assemble the per-opening modules and exercise the resulting players. -/

namespace SolveChess.Reflect.Split.Develop.Threats.Collection

open Finish Replay Horizon

theorem all_defended (x : Hold) (mem : x ∈ holds) :
    ReachableState (endOf x.site.direct) ∧ ReachableState (endOf x.site.other) ∧
    ∀ n history,
      ForcesAtLeastDraw .black (Part.black (parts holds)) ⟨(endOf x.site.direct).position,n,history⟩ ∧
      ForcesAtLeastDraw .white (Part.white (parts holds)) ⟨(endOf x.site.other).position,n,history⟩ :=
  defend x mem

theorem all_won (x : Attack) (mem : x ∈ attacks) :
    Ranked.starts .black (prepare attacks).score x.plan.direct (2*x.plan.depth) ∧
    Ranked.starts .white ((prepare attacks).score ∘ pos) x.plan.split (2*x.plan.depth) :=
  win x mem

/-- info: 'SolveChess.Reflect.Split.Develop.Threats.Collection.all_defended' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms all_defended

/-- info: 'SolveChess.Reflect.Split.Develop.Threats.Collection.all_won' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all_won

/-- Inspect the actual strategy choice before the recorded first move.
    The chosen continuation may differ if a shorter win is available. -/
private def increases (c : Color) (r : Bounds.Lower) (ms : List Move) : Bool :=
  let s := endOf ms.dropLast
  let score := Ranked.advance c r
  match Ranked.play c score s with
  | .move m => okMove s.position m && decide (score s.position < score (applyMove s.position m))
  | _ => false

def openingMoves : Bool :=
  let book := prepare attacks
  let t := book.score
  let roots := attacks.map fun x => x.plan.direct.dropLast
  roots.eraseDups.length == roots.length &&
  attacks.all fun x =>
    (holds.any fun y => x.plan.direct.dropLast == y.site.direct &&
      x.plan.split.dropLast == y.site.other) &&
    increases .black t x.plan.direct && increases .white (t ∘ pos) x.plan.split

/-- info: true -/
#guard_msgs in #eval openingMoves

private def keeps {c : Color} (player : Strategy c) (bound : Bounds.Upper) (ms : List Move) : Bool :=
  let s := endOf ms
  match player s with
  | .move m => okMove s.position m && bound (applyMove s.position m) == 0
  | _ => false

def defensiveMoves : Bool :=
  let ps := parts holds
  let keys := holds.map fun x => code (endOf x.site.direct).position
  keys.eraseDups.length == holds.length &&
  holds.all fun x =>
    keeps (Part.black ps) (Part.bound ps) x.site.direct &&
    keeps (Part.white ps) (Part.bound ps ∘ pos) x.site.other

/-- info: true -/
#guard_msgs in #eval defensiveMoves

end SolveChess.Reflect.Split.Develop.Threats.Collection
