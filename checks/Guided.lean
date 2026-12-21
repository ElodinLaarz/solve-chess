import Collection
import SolveChess.Reflect.Guided

/-! Test the assembled ranked strategies and the defenses derived from them. -/

namespace SolveChess.Reflect.Split.Develop.Threats.Collection

open Finish Horizon

theorem verified (x : Attack) (mem : x ∈ attacks) :
    (Ranked.starts .black (scores attacks) x.plan.direct (2*x.plan.depth) ∧
     Ranked.starts .white (scores attacks ∘ pos) x.plan.split (2*x.plan.depth)) ∧
    ∀ n history,
      ForcesAtLeastDraw .black (blackPlayer attacks)
        ⟨(endOf x.plan.direct.dropLast).position,n,history⟩ ∧
      ForcesAtLeastDraw .white (whitePlayer attacks)
        ⟨(endOf x.plan.split.dropLast).position,n,history⟩ :=
  ⟨win x mem, (defendAttacks x mem).2.2⟩

/-- info: 'SolveChess.Reflect.Split.Develop.Threats.Collection.verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms verified

/-- A single entry per start, charged at zero even if the start has a
    positive clock. No further table is needed to answer these entries. -/
def roots : Bounds.Table := Bounds.Table.ofList (attacks.map fun x =>
  ⟨(endOf x.plan.direct.dropLast).position, 0⟩)

theorem covered : answers (fromAttacks attacks).bound roots = true := by
  apply List.all_eq_true.mpr
  simp only [roots, Bounds.Table.ofList, List.toList_toArray]
  intro e mem
  obtain ⟨x, h, rfl⟩ := List.mem_map.mp mem
  exact decide_eq_true (Nat.le_of_eq (freeRoot x h))

/-- info: 'SolveChess.Reflect.Split.Develop.Threats.Collection.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covered

private def plays (c : Color) (r : Bounds.Lower) (ms : List Move) : Bool :=
  let s := endOf ms.dropLast
  let t := Ranked.advance c r
  match Ranked.play c t s, resume c.opponent (Sixth.hold t) s with
  | .move w, .move d => okMove s.position w && okMove s.position d &&
      decide (t s.position < t (applyMove s.position w)) &&
      Sixth.hold t (applyMove s.position d) == 0
  | _, _ => false

def firstMoves : Bool :=
  let t := (prepare attacks).score
  let keys := attacks.map fun a => Replay.code (endOf a.plan.direct.dropLast).position
  !attacks.isEmpty && keys.eraseDups.length == attacks.length &&
    attacks.all fun a => plays .black t a.plan.direct && plays .white (t ∘ pos) a.plan.split

/-- info: true -/
#guard_msgs in #eval firstMoves

end SolveChess.Reflect.Split.Develop.Threats.Collection
