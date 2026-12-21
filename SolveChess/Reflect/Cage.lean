import SolveChess.CagePair
import SolveChess.Reflect.OpeningReplay

/-! # Reusing checked families in a fixed opening book -/

namespace SolveChess.Reflect.Split.Develop.OpeningReplay

open Bounds

/-- Use the tabulated mask when evaluating the book. The original
    family proof supplies an independent defense at every clock. -/
def fromPlan (g : Cage.Plan) (ok : g.check = true) : Defense :=
  ⟨g.cached.bound, g.cached.respects, Cage.valid (by rw [g.cached_eq]; exact ok)⟩

def queenChecks : Defense :=
  merge (fromPlan _ Cage.Queen.single) (fromPlan _ Cage.Queen.fork)

/-- A matching exit disappears even when its requested clock is zero. -/
theorem covered_exit {g : Cage.Plan} (ok : g.check = true) (base : Defense) (book : Book)
    {e : Entry} (turn : e.position.sideToMove = .black)
    (inside : g.inside e.position.board = true) :
    e ∉ outstanding (merge base (fromPlan g ok)) book := by
  intro mem
  have h := of_decide_eq_true (List.mem_filter.mp mem).2
  simp [merge, fromPlan, Cage.Plan.cached_eq, Cage.Plan.bound, Cage.Plan.cover,
    turn, inside] at h

end SolveChess.Reflect.Split.Develop.OpeningReplay
