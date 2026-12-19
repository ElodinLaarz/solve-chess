import SolveChess

/-! Regression checks for the opening goals and both ways to build covers. -/

namespace SolveChess.RoadmapChecks

open Phase Examples

/-- A one-row lower bound. The mating destination is deliberately absent. -/
private def start : Position :=
  let p := queenEnding Square.c7 .white
  { p with board := p.board.set Square.b7 (some ⟨.black, .rook⟩) }

private def capture : Move := ⟨Square.c7, Square.b7, none⟩

private def lower (p : Position) := if p = start then 100 else 0

example : resetsHalfMoveClock start capture = true ∧ lower (applyMove start capture) = 0 := by
  decide +kernel

private theorem lower_step : LowerStep .white lower := by
  intro p pos _
  by_cases h : p = start
  · subst p
    refine ⟨⟨capture, by decide +kernel⟩, by decide +kernel, ?_⟩
    rw [if_pos (by rfl)]
    exact ⟨capture, by decide +kernel, .inr (by decide +kernel)⟩
  · simp [lower, h] at pos

example : AttackCover .white start :=
  attackCover_of_lower lower_step (by decide +kernel)

/-- Every admitted placement and turn has a cover from the 1,910-row defense. -/
example {p : Position} (inside : Corner.Inside p) : DefenseCover .white p :=
  defenseCover_of_check (Corner.accepted inside)

/-- A pawn move starts a fresh phase. A knight move consumes one ply. -/
example : Frozen.tick initialPosition 0 move_e4 = 0 ∧
    Frozen.tick initialPosition 0 ⟨Square.g1, Square.f3, none⟩ = 1 := by
  decide +kernel

end SolveChess.RoadmapChecks
