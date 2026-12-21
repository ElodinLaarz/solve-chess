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

-- Audit the executable definitions separately from their proofs.

/-- info: 'SolveChess.Contact.reference' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.reference

/-- info: 'SolveChess.Contact.act' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.act

/-- info: 'SolveChess.Contact.pair' does not depend on any axioms -/
#guard_msgs in #print axioms SolveChess.Contact.pair

/-- info: 'SolveChess.Horizon.policy' does not depend on any axioms -/
#guard_msgs in #print axioms SolveChess.Horizon.policy

/-- info: 'SolveChess.Horizon.restart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.restart

/-- info: 'SolveChess.Horizon.extra' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.extra

/-- info: 'SolveChess.Perpetual.play' does not depend on any axioms -/
#guard_msgs in #print axioms SolveChess.Perpetual.play

/-- info: 'SolveChess.Reflect.Split.Develop.Protected.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.Protected.play

/-- info: 'SolveChess.Reflect.Split.playWhite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.playWhite

/-- info: 'SolveChess.Reflect.Split.playBlack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.playBlack

/-- info: 'SolveChess.Forward.Defenses.extendBound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Forward.Defenses.extendBound

/-- info: 'SolveChess.Bounds.preferZero' does not depend on any axioms -/
#guard_msgs in #print axioms SolveChess.Bounds.preferZero

/-- info: 'SolveChess.Bounds.Table.lookupFirst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Bounds.Table.lookupFirst

/-- info: 'SolveChess.Horizon.Replies.priorFirst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.Replies.priorFirst

/-- info: 'SolveChess.Reflect.Split.Develop.base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Develop.base

/-- info: 'SolveChess.Reflect.Split.Queen.blackPlayer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Queen.blackPlayer

/-- info: 'SolveChess.Reflect.Split.Queen.whitePlayer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Reflect.Split.Queen.whitePlayer
