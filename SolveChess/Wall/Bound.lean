import SolveChess.Wall.Closed
import SolveChess.Frontier

/-! # Using permanently safe regions in the opening search

If checkmate is impossible in a region and every legal move stays
inside it, a single predicate supplies both defenses at every clock.
Unlike the short shelter proof this needs no move limit.
-/

namespace SolveChess

open Bounds Frozen Forward

structure DeadRegion where
  contains : Position → Bool
  respects : ∀ p q, positionKey p = positionKey q → contains p = contains q
  safe : ∀ p, contains p = true → ¬ IsCheckmate p
  step : ∀ p m, contains p = true → IsLegalMove p m → contains (applyMove p m) = true

namespace DeadRegion

variable (r : DeadRegion)

theorem dead {p : Position} (h : r.contains p = true) : IsDeadPosition p := by
  rintro ⟨q, path, mate⟩
  induction path with
  | refl => exact r.safe _ h mate
  | step m legal _ ih => exact ih (r.step _ _ h legal) mate

def bound : Upper := fun p => if r.contains p then 0 else 150

theorem valid (b : Blocked) (c : Color) (p : Position) : UpperOK b c r.bound p := by
  by_cases h : r.contains p = true
  · by_cases moves : HasLegalMove p
    · have stop (m : Move) (legal : IsLegalMove p m) : Stops b c r.bound p m := by
        have next := r.step p m h legal
        refine ⟨.inr ?_, fun mate => r.safe _ next mate.1⟩
        rw [show r.bound (applyMove p m) = 0 from if_pos next]
        split
        · rfl
        · exact .inr (Nat.zero_le _)
      refine .inr (.inr (.inr (.inr ?_)))
      split
      · exact stop
      · obtain ⟨m, legal⟩ := moves
        exact ⟨m, legal, stop m legal⟩
    · exact .inr (.inr (.inl moves))
  · exact .inl (Nat.le_of_eq (if_neg h).symm)

/-- Keep earlier covers and add one more exit for both players. -/
def add (base : Defenses) : Defenses where
  bound c p := min (r.bound p) (base.bound c p)
  respects := by
    intro c p q eq
    simp only [bound, r.respects p q eq, base.respects c p q eq]
  valid c := upperOK_min (r.valid noKeys c) (base.valid c)

theorem covers (base : Defenses) {s : GameState} (ok : r.contains s.position = true) :
    (r.add base).covers s = true := by
  simp [Defenses.covers, add, bound, ok, r.safe _ ok]

end DeadRegion

namespace Wall

/-- Each of the four interior ranks permits two choices of shade. -/
def layouts : List Wall :=
  [⟨2, 0⟩, ⟨2, 1⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨4, 0⟩, ⟨4, 1⟩, ⟨5, 0⟩, ⟨5, 1⟩]

def region : DeadRegion where
  contains p := layouts.any fun g => decide (g.Locked p)
  respects p q eq := by
    have hb : p.board = q.board := congrArg PositionKey.board eq
    have ep : effectiveEnPassant p = effectiveEnPassant q :=
      congrArg PositionKey.effectiveEnPassant eq
    apply List.any_congr
    · rfl
    intro g
    simp [Locked, hb, ep]
  safe p h := by
    obtain ⟨g, _, locked⟩ := List.any_eq_true.mp h
    exact not_checkmate_of_deadPosition (Locked.dead (g := g) (of_decide_eq_true locked))
  step p m h legal := by
    obtain ⟨g, mem, locked⟩ := List.any_eq_true.mp h
    exact List.any_eq_true.mpr ⟨g, mem, decide_eq_true
      (Locked.step (g := g) (of_decide_eq_true locked) legal)⟩

/-- This game has already ended. Neither strategy is called. -/
def solve (s : GameState) (ok : region.contains s.position = true) : SolutionFrom s :=
  .draw (fun _ => .claimDrawNow) (.terminal (.deadPosition (region.dead ok)) (.inr rfl))
    (fun _ => .claimDrawNow) (.terminal (.deadPosition (region.dead ok)) (.inr rfl))

end Wall
end SolveChess
