import SolveChess.Contact.Criterion

/-! # Avoiding known losing continuations

When the usual capture would leave the policy at a proved loss, try
a different legal capture first and then any move staying inside.
The ordinary preference checker still validates the replacement.
-/

namespace SolveChess.Contact

open Bounds Horizon

abbrev Reject := Position → Bool

/-- This condition suffices to preserve every successful defense.
    A test may miss losses. Its positive answers must all be correct. -/
def Sound (c : Color) (bad : Reject) : Prop :=
  ∀ p, bad p = true → ¬ Active c p ∧ Frozen.wins noKeys c p 0 = true

def takeIf (bad : Reject) (p : Position) (d : Move) : Bool :=
  isCapture p d && !bad (applyMove p d)

def repair (c : Color) (bad : Reject) (h : Hint) : Hint := fun p =>
  let d := prefer c h p
  if isCapture p d && bad (applyMove p d) then
    let moves := fastLegalMoves p
    match moves.find? (takeIf bad p) with
    | some a => a
    | none => (moves.find? fun a => active c (applyMove p a)).getD d
  else d

variable {s t : GameState} {c : Color} {p : Position} {d : Move} {bad : Reject} {h : Hint}

theorem prefer_hint (eq : h p = d) (leg : IsLegalMove p d)
    (ok : isCapture p d = true ∨ Active c (applyMove p d)) : prefer c h p = d := by
  have test : okMove p d = true := by
    simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Fast.fastInCheck_iff,
      Bool.not_eq_true', ← Bool.not_eq_true]
    exact leg
  rcases ok with take | keep
  · simp [prefer, eq, test, pick, good, take]
  · simp [prefer, eq, test, active_iff.mpr keep]

def Alternative (c : Color) (bad : Reject) (p : Position) (d : Move) : Prop :=
  IsLegalMove p d ∧ (takeIf bad p d = true ∨ Active c (applyMove p d))

private theorem preferred_eq (eq : h p = d) (ok : Alternative c bad p d) :
    prefer c h p = d :=
  prefer_hint eq ok.1 (ok.2.imp_left fun t => ((Bool.and_eq_true _ _).mp t).1)

theorem repair_spec (onBoard : Active c p) (turn : p.sideToMove = c.opponent)
    (available : ∃ m, Alternative c bad p m) (h : Hint) :
    Alternative c bad p (prefer c (repair c bad h) p) := by
  suffices ok : Alternative c bad p (repair c bad h p) by
    rw [preferred_eq rfl ok]
    exact ok
  unfold repair
  dsimp only
  split
  · cases hit : (fastLegalMoves p).find? (takeIf bad p) with
    | some a =>
      exact ⟨(mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some hit),
        .inl (List.find?_some hit)⟩
    | none =>
      cases keep : (fastLegalMoves p).find? (fun a => active c (applyMove p a)) with
      | some a =>
        have stays := List.find?_some keep
        exact ⟨(mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some keep),
          .inr (active_iff.mp stays)⟩
      | none =>
        obtain ⟨m, leg, cap | stays⟩ := available
        · exact (List.find?_eq_none.mp hit m ((mem_fastLegalMoves_iff _ _).mpr leg) cap).elim
        · exact (List.find?_eq_none.mp keep m ((mem_fastLegalMoves_iff _ _).mpr leg)
            (active_iff.mpr stays)).elim
  · rename_i allowed
    have leg := onBoard.preferred turn h
    refine ⟨leg, ?_⟩
    cases cap : isCapture p (prefer c h p) with
    | true =>
      left
      simpa [takeIf, cap] using allowed
    | false => exact .inr ((onBoard.keep h leg (fun _ => rfl)).2 cap)

/-- If the revised defense still exits at a flagged position on
    the attacker's turn, earlier play must change. Every legal
    capture was flagged and no legal move could stay inside. -/
theorem no_alternative (out : Exit c (repair c bad h) t)
    (turn : t.position.sideToMove = c) (loss : bad t.position = true) :
    ∃ s d, Inside c (repair c bad h) s ∧ Follows c (repair c bad h) s d ∧
      t = stepState s d ∧ ∀ a, IsLegalMove s.position a →
        ¬ Active c (applyMove s.position a) ∧
          (isCapture s.position a = true → bad (applyMove s.position a) = true) := by
  obtain ⟨s, d, inside, move, _, rfl⟩ := out.capture
  have side : s.position.sideToMove = c.opponent := by
    simpa [stepState, applyMove] using congrArg Color.opponent turn
  have none : ¬ ∃ a, Alternative c bad s.position a := by
    intro existsMove
    have ok := repair_spec inside.active side existsMove h
    rw [move.played side] at ok
    change bad (applyMove s.position d) = true at loss
    apply out.outside
    simpa [takeIf, loss, stepState] using ok.2
  refine ⟨s, d, inside, move, rfl, ?_⟩
  intro a leg
  refine ⟨fun active => none ⟨a, leg, .inr active⟩, fun cap => ?_⟩
  cases eq : bad (applyMove s.position a) with
  | true => rfl
  | false => exact (none ⟨a, leg, .inl (by simp [takeIf, cap, eq])⟩).elim

end SolveChess.Contact
