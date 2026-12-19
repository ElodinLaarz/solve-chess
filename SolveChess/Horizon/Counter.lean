import SolveChess.Contact.Keys
import SolveChess.Horizon.Replies

/-! # Let a defense finish by counterattack

Only the counterattacker is restricted to the supplied moves.
A successful test is a forced mate from a fresh position with enough
clock remaining. Regardless of the actual clock and previous claims,
the same region gives a local defense against the other color.
-/

namespace SolveChess.Horizon.Counter

open Bounds Frozen

variable {p q : Position} {n k : Nat} {c : Color} {moves : List Move}

/-- Try at most n plies. The opponent can play *any* legal move.
    A stalemate fails the test even though it would suffice to defend. -/
def test (c : Color) (moves : List Move) : Nat → Position → Bool
  | 0, p => !noMate c p
  | n+1, p =>
    if p.sideToMove = c then
      moves.any fun m => okMove p m && test c moves n (applyMove p m)
    else
      match fastLegalMoves p with
      | [] => !noMate c p
      | a :: rest => (a :: rest).all fun m => test c moves n (applyMove p m)

private theorem allowed {m : Move} : okMove p m = true ↔ IsLegalMove p m := by
  simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, Fast.fastInCheck_iff]
  rfl

theorem zero : test c moves 0 p = true ↔ Mate c p := by
  simp only [test, Bool.not_eq_true', ← Bool.not_eq_true, Contact.noMate_iff, Classical.not_not]

theorem next : test c moves (n+1) p = true ↔ Mate c p ∨
    HasLegalMove p ∧
    (if p.sideToMove = c then
      ∃ m ∈ moves, IsLegalMove p m ∧ test c moves n (applyMove p m) = true
    else ∀ m, IsLegalMove p m → test c moves n (applyMove p m) = true) := by
  rw [test]
  split <;> rename_i turn
  · have no : ¬ Mate c p := by
      intro mat
      have := mat.2
      simp [turn] at this
    simp only [no, false_or, List.any_eq_true, Bool.and_eq_true, allowed]
    exact ⟨fun w => ⟨by obtain ⟨m, _, leg, _⟩ := w; exact ⟨m, leg⟩, w⟩, And.right⟩
  simp only [HasLegalMove, ← mem_fastLegalMoves_iff]
  cases h : fastLegalMoves p with
  | nil => simp [← Bool.not_eq_true, Contact.noMate_iff]
  | cons m ms =>
    have leg := (mem_fastLegalMoves_iff p m).mp (by simp [h])
    have no : ¬ Mate c p := fun mat => mat.1.2 ⟨m, leg⟩
    simp only [no, false_or, List.all_eq_true]
    exact ⟨fun w => ⟨⟨m, by simp⟩, w⟩, And.right⟩

theorem more (ok : test c moves n p = true) : test c moves (n+1) p = true := by
  induction n generalizing p with
  | zero => exact next.mpr (.inl (zero.mp ok))
  | succ n ih =>
    rcases next.mp ok with mat | ⟨has, branch⟩
    · exact next.mpr (.inl mat)
    apply next.mpr
    refine .inr ⟨has, ?_⟩
    split at branch <;> rename_i turn
    · rw [if_pos turn]
      obtain ⟨m, mem, leg, tail⟩ := branch
      exact ⟨m, mem, leg, ih tail⟩
    rw [if_neg turn]
    exact fun m leg => ih (branch m leg)

theorem key (eq : positionKey p = positionKey q) :
    test c moves n p = test c moves n q := by
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  have mat : Mate c p ↔ Mate c q := by
    have board : p.board = q.board := congrArg PositionKey.board eq
    simp only [Mate, IsCheckmate, HasLegalMove, side, board, isLegalMove_iff_of_positionKey_eq eq]
  apply Bool.eq_iff_iff.mpr
  cases n with
  | zero => rw [zero, zero, mat]
  | succ n =>
    rw [next, next]
    simp only [mat, HasLegalMove, side, isLegalMove_iff_of_positionKey_eq eq,
      applyMove_eq_of_positionKey_eq eq]

/-- Any clock is sufficient for the defense. A claim can spoil a win
    by the counterattacker but cannot turn it into a loss. -/
def bound (c : Color) (moves : List Move) (n : Nat) : Upper := fun p =>
  if test c moves n p then 0 else 150

theorem respects (c : Color) (moves : List Move) (n : Nat) : Respects (bound c moves n) := by
  intro p q eq
  simp only [bound, key eq]

theorem valid (c : Color) (moves : List Move) (n : Nat) (p : Position) :
    UpperOK noKeys c.opponent (bound c moves n) p := by
  by_cases ok : test c moves n p = true
  case neg => exact .inl (by simp [bound, ok])
  have stuck (mat : Mate c p) : UpperOK noKeys c.opponent (bound c moves n) p :=
    .inr (.inr (.inl mat.1.2))
  cases n with
  | zero => exact stuck (zero.mp ok)
  | succ n =>
    rcases next.mp ok with mat | ⟨_, branch⟩
    · exact stuck mat
    have stop (m : Move) (yes : test c moves n (applyMove p m) = true) :
        Stops noKeys c.opponent (bound c moves (n+1)) p m := by
      refine ⟨.inr ?_, ?_⟩
      · simp [bound, more yes]
      intro loss
      have mat : Mate c (applyMove p m) := (next.mp (more yes)).resolve_right
        (fun live => loss.1.2 live.1)
      exact Color.self_ne_opponent c (mat.2.symm.trans loss.2)
    refine .inr (.inr (.inr (.inr ?_)))
    split at branch <;> rename_i turn
    · rw [if_neg (by simp [turn])]
      obtain ⟨m, _, leg, h⟩ := branch
      exact ⟨m, leg, stop _ h⟩
    rw [if_pos (opponent turn)]
    exact fun m leg => stop _ (branch _ leg)

/-- The same certificate proves a win when there are enough plies
    left before the claim threshold and no earlier repeated keys. -/
theorem wins (ok : test c moves n p = true) (early : k + n < 100) :
    Frozen.wins noKeys c p k = true := by
  induction n generalizing p k with
  | zero => exact mate_wins (zero.mp ok) _ _
  | succ n ih =>
    rcases next.mp ok with mat | ⟨has, branch⟩
    · exact mate_wins mat _ _
    have step {m : Move} (tail : test c moves n (applyMove p m) = true) :
        Frozen.wins noKeys c (applyMove p m) (tick p k m) = true :=
      ih tail (by unfold tick; split <;> omega)
    have good {m : Move} (tail : test c moves n (applyMove p m) = true) :
        Good noKeys c p k m :=
      good_iff.mpr (.inr ⟨by unfold tick; split <;> omega, rfl, step tail⟩)
    have live (m : Move) (leg : IsLegalMove p m) (tail : test c moves n (applyMove p m) = true) :
        ¬ OnlyNonAdjacentKings p.board := by
      intro alone
      apply not_dead (step tail)
      rintro ⟨q, path, mat⟩
      exact alone.dead ⟨q, .step m leg path, mat⟩
    apply wins_spec.mpr
    split at branch <;> rename_i turn
    · obtain ⟨m, _, leg, tail⟩ := branch
      exact .inr ⟨by omega, .inl turn, has, live _ leg tail,
        by rw [if_pos turn]; exact ⟨m, leg, good tail⟩⟩
    obtain ⟨a, leg⟩ := has
    exact .inr ⟨by omega, .inr (by omega), ⟨a, leg⟩, live _ leg (branch _ leg),
      by rw [if_neg turn]; exact fun m h => good (branch m h)⟩

end SolveChess.Horizon.Counter
