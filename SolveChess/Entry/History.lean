import SolveChess.Entry.Opening
import SolveChess.Entry.Pressure
import SolveChess.Contact.Criterion

/-! # Following the defense up to the first capture opportunity

The defender has not yet taken a piece. Whenever its planned move
has to be played, all sixteen defenders are still on the board.
The attacker's last move may have taken one of them.
-/

namespace SolveChess.Entry

open Contact

variable {c : Color} {h : Hint} {s : GameState} {m : Move}

inductive Before (c : Color) (h : Hint) : GameState → Prop where
  | start : Before c h initialState
  | step {s : GameState} {m : Move} :
      Before c h s → Ongoing s → IsLegalMove s.position m →
      (s.position.sideToMove = c.opponent → ¬ HasCapture s.position ∧ choose c h s.position = m) →
      Before c h (stepState s m)

structure Facts (c : Color) (s : GameState) : Prop where
  reach : ReachableState s
  watch : Watch c s.position
  attackers : size c s.position.board = 16
  defenders : 15 ≤ size c.opponent s.position.board

theorem Before.facts (before : Before c h s) : Facts c s := by
  induction before with
  | start => exact ⟨.initial, opening c, opening_size _, Nat.le_trans (by decide : 15 ≤ 16)
      (Nat.le_of_eq (opening_size c.opponent).symm)⟩
  | @step s m _ live leg follows ih =>
    have keep := keep_moving leg
    have other := count_other leg
    have reach := ReachableState.step _ ih.reach live leg
    by_cases turn : s.position.sideToMove = c
    · obtain ⟨full, next⟩ := ih.watch.advance turn leg
      rw [turn] at keep other
      have le : (isCapture s.position m).toNat ≤ 1 := by
        cases isCapture s.position m <;> decide
      exact ⟨reach, next, keep.trans ih.attackers, by
        change 15 ≤ size c.opponent (applyMove s.position m).board
        omega⟩
    · have side := Frozen.other turn
      obtain ⟨no, rfl⟩ := follows side
      obtain ⟨_, next⟩ := ih.watch.choose side no h
      have quiet := Bool.eq_false_iff.mpr (fun hit => no ⟨_, leg, hit⟩)
      rw [side] at keep
      simp only [side, Color.opponent_opponent, quiet, Bool.toNat_false, Nat.add_zero] at other
      exact ⟨reach, next, other.trans ih.attackers, Nat.le_trans ih.defenders (Nat.le_of_eq keep.symm)⟩

structure Offer (c : Color) (h : Hint) (s : GameState) : Prop where
  before : Before c h s
  live : Ongoing s
  side : s.position.sideToMove = c.opponent
  available : HasCapture s.position
  now : ¬ CanClaimDrawNow s
  after : ∀ d, IsLegalMove s.position d → ¬ CanClaimDrawAfter s d

/-- The position immediately after any legal capture at the offer. -/
structure Reduced (c : Color) (s : GameState) : Prop where
  reach : ReachableState s
  turn : s.position.sideToMove = c
  attackers : size c s.position.board = 15
  defenders : size c.opponent s.position.board = 15 ∨ size c.opponent s.position.board = 16
  total : count s.position.board = 30 ∨ count s.position.board = 31
  clock : s.halfMoveClock = 0
  once : repetitionCount s = 1
  same : SameGame s (freshState s.position)

theorem reduced_of_capture (reach : ReachableState s) (live : Ongoing s)
    (side : s.position.sideToMove = c.opponent) (attackers : size c s.position.board = 16)
    (defenders : 15 ≤ size c.opponent s.position.board) (leg : IsLegalMove s.position m)
    (cap : isCapture s.position m = true) : Reduced c (stepState s m) := by
  obtain ⟨small, zero, once⟩ := after_capture reach leg cap
  have a := count_other leg
  have d := keep_moving leg
  rw [side] at d
  rw [side, Color.opponent_opponent, cap, attackers] at a
  have lost : size c (stepState s m).position.board = 15 := Nat.succ.inj a
  have left : 15 ≤ size c.opponent (stepState s m).position.board :=
    Nat.le_trans defenders (Nat.le_of_eq d.symm)
  have sum := split_count c (stepState s m).position.board
  exact ⟨.step _ reach live leg, by simp [stepState, applyMove, side],
    lost, by omega, by omega, zero, once, capture_same reach leg cap⟩

theorem Offer.reduced (offer : Offer c h s) (leg : IsLegalMove s.position m)
    (cap : isCapture s.position m = true) : Reduced c (stepState s m) := by
  have facts := offer.before.facts
  exact reduced_of_capture facts.reach offer.live offer.side facts.attackers facts.defenders leg cap

end SolveChess.Entry
