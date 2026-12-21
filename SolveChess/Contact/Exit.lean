import SolveChess.Contact.Keys
import SolveChess.FastClaims

/-! # The first position outside the defense

The attacker can play any legal move. The defender takes a draw
when available, including with an intended move. A capture is the
only way to leave the region, and even a capture need not leave it.
-/

namespace SolveChess.Contact

open Frozen Horizon

variable {c : Color} {s t : GameState} {hint : Hint} {m : Move}

/-- The defender uses this policy while the region is intact. -/
def act (c : Color) (hint : Hint) : Strategy c.opponent := fun s =>
  if claimNowB s then .claimDrawNow
  else
    let d := prefer c hint s.position
    if claimAfterB s d then .claimDrawWithMove d else .move d

theorem act_move {d : Move} (select : act c hint s = .move d) :
    ¬CanClaimDrawNow s ∧ ¬CanClaimDrawAfter s d := by
  simp only [act, claimNowB_iff, claimAfterB_iff] at select
  split at select
  · contradiction
  split at select
  · contradiction
  cases Action.move.inj select
  exact ⟨by assumption, by assumption⟩

/-- The action condition is vacuous on the attacker's turn. -/
structure Follows (c : Color) (hint : Hint) (s : GameState) (m : Move) : Prop where
  live : Ongoing s
  legal : IsLegalMove s.position m
  choice : s.position.sideToMove = c.opponent → act c hint s = .move m

theorem Follows.played (h : Follows c hint s m) (turn : s.position.sideToMove = c.opponent) :
    prefer c hint s.position = m := by
  have choice := h.choice turn
  unfold act at choice
  dsimp only at choice
  split at choice
  · contradiction
  split at choice
  · contradiction
  exact Action.move.inj choice

/-- Membership records an actual game from the opening, including
    the active position after each move of either color. -/
inductive Inside (c : Color) (hint : Hint) : GameState → Prop where
  | start : Inside c hint initialState
  | next {s : GameState} {m : Move} : Inside c hint s → Follows c hint s m →
      Active c (applyMove s.position m) → Inside c hint (stepState s m)

/-- Only ongoing games require a continuation. -/
inductive Exit (c : Color) (hint : Hint) : GameState → Prop where
  | leave {s : GameState} {m : Move} : Inside c hint s → Follows c hint s m →
      ¬ Active c (applyMove s.position m) → Ongoing (stepState s m) →
      Exit c hint (stepState s m)

theorem Inside.active (h : Inside c hint s) : Active c s.position := by
  cases h with
  | start => exact initial c
  | next _ _ good => exact good

theorem Inside.reachable (h : Inside c hint s) : ReachableState s := by
  induction h with
  | start => exact .initial
  | next _ move _ ih => exact .step _ ih move.live move.legal

theorem Inside.history (h : Inside c hint s) : s.history.all (accepts c) = true := by
  induction h with
  | start => exact (Bool.and_eq_true _ _).mpr ⟨accepts_iff.mpr (initial c), rfl⟩
  | next _ _ good ih => exact (Bool.and_eq_true _ _).mpr ⟨accepts_iff.mpr good, ih⟩

theorem Inside.advance (h : Inside c hint s) (step : Follows c hint s m) :
    ¬ Mate c (stepState s m).position ∧
    (isCapture s.position m = false → Active c (stepState s m).position) :=
  h.active.keep hint step.legal step.played

theorem Exit.ongoing (h : Exit c hint t) : Ongoing t := by
  cases h with
  | leave _ _ _ live => exact live

theorem Exit.reachable (h : Exit c hint t) : ReachableState t := by
  cases h with
  | leave inside move => exact .step _ inside.reachable move.live move.legal

theorem Exit.outside (h : Exit c hint t) : ¬ Active c t.position := by
  cases h with
  | leave _ _ out => exact out

theorem Exit.latched (h : Exit c hint t) : t.history.all (accepts c) = false := by
  cases h with
  | leave _ _ out =>
    simp [stepState, accepts_iff, out]

theorem historyCount (h : ReachableState s) :
    count s.position.board ≤ 32 ∧
    ∀ key ∈ s.history, count s.position.board ≤ count key.board := by
  induction h with
  | initial => simp [initialState, positionKey, openingCount]
  | step m _ _ legal ih =>
    have le := below legal
    refine ⟨Nat.le_trans le ih.1, ?_⟩
    intro key mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact Nat.le_refl _
    · exact Nat.le_trans le (ih.2 key old)

/-- No earlier key can recur just after a capture. This includes
    promotions with capture and captures en passant. -/
theorem after_capture (h : ReachableState s) (legal : IsLegalMove s.position m)
    (capture : isCapture s.position m = true) :
    count (stepState s m).position.board < 32 ∧
    (stepState s m).halfMoveClock = 0 ∧ repetitionCount (stepState s m) = 1 := by
  change count (applyMove s.position m).board < 32 ∧ _
  have nd := count_move legal
  rw [capture] at nd
  obtain ⟨bound, old⟩ := historyCount h
  have lt : count (applyMove s.position m).board < count s.position.board := by
    simp at nd
    omega
  have fresh : positionKey (applyMove s.position m) ∉ s.history :=
    fun mem => Nat.not_le_of_gt lt (old (positionKey (applyMove s.position m)) mem)
  exact ⟨Nat.lt_of_lt_of_le lt bound, by simp [stepState, resetsHalfMoveClock, capture],
    by rw [repetitionCount]; change (positionKey (applyMove s.position m) :: s.history).count
         (positionKey (applyMove s.position m)) = 1
       rw [List.count_cons_self, List.count_eq_zero_of_not_mem fresh]⟩

theorem Exit.capture (h : Exit c hint t) :
    ∃ s m, Inside c hint s ∧ Follows c hint s m ∧ isCapture s.position m = true ∧
      t = stepState s m := by
  cases h with
  | @leave s m inside move out _ =>
    refine ⟨s, m, inside, move, ?_, rfl⟩
    cases eq : isCapture s.position m with
    | true => rfl
    | false => exact (out ((inside.advance move).2 eq)).elim

theorem Exit.fresh (h : Exit c hint t) :
    count t.position.board < 32 ∧ t.halfMoveClock = 0 ∧ repetitionCount t = 1 := by
  obtain ⟨_, _, inside, move, cap, rfl⟩ := h.capture
  exact after_capture inside.reachable move.legal cap

/-- If the defender moves next, no legal recapture exists. Neither
    can a legal move restore the guard. -/
theorem Exit.defending (h : Exit c hint t) (turn : t.position.sideToMove = c.opponent)
    (legal : IsLegalMove t.position m) :
    isCapture t.position m = false ∧ ¬ Guarded c (applyMove t.position m) := by
  have no := h.outside
  rw [Active, if_neg (by simp [turn])] at no
  exact ⟨Bool.eq_false_iff.mpr fun cap => no ⟨_, legal, .inl cap⟩,
    fun guarded => no ⟨_, legal, .inr guarded⟩⟩

/-- If the attacker moves next, they have a mate in one or a quiet
    move after which the defender lacks any capture or restoration. -/
theorem Exit.attacking (h : Exit c hint t) (turn : t.position.sideToMove = c) :
    ∃ a, IsLegalMove t.position a ∧
      (Mate c (applyMove t.position a) ∨
        (isCapture t.position a = false ∧ ¬ CanReply c (applyMove t.position a))) := by
  apply Classical.byContradiction
  intro none
  apply h.outside
  rw [Active, if_pos turn]
  intro a legal
  exact ⟨fun mate => none ⟨a, legal, .inl mate⟩,
    fun quiet => Classical.byContradiction fun bad => none ⟨a, legal, .inr ⟨quiet, bad⟩⟩⟩

end SolveChess.Contact
