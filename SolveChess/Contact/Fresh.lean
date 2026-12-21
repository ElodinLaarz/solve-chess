import SolveChess.Contact.Necessary
import SolveChess.Phase

/-! # Forgetting earlier moves after a pawn move or capture

Agreement on repetition counts is needed only at keys whose potential
does not exceed that of the current board. The relation is preserved by every
legal move. This lets us translate a strategy in either direction,
including strategies that read the complete history.
-/

namespace SolveChess.Contact

variable {s t : GameState} {m : Move} {o : Outcome} {c : Color} {hint : Hint}

structure SameGame (s t : GameState) : Prop where
  pos : s.position = t.position
  clock : s.halfMoveClock = t.halfMoveClock
  copies : ∀ key : PositionKey, boardPotential key.board ≤ boardPotential s.position.board →
    s.history.count key = t.history.count key

theorem SameGame.symm (h : SameGame s t) : SameGame t s :=
  ⟨h.pos.symm, h.clock.symm, fun k le => (h.copies k (h.pos.symm ▸ le)).symm⟩

theorem SameGame.step (h : SameGame s t) (leg : IsLegalMove s.position m) :
    SameGame (stepState s m) (stepState t m) := by
  refine ⟨by simp [stepState, h.pos], by simp [stepState, h.pos, h.clock], ?_⟩
  intro k le
  simp only [stepState, List.count_cons, h.copies k (Nat.le_trans le (Phase.potential leg).1), h.pos]

theorem SameGame.reps (h : SameGame s t) : repetitionCount s = repetitionCount t := by
  unfold repetitionCount
  rw [h.copies (positionKey s.position) (Nat.le_refl (boardPotential s.position.board)), h.pos]

theorem SameGame.now (h : SameGame s t) : CanClaimDrawNow s ↔ CanClaimDrawNow t := by
  rw [CanClaimDrawNow, CanClaimDrawNow, h.reps, h.clock]

theorem SameGame.after (h : SameGame s t) (leg : IsLegalMove s.position m) :
    CanClaimDrawAfter s m ↔ CanClaimDrawAfter t m :=
  (h.step leg).now

theorem SameGame.out (h : SameGame s t) (result : AutomaticOutcome s o) :
    AutomaticOutcome t o := by
  cases result with
  | checkmate mate =>
    rw [h.pos] at mate ⊢
    exact .checkmate mate
  | stalemate stale => exact .stalemate (h.pos ▸ stale)
  | deadPosition dead => exact .deadPosition (h.pos ▸ dead)
  | fivefoldRepetition safe many => exact .fivefoldRepetition (h.pos ▸ safe) (h.reps ▸ many)
  | seventyFiveMoveRule safe late => exact .seventyFiveMoveRule (h.pos ▸ safe) (h.clock ▸ late)

theorem SameGame.live (h : SameGame s t) (live : Ongoing s) : Ongoing t :=
  fun ⟨_, finished⟩ => live ⟨_, h.symm.out finished⟩

/-- The map presented to the old strategy must continue to commute
    with moves. This requirement allows even history-dependent choices. -/
theorem SameGame.translate {f : Strategy c} {P : Outcome → Prop}
    (map : GameState → GameState) (valid : GameState → Prop)
    (next : ∀ u a, valid u → valid (stepState u a) ∧ map (stepState u a) = stepState (map u) a)
    (same : SameGame s t) (eq : map t = s) (ok : valid t) (g : Guarantees c f P s) :
    Guarantees c (fun u => f (map u)) P t := by
  induction g generalizing t with
  | terminal done good => exact .terminal (same.out done) good
  | ownDrawNow live turn pick claim good =>
    exact .ownDrawNow (same.live live) (same.pos ▸ turn) (eq ▸ pick) (same.now.mp claim) good
  | ownDrawWithMove live turn pick leg claim good =>
    exact .ownDrawWithMove (same.live live) (same.pos ▸ turn) (eq ▸ pick)
      (same.pos ▸ leg) ((same.after leg).mp claim) good
  | @ownMove _ a live turn pick leg _ ih =>
    obtain ⟨child, comm⟩ := next t a ok
    rw [eq] at comm
    exact .ownMove (same.live live) (same.pos ▸ turn) (eq ▸ pick) (same.pos ▸ leg)
      (ih (same.step leg) comm child)
  | oppTurn live turn now after _ ih =>
    refine .oppTurn (same.live live) (same.pos ▸ turn) (fun claim => now (same.now.mpr claim)) ?_ ?_
    · intro a leg claim
      have legal := same.pos.symm ▸ leg
      exact after a legal ((same.after legal).mpr claim)
    · intro a leg
      obtain ⟨child, comm⟩ := next t a ok
      rw [eq] at comm
      have legal := same.pos.symm ▸ leg
      exact ih a legal (same.step legal) comm child

/-- One key, clock zero. This state is a search query. -/
def freshState (p : Position) : GameState := ⟨p, 0, [positionKey p]⟩

theorem historyPotential (reach : ReachableState s) :
    ∀ k ∈ s.history, boardPotential s.position.board ≤ boardPotential k.board := by
  induction reach with
  | initial => simp [initialState, positionKey]
  | step m _ _ leg ih =>
    intro k mem
    rcases List.mem_cons.mp mem with rfl | prev
    · exact Nat.le_refl _
    · exact Nat.le_trans (Phase.potential leg).1 (ih k prev)

/-- A reset strictly decreases potential, so no future position key
    can occur in the history before the reset. -/
theorem reset_same (reach : ReachableState s) (leg : IsLegalMove s.position m)
    (reset : resetsHalfMoveClock s.position m = true) :
    SameGame (stepState s m) (freshState (applyMove s.position m)) := by
  refine ⟨rfl, by simp [stepState, freshState, reset], ?_⟩
  intro k le
  have absent : k ∉ s.history := fun mem =>
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt le ((Phase.potential leg).2 reset))
      (historyPotential reach k mem)
  simp only [stepState, freshState, List.count_cons, List.count_nil, List.count_eq_zero_of_not_mem absent]

theorem capture_same (reach : ReachableState s) (leg : IsLegalMove s.position m)
    (cap : isCapture s.position m = true) :
    SameGame (stepState s m) (freshState (applyMove s.position m)) :=
  reset_same reach leg (by simp [resetsHalfMoveClock, cap])

theorem Exit.same (exit : Exit c hint t) : SameGame t (freshState t.position) := by
  obtain ⟨_, _, inside, move, cap, rfl⟩ := exit.capture
  exact capture_same inside.reachable move.legal cap

/-- Supply the original prefix to a strategy that expects it. -/
def remember (old : List PositionKey) (s : GameState) : GameState :=
  { s with history := s.history ++ old }

theorem Exit.replay {d : Color} {f : Strategy d} {P : Outcome → Prop}
    (exit : Exit c hint t) (g : Guarantees d f P t) :
    Guarantees d (fun u => f (remember t.history.tail u)) P (freshState t.position) := by
  refine exit.same.translate _ (fun _ => True) (fun _ _ _ => ⟨trivial, rfl⟩) ?_ trivial g
  obtain ⟨_, _, inside, move, cap, rfl⟩ := exit.capture
  simp [remember, freshState, stepState, resetsHalfMoveClock, cap]

end SolveChess.Contact
