import SolveChess.Tempo.Test

/-! # From a checked plan to a capture against every reply -/

namespace SolveChess.Tempo

open Contact Entry Horizon

variable {c : Color} {p : Position} {n : Nat}

/-- A route ends on a turn with a legal capture. Until then the
    only White may capture in reply, on the very last reply. -/
inductive Route (c : Color) : Nat → Position → Prop where
  | take {p n} : p.sideToMove = c.opponent → HasCapture p → Route c (n+1) p
  | play {p n} : p.sideToMove = c.opponent → IsLegalMove p (plan p) →
      Route c n (applyMove p (plan p)) → Route c (n+1) p
  | reply {p n} : p.sideToMove = c → HasLegalMove p →
      (∀ a, IsLegalMove p a → isCapture p a = true → n = 1 ∧ c = .white) →
      (∀ a, IsLegalMove p a → Route c n (applyMove p a)) → Route c (n+1) p

theorem sound (ok : test c n p = true) : Route c n p := by
  induction n generalizing p with
  | zero => simp [test] at ok
  | succ n ih =>
    rw [test] at ok
    split at ok <;> rename_i side
    · simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true,
        beq_iff_eq, Bool.not_eq_true'] at ok
      obtain ⟨⟨a, _, legal⟩, all⟩ := ok
      have facts : ∀ m, IsLegalMove p m →
          (isCapture p m = false ∨ n = 1 ∧ c = .white) ∧ test c n (applyMove p m) = true := by
        intro m leg
        have good : okMove p m = true := by
          simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            ← Bool.not_eq_true, Fast.fastInCheck_iff]
          exact leg
        exact (all m (attacks_complete leg)).resolve_right (by simp [good])
      exact .reply side ⟨_, legal_ok legal⟩
        (fun m leg hit => (facts m leg).1.resolve_left (by simp [hit]))
        fun m leg => ih (facts m leg).2
    · have turn := Frozen.other side
      simp only [Bool.or_eq_true, Bool.and_eq_true, hit, List.any_eq_true] at ok
      rcases ok with ⟨d, _, cap, leg⟩ | ⟨⟨_, leg⟩, next⟩
      · exact .take turn ⟨_, legal_ok leg, cap⟩
      · exact .play turn (legal_ok leg) (ih next)

/-- Can the opponent of c force a capture in at most n plies?
    The choice at each turn can depend on the entire preceding line.
    No legal reply means the game ended too soon to make a capture. -/
def CanCaptureBy (c : Color) : Nat → Position → Prop
  | 0, _ => False
  | n+1, p =>
    if p.sideToMove = c then
      HasLegalMove p ∧ ∀ a, IsLegalMove p a → CanCaptureBy c n (applyMove p a)
    else ∃ d, IsLegalMove p d ∧
      (isCapture p d = true ∨ CanCaptureBy c n (applyMove p d))

theorem Route.can (h : Route c n p) : CanCaptureBy c n p := by
  induction h with
  | take turn cap =>
    obtain ⟨d, leg, yes⟩ := cap
    rw [CanCaptureBy, if_neg (by simp [turn])]
    exact ⟨d, leg, .inl yes⟩
  | play turn leg _ ih =>
    rw [CanCaptureBy, if_neg (by simp [turn])]
    exact ⟨_, leg, .inr ih⟩
  | reply turn moves _ _ ih =>
    rw [CanCaptureBy, if_pos turn]
    exact ⟨moves, ih⟩

end SolveChess.Tempo
