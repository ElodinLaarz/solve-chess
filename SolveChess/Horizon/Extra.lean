import SolveChess.Horizon.Continuation
import SolveChess.Horizon.Extend

/-! # Extending a bounded player by a reply and another attack -/

namespace SolveChess.Horizon

open OpeningCertificate

variable {c : Color} {g : Strategy c.opponent} {s : GameState} {n k : Nat}

/-- A later proof can supply its own horizon at every live leaf. -/
theorem Guards.extend (h : Guards c g n s)
    (cover : ∀ ms : List Move, ms.length = n → LegalLine s ms → Permits c.opponent g s ms →
      Ongoing (ms.foldl stepState s) → Guards c g k (ms.foldl stepState s)) :
    Guards c g (n+k) s := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_add]
    by_cases live : Ongoing s
    · exact cover [] rfl trivial trivial live
    cases k with
    | zero => exact h
    | succ => exact ⟨h.safe, fun bad => (live bad).elim⟩
  | succ n ih =>
    rw [Nat.succ_add]
    refine ⟨h.safe, fun live => ?_⟩
    have go (m : Move) (leg : IsLegalMove s.position m)
        (sel : s.position.sideToMove = c.opponent → g s = .move m)
        (step : Guards c g n (stepState s m)) : Guards c g (n+k) (stepState s m) := by
      apply ih step
      intro ms len line follows going
      exact cover (m :: ms) (by simp [len]) ⟨⟨live, leg⟩, line⟩ ⟨sel, follows⟩ going
    have next := h.2 live
    split at next <;> rename_i turn
    · rw [if_pos turn]
      exact fun m leg => go m leg (fun bad => by simp [turn] at bad) (next m leg)
    rw [if_neg turn]
    obtain ⟨m, pick, leg, safe⟩ := next
    exact ⟨m, pick, leg, go m leg (fun _ => pick) safe⟩

/-- Try the knight, then search for a legal reply that leaves
    no mate in one. The proof requires the search to succeed. -/
def extra (c : Color) : Strategy c.opponent := fun t =>
  .move ((repair? c t.position).getD (shuttle t.position))

theorem Guards.two (h : Guards c g n s)
    (more : ∀ ms : List Move, ms.length = n → LegalLine s ms → Permits c.opponent g s ms →
      Ongoing (ms.foldl stepState s) →
      let p := (ms.foldl stepState s).position
      p.sideToMove = c.opponent ∧ (repair? c p).isSome = true) :
    Guards c (switchAt s n g (extra c)) (n+2) s := by
  have same : ∀ t : GameState, s.history.length ≤ t.history.length →
      t.history.length < s.history.length + n → g t = switchAt s n g (extra c) t := by
    intro t _ lt
    simp [switchAt, lt]
  apply (h.replace same).extend
  intro ms len line plays live
  have allowed : Permits c.opponent g s ms := prefix_agrees (by
    rw [len]
    exact fun t lo hi => (same t lo hi).symm) plays
  obtain ⟨turn, someMove⟩ := more ms len line allowed live
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp someMove
  have good := two_more turn rfl hm
  have ne : (ms.foldl stepState s).position.sideToMove ≠ c := by simp [turn]
  have notMate := good.notMate
  rw [Holds, if_neg ne] at good
  refine ⟨notMate, fun _ => ?_⟩
  rw [if_neg ne]
  refine ⟨m, ?_, good.1, ?_⟩
  · simp [switchAt, history_length, len, extra, hm]
  · have side : (stepState (ms.foldl stepState s) m).position.sideToMove = c := by
      simp [stepState, applyMove, turn]
    have safe : Holds c (fun _ => m) 1 (stepState (ms.foldl stepState s) m).position := good.2
    refine ⟨safe.notMate, fun _ => ?_⟩
    rw [Holds, if_pos side] at safe
    rw [if_pos side]
    exact safe

end SolveChess.Horizon
