import SolveChess.Horizon.Join

/-! # Playing a sequence of bounded defenses

A strategy can use the whole game state to decide when to switch
policies. A guard gives a legal action at each live defending turn
and rules out checkmate by the attacker at every prefix, including
the last state. Any still-live endpoint needs a continuation.
-/

namespace SolveChess.Horizon

open OpeningCertificate

def Guards (c : Color) (g : Strategy c.opponent) : Nat → GameState → Prop
  | 0, s => ¬ Frozen.Mate c s.position
  | n+1, s =>
    ¬ Frozen.Mate c s.position ∧ (Ongoing s →
      if s.position.sideToMove = c then
        ∀ a, IsLegalMove s.position a → Guards c g n (stepState s a)
      else ∃ m, g s = .move m ∧ IsLegalMove s.position m ∧ Guards c g n (stepState s m))

variable {c : Color} {g : Strategy c.opponent} {s : GameState} {k n : Nat}
    {d : Position → Move}

theorem Guards.safe (h : Guards c g n s) : ¬ Frozen.Mate c s.position := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem Guards.after (h : Guards c g n s) {ms : List Move} (le : ms.length ≤ n)
    (line : LegalLine s ms) (follows : Permits c.opponent g s ms) :
    Guards c g (n - ms.length) (ms.foldl stepState s) := by
  induction ms generalizing s n with
  | nil => exact h
  | cons m ms ih =>
    cases n with
    | zero => simp at le
    | succ n =>
      obtain ⟨⟨live, leg⟩, tail⟩ := line
      obtain ⟨sel, rest⟩ := follows
      rw [List.length_cons, Nat.succ_sub_succ, List.foldl_cons]
      apply ih _ (Nat.le_of_succ_le_succ le) tail rest
      have next := h.2 live
      split at next
      · exact next m leg
      · rename_i side
        obtain ⟨d, pick, _, onward⟩ := next
        rwa [← Action.move.inj (pick.symm.trans (sel (opponent side)))]

theorem Holds.guard (hold : Holds c d n s.position)
    (plays : ∀ t, s.history.length ≤ t.history.length →
      t.history.length < s.history.length + n → g t = policy c d t)
    (tail : AtCut c d n s (Guards c g k)) : Guards c g (n+k) s := by
  induction n generalizing s with
  | zero =>
    rw [Nat.zero_add]
    by_cases live : Ongoing s
    · exact tail [] rfl trivial trivial live
    cases k with
    | zero => exact hold.notMate
    | succ => exact ⟨hold.notMate, fun go => (live go).elim⟩
  | succ n ih =>
    rw [Nat.succ_add]
    refine ⟨hold.notMate, fun live => ?_⟩
    have go (m : Move) (leg : IsLegalMove s.position m)
        (permit : s.position.sideToMove = c.opponent → policy c d s = .move m)
        (step : Holds c d n (applyMove s.position m)) : Guards c g (n+k) (stepState s m) := by
      apply ih step
      · intro t lo hi
        simp only [stepState, List.length_cons] at lo hi
        exact plays t (by omega) (by omega)
      · intro ms len line follows still
        exact tail (m :: ms) (by simp [len]) ⟨⟨live, leg⟩, line⟩ ⟨permit, follows⟩ still
    rw [Holds] at hold
    split at hold <;> rename_i turn
    · rw [if_pos turn]
      exact fun a leg => go a leg (fun side => by simp [turn] at side) (hold a leg)
    · rw [if_neg turn]
      exact ⟨_, plays s (Nat.le_refl _) (by omega), hold.1, go _ hold.1 (fun _ => rfl) hold.2⟩

theorem Guards.finish (h : Guards c g n s)
    (cover : ∀ ms : List Move, ms.length = n → LegalLine s ms → Permits c.opponent g s ms →
      Ongoing (ms.foldl stepState s) → ForcesAtLeastDraw c.opponent g (ms.foldl stepState s)) :
    ForcesAtLeastDraw c.opponent g s := by
  induction n generalizing s
  all_goals
    by_cases over : ∃ o, AutomaticOutcome s o
    · obtain ⟨_, done⟩ := over
      refine .terminal done ?_
      cases done with
      | checkmate mate =>
        exact .inl (congrArg winnerOf (Frozen.other (fun eq => h.safe ⟨mate, eq⟩)))
      | _ => exact .inr rfl
  · exact cover [] rfl trivial trivial (by assumption)
  · rename_i n ih
    have live : Ongoing s := by assumption
    have go (m : Move) (leg : IsLegalMove s.position m)
        (sel : s.position.sideToMove = c.opponent → g s = .move m)
        (step : Guards c g n (stepState s m)) : ForcesAtLeastDraw c.opponent g (stepState s m) := by
      apply ih step
      intro ms len line follows going
      exact cover (m :: ms) (by simp [len]) ⟨⟨live, leg⟩, line⟩ ⟨sel, follows⟩ going
    have next := h.2 live
    split at next <;> rename_i turn
    · exact .oppTurn live (by simp [turn]) (fun _ => .inr rfl) (fun _ _ _ => .inr rfl)
        fun m leg => go m leg (fun bad => by simp [turn] at bad) (next m leg)
    · obtain ⟨m, pick, leg, safe⟩ := next
      exact .ownMove live (opponent turn) pick leg (go m leg (fun _ => pick) safe)

end SolveChess.Horizon
