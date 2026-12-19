import SolveChess.Horizon.Shield
import SolveChess.OpeningCertificate

/-! # Defending for a bounded number of plies

A certificate names an executable policy for one side. The proof covers
all legal moves of the other side, with no assumptions about previous
repetitions. An unfinished game at the deadline remains an obligation.
-/

namespace SolveChess.Horizon

open Frozen OpeningCertificate

/-- `c` is the attacker. On a defending turn the policy has to supply
    a legal move. On an attacking turn all legal replies are required. -/
def Holds (c : Color) (d : Position → Move) : Nat → Position → Prop
  | 0, p => ¬ Mate c p
  | n + 1, p =>
    if p.sideToMove = c then ∀ m, IsLegalMove p m → Holds c d n (applyMove p m)
    else IsLegalMove p (d p) ∧ Holds c d n (applyMove p (d p))

variable {c : Color} {d : Position → Move} {p : Position} {s : GameState}
    {n : Nat} {f : Strategy c}

theorem sound (h : test c d n p = true) : Holds c d n p := by
  induction n generalizing p with
  | zero => exact noMate_sound h
  | succ n ih =>
    rw [test] at h
    rw [Holds]
    split at h <;> rename_i side
    · rw [if_pos side]
      intro m legal
      split at h
      · subst n
        subst c
        exact last_sound h legal
      · exact ih (List.all_eq_true.mp h m (attacks_complete legal))
    · rw [if_neg side]
      obtain ⟨valid, next⟩ := (Bool.and_eq_true _ _).mp h
      obtain ⟨pseudo, safe⟩ := (Bool.and_eq_true _ _).mp valid
      exact ⟨⟨of_decide_eq_true pseudo, fun check =>
        (Bool.not_eq_true _).mpr (Bool.not_eq_true' _ |>.mp safe)
          (Fast.fastInCheck_iff.mpr check)⟩, ih next⟩

theorem Holds.notMate (h : Holds c d n p) : ¬ Mate c p := by
  cases n with
  | zero => exact h
  | succ n =>
    rw [Holds] at h
    rintro ⟨mate, eq⟩
    split at h
    · rename_i side
      exact Color.opponent_ne_self _ (eq.trans side.symm)
    · exact mate.2 ⟨_, h.1⟩

def policy (c : Color) (d : Position → Move) : Strategy c.opponent :=
  fun t => .move (d t.position)

theorem opponent {a b : Color} (h : a ≠ b) : a = b.opponent := by
  cases a <;> cases b <;> simp_all [Color.opponent]

/-- Every legal prefix that follows the policy remains covered. -/
theorem Holds.after (h : Holds c d n s.position) {ms : List Move} (len : ms.length ≤ n)
    (legal : LegalLine s ms) (follows : Permits c.opponent (policy c d) s ms) :
    Holds c d (n - ms.length) (ms.foldl stepState s).position := by
  induction ms generalizing s n with
  | nil => exact h
  | cons m ms ih =>
    cases n with
    | zero => simp at len
    | succ n =>
      obtain ⟨⟨_, leg⟩, tail⟩ := legal
      obtain ⟨move, rest⟩ := follows
      simp only [List.length_cons, Nat.succ_le_succ_iff] at len
      rw [List.length_cons, Nat.succ_sub_succ, List.foldl_cons]
      apply ih _ len tail rest
      rw [Holds] at h
      split at h
      · exact h m leg
      · rename_i side
        have eq : d s.position = m := Action.move.inj (move (opponent side))
        subst m
        exact h.2

/-- A win with deadline `n` must have ended on or before the nth ply
    against every opponent. A longer game has an ongoing prefix of
    length at least `n`. -/
def ForcesBy (c : Color) (f : Strategy c) (s : GameState) (n : Nat) : Prop :=
  ForcesWin c f s ∧ ∀ ms : List Move, LegalLine s ms → Permits c f s ms →
    Ongoing (ms.foldl stepState s) → ms.length < n

private theorem live (win : ForcesWin c f s) (safe : ¬ Mate c s.position) : Ongoing s := by
  rintro ⟨o, done⟩
  cases win with
  | terminal endGame result =>
    change _ = winnerOf c at result
    cases endGame with
    | checkmate mate =>
      have side : s.position.sideToMove.opponent = c := by
        revert result
        cases s.position.sideToMove.opponent <;> cases c <;> simp
      exact safe ⟨mate, side⟩
    | _ => exact winnerOf_ne_draw _ result.symm
  | _ => exact (show Ongoing s by assumption) ⟨o, done⟩

/-- A winning player must still be able to force the win at the
    deadline. This is a necessary condition for every winning strategy,
    including any that would prefer a different opposing reply. -/
theorem Holds.continuation (h : Holds c d n s.position) (win : ForcesWin c f s) :
    ∃ ms : List Move, ms.length = n ∧ LegalLine s ms ∧ Permits c f s ms ∧
      Permits c.opponent (policy c d) s ms ∧ Ongoing (ms.foldl stepState s) ∧
      ForcesWin c f (ms.foldl stepState s) := by
  induction n generalizing s with
  | zero => exact ⟨[], rfl, trivial, trivial, trivial, live win h.notMate, win⟩
  | succ n ih =>
    have going := live win h.notMate
    rw [Holds] at h
    have next : ∃ m, IsLegalMove s.position m ∧
        (s.position.sideToMove = c → f s = .move m) ∧
        (s.position.sideToMove = c.opponent → policy c d s = .move m) ∧
        Holds c d n (stepState s m).position ∧ ForcesWin c f (stepState s m) := by
      cases win with
      | terminal over _ => exact (going ⟨_, over⟩).elim
      | ownDrawNow _ _ _ _ result | ownDrawWithMove _ _ _ _ _ result =>
        exact (winnerOf_ne_draw c (Eq.symm result)).elim
      | ownMove _ turn play leg tail =>
        rw [if_pos turn] at h
        exact ⟨_, leg, fun _ => play,
          fun side => (Color.self_ne_opponent c (turn.symm.trans side)).elim, h _ leg, tail⟩
      | oppTurn _ turn _ _ all =>
        have ne : s.position.sideToMove ≠ c := turn ▸ Color.opponent_ne_self c
        rw [if_neg ne] at h
        exact ⟨_, h.1, fun bad => (ne bad).elim, fun _ => rfl, h.2, all _ h.1⟩
    obtain ⟨m, leg, own, other, safe, force⟩ := next
    obtain ⟨ms, len, path, ours, theirs, ongoing, last⟩ := ih safe force
    exact ⟨m :: ms, by simp [len], ⟨⟨going, leg⟩, path⟩, ⟨own, ours⟩, ⟨other, theirs⟩,
      ongoing, last⟩

/-- A covered prefix rules out every shorter deadline, too. -/
theorem Holds.excludes (h : Holds c d n s.position) {k : Nat} (le : k ≤ n) :
    ¬ ForcesBy c f s k := by
  rintro ⟨win, limit⟩
  obtain ⟨ms, len, path, ours, _, going, _⟩ := h.continuation win
  exact (Nat.not_lt_of_ge (len.symm ▸ le)) (limit ms path ours going)

def turnAfter : Nat → Color → Color
  | 0, a => a
  | n + 1, a => turnAfter n a.opponent

theorem turn_fold (s : GameState) (ms : List Move) :
    (ms.foldl stepState s).position.sideToMove = turnAfter ms.length s.position.sideToMove := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih => exact ih (stepState s m)

theorem permitted_append {ms tail : List Move}
    (first : Permits c f s ms) (rest : Permits c f (ms.foldl stepState s) tail) :
    Permits c f s (ms ++ tail) := by
  induction ms generalizing s with
  | nil => exact rest
  | cons _ _ ih => exact ⟨first.1, ih first.2 rest⟩

/-- When it is the defender's turn at the deadline, their next legal
    move cannot checkmate their own king. The attacker needs at least
    one further move. -/
theorem Holds.excludes_next (h : Holds c d n s.position)
    (turn : turnAfter n s.position.sideToMove = c.opponent) {k : Nat} (le : k ≤ n + 1) :
    ¬ ForcesBy c f s k := by
  rintro ⟨win, limit⟩
  obtain ⟨ms, len, path, ours, _, going, force⟩ := h.continuation win
  have side : (ms.foldl stepState s).position.sideToMove = c.opponent := by
    rw [turn_fold, len, turn]
  obtain ⟨m, legal⟩ := going.hasLegalMove
  have allowed : Permits c f (ms.foldl stepState s) [m] :=
    ⟨fun eq => (Color.opponent_ne_self c (side.symm.trans eq)).elim, trivial⟩
  have step : LegalLine (ms.foldl stepState s) [m] := ⟨⟨going, legal⟩, trivial⟩
  have next := live (restrict force step allowed) (by
    rintro ⟨_, bad⟩
    change (ms.foldl stepState s).position.sideToMove.opponent.opponent = c at bad
    rw [Color.opponent_opponent, side] at bad
    exact Color.opponent_ne_self _ bad)
  have combined := permitted_append ours allowed
  have ongoing : Ongoing ((ms ++ [m]).foldl stepState s) := by
    rw [List.foldl_append]
    exact next
  have lt := limit _ (path.append step) combined ongoing
  simp only [List.length_append, List.length_singleton, len] at lt
  exact Nat.not_lt_of_ge le lt

end SolveChess.Horizon
