import SolveChess.Horizon.Counter

/-! # A bounded counterattack gives a playable winning strategy -/

namespace SolveChess.Horizon.Counter

open Bounds Frozen

variable {p : Position} {n : Nat} {c : Color} {moves : List Move}

/-- Keep the earliest successful test. Reusing a line at a slower
    depth could let the player loop instead of completing the mate. -/
def score (c : Color) (moves : List Move) : Nat → Lower
  | 0, p => if test c moves 0 p then 100 else 0
  | n+1, p =>
    let old := score c moves n p
    if old = 0 && test c moves (n+1) p then 100 - (n+1) else old

theorem score_key (c : Color) (moves : List Move) (n : Nat) : Respects (score c moves n) := by
  intro p q eq
  induction n with
  | zero => simp only [score, key eq]
  | succ n ih => simp only [score, ih, key eq]

theorem score_mono (c : Color) (moves : List Move) (n : Nat) (p : Position) :
    score c moves n p ≤ score c moves (n+1) p := by
  rw [score]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  exact Nat.le_refl _

theorem enough (ok : test c moves n p = true) : 100 - n ≤ score c moves n p := by
  induction n with
  | zero => simp [score, ok]
  | succ n ih =>
    by_cases old : test c moves n p = true
    · exact Nat.le_trans (by omega : 100 - (n+1) ≤ 100 - n)
        (Nat.le_trans (ih old) (score_mono _ _ _ _))
    have blank (k : Nat) (no : test c moves k p ≠ true) : score c moves k p = 0 := by
      induction k with
      | zero => simp [score, no]
      | succ k prev => simp [score, no, prev (mt more no)]
    simp [score, blank n old, ok]

theorem score_ok (c : Color) (moves : List Move) (n : Nat) (p : Position) :
    LowerOK noKeys c (score c moves n) p := by
  induction n with
  | zero =>
    by_cases ok : test c moves 0 p = true
    · exact .inr (.inl (zero.mp ok))
    exact .inl (by simp [score, ok])
  | succ n ih =>
    by_cases same : score c moves (n+1) p = score c moves n p
    · exact lowerOK_mono same (score_mono _ _ _) ih
    have fresh : test c moves (n+1) p = true ∧ score c moves (n+1) p = 100 - (n+1) := by
      rw [score] at same ⊢
      split at same <;> rename_i h
      · exact ⟨((Bool.and_eq_true _ _).mp h).2, if_pos h⟩
      exact (same rfl).elim
    by_cases late : 100 ≤ n+1
    · exact .inl (by omega)
    have live : ¬ OnlyNonAdjacentKings p.board :=
      fun alone => not_dead (wins fresh.1 (k := 0) (by omega)) alone.dead
    rcases next.mp fresh.1 with mat | ⟨has, branch⟩
    · exact .inr (.inl mat)
    have keeps (m : Move) (ok : test c moves n (applyMove p m) = true) :
        Keeps noKeys c (score c moves (n+1)) p m := by
      have le := Nat.le_trans (enough ok) (score_mono _ _ _ _)
      refine .inl ⟨rfl, ?_⟩
      split <;> omega
    refine .inr (.inr ⟨by omega, .inr (by omega), has, live, ?_⟩)
    split at branch <;> rename_i turn
    · obtain ⟨m, _, leg, ok⟩ := branch
      rw [if_pos turn]
      exact ⟨m, leg, keeps _ ok⟩
    rw [if_neg turn]
    exact fun m leg => keeps m (branch m leg)

private theorem exact_depth (pos : 0 < score c moves n p) :
    ∃ k, k ≤ n ∧ test c moves k p = true ∧ score c moves n p = 100 - k := by
  induction n with
  | zero =>
    refine ⟨0, Nat.le_refl _, ?_⟩
    rw [score] at pos ⊢
    split at pos <;> rename_i ok
    · exact ⟨ok, if_pos ok⟩
    omega
  | succ n ih =>
    rw [score] at pos ⊢
    split at pos <;> rename_i h
    · exact ⟨n+1, Nat.le_refl _, ((Bool.and_eq_true _ _).mp h).2, if_pos h⟩
    obtain ⟨k, le, yes, eq⟩ := ih pos
    exact ⟨k, by omega, yes, (if_neg h).trans eq⟩

/-- A pawn move or capture can reset the clock. It must still shorten
    the mate. Look only among the moves used by the counterattack. -/
def advances (c : Color) (moves : List Move) (n : Nat) (p : Position) (m : Move) : Bool :=
  okMove p m && decide (score c moves n p < score c moves n (applyMove p m))

def play (c : Color) (moves : List Move) (n : Nat) : Strategy c := fun s =>
  .move ((moves.find? (advances c moves n s.position)).getD ⟨Square.a1, Square.a1, none⟩)

private theorem progress (pos : 0 < score c moves n p) (notMate : ¬ Mate c p) :
    score c moves n p < 100 ∧ HasLegalMove p ∧
    (if p.sideToMove = c then ∃ m ∈ moves, advances c moves n p m = true
     else ∀ m, IsLegalMove p m → score c moves n p < score c moves n (applyMove p m)) := by
  obtain ⟨_ | k, le, ok, depth⟩ := exact_depth pos
  · exact (notMate (zero.mp ok)).elim
  obtain ⟨has, choices⟩ := (next.mp ok).resolve_left notMate
  have better {q : Position} (tail : test c moves k q = true) :
      score c moves n p < score c moves n q := by
    have mono : score c moves k q ≤ score c moves n q := by
      have kn : k ≤ n := by omega
      clear le depth pos ok choices
      induction kn with
      | refl => exact Nat.le_refl _
      | step _ ih => exact Nat.le_trans ih (score_mono _ _ _ _)
    have := enough tail
    omega
  refine ⟨by omega, has, ?_⟩
  split at choices <;> rename_i side
  · rw [if_pos side]
    obtain ⟨m, mem, leg, tail⟩ := choices
    have allowed : okMove p m = true := by
      simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        ← Bool.not_eq_true, Fast.fastInCheck_iff]
      exact leg
    exact ⟨m, mem, (Bool.and_eq_true _ _).mpr ⟨allowed, decide_eq_true (better tail)⟩⟩
  rw [if_neg side]
  exact fun m leg => better (choices m leg)

private theorem pick {s : GameState}
    (existsMove : ∃ m ∈ moves, advances c moves n s.position m = true) :
    ∃ m, play c moves n s = .move m ∧ IsLegalMove s.position m ∧
      score c moves n s.position < score c moves n (stepState s m).position := by
  cases h : moves.find? (advances c moves n s.position) with
  | none =>
    obtain ⟨m, mem, ok⟩ := existsMove
    exact (List.find?_eq_none.mp h m mem ok).elim
  | some m =>
    have seen := List.find?_some h
    obtain ⟨ok, better⟩ := (Bool.and_eq_true _ _).mp seen
    exact ⟨m, by simp [play, h], Contact.legal_ok ok, of_decide_eq_true better⟩

/-- A score increases on each ply until mate. The same clock and
    repetition argument applies to search and precomputed scores. -/
theorem byScore {s : GameState} {k : Nat} {r : Lower} {f : Strategy c}
    (respects : Respects r)
    (alive : ∀ p, 0 < r p → ¬ IsDeadPosition p)
    (advance : ∀ t : GameState, 0 < r t.position → ¬ Mate c t.position →
      r t.position < 100 ∧ HasLegalMove t.position ∧
      (if t.position.sideToMove = c then
        ∃ m, f t = .move m ∧ IsLegalMove t.position m ∧ r t.position < r (stepState t m).position
       else ∀ m, IsLegalMove t.position m → r t.position < r (applyMove t.position m)))
    (early : s.halfMoveClock < r s.position)
    (time : 100 ≤ k + r s.position)
    (few : repetitionCount s < 3)
    (fresh : ∀ q, r s.position < r q →
      s.history.count (positionKey q) < 2) : ForcesBy c f s k := by
  induction k generalizing s with
  | zero =>
    have mat : Mate c s.position := Classical.byContradiction fun no =>
      by have := (advance s (Nat.zero_lt_of_lt early) no).1; omega
    refine ⟨mate_end mat _, ?_⟩
    rintro (_ | ⟨a, rest⟩) line _ live
    · exact (live.not_checkmate mat.1).elim
    exact (line.1.1.not_checkmate mat.1).elim
  | succ k ih =>
    by_cases mat : Mate c s.position
    · refine ⟨mate_end mat _, ?_⟩
      rintro (_ | ⟨a, rest⟩) line _ live
      · exact Nat.zero_lt_succ _
      exact (line.1.1.not_checkmate mat.1).elim
    obtain ⟨small, has, branch⟩ := advance s (Nat.zero_lt_of_lt early) mat
    have safe : ¬ CanClaimDrawNow s := by unfold CanClaimDrawNow; omega
    have active := alive s.position (Nat.zero_lt_of_lt early)
    have live : Ongoing s := by
      rintro ⟨_, done⟩
      cases done with
      | checkmate h | stalemate h => exact h.2 has
      | deadPosition h => exact active h
      | fivefoldRepetition _ h | seventyFiveMoveRule _ h => omega
    have pursue (a : Move)
        (up : r s.position < r (stepState s a).position) :
        ¬ CanClaimDrawAfter s a ∧ ForcesBy c f (stepState s a) k := by
      let t := stepState s a
      change r s.position < r t.position at up
      have clock : t.halfMoveClock < 100 := by
        simp only [t, stepState]
        split <;> omega
      have count : repetitionCount t < 3 := by
        have clear := fresh t.position up
        change (positionKey t.position :: s.history).count (positionKey t.position) < 3
        rw [List.count_cons_self]
        omega
      have no : ¬ CanClaimDrawAfter s a := by
        change ¬ (repetitionCount t ≥ 3 ∨ t.halfMoveClock ≥ 100)
        omega
      have bigger : t.halfMoveClock < r t.position := by
        have tick : t.halfMoveClock ≤ s.halfMoveClock + 1 := by
          simp only [t, stepState]; split <;> omega
        omega
      refine ⟨no, ih bigger (by change 100 ≤ k + r t.position; omega) count ?_⟩
      intro q high
      have diff : positionKey t.position ≠ positionKey q :=
        fun eq => Nat.ne_of_lt high (respects _ _ eq)
      change (positionKey t.position :: s.history).count (positionKey q) < 2
      rw [List.count_cons_of_ne diff]
      exact fresh q (Nat.lt_trans up high)
    have path : ForcesWin c f s ∧
        ∀ a, IsLegalMove s.position a → (s.position.sideToMove = c → f s = .move a) →
          ForcesBy c f (stepState s a) k := by
      split at branch <;> rename_i turn
      · obtain ⟨m, act, leg, up⟩ := branch
        have nextWin := (pursue m up).2
        refine ⟨.ownMove live turn act leg nextWin.1, ?_⟩
        intro a _ chosen
        cases Action.move.inj (act.symm.trans (chosen turn))
        exact nextWin
      exact ⟨.oppTurn live (opponent turn) (fun h => (safe h).elim)
        (fun a leg h => ((pursue a (branch a leg)).1 h).elim)
        (fun a leg => (pursue a (branch a leg)).2.1),
        fun a leg _ => (pursue a (branch a leg)).2⟩
    refine ⟨path.1, ?_⟩
    rintro (_ | ⟨a, rest⟩) line follows going
    · exact Nat.zero_lt_succ _
    exact Nat.succ_lt_succ ((path.2 a line.1.2 follows.1).2 rest line.2 follows.2 going)

theorem forces {s : GameState} (ok : test c moves n s.position = true)
    (early : s.halfMoveClock + n < 100)
    (fresh : ∀ x, s.history.count x < 2) : ForcesBy c (play c moves n) s n := by
  have reps : repetitionCount s < 2 := fresh _
  have le := enough ok
  refine byScore (score_key c moves n) ?_ ?_ (by omega) (by omega) (by omega) (fun _ _ => fresh _)
  · exact fun _ pos => not_dead (lower_sound noKeys c (score_ok _ _ _) pos)
  intro t pos no
  obtain ⟨small, has, branch⟩ := progress pos no
  refine ⟨small, has, ?_⟩
  split at branch <;> rename_i turn
  · rw [if_pos turn]
    exact pick branch
  rw [if_neg turn]
  exact branch

end SolveChess.Horizon.Counter
