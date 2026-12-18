import SolveChess.FrozenPlay

/-! # Bounds that are checked one position at a time

`Frozen.wins` decides a forced win by exhaustive search. Here a certificate
assigns each position a bound on the last winning clock. Each bound is
compared only with the bounds of the positions one move away.

The position graph has cycles, but a position and clock never repeat along
a line of play. The same induction on `stateMeasure` that makes the search
terminate therefore proves both kinds of bound. A lower bound certifies a
win. An upper bound certifies a defense. Equal bounds give the exact value
at every clock.
-/

namespace SolveChess.Bounds

open Frozen

/-- `c` wins at every clock below `lo p`. Zero claims nothing. -/
abbrev Lower := Position → Nat

/-- Unless `c` has already mated, `c` does not win at any clock from
    `hi p` on. A value of 150 claims nothing. -/
abbrev Upper := Position → Nat

variable (b : Blocked) (c : Color)

/-- The move preserves a lower bound. A move that leaves the clock running
    must reach a strictly larger bound and stay below the claim threshold. -/
def Keeps (lo : Lower) (p : Position) (m : Move) : Prop :=
  (b (positionKey (applyMove p m)) = false ∧
    if resetsHalfMoveClock p m then 0 < lo (applyMove p m)
    else lo p < lo (applyMove p m) ∧ lo p ≤ 99) ∨ Mate c (applyMove p m)

instance (lo : Lower) (p : Position) (m : Move) : Decidable (Keeps b c lo p m) := by
  unfold Keeps
  infer_instance

instance decidableExistsLegal (p : Position) (P : Move → Prop) [DecidablePred P] :
    Decidable (∃ m, IsLegalMove p m ∧ P m) :=
  decidable_of_iff (∃ m ∈ legalMoves p, P m) (by simp only [mem_legalMoves_iff])

instance decidableForallLegal (p : Position) (P : Move → Prop) [DecidablePred P] :
    Decidable (∀ m, IsLegalMove p m → P m) :=
  decidable_of_iff (∀ m ∈ legalMoves p, P m) (by simp only [mem_legalMoves_iff])

/-- The local condition for a lower bound. The attacker needs one move
    that keeps the bound. Every reply by the defender must keep it. -/
def LowerOK (lo : Lower) (p : Position) : Prop :=
  lo p = 0 ∨ Mate c p ∨
    (lo p ≤ 150 ∧ (p.sideToMove = c ∨ lo p ≤ 100) ∧ HasLegalMove p ∧
      ¬ OnlyNonAdjacentKings p.board ∧
      if p.sideToMove = c then ∃ m, IsLegalMove p m ∧ Keeps b c lo p m
      else ∀ m, IsLegalMove p m → Keeps b c lo p m)

instance (lo : Lower) (p : Position) : Decidable (LowerOK b c lo p) := by
  unfold LowerOK
  infer_instance

/-- Local lower bounds are sound, even when positions repeat. -/
theorem lower_sound {lo : Lower} (ok : ∀ p, LowerOK b c lo p) {p : Position} {k : Nat}
    (h : k < lo p) : wins b c p k = true := by
  rcases ok p with zero | mate | ⟨le, turn, legal, bare, moves⟩
  · omega
  · exact mate_wins mate b k
  have lt : k < 150 := Nat.lt_of_lt_of_le h le
  have keep (m : Move) (hm : IsLegalMove p m) (kp : Keeps b c lo p m) : Good b c p k m := by
    rw [good_iff]
    rcases kp with ⟨free, rest⟩ | mate
    · have small : tick p k m < 100 ∧ tick p k m < lo (applyMove p m) := by
        unfold tick
        split at rest <;> rename_i reset
        · rw [if_pos reset]
          exact ⟨by decide, rest⟩
        · rw [if_neg reset]
          omega
      exact .inr ⟨small.1, free, lower_sound ok small.2⟩
    · exact .inl mate
  refine wins_spec.mpr (.inr ⟨lt, turn.imp_right (fun _ => by omega), legal, bare, ?_⟩)
  split at moves <;> rename_i side
  · obtain ⟨m, hm, kp⟩ := moves
    rw [if_pos side]
    exact ⟨m, hm, keep m hm kp⟩
  · rw [if_neg side]
    exact fun m hm => keep m hm (moves m hm)
termination_by stateMeasure ⟨p, k, []⟩
decreasing_by exact stateMeasure_lt_of_legalMove (s := ⟨p, k, []⟩) lt hm

/-- The move refutes a win from the bound on. Reaching a blocked key or
    halfmove 100 lets the defender claim. -/
def Stops (hi : Upper) (p : Position) (m : Move) : Prop :=
  (b (positionKey (applyMove p m)) = true ∨
    if resetsHalfMoveClock p m then hi (applyMove p m) = 0
    else 99 ≤ hi p ∨ hi (applyMove p m) ≤ hi p + 1) ∧ ¬ Mate c (applyMove p m)

instance (hi : Upper) (p : Position) (m : Move) : Decidable (Stops b c hi p m) := by
  unfold Stops
  infer_instance

/-- The local condition for an upper bound. The defender needs one move
    that stops the win. Every move by the attacker must fail. -/
def UpperOK (hi : Upper) (p : Position) : Prop :=
  150 ≤ hi p ∨ (p.sideToMove ≠ c ∧ 100 ≤ hi p) ∨ ¬ HasLegalMove p ∨
    OnlyNonAdjacentKings p.board ∨
    if p.sideToMove = c then ∀ m, IsLegalMove p m → Stops b c hi p m
    else ∃ m, IsLegalMove p m ∧ Stops b c hi p m

instance (hi : Upper) (p : Position) : Decidable (UpperOK b c hi p) := by
  unfold UpperOK
  infer_instance

/-- Local upper bounds are sound. No separate argument for cycles is needed. -/
theorem upper_sound {hi : Upper} (ok : ∀ p, UpperOK b c hi p) {p : Position} {k : Nat}
    (h : hi p ≤ k) (nm : ¬ Mate c p) : wins b c p k = false := by
  apply Bool.eq_false_iff.mpr
  intro win
  rcases wins_spec.mp win with mate | ⟨lt, turn, legal, bare, moves⟩
  · exact nm mate
  have stop (m : Move) (hm : IsLegalMove p m) (st : Stops b c hi p m) : ¬ Good b c p k m := by
    rw [good_iff]
    rintro (mate | ⟨small, free, w⟩)
    · exact st.2 mate
    rcases st.1 with blocked | rest
    · rw [blocked] at free
      contradiction
    have le : hi (applyMove p m) ≤ tick p k m := by
      unfold tick at small ⊢
      split at rest <;> rename_i reset
      · rw [if_pos reset]
        omega
      · rw [if_neg reset] at small ⊢
        omega
    rw [upper_sound ok le st.2] at w
    contradiction
  rcases ok p with big | ⟨side, big⟩ | stuck | kings | rest
  · omega
  · rcases turn with t | t
    · exact side t
    · omega
  · exact stuck legal
  · exact bare kings
  · split at rest <;> rename_i t
    · rw [if_pos t] at moves
      obtain ⟨m, hm, good⟩ := moves
      exact stop m hm (rest m hm) good
    · rw [if_neg t] at moves
      obtain ⟨m, hm, st⟩ := rest
      exact stop m hm st (moves m hm)
termination_by stateMeasure ⟨p, k, []⟩
decreasing_by exact stateMeasure_lt_of_legalMove (s := ⟨p, k, []⟩) lt hm

/-! ## Bounds stored by repetition key -/

/-- The bound depends only on the repetition key. -/
def Respects (f : Position → Nat) : Prop :=
  ∀ p q, positionKey p = positionKey q → f p = f q

variable {b c}

theorem lowerOK_congr {lo : Lower} (r : Respects lo) {p q : Position}
    (eq : positionKey p = positionKey q) : LowerOK b c lo p ↔ LowerOK b c lo q := by
  have board : p.board = q.board := congrArg PositionKey.board eq
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  simp only [LowerOK, Keeps, Mate, IsCheckmate, HasLegalMove, reset_eq, isPawnMove, side, board,
    isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq, r p q eq]

theorem upperOK_congr {hi : Upper} (r : Respects hi) {p q : Position}
    (eq : positionKey p = positionKey q) : UpperOK b c hi p ↔ UpperOK b c hi q := by
  have board : p.board = q.board := congrArg PositionKey.board eq
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  simp only [UpperOK, Stops, Mate, IsCheckmate, HasLegalMove, reset_eq, isPawnMove, side, board,
    isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq, r p q eq]

/-- Checking one representative per key covers every position that makes
    a claim, including positions with stale castling or en passant flags. -/
theorem lowerOK_of_cover {lo : Lower} (r : Respects lo) (reps : List Position)
    (cover : ∀ p, 0 < lo p → ∃ q ∈ reps, positionKey q = positionKey p)
    (ok : ∀ q ∈ reps, LowerOK b c lo q) (p : Position) : LowerOK b c lo p := by
  by_cases zero : lo p = 0
  · exact .inl zero
  obtain ⟨q, hq, eq⟩ := cover p (Nat.pos_of_ne_zero zero)
  exact (lowerOK_congr r eq).mp (ok q hq)

theorem upperOK_of_cover {hi : Upper} (r : Respects hi) (reps : List Position)
    (cover : ∀ p, hi p < 150 → ∃ q ∈ reps, positionKey q = positionKey p)
    (ok : ∀ q ∈ reps, UpperOK b c hi q) (p : Position) : UpperOK b c hi p := by
  by_cases big : 150 ≤ hi p
  · exact .inl big
  obtain ⟨q, hq, eq⟩ := cover p (Nat.lt_of_not_ge big)
  exact (upperOK_congr r eq).mp (ok q hq)

end SolveChess.Bounds
