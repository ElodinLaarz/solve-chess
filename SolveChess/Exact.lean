import SolveChess.BoundRules

/-! # Exact tables checked in one pass per entry

An exact table stores, for one attacker, the number of clocks at which the
attacker wins from each position. The same number is the lower and the
upper bound. `exactOk` checks both local conditions for an entry with a
single list of legal moves and one lookup per move.

A position where the attacker has mated carries the label 150 with the
defender to move. The check verifies that label at every entry, so a
later entry can read it from the table. No legal moves need to be
generated for the position after a move.
-/

namespace SolveChess.Bounds

open Frozen

/-- The empty fixed set, as at the opening. -/
def noKeys : Blocked := fun _ => false

namespace Table

/-- Read whether the attacker has mated. A stored position uses its label.
    Any other position is tested directly. -/
def matedOf (c : Color) (v : Option Nat) (q : Position) : Bool :=
  match v with
  | some n => n == 150 && decide (q.sideToMove ≠ c)
  | none => decide (Mate c q)

def mated (c : Color) (t : Table) (q : Position) : Bool := matedOf c (t.find? q) q

/-- Whether a move keeps the lower bound `n` and whether it stops a win
    from the upper bound `n`, from one lookup. -/
def judge (c : Color) (t : Table) (n : Nat) (p : Position) (m : Move) : Bool × Bool :=
  let q := applyMove p m
  let v := t.find? q
  let mate := matedOf c v q
  if resetsHalfMoveClock p m then
    (decide (0 < v.getD 0) || mate, decide (v.getD 150 = 0) && !mate)
  else
    (decide (n < v.getD 0 ∧ n ≤ 99) || mate, decide (99 ≤ n ∨ v.getD 150 ≤ n + 1) && !mate)

/-- Check one position against a supplied list of its legal moves. -/
def exactOkWith (c : Color) (t : Table) (p : Position) (moves : List Move) : Bool :=
  match t.find? p with
  | none => true
  | some n =>
    if moves.isEmpty then
      if InCheck p.board p.sideToMove ∧ p.sideToMove.opponent = c then n == 150 else n == 0
    else
      let judged := moves.map (judge c t n p)
      let bare := decide (OnlyNonAdjacentKings p.board)
      (n == 0 || (decide (n ≤ 150 ∧ (p.sideToMove = c ∨ n ≤ 100)) && !bare &&
        (if p.sideToMove = c then judged.any (·.1) else judged.all (·.1)))) &&
      (decide (150 ≤ n ∨ (p.sideToMove ≠ c ∧ 100 ≤ n)) || bare ||
        (if p.sideToMove = c then judged.all (·.2) else judged.any (·.2)))

/-- Check one position with the reference move generator. -/
def exactOk (c : Color) (t : Table) (p : Position) : Bool :=
  exactOkWith c t p (legalMoves p)

/-- Check one stored entry. The index must find it with its own number.
    `exactOkWith` alone accepts a position the lookup misses, so an entry
    the index hides would otherwise pass unchecked. -/
def exactEntryOk (c : Color) (t : Table) (e : Entry) (moves : List Move) : Bool :=
  t.shows e && t.exactOkWith c e.position moves

/-- Every stored entry passes with the move lists that `gen` supplies. -/
def Accepted (c : Color) (t : Table) (gen : Position → List Move) : Prop :=
  (∀ p m, m ∈ gen p ↔ IsLegalMove p m) ∧
    ∀ e ∈ t.entries.toList, exactEntryOk c t e (gen e.position) = true

variable {c : Color} {t : Table}

private theorem Accepted.passes {gen : Position → List Move} (ok : Accepted c t gen) {e : Entry}
    (he : e ∈ t.entries.toList) : exactOkWith c t e.position (gen e.position) = true :=
  ((Bool.and_eq_true _ _).mp (ok.2 e he)).2

private theorem mate_congr {p q : Position} (eq : positionKey p = positionKey q) :
    Mate c p ↔ Mate c q := by
  have board : p.board = q.board := congrArg PositionKey.board eq
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  simp only [Mate, IsCheckmate, HasLegalMove, side, board, isLegalMove_iff_of_positionKey_eq eq]

private theorem lower_eq {p : Position} {n : Nat} (h : t.find? p = some n) : t.lower p = n := by
  simp [lower, h]

private theorem upper_eq {p : Position} {n : Nat} (h : t.find? p = some n) : t.upper p = n := by
  simp [upper, h]

/-- An accepted entry is labelled 150 with the defender to move exactly
    when the attacker has mated there. -/
private theorem label_here {p : Position} {moves : List Move} {n : Nat}
    (spec : ∀ m, m ∈ moves ↔ IsLegalMove p m) (h : t.find? p = some n)
    (ok : exactOkWith c t p moves = true) :
    Mate c p ↔ n = 150 ∧ p.sideToMove ≠ c := by
  unfold exactOkWith at ok
  rw [h] at ok
  dsimp only at ok
  by_cases empty : moves.isEmpty = true
  · rw [if_pos empty] at ok
    have none : ¬ HasLegalMove p := by
      rintro ⟨m, hm⟩
      have := (spec m).mpr hm
      rw [List.isEmpty_iff.mp empty] at this
      contradiction
    by_cases mate : InCheck p.board p.sideToMove ∧ p.sideToMove.opponent = c
    · rw [if_pos mate] at ok
      have side : p.sideToMove ≠ c := by
        rw [← mate.2]
        exact Color.self_ne_opponent _
      exact ⟨fun _ => ⟨by simpa using ok, side⟩, fun _ => ⟨⟨mate.1, none⟩, mate.2⟩⟩
    · rw [if_neg mate] at ok
      have zero : n = 0 := by simpa using ok
      constructor
      · intro m
        exact (mate ⟨m.1.1, m.2⟩).elim
      · rintro ⟨big, _⟩
        omega
  · rw [if_neg empty] at ok
    have some : HasLegalMove p := by
      cases hm : moves with
      | nil => simp [hm] at empty
      | cons m _ => exact ⟨m, (spec m).mp (by simp [hm])⟩
    constructor
    · intro m
      exact (m.1.2 some).elim
    · rintro ⟨big, side⟩
      exfalso
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
      rcases ok.1 with zero | ⟨⟨⟨_, turn⟩, _⟩, _⟩
      · omega
      · rcases turn with turn | small
        · exact side turn
        · omega

private theorem label (ok : Accepted c t gen) {q : Position} {n : Nat}
    (h : t.find? q = some n) : Mate c q ↔ n = 150 ∧ q.sideToMove ≠ c := by
  obtain ⟨e, he, eq, _⟩ := find?_mem h
  have same : t.find? e.position = some n := by rw [t.find?_congr eq, h]
  have here := label_here (ok.1 e.position) same (ok.passes (Array.mem_toList_iff.mpr he))
  have side : e.position.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  rw [← mate_congr eq, here, side]

private theorem matedOf_find (c : Color) (t : Table) (q : Position) :
    matedOf c (t.find? q) q = mated c t q := rfl

private theorem mated_iff (ok : Accepted c t gen) (q : Position) :
    mated c t q = true ↔ Mate c q := by
  unfold mated matedOf
  cases h : t.find? q with
  | none => simp
  | some n =>
    change (n == 150 && decide (q.sideToMove ≠ c)) = true ↔ Mate c q
    exact ⟨fun yes => (label ok h).mpr (by simpa using yes),
      fun mate => by simpa using (label ok h).mp mate⟩

private theorem judge_keeps (ok : Accepted c t gen) {p : Position} {n : Nat}
    (h : t.find? p = some n) {m : Move} (yes : (judge c t n p m).1 = true) :
    Keeps noKeys c t.lower p m := by
  unfold judge at yes
  dsimp only at yes
  unfold Keeps
  rw [lower_eq h]
  by_cases reset : resetsHalfMoveClock p m = true
  · rw [if_pos reset] at yes ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, matedOf_find, mated_iff ok] at yes
    exact yes.imp (fun pos => ⟨rfl, pos⟩) id
  · rw [if_neg reset] at yes ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq, matedOf_find, mated_iff ok] at yes
    exact yes.imp (fun pos => ⟨rfl, pos⟩) id

private theorem judge_stops (ok : Accepted c t gen) {p : Position} {n : Nat}
    (h : t.find? p = some n) {m : Move} (yes : (judge c t n p m).2 = true) :
    Stops noKeys c t.upper p m := by
  unfold judge at yes
  dsimp only at yes
  unfold Stops
  rw [upper_eq h]
  by_cases reset : resetsHalfMoveClock p m = true
  · rw [if_pos reset] at yes ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
      matedOf_find, mated_iff ok] at yes
    exact ⟨.inr yes.1, yes.2⟩
  · rw [if_neg reset] at yes ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true,
      matedOf_find, mated_iff ok] at yes
    exact ⟨.inr yes.1, yes.2⟩

private theorem entry_ok (ok : Accepted c t gen) {p : Position} {moves : List Move} {n : Nat}
    (spec : ∀ m, m ∈ moves ↔ IsLegalMove p m) (h : t.find? p = some n)
    (pass : exactOkWith c t p moves = true) :
    LowerOK noKeys c t.lower p ∧ UpperOK noKeys c t.upper p := by
  unfold exactOkWith at pass
  rw [h] at pass
  dsimp only at pass
  by_cases empty : moves.isEmpty = true
  · rw [if_pos empty] at pass
    have none : ¬ HasLegalMove p := by
      rintro ⟨m, hm⟩
      have := (spec m).mpr hm
      rw [List.isEmpty_iff.mp empty] at this
      contradiction
    refine ⟨?_, .inr (.inr (.inl none))⟩
    by_cases mate : InCheck p.board p.sideToMove ∧ p.sideToMove.opponent = c
    · exact .inr (.inl ⟨⟨mate.1, none⟩, mate.2⟩)
    · rw [if_neg mate] at pass
      exact .inl (by rw [lower_eq h]; simpa using pass)
  · rw [if_neg empty] at pass
    have some : HasLegalMove p := by
      cases hm : moves with
      | nil => simp [hm] at empty
      | cons m _ => exact ⟨m, (spec m).mp (by simp [hm])⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at pass
    obtain ⟨low, high⟩ := pass
    constructor
    · rcases low with zero | ⟨⟨⟨small, turn⟩, bare⟩, branch⟩
      · exact .inl (by rw [lower_eq h]; exact zero)
      · refine .inr (.inr ⟨by rw [lower_eq h]; exact small,
          turn.imp_right (by rw [lower_eq h]; exact id), some, bare, ?_⟩)
        by_cases side : p.sideToMove = c
        · rw [if_pos side] at branch ⊢
          obtain ⟨j, hj, yes⟩ := List.any_eq_true.mp branch
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj
          exact ⟨m, (spec m).mp hm, judge_keeps ok h yes⟩
        · rw [if_neg side] at branch ⊢
          intro m hm
          exact judge_keeps ok h
            (List.all_eq_true.mp branch _ (List.mem_map.mpr ⟨m, (spec m).mpr hm, rfl⟩))
    · rcases high with (big | bare) | branch
      · rcases big with big | ⟨side, big⟩
        · exact .inl (by rw [upper_eq h]; exact big)
        · exact .inr (.inl ⟨side, by rw [upper_eq h]; exact big⟩)
      · exact .inr (.inr (.inr (.inl bare)))
      · refine .inr (.inr (.inr (.inr ?_)))
        by_cases side : p.sideToMove = c
        · rw [if_pos side] at branch ⊢
          intro m hm
          exact judge_stops ok h
            (List.all_eq_true.mp branch _ (List.mem_map.mpr ⟨m, (spec m).mpr hm, rfl⟩))
        · rw [if_neg side] at branch ⊢
          obtain ⟨j, hj, yes⟩ := List.any_eq_true.mp branch
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj
          exact ⟨m, (spec m).mp hm, judge_stops ok h yes⟩

/-- An accepted table is a valid lower bound and a valid upper bound. -/
theorem exact_ok (ok : Accepted c t gen) :
    (∀ p, LowerOK noKeys c t.lower p) ∧ (∀ p, UpperOK noKeys c t.upper p) := by
  have each (p : Position) : LowerOK noKeys c t.lower p ∧ UpperOK noKeys c t.upper p := by
    cases h : t.find? p with
    | none =>
      exact ⟨.inl (by simp [lower, h]), .inl (by simp [upper, h])⟩
    | some n =>
      obtain ⟨e, he, eq, _⟩ := find?_mem h
      have same : t.find? e.position = some n := by rw [t.find?_congr eq, h]
      have here := entry_ok ok (ok.1 e.position) same (ok.passes (Array.mem_toList_iff.mpr he))
      exact ⟨(lowerOK_congr t.lower_respects eq).mp here.1,
        (upperOK_congr t.upper_respects eq).mp here.2⟩
  exact ⟨fun p => (each p).1, fun p => (each p).2⟩

/-- The stored number is exact. From a stored position the attacker wins
    at a clock if and only if the clock is below the number, or the
    attacker has already mated. -/
theorem exact_value (ok : Accepted c t gen) {p : Position} {n : Nat}
    (h : t.find? p = some n) (k : Nat) :
    wins noKeys c p k = true ↔ Mate c p ∨ k < n := by
  obtain ⟨low, high⟩ := exact_ok ok
  constructor
  · intro win
    by_cases mate : Mate c p
    · exact .inl mate
    · right
      apply Nat.lt_of_not_ge
      intro le
      have fail := upper_sound noKeys c high (p := p) (k := k) (by rw [upper_eq h]; exact le) mate
      rw [fail] at win
      contradiction
  · rintro (mate | lt)
    · exact mate_wins mate _ _
    · exact lower_sound noKeys c low (by rw [lower_eq h]; exact lt)

/-- Every stored number of an accepted table is exact, whatever the index
    does. -/
theorem exact_entry (ok : Accepted c t gen) {e : Entry} (he : e ∈ t.entries) (k : Nat) :
    wins noKeys c e.position k = true ↔ Mate c e.position ∨ k < e.bound :=
  exact_value ok (shows_iff.mp
    ((Bool.and_eq_true _ _).mp (ok.2 e (Array.mem_toList_iff.mpr he))).1) k

/-- A complete solution for a stored position, under three conditions.
    Black has only a king, the position is not checkmate, and the game
    starts here, so the history holds this position alone. The clock may
    be anything. Below the stored number White wins from the table. From
    there on Black draws from the same table and White cannot lose to a
    lone king. A position reached with earlier occurrences needs
    `Table.attack_wins` or `Table.defend_safe` and their conditions. -/
def solveLone {gen : Position → List Move} (ok : Accepted .white t gen) {p : Position} {n : Nat}
    (h : t.find? p = some n) (k : Nat) (only : OnlyKing .black p.board)
    (alive : ¬ IsCheckmate p) : SolutionFrom ⟨p, k, [positionKey p]⟩ :=
  if lt : k < n then
    .whiteWins (attack noKeys .white t.lower)
      (attack_wins_fresh (exact_ok ok).1 t.lower_respects (by rw [lower_eq h]; exact lt))
  else
    Bounds.draw (white := t.upper) (black := loneKing .black) (exact_ok ok).2
      (loneKing_ok _ .black)
      (by change t.upper p ≤ k; rw [upper_eq h]; exact Nat.le_of_not_lt lt)
      (by change loneKing .black p ≤ k; rw [loneKing_eq_zero only]; exact Nat.zero_le _)
      (fun mate => alive mate.1) (fun mate => alive mate.1)

theorem solveLone_outcome {gen : Position → List Move} (ok : Accepted .white t gen)
    {p : Position} {n : Nat} (h : t.find? p = some n) (k : Nat)
    (only : OnlyKing .black p.board) (alive : ¬ IsCheckmate p) :
    (solveLone ok h k only alive).outcome = if k < n then .whiteWins else .draw := by
  unfold solveLone
  split <;> rfl

end Table

end SolveChess.Bounds

/-- info: 'SolveChess.Bounds.Table.exactOkWith' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Bounds.Table.exactOkWith
