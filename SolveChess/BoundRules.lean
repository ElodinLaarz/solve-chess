import SolveChess.LoneKing
import SolveChess.BoundTable
import SolveChess.Defense

/-! # Rules beside tables

A rule gives a bound for every position that matches a description, with
one proof. A table lists positions. Both produce the same kind of bound,
so they combine. Raising the lower bounds of other positions or lowering
their upper bounds keeps a local condition true. A table can therefore
lead into positions that only a rule or another table covers.
-/

namespace SolveChess.Bounds

open Frozen

variable {b : Blocked} {c : Color}

theorem keeps_mono {lo lo' : Lower} {p : Position} {m : Move} (same : lo' p = lo p)
    (le : ∀ q, lo q ≤ lo' q) (kp : Keeps b c lo p m) : Keeps b c lo' p m := by
  rcases kp with ⟨free, rest⟩ | mate
  · refine .inl ⟨free, ?_⟩
    have next := le (applyMove p m)
    split at rest <;> rename_i reset
    · rw [if_pos reset]
      omega
    · rw [if_neg reset, same]
      omega
  · exact .inr mate

/-- A lower bound stays valid when the bounds elsewhere rise. -/
theorem lowerOK_mono {lo lo' : Lower} {p : Position} (same : lo' p = lo p)
    (le : ∀ q, lo q ≤ lo' q) (ok : LowerOK b c lo p) : LowerOK b c lo' p := by
  rcases ok with zero | mate | ⟨small, turn, legal, bare, moves⟩
  · exact .inl (same.trans zero)
  · exact .inr (.inl mate)
  · rw [← same] at small turn
    refine .inr (.inr ⟨small, turn, legal, bare, ?_⟩)
    split at moves <;> rename_i side
    · obtain ⟨m, hm, kp⟩ := moves
      rw [if_pos side]
      exact ⟨m, hm, keeps_mono same le kp⟩
    · rw [if_neg side]
      exact fun m hm => keeps_mono same le (moves m hm)

theorem stops_mono {hi hi' : Upper} {p : Position} {m : Move} (same : hi' p = hi p)
    (le : ∀ q, hi' q ≤ hi q) (st : Stops b c hi p m) : Stops b c hi' p m := by
  refine ⟨?_, st.2⟩
  rcases st.1 with blocked | rest
  · exact .inl blocked
  · right
    have next := le (applyMove p m)
    split at rest <;> rename_i reset
    · rw [if_pos reset]
      omega
    · rw [if_neg reset, same]
      omega

/-- An upper bound stays valid when the bounds elsewhere fall. -/
theorem upperOK_mono {hi hi' : Upper} {p : Position} (same : hi' p = hi p)
    (le : ∀ q, hi' q ≤ hi q) (ok : UpperOK b c hi p) : UpperOK b c hi' p := by
  rcases ok with big | ⟨side, big⟩ | stuck | kings | rest
  · exact .inl (by rw [same]; exact big)
  · exact .inr (.inl ⟨side, by rw [same]; exact big⟩)
  · exact .inr (.inr (.inl stuck))
  · exact .inr (.inr (.inr (.inl kings)))
  · refine .inr (.inr (.inr (.inr ?_)))
    split at rest <;> rename_i side
    · rw [if_pos side]
      exact fun m hm => stops_mono same le (rest m hm)
    · rw [if_neg side]
      obtain ⟨m, hm, st⟩ := rest
      exact ⟨m, hm, stops_mono same le st⟩

/-- The larger of two valid lower bounds is valid. Each position keeps
    the argument that gave its own bound. -/
theorem lowerOK_max {lo₁ lo₂ : Lower} (ok₁ : ∀ p, LowerOK b c lo₁ p)
    (ok₂ : ∀ p, LowerOK b c lo₂ p) (p : Position) :
    LowerOK b c (fun q => max (lo₁ q) (lo₂ q)) p := by
  by_cases h : lo₂ p ≤ lo₁ p
  · exact lowerOK_mono (Nat.max_eq_left h) (fun _ => Nat.le_max_left _ _) (ok₁ p)
  · exact lowerOK_mono (Nat.max_eq_right (Nat.le_of_not_ge h))
      (fun _ => Nat.le_max_right _ _) (ok₂ p)

/-- The smaller of two valid upper bounds is valid. -/
theorem upperOK_min {hi₁ hi₂ : Upper} (ok₁ : ∀ p, UpperOK b c hi₁ p)
    (ok₂ : ∀ p, UpperOK b c hi₂ p) (p : Position) :
    UpperOK b c (fun q => min (hi₁ q) (hi₂ q)) p := by
  by_cases h : hi₁ p ≤ hi₂ p
  · exact upperOK_mono (Nat.min_eq_left h) (fun _ => Nat.min_le_left _ _) (ok₁ p)
  · exact upperOK_mono (Nat.min_eq_right (Nat.le_of_not_ge h))
      (fun _ => Nat.min_le_right _ _) (ok₂ p)

/-- Evaluate the second bound only if it can improve the first. -/
def preferZero (a b : Upper) : Upper := fun p =>
  let k := a p
  if k = 0 then 0 else min k (b p)

theorem preferZero_eq (a b : Upper) : preferZero a b = fun p => min (a p) (b p) := by
  funext p
  simp only [preferZero]
  split <;> omega

/-! ## A table that leads into a rule -/

namespace Table

variable {t : Table}

/-- Read a table together with bounds that were proved elsewhere. -/
def lowerWith (t : Table) (rule : Lower) : Lower := fun q => max (t.lower q) (rule q)

def upperWith (t : Table) (rule : Upper) : Upper := fun q => min (t.upper q) (rule q)

/-- Keep the pointwise minimum transparent to proofs. Compiled play uses
    the kernel-proved equivalent that skips the rule on a zero hit. -/
def lookupFirst (t : Table) (rule : Upper) := preferZero t.upper rule

@[csimp] theorem upperWith_eq_lookupFirst : upperWith = lookupFirst := by
  funext t rule
  exact (preferZero_eq _ _).symm

theorem lowerWith_respects {rule : Lower} (r : Respects rule) : Respects (t.lowerWith rule) :=
  fun p q eq => by simp only [lowerWith, t.lower_respects p q eq, r p q eq]

theorem upperWith_respects {rule : Upper} (r : Respects rule) : Respects (t.upperWith rule) :=
  fun p q eq => by simp only [upperWith, t.upper_respects p q eq, r p q eq]

/-- Check each entry against the table and the rule together, and that
    the index finds it. -/
def checkLowerWith (b : Blocked) (c : Color) (rule : Lower) (t : Table) : Bool :=
  t.entries.toList.all fun e =>
    t.shows e && decide (LowerOK b c (t.lowerWith rule) e.position)

def checkUpperWith (b : Blocked) (c : Color) (rule : Upper) (t : Table) : Bool :=
  t.entries.toList.all fun e =>
    t.shows e && decide (UpperOK b c (t.upperWith rule) e.position)

private theorem entry_of_find {p : Position} (found : t.find? p ≠ none) :
    ∃ e ∈ t.entries.toList, positionKey e.position = positionKey p := by
  cases hf : t.find? p with
  | none => exact (found hf).elim
  | some n =>
    obtain ⟨e, he, eq, _⟩ := find?_mem hf
    exact ⟨e, Array.mem_toList_iff.mpr he, eq⟩

/-- The rule holds everywhere by its own proof. Entries that improve on
    it are checked against the combination. -/
theorem lower_ok_with {rule : Lower} (rule_ok : ∀ p, LowerOK b c rule p) (r : Respects rule)
    (h : t.checkLowerWith b c rule = true) (p : Position) :
    LowerOK b c (t.lowerWith rule) p := by
  by_cases le : t.lower p ≤ rule p
  · exact lowerOK_mono (Nat.max_eq_right le) (fun _ => Nat.le_max_right _ _) (rule_ok p)
  · have found : t.find? p ≠ none := by
      intro none
      simp [lower, none] at le
    obtain ⟨e, he, eq⟩ := entry_of_find found
    exact (lowerOK_congr (lowerWith_respects r) eq).mp
      (of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h e he)).2)

theorem upper_ok_with {rule : Upper} (rule_ok : ∀ p, UpperOK b c rule p) (r : Respects rule)
    (h : t.checkUpperWith b c rule = true) (p : Position) :
    UpperOK b c (t.upperWith rule) p := by
  by_cases le : rule p ≤ t.upper p
  · exact upperOK_mono (Nat.min_eq_right le) (fun _ => Nat.min_le_right _ _) (rule_ok p)
  · by_cases found : t.find? p = none
    · left
      have big : t.upper p = 150 := by simp [upper, found]
      simp only [upperWith, big]
      omega
    · obtain ⟨e, he, eq⟩ := entry_of_find found
      exact (upperOK_congr (upperWith_respects r) eq).mp
        (of_decide_eq_true ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h e he)).2)

/-- With a rule beside it, an accepted table still reads every stored
    entry back with its own bound. -/
theorem lower_entry_with {rule : Lower} (h : t.checkLowerWith b c rule = true) {e : Entry}
    (he : e ∈ t.entries) : t.lower e.position = e.bound := by
  have found := shows_iff.mp
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h e (Array.mem_toList_iff.mpr he))).1
  simp [lower, found]

theorem upper_entry_with {rule : Upper} (h : t.checkUpperWith b c rule = true) {e : Entry}
    (he : e ∈ t.entries) : t.upper e.position = e.bound := by
  have found := shows_iff.mp
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h e (Array.mem_toList_iff.mpr he))).1
  simp [upper, found]

end Table

/-! ## Defense tables as upper bounds -/

/-- A defense table bounds the opponent at zero wherever it applies. -/
def ofDefense (t : Defense.Table) : Upper := fun p => if Defense.Next t p then 0 else 150

/-- The bound reads the repetition key alone, so it can stand beside a
    table in `Table.upper_ok_with`. -/
theorem ofDefense_respects (t : Defense.Table) : Respects (ofDefense t) := by
  intro p q eq
  have board : p.board = q.board := congrArg PositionKey.board eq
  have same : Defense.Next t p ↔ Defense.Next t q := by
    simp only [Defense.Next, Defense.Covers, eq, board]
  simp only [ofDefense, same]

private theorem alive {t : Defense.Table} (valid : Defense.Valid c t) {q : Position}
    (next : Defense.Next t q) (turn : q.sideToMove = c) : ¬ IsCheckmate q := by
  intro mate
  rcases next with covered | bare
  · have v := valid.at_lookup covered
    rw [Defense.ValidAt.eq_def, if_pos turn] at v
    cases hm : Defense.lookup t q <;> rw [hm] at v
    · exact v.1 mate.1
    · exact mate.2 ⟨_, v.1⟩
  · have check := mate.1
    cases side : q.sideToMove <;> rw [side] at check
    · exact bare.2.1 check
    · exact bare.2.2 check

/-- Every valid defense table is an upper-bound certificate. The earlier
    format is the special case of a bound that ignores the clock. -/
theorem ofDefense_ok {t : Defense.Table} (valid : Defense.Valid c t) (b : Blocked)
    (p : Position) : UpperOK b c.opponent (ofDefense t) p := by
  by_cases inside : Defense.Next t p
  case neg => exact .inl (by simp [ofDefense, inside])
  have zero (q : Position) (h : Defense.Next t q) : ofDefense t q = 0 := by
    simp [ofDefense, h]
  have stop (m : Move) (next : Defense.Next t (applyMove p m))
      (nm : ¬ Mate c.opponent (applyMove p m)) : Stops b c.opponent (ofDefense t) p m := by
    refine ⟨.inr ?_, nm⟩
    rw [zero _ next]
    split
    · rfl
    · exact .inr (Nat.zero_le _)
  by_cases bare : OnlyNonAdjacentKings p.board
  · exact .inr (.inr (.inr (.inl bare)))
  have covered := inside.resolve_right bare
  have v := valid.at_lookup covered
  refine .inr (.inr ?_)
  by_cases turn : p.sideToMove = c
  · rw [Defense.ValidAt.eq_def, if_pos turn] at v
    cases hm : Defense.lookup t p <;> rw [hm] at v
    · exact .inl v.2
    · rename_i m
      refine .inr (.inr ?_)
      rw [if_neg (by rw [turn]; exact Color.self_ne_opponent c)]
      refine ⟨m, v.1, stop m v.2 ?_⟩
      intro mate
      have side : (applyMove p m).sideToMove.opponent = c := by
        change p.sideToMove.opponent.opponent = c
        rw [Color.opponent_opponent, turn]
      exact Color.self_ne_opponent c (side.symm.trans mate.2)
  · rw [Defense.ValidAt.eq_def, if_neg turn] at v
    refine .inr (.inr ?_)
    rw [if_pos (other turn)]
    intro m hm
    have next := v.2 m hm
    refine stop m next ?_
    intro mate
    refine alive valid next ?_ mate.1
    change p.sideToMove.opponent = c
    rw [other turn, Color.opponent_opponent]

end SolveChess.Bounds
