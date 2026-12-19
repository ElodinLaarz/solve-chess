import SolveChess.BoundPlay

/-! # Finite tables of bounds

A table stores one bound per repetition key. Checking it takes one pass
over the entries. Each entry is compared with the entries one move away.

The index is not trusted. A lookup counts only when the stored key equals
the requested key, so a hash table, a sorted array or a perfect index can
serve without any proof about that structure. A wrong index can only hide
entries. The checks reject a table with a hidden entry, so an accepted
table proves every bound it stores.
-/

namespace SolveChess.Bounds

open Frozen

/-- Compare keys square by square. The derived equality test transports a
    proof along the board equality, which the kernel cannot evaluate when
    two equal boards were built in different ways. The three small fields
    come first, so most mismatches never reach the 64 squares. -/
def sameKey (a b : PositionKey) : Bool :=
  decide (a.sideToMove = b.sideToMove) && decide (a.castling = b.castling) &&
    decide (a.effectiveEnPassant = b.effectiveEnPassant) && decide (∀ sq, a.board sq = b.board sq)

theorem sameKey_iff {a b : PositionKey} : sameKey a b = true ↔ a = b := by
  constructor
  · intro h
    simp only [sameKey, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨side, rights⟩, target⟩, board⟩ := h
    cases a
    cases b
    simp only at board side rights target
    simp only [PositionKey.mk.injEq]
    exact ⟨Board.ext board, side, rights, target⟩
  · rintro rfl
    simp [sameKey]

/-- A stored bound for one repetition key. -/
structure Entry where
  position : Position
  bound : Nat

/-- Entries together with a proposed index for each key. -/
structure Table where
  entries : Array Entry
  slot : PositionKey → Option Nat

namespace Table

/-- Follow the index and accept the entry only if its key matches. -/
def find? (t : Table) (p : Position) : Option Nat :=
  match t.slot (positionKey p) with
  | none => none
  | some i =>
    match t.entries[i]? with
    | none => none
    | some e => if sameKey (positionKey e.position) (positionKey p) then some e.bound else none

theorem find?_congr (t : Table) {p q : Position} (eq : positionKey p = positionKey q) :
    t.find? p = t.find? q := by
  unfold find?
  rw [eq]

theorem find?_mem {t : Table} {p : Position} {n : Nat} (h : t.find? p = some n) :
    ∃ e ∈ t.entries, positionKey e.position = positionKey p ∧ e.bound = n := by
  unfold find? at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i e he
      split at h
      · rename_i eq
        exact ⟨e, Array.mem_of_getElem? he, sameKey_iff.mp eq, Option.some.inj h⟩
      · contradiction

/-- Read the table as lower bounds. A missing key claims nothing. -/
def lower (t : Table) : Lower := fun p => (t.find? p).getD 0

/-- Read the table as upper bounds. A missing key claims nothing. -/
def upper (t : Table) : Upper := fun p => (t.find? p).getD 150

theorem lower_respects (t : Table) : Respects t.lower :=
  fun _ _ eq => by simp only [lower, t.find?_congr eq]

theorem upper_respects (t : Table) : Respects t.upper :=
  fun _ _ eq => by simp only [upper, t.find?_congr eq]

/-- The index finds this entry with its own bound. An index that returns
    nothing, or a second entry for the same key with another bound, would
    otherwise hide the entry from every check. -/
def shows (t : Table) (e : Entry) : Bool := t.find? e.position == some e.bound

theorem shows_iff {t : Table} {e : Entry} : t.shows e = true ↔ t.find? e.position = some e.bound := by
  simp [shows]

/-- Check every entry against the entries one move away, and that the
    index finds it. The list form lets the kernel evaluate the check. -/
def checkLower (b : Blocked) (c : Color) (t : Table) : Bool :=
  t.entries.toList.all fun e => t.shows e && decide (LowerOK b c t.lower e.position)

def checkUpper (b : Blocked) (c : Color) (t : Table) : Bool :=
  t.entries.toList.all fun e => t.shows e && decide (UpperOK b c t.upper e.position)

private theorem covered {t : Table} {p : Position} (h : (t.find? p).isSome) :
    ∃ q ∈ t.entries.toList.map (·.position), positionKey q = positionKey p := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨e, he, eq, _⟩ := find?_mem hn
  exact ⟨e.position, List.mem_map.mpr ⟨e, Array.mem_toList_iff.mpr he, rfl⟩, eq⟩

variable {b : Blocked} {c : Color} {t : Table}

/-- An accepted table satisfies the local condition at every position. -/
theorem lower_ok (h : t.checkLower b c = true) (p : Position) : LowerOK b c t.lower p := by
  refine lowerOK_of_cover t.lower_respects (t.entries.toList.map (·.position)) ?_ ?_ p
  · intro p pos
    apply covered
    cases hf : t.find? p with
    | none => simp [lower, hf] at pos
    | some n => rfl
  · intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact of_decide_eq_true
      ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h e he)).2

theorem upper_ok (h : t.checkUpper b c = true) (p : Position) : UpperOK b c t.upper p := by
  refine upperOK_of_cover t.upper_respects (t.entries.toList.map (·.position)) ?_ ?_ p
  · intro p small
    apply covered
    cases hf : t.find? p with
    | none => simp [upper, hf] at small
    | some n => rfl
  · intro q hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    exact of_decide_eq_true
      ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h e he)).2

/-- An accepted table reads every stored entry back with its own bound. -/
theorem lower_entry (h : t.checkLower b c = true) {e : Entry} (he : e ∈ t.entries) :
    t.lower e.position = e.bound := by
  have found := shows_iff.mp
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h e (Array.mem_toList_iff.mpr he))).1
  simp [lower, found]

theorem upper_entry (h : t.checkUpper b c = true) {e : Entry} (he : e ∈ t.entries) :
    t.upper e.position = e.bound := by
  have found := shows_iff.mp
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp h e (Array.mem_toList_iff.mpr he))).1
  simp [upper, found]

/-- An accepted table gives the search result below each stored bound. -/
theorem lower_wins (h : t.checkLower b c = true) {p : Position} {k : Nat}
    (lt : k < t.lower p) : wins b c p k = true :=
  lower_sound b c (lower_ok h) lt

theorem upper_fails (h : t.checkUpper b c = true) {p : Position} {k : Nat}
    (le : t.upper p ≤ k) (nm : ¬ Mate c p) : wins b c p k = false :=
  upper_sound b c (upper_ok h) le nm

/-- Every entry of an accepted table is proved, not only the entries
    that some lookup happens to reach. -/
theorem entry_wins (h : t.checkLower b c = true) {e : Entry} (he : e ∈ t.entries) {k : Nat}
    (lt : k < e.bound) : wins b c e.position k = true :=
  lower_wins h (by rw [lower_entry h he]; exact lt)

theorem entry_fails (h : t.checkUpper b c = true) {e : Entry} (he : e ∈ t.entries) {k : Nat}
    (le : e.bound ≤ k) (nm : ¬ Mate c e.position) : wins b c e.position k = false :=
  upper_fails h (by rw [upper_entry h he]; exact le) nm

/-- A playable win from any history in which the other stored keys have
    each occurred at most once. -/
theorem attack_wins (h : t.checkLower b c = true) {s : GameState}
    (clock : s.halfMoveClock < t.lower s.position) (reps : repetitionCount s < 5)
    (now : s.position.sideToMove = c ∨ repetitionCount s < 3)
    (seen : ∀ e ∈ t.entries, positionKey e.position ≠ positionKey s.position →
      s.history.count (positionKey e.position) < 2) :
    ForcesWin c (attack b c t.lower) s := by
  refine Bounds.attack_wins (lower_ok h) t.lower_respects clock reps now ?_
  intro q pos _ ne
  cases hf : t.find? q with
  | none => simp [lower, hf] at pos
  | some n =>
    obtain ⟨e, he, eq, _⟩ := find?_mem hf
    rw [← eq] at ne ⊢
    exact seen e he ne

/-- A playable defense. With the empty set it holds for every history. -/
theorem defend_safe (h : t.checkUpper b c = true) {s : GameState}
    (inc : ∀ x, b x = true → 2 ≤ s.history.count x)
    (le : t.upper s.position ≤ s.halfMoveClock) (nm : ¬ Mate c s.position) :
    ForcesAtLeastDraw c.opponent (defend b c t.upper (claimLimit s)) s :=
  Bounds.defend_safe (upper_ok h) inc le nm

/-- A small table that finds entries by scanning. Use it for examples that
    the kernel evaluates. -/
def ofList (entries : List Entry) : Table where
  entries := entries.toArray
  slot := fun key => entries.findIdx? fun e => sameKey (positionKey e.position) key

end Table

end SolveChess.Bounds
