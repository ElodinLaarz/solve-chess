import SolveChess.Solution
import SolveChess.BareKings

/-! # Finite certificates for non-losing strategies

A row describes one position up to repetition identity. A defender row stores
one move unless stalemated. Opponent rows cover every legal reply. A bare-kings
successor can be discharged immediately by the dead-position theorem.
-/

namespace SolveChess

/-- Closure under the defender's chosen move and every opponent move suffices
    for all clocks and histories. A dead successor needs no further moves.
    Only the proof needs to distinguish ongoing games from terminal ones. -/
theorem ForcesAtLeastDraw.of_invariant {c : Color}
    (inside : Position → Prop) (choose : Position → Move)
    (safeKing : ∀ p, inside p → p.sideToMove = c → ¬ IsCheckmate p)
    (own : ∀ p, inside p → p.sideToMove = c → HasLegalMove p →
      IsLegalMove p (choose p) ∧
        (inside (applyMove p (choose p)) ∨ IsDeadPosition (applyMove p (choose p))))
    (other : ∀ p, inside p → p.sideToMove ≠ c → ∀ m, IsLegalMove p m →
      inside (applyMove p m) ∨ IsDeadPosition (applyMove p m))
    (s : GameState) (hs : inside s.position) :
    ForcesAtLeastDraw c (fun t => .move (choose t.position)) s := by
  by_cases terminal : ∃ o, AutomaticOutcome s o
  · obtain ⟨o, ho⟩ := terminal
    refine .terminal ho ?_
    cases ho with
    | checkmate mate =>
      have h : s.position.sideToMove ≠ c := fun side => safeKing _ hs side mate
      have eq : s.position.sideToMove.opponent = c := by
        cases he : s.position.sideToMove <;> cases c <;> simp_all [Color.opponent]
      exact .inl (congrArg winnerOf eq)
    | _ => exact .inr rfl
  have live : Ongoing s := terminal
  have step (m : Move) (hm : IsLegalMove s.position m)
      (next : inside (applyMove s.position m) ∨ IsDeadPosition (applyMove s.position m)) :
      ForcesAtLeastDraw c (fun t => .move (choose t.position)) (stepState s m) := by
    rcases next with hi | hd
    · exact ForcesAtLeastDraw.of_invariant inside choose safeKing own other (stepState s m) hi
    · exact .terminal (.deadPosition hd) (.inr rfl)
  by_cases turn : s.position.sideToMove = c
  · obtain ⟨hm, next⟩ := own _ hs turn live.hasLegalMove
    exact .ownMove live turn rfl hm (step _ hm next)
  · have side : s.position.sideToMove = c.opponent := by
      cases he : s.position.sideToMove <;> cases c <;> simp_all [Color.opponent]
    exact .oppTurn live side (fun _ => .inr rfl) (fun _ _ _ => .inr rfl)
      (fun m hm => step m hm (other _ hs turn m hm))
termination_by stateMeasure s
decreasing_by exact stateMeasure_lt_of_ongoing live hm

namespace Defense

structure Entry where
  position : Position
  move : Option Move := none

abbrev Table := List Entry

/-- A certificate may be used at positions with ineffective flags.
    The board, turn and effective rights must match exactly. -/
def Covers (table : Table) (p : Position) : Prop :=
  ∃ e ∈ table, positionKey e.position = positionKey p

instance (t : Table) (p : Position) : Decidable (Covers t p) := by
  unfold Covers
  infer_instance

def Next (table : Table) (p : Position) : Prop :=
  Covers table p ∨ OnlyNonAdjacentKings p.board

instance (t : Table) (p : Position) : Decidable (Next t p) := by
  unfold Next
  infer_instance

/-- Check all opponent moves using the proved enumeration. -/
def AllReplies (t : Table) (p : Position) : Prop :=
  ∀ m, IsLegalMove p m → Next t (applyMove p m)

instance (t : Table) (p : Position) : Decidable (AllReplies t p) :=
  decidable_of_iff (∀ m ∈ legalMoves p, Next t (applyMove p m)) (by
    simp only [AllReplies, mem_legalMoves_iff])

/-- A missing defender move must be a stalemate. At an opponent position
    with no moves, both checkmate and stalemate satisfy the guarantee. -/
def ValidAt (c : Color) (t : Table) (p : Position) (move : Option Move) : Prop :=
  if p.sideToMove = c then
    match move with
    | none => IsStalemate p
    | some m => IsLegalMove p m ∧ Next t (applyMove p m)
  else move = none ∧ AllReplies t p

instance (c : Color) (t : Table) (p : Position) (move : Option Move) :
    Decidable (ValidAt c t p move) := by
  unfold ValidAt
  cases move <;> infer_instance

def Valid (c : Color) (t : Table) : Prop :=
  ∀ e ∈ t, ValidAt c t e.position e.move

instance (c : Color) (t : Table) : Decidable (Valid c t) := by
  unfold Valid
  infer_instance

/-- Verify the start and every row. No history or halfmove clock is needed. -/
def check (c : Color) (t : Table) (start : Position) : Bool :=
  decide (Covers t start ∧ Valid c t)

/-- Read the first matching row. All rows are checked, even when keys repeat. -/
def lookup (t : Table) (p : Position) : Option Move :=
  (t.find? (fun e => decide (positionKey e.position = positionKey p))).bind Entry.move

/-- The default only applies outside the strategy's ongoing turns. -/
def choose (t : Table) (p : Position) : Move :=
  (lookup t p).getD ⟨Square.a1, Square.a1, none⟩

def strategy (c : Color) (t : Table) : Strategy c :=
  fun s => .move (choose t s.position)

theorem ValidAt.transfer {c : Color} {t : Table} {p q : Position} {m : Option Move}
    (h : ValidAt c t p m) (eq : positionKey p = positionKey q) : ValidAt c t q m := by
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  have board : p.board = q.board := congrArg PositionKey.board eq
  cases m <;> simp only [ValidAt, AllReplies, IsStalemate, HasLegalMove, side, board,
    isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq] at h ⊢ <;> exact h

theorem Valid.at_lookup {c : Color} {t : Table} {p : Position}
    (valid : Valid c t) (hp : Covers t p) : ValidAt c t p (lookup t p) := by
  unfold lookup
  cases h : t.find? (fun e => decide (positionKey e.position = positionKey p)) with
  | none =>
    obtain ⟨e, he, eq⟩ := hp
    exact absurd (decide_eq_true eq) (List.find?_eq_none.mp h e he)
  | some e =>
    have eq := List.find?_some h
    exact (valid e (List.mem_of_find?_eq_some h)).transfer (of_decide_eq_true eq)

theorem Next.covered_or_dead {t : Table} {p : Position} (h : Next t p) :
    Covers t p ∨ IsDeadPosition p := h.imp_right OnlyNonAdjacentKings.dead

/-- Acceptance yields a playable defense at every clock and history.
    This proof is independent of the method used to generate the table. -/
theorem sound {c : Color} {t : Table} {s : GameState}
    (ok : check c t s.position = true) : ForcesAtLeastDraw c (strategy c t) s := by
  obtain ⟨start, valid⟩ := of_decide_eq_true ok
  apply ForcesAtLeastDraw.of_invariant (Covers t) (choose t) _ _ _ s start
  · intro p hp turn
    have h := valid.at_lookup hp
    rw [ValidAt.eq_def, if_pos turn] at h
    intro mate
    cases hm : lookup t p <;> rw [hm] at h
    · exact h.1 mate.1
    · exact mate.2 ⟨_, h.1⟩
  · intro p hp turn live
    have h := valid.at_lookup hp
    rw [ValidAt.eq_def, if_pos turn] at h
    unfold choose
    cases hm : lookup t p <;> rw [hm] at h
    · exact (h.2 live).elim
    · exact ⟨h.1, h.2.covered_or_dead⟩
  · intro p hp turn m hm
    have h := valid.at_lookup hp
    rw [ValidAt.eq_def, if_neg turn] at h
    exact (h.2 m hm).covered_or_dead

end Defense

end SolveChess
