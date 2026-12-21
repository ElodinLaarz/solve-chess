import SolveChess.Reflect.Paired

/-! # Promotion obligations on a fixed opening line

A defense can choose any legal move. Show that every choice allows a
particular promotion capture, with the original queen still in place.
Include live positions and rule out draw claims before the capture.
-/

namespace SolveChess.Reflect.Split.Promotion

open OpeningCertificate Horizon

structure Target where
  pawn : Square
  rook : Square
  queen : Square

def Target.take (t : Target) (k : PromotionPiece) : Move := ⟨t.pawn,t.rook,some k⟩

def promoted (c : Color) (t : Target) (p : Position) (k : PromotionPiece) : Prop :=
  p.board t.rook = some ⟨c.opponent,k.toPieceKind⟩ ∧
  p.board t.queen = some ⟨c.opponent,.queen⟩

instance (c : Color) (t : Target) (p : Position) (k : PromotionPiece) :
    Decidable (promoted c t p k) := by unfold promoted; infer_instance

def offers (c : Color) (t : Target) (paths : List (List Move)) (p : Position) : Bool :=
  (paths.any fun ms => !ms.isEmpty && matePath p ms) &&
  decide (p.board t.pawn = some ⟨c.opponent,.pawn⟩) &&
  decide (p.board t.rook = some ⟨c,.rook⟩) &&
  (PromotionPiece.all.all fun k =>
    decide (IsLegalMove p (t.take k)) && decide (promoted c t (applyMove p (t.take k)) k))

def checkExcept (delay : List Move) (c : Color) (t : Target) (ms : List Move) (paths : List (List Move)) : Bool :=
  let s := endOf ms
  let ds := fastLegalMoves s.position
  prefixOK initialState ms && once s && s.position.sideToMove == c &&
    decide (s.halfMoveClock < 99) && decide (t.queen ≠ t.rook) && !ds.isEmpty &&
    ds.all fun d => delay.contains d || offers c t paths (applyMove s.position d)

def check := checkExcept []

def Continuations {c : Color} (t : Target) (s : GameState) (f : Strategy c)
    (P : Outcome → Prop) : Prop :=
  ∃ d, f s = .move d ∧ IsLegalAction s (.move d) ∧
    (stepState s d).position.board t.pawn = some ⟨c.opponent,.pawn⟩ ∧
    (stepState s d).position.board t.rook = some ⟨c,.rook⟩ ∧
    ∀ k, let next := stepState (stepState s d) (t.take k)
         IsLegalAction (stepState s d) (.move (t.take k)) ∧
         ReachableState next ∧ promoted c t next.position k ∧ Guarantees c f P next

/-- Every legal strategy, even one depending on the complete history,
    must allow all four pieces on the very next opposing turn. The same
    strategy must still provide its original guarantee after each choice. -/
def Required (c : Color) (t : Target) (ms : List Move) : Prop :=
  LegalLine initialState ms ∧ ReachableState (endOf ms) ∧ Ongoing (endOf ms) ∧
  t.queen ≠ t.rook ∧ ∀ (f : Strategy c) (P : Outcome → Prop),
    Guarantees c f P (endOf ms) → Continuations t (endOf ms) f P

/-- An initial strategy can change its earlier choices. If it plays them
    as listed, it must keep its guarantee through every promotion. -/
theorem Required.fromOpening {c : Color} {t : Target} {ms : List Move}
    {f : Strategy c} {P : Outcome → Prop} (req : Required c t ms)
    (game : Guarantees c f P initialState) (plays : Permits c f initialState ms) :
    Continuations t (endOf ms) f P :=
  req.2.2.2.2 f P (restrict game req.1 plays)

private theorem alive {s : GameState} {paths : List (List Move)}
    (early : s.halfMoveClock < 150) (few : repetitionCount s < 5)
    (ok : (paths.any fun ms => !ms.isEmpty && matePath s.position ms) = true) : Ongoing s := by
  obtain ⟨ms, _, good⟩ := List.any_eq_true.mp ok
  cases ms with
  | nil => simp at good
  | cons m tail =>
    obtain ⟨leg, path⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp good).2
    exact Ongoing.of_legalMove (m := m) (of_decide_eq_true leg) (live_of_path path) few early

/-- Replies can be deferred when their continuations are checked separately. -/
theorem requiredExcept {delay : List Move} {c : Color} {t : Target} {ms : List Move}
    {paths : List (List Move)} (ok : checkExcept delay c t ms paths = true)
    (waits : ∀ d, d ∈ delay → Ongoing (stepState (endOf ms) d)) :
    LegalLine initialState ms ∧ ReachableState (endOf ms) ∧ Ongoing (endOf ms) ∧
    t.queen ≠ t.rook ∧ ∀ (f : Strategy c) (P : Outcome → Prop),
      Guarantees c f P (endOf ms) →
      (∃ d, d ∈ delay ∧ f (endOf ms) = .move d) ∨ Continuations t (endOf ms) f P := by
  let s := endOf ms
  simp only [checkExcept, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨line, onceOnly⟩, side⟩, early⟩, diff⟩, someMove⟩, all⟩ := ok
  have few : repetitionCount s < 2 := count_lt onceOnly _
  have nextFew (d : Move) : repetitionCount (stepState s d) < 3 := by
    have h : s.history.count (positionKey (applyMove s.position d)) < 2 := count_lt onceOnly _
    simp only [repetitionCount, stepState, List.count_cons_self]
    omega
  have time (d : Move) : (stepState s d).halfMoveClock < 100 := by
    change s.halfMoveClock < 99 at early
    simp only [stepState]
    split <;> omega
  have offered (d : Move) (leg : IsLegalMove s.position d) :=
    (Bool.or_eq_true _ _).mp (List.all_eq_true.mp all d ((mem_fastLegalMoves_iff _ _).mpr leg))
  have live (d : Move) (leg : IsLegalMove s.position d) : Ongoing (stepState s d) := by
    obtain h | h := offered d leg
    · exact waits d (List.contains_iff_mem.mp h)
    apply alive (paths := paths) (Nat.lt_trans (time _) (by decide))
      (Nat.lt_trans (nextFew _) (by decide))
    simp only [offers, Bool.and_eq_true] at h
    exact h.1.1.1
  have ongoing : Ongoing s := by
    have has : ∃ d, d ∈ fastLegalMoves s.position := by
      change (!(fastLegalMoves s.position).isEmpty) = true at someMove
      cases h : fastLegalMoves s.position with
      | nil => simp [h] at someMove
      | cons a _ => exact ⟨a,.head _⟩
    obtain ⟨d, mem⟩ := has
    have leg := (mem_fastLegalMoves_iff _ _).mp mem
    exact Ongoing.of_legalMove leg (live d leg).not_deadPosition
      (Nat.lt_trans few (by decide)) (Nat.lt_trans early (by decide))
  have legal := legal_to_live line onceOnly ongoing.not_deadPosition
  have reach : ReachableState s := .replay .initial legal
  refine ⟨legal, reach, ongoing, diff, ?_⟩
  intro f P game
  cases game with
  | terminal done => exact (ongoing ⟨_,done⟩).elim
  | oppTurn _ turn => exact (Color.self_ne_opponent _ (side.symm.trans turn)).elim
  | ownDrawNow _ _ _ claim =>
    exact (claim.elim (Nat.not_le_of_gt (Nat.lt_trans few (by decide)))
      (Nat.not_le_of_gt (Nat.lt_trans early (by decide)))).elim
  | ownDrawWithMove _ _ _ _ claim =>
    exact (claim.elim (Nat.not_le_of_gt (nextFew _)) (Nat.not_le_of_gt (time _))).elim
  | @ownMove _ d _ _ chose leg after =>
    obtain skip | a := offered d leg
    · exact .inl ⟨d, List.contains_iff_mem.mp skip, chose⟩
    right
    simp only [offers, Bool.and_eq_true, decide_eq_true_eq] at a
    refine ⟨d, chose, ⟨ongoing,leg⟩, a.1.1.2, a.1.2, ?_⟩
    intro k
    obtain ⟨can, board⟩ := (Bool.and_eq_true _ _).mp
      (List.all_eq_true.mp a.2 k (PromotionPiece.mem_all k))
    have possible : IsLegalMove (stepState s d).position (t.take k) := of_decide_eq_true can
    refine ⟨⟨live d leg,possible⟩, .step _ (.step _ reach ongoing leg) (live d leg) possible,
      of_decide_eq_true board, ?_⟩
    apply restrict (ms := [t.take k]) after ⟨⟨live d leg,possible⟩,trivial⟩
    refine ⟨fun turn => ?_, trivial⟩
    change (endOf ms).position.sideToMove.opponent = c at turn
    exact (Color.self_ne_opponent c (side ▸ turn.symm)).elim

theorem required {c : Color} {t : Target} {ms : List Move} {paths : List (List Move)}
    (ok : check c t ms paths = true) : Required c t ms := by
  obtain ⟨line,reach,live,diff,all⟩ := requiredExcept (delay := []) ok (by simp)
  refine ⟨line,reach,live,diff,fun f P g => ?_⟩
  exact (all f P g).resolve_left (by simp)

end SolveChess.Reflect.Split.Promotion
