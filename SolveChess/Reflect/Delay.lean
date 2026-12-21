import SolveChess.Reflect.Promotion
import SolveChess.Reflect.Intercept
import SolveChess.Reflect.Compel

/-! # A single move can delay an otherwise immediate promotion

If the defender plays the delaying move, the opponent has a fixed
answer. The same strategy must survive every choice of promotion
piece, either immediately or after that answer.
-/

namespace SolveChess.Reflect.Split.Promotion

open OpeningCertificate Horizon Develop.Intercept

/-- Use the faster legal move and mate checks, then transfer the
    resulting certificate to the ordinary promotion theorem. -/
def fast (delay : List Move) (c : Color) (t : Target) (ms : List Move)
    (paths : List (List Move)) : Bool :=
  let s := endOf ms
  let ds := fastLegalMoves s.position
  Queen.legalFast initialState ms && Develop.Reuse.unique s && s.position.sideToMove == c &&
    decide (s.halfMoveClock < 99) && decide (t.queen ≠ t.rook) && !ds.isEmpty &&
    ds.all fun d =>
      let p := applyMove s.position d
      delay.contains d ||
        ((paths.any fun line => !line.isEmpty && Develop.Compel.witness p line) &&
         decide (p.board t.pawn = some ⟨c.opponent,.pawn⟩) &&
         decide (p.board t.rook = some ⟨c,.rook⟩) &&
         (PromotionPiece.all.all fun k =>
           okMove p (t.take k) && decide (promoted c t (applyMove p (t.take k)) k)))

theorem fast_ok {delay : List Move} {c : Color} {t : Target} {ms : List Move}
    {paths : List (List Move)} (ok : fast delay c t ms paths = true) :
    checkExcept delay c t ms paths = true := by
  simp only [fast, checkExcept, offers, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, List.any_eq_true] at ok ⊢
  obtain ⟨⟨⟨⟨⟨⟨pre,one⟩,turn⟩,early⟩,diff⟩,has⟩,all⟩ := ok
  refine ⟨⟨⟨⟨⟨⟨Queen.fast_prefix pre,Develop.Reuse.once_of_unique one⟩,turn⟩,early⟩,diff⟩,has⟩,?_⟩
  intro d mem
  obtain h | ⟨⟨⟨⟨line,used,ne,mate⟩,pawn⟩,rook⟩,takes⟩ := all d mem
  · exact .inl h
  refine .inr ⟨⟨⟨⟨line,used,ne,Develop.Compel.mate_path mate⟩,pawn⟩,rook⟩,?_⟩
  intro k hk
  exact ⟨decide_eq_true (Contact.legal_ok (takes k hk).1), (takes k hk).2⟩

/-- Split a universal check into bounded groups for the kernel. -/
theorem batch {ms : List Move} {test : Move → Bool}
    (first : (ms.take 10).all test = true) (rest : (ms.drop 10).all test = true) :
    ms.all test = true := by
  rw [← List.take_append_drop 10 ms, List.all_append, first, rest]
  rfl

scoped macro "checkPromotion" : tactic => `(tactic| (
  unfold fast
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · as_aux_lemma => decide +kernel
  iterate 2
    apply batch
    · as_aux_lemma => decide +kernel
  as_aux_lemma => decide +kernel))

def delays (p : Position) (d : Move) : Bool :=
  (fastLegalMoves p).filter (fun m => Develop.Intercept.stops (applyMove p m)) == [d]

theorem delays_iff {p : Position} {d : Move} (ok : delays p d = true) (m : Move) :
    (IsLegalMove p m ∧ NoPromotion (applyMove p m)) ↔ m = d := by
  have h := List.mem_filter (p := fun a => Develop.Intercept.stops (applyMove p a))
    (as := fastLegalMoves p) (x := m)
  unfold delays at ok
  rw [beq_iff_eq.mp ok, List.mem_singleton, mem_fastLegalMoves_iff, stops_iff] at h
  exact h.symm

def Delayed (c : Color) (t : Target) (ms : List Move) (d a : Move) : Prop :=
  let s := endOf ms
  LegalLine initialState ms ∧ ReachableState s ∧ Ongoing s ∧ t.queen ≠ t.rook ∧
  (∀ m, (IsLegalMove s.position m ∧ NoPromotion (applyMove s.position m)) ↔ m = d) ∧
  LegalLine s [d,a] ∧
  ∀ (f : Strategy c) (P : Outcome → Prop), Guarantees c f P s →
    Continuations t s f P ∨
    (f s = .move d ∧ Permits c f s [d,a] ∧ Continuations t (stepState (stepState s d) a) f P)

theorem suffix {s : GameState} {ms tail : List Move}
    (line : LegalLine s (ms ++ tail)) : LegalLine (ms.foldl stepState s) tail := by
  induction ms generalizing s with
  | nil => exact line
  | cons m ms ih => exact ih line.2

theorem delayed {c : Color} {t : Target} {ms : List Move} {d a : Move}
    {paths next : List (List Move)}
    (ok : checkExcept [d] c t ms paths = true)
    (only : delays (endOf ms).position d = true)
    (after : check c t (ms ++ [d,a]) next = true) : Delayed c t ms d a := by
  have late := required after
  have tail : LegalLine (endOf ms) [d,a] := suffix late.1
  have wait : ∀ m, m ∈ [d] → Ongoing (stepState (endOf ms) m) := by
    rintro m h
    rw [List.mem_singleton.mp h]
    exact tail.2.1.1
  obtain ⟨line,reach,ongoing,diff,all⟩ := requiredExcept ok wait
  refine ⟨line,reach,ongoing,diff,delays_iff only,tail,?_⟩
  intro f P game
  obtain ⟨m,eq,pick⟩ | immediate := all f P game
  · rw [List.mem_singleton.mp eq] at pick
    have side : (endOf ms).position.sideToMove = c := by
      simp only [checkExcept, Bool.and_eq_true, beq_iff_eq] at ok
      exact ok.1.1.1.1.2
    have permit : Permits c f (endOf ms) [d,a] := by
      refine ⟨fun _ => pick, fun turn => ?_, trivial⟩
      change (endOf ms).position.sideToMove.opponent = c at turn
      exact (Color.self_ne_opponent c (side ▸ turn.symm)).elim
    refine .inr ⟨pick,permit,?_⟩
    have hold := restrict game tail permit
    have same : endOf (ms ++ [d,a]) = stepState (stepState (endOf ms) d) a := by
      simp [endOf]
    rw [← same]
    apply late.2.2.2.2
    rw [same]
    exact hold
  · exact .inl immediate

end SolveChess.Reflect.Split.Promotion
