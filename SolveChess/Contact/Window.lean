import SolveChess.Contact.Criterion
import SolveChess.Horizon

/-! # Keep one position key per ply since the last reset, plus the current key

Histories are newest first. The clock tells us exactly how many keys
to retain. A strategy may read arbitrary parts of its input, so when
translating a strategy we keep the same cutoff throughout its play.
-/

namespace SolveChess.Contact

open Horizon OpeningCertificate

variable {s t : GameState} {m : Move} {c : Color} {n : Nat} {f : Strategy c}

def window (s : GameState) : GameState :=
  { s with history := s.history.take (s.halfMoveClock + 1) }

theorem window_length (reach : ReachableState s) :
    (window s).history.length = s.halfMoveClock + 1 := by
  have enough : s.halfMoveClock + 1 ≤ s.history.length := by
    induction reach with
    | initial => exact Nat.le_refl _
    | step _ _ _ _ ih =>
      simp only [stepState, List.length_cons]
      split <;> omega
  exact (List.length_take).trans (Nat.min_eq_left enough)

theorem window_bound (reach : ReachableState s) (live : Ongoing s) :
    (window s).history.length ≤ 150 := by
  rw [window_length reach]
  exact live.halfMoveClock_lt

theorem window_same (reach : ReachableState s) : SameGame s (window s) := by
  induction reach with
  | initial =>
    refine ⟨rfl, rfl, ?_⟩
    simp [window, initialState]
  | @step s m old _ leg ih =>
    cases h : resetsHalfMoveClock s.position m with
    | true =>
      have eq : window (stepState s m) = freshState (applyMove s.position m) := by
        simp [stepState, window, freshState, h]
      rw [eq]
      exact reset_same old leg h
    | false =>
      have eq : window (stepState s m) = stepState (window s) m := by
        simp [stepState, window, h]
      rw [eq]
      exact ih.step leg

/-- Omit the oldest k keys, keeping all moves after the start of the query. -/
def omitOld (k : Nat) (s : GameState) : GameState :=
  { s with history := s.history.take (s.history.length - k) }

theorem omit_step (k : Nat) (u : GameState) (a : Move) (ok : k ≤ u.history.length) :
    k ≤ (stepState u a).history.length ∧
    omitOld k (stepState u a) = stepState (omitOld k u) a := by
  have le : k ≤ u.history.length + 1 := by omega
  simp [stepState, omitOld, le, show u.history.length + 1 - k = u.history.length - k + 1 by omega]

theorem window_guarantees (reach : ReachableState s) (c : Color) (P : Outcome → Prop) :
    (∃ f, Guarantees c f P s) ↔ ∃ g, Guarantees c g P (window s) := by
  have same := window_same reach
  constructor
  · rintro ⟨g, play⟩
    refine ⟨_, same.translate (remember (s.history.drop (s.halfMoveClock + 1))) (fun _ => True)
      (fun _ _ _ => ⟨trivial, rfl⟩) ?_ trivial play⟩
    simp [remember, window]
  · rintro ⟨g, play⟩
    let k := s.history.length - (s.halfMoveClock + 1)
    refine ⟨_, same.symm.translate (omitOld k) (fun u => k ≤ u.history.length)
      (omit_step k) ?_ (Nat.sub_le _ _) play⟩
    unfold omitOld window
    by_cases h : s.halfMoveClock + 1 ≤ s.history.length
    · rw [show s.history.length - k = s.halfMoveClock + 1 from by unfold k; omega]
    · rw [show k = 0 from by unfold k; omega, Nat.sub_zero, List.take_length,
        List.take_of_length_le (by omega)]

theorem window_test (reach : ReachableState s) (c : Color) :
    Frozen.test s c = Frozen.test (window s) c := by
  apply Bool.eq_iff_iff.mpr
  rw [Frozen.test_iff, Frozen.test_iff]
  exact window_guarantees reach c _

theorem reset_test (reach : ReachableState s) (live : Ongoing s)
    (leg : IsLegalMove s.position m) (reset : resetsHalfMoveClock s.position m = true) (c : Color) :
    Frozen.test (stepState s m) c = Frozen.wins Bounds.noKeys c (applyMove s.position m) 0 := by
  rw [window_test (.step m reach live leg), ← fresh_test]
  simp [window, freshState, stepState, reset]

theorem SameGame.trans (h : SameGame s t) {u : GameState} (g : SameGame t u) :
    SameGame s u :=
  ⟨h.pos.trans g.pos, h.clock.trans g.clock, fun k le =>
    (h.copies k le).trans (g.copies k (h.pos ▸ le))⟩

/-- A position-only player needs no translation. Its legal lines and
    their deadlines agree even if the old history is different. -/
theorem SameGame.deadline (h : SameGame s t)
    (positional : ∀ u v, u.position = v.position → f u = f v)
    (win : ForcesBy c f s n) : ForcesBy c f t n := by
  let swap := fun u => remember s.history (omitOld t.history.length u)
  have step (u : GameState) (a : Move) (ok : t.history.length ≤ u.history.length) :
      t.history.length ≤ (stepState u a).history.length ∧
      swap (stepState u a) = stepState (swap u) a := by
    obtain ⟨le, comm⟩ := omit_step _ u a ok
    exact ⟨le, by unfold swap; rw [comm]; rfl⟩
  have eq : swap t = s := by simp [swap, remember, omitOld, ← h.pos, ← h.clock]
  have copy := h.translate swap (fun u => t.history.length ≤ u.history.length) step eq
    (Nat.le_refl _) win.1
  have same : (fun u => f (swap u)) = f := funext fun u => positional _ _ rfl
  rw [same] at copy
  refine ⟨copy, ?_⟩
  have follow (ms : List Move) (u v : GameState) (rel : SameGame u v)
      (leg : LegalLine v ms) (ok : Permits c f v ms) (live : Ongoing (ms.foldl stepState v)) :
      LegalLine u ms ∧ Permits c f u ms ∧ Ongoing (ms.foldl stepState u) := by
    induction ms generalizing u v with
    | nil => exact ⟨trivial, trivial, rel.symm.live live⟩
    | cons a rest ih =>
      obtain ⟨⟨going, move⟩, path⟩ := leg
      have legal : IsLegalMove u.position a := rel.pos.symm ▸ move
      obtain ⟨line, permit, finish⟩ := ih _ _ (rel.step legal) path ok.2 live
      refine ⟨⟨⟨rel.symm.live going, legal⟩, line⟩, ⟨?_, permit⟩, finish⟩
      exact fun turn => (positional _ _ rel.pos).trans (ok.1 (rel.pos ▸ turn))
  intro moves path ok live
  obtain ⟨legal, permit, ongoing⟩ := follow moves s t h path ok live
  exact win.2 _ legal permit ongoing

end SolveChess.Contact
