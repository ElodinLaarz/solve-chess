import SolveChess.Reflect.Early

/-! # Any winning strategy must play three non-checks in its first four turns

The direct game starts with White to move. In the split game Black
attacks after White has spent one move advancing the e-pawn.
-/

namespace SolveChess.Reflect.Split.Develop.Early

open Horizon OpeningCertificate

variable {p : Position} {m : Move} {c : Color} {g : Strategy c}

private theorem checked (leg : IsLegalMove p m) : okMove p m = true := by
  simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, Fast.fastInCheck_iff]
  exact leg

private theorem quiet (ok : silent p = true) : sustain 1 0 p ≠ true := by
  intro yes
  obtain ⟨a, leg, low, _⟩ := sustain_next.mp yes
  have hit := List.all_eq_true.mp ok a (attacks_complete leg)
  simp [checked leg] at hit
  omega

/-- A normal move by White cannot create another black king. -/
private theorem clear (side : p.sideToMove = .white) (ep : p.enPassant = none)
    (loc : Shelter.Located .white p.board) (leg : IsLegalMove p m)
    (ordinary : ¬ IsCastleMove p m)
    (safe : ¬ IsAttacked (applyMove p m).board .white Square.e8) :
    cost (applyMove p m) = 1 := by
  obtain ⟨_, src⟩ := Shelter.source side leg
  have keep : Shelter.Located .white (applyMove p m).board := by
    rw [Shelter.ordinary side ep leg src ordinary]
    exact (loc.set _ (a := none) (by simp)).set _ (by simp)
  have no : ¬ InCheck (applyMove p m).board .black := by
    rintro ⟨s, king, hit⟩
    have eq : s = Square.e8 := keep s king
    exact safe (eq ▸ hit)
  unfold cost
  rw [show (applyMove p m).sideToMove = .black by simp [applyMove, side, Color.opponent]]
  simp [Fast.fastInCheck_iff, no]

private theorem stop (ok : interrupt p = true) : sustain 2 0 p ≠ true := by
  intro yes
  obtain ⟨m, leg, low, result⟩ := sustain_next.mp yes
  simp only [interrupt, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at ok
  obtain ⟨⟨⟨side, ep⟩, loc⟩, cases⟩ := ok
  simp at ep
  have placed : Shelter.Located .white p.board := by
    intro s king
    exact (loc s (Square.mem_all _)).resolve_right (fun bad => bad king)
  have hit := cases m (attacks_complete leg)
  simp only [checked leg, Bool.not_true, Bool.false_eq_true, or_false,
    Bool.not_eq_true', ← Bool.not_eq_true, decide_eq_true_eq, Fast.fastIsAttacked_iff,
    List.any_eq_true, Bool.and_eq_true] at hit
  rcases hit with ⟨simple, safe⟩ | ⟨d, _, valid, done⟩
  · rw [clear side ep placed leg simple safe] at low
    contradiction
  have can := Contact.legal_ok valid
  apply quiet done
  simpa using (result.resolve_left (fun mat => mat.2 ⟨d, can⟩)).2 d can

private theorem branch (leg : IsLegalMove initialPosition m) :
    sustain 3 1 (direct 4 m) ≠ true := by
  intro yes
  obtain ⟨a, valid, _, result⟩ := sustain_next.mp yes
  have pass := List.all_eq_true.mp all m ((mem_fastLegalMoves_iff _ _).mpr leg)
  have hit := List.all_eq_true.mp pass a (attacks_complete valid)
  simp only [checked valid, Bool.not_true, Bool.false_eq_true, Bool.or_eq_true,
    or_false, Bool.and_eq_true, beq_iff_eq] at hit
  obtain ⟨⟨one, ok⟩, done⟩ := hit
  have can := Contact.legal_ok ok
  have tail := (result.resolve_left (fun mat => mat.2 ⟨_, can⟩)).2 _ can
  rw [one] at tail
  exact stop done tail

def start : Color → GameState
  | .white => initialState
  | .black => stepState initialState (one 4)

private theorem firstCost (leg : IsLegalMove (start c).position m) :
    cost (applyMove (start c).position m) = 1 := by
  have pass : (fastLegalMoves (start c).position).all
      (fun a => cost (applyMove (start c).position a) == 1) = true := by
    cases c <;> decide +kernel
  exact eq_of_beq (List.all_eq_true.mp pass _ ((mem_fastLegalMoves_iff _ _).mpr leg))

theorem fails (c : Color) : sustain 4 2 (start c).position ≠ true := by
  intro yes
  obtain ⟨a, legal, _, result⟩ := sustain_next.mp yes
  rw [firstCost legal] at result
  cases c with
  | white =>
    have can := (after_first 4 legal).1
    exact branch legal ((result.resolve_left (fun mat => mat.2 ⟨_, can⟩)).2 _ can)
  | black =>
    obtain ⟨first, _, can, eq⟩ := after_single (f := 4) legal
    have hit : sustain 3 1 (delayed 4 a) = true :=
      (result.resolve_left (fun mat => mat.2 ⟨_, can⟩)).2 _ can
    exact branch first ((same eq).symm.trans (mirror hit))

/-- The line starts with the attacker's first turn. In the black case
    White has played one legal move before we count. -/
theorem three (win : ForcesWin c g initialState) :
    ∃ ms : List Move, LegalLine (start c) ms ∧ Permits c g (start c) ms ∧
      ms.length ≤ 8 ∧ 3 ≤ breaks (start c).position ms ∧
      let u := ms.foldl stepState (start c)
      u.position.sideToMove = c ∧ Ongoing u ∧ ForcesWin c g u := by
  have atStart : ForcesWin c g (start c) := by
    cases c with
    | white => exact win
    | black =>
      have legal := (first 4).1
      have live := liveWin win (fun mat => mat.1.2 ⟨_, legal⟩)
      exact restrict win (ms := [one 4]) ⟨⟨live, legal⟩, trivial⟩ ⟨(fun h => by cases h), trivial⟩
  obtain ⟨ms, path, kept, len, count, side, won⟩ :=
    exceed atStart (by cases c <;> rfl) (fails c)
  exact ⟨ms, path, kept, len, count, side, (Shelter.winningMove won side).1, won⟩

end SolveChess.Reflect.Split.Develop.Early
