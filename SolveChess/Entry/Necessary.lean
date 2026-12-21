import SolveChess.Entry.History

/-! # A forced win has to survive losing a piece

Play until the first turn when the defender has a capture. Every
such capture must leave a live win with exactly fifteen attackers,
including their king. This applies to both colors from move one.
-/

namespace SolveChess.Entry

open Contact Horizon OpeningCertificate

variable {c : Color} {h : Hint} {s : GameState} {m : Move} {f : Strategy c}

theorem live_of_win (win : ForcesWin c f s) (safe : ¬ Frozen.Mate c s.position) :
    Ongoing s := by
  have h : Holds c (plan c) 0 s.position := safe
  obtain ⟨ms, len, _, _, _, going, _⟩ := h.continuation win
  rw [List.length_eq_zero_iff.mp len] at going
  exact going

theorem Reduced.fresh_win (reduced : Reduced c (stepState s m))
    (cap : isCapture s.position m = true) (win : ForcesWin c f (stepState s m)) :
    Frozen.wins Bounds.noKeys c (applyMove s.position m) 0 = true := by
  rw [← fresh_test, Frozen.test_iff]
  refine ⟨fun u => f (remember s.history u), ?_⟩
  apply reduced.same.translate (remember s.history) (fun _ => True)
    _ (by simp [remember, freshState, stepState, resetsHalfMoveClock, cap]) trivial win
  exact fun _ _ _ => ⟨trivial, rfl⟩

theorem Offer.fresh_win (offer : Offer c h s) (leg : IsLegalMove s.position m)
    (cap : isCapture s.position m = true) (win : ForcesWin c f (stepState s m)) :
    Frozen.wins Bounds.noKeys c (applyMove s.position m) 0 = true := by
  exact (offer.reduced leg cap).fresh_win cap win

structure Required (c : Color) (h : Hint) (f : Strategy c) (s : GameState) : Prop where
  offer : Offer c h s
  win : ForcesWin c f s
  all : ∀ d, IsLegalMove s.position d → isCapture s.position d = true →
    Reduced c (stepState s d) ∧ Ongoing (stepState s d) ∧ ForcesWin c f (stepState s d) ∧
    Frozen.wins Bounds.noKeys c (applyMove s.position d) 0 = true

def ReachesOffer (c : Color) (h : Hint) (f : Strategy c) (s : GameState) : Prop :=
  ∃ ms : List Move, LegalLine s ms ∧ Permits c f s ms ∧
    Permits c.opponent (policy c (choose c h)) s ms ∧ Required c h f (ms.foldl stepState s)

private theorem required (win : ForcesWin c f s) (before : Before c h s) : ReachesOffer c h f s := by
  induction win with
  | terminal over result =>
    exact (live_of_win (f := f) (.terminal over result) before.facts.watch.safe ⟨_, over⟩).elim
  | ownDrawNow _ _ _ _ result | ownDrawWithMove _ _ _ _ _ result =>
    exact (winnerOf_ne_draw c result.symm).elim
  | @ownMove s a going side pick leg _ ih =>
    have opp : s.position.sideToMove ≠ c.opponent := by simp [side]
    obtain ⟨ms, line, ours, theirs, final⟩ :=
      ih (.step before going leg (fun bad => (opp bad).elim))
    exact ⟨a :: ms, ⟨⟨going, leg⟩, line⟩, ⟨fun _ => pick, ours⟩,
      ⟨fun bad => (opp bad).elim, theirs⟩, final⟩
  | @oppTurn s going turn now after all ih =>
    by_cases take : HasCapture s.position
    · have offer : Offer c h s := ⟨before, going, turn, take,
        fun claim => winnerOf_ne_draw c (now claim).symm,
        fun d leg claim => winnerOf_ne_draw c (after d leg claim).symm⟩
      refine ⟨[], trivial, trivial, trivial, offer, .oppTurn going turn now after all, ?_⟩
      intro d leg cap
      have next := offer.reduced leg cap
      have won := all d leg
      have ongoing := live_of_win won (fun mate => Color.opponent_ne_self c
        (next.turn ▸ mate.2))
      exact ⟨next, ongoing, won, offer.fresh_win leg cap won⟩
    · have leg := (before.facts.watch.choose turn take h).1
      obtain ⟨ms, line, ours, theirs, final⟩ :=
        ih _ leg (.step before going leg (fun _ => ⟨take, rfl⟩))
      exact ⟨choose c h s.position :: ms, ⟨⟨going, leg⟩, line⟩,
        ⟨fun bad => (Color.opponent_ne_self c (turn.symm.trans bad)).elim, ours⟩,
        ⟨fun _ => rfl, theirs⟩, final⟩

theorem must_lose_piece (h : Hint) (win : ForcesWin c f initialState) : ReachesOffer c h f initialState :=
  required win .start

/-- One non-winning continuation per offer suffices to exclude a
    forced win. The chosen capture may differ between offers.
    The premise is impossible for either color and every hint. The attacks
    in Entry.Universal force an offer whose only capture allows mate. -/
theorem exclude (cover : ∀ s, Offer c h s → ∃ d, IsLegalMove s.position d ∧
    isCapture s.position d = true ∧ Frozen.wins Bounds.noKeys c (applyMove s.position d) 0 = false)
    (f : Strategy c) : ¬ ForcesWin c f initialState := by
  intro win
  obtain ⟨_, _, _, _, final⟩ := must_lose_piece h win
  obtain ⟨d, leg, cap, safe⟩ := cover _ final.offer
  exact Bool.false_ne_true (safe.symm.trans (final.all d leg cap).2.2.2)

end SolveChess.Entry
