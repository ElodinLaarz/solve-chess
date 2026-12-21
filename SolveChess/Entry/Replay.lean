import SolveChess.Entry.Play

/-! # Certifying the first chance to capture on a concrete line -/

namespace SolveChess.Entry

open Contact OpeningCertificate Frozen Bounds

variable {c : Color} {h : Hint} {s : GameState} {ms : List Move} {d a : Move}

def follows (c : Color) (h : Hint) : GameState → List Move → Bool
  | _, [] => true
  | t, m :: rest =>
    (t.position.sideToMove != c.opponent ||
      (!available t.position && choose c h t.position == m)) &&
    follows c h (stepState t m) rest

theorem before_line (before : Before c h s) (line : LegalLine s ms)
    (checked : follows c h s ms = true) : Before c h (ms.foldl stepState s) := by
  induction ms generalizing s with
  | nil => exact before
  | cons m ms ih =>
    simp only [follows, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
      ← Bool.not_eq_true, available_iff, beq_iff_eq] at checked
    have next : Before c h (stepState s m) :=
      .step before line.1.1 line.1.2 fun turn => checked.1.resolve_left fun ne => ne turn
    exact ih next line.2 checked.2

/-- A capture is available but no choice can cover this game. -/
structure Failed (c : Color) (h : Hint) (s : GameState) (d a : Move) : Prop where
  offer : Offer c h s
  only : ∀ m, IsLegalMove s.position m → m = d
  win : ForcesWin c (fun _ => .move a) (stepState s d)

theorem failed (strategy : follows c h initialState ms = true)
    (path : prefixOK initialState ms = true)
    (onceOnly : once (ms.foldl stepState initialState) = true)
    (eq : s = ms.foldl stepState initialState)
    (side : s.position.sideToMove = c.opponent)
    (replies : fastLegalMoves s.position = [d])
    (take : isCapture s.position d = true)
    (now : ¬ CanClaimDrawNow s) (after : ¬ CanClaimDrawAfter s d)
    (leg : IsLegalMove (stepState s d).position a)
    (mate : Mate c (stepState (stepState s d) a).position) :
    Failed c h s d a := by
  subst s
  have uniq (m) : IsLegalMove (ms.foldl stepState initialState).position m ↔ m = d := by
    rw [← mem_fastLegalMoves_iff, replies, List.mem_singleton]
  have move := (uniq d).mpr rfl
  unfold CanClaimDrawAfter at after
  dsimp only at after
  have post := Ongoing.of_legalMove (s := stepState (ms.foldl stepState initialState) d)
    leg (fun dead => not_checkmate_of_deadPosition dead mate.1) (by omega) (by omega)
  have live : Ongoing (ms.foldl stepState initialState) := by
    unfold CanClaimDrawNow at now
    exact .of_legalMove move post.not_deadPosition (by omega) (by omega)
  have line := legal_to_live path onceOnly live.not_deadPosition
  refine ⟨⟨before_line .start line strategy, live, side, ⟨d, move, take⟩,
    now, fun m legal => ?_⟩, fun m => (uniq m).mp,
    .ownMove post (by simp [stepState, applyMove, side]) rfl leg (mate_end mate _)⟩
  rw [(uniq m).mp legal]
  exact after

theorem Failed.no_cover {hi : Upper} (bad : Failed c h s d a)
    (ok : ∀ p, UpperOK noKeys c hi p) : ¬ Covered c h hi := by
  intro cover
  obtain ⟨m, leg, test⟩ := cover _ bad.offer
  obtain rfl := bad.only m leg
  have defends := bad.offer.continueWith ok leg test
  cases c with
  | white =>
    obtain ⟨_, _, win, safe⟩ := guarantees_vs_guarantees bad.win defends
    rcases safe with safe | safe <;> cases win <;> contradiction
  | black =>
    obtain ⟨_, _, safe, win⟩ := guarantees_vs_guarantees defends bad.win
    rcases safe with safe | safe <;> cases win <;> contradiction

end SolveChess.Entry
