import SolveChess.Contact.Criterion
import SolveChess.Contact.Overload

/-! # Why the extra defensive choices matter

No strategy that insists on a capture or a complete restoration
until the first capture can be saved by the continuation. This
holds for arbitrary continuations using the entire game history.
-/

namespace SolveChess.Contact

open OpeningCertificate

variable {c : Color} {hint : Hint} {tail : Strategy c.opponent}
  {s : GameState} {ms : List Move}

theorem count_line (line : LegalLine s ms) :
    count (ms.foldl stepState s).position.board ≤ count s.position.board := by
  induction ms generalizing s with
  | nil => exact Nat.le_refl _
  | cons a ms ih =>
    exact Nat.le_trans (ih line.2) (below (p := s.position) (m := a) line.1.2)

/-- With all pieces present, the continuation cannot yet have been
    called, regardless of the pawn moves played so far. -/
theorem Inside.full (inside : Inside c hint s) (line : LegalLine s ms)
    (own : Permits c.opponent (play c hint tail) s ms)
    (same : count (ms.foldl stepState s).position.board = count s.position.board) :
    Inside c hint (ms.foldl stepState s) := by
  induction ms generalizing s with
  | nil => exact inside
  | cons a ms ih =>
    obtain ⟨⟨live, leg⟩, rest⟩ := line
    have step : Follows c hint s a :=
      ⟨live, leg, fun side => by simpa [play, inside.history] using own.1 side⟩
    have eq : count (ms.foldl stepState (stepState s a)).position.board =
        count (stepState s a).position.board :=
      Nat.le_antisymm (count_line rest) (by
        rw [← List.foldl_cons, same]
        exact Contact.below step.legal)
    have preserved : count (applyMove s.position a).board = count s.position.board :=
      eq.symm.trans same
    have quiet : isCapture s.position a = false := by
      have n := count_move step.legal
      rw [preserved] at n
      cases cap : isCapture s.position a <;> simp [cap] at n ⊢
    exact ih (.next inside step ((inside.advance step).2 quiet)) rest own.2 eq

/-- A successful preference must itself supply a quiet departure
    from the guard on one of the turns in the short script. -/
theorem must_depart (safe : ForcesAtLeastDraw c.opponent (play c hint tail) initialState) :
    ∃ ms : List Move, ms.length < (overload c).length ∧ LegalLine initialState ms ∧
      Permits c.opponent (play c hint tail) initialState ms ∧
      let t := ms.foldl stepState initialState
      Inside c hint t ∧ Ongoing t ∧ t.position.sideToMove = c.opponent ∧
      count t.position.board = 32 ∧ CanReply c t.position ∧
      let d := hint t.position
      play c hint tail t = .move d ∧ IsLegalMove t.position d ∧
      isCapture t.position d = false ∧ ¬ Guarded c (applyMove t.position d) ∧
      Active c (applyMove t.position d) := by
  have ok : test c (rigid c) (overload c) initialState = true := by
    cases c
    · exact overload_white
    · exact overload_black
  obtain ⟨ms, len, line, permits, live, side, _, m, chosen, leg, bad⟩ := (must_break ok safe).find
  obtain ⟨full, quiet, out⟩ := violates bad
  have inside := Inside.start.full line permits (full.trans openingCount.symm)
  let t := ms.foldl stepState initialState
  have can : CanReply c t.position := by
    have on : Active c t.position := inside.active
    rwa [Active, if_neg (by simp [side, t])] at on
  have step : Follows c hint t m :=
    ⟨live, leg, fun _ => by simpa [play, inside.history] using chosen⟩
  have eq : hint t.position = m := by
    have sel := step.played side
    unfold prefer at sel
    dsimp only at sel
    split at sel
    · exact sel
    have goodMove := (can.pick_spec hint).2
    rw [sel, good_iff, quiet] at goodMove
    exact (out (goodMove.resolve_left (by decide))).elim
  refine ⟨ms, len, line, permits, inside, live, side, full, can, ?_⟩
  dsimp only
  rw [eq]
  exact ⟨chosen, leg, quiet, out, (inside.advance step).2 quiet⟩

/-- Even an unrestricted strategy after the first capture cannot
    rescue any choice of moves confined to the rigid rule. -/
theorem no_rigid_tail (c : Color) (hint : Hint) (tail : Strategy c.opponent) :
    ¬ ForcesAtLeastDraw c.opponent (play c (pick c hint) tail) initialState := by
  intro safe
  obtain ⟨_, _, _, _, _, _, _, _, can, _, _, quiet, out, _⟩ := must_depart safe
  have ok := (can.pick_spec hint).2
  rw [good_iff, quiet] at ok
  exact out (ok.resolve_left (by decide))

/-- Every rigid preference leads to at least one live position
    where the attacker has a forced win with a fresh history. -/
theorem losing_exit (c : Color) (hint : Hint) :
    ∃ t, Exit c (pick c hint) t ∧ Frozen.wins Bounds.noKeys c t.position 0 = true := by
  apply Classical.byContradiction
  intro none
  have ok : Clear c (pick c hint) := fun t exit =>
    Bool.eq_false_iff.mpr fun yes => none ⟨t, exit, yes⟩
  obtain ⟨tail, safe⟩ := exact_criterion.mp ok
  exact no_rigid_tail c hint tail safe

end SolveChess.Contact
