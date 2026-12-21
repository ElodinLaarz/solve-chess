import SolveChess.Contact.Ambush
import SolveChess.Contact.Tactics

/-! # Certifying a replacement on the actual line of play -/

namespace SolveChess.Contact

variable {s : GameState} {c : Color} {a d r : Move} {h : Hint}

/-- The same game up to this turn, a different legal choice, and
    no immediate mate after the new choice. -/
structure Parried (c : Color) (h : Hint) (s : GameState) (r : Move) : Prop where
  before : Inside c (parry c h) s
  turn : s.position.sideToMove = c.opponent
  choice : Follows c (parry c h) s r
  capture : isCapture s.position r = true
  safe : ∀ a, IsLegalMove (applyMove s.position r) a →
    ¬ Frozen.Mate c (applyMove (applyMove s.position r) a)

def escapes (c : Color) (p : Position) : List Move :=
  (fastLegalMoves p).filter (takeIf (mateNext c) p)

theorem Ambush.replace (bad : Ambush c h s d a)
    (first : (escapes c s.position).head? = some r) : Parried c h s r := by
  rw [escapes, List.head?_filter] at first
  have leg := (mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some first)
  have good := List.find?_some first
  simp only [takeIf, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at good
  have danger : mateNext c (applyMove s.position d) = true :=
    mateNext_iff.mpr ⟨a, bad.strike, bad.mate⟩
  have cap : isCapture s.position d = true := by
    cases eq : isCapture s.position d with
    | true => rfl
    | false => exact (bad.exit.outside ((bad.before.advance bad.chosen).2 eq)).elim
  have proposal : parry c h s.position = r := by
    simp only [parry, repair, bad.chosen.played bad.turn, cap, danger, Bool.and_self,
      if_true, first]
  have pick := prefer_hint (c := c) proposal leg (.inl good.1)
  have now : ¬ CanClaimDrawNow s := by
    intro claim
    have old := bad.chosen.choice bad.turn
    simp [act, claim] at old
  obtain ⟨_, zero, once⟩ := after_capture bad.before.reachable leg good.1
  have later : ¬ CanClaimDrawAfter s r := by
    change ¬ (repetitionCount (stepState s r) ≥ 3 ∨ (stepState s r).halfMoveClock ≥ 100)
    omega
  exact ⟨bad.before.repair (mateNext_sound c), bad.turn,
    ⟨bad.chosen.live, leg, fun _ => by simp [act, now, pick, later]⟩,
    good.1, fun m legal mate => good.2 (mateNext_iff.mpr ⟨m, legal, mate⟩)⟩

theorem Parried.plays (ok : Parried c h s r) (tail : Strategy c.opponent) :
    play c (parry c h) tail s = .move r := by
  simp [play, ok.before.history, ok.choice.choice ok.turn]

end SolveChess.Contact
