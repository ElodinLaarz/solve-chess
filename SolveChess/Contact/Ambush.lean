import SolveChess.Contact.Criterion

/-! # Certifying a policy failure at the first exit

A replay checks all prior decisions including draw claims. Only a
capture can take play outside the opening policy. At the last move
of the defense, the attacker must have a legal mate in one.
-/

namespace SolveChess.Contact

open Frozen OpeningCertificate

variable {s : GameState} {ms : List Move} {c : Color} {h : Hint} {a d : Move}

def stays (c : Color) (h : Hint) (s : GameState) (m : Move) : Bool :=
  (s.position.sideToMove != c.opponent || act c h s == .move m) &&
    (!isCapture s.position m || active c (applyMove s.position m))

def track (c : Color) (h : Hint) : GameState → List Move → Bool
  | _, [] => true
  | t, m :: rest => stays c h t m && track c h (stepState t m) rest

theorem track_step (head : stays c h s d = true)
    (tail : track c h (stepState s d) ms = true) : track c h s (d :: ms) = true :=
  (Bool.and_eq_true _ _).mpr ⟨head, tail⟩

theorem track_inside (inside : Inside c h s) (line : LegalLine s ms)
    (ok : track c h s ms = true) : Inside c h (ms.foldl stepState s) := by
  induction ms generalizing s with
  | nil => exact inside
  | cons m ms ih =>
    simp only [track, stays, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
      Bool.not_eq_true', active_iff] at ok
    have step : Follows c h s m :=
      ⟨line.1.1, line.1.2, fun turn => ok.1.1.resolve_left fun ne => ne turn⟩
    exact ih (.next inside step (ok.1.2.elim (inside.advance step).2 id)) line.2 ok.2

abbrev reached (ms : List Move) := ms.foldl stepState initialState

/-- The first exit is itself a won game, whatever continuation is used. -/
structure Ambush (c : Color) (h : Hint) (s : GameState) (d a : Move) : Prop where
  before : Inside c h s
  turn : s.position.sideToMove = c.opponent
  chosen : Follows c h s d
  exit : Exit c h (stepState s d)
  strike : IsLegalMove (stepState s d).position a
  mate : Mate c (stepState (stepState s d) a).position

theorem ambush (ok : track c h initialState ms = true)
    (path : prefixOK initialState ms = true) (unique : once (reached ms) = true)
    (side : (reached ms).position.sideToMove = c.opponent)
    (select : act c h (reached ms) = .move d)
    (leg : IsLegalMove (reached ms).position d)
    (strike : IsLegalMove (stepState (reached ms) d).position a)
    (mate : Mate c (stepState (stepState (reached ms) d) a).position)
    (below : repetitionCount (reached ms) < 5 ∧ (reached ms).halfMoveClock < 150)
    (after : repetitionCount (stepState (reached ms) d) < 5 ∧
      (stepState (reached ms) d).halfMoveClock < 150) :
    Ambush c h (reached ms) d a := by
  have live : Ongoing (stepState (reached ms) d) :=
    .of_legalMove strike (fun dead => not_checkmate_of_deadPosition dead mate.1) after.1 after.2
  have openGame : Ongoing (reached ms) :=
    .of_legalMove leg live.not_deadPosition below.1 below.2
  have inside := track_inside .start (legal_to_live path unique openGame.not_deadPosition) ok
  have step : Follows c h (reached ms) d := ⟨openGame, leg, fun _ => select⟩
  refine ⟨inside, side, step, .leave inside step ?_ live, strike, mate⟩
  intro active
  rw [Active, if_pos (by simp [applyMove, side])] at active
  exact (active a strike).1 mate

theorem Ambush.won (bad : Ambush c h s d a) :
    ForcesWin c (fun _ => .move a) (stepState s d) :=
  .ownMove bad.exit.ongoing (by simp [stepState, applyMove, bad.turn]) rfl bad.strike
    (mate_end bad.mate _)

theorem Ambush.no_tail (bad : Ambush c h s d a) (tail : Strategy c.opponent) :
    ¬ ForcesAtLeastDraw c.opponent (play c h tail) initialState := by
  intro safe
  have fails := bad.exit.retains safe
  have win := bad.won
  cases c with
  | white =>
    obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees win fails
    rcases b with b | b <;> cases w <;> contradiction
  | black =>
    obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees fails win
    rcases w with w | w <;> cases b <;> contradiction

end SolveChess.Contact
