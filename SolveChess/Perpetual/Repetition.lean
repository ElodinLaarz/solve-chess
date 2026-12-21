import SolveChess.Perpetual.Knights
import SolveChess.Perpetual.Search

/-! # Exact claim and automatic-ending times on the checking line -/

namespace SolveChess.Perpetual.Knights

open Bounds Horizon OpeningCertificate

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

private def follows : GameState → List Move → Bool
  | _, [] => true
  | s, m :: ms => (m == move s.position) && follows (stepState s m) ms

private theorem sound {s : GameState} {ms : List Move} (ok : follows s ms = true) (c : Color) :
    Permits c (play c move) s ms := by
  induction ms generalizing s with
  | nil => trivial
  | cons m ms ih =>
    simp only [follows, Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨(fun _ => congrArg Action.move ok.1.symm), ih ok.2⟩

def lap := [outMove, right, back, left]
def laps := lap ++ lap ++ lap ++ lap
def atPly (i : Nat) := (laps.take i).foldl stepState first
def last := laps.foldl stepState first

theorem played : LegalLine first laps ∧ ∀ c, Permits c (play c move) first laps := by
  have alive : ¬ IsDeadPosition last.position :=
    live_of_path (ms := [⟨Square.a2, Square.a3, none⟩, finish]) (by decide +kernel)
  exact ⟨legal_path (by decide +kernel) alive, sound (by decide +kernel)⟩

theorem last_reachable : ReachableState last := .replay reachable played.1

theorem claims :
    repetitionCount (atPly 4) = 2 ∧ ¬ CanClaimDrawAfter (atPly 3) left ∧
    ¬ CanClaimDrawNow (atPly 7) ∧ CanClaimDrawAfter (atPly 7) left ∧
    repetitionCount (atPly 8) = 3 ∧ CanClaimDrawNow (atPly 8) := by
  simp only [CanClaimDrawNow, CanClaimDrawAfter, copies_eq]
  decide +kernel

theorem five : repetitionCount last = 5 ∧ last.halfMoveClock = 16 := by
  rw [copies_eq]
  decide +kernel

theorem automatic : AutomaticOutcome last .draw := by
  refine .fivefoldRepetition (fun mate => mate.2 ⟨outMove, ?_⟩) (Nat.le_of_eq five.1.symm)
  decide +kernel

end SolveChess.Perpetual.Knights
