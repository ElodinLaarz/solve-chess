import SolveChess.Contact.Tracks
import SolveChess.Contact.Fallback
import SolveChess.Contact.MateTwo

/-! # Losses that survive every further repair of a losing exit -/

namespace SolveChess.Contact.Counter

open Square

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

private theorem split_line {s : GameState} {xs ys : List Move} (line : LegalLine s (xs ++ ys)) :
    LegalLine s xs ∧ LegalLine (xs.foldl stepState s) ys := by
  induction xs generalizing s with
  | nil => exact ⟨trivial, line⟩
  | cons m ms ih =>
    obtain ⟨rest, last⟩ := ih line.2
    exact ⟨⟨line.1, rest⟩, last⟩

theorem route : LegalLine initialState beforeSwitch ∧ LegalLine decision [detour, removal] :=
  split_line (xs := beforeSwitch) (ys := [detour, removal]) black_corner_line

theorem detour_active : Active .white target.position :=
  ready_after (ds := [⟨b3, c1, none⟩]) (by decide +kernel) (by decide +kernel)

theorem first_inside : fallback .white decision.position = some detour := by
  have first : (fastLegalMoves decision.position).head? = some detour := by decide +kernel
  have keep : active .white (applyMove decision.position detour) = true :=
    active_iff.mpr detour_active
  unfold fallback
  cases eq : fastLegalMoves decision.position with
  | nil => simp [eq] at first
  | cons m rest =>
    rw [eq] at first
    have same : m = detour := Option.some.inj first
    subst m
    simp [keep]

theorem target_inside {g : Hint} (edits : Revision .white (counter .white) g) :
    Inside .white (parry .white g) target := by
  have before : Inside .white (counter .white) decision := track_inside .start route.1 black_track
  have take : isCapture decision.position (prefer .white (counter .white) decision.position)
      = true := by as_aux_lemma => decide +kernel
  have noneLeft : escapes .white decision.position = [] := by as_aux_lemma => decide +kernel
  have pick := edits.forced before.active (by decide +kernel) take first_inside noneLeft
  have now : ¬ CanClaimDrawNow decision := by decide +kernel
  have later : ¬ CanClaimDrawAfter decision detour := by decide +kernel
  have chosen : Follows .white (parry .white g) decision detour :=
    ⟨route.2.1.1, route.2.1.2, fun _ => by simp [act, now, pick, later]⟩
  exact .next ((edits.inside before).repair (mateNext_sound .white)) chosen detour_active

def strike : Move := ⟨g6, f7, none⟩

theorem target_reachable : ReachableState target := (target_inside .base).reachable

theorem replies_count : (fastLegalMoves blackCorner.position).length = 16 := by decide +kernel

theorem all_mated : finishes .white blackCorner.position strike = true := by decide +kernel

theorem target_win : ForcesWin .white (pair .white target.history.length removal strike) target :=
  capture_pair target_reachable route.2.2.1.1 (by decide +kernel) route.2.2.1.2
    (by decide +kernel) ⟨⟨b3, c1, none⟩, by decide +kernel⟩ all_mated

def solution : SolutionFrom target := .whiteWins _ target_win

theorem value : HasValue target .whiteWins := solution.hasValue

theorem white_limit {g : Hint} (edits : Revision .black (counter .black) g)
    (tail : Strategy .white) : ¬ ForcesAtLeastDraw .white (play .black g tail) initialState :=
  white_trapped.loses white_inside_corner white_live (by decide +kernel) edits tail

theorem black_limit {g : Hint} (edits : Revision .white (counter .white) g)
    (tail : Strategy .black) : ¬ ForcesAtLeastDraw .black (play .white g tail) initialState := by
  intro safe
  have clear : Clear .white g := exact_criterion.mpr ⟨tail, safe⟩
  obtain ⟨_, ok⟩ := exact_criterion.mp (clear.repair (mateNext_sound .white))
  have defense := (target_inside edits).retains ok
  obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees target_win defense
  rcases b with b | b <;> cases w <;> contradiction

end SolveChess.Contact.Counter
