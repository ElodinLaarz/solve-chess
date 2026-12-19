import SolveChess.Contact.Trap

/-! # Certifying a capture followed by a common mating move

After the capture all earlier keys have too many pieces. Neither
an immediate claim nor one with any reply can save the defender.
-/

namespace SolveChess.Contact

open Horizon Frozen

variable {s : GameState} {c : Color} {a k : Move}

def pair (c : Color) (n : Nat) (a k : Move) : Strategy c := fun u =>
  .move (if u.history.length = n then a else k)

def finishes (c : Color) (p : Position) (k : Move) : Bool :=
  (fastLegalMoves p).all fun d =>
    let q := applyMove p d
    okMove q k && !noMate c (applyMove q k)

theorem finishes_all {p : Position} (ok : finishes c p k = true) (d : Move)
    (leg : IsLegalMove p d) :
    IsLegalMove (applyMove p d) k ∧ Mate c (applyMove (applyMove p d) k) := by
  have hit := List.all_eq_true.mp ok d ((mem_fastLegalMoves_iff _ _).mpr leg)
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, noMate_iff,
    Classical.not_not] at hit
  exact ⟨legal_ok hit.1, hit.2⟩

theorem capture_pair (reach : ReachableState s) (live : Ongoing s)
    (turn : s.position.sideToMove = c) (legal : IsLegalMove s.position a)
    (cap : isCapture s.position a = true) (reply : HasLegalMove (applyMove s.position a))
    (ok : finishes c (applyMove s.position a) k = true) :
    ForcesWin c (pair c s.history.length a k) s := by
  let t := stepState s a
  have fresh := capture_same reach legal cap
  have now : ¬ CanClaimDrawNow t := by
    rw [fresh.now]
    simp [CanClaimDrawNow, freshState, repetitionCount]
  have later (d : Move) (leg : IsLegalMove t.position d) : ¬ CanClaimDrawAfter t d := by
    rw [fresh.after leg]
    let u := stepState (freshState t.position) d
    have count : repetitionCount u ≤ 2 := List.count_le_length
    have clock : u.halfMoveClock ≤ 1 := by
      simp [u, stepState, freshState]
      split <;> decide
    change ¬ (repetitionCount u ≥ 3 ∨ u.halfMoveClock ≥ 100)
    omega
  have continues (d : Move) (leg : IsLegalMove t.position d) : Ongoing (stepState t d) := by
    obtain ⟨strike, mate⟩ := finishes_all ok d leg
    have bounds := later d leg
    change ¬ (repetitionCount (stepState t d) ≥ 3 ∨ (stepState t d).halfMoveClock ≥ 100) at bounds
    exact .of_legalMove (m := k) strike (fun dead => not_checkmate_of_deadPosition dead mate.1)
      (by omega) (by omega)
  obtain ⟨d, leg⟩ := reply
  have openGame : Ongoing t := by
    unfold CanClaimDrawNow at now
    exact .of_legalMove leg (continues d leg).not_deadPosition (by omega) (by omega)
  refine .ownMove (m := a) live turn (by simp [pair]) legal
    (.oppTurn openGame (by simp [stepState, applyMove, turn]) (fun claim => (now claim).elim)
      (fun m valid claim => (later m valid claim).elim) ?_)
  intro m valid
  obtain ⟨strike, mate⟩ := finishes_all ok m valid
  exact .ownMove (m := k) (continues m valid) (by simp [stepState, applyMove, turn])
    (by simp [pair, stepState]; omega) strike (mate_end mate _)

end SolveChess.Contact
