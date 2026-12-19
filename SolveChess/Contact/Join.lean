import SolveChess.Contact.Exit
import SolveChess.Horizon.Join

/-! # Continuing the defense at a variable depth

On the first exit, switch permanently to the given continuation.
The complete history is kept. In particular a pawn move resetting
the clock cannot by itself trigger the change.
-/

namespace SolveChess.Contact

open Horizon Bounds Frozen

def play (c : Color) (hint : Hint) (tail : Strategy c.opponent) : Strategy c.opponent :=
  fun s => if s.history.all (accepts c) then act c hint s else tail s

variable {c : Color} {s : GameState} {hint : Hint} {tail : Strategy c.opponent}

theorem switched (off : s.history.all (accepts c) = false)
    (safe : ForcesAtLeastDraw c.opponent tail s) :
    ForcesAtLeastDraw c.opponent (play c hint tail) s := by
  induction safe with
  | terminal out ok => exact .terminal out ok
  | ownDrawNow live turn move claim ok =>
    exact .ownDrawNow live turn (by simp [play, off, move]) claim ok
  | ownDrawWithMove live turn move legal claim ok =>
    exact .ownDrawWithMove live turn (by simp [play, off, move]) legal claim ok
  | ownMove live turn move legal _ ih =>
    exact .ownMove live turn (by simp [play, off, move]) legal (ih (by simp [stepState, off]))
  | oppTurn live turn now after _ ih =>
    exact .oppTurn live turn now after (fun a legal =>
      ih a legal (by simp [stepState, off]))

private theorem ended {d : Strategy c.opponent} (safe : ¬ Mate c s.position)
    (endGame : ∃ o, AutomaticOutcome s o) : ForcesAtLeastDraw c.opponent d s := by
  obtain ⟨o, outcome⟩ := endGame
  refine .terminal outcome ?_
  cases outcome with
  | checkmate mate => exact .inl (congrArg winnerOf (opponent (fun eq => safe ⟨mate, eq⟩)))
  | _ => exact .inr rfl

/-- One non-losing continuation at all ongoing exits suffices. No
    bound on the number of quiet moves or captures is assumed. -/
theorem join {s : GameState} (covered : ∀ t, Exit c hint t → ForcesAtLeastDraw c.opponent tail t)
    (inside : Inside c hint s) : ForcesAtLeastDraw c.opponent (play c hint tail) s := by
  by_cases over : ∃ o, AutomaticOutcome s o
  · exact ended inside.active.safe over
  have next (m : Move) (legal : IsLegalMove s.position m)
      (choice : s.position.sideToMove = c.opponent → act c hint s = .move m) :
      ForcesAtLeastDraw c.opponent (play c hint tail) (stepState s m) := by
    have follow : Follows c hint s m := ⟨over, legal, choice⟩
    by_cases active : Active c (applyMove s.position m)
    · exact join covered (.next inside follow active)
    by_cases finish : ∃ o, AutomaticOutcome (stepState s m) o
    · exact ended (inside.advance follow).1 finish
    have exit : Exit c hint (stepState s m) := .leave inside follow active finish
    exact switched exit.latched (covered _ exit)
  by_cases turn : s.position.sideToMove = c.opponent
  · have legal := inside.active.preferred turn hint
    have here : play c hint tail s = act c hint s := by simp [play, inside.history]
    by_cases now : CanClaimDrawNow s
    · exact .ownDrawNow over turn (by rw [here]; simp [act, now]) now (.inr rfl)
    by_cases after : CanClaimDrawAfter s (prefer c hint s.position)
    · exact .ownDrawWithMove over turn (by rw [here]; simp [act, now, after])
        legal after (.inr rfl)
    have eq : act c hint s = .move (prefer c hint s.position) := by simp [act, now, after]
    exact .ownMove over turn (here.trans eq) legal (next _ legal (fun _ => eq))
  · exact .oppTurn over (opponent turn) (fun _ => .inr rfl) (fun _ _ _ => .inr rfl)
      (fun a leg => next a leg fun bad => (turn bad).elim)
termination_by stateMeasure s
decreasing_by exact stateMeasure_lt_of_ongoing over legal

def Covered (c : Color) (hint : Hint) (hi : Upper) : Prop :=
  ∀ t, Exit c hint t → hi t.position = 0

theorem fromBounds {hi : Upper} (ok : ∀ p, UpperOK noKeys c hi p)
    (covered : Covered c hint hi) :
    ForcesAtLeastDraw c.opponent (play c hint (resume c hi)) initialState := by
  apply join _ .start
  intro t exit
  have eq : resume c hi = Bounds.defend noKeys c hi (claimLimit t) := by
    funext u
    simp [resume, Bounds.defend, Request, noKeys]
  rw [eq]
  exact Bounds.defend_safe ok (fun _ bad => by contradiction)
    (by rw [covered t exit]; exact Nat.zero_le _) (fun mate => exit.ongoing.not_checkmate mate.1)

/-- Both obligations are on smaller boards, strictly after at least
    one capture. Finding the two covers is still required. -/
def finish (base : Forward.Defenses) {w b : Hint}
    (againstWhite : Covered .white w (base.bound .white))
    (againstBlack : Covered .black b (base.bound .black)) : WeakSolution :=
  .draw _ (fromBounds (base.valid .black) againstBlack)
    _ (fromBounds (base.valid .white) againstWhite)

end SolveChess.Contact
