import SolveChess.Fifth.Block
import SolveChess.Fifth.Join
import SolveChess.Horizon.Sequence
import SolveChess.Contact.MateTwo

/-! # Only the pawn block avoids forced mate by turn six -/

namespace SolveChess.Fifth.Diagonal

open Square Horizon OpeningCertificate

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def checkMove (c : Color) : Move := if c = .white then ⟨h5, f5, none⟩ else ⟨h4, f4, none⟩
def retreat (c : Color) : Move := if c = .white then ⟨e6, d6, none⟩ else ⟨e3, d3, none⟩
def strike (c : Color) : Move := if c = .white then ⟨f5, d5, none⟩ else ⟨f4, d4, none⟩

def punish (c : Color) (m : Move) : Strategy c :=
  Contact.pair c (after c m).history.length (checkMove c) (strike c)

theorem walk_wins (c : Color) :
    ForcesBy c (punish c (walk c)) (after c (walk c)) 3 := by
  have ok : Horizon.sequence c (after c (walk c)) [checkMove c, retreat c, strike c] =
      true := by cases c <;> decide +kernel
  refine (forced_sequence ok ?_).1
  refine ⟨fun _ => by simp [punish, Contact.pair], ?_, fun _ => ?_, trivial⟩
  · cases c <;> intro wrong <;> cases wrong
  · simp [punish, Contact.pair, stepState]
    intro bad
    omega

theorem step_wins (c : Color) :
    ForcesBy c (punish c (step c)) (after c (step c)) 1 := by
  have ok : Horizon.sequence c (after c (step c)) [checkMove c] =
      true := by cases c <;> decide +kernel
  exact (forced_sequence ok ⟨fun _ => by simp [punish, Contact.pair], trivial⟩).1

def solution {c : Color} {s : GameState} {f : Strategy c} (h : ForcesWin c f s) :
    SolutionFrom s :=
  match c with
  | .white => .whiteWins f h
  | .black => .blackWins f h

def walkSolution (c : Color) : SolutionFrom (after c (walk c)) :=
  solution (walk_wins c).1

def stepSolution (c : Color) : SolutionFrom (after c (step c)) :=
  solution (step_wins c).1

theorem replies (c : Color) : fastLegalMoves (decision c).position =
    [walk c, step c, block c] := by cases c <;> decide +kernel

theorem live (c : Color) : Ongoing (decision c) := by
  have leg : IsLegalMove (decision c).position (step c) :=
    (mem_fastLegalMoves_iff _ _).mp (by simp [replies])
  apply Ongoing.of_legalMove leg
  · apply live_of_path (ms := [if c = .white then ⟨h5, f5, none⟩ else ⟨h4, f4, none⟩])
    cases c <;> decide +kernel
  all_goals cases c <;> decide +kernel

theorem path (c : Color) : LegalLine initialState (line c) :=
  legal_to_live (by cases c <;> decide +kernel) (by cases c <;> decide +kernel)
    (live c).not_deadPosition

theorem reachable (c : Color) {d : Move} (h : d ∈ [walk c, step c, block c]) :
    ReachableState (after c d) :=
  .step _ (.replay .initial (path c)) (live c)
    ((mem_fastLegalMoves_iff _ _).mp (by
      change d ∈ fastLegalMoves (decision c).position
      rwa [replies]))

private theorem no_claim (c : Color) (d : Move) (leg : IsLegalMove (decision c).position d) :
    ¬ CanClaimDrawAfter (decision c) d := by
  have choices := (mem_fastLegalMoves_iff _ _).mpr leg
  simp only [replies, List.mem_cons, List.not_mem_nil, or_false] at choices
  rcases choices with rfl | rfl | rfl <;> cases c <;> decide +kernel

private theorem lost {c : Color} {s : GameState} {g : Strategy c} {f : Strategy c.opponent}
    (h : ForcesWin c g s) (safe : ForcesAtLeastDraw c.opponent f s) : False := by
  cases c with
  | white =>
    obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees h safe
    rcases b with eq | eq <;> cases w.symm.trans eq
  | black =>
    obtain ⟨_, _, w, b⟩ := guarantees_vs_guarantees safe h
    rcases w with eq | eq <;> cases b.symm.trans eq

/-- Every non-losing strategy that reaches the check must block. -/
theorem must_block (c : Color) {f : Strategy c.opponent}
    (safe : ForcesAtLeastDraw c.opponent f initialState)
    (follows : Permits c.opponent f initialState (line c)) :
    f (decision c) = .move (block c) := by
  have here : ForcesAtLeastDraw c.opponent f (decision c) := restrict safe (path c) follows
  have turn : (decision c).position.sideToMove = c.opponent := by cases c <;> rfl
  cases here with
  | terminal h _ => exact (live c ⟨_, h⟩).elim
  | ownDrawNow _ _ _ claim _ =>
    exact ((show ¬ CanClaimDrawNow (decision c) by cases c <;> decide +kernel) claim).elim
  | ownDrawWithMove _ _ _ leg claim _ => exact (no_claim c _ leg claim).elim
  | ownMove _ _ act leg rest =>
    have choices := (mem_fastLegalMoves_iff _ _).mpr leg
    simp only [replies, List.mem_cons, List.not_mem_nil, or_false] at choices
    rcases choices with rfl | rfl | rfl
    · exact (lost (walk_wins c).1 rest).elim
    · exact (lost (step_wins c).1 rest).elim
    · exact act
  | oppTurn _ other _ _ _ => exact (Color.opponent_ne_self _ (other.symm.trans turn)).elim

theorem picked (c : Color) : chooseFourth c (decision c).position = block c := by
  cases c <;> decide +kernel

end SolveChess.Fifth.Diagonal
