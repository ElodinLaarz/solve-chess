import SolveChess.Examples
import SolveChess.Phase

/-! Checked claims from ROADMAP.md. None of these tests evaluates the opening. -/

namespace SolveChess.Roadmap

open Frozen

/-- Keep the empty blocked set from the opening through the first move. -/
def afterFirst (c : Color) (m : Move) : Prop :=
  wins (fun _ => false) c (applyMove initialPosition m) (tick initialPosition 0 m) = true

private theorem firstMove (c : Color) :
    (∃ f, ForcesWin c f initialState) ↔
    if Color.white = c then ∃ m, IsLegalMove initialPosition m ∧ afterFirst c m
    else ∀ m, IsLegalMove initialPosition m → afterFirst c m := by
  have moves : HasLegalMove initialPosition := ⟨_, Examples.e4_is_legal⟩
  have no : ¬ Mate c initialPosition := fun mate => mate.1.2 moves
  have pieces : ¬ OnlyNonAdjacentKings initialPosition.board := by decide
  have step (m : Move) : Good (fun _ => false) c initialPosition 0 m ↔ afterFirst c m := by
    have small : tick initialPosition 0 m < 100 := by unfold tick; split <;> decide
    simp only [Good, small, and_self, if_true, afterFirst]
  rw [← opening, wins_spec]
  simp only [no, false_or, show 0 < 150 by decide, show 0 < 100 by decide, or_true,
    moves, pieces, not_false_eq_true, true_and, step]
  rfl

theorem whiteWins : HasValue initialState .whiteWins ↔
    ∃ m, IsLegalMove initialPosition m ∧ afterFirst .white m := by
  rw [HasValue, firstMove, if_pos rfl]

theorem blackWins : HasValue initialState .blackWins ↔
    ∀ m, IsLegalMove initialPosition m → afterFirst .black m := by
  rw [HasValue, firstMove, if_neg (by decide)]

theorem draw : HasValue initialState .draw ↔
    (∃ m, IsLegalMove initialPosition m ∧ ¬ afterFirst .black m) ∧
    (∀ m, IsLegalMove initialPosition m → ¬ afterFirst .white m) := by
  constructor
  · intro h
    have nb : ¬ HasValue initialState .blackWins := fun b => by cases h.unique b
    have nw : ¬ HasValue initialState .whiteWins := fun w => by cases h.unique w
    rw [blackWins] at nb
    rw [whiteWins] at nw
    simpa only [Classical.not_forall, exists_prop, not_exists, not_and] using And.intro nb nw
  · rintro ⟨⟨m, hm, safe⟩, all⟩
    have val := correct initialState
    cases hval : value initialState <;> rw [hval] at val
    case draw => exact val
    case whiteWins =>
      obtain ⟨a, ha, win⟩ := whiteWins.mp val
      exact (all a ha win).elim
    case blackWins => exact (safe (blackWins.mp val m hm)).elim

/-- Depart below 100. The last move may itself reach clock 100.
    This overapproximates the paths inspected by the reduced opening test. -/
def Line : GameState → List Move → Prop
  | _, [] => True
  | s, m :: ms => s.halfMoveClock < 100 ∧ IsLegalMove s.position m ∧ Line (stepState s m) ms

def budget (s : GameState) : Nat :=
  boardPotential s.position.board * 100 + (100 - s.halfMoveClock)

theorem step_lt {s : GameState} {m : Move} (hc : s.halfMoveClock < 100)
    (hm : IsLegalMove s.position m) : budget (stepState s m) < budget s := by
  obtain ⟨weak, strict⟩ := Phase.potential hm
  by_cases reset : resetsHalfMoveClock s.position m = true <;>
    simp [budget, stepState, reset] at strict ⊢ <;> omega

theorem length_le {s : GameState} {ms : List Move} (h : Line s ms) : ms.length ≤ budget s := by
  induction ms generalizing s with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    obtain ⟨hc, hm, tail⟩ := h
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih tail) (step_lt hc hm))

theorem opening_budget : budget initialState = 12900 := by decide +kernel

theorem opening_bound {ms : List Move} (h : Line initialState ms) : ms.length ≤ 12900 :=
  opening_budget ▸ length_le h

end SolveChess.Roadmap
