import SolveChess.Reflect.QueenData
import SolveChess.Reflect.QueenSound

/-! # Solved counterattacks in the d-file defense -/

namespace SolveChess.Reflect.Split.Queen

open Horizon OpeningCertificate

theorem count : casesFound.length = 289 := by decide +kernel

variable {x : Case}

theorem solved (mem : x ∈ casesFound) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black (blackPlayer x) (endOf x.direct) x.plies) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white (whitePlayer x) (endOf x.split) x.plies) :=
  both (passed _ mem)

def directSolution (mem : x ∈ casesFound) : SolutionFrom (endOf x.direct) :=
  .blackWins _ (solved mem).1.2.1

def splitSolution (mem : x ∈ casesFound) : SolutionFrom (endOf x.split) :=
  .whiteWins _ (solved mem).2.2.1

private theorem avoid {c : Color} {g : Strategy c} {ms : List Move}
    (path : legalFast initialState ms = true) (fresh : unique (endOf ms) = true)
    (win : ForcesWin c g (endOf ms)) {f : Strategy c.opponent}
    (safe : ForcesAtLeastDraw c.opponent f initialState) :
    ¬ Permits c.opponent f initialState ms := by
  intro permit
  have yes := Frozen.test_iff.mpr (show ∃ g, ForcesWin c g (endOf ms) from ⟨_, win⟩)
  have onceOnly := once_of_unique fresh
  have alive := Frozen.not_dead ((once_test onceOnly c).symm.trans yes)
  have line := legal_to_live (fast_prefix path) onceOnly alive
  exact cannot_win (c := c) (restrict safe line permit) yes

theorem excluded (mem : x ∈ casesFound) :
    (∀ w, ForcesAtLeastDraw .white w initialState → ¬ Permits .white w initialState x.direct) ∧
    (∀ b, ForcesAtLeastDraw .black b initialState → ¬ Permits .black b initialState x.split) := by
  have ok := passed _ mem
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, one⟩, two⟩, _⟩, _⟩, _⟩, _⟩ := ok
  exact ⟨fun _ => avoid a one (solved mem).1.2.1, fun _ => avoid b two (solved mem).2.2.1⟩

end SolveChess.Reflect.Split.Queen
