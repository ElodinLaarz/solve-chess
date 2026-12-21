import Avoid

/-! On this pair, every winning strategy must break off its checks
    on some line, regardless of how much time it has to win. -/

namespace SolveChess.Reflect.Split.Develop.Allowance.Example

open Finish.ReuseWin1 Horizon

set_option maxHeartbeats 120000000
set_option maxRecDepth 36000

def direct := endOf plan0.direct.dropLast
def other := endOf plan0.split.dropLast

theorem forced :
    (ReachableState direct ∧ ∃ g, ForcesBy .black g direct 21) ∧
    (ReachableState other ∧ ∃ g, ForcesBy .white g other 21) ∧
    (∀ g, ForcesWin .black g direct → ¬ Within .black g direct 0) ∧
    (∀ g, ForcesWin .white g other → ¬ Within .white g other 0) := by
  refine ⟨⟨win.1.1, _, win.1.2⟩, ⟨win.2.1, _, win.2.2⟩, ?_⟩
  exact bothNecessary (s := direct) (t := other) (c := .black) passedLoop rfl
    (Bounds.sameKey_iff.mp (by decide +kernel)) (by decide +kernel) (by decide +kernel)

/-- info: 'SolveChess.Reflect.Split.Develop.Allowance.Example.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forced

end SolveChess.Reflect.Split.Develop.Allowance.Example
