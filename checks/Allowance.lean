import SolveChess.Reflect.Marked
import Win0
import Win1
import StrictAll

/-! Two different winning strategies from the very same pair of histories. -/

namespace SolveChess.Reflect.Split.Develop.Allowance.Example

open Finish Horizon

set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 36000

def direct := endOf ReuseWin0.plan0.direct.dropLast
def other := endOf ReuseWin0.plan0.split.dropLast

def Wins (c : Color) (s : GameState) (plies budget : Nat) : Prop :=
  ∃ g, ForcesBy c g s plies ∧ Within c g s budget

theorem reachable : ReachableState direct ∧ ReachableState other :=
  ⟨ReuseWin0.win.1.1, ReuseWin0.win.2.1⟩

theorem fast : Wins .black direct 15 3 ∧ Wins .white other 15 3 := by
  have h := both (plans := [ReuseWin0.plan0]) (vs := [90,94,96])
    (by simpa [ReuseWin0.plans, ReuseWin0.group0] using ReuseWin0.passed)
    (x := ReuseWin0.plan0) (by simp) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨_,ReuseWin0.win.1.2,h.1⟩, ⟨_,ReuseWin0.win.2.2,h.2⟩⟩

theorem slow : Wins .black direct 17 1 ∧ Wins .white other 17 1 := by
  have h := both (plans := [ReuseWin1.plan0]) (vs := [88])
    (by simpa [ReuseWin1.plans, ReuseWin1.group0] using ReuseWin1.passed)
    (x := ReuseWin1.plan0) (by simp) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨_,ReuseWin1.win.1.2,h.1⟩, ⟨_,ReuseWin1.win.2.2,h.2⟩⟩

private theorem key : positionKey (pos other.position) = positionKey direct.position := by
  exact Bounds.sameKey_iff.mp (by decide +kernel)

theorem lower {p : Position} {n b : Nat} (safe : Survive n b p) (eq : p = direct.position) :
    ¬ Wins .black direct (2*n) b ∧ ¬ Wins .white other (2*n) b := by
  subst p
  have same : Survive n b (pos other.position) := by
    cases n with
    | zero => trivial
    | succ n =>
      intro a leg costOK
      have old := (isLegalMove_iff_of_positionKey_eq key a).mp leg
      have moveEq := applyMove_eq_of_positionKey_eq key a
      unfold cost at costOK ⊢
      rw [moveEq] at costOK ⊢
      exact safe a old costOK
  have back := mirror same
  rw [pos_pos] at back
  constructor
  · rintro ⟨g,win,limit⟩
    exact excludes safe (by decide +kernel) win (Nat.le_refl _) limit
  · rintro ⟨g,win,limit⟩
    exact excludes back (by decide +kernel) win (Nat.le_refl _) limit

private theorem length_le {s : GameState} {ms : List Move} (line : LegalLine s ms) :
    ms.length ≤ stateMeasure s := by
  induction ms generalizing s with
  | nil => exact Nat.zero_le _
  | cons m ms ih =>
    exact Nat.le_trans (Nat.succ_le_succ (ih line.2))
      (stateMeasure_lt_of_ongoing line.1.1 line.1.2)

private theorem unlimited {s : GameState} {c : Color}
    (small : stateMeasure s < 20000) (no : ¬ Wins c s 20000 0) :
    ∀ g, ForcesWin c g s → ¬ Within c g s 0 := by
  intro g win h
  exact no ⟨g,⟨win,fun _ line _ _ => Nat.lt_of_le_of_lt (length_le line) small⟩,h⟩

/-- Every winning strategy has a line that spends at least one non-check,
    even with no mate deadline. -/
theorem need_one :
    (∀ g, ForcesWin .black g direct → ¬ Within .black g direct 0) ∧
    (∀ g, ForcesWin .white g other → ¬ Within .white g other 0) := by
  have h := lower StrictSafe rfl
  exact ⟨unlimited (by decide +kernel) h.1, unlimited (by decide +kernel) h.2⟩

/-- info: 'SolveChess.Reflect.Split.Develop.Allowance.Example.fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fast
/-- info: 'SolveChess.Reflect.Split.Develop.Allowance.Example.slow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms slow
/-- info: 'SolveChess.Reflect.Split.Develop.Allowance.Example.need_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms need_one

end SolveChess.Reflect.Split.Develop.Allowance.Example
