import Allowance
import OnceAll

/-! A sharp deadline when the attacker may make one non-checking move. -/

namespace SolveChess.Reflect.Split.Develop.Allowance.Example

theorem need_two : ¬ Wins .black direct 16 1 ∧ ¬ Wins .white other 16 1 :=
  lower OnceSafe rfl

private theorem later {c s b i j} (h : Wins c s i b) (le : i ≤ j) : Wins c s j b := by
  obtain ⟨g,⟨win,deadline⟩,bound⟩ := h
  exact ⟨g,⟨win, fun ms line plays live =>
    Nat.lt_of_lt_of_le (deadline ms line plays live) le⟩,bound⟩

private theorem sharp {c s k} (no : ¬ Wins c s 16 1) (yes : Wins c s 17 1) :
    Wins c s k 1 ↔ 17 ≤ k := by
  constructor
  · intro h
    exact Nat.le_of_not_lt fun small => no (later h (by omega))
  · exact later yes

theorem threshold (k : Nat) :
    (Wins .black direct k 1 ↔ 17 ≤ k) ∧ (Wins .white other k 1 ↔ 17 ≤ k) :=
  ⟨sharp need_two.1 slow.1, sharp need_two.2 slow.2⟩

/-- info: 'SolveChess.Reflect.Split.Develop.Allowance.Example.threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms threshold

end SolveChess.Reflect.Split.Develop.Allowance.Example
