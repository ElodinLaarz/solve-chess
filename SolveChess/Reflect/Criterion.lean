import SolveChess.Reflect.Match

/-! # A constraint on every possible decisive outcome of chess -/

namespace SolveChess.Reflect.Split

open Bounds Frozen OpeningCertificate Horizon

/-- The same double advance answers every initial move. -/
def SafeFile (f : Fin 8) : Prop :=
  ∀ m, IsLegalMove initialPosition m → wins noKeys .white (direct f m) 0 ≠ true

def BlackPlan (f : Fin 8) (g : Strategy .black) : Prop :=
  ∀ m, IsLegalMove initialPosition m → g (stepState initialState m) = .move (jump f)

def WhitePlan (f : Fin 8) (g : Strategy .white) : Prop :=
  g initialState = .move (one f) ∧
    ∀ a, IsLegalMove (single f) a →
      g (stepState (stepState initialState (one f)) a) = .move (two f)

variable {f : Fin 8} {m : Move}

theorem SafeFile.covered (h : SafeFile f) : Covered f (cutoff .white) := by
  intro a leg
  apply Nat.eq_zero_of_not_pos
  exact fun pos => h a leg ((cutoff_iff (by decide : 0 < 150)).mpr pos)

/-- Exact, though running the reference clock computation is infeasible. -/
theorem SafeFile.solve (h : SafeFile f) : HasValue initialState .draw :=
  (finish (cutoff_congr _) (valid_cutoff _) h.covered).hasValue

theorem SafeFile.draw (h : SafeFile f) : HasValue initialState .draw :=
  h.solve

theorem black_iff (f : Fin 8) :
    (∃ g, ForcesAtLeastDraw .black g initialState ∧ BlackPlan f g) ↔ SafeFile f := by
  constructor
  · rintro ⟨g, safe, plan⟩ a leg win
    have ok := (all_ready f a leg).1
    have line := (follow (c := .white) ok win).1
    have permit : Permits .black g initialState (before f a) :=
      ⟨(fun h => by cases h), (fun _ => plan _ leg), trivial⟩
    have no := cannot_win (c := .white) (restrict safe line permit)
    exact no ((fresh_test ok _).trans win)
  intro h
  refine ⟨_, defend_black (valid_cutoff _) h.covered, ?_⟩
  intro a _
  rfl

theorem white_iff (f : Fin 8) :
    (∃ g, ForcesAtLeastDraw .white g initialState ∧ WhitePlan f g) ↔ SafeFile f := by
  constructor
  · rintro ⟨g, safe, plan⟩ a leg win
    obtain ⟨b, w⟩ := all_ready f _ leg
    have yes : Frozen.test (endOf (after f a)) .black = true :=
      (same_game f leg .white).mpr ((fresh_test b _).trans win)
    have line := (follow (c := .black) w ((fresh_test w _).symm.trans yes)).1
    have permit : Permits .white g initialState (after f a) :=
      ⟨(fun _ => plan.1), (fun h => by cases h),
        (fun _ => plan.2 _ (after_first _ leg).2), trivial⟩
    exact cannot_win (c := .black) (restrict safe line permit) yes
  intro h
  refine ⟨_, defend_white (cutoff_congr _) (valid_cutoff _) h.covered, ?_⟩
  constructor
  · exact congrArg Action.move (first f).2
  intro a leg
  exact congrArg Action.move (after_single leg).2.1

theorem equivalent (f : Fin 8) :
    (∃ g, ForcesAtLeastDraw .white g initialState ∧ WhitePlan f g) ↔
    (∃ g, ForcesAtLeastDraw .black g initialState ∧ BlackPlan f g) :=
  (white_iff f).trans (black_iff f).symm

/-- A win for either player forces a losing reply for Black on
    *every* file. The first moves witnessing failure can differ. -/
theorem decisive (out : ¬ HasValue initialState .draw) (f : Fin 8) :
    ∃ a, IsLegalMove initialPosition a ∧
      ReachableState (endOf (before f a)) ∧ HasValue (endOf (before f a)) .whiteWins ∧
      ReachableState (endOf (after f a)) ∧ HasValue (endOf (after f a)) .blackWins := by
  have bad : ∃ a, IsLegalMove initialPosition a ∧ wins noKeys .white (direct f a) 0 = true := by
    apply Classical.byContradiction
    intro no
    exact out (SafeFile.draw (f := f) fun a leg yes => no ⟨a, leg, yes⟩)
  obtain ⟨a, leg, win⟩ := bad
  obtain ⟨b, w⟩ := all_ready f _ leg
  obtain ⟨line, firstWin⟩ := follow (c := .white) b win
  have yes : Frozen.test (endOf (after f a)) .black = true :=
    (same_game f leg .white).mpr ((fresh_test b _).trans win)
  obtain ⟨other, secondWin⟩ := follow (c := .black) w ((fresh_test w _).symm.trans yes)
  exact ⟨a, leg, .replay .initial line, firstWin, .replay .initial other, secondWin⟩

end SolveChess.Reflect.Split
