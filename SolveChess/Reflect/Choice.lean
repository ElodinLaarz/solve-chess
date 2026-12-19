import SolveChess.Reflect.Criterion

/-! # Which moves can a winning strategy play? -/

namespace SolveChess.Reflect.Split

open Bounds Horizon Frozen OpeningCertificate

/-- A winning White strategy would have to beat all eight double
    pushes with the very same first move, even against other play
    after that first reply. -/
theorem white_choice {g : Strategy .white} (win : ForcesWin .white g initialState) :
    ∃ m, g initialState = .move m ∧ IsLegalMove initialPosition m ∧
      ∀ f, ForcesWin .white g (endOf (before f m)) := by
  have line (f : Fin 8) : ∃ m, g initialState = .move m ∧ IsLegalMove initialPosition m ∧
      ForcesWin .white g (endOf (before f m)) := by
    obtain ⟨_ | ⟨m, _ | ⟨a, _ | rest⟩⟩, len, path, own, other, _, last⟩ :=
      (black_holds f).continuation win <;> try simp at len
    have eq : jump f = a := Action.move.inj (other.2.1 rfl)
    subst a
    exact ⟨m, own.1 rfl, path.1.2, last⟩
  obtain ⟨m, play, leg, _⟩ := line 0
  refine ⟨m, play, leg, fun f => ?_⟩
  obtain ⟨n, pick, _, last⟩ := line f
  cases Action.move.inj (pick.symm.trans play)
  exact last

/-- If Black wins, then its actual reply to each single step gives
    White a first move that beats the corresponding double push.
    Consequently Black has to avoid that push after the reflected reply. -/
theorem black_choice {g : Strategy .black} (win : ForcesWin .black g initialState) (f : Fin 8) :
    ∃ m, IsLegalMove initialPosition m ∧
      g (stepState initialState (one f)) = .move (move m) ∧
      HasValue (endOf (before f m)) .whiteWins ∧
      g (stepState initialState m) ≠ .move (jump f) := by
  obtain ⟨_ | ⟨u, _ | ⟨a, _ | ⟨v, _ | rest⟩⟩⟩, len, path, own, other, _, last⟩ :=
    (white_holds f).continuation win <;> try simp at len
  have start : white f initialPosition = u := Action.move.inj (other.1 rfl)
  rw [(first f).2] at start
  subst u
  have choice := after_single (f := f) (a := a) path.2.1.2
  have eq : white f (applyMove (single f) a) = v := Action.move.inj (other.2.2.1 rfl)
  rw [choice.2.1] at eq
  subst v
  have test : Frozen.test (endOf (after f (move a))) .black = true := by
    rw [after, move_move]
    exact Frozen.test_iff.mpr ⟨g, last⟩
  have yes := (same_game f choice.1 .white).mp test
  refine ⟨move a, choice.1, by rw [move_move]; exact own.2.1 rfl, Frozen.test_iff.mp yes, ?_⟩
  intro pick
  have ok := (all_ready f _ choice.1).1
  have line := (follow (c := .white) ok ((fresh_test ok _).symm.trans yes)).1
  have permit : Permits .black g initialState (before f (move a)) :=
    ⟨(fun h => by cases h), (fun _ => pick), trivial⟩
  exact cannot_win (c := .white) (restrict win.toForcesAtLeastDraw line permit) yes

end SolveChess.Reflect.Split
