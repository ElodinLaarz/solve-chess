import SolveChess.Reflect.Value
import SolveChess.Reflect.FinishFirst

/-! # Removing attacks that lose by force

If every alternative gives the opponent a verified win, keeping
one legal move preserves the exact outcome. Check freshness and the
clock before applying that rule to a concrete pair of histories.
-/

namespace SolveChess.Reflect.Split.Develop.Escape

open Bounds Frozen Horizon OpeningCertificate

variable {s : GameState} {c : Color} {m : Move}

private theorem exclusive (yes : Frozen.test s c.opponent = true) :
    Frozen.test s c ≠ true := by
  intro no
  cases c with
  | white =>
    exact Outcome.noConfusion (HasValue.unique (s := s) (o₁ := .whiteWins)
      (o₂ := .blackWins) (Frozen.test_iff.mp no) (Frozen.test_iff.mp yes))
  | black =>
    exact Outcome.noConfusion (HasValue.unique (s := s) (o₁ := .blackWins)
      (o₂ := .whiteWins) (Frozen.test_iff.mp no) (Frozen.test_iff.mp yes))

/-- This includes the case in which the retained move loses too. -/
theorem preserve (one : once s = true) (soon : s.halfMoveClock < 99)
    (full : ¬ OnlyNonAdjacentKings s.position.board)
    (fresh : ∀ a, IsLegalMove s.position a → once (stepState s a) = true)
    (keep : IsLegalMove s.position m)
    (loss : ∀ a, IsLegalMove s.position a → a ≠ m →
      Frozen.test (stepState s a) s.position.sideToMove.opponent = true) :
    ∀ o, HasValue s o ↔ HasValue (stepState s m) o := by
  apply sameValue
  intro d
  have good (a : Move) (leg : IsLegalMove s.position a) :
      Good noKeys d s.position s.halfMoveClock a ↔ Frozen.test (stepState s a) d = true := by
    have lt : tick s.position s.halfMoveClock a < 100 := by
      unfold tick
      split <;> omega
    rw [once_test (fresh a leg)]
    simp only [Good, noKeys, lt, and_self, if_true]
    rfl
  have has : HasLegalMove s.position := ⟨m, keep⟩
  have nm : ¬ Mate d s.position := fun h => h.1.2 has
  rw [once_test one, wins_spec]
  simp only [nm, false_or, has, full, not_false_eq_true, or_true, show s.halfMoveClock < 100 by omega,
    show s.halfMoveClock < 150 by omega, true_and]
  split <;> rename_i turn
  · subst d
    refine ⟨?_, fun h => ⟨m, keep, (good m keep).mpr h⟩⟩
    rintro ⟨a, leg, h⟩
    by_cases eq : a = m
    · subst a
      exact (good m leg).mp h
    exact (exclusive (loss a leg eq) ((good a leg).mp h)).elim
  · refine ⟨fun h => (good m keep).mp (h m keep), ?_⟩
    intro h a leg
    apply (good a leg).mpr
    by_cases eq : a = m
    · subst a
      exact h
    have opp : d = s.position.sideToMove.opponent := by
      generalize s.position.sideToMove = u at turn ⊢
      cases d <;> cases u <;> first | rfl | exact (turn rfl).elim
    rw [opp]
    exact loss a leg eq

/-- Each proposed refutation has a prescribed attacking line, including
    the fifth attack but stopping before the winning reply. -/
def pathBefore (c : Color) (x : Finish.Case) : List Move :=
  if c = .white then x.direct.dropLast else x.split.dropLast

def test (c : Color) (ms : List Move) (keep : Move) (xs : List Finish.Case) : Bool :=
  let s := endOf ms
  let moves := fastLegalMoves s.position
  Queen.legalFast initialState ms && once s && s.position.sideToMove == c &&
    decide (s.halfMoveClock < 99) && moves.contains keep && moves.any (· != keep) &&
    moves.all fun a => once (stepState s a) &&
      (a == keep || xs.any fun x => pathBefore c x == ms ++ [a])

def Result (c : Color) (ms : List Move) (keep : Move) : Prop :=
  let s := endOf ms
  ReachableState s ∧ ReachableState (stepState s keep) ∧
    (∀ a, IsLegalMove s.position a → a ≠ keep → ∃ g, ForcesWin c.opponent g (stepState s a)) ∧
    ∀ o, HasValue s o ↔ HasValue (stepState s keep) o

private theorem won {x : Finish.Case} (ok : x.check = true) :
    ∃ g, ForcesWin c.opponent g (endOf (pathBefore c x)) := by
  have both := Finish.both ok
  have first := Finish.Guard.enterChecked ok both.1.2 both.2.2
  cases c with
  | white => exact ⟨_, first.1.2.1⟩
  | black => exact ⟨_, first.2.2.1⟩

theorem sound {ms : List Move} {xs : List Finish.Case} (ok : test c ms m xs = true)
    (pass : xs.all Finish.Case.check = true) : Result c ms m := by
  simp only [test, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, bne_iff_ne,
    decide_eq_true_eq, List.all_eq_true, List.any_eq_true, mem_fastLegalMoves_iff,
    Bool.or_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨legal, one⟩, turn⟩, soon⟩, keep⟩, other⟩, all⟩ := ok
  have loss (a : Move) (leg : IsLegalMove (endOf ms).position a) (ne : a ≠ m) :
      ∃ g, ForcesWin c.opponent g (stepState (endOf ms) a) := by
    obtain ⟨x, mem, eq⟩ := (all a leg).2.resolve_left ne
    have h := won (c := c) (List.all_eq_true.mp pass x mem)
    rw [eq] at h
    simpa only [endOf, List.foldl_append, List.foldl_cons, List.foldl_nil] using h
  obtain ⟨a, leg, ne⟩ := other
  have win := Frozen.test_iff.mpr (loss a leg ne)
  rw [once_test (all a leg).1] at win
  have alive : ¬ IsDeadPosition (endOf ms).position := by
    intro dead
    apply Frozen.not_dead win
    rintro ⟨q, path, mat⟩
    exact dead ⟨q, .step a leg path, mat⟩
  have rep : repetitionCount (endOf ms) < 2 := count_lt one _
  have live := Ongoing.of_legalMove leg (Frozen.not_dead win) (by omega) (by omega)
  have reach := ReachableState.replay .initial (legal_to_live (Queen.fast_prefix legal) one alive)
  exact ⟨reach, .step _ reach live keep, loss, preserve one soon
    (fun bare => alive bare.dead) (fun a h => (all a h).1) keep
    (fun b hb h => by rw [turn]; exact Frozen.test_iff.mpr (loss b hb h))⟩

structure Choice where
  first : Move
  tail : List Move
  keep : Move
  answers : List Finish.Case

def Choice.direct (x : Choice) := directLine 4 x.first x.tail
def Choice.split (x : Choice) := splitLine 4 x.first x.tail

def Choice.check (x : Choice) : Bool :=
  test .white x.direct x.keep x.answers &&
    test .black x.split (move x.keep) x.answers

theorem pair {x : Choice} (ok : x.check = true)
    (pass : x.answers.all Finish.Case.check = true) :
    Result .white x.direct x.keep ∧ Result .black x.split (move x.keep) :=
  ⟨sound ((Bool.and_eq_true _ _).mp ok).1 pass, sound ((Bool.and_eq_true _ _).mp ok).2 pass⟩

theorem cons {x : Choice} {xs : List Choice} (ok : x.check = true)
    (rest : xs.all Choice.check = true) : (x :: xs).all Choice.check = true :=
  (Bool.and_eq_true _ _).mpr ⟨ok, rest⟩

end SolveChess.Reflect.Split.Develop.Escape
