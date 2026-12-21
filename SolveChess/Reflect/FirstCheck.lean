import SolveChess.Reflect.Pressure

/-! # Force a single check from the opening

The attacker can stop at any check. Ignore draw claims and automatic
draws. A failed test applies even to a strategy that wins much later.
-/

namespace SolveChess.Reflect.Split.Develop

open Horizon OpeningCertificate

variable {p : Position} {s : GameState} {n : Nat} {c : Color} {g : Strategy c}

def firstCheck : Nat → Position → Bool
  | 0, _ => false
  | n+1, p => (fastLegalMoves p).any fun m =>
    let q := applyMove p m
    cost q == 0 ||
      match fastLegalMoves q with
      | [] => false
      | d :: ds => (d :: ds).all fun a => firstCheck n (applyMove q a)

theorem firstCheck_next : firstCheck (n+1) p = true ↔
    ∃ m, IsLegalMove p m ∧
      let q := applyMove p m
      InCheck q.board q.sideToMove ∨ HasLegalMove q ∧
        ∀ d, IsLegalMove q d → firstCheck n (applyMove q d) = true := by
  rw [firstCheck, List.any_eq_true]
  simp only [mem_fastLegalMoves_iff, Bool.or_eq_true, beq_iff_eq]
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  generalize applyMove p m = q
  have zero : cost q = 0 ↔ InCheck q.board q.sideToMove := by
    simp [cost, Fast.fastInCheck_iff]
  cases moves : fastLegalMoves q with
  | nil =>
    have no : ¬ HasLegalMove q := by simp [HasLegalMove, ← mem_fastLegalMoves_iff, moves]
    simp [zero, no]
  | cons d ds =>
    have has : HasLegalMove q := ⟨d, (mem_fastLegalMoves_iff _ _).mp (by simp [moves])⟩
    simp only [zero, has, true_and, List.all_eq_true, ← mem_fastLegalMoves_iff, moves]

theorem reachesCheck (yes : sustain (n+1) n p = true) : firstCheck (n+1) p = true := by
  induction n generalizing p with
  | zero =>
    obtain ⟨m, leg, low, _⟩ := sustain_next.mp yes
    apply firstCheck_next.mpr
    refine ⟨m, leg, .inl ?_⟩
    apply Classical.byContradiction
    intro h
    simp [cost, Fast.fastInCheck_iff, h] at low
  | succ n ih =>
    obtain ⟨m, leg, _, result⟩ := sustain_next.mp yes
    apply firstCheck_next.mpr
    refine ⟨m, leg, ?_⟩
    by_cases hit : InCheck (applyMove p m).board (applyMove p m).sideToMove
    · exact .inl hit
    have one : cost (applyMove p m) = 1 := by simp [cost, Fast.fastInCheck_iff, hit]
    rw [one] at result
    obtain ⟨has, replies⟩ := result.resolve_left (fun mat => hit mat.1)
    exact .inr ⟨has, fun d h => ih (replies d h)⟩

/-- The defender picks one initial move if Black attacks. -/
def openingCheck (c : Color) (depth : Nat) : Bool :=
  match c with
  | .white => firstCheck depth initialPosition
  | .black => (fastLegalMoves initialPosition).all fun m =>
      firstCheck depth (applyMove initialPosition m)

def beginAt (c : Color) (s : GameState) : Prop :=
  match c with
  | .white => s = initialState
  | .black => ∃ m, IsLegalMove initialPosition m ∧ s = stepState initialState m

private theorem count_le (s : GameState) (ms : List Move)
    (turn : (ms.foldl stepState s).position.sideToMove = s.position.sideToMove) :
    2 * breaks s.position ms ≤ ms.length := by
  match ms with
  | [] => simp [breaks]
  | [a] => simp [stepState, applyMove] at turn
  | a :: d :: tail =>
    have back : (stepState (stepState s a) d).position.sideToMove = s.position.sideToMove := by
      simp [stepState, applyMove]
    have ih := count_le (stepState (stepState s a) d) tail (turn.trans back.symm)
    change 2 * breaks (applyMove (applyMove s.position a) d) tail ≤ tail.length at ih
    have small : cost (applyMove s.position a) ≤ 1 := by unfold cost; split <;> decide
    simp only [breaks, List.length_cons]
    omega

/-- The winning strategy is followed from the first turn. Even after
    more than n moves without check, it must still win the live game. -/
theorem delayedCheck (test : openingCheck c (n+1) = false)
    (win : ForcesWin c g initialState) :
    ∃ s ms, beginAt c s ∧ LegalLine s ms ∧ Permits c g s ms ∧
      ms.length = 2*(n+1) ∧ breaks s.position ms = n+1 ∧
      let u := ms.foldl stepState s
      u.position.sideToMove = c ∧ Ongoing u ∧ ForcesWin c g u := by
  have start : ∃ s, beginAt c s ∧ ForcesWin c g s ∧ s.position.sideToMove = c ∧
      firstCheck (n+1) s.position = false := by
    cases c with
    | white => exact ⟨initialState, rfl, win, rfl, test⟩
    | black =>
      simp only [openingCheck, List.all_eq_false, mem_fastLegalMoves_iff] at test
      obtain ⟨m, leg, neg⟩ := test
      have live := liveWin win (fun mat => mat.1.2 ⟨_, leg⟩)
      have tail := restrict win (ms := [m]) ⟨⟨live, leg⟩, trivial⟩
        ⟨(fun h => by cases h), trivial⟩
      exact ⟨stepState initialState m, ⟨m, leg, rfl⟩, tail, rfl, by simpa using neg⟩
  obtain ⟨s, fromStart, won, side, no⟩ := start
  have bad : sustain (n+1) n s.position ≠ true := by
    intro yes
    exact Bool.false_ne_true (no.symm.trans (reachesCheck yes))
  obtain ⟨ms, path, kept, len, count, turn, result⟩ := exceed won side bad
  have bound := count_le s ms (turn.trans side.symm)
  exact ⟨s, ms, fromStart, path, kept, by omega, by omega, turn,
    (Shelter.winningMove result turn).1, result⟩

end SolveChess.Reflect.Split.Develop
