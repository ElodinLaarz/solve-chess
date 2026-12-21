import SolveChess.Reflect.ReachExit

/-! # Forcing breaks in a checking attack

Count only attacking moves that leave the defender out of check.
Give the attack credit even for reaching the horizon without mate.
Failure then forces any winning strategy, however long the win takes,
to exceed its allowance against some legal defense.
-/

namespace SolveChess.Reflect.Split.Develop

open Horizon Bounds OpeningCertificate

variable {p q : Position} {n k : Nat} {s : GameState} {c : Color} {g : Strategy c}

def cost (p : Position) : Nat :=
  if Fast.fastInCheck p.board p.sideToMove then 0 else 1

/-- The horizon succeeds for the attacker. Stalemate fails. -/
def sustain : Nat → Nat → Position → Bool
  | 0, _, _ => true
  | n+1, k, p => (fastLegalMoves p).any fun m =>
    let q := applyMove p m
    decide (cost q ≤ k) &&
      match fastLegalMoves q with
      | [] => Fast.fastInCheck q.board q.sideToMove
      | d :: ds => (d :: ds).all fun a => sustain n (k - cost q) (applyMove q a)

theorem sustain_next : sustain (n+1) k p = true ↔
    ∃ m, IsLegalMove p m ∧
      let q := applyMove p m
      cost q ≤ k ∧ (IsCheckmate q ∨ HasLegalMove q ∧
        ∀ d, IsLegalMove q d → sustain n (k - cost q) (applyMove q d) = true) := by
  rw [sustain, List.any_eq_true]
  simp only [mem_fastLegalMoves_iff, Bool.and_eq_true, decide_eq_true_eq]
  apply exists_congr
  intro m
  apply and_congr_right
  intro _
  generalize applyMove p m = q
  cases moves : fastLegalMoves q with
  | nil =>
    have no : ¬ HasLegalMove q := by simp [HasLegalMove, ← mem_fastLegalMoves_iff, moves]
    simp [IsCheckmate, Fast.fastInCheck_iff, no]
  | cons d ds =>
    have has : HasLegalMove q := ⟨d, (mem_fastLegalMoves_iff _ _).mp (by simp [moves])⟩
    have no : ¬ IsCheckmate q := fun mate => mate.2 has
    simp only [no, has, false_or, true_and, List.all_eq_true, ← mem_fastLegalMoves_iff, moves]

theorem same (eq : positionKey p = positionKey q) : sustain n k p = sustain n k q := by
  cases n with
  | zero => rfl
  | succ n =>
    apply Bool.eq_iff_iff.mpr
    rw [sustain_next, sustain_next]
    simp only [isLegalMove_iff_of_positionKey_eq eq, applyMove_eq_of_positionKey_eq eq]

private theorem cost_pos (p : Position) : cost (pos p) = cost p := by
  simp only [cost, Fast.fastInCheck_iff, pos, Reflect.check]

theorem mirror (yes : sustain n k p = true) : sustain n k (pos p) = true := by
  induction n generalizing k p with
  | zero => rfl
  | succ n ih =>
    obtain ⟨m, leg, low, result⟩ := sustain_next.mp yes
    refine sustain_next.mpr ⟨move m, legal.mpr leg, ?_⟩
    simp only [apply_move, cost_pos]
    refine ⟨low, ?_⟩
    rcases result with mat | ⟨has, all⟩
    · exact .inl (mate.mpr mat)
    refine .inr ⟨movable.mpr has, fun d h => ?_⟩
    have old := ih (all (move d) (legal.mp (by simpa)))
    rwa [← apply_move, move_move] at old

/-- Count non-checks by the starting side, skipping each reply. -/
def breaks (p : Position) : List Move → Nat
  | [] => 0
  | [a] => cost (applyMove p a)
  | a :: d :: rest =>
    let q := applyMove p a
    cost q + breaks (applyMove q d) rest

/-- Convert a failed attack test to a line with too many non-checks. -/
theorem exceed (win : ForcesWin c g s) (side : s.position.sideToMove = c)
    (no : sustain n k s.position ≠ true) :
    ∃ ms : List Move, LegalLine s ms ∧ Permits c g s ms ∧
      ms.length ≤ 2*n ∧ k < breaks s.position ms ∧
      let u := ms.foldl stepState s
      u.position.sideToMove = c ∧ ForcesWin c g u := by
  induction n generalizing k s with
  | zero => exact (no rfl).elim
  | succ n ih =>
    obtain ⟨live, m, pick, leg⟩ := Shelter.winningMove win side
    let q := applyMove s.position m
    have fail := fun r => no (sustain_next.mpr ⟨m, leg, r⟩)
    have alive : Ongoing (stepState s m) := by
      apply liveWin (restrict win (ms := [m]) ⟨⟨live, leg⟩, trivial⟩ ⟨fun _ => pick, trivial⟩)
      intro mat
      apply fail
      have checked : InCheck (applyMove s.position m).board (applyMove s.position m).sideToMove := mat.1.1
      exact ⟨by simp [cost, Fast.fastInCheck_iff.mpr checked], .inl mat.1⟩
    have has : HasLegalMove q := alive.hasLegalMove
    have turn (d : Move) : (stepState (stepState s m) d).position.sideToMove = c := by
      simp [stepState, applyMove, side]
    by_cases low : cost q ≤ k
    · have escape : ∃ d, IsLegalMove q d ∧ sustain n (k - cost q) (applyMove q d) ≠ true := by
        apply Classical.byContradiction
        intro none
        exact fail ⟨low, .inr ⟨has, fun d l => Classical.byContradiction fun bad =>
          none ⟨d, l, bad⟩⟩⟩
      obtain ⟨d, legal, better⟩ := escape
      obtain ⟨line, kept, nextWin⟩ := playPair win side pick leg legal
      obtain ⟨tail, path, plays, len, count, result⟩ := ih nextWin (turn d) better
      refine ⟨m :: d :: tail, ⟨line.1, line.2.1, path⟩, ⟨kept.1, kept.2.1, plays⟩,
        by simp; omega, ?_, result⟩
      change k < cost q + breaks (applyMove q d) tail
      change k - cost q < breaks (applyMove q d) tail at count
      omega
    obtain ⟨d, legal⟩ := has
    obtain ⟨line, kept, nextWin⟩ := playPair win side pick leg legal
    exact ⟨[m,d], line, kept, by simp; omega, by simpa [breaks] using Nat.lt_of_not_ge low,
      turn d, nextWin⟩

/-- On some legal line, the winning strategy must leave the book and play
    more than k non-checks within the next n attacking turns. The resulting
    state still requires a win for that same strategy. -/
theorem necessary {b : Book} (ok : check b = true)
    (stops : ∀ e ∈ b.exits.entries, sustain n k e.position = false)
    (win : ForcesWin c g initialState) :
    ∃ ms tail : List Move, LegalLine initialState ms ∧ Permits c g initialState ms ∧
      openingPlies c + 2*b.rounds ≤ ms.length ∧
      (endOf ms).position.sideToMove = c ∧ Out b (view c (endOf ms).position) ∧
      LegalLine (endOf ms) tail ∧ Permits c g (endOf ms) tail ∧
      tail.length ≤ 2*n ∧ k < breaks (endOf ms).position tail ∧
      let u := tail.foldl stepState (endOf ms)
      u.position.sideToMove = c ∧ Ongoing u ∧ ForcesWin c g u := by
  obtain ⟨ms, line, played, time, side, won, out⟩ := reachExit ok win
  obtain ⟨e, mem, eq⟩ := out
  have no : sustain n k (endOf ms).position ≠ true := by
    intro yes
    have seen : sustain n k (view c (endOf ms).position) = true := by
      cases c with
      | white => exact yes
      | black => exact mirror yes
    rw [← same eq, stops e mem] at seen
    contradiction
  obtain ⟨tail, path, kept, len, count, turn, nextWin⟩ := exceed won side no
  exact ⟨ms, tail, line, played, time, side, ⟨e,mem,eq⟩, path, kept, len, count,
    turn, (Shelter.winningMove nextWin turn).1, nextWin⟩

end SolveChess.Reflect.Split.Develop
