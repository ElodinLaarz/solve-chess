import SolveChess.Shelter.Threat

/-! # What a forced mate by the fifth attack would require

Keep the actual history. If a defensive reply restores the shelter
and clears en passant, the very next move of the proposed winning
strategy must break it. A threat by a pinned piece does not suffice.
-/

namespace SolveChess.Shelter

open Horizon OpeningCertificate

variable {c : Color} {n k : Nat} {s : GameState} {f : Strategy c}

structure Breach (c : Color) (f : Strategy c) (s : GameState) (m : Move) : Prop where
  play : f s = .move m
  legal : IsLegalMove s.position m
  ordinary : ¬ IsCastleMove s.position m
  threat : clearAt c s.position.board m.toSq = false
  hits : preserves c s.position m = false
  breaks : matchesBoard c (stepState s m).position.board = false
  urgent : ForcesBy c f (stepState s m) 3

theorem winningMove (win : ForcesWin c f s) (side : s.position.sideToMove = c) :
    Ongoing s ∧ ∃ a, f s = .move a ∧ IsLegalMove s.position a := by
  cases win with
  | terminal done result =>
    change _ = winnerOf c at result
    cases done with
    | checkmate => rw [side] at result; cases c <;> contradiction
    | _ => exact (winnerOf_ne_draw c result.symm).elim
  | ownDrawNow _ _ _ _ bad | ownDrawWithMove _ _ _ _ _ bad =>
    exact (winnerOf_ne_draw c bad.symm).elim
  | ownMove live _ pick leg => exact ⟨live, _, pick, leg⟩
  | oppTurn _ turn => simp [side] at turn

theorem must_break (win : ForcesBy c f s k) (limit : k ≤ 4)
    (side : s.position.sideToMove = c) (ep : s.position.enPassant = none)
    (before : matchesBoard c s.position.board = true) :
    ∃ m, Breach c f s m := by
  obtain ⟨live, m, pick, leg⟩ := winningMove win.1 side
  have tail := win.restrictTo (ms := [m]) ⟨⟨live, leg⟩, trivial⟩ ⟨fun _ => pick, trivial⟩
  change ForcesBy c f (stepState s m) (k - 1) at tail
  have urgent : ForcesBy c f (stepState s m) 3 := by
    refine ⟨tail.1, fun ms line follows go => ?_⟩
    have lt := tail.2 ms line follows go
    omega
  have turn : (stepState s m).position.sideToMove = c.opponent := by
    simp [stepState, applyMove, side]
  have breach : ¬ matchesBoard c (applyMove s.position m).board = true := by
    intro after
    obtain ⟨fit, loc⟩ := matches_iff.mp after
    exact (defend fit loc turn).excludes_next (s := stepState s m)
      (by simp [turnAfter, turn]) (by decide : 3 ≤ 2 + 1) urgent
  have normal : ¬ IsCastleMove s.position m := by
    intro castleMove
    apply breach
    obtain ⟨fit, loc⟩ := matches_iff.mp before
    apply matches_iff.mpr
    apply castle fit loc side castleMove
    intro u rank
    have far : ∀ t ∈ Square.all, t.rank = pawnPromoRank c.opponent → ready c t = .free := by
      cases c <;> decide +kernel
    exact far _ (Square.mem_all _) rank
  have hit : ¬ preserves c s.position m = true :=
    fun keep => breach (preserves_sound side ep before keep leg)
  refine ⟨m, pick, leg, normal, ?_, Bool.eq_false_iff.mpr hit, Bool.eq_false_iff.mpr breach, urgent⟩
  exact Bool.eq_false_iff.mpr fun clear => hit (clear_preserves side leg normal clear)

/-- Every third reply which restores the shelter creates a separate
    obligation on the same winning strategy. -/
def Presses (c : Color) (f : Strategy c) (s : GameState) : Prop :=
  ∀ d, IsLegalMove s.position d → (stepState s d).position.enPassant = none →
    matchesBoard c (stepState s d).position.board = true →
    ∃ m, Breach c f (stepState s d) m

theorem press (win : ForcesBy c f s k) (limit : k ≤ 5) (live : Ongoing s)
    (turn : s.position.sideToMove = c.opponent) : Presses c f s := by
  intro d leg ep before
  have tail := win.restrictTo (ms := [d]) ⟨⟨live, leg⟩, trivial⟩
    ⟨fun side => by simp [turn] at side, trivial⟩
  change ForcesBy c f (stepState s d) (k - 1) at tail
  exact must_break tail (by omega) (by simp [stepState, applyMove, turn]) ep before

def Window (c : Color) (f : Strategy c) (s : GameState) (n : Nat) : Prop :=
  ∃ ms : List Move, ms.length = n + 1 ∧ LegalLine s ms ∧ Permits c f s ms ∧
    Permits c.opponent (policy c start) s ms ∧
    Ongoing (ms.foldl stepState s) ∧ (ms.foldl stepState s).position.sideToMove = c.opponent ∧
    Presses c f (ms.foldl stepState s)

theorem window (ok : route c n s.position = true) (win : ForcesBy c f s k)
    (limit : k ≤ n + 6) : Window c f s n := by
  obtain ⟨ms, len, line, ownLine, kept, live, won⟩ := (earlier ok).continuation win.1
  obtain ⟨side, hold⟩ := later ok ms len line kept live
  obtain ⟨_, m, pick, leg⟩ := winningMove won side
  have play : LegalLine (ms.foldl stepState s) [m] := ⟨⟨live, leg⟩, trivial⟩
  have ours := permitted_append ownLine (tail := [m]) ⟨fun _ => pick, trivial⟩
  have theirs := permitted_append kept (tail := [m]) ⟨fun bad => by simp [side] at bad, trivial⟩
  have tail := win.restrictTo (line.append play) ours
  rw [Holds, if_pos side] at hold
  have safe := (hold m leg).notMate
  have zero : Holds c start 0 ((ms ++ [m]).foldl stepState s).position := by
    rw [List.foldl_append]
    exact safe
  obtain ⟨_, empty, _, _, _, go, _⟩ := zero.continuation tail.1
  rw [List.length_eq_zero_iff.mp empty, List.foldl_nil] at go
  have turn : ((ms ++ [m]).foldl stepState s).position.sideToMove = c.opponent := by
    simp [List.foldl_append, stepState, applyMove, side]
  refine ⟨ms ++ [m], by simp [len], line.append play, ours, theirs, go, turn, ?_⟩
  exact press tail (by simp only [List.length_append, len, List.length_singleton]; omega) go turn

end SolveChess.Shelter
