import SolveChess.Tempo.Price
import SolveChess.Entry.Necessary

/-! # Following the winning strategy up to its third turn

The opponent has a way to keep all pieces on the board through
the first two turns. Any capture chosen by the winning player
on turn three must survive the loss of the capturing piece.
-/

namespace SolveChess.Tempo.Price

open Entry OpeningCertificate

variable {c : Color} {s : GameState} {n : Nat} {f : Strategy c}

def NoCaptures : Position → List Move → Prop
  | _, [] => True
  | p, m :: ms => isCapture p m = false ∧ NoCaptures (applyMove p m) ms

structure Choice (c : Color) (f : Strategy c) (s : GameState) : Prop where
  live : Ongoing s
  turn : s.position.sideToMove = c
  win : ForcesWin c f s
  costly : ∀ m, IsLegalMove s.position m → isCapture s.position m = true → Sacrifice s.position m
  picked : ∃ m, f s = .move m ∧ IsLegalMove s.position m ∧
    (isCapture s.position m = true →
      ∃ a, a.toSq = m.toSq ∧ isCapture (stepState s m).position a = true ∧
        LegalLine s [m, a] ∧ ForcesWin c f (stepState (stepState s m) a))

private theorem choice (win : ForcesWin c f s) (ok : Restricts c 0 s.position) :
    Choice c f s := by
  rw [Restricts] at ok
  have live := live_of_win win fun mate => Color.opponent_ne_self c (ok.1 ▸ mate.2)
  refine ⟨live, ok.1, win, ok.2, ?_⟩
  cases win with
  | terminal over => exact (live ⟨_, over⟩).elim
  | oppTurn _ side => simp [ok.1] at side
  | ownDrawNow _ _ _ _ bad | ownDrawWithMove _ _ _ _ _ bad =>
    exact (winnerOf_ne_draw c bad.symm).elim
  | @ownMove s m _ turn pick leg next =>
    refine ⟨m, pick, leg, fun cap => ?_⟩
    obtain ⟨_, _, a, legal, take, same⟩ := ok.2 m leg cap
    have still := live_of_win next fun mate => mate.1.2 ⟨_, legal⟩
    have line : LegalLine s [m, a] := ⟨⟨live, leg⟩, ⟨still, legal⟩, trivial⟩
    refine ⟨a, same, take, line, ?_⟩
    exact restrict (ms := [a]) next ⟨⟨still, legal⟩, trivial⟩
      ⟨fun side => by simp [stepState, applyMove, turn] at side, trivial⟩

private theorem safe (ok : Restricts c (n+1) s.position) : ¬ Frozen.Mate c s.position := by
  rintro ⟨mate, win⟩
  rw [Restricts] at ok
  split at ok
  · rename_i side
    exact Color.opponent_ne_self _ (win.trans side.symm)
  obtain ⟨a, leg, _⟩ := ok
  exact mate.2 ⟨a, leg⟩

def ReachesChoice (c : Color) (f : Strategy c) (n : Nat) (s : GameState) : Prop :=
  ∃ ms : List Move, ms.length = n ∧ LegalLine s ms ∧ Permits c f s ms ∧
    NoCaptures s.position ms ∧ Choice c f (ms.foldl stepState s)

theorem follow (win : ForcesWin c f s) (ok : Restricts c n s.position) :
    ReachesChoice c f n s := by
  induction n generalizing s with
  | zero => exact ⟨[], rfl, trivial, trivial, trivial, choice win ok⟩
  | succ n ih =>
    have live := live_of_win win (safe ok)
    rw [Restricts] at ok
    cases win with
    | terminal over => exact (live ⟨_, over⟩).elim
    | ownDrawNow _ _ _ _ bad | ownDrawWithMove _ _ _ _ _ bad =>
      exact (winnerOf_ne_draw c bad.symm).elim
    | @ownMove s m _ turn pick leg next =>
      rw [if_pos turn] at ok
      have quiet := Bool.eq_false_iff.mpr fun cap => ok.1 ⟨_, leg, cap⟩
      obtain ⟨ms, len, line, follows, none, final⟩ := ih next (ok.2 m leg)
      exact ⟨m :: ms, by simp [len], ⟨⟨live, leg⟩, line⟩, ⟨fun _ => pick, follows⟩,
        ⟨quiet, none⟩, final⟩
    | @oppTurn s _ turn _ _ all =>
      have other : s.position.sideToMove ≠ c := by simp [turn]
      rw [if_neg other] at ok
      obtain ⟨a, leg, quiet, next⟩ := ok
      obtain ⟨ms, len, line, follows, none, final⟩ := ih (all a leg) next
      exact ⟨a :: ms, by simp [len], ⟨⟨live, leg⟩, line⟩,
        ⟨fun side => (other side).elim, follows⟩, ⟨quiet, none⟩, final⟩

end SolveChess.Tempo.Price
