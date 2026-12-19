import SolveChess.Tempo.Route
import SolveChess.Entry.Necessary

/-! # A finite list of necessary tests for a forced win

Stop at the first turn when the defending side can take a piece.
Every capture there must still leave the attack winning. The list
keeps transpositions so no equality oracle is needed.
-/

namespace SolveChess.Tempo

open Contact Entry OpeningCertificate

variable {c : Color} {p : Position} {s : GameState} {n : Nat} {f : Strategy c}

/-- The candidate positions immediately before the capture. -/
def offers (c : Color) : Nat → Position → List Position
  | 0, _ => []
  | n+1, p =>
    if p.sideToMove = c then
      (fastLegalMoves p).flatMap fun a => offers c n (applyMove p a)
    else if n == 0 || available p then [p] else offers c n (applyMove p (plan p))

structure Required (c : Color) (f : Strategy c) (s : GameState) : Prop where
  live : Ongoing s
  turn : s.position.sideToMove = c.opponent
  capture : HasCapture s.position
  win : ForcesWin c f s
  all : ∀ d, IsLegalMove s.position d → isCapture s.position d = true →
    Reduced c (stepState s d) ∧
    (c = .black → size .white (stepState s d).position.board = 16) ∧
    Ongoing (stepState s d) ∧ ForcesWin c f (stepState s d) ∧
    Frozen.wins Bounds.noKeys c (applyMove s.position d) 0 = true

def Reaches (c : Color) (f : Strategy c) (n : Nat) (s : GameState) : Prop :=
  ∃ ms : List Move, ms.length < n ∧ LegalLine s ms ∧ Permits c f s ms ∧
    Permits c.opponent (Horizon.policy c plan) s ms ∧
    (ms.foldl stepState s).position ∈ offers c n s.position ∧
    Required c f (ms.foldl stepState s)

theorem Route.safe (r : Route c n p) : ¬ Frozen.Mate c p := by
  rintro ⟨mate, _⟩
  apply mate.2
  cases r with
  | take _ cap => obtain ⟨m, leg, _⟩ := cap; exact ⟨m, leg⟩
  | play _ leg _ => exact ⟨_, leg⟩
  | reply _ moves _ _ => exact moves

theorem Route.advance {a : Move} (r : Route c (n+1) p)
    (turn : p.sideToMove = c) (leg : IsLegalMove p a) :
    (isCapture p a = true → n = 1 ∧ c = .white) ∧ Route c n (applyMove p a) := by
  cases r with
  | reply _ _ limit all => exact ⟨limit a leg, all a leg⟩
  | take side | play side => simp [turn] at side

theorem Route.defend (r : Route c (n+1) p)
    (turn : p.sideToMove = c.opponent) (no : ¬ HasCapture p) :
    IsLegalMove p (plan p) ∧ Route c n (applyMove p (plan p)) := by
  cases r with
  | take _ cap => exact (no cap).elim
  | play _ leg next => exact ⟨leg, next⟩
  | reply side => simp [turn] at side

theorem Route.positive (r : Route c n p) : 0 < n := by cases r <;> omega

private def Army (c : Color) (n : Nat) (s : GameState) : Prop :=
  size c.opponent s.position.board = 16 ∨
    (n = 1 ∧ c = .white ∧ size c.opponent s.position.board = 15)

private theorem follow (win : ForcesWin c f s) (reach : ReachableState s)
    (attack : size c s.position.board = 16) (army : Army c n s)
    (route : Route c n s.position) : Reaches c f n s := by
  induction win generalizing n with
  | terminal over result =>
    exact (live_of_win (f := f) (.terminal over result) route.safe ⟨_, over⟩).elim
  | ownDrawNow _ _ _ _ result | ownDrawWithMove _ _ _ _ _ result =>
    exact (winnerOf_ne_draw c result.symm).elim
  | @ownMove s a going side pick leg _ ih =>
    cases n with
    | zero => cases route
    | succ n =>
      obtain ⟨limit, next⟩ := route.advance side leg
      have pos := next.positive
      have keep := keep_moving leg
      have other := count_other leg
      rw [side] at keep other
      have full := army.resolve_right (by omega)
      rw [full] at other
      have left : Army c n (stepState s a) := by
        cases cap : isCapture s.position a with
        | false =>
          left
          simpa [stepState, cap] using other
        | true =>
          refine .inr ⟨(limit cap).1, (limit cap).2, ?_⟩
          rw [cap] at other
          exact Nat.succ.inj other
      obtain ⟨ms, len, line, own, opp, mem, final⟩ :=
        ih (.step _ reach going leg) (keep.trans attack) left next
      refine ⟨a :: ms, by simpa using len, ⟨⟨going, leg⟩, line⟩, ⟨fun _ => pick, own⟩,
        ⟨fun bad => by simp [side] at bad, opp⟩, ?_, final⟩
      rw [offers, if_pos side]
      exact List.mem_flatMap.mpr ⟨a, (mem_fastLegalMoves_iff _ _).mpr leg, mem⟩
  | @oppTurn s going turn now after all ih =>
    cases n with
    | zero => cases route
    | succ n =>
      have other : s.position.sideToMove ≠ c := by simp [turn]
      by_cases cap : HasCapture s.position
      · refine ⟨[], Nat.zero_lt_succ _, trivial, trivial, trivial, ?_,
          going, turn, cap, .oppTurn going turn now after all, ?_⟩
        · simp [offers, other, available_iff.mpr cap]
        simp only [List.foldl_nil]
        intro d leg take
        have left : 15 ≤ size c.opponent s.position.board := by unfold Army at army; omega
        have reduced := reduced_of_capture reach going turn attack left leg take
        have won := all d leg
        have live := live_of_win won (fun mate => Color.opponent_ne_self c
          (reduced.turn ▸ mate.2))
        refine ⟨reduced, ?_, live, won, reduced.fresh_win take won⟩
        intro black
        have full := army.resolve_right (by simp [black])
        have keep := keep_moving leg
        rw [turn] at keep
        subst c
        exact keep.trans full
      · obtain ⟨leg, next⟩ := route.defend turn cap
        have pos := next.positive
        have full := army.resolve_right (by omega)
        have keep := keep_moving leg
        have count := count_other leg
        have quiet := Bool.eq_false_iff.mpr fun hit => cap ⟨_, leg, hit⟩
        rw [turn] at keep
        simp only [turn, Color.opponent_opponent, quiet, Bool.toNat_false, Nat.add_zero] at count
        obtain ⟨ms, len, line, own, opp, mem, final⟩ :=
          ih _ leg (.step _ reach going leg) (count.trans attack) (.inl (keep.trans full)) next
        refine ⟨plan s.position :: ms, by simpa using len, ⟨⟨going, leg⟩, line⟩,
          ⟨fun bad => (other bad).elim, own⟩, ⟨fun _ => rfl, opp⟩, ?_, final⟩
        rw [offers, if_neg other, if_neg (by simp [available_iff, cap, Nat.ne_of_gt pos])]
        exact mem

theorem required (route : Route c n initialPosition) (win : ForcesWin c f initialState) :
    Reaches c f n initialState :=
  follow win .initial (opening_size _) (.inl (opening_size _)) route

end SolveChess.Tempo
