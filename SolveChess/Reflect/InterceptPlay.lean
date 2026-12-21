import SolveChess.Reflect.Intercept
import SolveChess.Reflect.Compel

/-! # Exact obligations after choosing one opening reply

A legal reply changes which positions need defending. For a pair of
actual histories, verify that making the prescribed move is defensible
in both games exactly when each attack admits a defense in either
game. Each attack can use a different strategy and a different order.
-/

namespace SolveChess.Reflect.Split.Develop.Intercept

open Bounds Frozen Horizon OpeningCertificate Finish.Guard

def Safe (c : Color) (s : GameState) : Prop :=
  ∃ g, ForcesAtLeastDraw c.opponent g s

def Uses (c : Color) (s : GameState) (d : Move) : Prop :=
  ∃ g, g s = Action.move d ∧ ForcesAtLeastDraw c.opponent g s

structure Ready (c : Color) (ms : List Move) (d : Move) : Prop where
  path : LegalLine initialState ms
  turn : (endOf ms).position.sideToMove = c.opponent
  chosen : IsLegalAction (endOf ms) (.move d)
  live : Ongoing (stepState (endOf ms) d)
  barred : NoPromotion (stepState (endOf ms) d).position

variable {c : Color} {ms : List Move} {d : Move} {s t : GameState}

theorem safe_iff : Safe c s ↔ Frozen.test s c ≠ true :=
  ⟨fun ⟨_, h⟩ => cannot_win h, fun h => ⟨_,restart_safe h⟩⟩

/-- Commit to the specified move, then use the reference defense
    restarted at each position. The converse follows by restriction. -/
theorem uses_iff (ok : Ready c ms d) :
    Uses c (endOf ms) d ↔ ∀ a, IsLegalMove (stepState (endOf ms) d).position a →
      Safe c (stepState (stepState (endOf ms) d) a) := by
  let u := stepState (endOf ms) d
  have other : u.position.sideToMove = c := by simp [u, stepState, applyMove, ok.turn]
  constructor
  · rintro ⟨g, picked, hold⟩ a legal
    have line : LegalLine (endOf ms) [d,a] := ⟨ok.chosen, ⟨ok.live, legal⟩, trivial⟩
    have allow : Permits c.opponent g (endOf ms) [d,a] := by
      refine ⟨fun _ => picked, fun turn => ?_, trivial⟩
      exact (Color.self_ne_opponent c (other.symm.trans turn)).elim
    exact ⟨g, restrict hold line allow⟩
  intro all
  have tail : ForcesAtLeastDraw c.opponent (restart c) u :=
    .oppTurn ok.live (by simpa using other) (fun _ => .inr rfl) (fun _ _ _ => .inr rfl)
      fun a leg => restart_safe (safe_iff.mp (all a leg))
  have first : lead (endOf ms) d (restart c) (endOf ms) = .move d := if_pos rfl
  refine ⟨_,first,.ownMove ok.chosen.1 ok.turn first ok.chosen.2 (keepLaterActions tail ?_)⟩
  intro z later
  simp only [stepState, List.length_cons] at later
  exact (if_neg (by omega : z.history.length ≠ (endOf ms).history.length)).symm

def ready (c : Color) (ms : List Move) (d : Move) (path : List Move) :=
  let s := stepState (endOf ms) d
  Queen.legalFast initialState (ms ++ [d]) && (endOf ms).position.sideToMove == c.opponent &&
    Reuse.unique s && decide (s.halfMoveClock < 150) &&
    !path.isEmpty && Compel.witness s.position path && stops s.position

theorem prepared {path : List Move} (pass : ready c ms d path = true) : Ready c ms d := by
  simp only [ready, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, stops_iff] at pass
  obtain ⟨⟨⟨⟨⟨⟨pre,side⟩,one⟩,soon⟩,ne⟩,proof⟩,bar⟩ := pass
  have onceOnly := Reuse.once_of_unique one
  have trail := Compel.mate_path proof
  have line : LegalLine initialState (ms ++ [d]) := by
    apply legal_to_live (Queen.fast_prefix pre)
    · simpa [endOf] using onceOnly
    · simpa [endOf] using live_of_path trail
  obtain ⟨start,played⟩ := lastLegal line
  refine ⟨start,side,played,?_,bar⟩
  cases path with
  | nil => contradiction
  | cons a tail =>
    obtain ⟨leg,rest⟩ := (Bool.and_eq_true _ _).mp trail
    exact Ongoing.of_legalMove (m := a) (of_decide_eq_true leg) (live_of_path rest)
      (Nat.lt_trans (count_lt onceOnly _) (by decide)) soon

def sameArrival (s t : GameState) (a : Move) :=
  let x := stepState s a
  let y := stepState t (move a)
  Reuse.unique x && Reuse.unique y && x.halfMoveClock == y.halfMoveClock &&
    sameKey (positionKey x.position) (positionKey (pos y.position))

def together (s t : GameState) :=
  sameKey (positionKey t.position) (positionKey (pos s.position)) &&
    (fastLegalMoves s.position).all (sameArrival s t)

def EitherOrder (s t : GameState) : Prop :=
  ∀ a, IsLegalMove s.position a →
    Safe .white (stepState s a) ∨ Safe .black (stepState t (move a))

theorem exact_pair {ns : List Move}
    (left : Ready .white ms d) (right : Ready .black ns (move d))
    (test : together (stepState (endOf ms) d) (stepState (endOf ns) (move d)) = true) :
    (Uses .white (endOf ms) d ∧ Uses .black (endOf ns) (move d)) ↔
      EitherOrder (stepState (endOf ms) d) (stepState (endOf ns) (move d)) := by
  let u := stepState (endOf ms) d
  let v := stepState (endOf ns) (move d)
  simp only [together, Bool.and_eq_true, sameKey_iff, List.all_eq_true, mem_fastLegalMoves_iff,
    sameArrival, beq_iff_eq] at test
  have agree (a : Move) (leg : IsLegalMove u.position a) :
      Safe .white (stepState u a) ↔ Safe .black (stepState v (move a)) := by
    obtain ⟨⟨⟨one,two⟩,clock⟩,eq⟩ := test.2 a leg
    rw [safe_iff, safe_iff, once_test (Reuse.once_of_unique one), once_test (Reuse.once_of_unique two),
      clock, wins_congr eq]
    exact not_congr (wins_iff (c := .black))
  rw [uses_iff left, uses_iff right]
  constructor
  · exact fun both a leg => .inl (both.1 a leg)
  intro ok
  refine ⟨fun a leg => (ok a leg).elim id (agree a leg).mpr, ?_⟩
  rw [every_move]
  intro a leg
  have play : IsLegalMove u.position a :=
    legal.mp ((isLegalMove_iff_of_positionKey_eq test.1 _).mp leg)
  exact (ok a play).elim (agree a play).mp id

end SolveChess.Reflect.Split.Develop.Intercept
