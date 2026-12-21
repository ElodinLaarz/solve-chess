import SolveChess.Tempo.Frontier
import SolveChess.Entry.Play

/-! # Play from one checked continuation per offer

The plan chooses a quiet move only while no capture is available.
A valid upper bound of zero on a capture lets the table take over
for the rest of the game. A missing entry leaves that offer open.
-/

namespace SolveChess.Tempo

open Entry Bounds Horizon

variable {c : Color} {hi : Upper} {s : GameState} {n : Nat}

def covers (hi : Upper) (ps : List Position) : Bool :=
  ps.all fun p => (fastLegalMoves p).any (coveredCapture hi p)

def play (c : Color) (hi : Upper) : Strategy c.opponent := fun s =>
  if size c s.position.board < 16 then resume c hi s
  else
    let p := s.position
    .move (((fastLegalMoves p).find? (coveredCapture hi p)).getD (plan p))

theorem defend (ok : ∀ p, UpperOK noKeys c hi p)
    (route : Route c n s.position) (full : size c s.position.board = 16)
    (cover : covers hi (offers c n s.position) = true) :
    ForcesAtLeastDraw c.opponent (play c hi) s := by
  induction n generalizing s with
  | zero => cases route
  | succ n ih =>
    by_cases over : ∃ o, AutomaticOutcome s o
    · obtain ⟨_, done⟩ := over
      refine .terminal done ?_
      cases done with
      | checkmate mate =>
        exact .inl (congrArg winnerOf (Frozen.other (fun eq => route.safe ⟨mate, eq⟩)))
      | _ => exact .inr rfl
    rw [offers] at cover
    by_cases side : s.position.sideToMove = c
    · rw [if_pos side] at cover
      refine .oppTurn over (by simp [side]) (fun _ => .inr rfl) (fun _ _ _ => .inr rfl) ?_
      intro a leg
      have keep := keep_moving leg
      rw [side] at keep
      apply ih (s := stepState s a) (route.advance side leg).2 (keep.trans full)
      simp only [covers, List.all_eq_true] at cover ⊢
      intro p mem
      apply cover
      exact List.mem_flatMap.mpr ⟨a, (mem_fastLegalMoves_iff _ _).mpr leg, mem⟩
    have turn := Frozen.other side
    rw [if_neg side] at cover
    cases found : (fastLegalMoves s.position).find? (coveredCapture hi s.position) with
    | some d =>
      have leg := (mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some found)
      have test := List.find?_some found
      exact .ownMove over turn (by simp [play, full, found]) leg
        (after_first (fun _ less => by simp [play, less]) ok full turn leg test)
    | none =>
      have no : ¬ HasCapture s.position := by
        intro cap
        rw [if_pos (by simp [available_iff.mpr cap])] at cover
        simp only [covers, List.all_cons, List.all_nil, Bool.and_true, List.any_eq_true] at cover
        obtain ⟨d, mem, hit⟩ := cover
        exact List.find?_eq_none.mp found d mem hit
      obtain ⟨leg, next⟩ := route.defend turn no
      rw [if_neg (by simp [available_iff, no, Nat.ne_of_gt next.positive])] at cover
      have quiet := Bool.eq_false_iff.mpr fun hit => no ⟨_, leg, hit⟩
      have count := count_other leg
      simp only [turn, Color.opponent_opponent, quiet, Bool.toNat_false, Nat.add_zero] at count
      exact .ownMove over turn (by simp [play, full, found]) leg (ih (s := stepState s (plan s.position)) next (count.trans full) cover)

end SolveChess.Tempo
