import SolveChess.Reflect.Line
import SolveChess.Reflect.QueenSound

/-! # The checked replies win immediately from both histories -/

namespace SolveChess.Reflect.Split.Develop

open Bounds Horizon OpeningCertificate

variable {x : Line} {s : GameState} {c : Color} {ms : List Move}

private theorem counts (ok : fresh s = true) (k : PositionKey) : s.history.count k < 2 := by
  have distinct : (s.history.map mark).Nodup := of_decide_eq_true ok
  have single : s.history.Nodup :=
    List.Pairwise.of_map mark (fun _ _ ne eq => ne (congrArg mark eq)) distinct
  rw [single.count]
  split <;> decide

private theorem once_of_fresh (ok : fresh s = true) : once s = true := by
  apply List.all_eq_true.mpr
  intro k _
  have same : sameKey k = fun q => q == k := by
    funext q
    exact Bool.eq_iff_iff.mpr (by rw [sameKey_iff, beq_iff_eq, eq_comm])
  simp only [same, decide_eq_true_eq]
  simpa only [List.count_eq_countP, List.countP_eq_length_filter] using counts ok k

private theorem win {m : Move} (path : Queen.legalFast initialState ms = true)
    (unique : fresh (endOf ms) = true) (small : (endOf ms).halfMoveClock + 1 < 100)
    (mate : Counter.test c [m] 1 (endOf ms).position = true) :
    ReachableState (endOf ms) ∧ ForcesBy c (Counter.play c [m] 1) (endOf ms) 1 :=
  ⟨.replay .initial (legal_to_live (Queen.fast_prefix path) (once_of_fresh unique)
    (Frozen.not_dead (Counter.wins mate small))), Counter.forces mate small (counts unique)⟩

def Line.black (x : Line) := Counter.play .black [x.finish] 1
def Line.white (x : Line) := Counter.play .white [move x.finish] 1

theorem both (ok : lineOK x = true) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black x.black (endOf x.direct) 1) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white x.white (endOf x.split) 1) := by
  simp only [lineOK, strike, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, sameKey_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, one⟩, two⟩, clock⟩, small⟩, eq⟩, side⟩, legal, closed⟩ := ok
  have won : Counter.test .black [x.finish] 1 (endOf x.direct).position = true := by
    have leg := Contact.legal_ok legal
    apply Counter.next.mpr
    refine .inr ⟨⟨_, leg⟩, ?_⟩
    rw [if_pos side]
    exact ⟨_, List.mem_singleton_self _, leg, Counter.zero.mpr
      ⟨Close.mate closed, by simp [applyMove, side]⟩⟩
  have other := Queen.reflected ((Counter.key eq).trans won)
  rw [pos_pos] at other
  exact ⟨win a one small won, win b two (clock ▸ small) other⟩

end SolveChess.Reflect.Split.Develop
