import SolveChess.Reflect.Queen
import SolveChess.Horizon.CounterPlay

/-! # Play both sides of a checked counterattack -/

namespace SolveChess.Reflect.Split.Queen

open Horizon Bounds OpeningCertificate

variable {n : Nat} {p : Position} {ms : List Move} {s : GameState} {c : Color} {x : Case}

theorem reflected (ok : Counter.test c ms n p = true) :
    Counter.test c.opponent (ms.map move) n (pos p) = true := by
  induction n generalizing p with
  | zero => exact Counter.zero.mpr (mated.mpr (Counter.zero.mp ok))
  | succ n ih =>
    rcases Counter.next.mp ok with mat | ⟨has, choices⟩
    · exact Counter.next.mpr (.inl (mated.mpr mat))
    apply Counter.next.mpr
    refine .inr ⟨movable.mpr has, ?_⟩
    have side : (pos p).sideToMove = c.opponent ↔ p.sideToMove = c := color_inj
    split at choices <;> rename_i turn
    · obtain ⟨m, mem, leg, keep⟩ := choices
      rw [if_pos (side.mpr turn)]
      exact ⟨move m, List.mem_map_of_mem mem, legal.mpr leg, by rw [apply_move]; exact ih keep⟩
    rw [if_neg (mt side.mp turn)]
    intro a leg
    have old := (legal (m := move a) (p := p)).mp (by simpa)
    have h := ih (choices _ old)
    rwa [← apply_move, move_move] at h

theorem fast_prefix (ok : legalFast s ms = true) : prefixOK s ms = true := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [legalFast, Bool.and_eq_true] at ok
    simp only [prefixOK, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨of_decide_eq_true ok.1.1, Contact.legal_ok ok.1.2⟩, ih ok.2⟩

theorem counts (ok : unique s = true) (k : PositionKey) : s.history.count k < 2 := by
  have few (l : List PositionKey) (h : (l.map mark).Nodup) : l.count k < 2 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.nodup_cons] at h
      by_cases same : a = k
      · subst a
        have absent : k ∉ l := fun mem => h.1 (List.mem_map_of_mem mem)
        rw [List.count_cons_self, List.count_eq_zero_of_not_mem absent]
        decide
      rw [List.count_cons_of_ne same]
      exact ih h.2
  exact few s.history (of_decide_eq_true ok)

theorem once_of_unique (ok : unique s = true) : once s = true := by
  apply List.all_eq_true.mpr
  intro k _
  have same : sameKey k = fun q => q == k := by
    funext q
    exact Bool.eq_iff_iff.mpr (by rw [sameKey_iff, beq_iff_eq, eq_comm])
  simp only [same, decide_eq_true_eq]
  simpa only [List.count_eq_countP, List.countP_eq_length_filter] using counts ok k

private theorem result (path : legalFast initialState ms = true) (single : unique (endOf ms) = true)
    {hints : List Move} (win : Counter.test c hints n (endOf ms).position = true)
    (small : (endOf ms).halfMoveClock + n < 100) :
    ReachableState (endOf ms) ∧ ForcesBy c (Counter.play c hints n) (endOf ms) n :=
  ⟨.replay .initial (legal_to_live (fast_prefix path) (once_of_unique single)
    (Frozen.not_dead (Counter.wins win small))), Counter.forces win small (counts single)⟩

def blackPlayer (x : Case) := Counter.play .black x.hints x.plies
def whitePlayer (x : Case) := Counter.play .white (x.hints.map move) x.plies

theorem both (ok : check x = true) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black (blackPlayer x) (endOf x.direct) x.plies) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white (whitePlayer x) (endOf x.split) x.plies) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, sameKey_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, one⟩, two⟩, clock⟩, small⟩, eq⟩, win⟩ := ok
  have flipped := reflected ((Counter.key eq).trans win)
  rw [pos_pos] at flipped
  exact ⟨result a one win small, result b two flipped (clock ▸ small)⟩

end SolveChess.Reflect.Split.Queen
