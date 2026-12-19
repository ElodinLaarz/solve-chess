import SolveChess.Contact.Keys

/-! # A perpetual with immediate punishment for leaving

Give one move at every position in a region. It must stay inside.
Every legal alternative must let the other side mate immediately.
The two players can use the same instructions. Neither needs to
assume that the other follows them or that a draw will be claimed.
-/

namespace SolveChess.Perpetual

open Frozen Horizon

variable {d : Position → Move} {inside : Position → Prop} {p : Position}
  {c : Color} {s : GameState}

def test (d : Position → Move) (p : Position) : Bool :=
  okMove p (d p) && (fastLegalMoves p).all fun a =>
    a == d p || let q := applyMove p a
                okMove q (d q) && !noMate q.sideToMove (applyMove q (d q))

theorem legal (ok : test d p = true) : IsLegalMove p (d p) :=
  Contact.legal_ok ((Bool.and_eq_true _ _).mp ok).1

theorem punish (ok : test d p = true) {a : Move} (leg : IsLegalMove p a) (ne : a ≠ d p) :
    let q := applyMove p a
    IsLegalMove q (d q) ∧ Mate q.sideToMove (applyMove q (d q)) := by
  have yes := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).2 a
    ((mem_fastLegalMoves_iff _ _).mpr leg)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, Contact.noMate_iff, Classical.not_not] at yes
  exact (yes.resolve_left ne).imp_left Contact.legal_ok

structure Closed (inside : Position → Prop) (d : Position → Move) : Prop where
  checked : ∀ p, inside p → test d p = true
  stays : ∀ p, inside p → inside (applyMove p (d p))

def play (c : Color) (d : Position → Move) : Strategy c := fun t => .move (d t.position)

private theorem ended (leg : IsLegalMove s.position (d s.position)) (stop : ¬ Ongoing s) :
    ForcesAtLeastDraw c (play c d) s := by
  obtain ⟨o, out⟩ := Classical.byContradiction stop
  refine .terminal out ?_
  cases out with
  | checkmate mate => exact (mate.2 ⟨_, leg⟩).elim
  | _ => exact .inr rfl

theorem Closed.safe (h : Closed inside d) (c : Color) {s : GameState} (mem : inside s.position) :
    ForcesAtLeastDraw c (play c d) s := by
  have ok := h.checked _ mem
  have leg := legal ok
  by_cases live : Ongoing s
  case neg => exact ended leg live
  have next := h.safe (s := stepState s (d s.position)) c (h.stays _ mem)
  by_cases turn : s.position.sideToMove = c
  · exact .ownMove live turn rfl leg next
  refine .oppTurn live (opponent turn) (fun _ => .inr rfl)
    (fun _ _ _ => .inr rfl) fun a valid => ?_
  by_cases eq : a = d s.position
  · exact eq.symm ▸ next
  let t := stepState s a
  have side : t.position.sideToMove = c := by simp [t, stepState, applyMove, opponent turn]
  have strike : IsLegalMove t.position (d t.position) ∧
      Mate t.position.sideToMove (applyMove t.position (d t.position)) := punish ok valid eq
  rw [side] at strike
  by_cases ongoing : Ongoing t
  · exact .ownMove ongoing side rfl strike.1
      (mate_end (s := stepState t (d t.position)) strike.2 _).toForcesAtLeastDraw
  exact ended strike.1 ongoing
termination_by stateMeasure s
decreasing_by exact stateMeasure_lt_of_ongoing live leg

def Closed.solution (h : Closed inside d) (mem : inside s.position) : SolutionFrom s :=
  .draw (play .white d) (h.safe .white mem) (play .black d) (h.safe .black mem)

theorem Closed.draw (h : Closed inside d) (mem : inside s.position) : HasValue s .draw :=
  (h.solution mem).hasValue

end SolveChess.Perpetual
