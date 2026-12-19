import SolveChess.Reflect.FinishZone
import SolveChess.Reflect.FinishProof

/-! # Play the solved e-file exits and remove them from the opening obligations -/

namespace SolveChess.Reflect.Split.Develop.Finish

open Horizon OpeningCertificate Bounds

variable {x : Case} {c : Color} {ms hints : List Move} {n : Nat}

private theorem win (prefixOK : Queen.legalFast initialState ms = true)
    (single : once (endOf ms) = true) (early : (endOf ms).halfMoveClock + n < 100)
    (ok : Counter.test c hints n (endOf ms).position = true) :
    ReachableState (endOf ms) ∧ ForcesBy c (Counter.play c hints n) (endOf ms) n :=
  ⟨.replay .initial (legal_to_live (Queen.fast_prefix prefixOK) single
    (Frozen.not_dead (Counter.wins ok early))), Counter.forces ok early (count_lt single)⟩

def Case.black (x : Case) := Counter.play .black x.hints (2*x.depth)
def Case.white (x : Case) := Counter.play .white (x.hints.map move) (2*x.depth)

/-- The player to move can choose any legal escape. Both guarantees
    include draw claims and the actual history from the opening. -/
theorem both (ok : x.check = true) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black x.black (endOf x.direct) (2*x.depth)) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white x.white (endOf x.split) (2*x.depth)) := by
  simp only [Case.check, Case.paths, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    sameKey_iff] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨legal, other⟩, fresh⟩, single⟩, clock⟩, early⟩, same⟩, side⟩, tree⟩ := ok
  have yes := (sound side tree).1
  have flipped := Queen.reflected ((Counter.key same).trans yes)
  rw [pos_pos] at flipped
  exact ⟨win legal fresh early yes, win other single (clock ▸ early) flipped⟩

theorem solved (mem : x ∈ cases) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black x.black (endOf x.direct) (2*x.depth)) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white x.white (endOf x.split) (2*x.depth)) :=
  both (List.all_eq_true.mp passed x mem)

def directSolution (mem : x ∈ cases) : SolutionFrom (endOf x.direct) :=
  .blackWins _ (solved mem).1.2.1

def splitSolution (mem : x ∈ cases) : SolutionFrom (endOf x.split) :=
  .whiteWins _ (solved mem).2.2.1

/-- This reduction applies at any clock. Only the remaining rows need
    a continuation, and those obligations are still open. -/
def solve {b : Book} {hi : Upper} (checked : Develop.check b = true) (r : Respects hi)
    (safe : ∀ p, UpperOK noKeys .white hi p)
    (done : ∀ e ∈ remaining (collect cases) b.exits, hi e.position ≤ e.bound) :
    WeakSolution :=
  finish checked (closed passed) r safe done

end SolveChess.Reflect.Split.Develop.Finish
