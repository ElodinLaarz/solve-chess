import SolveChess.Reflect.GuardData
import SolveChess.Reflect.FinishInside

/-! # Kernel-checked continuations for the revised opening

The histories certify wins at the two specific starting states. All
positions reached after a reply also belong to one closed defense.
-/

namespace SolveChess.Reflect.Split.Develop.Finish.Guard

open Horizon OpeningCertificate Bounds

variable {x : Case}

theorem solved (mem : x ∈ plans) :
    (ReachableState (endOf x.direct) ∧ ForcesBy .black x.black (endOf x.direct) (2*x.depth)) ∧
    (ReachableState (endOf x.split) ∧ ForcesBy .white x.white (endOf x.split) (2*x.depth)) :=
  both (List.all_eq_true.mp passed x mem)

def directSolution (mem : x ∈ plans) : SolutionFrom (endOf x.direct) :=
  .blackWins _ (solved mem).1.2.1

def splitSolution (mem : x ∈ plans) : SolutionFrom (endOf x.split) :=
  .whiteWins _ (solved mem).2.2.1

/-- No non-losing opening strategy may allow any of these histories. -/
theorem excluded (mem : x ∈ plans) :
    (∀ g, ForcesAtLeastDraw .white g initialState → ¬ Permits .white g initialState x.direct) ∧
    (∀ g, ForcesAtLeastDraw .black g initialState → ¬ Permits .black g initialState x.split) := by
  obtain ⟨⟨_, black⟩, _, white⟩ := solved mem
  have pass := List.all_eq_true.mp passed x mem
  simp only [Case.check, Case.paths, Bool.and_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, single⟩, other⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := pass
  constructor
  · intro g safe allows
    have path := legal_to_live (Queen.fast_prefix a) single
      (by
        have test : Frozen.test (endOf x.direct) .black = true := Frozen.test_iff.mpr ⟨_, black.1⟩
        rw [once_test single] at test
        exact Frozen.not_dead test)
    exact cannot_win (c := .black) (restrict safe path allows) (Frozen.test_iff.mpr ⟨_, black.1⟩)
  intro g safe allows
  have path := legal_to_live (Queen.fast_prefix b) other
    (by
      have test : Frozen.test (endOf x.split) .white = true := Frozen.test_iff.mpr ⟨_, white.1⟩
      rw [once_test other] at test
      exact Frozen.not_dead test)
  exact cannot_win (c := .white) (restrict safe path allows) (Frozen.test_iff.mpr ⟨_, white.1⟩)

theorem allClocks : Closed (collect plans) := closed passed

theorem bound (p : Position) : UpperOK noKeys .white (Finish.upper (collect plans)) p :=
  valid allClocks p

set_option maxRecDepth 36000 in
set_option maxHeartbeats 16000000 in
private theorem depth (h : x ∈ plans) : x.depth ≤ 5 := by
  have ok : plans.all (fun g => decide (g.depth ≤ 5)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ok x h)

/-- Select the plan once at the new start. Keep it for the whole
    continuation so that the deadline cannot slide forward. -/
def asBlack (s : GameState) : Strategy .black :=
  match choose plans s.position with
  | some g => g.black
  | none => fun _ => .claimDrawNow

def asWhite (s : GameState) : Strategy .white :=
  match choose plans (pos s.position) with
  | some g => g.white
  | none => fun _ => .claimDrawNow

variable {s : GameState}

theorem blackWins (hit : known (collect plans) s.position = true)
    (fresh : once s = true) (early : s.halfMoveClock < 90) :
    ForcesBy .black (asBlack s) s 10 := by
  obtain ⟨g, used⟩ := finds hit
  have le := depth (x := g) (List.mem_of_find?_eq_some used)
  have won := Finish.direct passed used fresh (by omega)
  rw [asBlack, used]
  exact ⟨won.1, fun ms path permits live =>
    Nat.lt_of_lt_of_le (won.2 ms path permits live) (by omega)⟩

theorem whiteWins (hit : known (collect plans) (pos s.position) = true)
    (fresh : once s = true) (early : s.halfMoveClock < 90) :
    ForcesBy .white (asWhite s) s 10 := by
  obtain ⟨g, used⟩ := finds hit
  have le := depth (x := g) (List.mem_of_find?_eq_some used)
  have won := Finish.split passed used fresh (by omega)
  rw [asWhite, used]
  exact ⟨won.1, fun ms path permits live =>
    Nat.lt_of_lt_of_le (won.2 ms path permits live) (by omega)⟩

def solveDirect (hit : known (collect plans) s.position = true)
    (fresh : once s = true) (early : s.halfMoveClock < 90) : SolutionFrom s :=
  .blackWins _ (blackWins hit fresh early).1

def solveReflected (hit : known (collect plans) (pos s.position) = true)
    (fresh : once s = true) (early : s.halfMoveClock < 90) : SolutionFrom s :=
  .whiteWins _ (whiteWins hit fresh early).1

/-- Replay a pair supplied by the search. If one position belongs
    to the closed set, both histories admit the bounded win. -/
theorem pair {e : Entry} {a : Move} {tail : List Move}
    (replay : pairOK 4 e a tail = true)
    (member : known (collect plans) e.position = true) (early : e.bound < 90) :
    let s := endOf (directLine 4 a tail)
    let t := endOf (splitLine 4 a tail)
    (ReachableState s ∧ ForcesBy .black (asBlack s) s 10) ∧
    (ReachableState t ∧ ForcesBy .white (asWhite t) t 10) := by
  simp only [pairOK, Bool.and_eq_true, beq_iff_eq, sameKey_iff] at replay
  obtain ⟨⟨⟨⟨⟨⟨⟨pa, sa⟩, ca⟩, ka⟩, pb⟩, sb⟩, cb⟩, kb⟩ := replay
  have win := blackWins (known_iff.mpr (by rw [ka]; exact known_iff.mp member)) sa
    (by rw [ca]; exact early)
  have mirror := whiteWins (known_iff.mpr (by rw [kb]; exact known_iff.mp member)) sb
    (by rw [cb]; exact early)
  have live {u : GameState} {c : Color} {f : Strategy c}
      (onceOnly : once u = true) (won : ForcesBy c f u 10) : ¬ IsDeadPosition u.position := by
    have test : Frozen.test u c = true := Frozen.test_iff.mpr ⟨_, won.1⟩
    rw [once_test onceOnly] at test
    exact Frozen.not_dead test
  exact ⟨⟨.replay .initial (legal_to_live pa sa (live sa win)), win⟩,
    ⟨.replay .initial (legal_to_live pb sb (live sb mirror)), mirror⟩⟩

def solve {b : Book} {hi : Upper} (checked : Develop.check b = true) (r : Respects hi)
    (safe : ∀ p, UpperOK noKeys .white hi p)
    (done : ∀ e ∈ remaining (collect plans) b.exits, hi e.position ≤ e.bound) : WeakSolution :=
  finish checked allClocks r safe done

end SolveChess.Reflect.Split.Develop.Finish.Guard
