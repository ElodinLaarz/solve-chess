import SolveChess.Reflect.Allowance
import SolveChess.Reflect.Responses

/-! # Count the non-checking moves of an actual ranked player

At every step the score strictly increases. Mark the scores at which
the waiting side can be out of check. Each mark can be used at most
once, even if the player switches between different winning trees.
-/

namespace SolveChess.Reflect.Split.Develop.Allowance

open Finish Finish.Ranked Horizon OpeningCertificate Bounds

variable {r : Lower} {p : Position} {c : Color} {vs : List Nat}
  {plans : List Case} {s : GameState}

def Marked (c : Color) (r : Lower) (vs : List Nat) : Prop :=
  ∀ p, p.sideToMove = c.opponent → 0 < r p →
    ¬ InCheck p.board p.sideToMove → r p ∈ vs

def marks (plans : List Case) (vs : List Nat) : Bool :=
  (entries plans).all fun (p,v) =>
    p.sideToMove == .black || Fast.fastInCheck p.board p.sideToMove || vs.contains v

theorem marked (h : marks plans vs = true) : Marked .black (table plans) vs := by
  intro p turn yes no
  obtain ⟨q,mem,eq⟩ := Ranked.found (xs := entries plans) yes
  have test := List.all_eq_true.mp h _ mem
  have b : q.board = p.board := congrArg PositionKey.board eq
  have side : q.sideToMove = p.sideToMove := congrArg PositionKey.sideToMove eq
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, Fast.fastInCheck_iff, b, side] at test
  exact test.resolve_left fun bad => bad.elim (by simp [turn]) no

theorem reflected (h : Marked .black r vs) : Marked .white (r ∘ pos) vs := by
  intro p side yes no
  exact h (pos p) (by change p.sideToMove.opponent = _; simp [side,Color.opponent]) yes
    (fun old => no (Reflect.check.mp old))

private def left (vs : List Nat) (v : Nat) : Nat :=
  (vs.filter (fun n => decide (v < n))).length

private theorem fewer {v w : Nat} (up : v < w) :
    left vs w ≤ left vs v ∧ (w ∈ vs → left vs w < left vs v) := by
  induction vs with
  | nil => simp [left]
  | cons a vs ih =>
    simp only [left, List.filter_cons, decide_eq_true_eq, List.mem_cons] at *
    by_cases high : w < a
    · rw [if_pos high, if_pos (Nat.lt_trans up high)]
      simp only [List.length_cons]
      exact ⟨Nat.succ_le_succ ih.1,fun h => Nat.succ_lt_succ
        (ih.2 (h.resolve_left (by omega)))⟩
    rw [if_neg high]
    by_cases low : v < a
    · rw [if_pos low, List.length_cons]
      omega
    rw [if_neg low]
    exact ⟨ih.1,fun h => ih.2 (h.resolve_left (by omega))⟩

theorem limited (ok : Valid c r) (h : Marked c r vs) (yes : 0 < r s.position) :
    Within c (Ranked.play c r) s (left vs (r s.position)) := by
  intro ms
  induction ms generalizing s with
  | nil => simp [spent]
  | cons m ms ih =>
    intro line follows
    have leg := line.1.2
    have progress := (ok _ yes).resolve_left fun mate => mate.1.2 ⟨_,leg⟩
    have up : r s.position < r (applyMove s.position m) := by
      have moves := progress.2.2
      split at moves <;> rename_i turn
      · have pick := follows.1 turn
        unfold Ranked.play at pick
        dsimp only at pick
        cases find : (fastLegalMoves s.position).find? (fun a =>
            decide (r s.position < r (applyMove s.position a))) with
        | none =>
          obtain ⟨d,legal,better⟩ := moves
          exact (List.find?_eq_none.mp find d
            ((mem_fastLegalMoves_iff _ _).mpr legal) (decide_eq_true better)).elim
        | some d =>
          rw [find] at pick
          have eq : d = m := Action.move.inj pick
          subst d
          have rises := List.find?_some find
          exact of_decide_eq_true rises
      exact moves m leg
    have later := ih (s := stepState s m) (Nat.lt_trans yes up) line.2 follows.2
    have count := fewer (vs := vs) up
    simp only [stepState] at later
    rw [spent]
    split <;> rename_i turn
    · have side : (applyMove s.position m).sideToMove = c.opponent := by simp [applyMove,turn]
      unfold cost
      dsimp only
      split
      · simpa using Nat.le_trans later count.1
      rename_i miss
      have used := h _ side (Nat.lt_trans yes up) (fun x => miss (Fast.fastInCheck_iff.mpr x))
      have := count.2 used
      omega
    simpa using Nat.le_trans later count.1

/-- Force the prescribed opening move and bound the rest by the
    number of marked labels. -/
theorem lead {m : Move} {g : Strategy c} {b : Nat}
    (turn : s.position.sideToMove = c) (check : cost s.position m = 0)
    (bound : Within c g (stepState s m) b) :
    Within c (Guard.lead s m g) s b := by
  rintro (_ | ⟨a,ms⟩) line plays
  · simp [spent]
  have same : m = a := Action.move.inj ((show Guard.lead s m g s = .move m from
    if_pos rfl).symm.trans (plays.1 turn))
  subst a
  rw [spent, if_pos turn, check, Nat.zero_add]
  apply bound ms line.2
  refine prefix_agrees ?_ plays.2
  intro t lo _
  simp only [stepState,List.length_cons] at lo
  exact if_neg (by omega)

theorem bound (ok : Valid c r) (h : Marked c r vs) (yes : 0 < r s.position) :
    Within c (Ranked.play c r) s vs.length := by
  intro ms line plays
  exact Nat.le_trans (limited ok h yes ms line plays) (List.length_filter_le _ _)

private theorem enter {ms : List Move}
    (ne : ms ≠ []) (side : (endOf ms).position.sideToMove = c.opponent)
    (check : InCheck (endOf ms).position.board (endOf ms).position.sideToMove)
    (ok : Valid c r) (h : Marked c r vs) (yes : 0 < r (endOf ms).position) :
    Within c (Guard.enter ms (Ranked.play c r)) (endOf ms.dropLast) vs.length := by
  suffices ∀ (ds : List Move) (m : Move), ms = ds ++ [m] →
      Within c (Guard.enter ms (Ranked.play c r)) (endOf ms.dropLast) vs.length from
    this ms.dropLast (ms.getLast ne) (List.dropLast_concat_getLast ne).symm
  intro ds m eq
  subst ms
  have reached : endOf (ds ++ [m]) = stepState (endOf ds) m := by simp [endOf]
  rw [reached] at check yes side
  have turn : (endOf ds).position.sideToMove = c := by
    simpa [stepState,applyMove] using congrArg Color.opponent side
  have no : cost (endOf ds).position m = 0 := (free _ _).mpr check
  simpa [Guard.enter] using lead turn no (bound ok h yes)

/-- The same two strategies that meet the mating deadline use no
    more non-checks than there are distinct permitted levels. -/
theorem both {x : Case} (checked : plans.all Case.check = true) (member : x ∈ plans)
    (check : Fast.fastInCheck x.position.board x.position.sideToMove = true)
    (tested : marks plans vs = true) :
    Within .black (Guard.enter x.direct (Ranked.black plans))
      (endOf x.direct.dropLast) vs.length ∧
    Within .white (Guard.enter x.split (Ranked.white plans))
      (endOf x.split.dropLast) vs.length := by
  have ok := List.all_eq_true.mp checked _ member
  simp only [Case.check, Case.paths, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    sameKey_iff] at ok
  obtain ⟨⟨⟨⟨_,early⟩,key⟩,turn⟩,_⟩ := ok
  obtain ⟨v, mem, le⟩ := Ranked.rootRow x.depth x.position x.tree
  have positive : 0 < table plans x.position :=
    Nat.lt_of_lt_of_le (by omega : 0 < v)
      (Ranked.stored (List.mem_flatMap.mpr ⟨x,member,mem⟩))
  have reflectedSide : (endOf x.split).position.sideToMove = Color.white.opponent := by
    have eq : (endOf x.split).position.sideToMove.opponent = .white :=
      (congrArg PositionKey.sideToMove key).trans turn
    simpa using congrArg Color.opponent eq
  have other : InCheck (endOf x.split).position.board (endOf x.split).position.sideToMove := by
    apply Reflect.check.mp
    change InCheck (positionKey (pos (endOf x.split).position)).board
      (positionKey (pos (endOf x.split).position)).sideToMove
    rw [key]
    exact Fast.fastInCheck_iff.mp check
  have otherPos : 0 < (table plans ∘ pos) (endOf x.split).position := by
    exact Nat.lt_of_lt_of_eq positive (Ranked.same (entries plans) _ _ key.symm)
  exact ⟨enter (by simp [Case.direct,directLine,before]) turn (Fast.fastInCheck_iff.mp check)
      (Ranked.valid checked) (marked tested) positive,
    enter (by simp [Case.split,splitLine,after]) reflectedSide other
      (Ranked.reflect (Ranked.valid checked)) (reflected (marked tested)) otherPos⟩

end SolveChess.Reflect.Split.Develop.Allowance
