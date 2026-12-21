import SolveChess.Contact.Script
import SolveChess.Contact.Keys
import SolveChess.OpeningCertificate

/-! # When every non-losing defense must break a proposed rule

The attacker announces a fixed script. Each blank lets the defender
choose any legal reply allowed by the rule. A successful test proves
that even a history-dependent defense must depart from the rule on
some turn where a compliant move is available.
-/

namespace SolveChess.Contact

open Horizon Frozen

/-- The prefix before the first violation follows the given moves
    and the defender's actual strategy. The final choice is legal. -/
inductive Breaks (c : Color) (rule : Rule) (f : Strategy c.opponent) :
    Script → GameState → Prop where
  | now {s : GameState} {tail : Script} {m : Move} :
      Ongoing s → s.position.sideToMove = c.opponent →
      (∃ a, IsLegalMove s.position a ∧ rule s.position a = true) →
      f s = .move m → IsLegalMove s.position m → rule s.position m = false →
      Breaks c rule f (none :: tail) s
  | defend {s : GameState} {tail : Script} {m : Move} :
      Ongoing s → s.position.sideToMove = c.opponent → f s = .move m →
      IsLegalMove s.position m → rule s.position m = true →
      Breaks c rule f tail (stepState s m) → Breaks c rule f (none :: tail) s
  | attack {s : GameState} {tail : Script} {m : Move} :
      Ongoing s → s.position.sideToMove = c → IsLegalMove s.position m →
      Breaks c rule f tail (stepState s m) → Breaks c rule f (some m :: tail) s

variable {c : Color} {rule : Rule} {f : Strategy c.opponent} {s : GameState}
  {m : Move} {p : Position} {script : Script}

theorem mem_choices : m ∈ choices rule p ↔ IsLegalMove p m ∧ rule p m = true := by
  simp only [choices, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨_, ok, leg⟩
    exact ⟨legal_ok leg, ok⟩
  · rintro ⟨leg, ok⟩
    refine ⟨attacks_complete leg, ok, ?_⟩
    simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Fast.fastInCheck_iff,
      Bool.not_eq_true', ← Bool.not_eq_true]
    exact leg

private def Unique (s : GameState) := ∀ k, s.history.count k < 2

private theorem Unique.step (u : Unique s) (new : novel s m = true) : Unique (stepState s m) := by
  let k := positionKey (applyMove s.position m)
  have absent : k ∉ s.history := by
    intro mem
    have bad := List.all_eq_true.mp new k mem
    change (!Bounds.sameKey k k) = true at bad
    simp [Bounds.sameKey_iff.mpr (Eq.refl k)] at bad
  intro key
  change (k :: s.history).count key < 2
  by_cases eq : k = key
  · subst key
    rw [List.count_cons_self, List.count_eq_zero_of_not_mem absent]
    decide
  · simpa [List.count_cons, eq] using u key

private theorem Unique.noClaim (u : Unique s) (early : s.halfMoveClock < 99) :
    ¬ CanClaimDrawNow s ∧ ∀ a, ¬ CanClaimDrawAfter s a := by
  constructor
  · have reps : repetitionCount s < 2 := u _
    unfold CanClaimDrawNow
    omega
  · intro a
    have reps : repetitionCount (stepState s a) < 3 := by
      have cnt := u (positionKey (applyMove s.position a))
      simp only [repetitionCount, stepState, List.count_cons_self]
      omega
    have time : (stepState s a).halfMoveClock < 100 := by
      simp only [stepState]
      split <;> omega
    exact fun h => h.elim (Nat.not_le_of_gt reps) (Nat.not_le_of_gt time)

private theorem checked (u : Unique s) (ok : test c rule script s = true) :
    ¬ IsDeadPosition s.position ∧
    (ForcesAtLeastDraw c.opponent f s → Breaks c rule f script s) := by
  induction script generalizing s with
  | nil =>
    have mate : Mate c s.position := by
      apply Classical.byContradiction
      intro notMate
      simp [test, noMate_iff.mpr notMate] at ok
    refine ⟨fun dead => not_checkmate_of_deadPosition dead mate.1, ?_⟩
    have out : AutomaticOutcome s (winnerOf c) := by
      rw [← mate.2]
      exact .checkmate mate.1
    intro safe
    exfalso
    cases safe with
    | terminal done good =>
      have eq := out.unique done
      exact good.elim (fun h => winnerOf_ne_opponent c (eq.trans h))
        (fun h => winnerOf_ne_draw c (eq.trans h))
    | _ => exact (show Ongoing s by assumption) ⟨_, out⟩
  | cons slot tail ih =>
    rw [test.eq_def] at ok
    change (decide (s.halfMoveClock < 99) && _) = true at ok
    rw [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨early, branch⟩ := ok
    have reps : repetitionCount s < 2 := u _
    have next (a : Move) (leg : IsLegalMove s.position a)
        (pass : (novel s a && test c rule tail (stepState s a)) = true) :
        Ongoing s ∧ (ForcesAtLeastDraw c.opponent f (stepState s a) →
          Breaks c rule f tail (stepState s a)) := by
      obtain ⟨fresh, valid⟩ := (Bool.and_eq_true _ _).mp pass
      obtain ⟨alive, force⟩ := ih (u.step fresh) valid
      exact ⟨.of_legalMove leg alive (by omega) (by omega), force⟩
    cases slot with
    | some a =>
      change ((s.position.sideToMove == c && okMove s.position a) && _) = true at branch
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at branch
      obtain ⟨⟨side, legal⟩, pass⟩ := branch
      have leg := legal_ok legal
      obtain ⟨live, force⟩ := next a leg pass
      refine ⟨live.not_deadPosition, fun safe => ?_⟩
      cases safe with
      | terminal done => exact (live ⟨_, done⟩).elim
      | oppTurn _ _ _ _ all => exact .attack live side leg (force (all a leg))
      | _ => exact (Color.self_ne_opponent c (side.symm.trans (by assumption))).elim
    | none =>
      change ((s.position.sideToMove == c.opponent && !(choices rule s.position).isEmpty) &&
        (choices rule s.position).all _) = true at branch
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at branch
      obtain ⟨⟨side, someMove⟩, all⟩ := branch
      have existsMove : ∃ a, a ∈ choices rule s.position := by
        cases eq : choices rule s.position with
        | nil => simp [eq] at someMove
        | cons a _ => exact ⟨a, .head _⟩
      obtain ⟨a, mem⟩ := existsMove
      have live := (next a (mem_choices.mp mem).1 (all a mem)).1
      refine ⟨live.not_deadPosition, fun safe => ?_⟩
      cases safe with
      | terminal done => exact (live ⟨_, done⟩).elim
      | oppTurn _ turn => exact (Color.self_ne_opponent _ (side.symm.trans turn)).elim
      | ownDrawNow _ _ _ claim => exact ((u.noClaim early).1 claim).elim
      | ownDrawWithMove _ _ _ _ claim => exact ((u.noClaim early).2 _ claim).elim
      | @ownMove _ d _ _ pick legal rest =>
        cases eq : rule s.position d with
        | false => exact .now live side ⟨a, mem_choices.mp mem⟩ pick legal eq
        | true =>
          have pass := all d (mem_choices.mpr ⟨legal, eq⟩)
          exact .defend live side pick legal eq ((next d legal pass).2 rest)

theorem must_break (ok : test c rule script initialState = true)
    (safe : ForcesAtLeastDraw c.opponent f initialState) : Breaks c rule f script initialState := by
  have u : Unique initialState := by
    intro key
    simp only [initialState, List.count_cons, List.count_nil]
    split <;> decide
  exact (checked u ok).2 safe

/-- An observable prefix of the defense, ending just before its
    noncompliant move. -/
theorem Breaks.find (h : Breaks c rule f script s) :
    ∃ ms : List Move, ms.length < script.length ∧ LegalLine s ms ∧
      OpeningCertificate.Permits c.opponent f s ms ∧
      let t := ms.foldl stepState s
      Ongoing t ∧ t.position.sideToMove = c.opponent ∧
      (∃ a, IsLegalMove t.position a ∧ rule t.position a = true) ∧
      ∃ m, f t = .move m ∧ IsLegalMove t.position m ∧ rule t.position m = false := by
  induction h with
  | now live side allowed chosen legal bad =>
    exact ⟨[], Nat.zero_lt_succ _, trivial, trivial, live, side, allowed, _, chosen, legal, bad⟩
  | defend live _ chosen legal _ _ ih =>
    obtain ⟨ms, len, line, own, rest⟩ := ih
    exact ⟨_ :: ms, Nat.succ_lt_succ len, ⟨⟨live, legal⟩, line⟩, ⟨fun _ => chosen, own⟩, rest⟩
  | attack live side legal _ ih =>
    obtain ⟨ms, len, line, own, rest⟩ := ih
    exact ⟨_ :: ms, Nat.succ_lt_succ len, ⟨⟨live, legal⟩, line⟩,
      ⟨fun turn => (Color.self_ne_opponent c (side.symm.trans turn)).elim, own⟩, rest⟩

end SolveChess.Contact
