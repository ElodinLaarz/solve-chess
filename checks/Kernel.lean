import SolveChess.Solution
import PlanChecks

/-! Proof experiments for PLAN.md. Run after `lake build planChecks` and `lake build`.
    Use `lake env lean -j1 --profile checks/Kernel.lean` to time individual declarations. -/

open SolveChess SolveChess.Square
namespace PlanChecks

/-- Closure under the defender's chosen move and every opponent move suffices
    for all clocks and histories. The terminal split is confined to the proof. -/
theorem safe {c : Color} (inside : Position → Prop) (choose : Position → Move)
    (safeKing : ∀ p, inside p → p.sideToMove = c → ¬ IsCheckmate p)
    (own : ∀ p, inside p → p.sideToMove = c → HasLegalMove p →
      IsLegalMove p (choose p) ∧ inside (applyMove p (choose p)))
    (other : ∀ p, inside p → p.sideToMove ≠ c → ∀ m, IsLegalMove p m → inside (applyMove p m))
    (s : GameState) (hs : inside s.position) :
    ForcesAtLeastDraw c (fun t => .move (choose t.position)) s := by
  by_cases terminal : ∃ o, AutomaticOutcome s o
  · obtain ⟨o, ho⟩ := terminal
    refine .terminal ho ?_
    cases ho with
    | checkmate mate =>
      have h : s.position.sideToMove ≠ c := fun side => safeKing _ hs side mate
      have eq : s.position.sideToMove.opponent = c := by
        cases he : s.position.sideToMove <;> cases c <;> simp_all [Color.opponent]
      exact .inl (congrArg winnerOf eq)
    | _ => exact .inr rfl
  have live : Ongoing s := terminal
  have step (m : Move) (hm : IsLegalMove s.position m) (next : inside (applyMove s.position m)) :=
    safe inside choose safeKing own other (stepState s m) next
  by_cases turn : s.position.sideToMove = c
  · obtain ⟨hm, next⟩ := own _ hs turn live.hasLegalMove
    exact .ownMove live turn rfl hm (step _ hm next)
  · have side : s.position.sideToMove = c.opponent := by
      cases he : s.position.sideToMove <;> cases c <;> simp_all [Color.opponent]
    exact .oppTurn live side (fun _ => .inr rfl) (fun _ _ _ => .inr rfl)
      (fun m hm => step m hm (other _ hs turn m hm))
termination_by stateMeasure s
decreasing_by exact stateMeasure_lt_of_ongoing live hm

-- Measure these separately. The first two check identical propositions.
theorem countDefault : (legalMoves root).length = 27 := by decide
theorem countKernel : (legalMoves root).length = 27 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem declarationsKernel :
    ∀ m ∈ legalMoves root, declaration (stepState (fresh root 98) m) = true := by
  decide +kernel

-- A player who can claim immediately might still prefer to play for mate.
theorem claimOrMate :
    let t := stepState (stepState (fresh root 98) qc7) ka8
    CanClaimDrawNow t ∧ IsLegalAction t (.move ⟨c7, b7, none⟩) ∧
      IsCheckmate (stepState t ⟨c7, b7, none⟩).position := by
  intro t
  have hm : IsLegalMove t.position ⟨c7, b7, none⟩ := by decide
  have mate : IsCheckmate (stepState t ⟨c7, b7, none⟩).position := by decide
  have live : Ongoing t := .of_legalMove hm
    (fun dead => not_checkmate_of_deadPosition dead mate)
    (Nat.lt_of_le_of_lt List.count_le_length (by decide)) (by decide)
  exact ⟨by decide, ⟨live, hm⟩, mate⟩

end PlanChecks
