import SolveChess.Reflect.Rejoin

/-! # Can the defender prevent a promotion on the next move?

This is a tactical test applied to an outstanding request. The reply
that passes the test need not be a full-game defense. Its availability
is preserved by reflection and by equality of position keys.
-/

namespace SolveChess.Reflect.Split.Develop.Intercept

open Bounds Horizon OpeningCertificate

def NoPromotion (p : Position) : Prop :=
  ∀ a, IsLegalMove p a → a.promotion = none

def CanPrevent (p : Position) : Prop :=
  ∃ d, IsLegalMove p d ∧ NoPromotion (applyMove p d)

def stops (p : Position) : Bool :=
  (fastLegalMoves p).all fun a => a.promotion.isNone

def prevent (p : Position) : Bool :=
  (fastLegalMoves p).any fun d => stops (applyMove p d)

variable {p q : Position}

theorem stops_iff : stops p = true ↔ NoPromotion p := by
  simp only [stops, NoPromotion, List.all_eq_true, mem_fastLegalMoves_iff, Option.isNone_iff_eq_none]

theorem prevent_iff : prevent p = true ↔ CanPrevent p := by
  simp only [prevent, CanPrevent, List.any_eq_true, mem_fastLegalMoves_iff, stops_iff]

theorem mirror (ok : CanPrevent p) : CanPrevent (pos p) := by
  obtain ⟨d, leg, after⟩ := ok
  refine ⟨move d, legal.mpr leg, ?_⟩
  rw [apply_move]
  intro a can
  exact after (move a) (legal.mp (by simpa))

theorem same (eq : positionKey p = positionKey q) (ok : CanPrevent p) : CanPrevent q := by
  obtain ⟨d, leg, after⟩ := ok
  refine ⟨d, (isLegalMove_iff_of_positionKey_eq eq d).mp leg, ?_⟩
  rw [← applyMove_eq_of_positionKey_eq eq]
  exact after

theorem both {e : Bounds.Entry} {a : Move} {ms : List Move}
    (fresh : Reuse.pair e a ms = true) (pass : prevent e.position = true) :
    CanPrevent (endOf (directLine 4 a ms)).position ∧
    CanPrevent (endOf (splitLine 4 a ms)).position := by
  have paired := Reuse.paired fresh
  simp only [pairOK, Bool.and_eq_true, sameKey_iff] at paired
  have can := prevent_iff.mp pass
  refine ⟨same paired.1.1.1.1.2.symm can, ?_⟩
  simpa only [pos_pos] using mirror (same paired.2.symm can)

end SolveChess.Reflect.Split.Develop.Intercept
