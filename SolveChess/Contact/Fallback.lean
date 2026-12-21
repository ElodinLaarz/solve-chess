import SolveChess.Contact.Trap

/-! # Which quiet move can a sequence of repairs select? -/

namespace SolveChess.Contact

variable {c : Color} {p : Position} {d : Move} {h g : Hint}

def fallback (c : Color) (p : Position) : Option Move :=
  (fastLegalMoves p).find? fun m => active c (applyMove p m)

private theorem use_fallback (first : fallback c p = some d) (proposal : h p = d) :
    prefer c h p = d := by
  unfold fallback at first
  have hit := List.find?_some first
  exact prefer_hint proposal ((mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some first))
    (.inr (active_iff.mp hit))

/-- A repair can only keep the previous choice, take something, or
    use the first move that keeps the position inside. -/
theorem Revision.options (edits : Revision c h g) (onBoard : Active c p)
    (turn : p.sideToMove = c.opponent) (take : isCapture p (prefer c h p) = true)
    (first : fallback c p = some d) :
    isCapture p (prefer c g p) = true ∨ prefer c g p = d := by
  induction edits with
  | base => exact .inl take
  | @step g bad _ _ ih =>
    by_cases trigger : (isCapture p (prefer c g p) && bad (applyMove p (prefer c g p))) = true
    · cases hit : (fastLegalMoves p).find? (takeIf bad p) with
      | some a =>
        have leg := (mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some hit)
        have test := List.find?_some hit
        have cap := ((Bool.and_eq_true _ _).mp test).1
        have prop : repair c bad g p = a := by simp only [repair, trigger, if_true, hit]
        left
        rwa [prefer_hint prop leg (.inl cap)]
      | none =>
        right
        apply use_fallback first
        unfold fallback at first
        simp only [repair, trigger, if_true, hit, first, Option.getD_some]
    · have prev : repair c bad g p = prefer c g p := if_neg trigger
      have leg := onBoard.preferred turn g
      rcases ih with cap | chosen
      · left
        rwa [prefer_hint prev leg (.inl cap)]
      · exact .inr (use_fallback first (prev.trans chosen))

/-- With no capture avoiding mate, applying one more immediate-mate
    test forces this same fallback after every such revision. -/
theorem Revision.forced (edits : Revision c h g) (onBoard : Active c p)
    (turn : p.sideToMove = c.opponent) (take : isCapture p (prefer c h p) = true)
    (first : fallback c p = some d) (noneLeft : escapes c p = []) :
    prefer c (parry c g) p = d := by
  apply use_fallback first
  have noneFound : (fastLegalMoves p).find? (takeIf (mateNext c) p) = none := by
    rw [← List.head?_filter, ← escapes, noneLeft]
    rfl
  unfold parry repair
  dsimp only
  split
  · unfold fallback at first
    simp [noneFound, first]
  · rename_i no
    refine (edits.options onBoard turn take first).resolve_left ?_
    intro cap
    have misses := List.find?_eq_none.mp noneFound _ ((mem_fastLegalMoves_iff _ _).mpr
      (onBoard.preferred turn g))
    simp [takeIf, cap] at misses no
    exact Bool.false_ne_true (no.symm.trans misses)

end SolveChess.Contact
