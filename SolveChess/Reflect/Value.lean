import SolveChess.Reflect.Match

/-! # Equality of game values from equality of winning tests -/

namespace SolveChess.Reflect.Split

theorem sameValue {a b : GameState}
    (same : ∀ c, Frozen.test a c = true ↔ Frozen.test b c = true) :
    ∀ o, HasValue a o ↔ HasValue b o := by
  have w : HasValue a .whiteWins ↔ HasValue b .whiteWins := by
    simpa only [Frozen.test_iff] using same .white
  have k : HasValue a .blackWins ↔ HasValue b .blackWins := by
    simpa only [Frozen.test_iff] using same .black
  intro o
  cases o with
  | whiteWins => exact w
  | blackWins => exact k
  | draw =>
    constructor
    · intro da
      obtain ⟨o, ho, _⟩ := exists_unique_gameValue b
      cases o with
      | whiteWins => cases da.unique (w.mpr ho)
      | blackWins => cases da.unique (k.mpr ho)
      | draw => exact ho
    · intro db
      obtain ⟨o, ho, _⟩ := exists_unique_gameValue a
      cases o with
      | whiteWins => cases db.unique (w.mp ho)
      | blackWins => cases db.unique (k.mp ho)
      | draw => exact ho


end SolveChess.Reflect.Split
