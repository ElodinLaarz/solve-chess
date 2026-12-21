import SolveChess.Basic

namespace SolveChess.Reflect.Split.Develop.CheckIO

/-- Decode UCI notation. Legality is checked against the actual position. -/
def readMove (s : String) : IO Move := do
  let a :: b :: c :: d :: rest := s.toList | throw (IO.userError "Short move")
  let coord (base ch : Char) : IO (Fin 8) := do
    if h : base ≤ ch ∧ ch.toNat - base.toNat < 8 then return ⟨_, h.2⟩
    throw (IO.userError s!"Bad coordinate in {s}")
  let promotion ← match rest with
    | [] => pure none
    | ['q'] => pure (some PromotionPiece.queen)
    | ['r'] => pure (some PromotionPiece.rook)
    | ['b'] => pure (some PromotionPiece.bishop)
    | ['n'] => pure (some PromotionPiece.knight)
    | _ => throw (IO.userError s!"Bad promotion in {s}")
  return ⟨⟨← coord 'a' a, ← coord '1' b⟩, ⟨← coord 'a' c, ← coord '1' d⟩, promotion⟩

end SolveChess.Reflect.Split.Develop.CheckIO
