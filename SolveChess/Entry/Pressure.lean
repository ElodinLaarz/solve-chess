import SolveChess.Entry.Watch

/-! # Deviating from the formation before any capture

A defender may suggest any move. Accept it if it is legal and
every legal reply allows a capture. A stalemate or checkmate of
the attacker also ends the obligation.
-/

namespace SolveChess.Entry

open Contact Horizon Square

variable {c : Color} {p : Position} {m : Move}

def available (p : Position) : Bool := (fastLegalMoves p).any (isCapture p)

theorem available_iff : available p = true ↔ HasCapture p := by
  simp only [available, List.any_eq_true, mem_fastLegalMoves_iff, HasCapture]

def pressure (p : Position) (m : Move) : Bool :=
  okMove p m && (fastLegalMoves (applyMove p m)).all fun a =>
    available (applyMove (applyMove p m) a)

theorem pressure_iff : pressure p m = true ↔ IsLegalMove p m ∧
    ∀ a, IsLegalMove (applyMove p m) a → HasCapture (applyMove (applyMove p m) a) := by
  simp only [pressure, Bool.and_eq_true, List.all_eq_true, mem_fastLegalMoves_iff, available_iff]
  exact and_congr ⟨legal_ok, fun leg => by
    simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Fast.fastInCheck_iff,
      Bool.not_eq_true', ← Bool.not_eq_true]
    exact leg⟩ Iff.rfl

def choose (c : Color) (h : Hint) (p : Position) : Move :=
  if pressure p (h p) then h p else plan c p

theorem Watch.choose (ok : Watch c p) (turn : p.sideToMove = c.opponent)
    (no : ¬ HasCapture p) (h : Hint) :
    IsLegalMove p (choose c h p) ∧ Watch c (applyMove p (choose c h p)) := by
  obtain ⟨full, usual⟩ := ok.reply turn no
  unfold Entry.choose
  split
  · rename_i yes
    obtain ⟨leg, next⟩ := pressure_iff.mp yes
    have same := keep_moving leg
    rw [turn] at same
    exact ⟨leg, .approach (by simp [applyMove, turn]) (same.symm ▸ full)
      fun a legal => .take (by simp [applyMove, turn]) (next a legal)⟩
  · exact usual

def center (c : Color) : Hint := fun _ =>
  if c = .white then ⟨d7, d5, none⟩ else ⟨d2, d4, none⟩

end SolveChess.Entry
