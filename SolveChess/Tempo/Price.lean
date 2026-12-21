import SolveChess.Tempo.Cost

/-! # A counterstrategy for any player seeking the first capture

Before the third turn there are no captures for that player.
On the third turn each legal capture allows a particular reply
that removes the capturing piece on its destination.
-/

namespace SolveChess.Tempo.Price

open Contact Entry Horizon

variable {c : Color} {p : Position} {m first : Move} {second : List Move}

def Sacrifice (p : Position) (m : Move) : Prop :=
  let c := p.sideToMove
  let q := applyMove p m
  p.board m.toSq = some ⟨c.opponent, .pawn⟩ ∧
  (∃ k ∈ [PieceKind.knight, .bishop, .queen],
    p.board m.fromSq = some ⟨c, k⟩ ∧ q.board m.toSq = some ⟨c, k⟩) ∧
  ∃ a, IsLegalMove q a ∧ isCapture q a = true ∧ a.toSq = m.toSq

/-- Here c is the side trying to capture. In the intervening plies
    its opponent plays only quiet moves. -/
def Restricts (c : Color) : Nat → Position → Prop
  | 0, p => p.sideToMove = c ∧
      ∀ d, IsLegalMove p d → isCapture p d = true → Sacrifice p d
  | n+1, p =>
    if p.sideToMove = c then
      ¬ HasCapture p ∧ ∀ m, IsLegalMove p m → Restricts c n (applyMove p m)
    else ∃ a, IsLegalMove p a ∧ isCapture p a = false ∧ Restricts c n (applyMove p a)

private theorem checked (leg : IsLegalMove p m) : okMove p m = true := by
  simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, Fast.fastInCheck_iff]
  exact leg

private theorem quiet_sound (ok : quiet p = true) : ¬ HasCapture p := by
  rintro ⟨a, leg, cap⟩
  have no := List.all_eq_true.mp ok a (attacks_complete leg)
  simp [checked leg, cap] at no

theorem cost (ok : onlyTrades p = true) (leg : IsLegalMove p m)
    (cap : isCapture p m = true) : Sacrifice p m := by
  have yes := List.all_eq_true.mp ok m (attacks_complete leg)
  simp only [checked leg, cap, Bool.not_true, Bool.false_or, Bool.or_false, trade,
    Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at yes
  obtain ⟨⟨pawn, piece⟩, a, _, ⟨same, take⟩, legal⟩ := yes
  exact ⟨pawn, piece, a, legal_ok legal, take, same⟩

private theorem works {f : Position → Bool} (h : answer p m f = true) :
    IsLegalMove p m ∧ isCapture p m = false ∧ f (applyMove p m) = true := by
  simp only [answer, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨legal_ok h.1.2, h.1.1, h.2⟩

theorem sound (turn : p.sideToMove = c) (ok : test p first second = true) :
    Restricts c 4 p := by
  rw [Restricts, if_pos turn]
  obtain ⟨no, all⟩ := (Bool.and_eq_true _ _).mp ok
  refine ⟨quiet_sound no, fun m leg => ?_⟩
  have one := List.all_eq_true.mp all m (attacks_complete leg)
  simp only [checked leg, Bool.not_true, Bool.or_false] at one
  obtain ⟨legal, quietFirst, next⟩ := works one
  obtain ⟨none, replies⟩ := (Bool.and_eq_true _ _).mp next
  rw [Restricts, if_neg (by simp [applyMove, turn])]
  refine ⟨_, legal, quietFirst, ?_⟩
  rw [Restricts, if_pos (by simp [applyMove, turn])]
  refine ⟨quiet_sound none, fun d move => ?_⟩
  have two := List.all_eq_true.mp replies d (attacks_complete move)
  simp only [reply, checked move, Bool.not_true, Bool.or_false, List.any_eq_true] at two
  obtain ⟨a, _, chosen⟩ := two
  obtain ⟨legalA, quietA, final⟩ := works chosen
  rw [Restricts, if_neg (by simp [applyMove, turn])]
  refine ⟨_, legalA, quietA, ?_⟩
  rw [Restricts]
  exact ⟨by simp [applyMove, turn], fun _ leg take => cost final leg take⟩

end SolveChess.Tempo.Price
