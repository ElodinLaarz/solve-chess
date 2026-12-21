import SolveChess.Shelter.Pattern

/-! # Turning the checked geometry into legal recaptures -/

namespace SolveChess.Shelter

open Fast Horizon Frozen

variable {c : Color} {b : Board} {X : Mask} {p : Position} {s t : Square} {k j : PieceKind}

private theorem canTake.attacks (ok : canTake c X s t k) (board : Board) :
    PieceAttacks board ⟨c.opponent, k⟩ s t := by
  obtain ⟨_, _, _, clear, hit, _⟩ := ok
  have path (ne : k ≠ .knight) : PathClear board s t := by
    simp [pathClear_iff, clear ne]
  cases k <;> simp only [PieceAttacks] at hit ⊢ <;>
    first | exact hit | exact ⟨hit.1, hit.2.1, path (by decide)⟩

private theorem canTake.pseudo (ok : canTake c X s t k)
    (side : p.sideToMove = c.opponent) (src : p.board s = some ⟨c.opponent, k⟩)
    (dst : p.board t = some ⟨c, j⟩) (enemy : j ≠ .king) :
    IsPseudoLegalMove p ⟨s, t, none⟩ := by
  have strike := ok.attacks p.board
  have promo := ok.2.2.1
  have ne := ok.2.1
  simp only [IsPseudoLegalMove, dst, src, side, Color.opponent_opponent, true_and]
  refine ⟨strike.1, enemy, ?_⟩
  cases k with
  | king => contradiction
  | pawn =>
    simp only [PieceAttacks] at strike
    simp only [IsPseudoLegalPawnMove, src, side, promo rfl, Option.isSome_none,
      Bool.false_eq_true, iff_self, true_and]
    exact .inr (.inr (.inl ⟨strike.2.1, strike.2.2, by simp [dst, enemy]⟩))
  | _ => exact strike

/-- A recapture replaces the attacker on the destination. The board
    before the attacker arrived already has the attacker's source erased. -/
theorem canTake.legal (ok : canTake c X s t k) (fit : Fits c b X) (loc : Located c b)
    (side : p.sideToMove = c.opponent) (update : p.board = b.set t (some ⟨c, j⟩))
    (legal : ¬ InCheck p.board c) : IsLegalMove p ⟨s, t, none⟩ := by
  have strike := ok.attacks p.board
  have src : p.board s = some ⟨c.opponent, k⟩ := by
    rw [update, Board.set_ne _ _ strike.1]
    exact fit.fixed ok.1
  have dst : p.board t = some ⟨c, j⟩ := by rw [update, Board.set_same]
  have enemy : j ≠ .king := by
    rintro rfl
    exact legal ⟨t, dst, s, by rw [src]; exact ⟨rfl, strike⟩⟩
  have ne := ok.2.1
  have after : (applyMove p ⟨s, t, none⟩).board =
      (b.set s none).set t (some ⟨c.opponent, k⟩) := by
    change applyBoard p.board ⟨s, t, none⟩ = _
    rw [applyBoard_normal src (by simp [ne]) (by simp [dst]), update]
    apply Board.ext
    intro u
    by_cases eq : u = t
    · simp [eq]
    rw [Board.set_ne _ _ eq, Board.set_ne _ _ eq]
    by_cases e : u = s
    · simp [e]
    rw [Board.set_ne _ _ e, Board.set_ne _ _ e, Board.set_ne _ _ eq]
  refine ⟨ok.pseudo side src dst enemy, ?_⟩
  rw [after, side]
  exact ((fit.put s none).put t _).safe
    ((loc.set s (by simp)).set t (by simp [ne])) ok.2.2.2.2.2

theorem canTake.reply (ok : canTake c X s t k) (fit : Fits c b X) (loc : Located c b)
    (side : p.sideToMove = c.opponent) (update : p.board = b.set t (some ⟨c, j⟩))
    (legal : ¬ InCheck p.board c) : ¬ Mate c p :=
  fun mate => mate.1.2 ⟨_, ok.legal fit loc side update legal⟩

theorem flank_legal (fit : Fits c p.board (ready c)) (loc : Located c p.board)
    (side : p.sideToMove = c.opponent) :
    IsLegalMove p (flank c) ∧ Fits c (applyMove p (flank c)).board (shelter c) ∧
    Located c (applyMove p (flank c)).board ∧ (applyMove p (flank c)).enPassant = none := by
  have src : p.board (flank c).fromSq = some ⟨c.opponent, .knight⟩ :=
    fit.fixed (by cases c <;> rfl)
  have target : targetOK p.board c.opponent (flank c).toSq = true := by
    have ok := fit (flank c).toSq
    rw [show ready c (flank c).toSq = .landing by cases c <;> rfl] at ok
    rw [targetOK_iff]
    cases eq : p.board (flank c).toSq <;> simp_all [Cell.accepts]
  have prom : (flank c).promotion = none := by cases c <;> rfl
  have attack : PieceAttacks p.board ⟨c.opponent, .knight⟩ (flank c).fromSq (flank c).toSq := by
    simp only [PieceAttacks]
    cases c <;> decide +kernel
  have pseudo : IsPseudoLegalMove p (flank c) := by
    rw [targetOK_iff] at target
    refine ⟨attack.1, by rw [side]; exact target, ?_⟩
    simp only [src, side]
    exact ⟨trivial, prom, attack⟩
  have eq : (applyMove p (flank c)).board =
      (p.board.set (flank c).fromSq none).set (flank c).toSq
        (some ⟨c.opponent, .knight⟩) := by
    change applyBoard _ _ = _
    rw [applyBoard_normal src (by simp) (by simp), prom]
  have placed : Fits c (applyMove p (flank c)).board (shelter c) := by
    rw [eq]
    exact (fit.put _ _).put _ _
  have homeKing : Located c (applyMove p (flank c)).board := by
    rw [eq]
    exact (loc.set _ (by simp)).set _ (by simp)
  exact ⟨⟨pseudo, by rw [side]; exact placed.safe homeKing (sheltered c)⟩,
    placed, homeKing, by simp [applyMove, src]⟩

end SolveChess.Shelter
