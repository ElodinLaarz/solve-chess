import SolveChess.Shelter.Pattern

/-! # How an attack changes the shelter

A preceding knight move clears the en passant target. A castle only
changes the far back rank. In every other case we can erase the moving
piece and reason about a single arrival, including any promotion.
-/

namespace SolveChess.Shelter

open Fast Square

variable {p : Position} {m : Move} {c : Color} {X : Mask} {k : PieceKind}

def arrival (m : Move) (k : PieceKind) : PieceKind :=
  match m.promotion with
  | some pk => pk.toPieceKind
  | none => k

theorem source (side : p.sideToMove = c) (legal : IsLegalMove p m) :
    ∃ k, p.board m.fromSq = some ⟨c, k⟩ := by
  have h := legal.1.2.2
  cases eq : p.board m.fromSq with
  | none => simp [eq] at h
  | some x =>
    simp only [eq] at h
    exact ⟨x.kind, by rw [← h.1.trans side]⟩

theorem ordinary (side : p.sideToMove = c) (ep : p.enPassant = none)
    (legal : IsLegalMove p m) (src : p.board m.fromSq = some ⟨c, k⟩)
    (normal : ¬ IsCastleMove p m) :
    (applyMove p m).board =
      (p.board.set m.fromSq none).set m.toSq (some ⟨c, arrival m k⟩) := by
  apply applyBoard_normal src
  · rintro ⟨rfl, dist⟩
    rcases (pseudo_king_iff src side.symm rfl).mp legal.1 with ⟨_, mem, _⟩ | castle
    · have near := (mem_kingSquares.mp mem).2.1
      omega
    · contradiction
  · rintro ⟨rfl, dist, empty⟩
    have pawn := legal.1.2.2
    simp only [src] at pawn
    have step : IsPseudoLegalPawnMove p m := pawn.2
    rcases step.2.2 with ⟨df, _⟩ | ⟨df, _⟩ | ⟨_, _, target⟩ | enPassant
    · simp [df] at dist
    · simp [df] at dist
    · simp [empty] at target
    · have impossible := enPassant.2.2.2.2.1
      simp [ep] at impossible

/-- A move to an occupied square must use the moving piece's attack
    geometry. A knight that makes such a move cannot promote. -/
theorem capture (side : p.sideToMove = c) (legal : IsLegalMove p m)
    (src : p.board m.fromSq = some ⟨c, k⟩) (occupied : p.board m.toSq ≠ none) :
    PieceAttacks p.board ⟨c, k⟩ m.fromSq m.toSq ∧ (k = .knight → m.promotion = none) := by
  have h := legal.1.2.2
  simp only [src] at h
  obtain ⟨_, h⟩ := h
  cases k with
  | king =>
    rcases h with ⟨_, hit⟩ | castle
    · exact ⟨hit, by simp⟩
    · exact (occupied (castle_facts castle).2).elim
  | pawn =>
    have step : IsPseudoLegalPawnMove p m := h
    rcases step.2.2 with ⟨_, _, void⟩ | ⟨_, _, _, _, void⟩ | ⟨df, dr, _⟩ | enPassant
    · contradiction
    · contradiction
    · rw [side] at dr
      exact ⟨⟨legal.1.1, df, dr⟩, by simp⟩
    · exact (occupied enPassant.2.2.2.1).elim
  | _ => exact ⟨h.2, fun _ => h.1⟩

theorem castle (fit : Fits c p.board X) (loc : Located c p.board)
    (side : p.sideToMove = c) (move : IsCastleMove p m)
    (free : ∀ s : Square, s.rank = pawnPromoRank c.opponent → X s = .free) :
    Fits c (applyMove p m).board X ∧ Located c (applyMove p m).board := by
  have step {u v w z : Square} (hu : u.rank = pawnPromoRank c.opponent)
      (hv : v.rank = pawnPromoRank c.opponent) (hw : w.rank = pawnPromoRank c.opponent)
      (hz : z.rank = pawnPromoRank c.opponent) :
      let b := (((p.board.set u none).set v (some ⟨c, .king⟩)).set w none).set z
        (some ⟨c, .rook⟩)
      Fits c b X ∧ Located c b := by
    constructor
    · exact (((fit.set (by rw [free _ hu]; rfl)).set (by rw [free _ hv]; rfl)).set
        (by rw [free _ hw]; rfl)).set (by rw [free _ hz]; rfl)
    · exact (((loc.set _ (by simp)).set _ (by simp)).set _ (by simp)).set _ (by simp)
  have king : p.board m.fromSq = some ⟨c, .king⟩ := by
    have opts := move.2
    rw [side] at opts
    cases c <;> rcases opts with ⟨rights, hf, _⟩ | ⟨rights, hf, _⟩ <;>
      simp only [effectiveCastling, decide_eq_true_eq] at rights <;>
      rw [hf] <;> exact rights.2.1
  change Fits c (applyBoard _ _) X ∧ Located c (applyBoard _ _)
  simp only [applyBoard, king]
  have opts := move.2
  rw [side] at opts
  cases c <;> rcases opts with ⟨_, hf, ht, _⟩ | ⟨_, hf, ht, _⟩ <;>
    rw [hf, ht] <;> exact step rfl rfl rfl rfl

end SolveChess.Shelter
