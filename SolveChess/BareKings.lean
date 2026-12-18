import SolveChess.Rules

/-! # A terminal case for defensive certificates -/

namespace SolveChess

/-- No pieces except kings and neither side in check. This predicate is
    sufficient for a dead position even on boards supplied without a history. -/
def OnlyNonAdjacentKings (b : Board) : Prop :=
  (∀ sq p, b sq = some p → p.kind = .king) ∧
  ¬ InCheck b .white ∧ ¬ InCheck b .black

instance (b : Board) : Decidable (OnlyNonAdjacentKings b) := by
  haveI : Decidable (∀ sq p, b sq = some p → p.kind = .king) := by
    apply decidable_of_iff (∀ sq, (b sq).all (fun p => p.kind == .king) = true)
    apply forall_congr'
    intro sq
    cases b sq <;> simp
  unfold OnlyNonAdjacentKings
  infer_instance

private theorem kingAttacks_symm (b : Board) (c₁ c₂ : Color) (s₁ s₂ : Square) :
    PieceAttacks b ⟨c₁, .king⟩ s₁ s₂ → PieceAttacks b ⟨c₂, .king⟩ s₂ s₁ := by
  rintro ⟨hne, hdf, hdr⟩
  refine ⟨Ne.symm hne, ?_, ?_⟩ <;> simp only [Square.fileDiff, Square.rankDiff] at hdf hdr ⊢ <;> omega

theorem OnlyNonAdjacentKings.step {pos : Position} {m : Move}
    (hinv : OnlyNonAdjacentKings pos.board) (hleg : IsLegalMove pos m) :
    OnlyNonAdjacentKings (applyMove pos m).board := by
  rcases hinv with ⟨honly, _, _⟩
  rcases hleg with ⟨hpseudo, hnochk⟩
  rcases hpseudo with ⟨hne, _, hfromSpec⟩
  cases hfrom : pos.board m.fromSq with
  | none => simp [hfrom] at hfromSpec
  | some piece =>
    simp only [hfrom] at hfromSpec
    rcases hfromSpec with ⟨hcol, hkindSpec⟩
    have hpk : piece.kind = .king := honly m.fromSq piece hfrom
    simp only [hpk] at hkindSpec
    have hnotCastle : ¬ IsCastleMove pos m := by
      rintro ⟨_, hcases⟩
      cases hs : pos.sideToMove <;>
        simp only [hs, effectiveCastling, decide_eq_true_eq] at hcases <;>
        rcases hcases with ⟨⟨_, _, hr⟩, _⟩ | ⟨⟨_, _, hr⟩, _⟩ <;>
        exact absurd (honly _ _ hr) (by decide)
    have hnorm : m.promotion = none ∧ PieceAttacks pos.board piece m.fromSq m.toSq :=
      hkindSpec.resolve_right hnotCastle
    have hnotDiff2 : (Square.fileDiff m.fromSq m.toSq).natAbs ≠ 2 := by
      intro h2
      have h1 := hnorm.2
      simp only [PieceAttacks, hpk] at h1
      omega
    have hboard : (applyMove pos m).board =
        (pos.board.set m.fromSq none).set m.toSq (some piece) := by
      unfold applyMove applyBoard
      rw [hfrom]
      cases piece
      simp_all
    have honly' : ∀ sq p, (applyMove pos m).board sq = some p → p.kind = .king := by
      intro sq p hsq
      rw [hboard] at hsq
      by_cases h1 : sq = m.toSq
      · subst h1
        rw [Board.set_same] at hsq
        injection hsq with hp
        rw [← hp]
        exact hpk
      · rw [Board.set_ne _ _ h1] at hsq
        by_cases h2 : sq = m.fromSq
        · subst h2; rw [Board.set_same] at hsq; contradiction
        · rw [Board.set_ne _ _ h2] at hsq
          exact honly sq p hsq
    have hnochk_opp : ¬ InCheck (applyMove pos m).board pos.sideToMove.opponent := by
      rintro ⟨sqOpp, hsqOpp, ⟨sqSelf, hsqSelf⟩⟩
      cases hval : (applyMove pos m).board sqSelf with
      | none => simp [hval] at hsqSelf
      | some pSelf =>
        simp only [hval, Color.opponent_opponent] at hsqSelf
        rcases hsqSelf with ⟨hpcol, hpatt⟩
        have hpkSelf : pSelf.kind = .king := honly' sqSelf pSelf hval
        have hpeq : pSelf = ⟨pos.sideToMove, .king⟩ := by
          cases pSelf; simp_all
        rw [hpeq] at hpatt hval
        apply hnochk
        refine ⟨sqSelf, hval, ⟨sqOpp, ?_⟩⟩
        rw [hsqOpp]
        exact ⟨rfl, kingAttacks_symm _ _ _ _ _ hpatt⟩
    refine ⟨honly', ?_, ?_⟩
    · cases hs : pos.sideToMove
      · simpa [hs] using hnochk
      · simpa [hs, Color.opponent] using hnochk_opp
    · cases hs : pos.sideToMove
      · simpa [hs, Color.opponent] using hnochk_opp
      · simpa [hs] using hnochk

private theorem onlyNonAdjacentKings_reachable {p q : Position}
    (hinv : OnlyNonAdjacentKings p.board) (hreach : LegalReachable p q) :
    OnlyNonAdjacentKings q.board := by
  induction hreach with
  | refl _ => exact hinv
  | step m hleg _ ih => exact ih (hinv.step hleg)

/-- Once only nonadjacent kings remain, no legal continuation leads to mate. -/
theorem OnlyNonAdjacentKings.dead {p : Position}
    (h : OnlyNonAdjacentKings p.board) : IsDeadPosition p := by
  rintro ⟨q, hreach, ⟨hchk, _⟩⟩
  rcases onlyNonAdjacentKings_reachable h hreach with ⟨_, hnw, hnb⟩
  cases hs : q.sideToMove
  · rw [hs] at hchk; exact hnw hchk
  · rw [hs] at hchk; exact hnb hchk

end SolveChess
