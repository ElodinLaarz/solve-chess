import SolveChess.Game

/-!
# Finite Termination of 2023 FIDE Chess

Every legal chess game terminates in finitely many moves because:
- Each capture strictly decreases the number of pieces on the board.
- Each pawn move strictly advances a pawn toward its promotion rank (or promotes it
  to a non-pawn), while no new pawns are ever created.
- Every other move leaves piece counts and pawn positions unchanged while
  incrementing `halfMoveClock` toward the automatic 75-move draw limit (`150` plies).

We combine these into a single natural-number measure `stateMeasure : GameState → Nat`
and prove that every legal move from any state with `halfMoveClock < 150` (in particular,
every `Ongoing` state) strictly decreases `stateMeasure`.
-/

namespace SolveChess

/-- Potential weight of a square's contents:
    - empty square: `0`
    - non-pawn piece: `1`
    - pawn: `1` plus the number of ranks remaining until its promotion rank. -/
def squareWeight (sq : Square) : Option Piece → Nat
  | none => 0
  | some p =>
    1 + match p.kind with
        | .pawn =>
          match p.color with
          | .white => 7 - sq.rank.val
          | .black => sq.rank.val
        | _ => 0

/-- Total board potential summed over all 64 squares. -/
def boardPotential (b : Board) : Nat :=
  (Square.all.map fun sq => squareWeight sq (b sq)).sum

/-- Well-founded termination measure for chess game states. -/
def stateMeasure (s : GameState) : Nat :=
  boardPotential s.position.board * 151 + (150 - s.halfMoveClock)

/-! ## Sum-Update Lemmas for `Board.set` -/

private theorem sum_map_set_not_mem (l : List Square) (b : Board) (sq : Square) (v : Option Piece)
    (hnot : sq ∉ l) :
    (l.map fun s => squareWeight s ((b.set sq v) s)).sum =
    (l.map fun s => squareWeight s (b s)).sum := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    have hne : hd ≠ sq := fun heq => hnot (by simp [heq])
    have hnot_tl : sq ∉ tl := fun hmem => hnot (by simp [hmem])
    simp only [List.map_cons, List.sum_cons, Board.set_ne b v hne, ih hnot_tl]

private theorem sum_map_set_mem (l : List Square) (b : Board) (sq : Square) (v : Option Piece)
    (hnodup : l.Nodup) (hmem : sq ∈ l) :
    (l.map fun s => squareWeight s ((b.set sq v) s)).sum + squareWeight sq (b sq) =
    (l.map fun s => squareWeight s (b s)).sum + squareWeight sq v := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hnot_tl, hnodup_tl⟩
    by_cases heq : sq = hd
    · subst heq
      simp only [List.map_cons, List.sum_cons, Board.set_same]
      have htl := sum_map_set_not_mem tl b sq v hnot_tl
      omega
    · have hne : hd ≠ sq := Ne.symm heq
      have hmem_tl : sq ∈ tl := by
        simp [heq] at hmem
        exact hmem
      simp only [List.map_cons, List.sum_cons, Board.set_ne b v hne]
      have htl := ih hnodup_tl hmem_tl
      omega

theorem boardPotential_set (b : Board) (sq : Square) (v : Option Piece) :
    boardPotential (b.set sq v) + squareWeight sq (b sq) =
    boardPotential b + squareWeight sq v :=
  sum_map_set_mem Square.all b sq v Square.nodup_all (Square.mem_all sq)

@[simp] private theorem squareWeight_none (sq : Square) : squareWeight sq none = 0 := rfl

private theorem squareWeight_pos (sq : Square) (p : Piece) :
    1 ≤ squareWeight sq (some p) := by
  simp only [squareWeight]
  omega

private theorem squareWeight_nonPawn (sq : Square) (p : Piece) (h : p.kind ≠ .pawn) :
    squareWeight sq (some p) = 1 := by
  cases hk : p.kind with
  | pawn => exact absurd hk h
  | king | queen | rook | bishop | knight => simp [squareWeight, hk]

/-! ## Strict Decrease of `stateMeasure` on Every Legal Move -/

/-- Castling preserves `boardPotential` and is reversible (`isIrreversibleMove = false`). -/
private theorem castle_potential_eq {pos : Position} {m : Move}
    (hc : IsCastleMove pos m) :
    boardPotential (applyBoard pos.board m) = boardPotential pos.board ∧
    isIrreversibleMove pos m = false := by
  rcases hc with ⟨_, hcases⟩
  cases hside : pos.sideToMove <;> simp only [hside] at hcases
  · -- White castling
    rcases hcases with
      ⟨_, hfrom, hto, he1, hh1, hf1, hg1, _, _, _⟩ |
      ⟨_, hfrom, hto, he1, ha1, _, hc1, hd1, _, _, _⟩
    · -- White kingside: e1→g1, h1→f1
      have hboard : applyBoard pos.board m =
          ((((pos.board.set Square.e1 none).set Square.g1 (some ⟨.white, .king⟩)).set
            Square.h1 none).set Square.f1 (some ⟨.white, .rook⟩)) := by
        rw [applyBoard, hfrom, hto, he1]
        have hdiff : (Square.fileDiff Square.e1 Square.g1).natAbs = 2 := by decide
        simp [hdiff]
      have h1 := boardPotential_set pos.board Square.e1 none
      have h2 := boardPotential_set (pos.board.set Square.e1 none) Square.g1 (some ⟨.white, .king⟩)
      have h3 := boardPotential_set ((pos.board.set Square.e1 none).set Square.g1 (some ⟨.white, .king⟩))
        Square.h1 none
      have h4 := boardPotential_set
        (((pos.board.set Square.e1 none).set Square.g1 (some ⟨.white, .king⟩)).set Square.h1 none)
        Square.f1 (some ⟨.white, .rook⟩)
      have hpot : boardPotential (applyBoard pos.board m) = boardPotential pos.board := by
        rw [hboard]
        simp only [Board.set_ne _ _ (show Square.g1 ≠ Square.e1 by decide),
          Board.set_ne _ _ (show Square.h1 ≠ Square.g1 by decide),
          Board.set_ne _ _ (show Square.h1 ≠ Square.e1 by decide),
          Board.set_ne _ _ (show Square.f1 ≠ Square.h1 by decide),
          Board.set_ne _ _ (show Square.f1 ≠ Square.g1 by decide),
          Board.set_ne _ _ (show Square.f1 ≠ Square.e1 by decide),
          he1, hh1, hf1, hg1, squareWeight] at h1 h2 h3 h4
        omega
      refine ⟨hpot, ?_⟩
      simp [isIrreversibleMove, isPawnMove, isCapture, IsEnPassantMove, hfrom, hto, he1, hg1]
    · -- White queenside: e1→c1, a1→d1
      have hboard : applyBoard pos.board m =
          ((((pos.board.set Square.e1 none).set Square.c1 (some ⟨.white, .king⟩)).set
            Square.a1 none).set Square.d1 (some ⟨.white, .rook⟩)) := by
        rw [applyBoard, hfrom, hto, he1]
        have hdiff : (Square.fileDiff Square.e1 Square.c1).natAbs = 2 := by decide
        have hne : Square.c1 ≠ Square.g1 := by decide
        simp [hdiff, hne]
      have h1 := boardPotential_set pos.board Square.e1 none
      have h2 := boardPotential_set (pos.board.set Square.e1 none) Square.c1 (some ⟨.white, .king⟩)
      have h3 := boardPotential_set ((pos.board.set Square.e1 none).set Square.c1 (some ⟨.white, .king⟩))
        Square.a1 none
      have h4 := boardPotential_set
        (((pos.board.set Square.e1 none).set Square.c1 (some ⟨.white, .king⟩)).set Square.a1 none)
        Square.d1 (some ⟨.white, .rook⟩)
      have hpot : boardPotential (applyBoard pos.board m) = boardPotential pos.board := by
        rw [hboard]
        simp only [Board.set_ne _ _ (show Square.c1 ≠ Square.e1 by decide),
          Board.set_ne _ _ (show Square.a1 ≠ Square.c1 by decide),
          Board.set_ne _ _ (show Square.a1 ≠ Square.e1 by decide),
          Board.set_ne _ _ (show Square.d1 ≠ Square.a1 by decide),
          Board.set_ne _ _ (show Square.d1 ≠ Square.c1 by decide),
          Board.set_ne _ _ (show Square.d1 ≠ Square.e1 by decide),
          he1, ha1, hc1, hd1, squareWeight] at h1 h2 h3 h4
        omega
      refine ⟨hpot, ?_⟩
      simp [isIrreversibleMove, isPawnMove, isCapture, IsEnPassantMove, hfrom, hto, he1, hc1]
  · -- Black castling
    rcases hcases with
      ⟨_, hfrom, hto, he8, hh8, hf8, hg8, _, _, _⟩ |
      ⟨_, hfrom, hto, he8, ha8, _, hc8, hd8, _, _, _⟩
    · -- Black kingside: e8→g8, h8→f8
      have hboard : applyBoard pos.board m =
          ((((pos.board.set Square.e8 none).set Square.g8 (some ⟨.black, .king⟩)).set
            Square.h8 none).set Square.f8 (some ⟨.black, .rook⟩)) := by
        rw [applyBoard, hfrom, hto, he8]
        have hdiff : (Square.fileDiff Square.e8 Square.g8).natAbs = 2 := by decide
        have hne1 : Square.g8 ≠ Square.g1 := by decide
        have hne2 : Square.g8 ≠ Square.c1 := by decide
        simp [hdiff, hne1, hne2]
      have h1 := boardPotential_set pos.board Square.e8 none
      have h2 := boardPotential_set (pos.board.set Square.e8 none) Square.g8 (some ⟨.black, .king⟩)
      have h3 := boardPotential_set ((pos.board.set Square.e8 none).set Square.g8 (some ⟨.black, .king⟩))
        Square.h8 none
      have h4 := boardPotential_set
        (((pos.board.set Square.e8 none).set Square.g8 (some ⟨.black, .king⟩)).set Square.h8 none)
        Square.f8 (some ⟨.black, .rook⟩)
      have hpot : boardPotential (applyBoard pos.board m) = boardPotential pos.board := by
        rw [hboard]
        simp only [Board.set_ne _ _ (show Square.g8 ≠ Square.e8 by decide),
          Board.set_ne _ _ (show Square.h8 ≠ Square.g8 by decide),
          Board.set_ne _ _ (show Square.h8 ≠ Square.e8 by decide),
          Board.set_ne _ _ (show Square.f8 ≠ Square.h8 by decide),
          Board.set_ne _ _ (show Square.f8 ≠ Square.g8 by decide),
          Board.set_ne _ _ (show Square.f8 ≠ Square.e8 by decide),
          he8, hh8, hf8, hg8, squareWeight] at h1 h2 h3 h4
        omega
      refine ⟨hpot, ?_⟩
      simp [isIrreversibleMove, isPawnMove, isCapture, IsEnPassantMove, hfrom, hto, he8, hg8]
    · -- Black queenside: e8→c8, a8→d8
      have hboard : applyBoard pos.board m =
          ((((pos.board.set Square.e8 none).set Square.c8 (some ⟨.black, .king⟩)).set
            Square.a8 none).set Square.d8 (some ⟨.black, .rook⟩)) := by
        rw [applyBoard, hfrom, hto, he8]
        have hdiff : (Square.fileDiff Square.e8 Square.c8).natAbs = 2 := by decide
        have hne1 : Square.c8 ≠ Square.g1 := by decide
        have hne2 : Square.c8 ≠ Square.c1 := by decide
        have hne3 : Square.c8 ≠ Square.g8 := by decide
        simp [hdiff, hne1, hne2, hne3]
      have h1 := boardPotential_set pos.board Square.e8 none
      have h2 := boardPotential_set (pos.board.set Square.e8 none) Square.c8 (some ⟨.black, .king⟩)
      have h3 := boardPotential_set ((pos.board.set Square.e8 none).set Square.c8 (some ⟨.black, .king⟩))
        Square.a8 none
      have h4 := boardPotential_set
        (((pos.board.set Square.e8 none).set Square.c8 (some ⟨.black, .king⟩)).set Square.a8 none)
        Square.d8 (some ⟨.black, .rook⟩)
      have hpot : boardPotential (applyBoard pos.board m) = boardPotential pos.board := by
        rw [hboard]
        simp only [Board.set_ne _ _ (show Square.c8 ≠ Square.e8 by decide),
          Board.set_ne _ _ (show Square.a8 ≠ Square.c8 by decide),
          Board.set_ne _ _ (show Square.a8 ≠ Square.e8 by decide),
          Board.set_ne _ _ (show Square.d8 ≠ Square.a8 by decide),
          Board.set_ne _ _ (show Square.d8 ≠ Square.c8 by decide),
          Board.set_ne _ _ (show Square.d8 ≠ Square.e8 by decide),
          he8, ha8, hc8, hd8, squareWeight] at h1 h2 h3 h4
        omega
      refine ⟨hpot, ?_⟩
      simp [isIrreversibleMove, isPawnMove, isCapture, IsEnPassantMove, hfrom, hto, he8, hc8]

/-- Every pawn move strictly decreases `boardPotential` and is irreversible. -/
private theorem pawn_potential_lt {pos : Position} {m : Move}
    (hne : m.fromSq ≠ m.toSq) (hp : IsPseudoLegalPawnMove pos m) :
    boardPotential (applyBoard pos.board m) < boardPotential pos.board ∧
    isIrreversibleMove pos m = true := by
  rcases hp with ⟨hfrom, hpromo, hcases⟩
  have hirrev : isIrreversibleMove pos m = true := by
    simp [isIrreversibleMove, isPawnMove, hfrom]
  refine ⟨?_, hirrev⟩
  -- Helper: advancing a pawn strictly decreases its square weight (even if promoted).
  have hweight_lt : ∀ (newKind : PieceKind),
      (m.toSq.rank = pawnPromoRank pos.sideToMove → newKind ≠ .pawn) →
      (Square.rankDiff m.fromSq m.toSq = pawnDir pos.sideToMove ∨
       Square.rankDiff m.fromSq m.toSq = 2 * pawnDir pos.sideToMove) →
      squareWeight m.toSq (some ⟨pos.sideToMove, newKind⟩) <
      squareWeight m.fromSq (some ⟨pos.sideToMove, .pawn⟩) := by
    intro newKind hnp hdr
    cases hcol : pos.sideToMove with
    | white =>
      simp only [hcol, pawnDir, Square.rankDiff, pawnPromoRank] at hdr hnp
      have hfr := m.fromSq.rank.isLt
      have htr := m.toSq.rank.isLt
      cases hk : newKind with
      | pawn =>
        simp only [squareWeight]
        omega
      | king | queen | rook | bishop | knight =>
        simp only [squareWeight]
        omega
    | black =>
      simp only [hcol, pawnDir, Square.rankDiff, pawnPromoRank] at hdr hnp
      have hfr := m.fromSq.rank.isLt
      have htr := m.toSq.rank.isLt
      cases hk : newKind with
      | pawn =>
        simp only [squareWeight]
        omega
      | king | queen | rook | bishop | knight =>
        simp only [squareWeight]
        omega
  rcases hcases with ⟨hdf, hdr, htoNone⟩ | ⟨hdf, hdr, _, _, htoNone⟩ | ⟨hdf, hdr, hcap⟩ | hep
  · -- Single push
    have hboard : applyBoard pos.board m =
        (pos.board.set m.fromSq none).set m.toSq
          (some ⟨pos.sideToMove, match m.promotion with | some pk => pk.toPieceKind | none => .pawn⟩) := by
      simp [applyBoard, hfrom, hdf]; rfl
    rw [hboard]
    have h1 := boardPotential_set pos.board m.fromSq none
    have h2 := boardPotential_set (pos.board.set m.fromSq none) m.toSq
      (some ⟨pos.sideToMove, match m.promotion with | some pk => pk.toPieceKind | none => .pawn⟩)
    rw [Board.set_ne _ _ (Ne.symm hne), htoNone, squareWeight_none] at h2
    rw [hfrom, squareWeight_none] at h1
    have hnp : m.toSq.rank = pawnPromoRank pos.sideToMove →
        (match m.promotion with | some pk => pk.toPieceKind | none => .pawn) ≠ .pawn := by
      intro hr
      have hs := hpromo.mp hr
      cases hm : m.promotion with
      | none => simp [hm] at hs
      | some pk => exact PromotionPiece.toPieceKind_ne_pawn pk
    have hw := hweight_lt _ hnp (Or.inl hdr)
    omega
  · -- Double push
    have hboard : applyBoard pos.board m =
        (pos.board.set m.fromSq none).set m.toSq
          (some ⟨pos.sideToMove, match m.promotion with | some pk => pk.toPieceKind | none => .pawn⟩) := by
      simp [applyBoard, hfrom, hdf]; rfl
    rw [hboard]
    have h1 := boardPotential_set pos.board m.fromSq none
    have h2 := boardPotential_set (pos.board.set m.fromSq none) m.toSq
      (some ⟨pos.sideToMove, match m.promotion with | some pk => pk.toPieceKind | none => .pawn⟩)
    rw [Board.set_ne _ _ (Ne.symm hne), htoNone, squareWeight_none] at h2
    rw [hfrom, squareWeight_none] at h1
    have hnp : m.toSq.rank = pawnPromoRank pos.sideToMove →
        (match m.promotion with | some pk => pk.toPieceKind | none => .pawn) ≠ .pawn := by
      intro hr
      have hs := hpromo.mp hr
      cases hm : m.promotion with
      | none => simp [hm] at hs
      | some pk => exact PromotionPiece.toPieceKind_ne_pawn pk
    have hw := hweight_lt _ hnp (Or.inr hdr)
    omega
  · -- Normal diagonal capture
    cases hto : pos.board m.toSq with
    | none => simp [hto] at hcap
    | some target =>
      have hboard : applyBoard pos.board m =
          (pos.board.set m.fromSq none).set m.toSq
            (some ⟨pos.sideToMove, match m.promotion with | some pk => pk.toPieceKind | none => .pawn⟩) := by
        simp [applyBoard, hfrom, hto]; rfl
      rw [hboard]
      have h1 := boardPotential_set pos.board m.fromSq none
      have h2 := boardPotential_set (pos.board.set m.fromSq none) m.toSq
        (some ⟨pos.sideToMove, match m.promotion with | some pk => pk.toPieceKind | none => .pawn⟩)
      rw [Board.set_ne _ _ (Ne.symm hne), hto] at h2
      rw [hfrom, squareWeight_none] at h1
      have hnp : m.toSq.rank = pawnPromoRank pos.sideToMove →
          (match m.promotion with | some pk => pk.toPieceKind | none => .pawn) ≠ .pawn := by
        intro hr
        have hs := hpromo.mp hr
        cases hm : m.promotion with
        | none => simp [hm] at hs
        | some pk => exact PromotionPiece.toPieceKind_ne_pawn pk
      have hw := hweight_lt _ hnp (Or.inl hdr)
      have hpos := squareWeight_pos m.toSq target
      omega
  · -- En passant capture
    rcases hep with ⟨_, hdf, hdr, htoNone, _, hcapSq, hpromNone⟩
    let capSq : Square := ⟨m.toSq.file, m.fromSq.rank⟩
    have hcap_ne_from : capSq ≠ m.fromSq := by
      intro heq
      have hf : m.toSq.file = m.fromSq.file := by
        simpa [capSq] using congrArg Square.file heq
      simp [Square.fileDiff, hf] at hdf
    have hto_ne_cap : m.toSq ≠ capSq := by
      intro heq
      have hr : m.toSq.rank = m.fromSq.rank := by
        simpa [capSq] using congrArg Square.rank heq
      cases hc : pos.sideToMove <;> simp [hc, Square.rankDiff, pawnDir, hr] at hdr
    have hboard : applyBoard pos.board m =
        ((pos.board.set m.fromSq none).set capSq none).set m.toSq
          (some ⟨pos.sideToMove, .pawn⟩) := by
      simp [applyBoard, hfrom, hdf, htoNone, capSq]
    rw [hboard]
    have h1 := boardPotential_set pos.board m.fromSq none
    have h2 := boardPotential_set (pos.board.set m.fromSq none) capSq none
    have h3 := boardPotential_set ((pos.board.set m.fromSq none).set capSq none) m.toSq
      (some ⟨pos.sideToMove, .pawn⟩)
    rw [Board.set_ne _ _ hcap_ne_from, hcapSq, squareWeight_none] at h2
    rw [Board.set_ne _ _ hto_ne_cap, Board.set_ne _ _ (Ne.symm hne), htoNone, squareWeight_none] at h3
    rw [hfrom, squareWeight_none] at h1
    have hpos := squareWeight_pos capSq ⟨pos.sideToMove.opponent, .pawn⟩
    have hw : squareWeight m.toSq (some ⟨pos.sideToMove, .pawn⟩) <
        squareWeight m.fromSq (some ⟨pos.sideToMove, .pawn⟩) := by
      cases hc : pos.sideToMove <;> simp only [hc, Square.rankDiff, pawnDir] at hdr
      · have := m.fromSq.rank.isLt; have := m.toSq.rank.isLt
        simp only [squareWeight]; omega
      · have := m.fromSq.rank.isLt; have := m.toSq.rank.isLt
        simp only [squareWeight]; omega
    omega

/-- Non-pawn, non-castling moves either capture (strictly decreasing `boardPotential`)
    or move to an empty square (preserving `boardPotential` and incrementing `halfMoveClock`). -/
private theorem nonPawn_normal_potential {pos : Position} {m : Move} {piece : Piece}
    (hne : m.fromSq ≠ m.toSq)
    (hfrom : pos.board m.fromSq = some piece)
    (hnotPawn : piece.kind ≠ .pawn)
    (hpromNone : m.promotion = none)
    (hnotCastle : ¬ (piece.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2)) :
    (isIrreversibleMove pos m = true ∧
      boardPotential (applyBoard pos.board m) < boardPotential pos.board) ∨
    (isIrreversibleMove pos m = false ∧
      boardPotential (applyBoard pos.board m) = boardPotential pos.board) := by
  have hboard : applyBoard pos.board m =
      (pos.board.set m.fromSq none).set m.toSq (some piece) := by
    unfold applyBoard
    rw [hfrom]
    simp only [hnotCastle, ↓reduceIte, hnotPawn, false_and, hpromNone]
  have h1 := boardPotential_set pos.board m.fromSq none
  have h2 := boardPotential_set (pos.board.set m.fromSq none) m.toSq (some piece)
  rw [Board.set_ne _ _ (Ne.symm hne)] at h2
  rw [hfrom, squareWeight_none] at h1
  have hwf := squareWeight_nonPawn m.fromSq piece hnotPawn
  have hwt := squareWeight_nonPawn m.toSq piece hnotPawn
  have hnotEP : ¬ IsEnPassantMove pos m := by
    intro hep
    have hfp := hep.1
    rw [hfrom] at hfp
    injection hfp with hpeq
    exact hnotPawn (congrArg Piece.kind hpeq)
  cases hto : pos.board m.toSq with
  | none =>
    right
    refine ⟨?_, ?_⟩
    · simp only [isIrreversibleMove, isPawnMove, isCapture, hfrom, hto,
        Option.isSome_none, decide_eq_false hnotEP, Bool.or_false]
      exact beq_false_of_ne hnotPawn
    · rw [hboard]
      rw [hto, squareWeight_none] at h2
      omega
  | some target =>
    left
    refine ⟨?_, ?_⟩
    · simp [isIrreversibleMove, isCapture, hto]
    · rw [hboard]
      rw [hto] at h2
      have hpos := squareWeight_pos m.toSq target
      omega

/-- Core termination theorem: from any game state with `halfMoveClock < 150`,
    every legal move strictly decreases `stateMeasure`. -/
theorem stateMeasure_lt_of_legalMove {s : GameState} {m : Move}
    (hclk : s.halfMoveClock < 150) (hleg : IsLegalMove s.position m) :
    stateMeasure (stepState s m) < stateMeasure s := by
  rcases hleg.1 with ⟨hne, _, hfromSpec⟩
  cases hfrom : s.position.board m.fromSq with
  | none => simp [hfrom] at hfromSpec
  | some piece =>
    simp only [hfrom] at hfromSpec
    rcases hfromSpec with ⟨hcol, hkind⟩
    have finish_irrev :
        isIrreversibleMove s.position m = true →
        boardPotential (applyBoard s.position.board m) < boardPotential s.position.board →
        stateMeasure (stepState s m) < stateMeasure s := by
      intro hirrev hlt
      simp only [stateMeasure, stepState, applyMove, hirrev, ↓reduceIte]
      omega
    have finish_rev :
        isIrreversibleMove s.position m = false →
        boardPotential (applyBoard s.position.board m) = boardPotential s.position.board →
        stateMeasure (stepState s m) < stateMeasure s := by
      intro hrev heq
      simp only [stateMeasure, stepState, applyMove, hrev, Bool.false_eq_true, ↓reduceIte, heq]
      omega
    cases hk : piece.kind with
    | pawn =>
      simp only [hk] at hkind
      rcases pawn_potential_lt hne hkind with ⟨hlt, hirrev⟩
      exact finish_irrev hirrev hlt
    | king =>
      simp only [hk] at hkind
      rcases hkind with ⟨hprom, hatt⟩ | hcastle
      · have hnotCastle : ¬ (piece.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2) := by
          intro ⟨_, hdf2⟩
          simp only [PieceAttacks, hk] at hatt
          omega
        rcases nonPawn_normal_potential hne hfrom (by simp [hk]) hprom hnotCastle with
          ⟨hirrev, hlt⟩ | ⟨hrev, heq⟩
        · exact finish_irrev hirrev hlt
        · exact finish_rev hrev heq
      · rcases castle_potential_eq hcastle with ⟨heq, hrev⟩
        exact finish_rev hrev heq
    | knight | bishop | rook | queen =>
      simp only [hk] at hkind
      rcases hkind with ⟨hprom, _⟩
      have hnotPawn : piece.kind ≠ .pawn := by simp [hk]
      have hnotCastle : ¬ (piece.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2) := by
        simp [hk]
      rcases nonPawn_normal_potential hne hfrom hnotPawn hprom hnotCastle with
        ⟨hirrev, hlt⟩ | ⟨hrev, heq⟩
      · exact finish_irrev hirrev hlt
      · exact finish_rev hrev heq

/-- Corollary: every legal move from an `Ongoing` game state strictly decreases `stateMeasure`. -/
theorem stateMeasure_lt_of_ongoing {s : GameState} {m : Move}
    (hong : Ongoing s) (hleg : IsLegalMove s.position m) :
    stateMeasure (stepState s m) < stateMeasure s :=
  stateMeasure_lt_of_legalMove hong.halfMoveClock_lt hleg

end SolveChess
