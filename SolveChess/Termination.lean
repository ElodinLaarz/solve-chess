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

/-- Moving the king and rook to two empty squares preserves their combined weight. -/
private theorem castle_weight {b : Board} {c : Color} {ks kd rs rd : Square}
    (hk : b ks = some ⟨c, .king⟩) (hr : b rs = some ⟨c, .rook⟩)
    (hk' : b kd = none) (hr' : b rd = none)
    (distinct : kd ≠ ks ∧ rs ≠ kd ∧ rs ≠ ks ∧ rd ≠ rs ∧ rd ≠ kd ∧ rd ≠ ks) :
    boardPotential ((((b.set ks none).set kd (some ⟨c, .king⟩)).set rs none).set rd
      (some ⟨c, .rook⟩)) = boardPotential b := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := distinct
  have a := boardPotential_set b ks none
  have d := boardPotential_set (b.set ks none) kd (some ⟨c, .king⟩)
  have e := boardPotential_set ((b.set ks none).set kd (some ⟨c, .king⟩)) rs none
  have f := boardPotential_set (((b.set ks none).set kd (some ⟨c, .king⟩)).set rs none)
    rd (some ⟨c, .rook⟩)
  simp only [Board.set_ne _ _ h₁, Board.set_ne _ _ h₂, Board.set_ne _ _ h₃,
    Board.set_ne _ _ h₄, Board.set_ne _ _ h₅, Board.set_ne _ _ h₆,
    hk, hr, hk', hr', squareWeight] at a d e f
  omega

/-- Castling preserves `boardPotential` and leaves the halfmove clock running. -/
private theorem castle_potential_eq {pos : Position} {m : Move}
    (hc : IsCastleMove pos m) :
    boardPotential (applyBoard pos.board m) = boardPotential pos.board ∧
    resetsHalfMoveClock pos m = false := by
  rcases hc with ⟨_, hcases⟩
  cases hside : pos.sideToMove <;>
    simp only [hside, effectiveCastling, decide_eq_true_eq] at hcases <;>
    rcases hcases with
      ⟨⟨_, hk, hr⟩, hfrom, hto, hr', hk', _⟩ |
      ⟨⟨_, hk, hr⟩, hfrom, hto, _, hk', hr', _⟩
  all_goals
    refine ⟨?_, ?_⟩
    · rw [applyBoard, hfrom, hto, hk]
      simp +decide
      exact castle_weight hk hr hk' hr' (by decide)
    · simp [resetsHalfMoveClock, isPawnMove, isCapture, IsEnPassantMove, hfrom, hto, hk, hk']

/-- Every pawn move strictly decreases `boardPotential` and resets the halfmove clock. -/
private theorem pawn_potential_lt {pos : Position} {m : Move}
    (hne : m.fromSq ≠ m.toSq) (hp : IsPseudoLegalPawnMove pos m) :
    boardPotential (applyBoard pos.board m) < boardPotential pos.board ∧
    resetsHalfMoveClock pos m = true := by
  rcases hp with ⟨hfrom, _, hcases⟩
  have hreset : resetsHalfMoveClock pos m = true := by
    simp [resetsHalfMoveClock, isPawnMove, hfrom]
  refine ⟨?_, hreset⟩
  -- Even an unpromoted pawn has weight 1 on the last rank. Advancing
  -- strictly decreases the weight for every possible resulting piece.
  have hweight_lt : ∀ (newKind : PieceKind),
      (Square.rankDiff m.fromSq m.toSq = pawnDir pos.sideToMove ∨
       Square.rankDiff m.fromSq m.toSq = 2 * pawnDir pos.sideToMove) →
      squareWeight m.toSq (some ⟨pos.sideToMove, newKind⟩) <
      squareWeight m.fromSq (some ⟨pos.sideToMove, .pawn⟩) := by
    intro newKind hdr
    cases hcol : pos.sideToMove <;> simp only [hcol, pawnDir, Square.rankDiff] at hdr <;>
      cases newKind <;> simp only [squareWeight] <;> omega
  let movedKind := match m.promotion with
    | some pk => pk.toPieceKind
    | none => PieceKind.pawn
  rcases hcases with ⟨hdf, hdr, htoNone⟩ | ⟨hdf, hdr, _, _, htoNone⟩ | ⟨hdf, hdr, hcap⟩ | hep
  · -- Single push
    have hboard : applyBoard pos.board m =
        (pos.board.set m.fromSq none).set m.toSq
          (some ⟨pos.sideToMove, movedKind⟩) := by
      simp [applyBoard, hfrom, hdf]; rfl
    rw [hboard]
    have h1 := boardPotential_set pos.board m.fromSq none
    have h2 := boardPotential_set (pos.board.set m.fromSq none) m.toSq
      (some ⟨pos.sideToMove, movedKind⟩)
    rw [Board.set_ne _ _ (Ne.symm hne), htoNone, squareWeight_none] at h2
    rw [hfrom, squareWeight_none] at h1
    have hw := hweight_lt movedKind (Or.inl hdr)
    omega
  · -- Double push
    have hboard : applyBoard pos.board m =
        (pos.board.set m.fromSq none).set m.toSq
          (some ⟨pos.sideToMove, movedKind⟩) := by
      simp [applyBoard, hfrom, hdf]; rfl
    rw [hboard]
    have h1 := boardPotential_set pos.board m.fromSq none
    have h2 := boardPotential_set (pos.board.set m.fromSq none) m.toSq
      (some ⟨pos.sideToMove, movedKind⟩)
    rw [Board.set_ne _ _ (Ne.symm hne), htoNone, squareWeight_none] at h2
    rw [hfrom, squareWeight_none] at h1
    have hw := hweight_lt movedKind (Or.inr hdr)
    omega
  · -- Normal diagonal capture
    cases hto : pos.board m.toSq with
    | none => simp [hto] at hcap
    | some target =>
      have hboard : applyBoard pos.board m =
          (pos.board.set m.fromSq none).set m.toSq
            (some ⟨pos.sideToMove, movedKind⟩) := by
        simp [applyBoard, hfrom, hto]; rfl
      rw [hboard]
      have h1 := boardPotential_set pos.board m.fromSq none
      have h2 := boardPotential_set (pos.board.set m.fromSq none) m.toSq
        (some ⟨pos.sideToMove, movedKind⟩)
      rw [Board.set_ne _ _ (Ne.symm hne), hto] at h2
      rw [hfrom, squareWeight_none] at h1
      have hw := hweight_lt movedKind (Or.inl hdr)
      have hpos := squareWeight_pos m.toSq target
      omega
  · -- En passant capture
    rcases hep with ⟨_, hdf, hdr, htoNone, _, hcapSq, _, hpromNone⟩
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
    have hw := hweight_lt .pawn (Or.inl hdr)
    omega

/-- Non-pawn, non-castling moves either capture (strictly decreasing `boardPotential`)
    or move to an empty square (preserving `boardPotential` and incrementing `halfMoveClock`). -/
private theorem nonPawn_normal_potential {pos : Position} {m : Move} {piece : Piece}
    (hne : m.fromSq ≠ m.toSq)
    (hfrom : pos.board m.fromSq = some piece)
    (hnotPawn : piece.kind ≠ .pawn)
    (hpromNone : m.promotion = none)
    (hnotCastle : ¬ (piece.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2)) :
    (resetsHalfMoveClock pos m = true ∧
      boardPotential (applyBoard pos.board m) < boardPotential pos.board) ∨
    (resetsHalfMoveClock pos m = false ∧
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
    · simp only [resetsHalfMoveClock, isPawnMove, isCapture, hfrom, hto,
        Option.isSome_none, decide_eq_false hnotEP, Bool.or_false]
      exact beq_false_of_ne hnotPawn
    · rw [hboard]
      rw [hto, squareWeight_none] at h2
      omega
  | some target =>
    left
    refine ⟨?_, ?_⟩
    · simp [resetsHalfMoveClock, isCapture, hto]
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
    have finish_reset :
        resetsHalfMoveClock s.position m = true →
        boardPotential (applyBoard s.position.board m) < boardPotential s.position.board →
        stateMeasure (stepState s m) < stateMeasure s := by
      intro hreset hlt
      simp only [stateMeasure, stepState, applyMove, hreset, ↓reduceIte]
      omega
    have finish_tick :
        resetsHalfMoveClock s.position m = false →
        boardPotential (applyBoard s.position.board m) = boardPotential s.position.board →
        stateMeasure (stepState s m) < stateMeasure s := by
      intro htick heq
      simp only [stateMeasure, stepState, applyMove, htick, Bool.false_eq_true, ↓reduceIte, heq]
      omega
    cases hk : piece.kind with
    | pawn =>
      simp only [hk] at hkind
      rcases pawn_potential_lt hne hkind with ⟨hlt, hreset⟩
      exact finish_reset hreset hlt
    | king =>
      simp only [hk] at hkind
      rcases hkind with ⟨hprom, hatt⟩ | hcastle
      · have hnotCastle : ¬ (piece.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2) := by
          intro ⟨_, hdf2⟩
          simp only [PieceAttacks, hk] at hatt
          omega
        rcases nonPawn_normal_potential hne hfrom (by simp [hk]) hprom hnotCastle with
          ⟨hreset, hlt⟩ | ⟨htick, heq⟩
        · exact finish_reset hreset hlt
        · exact finish_tick htick heq
      · rcases castle_potential_eq hcastle with ⟨heq, htick⟩
        exact finish_tick htick heq
    | knight | bishop | rook | queen =>
      simp only [hk] at hkind
      rcases hkind with ⟨hprom, _⟩
      have hnotPawn : piece.kind ≠ .pawn := by simp [hk]
      have hnotCastle : ¬ (piece.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2) := by
        simp [hk]
      rcases nonPawn_normal_potential hne hfrom hnotPawn hprom hnotCastle with
        ⟨hreset, hlt⟩ | ⟨htick, heq⟩
      · exact finish_reset hreset hlt
      · exact finish_tick htick heq

/-- Corollary: every legal move from an `Ongoing` game state strictly decreases `stateMeasure`. -/
theorem stateMeasure_lt_of_ongoing {s : GameState} {m : Move}
    (hong : Ongoing s) (hleg : IsLegalMove s.position m) :
    stateMeasure (stepState s m) < stateMeasure s :=
  stateMeasure_lt_of_legalMove hong.halfMoveClock_lt hleg

end SolveChess
