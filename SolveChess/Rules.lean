import SolveChess.Basic

/-!
# 2023 FIDE Laws of Chess: Legal Moves, Check, Checkmate, Stalemate, Dead Positions, and Repetition Identity

This module formalizes:
- Piece attacks and check (FIDE Art. 3.1-3.9)
- Castling, en passant, and pawn promotion (FIDE Art. 3.7, 3.8)
- Move execution and move legality (`IsLegalMove`)
- Finite legal move enumeration (`legalMoves`) with proofs of soundness, completeness and no duplicates
- Checkmate (FIDE Art. 5.1.1) and Stalemate (FIDE Art. 5.2.1)
- Dead positions (FIDE Art. 5.2.2): neither player can checkmate with any series of legal moves
- Position repetition identity (FIDE Art. 9.2.3), including legal en passant sensitivity
-/

namespace SolveChess

/-! ## Geometry and Piece Attacks -/

/-- Sign of an integer displacement: `-1`, `0`, or `1`. -/
def stepSign (d : Int) : Int :=
  if d > 0 then 1 else if d < 0 then -1 else 0

/-- The `k`-th square along the straight ray from `fromSq` toward `toSq`. -/
def raySquare? (fromSq toSq : Square) (k : Nat) : Option Square :=
  let df := Square.fileDiff fromSq toSq
  let dr := Square.rankDiff fromSq toSq
  Square.ofInt?
    ((fromSq.file.val : Int) + (k : Int) * stepSign df)
    ((fromSq.rank.val : Int) + (k : Int) * stepSign dr)

/-- All squares strictly between `fromSq` and `toSq` along the ray are empty. -/
def PathClear (board : Board) (fromSq toSq : Square) : Prop :=
  let steps := max (Square.fileDiff fromSq toSq).natAbs (Square.rankDiff fromSq toSq).natAbs
  ∀ k : Fin steps, 1 ≤ k.val →
    match raySquare? fromSq toSq k.val with
    | some sq => board sq = none
    | none => True

instance decidablePathClear (board : Board) (fromSq toSq : Square) :
    Decidable (PathClear board fromSq toSq) := by
  unfold PathClear
  dsimp only
  haveI : ∀ k : Fin (max (Square.fileDiff fromSq toSq).natAbs (Square.rankDiff fromSq toSq).natAbs),
      Decidable (1 ≤ k.val → match raySquare? fromSq toSq k.val with | some sq => board sq = none | none => True) := by
    intro k
    cases raySquare? fromSq toSq k.val <;> infer_instance
  infer_instance

/-- Forward rank direction for a pawn of color `c` (`+1` for White, `-1` for Black). -/
def pawnDir (c : Color) : Int :=
  match c with
  | .white => 1
  | .black => -1

/-- Starting rank for pawns of color `c` (rank 2 for White, rank 7 for Black). -/
def pawnStartRank (c : Color) : Fin 8 :=
  match c with
  | .white => ⟨1, by decide⟩
  | .black => ⟨6, by decide⟩

/-- Rank passed over during a two-square pawn advance (rank 3 for White, rank 6 for Black). -/
def pawnDoubleMidRank (c : Color) : Fin 8 :=
  match c with
  | .white => ⟨2, by decide⟩
  | .black => ⟨5, by decide⟩

/-- Promotion rank for pawns of color `c` (rank 8 for White, rank 1 for Black). -/
def pawnPromoRank (c : Color) : Fin 8 :=
  match c with
  | .white => ⟨7, by decide⟩
  | .black => ⟨0, by decide⟩

/-- Geometric attack relation: whether `piece` standing at `fromSq` attacks `targetSq`.
    Under FIDE rules, pinned pieces still give check and attack squares, so this
    relation depends only on board occupancy and not recursively on move legality. -/
def PieceAttacks (board : Board) (piece : Piece) (fromSq targetSq : Square) : Prop :=
  let df := Square.fileDiff fromSq targetSq
  let dr := Square.rankDiff fromSq targetSq
  fromSq ≠ targetSq ∧
  match piece.kind with
  | .king => df.natAbs ≤ 1 ∧ dr.natAbs ≤ 1
  | .knight => (df.natAbs = 1 ∧ dr.natAbs = 2) ∨ (df.natAbs = 2 ∧ dr.natAbs = 1)
  | .rook => (df = 0 ∨ dr = 0) ∧ PathClear board fromSq targetSq
  | .bishop => df.natAbs = dr.natAbs ∧ PathClear board fromSq targetSq
  | .queen => (df = 0 ∨ dr = 0 ∨ df.natAbs = dr.natAbs) ∧ PathClear board fromSq targetSq
  | .pawn => df.natAbs = 1 ∧ dr = pawnDir piece.color

instance decidablePieceAttacks (board : Board) (piece : Piece) (fromSq targetSq : Square) :
    Decidable (PieceAttacks board piece fromSq targetSq) := by
  unfold PieceAttacks
  cases piece.kind <;> infer_instance

/-- Whether `target` is attacked by at least one piece of color `attacker`. -/
def IsAttacked (board : Board) (attacker : Color) (target : Square) : Prop :=
  ∃ sq : Square,
    match board sq with
    | some p => p.color = attacker ∧ PieceAttacks board p sq target
    | none => False

instance decidableIsAttacked (board : Board) (attacker : Color) (target : Square) :
    Decidable (IsAttacked board attacker target) := by
  unfold IsAttacked
  haveI : ∀ sq : Square, Decidable (match board sq with
      | some p => p.color = attacker ∧ PieceAttacks board p sq target
      | none => False) := by
    intro sq
    cases board sq <;> infer_instance
  infer_instance

/-- Whether color `c`'s king is currently in check on `board` (FIDE Art. 3.9). -/
def InCheck (board : Board) (c : Color) : Prop :=
  ∃ sq : Square, board sq = some ⟨c, .king⟩ ∧ IsAttacked board c.opponent sq

instance decidableInCheck (board : Board) (c : Color) :
    Decidable (InCheck board c) := by
  unfold InCheck
  infer_instance

/-! ## Castling, En Passant, and Pseudo-Legal Moves -/

/-- Ignore stale rights if a king or rook is missing from its home square.
    Temporary obstacles, including check, leave the right intact. -/
def effectiveCastling (pos : Position) : CastlingRights where
  whiteKingSide := decide (pos.castling.whiteKingSide = true ∧
    pos.board Square.e1 = some ⟨.white, .king⟩ ∧ pos.board Square.h1 = some ⟨.white, .rook⟩)
  whiteQueenSide := decide (pos.castling.whiteQueenSide = true ∧
    pos.board Square.e1 = some ⟨.white, .king⟩ ∧ pos.board Square.a1 = some ⟨.white, .rook⟩)
  blackKingSide := decide (pos.castling.blackKingSide = true ∧
    pos.board Square.e8 = some ⟨.black, .king⟩ ∧ pos.board Square.h8 = some ⟨.black, .rook⟩)
  blackQueenSide := decide (pos.castling.blackQueenSide = true ∧
    pos.board Square.e8 = some ⟨.black, .king⟩ ∧ pos.board Square.a8 = some ⟨.black, .rook⟩)

/-- Whether `m` is a valid castling move in `pos` (FIDE Art. 3.8.2).
    Checks castling right, rook presence, empty intermediate squares, and that the
    king is not in check and does not pass through or land on an attacked square. -/
def IsCastleMove (pos : Position) (m : Move) : Prop :=
  let b := pos.board
  m.promotion = none ∧
  match pos.sideToMove with
  | .white =>
    ((effectiveCastling pos).whiteKingSide = true ∧
      m.fromSq = Square.e1 ∧ m.toSq = Square.g1 ∧
      b Square.f1 = none ∧ b Square.g1 = none ∧
      ¬ IsAttacked b .black Square.e1 ∧
      ¬ IsAttacked b .black Square.f1 ∧
      ¬ IsAttacked b .black Square.g1) ∨
    ((effectiveCastling pos).whiteQueenSide = true ∧
      m.fromSq = Square.e1 ∧ m.toSq = Square.c1 ∧
      b Square.b1 = none ∧ b Square.c1 = none ∧ b Square.d1 = none ∧
      ¬ IsAttacked b .black Square.e1 ∧
      ¬ IsAttacked b .black Square.d1 ∧
      ¬ IsAttacked b .black Square.c1)
  | .black =>
    ((effectiveCastling pos).blackKingSide = true ∧
      m.fromSq = Square.e8 ∧ m.toSq = Square.g8 ∧
      b Square.f8 = none ∧ b Square.g8 = none ∧
      ¬ IsAttacked b .white Square.e8 ∧
      ¬ IsAttacked b .white Square.f8 ∧
      ¬ IsAttacked b .white Square.g8) ∨
    ((effectiveCastling pos).blackQueenSide = true ∧
      m.fromSq = Square.e8 ∧ m.toSq = Square.c8 ∧
      b Square.b8 = none ∧ b Square.c8 = none ∧ b Square.d8 = none ∧
      ¬ IsAttacked b .white Square.e8 ∧
      ¬ IsAttacked b .white Square.d8 ∧
      ¬ IsAttacked b .white Square.c8)

instance decidableIsCastleMove (pos : Position) (m : Move) :
    Decidable (IsCastleMove pos m) := by
  unfold IsCastleMove
  cases pos.sideToMove <;> infer_instance

/-- Whether `m` is a pseudo-legal en passant capture in `pos` (FIDE Art. 3.7.3.1). -/
def IsEnPassantMove (pos : Position) (m : Move) : Prop :=
  let c := pos.sideToMove
  pos.board m.fromSq = some ⟨c, .pawn⟩ ∧
  (Square.fileDiff m.fromSq m.toSq).natAbs = 1 ∧
  Square.rankDiff m.fromSq m.toSq = pawnDir c ∧
  pos.board m.toSq = none ∧
  pos.enPassant = some m.toSq ∧
  pos.board ⟨m.toSq.file, m.fromSq.rank⟩ = some ⟨c.opponent, .pawn⟩ ∧
  m.toSq.rank = pawnDoubleMidRank c.opponent ∧
  m.promotion = none

instance decidableIsEnPassantMove (pos : Position) (m : Move) :
    Decidable (IsEnPassantMove pos m) := by
  unfold IsEnPassantMove
  infer_instance

/-- Whether `m` is a pseudo-legal pawn move (push, double push, normal capture, or en passant)
    satisfying FIDE promotion requirements (Art. 3.7). -/
def IsPseudoLegalPawnMove (pos : Position) (m : Move) : Prop :=
  let c := pos.sideToMove
  let b := pos.board
  let df := Square.fileDiff m.fromSq m.toSq
  let dr := Square.rankDiff m.fromSq m.toSq
  b m.fromSq = some ⟨c, .pawn⟩ ∧
  (m.toSq.rank = pawnPromoRank c ↔ m.promotion.isSome) ∧
  (
    -- Single forward push
    (df = 0 ∧ dr = pawnDir c ∧ b m.toSq = none) ∨
    -- Double forward push from starting rank
    (df = 0 ∧ dr = 2 * pawnDir c ∧
      m.fromSq.rank = pawnStartRank c ∧
      b ⟨m.fromSq.file, pawnDoubleMidRank c⟩ = none ∧
      b m.toSq = none) ∨
    -- Diagonal capture onto an occupied opponent square
    (df.natAbs = 1 ∧ dr = pawnDir c ∧
      match b m.toSq with
      | some target => target.color = c.opponent ∧ target.kind ≠ .king
      | none => False) ∨
    -- En passant capture
    IsEnPassantMove pos m
  )

instance decidableIsPseudoLegalPawnMove (pos : Position) (m : Move) :
    Decidable (IsPseudoLegalPawnMove pos m) := by
  unfold IsPseudoLegalPawnMove
  dsimp only
  cases pos.board m.toSq <;> infer_instance

/-- Whether `m` is pseudo-legal in `pos` (follows piece movement rules,
    before checking whether the mover's own king is left in check). -/
def IsPseudoLegalMove (pos : Position) (m : Move) : Prop :=
  let c := pos.sideToMove
  let b := pos.board
  m.fromSq ≠ m.toSq ∧
  (match b m.toSq with
   | some target => target.color = c.opponent ∧ target.kind ≠ .king
   | none => True) ∧
  match b m.fromSq with
  | none => False
  | some piece =>
    piece.color = c ∧
    match piece.kind with
    | .pawn => IsPseudoLegalPawnMove pos m
    | .king =>
      (m.promotion = none ∧ PieceAttacks b piece m.fromSq m.toSq) ∨
      IsCastleMove pos m
    | .knight | .bishop | .rook | .queen =>
      m.promotion = none ∧ PieceAttacks b piece m.fromSq m.toSq

instance decidableIsPseudoLegalMove (pos : Position) (m : Move) :
    Decidable (IsPseudoLegalMove pos m) := by
  unfold IsPseudoLegalMove
  dsimp only
  cases pos.board m.toSq with
  | none =>
    cases pos.board m.fromSq with
    | none => dsimp only; infer_instance
    | some piece => dsimp only; cases piece.kind <;> dsimp only <;> infer_instance
  | some target =>
    cases pos.board m.fromSq with
    | none => dsimp only; infer_instance
    | some piece => dsimp only; cases piece.kind <;> dsimp only <;> infer_instance

/-! ## Move Execution -/

/-- Update castling rights after a move from `fromSq` to `toSq`.
    Moving a king or moving/capturing a rook on its home square permanently
    forfeits the corresponding castling right(s). -/
def updateCastlingRights (cr : CastlingRights) (m : Move) : CastlingRights where
  whiteKingSide :=
    cr.whiteKingSide && m.fromSq != Square.e1 && m.fromSq != Square.h1 && m.toSq != Square.h1
  whiteQueenSide :=
    cr.whiteQueenSide && m.fromSq != Square.e1 && m.fromSq != Square.a1 && m.toSq != Square.a1
  blackKingSide :=
    cr.blackKingSide && m.fromSq != Square.e8 && m.fromSq != Square.h8 && m.toSq != Square.h8
  blackQueenSide :=
    cr.blackQueenSide && m.fromSq != Square.e8 && m.fromSq != Square.a8 && m.toSq != Square.a8

/-- Update the board after executing `m` on `board`. -/
def applyBoard (board : Board) (m : Move) : Board :=
  match board m.fromSq with
  | none => board
  | some piece =>
    if piece.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2 then
      -- Castling: move both king and rook
      let b1 := (board.set m.fromSq none).set m.toSq (some piece)
      if m.toSq = Square.g1 then
        (b1.set Square.h1 none).set Square.f1 (some ⟨.white, .rook⟩)
      else if m.toSq = Square.c1 then
        (b1.set Square.a1 none).set Square.d1 (some ⟨.white, .rook⟩)
      else if m.toSq = Square.g8 then
        (b1.set Square.h8 none).set Square.f8 (some ⟨.black, .rook⟩)
      else if m.toSq = Square.c8 then
        (b1.set Square.a8 none).set Square.d8 (some ⟨.black, .rook⟩)
      else
        b1
    else if piece.kind = .pawn ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 1 ∧ board m.toSq = none then
      -- En passant capture: clear both origin and captured pawn's square
      let capSq : Square := ⟨m.toSq.file, m.fromSq.rank⟩
      ((board.set m.fromSq none).set capSq none).set m.toSq (some piece)
    else
      -- Normal move, capture, or promotion
      let newKind :=
        match m.promotion with
        | some pk => pk.toPieceKind
        | none => piece.kind
      (board.set m.fromSq none).set m.toSq (some ⟨piece.color, newKind⟩)

/-- Execute a move on a `Position`, updating board, side to move, castling rights,
    and the en passant target square. -/
def applyMove (pos : Position) (m : Move) : Position :=
  let nextEnPassant : Option Square :=
    match pos.board m.fromSq with
    | some piece =>
      if piece.kind = .pawn ∧ (Square.rankDiff m.fromSq m.toSq).natAbs = 2 then
        some ⟨m.fromSq.file, pawnDoubleMidRank piece.color⟩
      else
        none
    | none => none
  { board := applyBoard pos.board m
    sideToMove := pos.sideToMove.opponent
    castling := updateCastlingRights (effectiveCastling pos) m
    enPassant := nextEnPassant }

/-! ## Move Legality and Legal Move Generation -/

/-- A move `m` is legal in `pos` iff it is pseudo-legal and does not leave
    the moving side's king in check (FIDE Art. 3.9). -/
def IsLegalMove (pos : Position) (m : Move) : Prop :=
  IsPseudoLegalMove pos m ∧ ¬ InCheck (applyMove pos m).board pos.sideToMove

instance decidableIsLegalMove (pos : Position) (m : Move) :
    Decidable (IsLegalMove pos m) := by
  unfold IsLegalMove
  infer_instance

/-- Check candidate moves for a known source piece. Its kind determines
    whether to try promotions. `IsLegalMove` validates each candidate. -/
def legalMovesForPiece (pos : Position) (fromSq toSq : Square) (kind : PieceKind) : List Move :=
  if kind = .pawn then
    if toSq.rank = pawnPromoRank pos.sideToMove then
      PromotionPiece.all.filterMap fun pk =>
        let m : Move := ⟨fromSq, toSq, some pk⟩
        if IsLegalMove pos m then some m else none
    else
      let m : Move := ⟨fromSq, toSq, none⟩
      if IsLegalMove pos m then [m] else []
  else
    let m : Move := ⟨fromSq, toSq, none⟩
    if IsLegalMove pos m then [m] else []

/-- Legal moves from `fromSq` to `toSq` in `pos`. -/
def legalMovesBetween (pos : Position) (fromSq toSq : Square) : List Move :=
  match pos.board fromSq with
  | some piece =>
    if piece.color = pos.sideToMove then legalMovesForPiece pos fromSq toSq piece.kind else []
  | none => []

theorem mem_legalMovesBetween_iff (pos : Position) (fromSq toSq : Square) (m : Move) :
    m ∈ legalMovesBetween pos fromSq toSq ↔
    m.fromSq = fromSq ∧ m.toSq = toSq ∧ IsLegalMove pos m := by
  unfold legalMovesBetween legalMovesForPiece
  cases hfrom : pos.board fromSq with
  | none =>
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨rfl, _, hleg⟩
    rcases hleg.1 with ⟨_, _, hpiece⟩
    simp [hfrom] at hpiece
  | some piece =>
    by_cases hcol : piece.color = pos.sideToMove
    · simp only [hcol, ↓reduceIte]
      by_cases hpawn : piece.kind = .pawn
      · simp only [hpawn, ↓reduceIte]
        by_cases hrank : toSq.rank = pawnPromoRank pos.sideToMove
        · simp only [hrank, ↓reduceIte, List.mem_filterMap]
          constructor
          · rintro ⟨pk, _, hif⟩
            split at hif
            · injection hif with hm; subst hm; exact ⟨rfl, rfl, ‹_›⟩
            · contradiction
          · rintro ⟨rfl, rfl, hleg⟩
            rcases hleg.1 with ⟨_, _, hpiece⟩
            simp only [hfrom, hpawn] at hpiece
            have hpromo := hpiece.2.2.1
            have hisSome : m.promotion.isSome = true := hpromo.mp hrank
            cases hp : m.promotion with
            | none => simp [hp] at hisSome
            | some pk =>
              refine ⟨pk, PromotionPiece.mem_all pk, ?_⟩
              have hm : (⟨m.fromSq, m.toSq, some pk⟩ : Move) = m := by
                cases m; simp_all
              rw [hm, if_pos hleg]
        · simp only [hrank, ↓reduceIte]
          constructor
          · intro hmem
            split at hmem
            · simp only [List.mem_singleton] at hmem
              subst hmem; exact ⟨rfl, rfl, ‹_›⟩
            · simp at hmem
          · rintro ⟨rfl, rfl, hleg⟩
            rcases hleg.1 with ⟨_, _, hpiece⟩
            simp only [hfrom, hpawn] at hpiece
            have hpromo := hpiece.2.2.1
            have hnotSome : ¬ m.promotion.isSome = true := fun hs => hrank (hpromo.mpr hs)
            cases hp : m.promotion with
            | none =>
              have hm : (⟨m.fromSq, m.toSq, none⟩ : Move) = m := by
                cases m; simp_all
              rw [hm, if_pos hleg]
              simp
            | some pk => simp [hp] at hnotSome
      · simp only [hpawn, ↓reduceIte]
        constructor
        · intro hmem
          split at hmem
          · simp only [List.mem_singleton] at hmem
            subst hmem; exact ⟨rfl, rfl, ‹_›⟩
          · simp at hmem
        · rintro ⟨rfl, rfl, hleg⟩
          rcases hleg.1 with ⟨_, _, hpiece⟩
          simp only [hfrom] at hpiece
          have hnone : m.promotion = none := by
            rcases hpiece with ⟨_, hk⟩
            cases hpk : piece.kind with
            | pawn => exact absurd hpk hpawn
            | king =>
              simp only [hpk] at hk
              rcases hk with ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp
            | knight | bishop | rook | queen =>
              simp only [hpk] at hk
              exact hk.1
          have hm : (⟨m.fromSq, m.toSq, none⟩ : Move) = m := by
            cases m; simp_all
          rw [hm, if_pos hleg]
          simp
    · simp only [hcol, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨rfl, _, hleg⟩
      rcases hleg.1 with ⟨_, _, hpiece⟩
      simp only [hfrom] at hpiece
      exact hcol hpiece.1

/-- All legal moves from one square, including all legal promotions. -/
def legalMovesFrom (pos : Position) (fromSq : Square) : List Move :=
  match pos.board fromSq with
  | some piece =>
    if piece.color = pos.sideToMove then
      Square.allCoords.flatMap fun r =>
      Square.allCoords.flatMap fun f =>
        legalMovesForPiece pos fromSq ⟨f, r⟩ piece.kind
    else []
  | none => []

/-- Hoisting the origin check out of the destination loop preserves the list. -/
theorem legalMovesFrom_eq (pos : Position) (src : Square) :
    legalMovesFrom pos src = (Square.allCoords.flatMap fun r =>
      Square.allCoords.flatMap fun f => legalMovesBetween pos src ⟨f, r⟩) := by
  unfold legalMovesFrom legalMovesBetween
  cases pos.board src with
  | none => simp
  | some p => by_cases h : p.color = pos.sideToMove <;> simp [h]

/-- The finite list of all legal moves in `pos`, factored by `Fin 8 × Fin 8`
    so kernel reduction stays shallow. -/
def legalMoves (pos : Position) : List Move :=
  Square.allCoords.flatMap fun r =>
  Square.allCoords.flatMap fun f => legalMovesFrom pos ⟨f, r⟩

theorem mem_legalMoves_iff (pos : Position) (m : Move) :
    m ∈ legalMoves pos ↔ IsLegalMove pos m := by
  simp only [legalMoves, legalMovesFrom_eq, List.mem_flatMap, mem_legalMovesBetween_iff]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, h⟩
    exact h
  · intro h
    exact ⟨m.fromSq.rank, Square.mem_allCoords _, m.fromSq.file, Square.mem_allCoords _,
      m.toSq.rank, Square.mem_allCoords _, m.toSq.file, Square.mem_allCoords _, rfl, rfl, h⟩

theorem nodup_legalMovesBetween (pos : Position) (src dst : Square) :
    (legalMovesBetween pos src dst).Nodup := by
  unfold legalMovesBetween legalMovesForPiece
  dsimp only
  split <;> try exact List.nodup_nil
  split <;> try exact List.nodup_nil
  split
  · split
    · have h : PromotionPiece.all.Nodup := by decide
      apply List.pairwise_filterMap.mpr
      refine List.Pairwise.imp ?_ h
      intro a b hne x hx y hy heq
      subst y
      split at hx <;> split at hy <;> simp only [Option.some.injEq, reduceCtorEq] at hx hy
      · exact hne (Option.some.inj (congrArg Move.promotion (hx.trans hy.symm)))
      all_goals contradiction
    · split <;> simp
  · split <;> simp

/-- Lists indexed by distinct squares are disjoint when each move carries
    its indexing square as its origin or destination. -/
private theorem nodup_by_square (key : Move → Square) (f : Square → List Move)
    (h : ∀ sq, (f sq).Nodup) (hk : ∀ sq m, m ∈ f sq → key m = sq) :
    (Square.allCoords.flatMap fun r =>
      Square.allCoords.flatMap fun c => f ⟨c, r⟩).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    apply List.pairwise_flatMap.mpr
    refine ⟨fun c _ => h ⟨c, r⟩, List.Pairwise.imp ?_ Square.nodup_allCoords⟩
    intro a b hne x hx y hy heq
    subst y
    exact hne (congrArg Square.file ((hk _ _ hx).symm.trans (hk _ _ hy)))
  · refine List.Pairwise.imp ?_ Square.nodup_allCoords
    intro a b hne x hx y hy heq
    subst y
    obtain ⟨_, _, h₁⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, h₂⟩ := List.mem_flatMap.mp hy
    exact hne (congrArg Square.rank ((hk _ _ h₁).symm.trans (hk _ _ h₂)))

/-- Each move occurs at most once. Together with `mem_legalMoves_iff`, this
    gives exactly one occurrence of each legal move, including each promotion choice. -/
theorem nodup_legalMoves (pos : Position) : (legalMoves pos).Nodup := by
  refine nodup_by_square Move.fromSq (legalMovesFrom pos) ?_ ?_
  · intro src
    rw [legalMovesFrom_eq]
    exact nodup_by_square Move.toSq (legalMovesBetween pos src)
      (nodup_legalMovesBetween pos src)
      (fun dst m hm => ((mem_legalMovesBetween_iff pos src dst m).mp hm).2.1)
  · intro src m hm
    simp only [legalMovesFrom_eq, List.mem_flatMap, mem_legalMovesBetween_iff] at hm
    obtain ⟨_, _, _, _, heq, _⟩ := hm
    exact heq

/-! ## Checkmate, Stalemate, and Dead Positions (FIDE Art. 5) -/

/-- Whether the side to move has at least one legal move. -/
def HasLegalMove (pos : Position) : Prop :=
  ∃ m : Move, IsLegalMove pos m

theorem hasLegalMove_iff_nonempty (pos : Position) :
    HasLegalMove pos ↔ legalMoves pos ≠ [] := by
  constructor
  · rintro ⟨m, hm⟩ hnil
    have hmem : m ∈ legalMoves pos := (mem_legalMoves_iff pos m).mpr hm
    simp [hnil] at hmem
  · intro hne
    cases hl : legalMoves pos with
    | nil => exact absurd hl hne
    | cons m _ =>
      exact ⟨m, (mem_legalMoves_iff pos m).mp (by simp [hl])⟩

instance decidableHasLegalMove (pos : Position) : Decidable (HasLegalMove pos) :=
  decidable_of_iff (legalMoves pos ≠ []) (hasLegalMove_iff_nonempty pos).symm

/-- Checkmate (FIDE Art. 5.1.1): the side to move is in check and has no legal moves. -/
def IsCheckmate (pos : Position) : Prop :=
  InCheck pos.board pos.sideToMove ∧ ¬ HasLegalMove pos

instance decidableIsCheckmate (pos : Position) : Decidable (IsCheckmate pos) := by
  unfold IsCheckmate
  infer_instance

/-- Stalemate (FIDE Art. 5.2.1): the side to move is not in check and has no legal moves. -/
def IsStalemate (pos : Position) : Prop :=
  ¬ InCheck pos.board pos.sideToMove ∧ ¬ HasLegalMove pos

instance decidableIsStalemate (pos : Position) : Decidable (IsStalemate pos) := by
  unfold IsStalemate
  infer_instance

theorem not_checkmate_and_stalemate (pos : Position) :
    ¬ (IsCheckmate pos ∧ IsStalemate pos) := by
  rintro ⟨⟨hchk, _⟩, ⟨hnchk, _⟩⟩
  exact hnchk hchk

/-- Reachability of positions via zero or more legal moves (ignoring draw claims and
    repetition/75-move counters), used to formalize FIDE Art. 5.2.2 dead positions. -/
inductive LegalReachable : Position → Position → Prop where
  | refl (p : Position) : LegalReachable p p
  | step {p r : Position} (m : Move) :
      IsLegalMove p m → LegalReachable (applyMove p m) r → LegalReachable p r

/-- Dead position (FIDE Art. 5.2.2): neither player can checkmate the opponent's king
    with any series of legal moves. -/
def IsDeadPosition (pos : Position) : Prop :=
  ¬ ∃ q : Position, LegalReachable pos q ∧ IsCheckmate q

theorem not_checkmate_of_deadPosition {pos : Position} (hd : IsDeadPosition pos) :
    ¬ IsCheckmate pos :=
  fun hcm => hd ⟨pos, LegalReachable.refl pos, hcm⟩

/-! ## Position Identity for Repetition (FIDE Art. 9.2.3) -/

/-- At most two candidate en passant captures onto `pos.enPassant`. -/
def enPassantCandidates (pos : Position) : List Move :=
  match pos.enPassant with
  | none => []
  | some epSq =>
    let fromRank : Int := (epSq.rank.val : Int) - pawnDir pos.sideToMove
    let left := Square.ofInt? ((epSq.file.val : Int) - 1) fromRank
    let right := Square.ofInt? ((epSq.file.val : Int) + 1) fromRank
    [left, right].filterMap fun sq? => sq?.map fun sq => ⟨sq, epSq, none⟩

/-- Whether there exists at least one legal en passant capture in `pos`. -/
def HasLegalEnPassant (pos : Position) : Prop :=
  ∃ m : Move, IsLegalMove pos m ∧ IsEnPassantMove pos m

private theorem mem_enPassantCandidates_of_isEnPassant {pos : Position} {m : Move}
    (hep : IsEnPassantMove pos m) : m ∈ enPassantCandidates pos := by
  rcases hep with ⟨_, hdf, hdr, _, hposEP, _, _, hprom⟩
  unfold enPassantCandidates
  rw [hposEP]
  simp only [List.mem_filterMap, List.mem_cons, List.not_mem_nil, or_false]
  have hfr : (m.toSq.rank.val : Int) - pawnDir pos.sideToMove = (m.fromSq.rank.val : Int) := by
    simp only [Square.rankDiff] at hdr
    omega
  have hfile : (m.toSq.file.val : Int) - 1 = (m.fromSq.file.val : Int) ∨
      (m.toSq.file.val : Int) + 1 = (m.fromSq.file.val : Int) := by
    simp only [Square.fileDiff] at hdf
    omega
  have hofInt : Square.ofInt? (m.fromSq.file.val : Int) (m.fromSq.rank.val : Int) = some m.fromSq := by
    unfold Square.ofInt?
    have hf := m.fromSq.file.isLt
    have hr := m.fromSq.rank.isLt
    rw [dif_pos ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hf⟩,
        dif_pos ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr hr⟩]
    rfl
  rcases hfile with hleft | hright
  · refine ⟨some m.fromSq, Or.inl ?_, ?_⟩
    · rw [hleft, hfr, hofInt]
    · cases m; simp_all
  · refine ⟨some m.fromSq, Or.inr ?_, ?_⟩
    · rw [hright, hfr, hofInt]
    · cases m; simp_all

theorem hasLegalEnPassant_iff_exists_mem (pos : Position) :
    HasLegalEnPassant pos ↔ ∃ m ∈ enPassantCandidates pos, IsLegalMove pos m ∧ IsEnPassantMove pos m := by
  constructor
  · rintro ⟨m, hleg, hep⟩
    exact ⟨m, mem_enPassantCandidates_of_isEnPassant hep, hleg, hep⟩
  · rintro ⟨m, _, hleg, hep⟩
    exact ⟨m, hleg, hep⟩

instance decidableHasLegalEnPassant (pos : Position) : Decidable (HasLegalEnPassant pos) :=
  decidable_of_iff (∃ m ∈ enPassantCandidates pos, IsLegalMove pos m ∧ IsEnPassantMove pos m)
    (hasLegalEnPassant_iff_exists_mem pos).symm

/-- The effective en passant square for repetition identity (FIDE Art. 9.2.3.1):
    `some sq` iff an en passant capture onto `sq` is actually legal in `pos`. -/
def effectiveEnPassant (pos : Position) : Option Square :=
  if HasLegalEnPassant pos then pos.enPassant else none

/-- Canonical position key for threefold and fivefold repetition (FIDE Art. 9.2.3).
    Two positions are considered the same iff they have the same board, side to move,
    effective castling rights, and legal en passant availability. -/
structure PositionKey where
  board : Board
  sideToMove : Color
  castling : CastlingRights
  effectiveEnPassant : Option Square
  deriving DecidableEq

/-- Extract the FIDE Art. 9.2.3 repetition key of a position. -/
def positionKey (pos : Position) : PositionKey where
  board := pos.board
  sideToMove := pos.sideToMove
  castling := effectiveCastling pos
  effectiveEnPassant := effectiveEnPassant pos

/-- A stale flag cannot reappear after a move. Even the raw successor
    positions agree when the starting keys agree. -/
theorem applyMove_eq_of_positionKey_eq {p₁ p₂ : Position}
    (hkey : positionKey p₁ = positionKey p₂) (m : Move) : applyMove p₁ m = applyMove p₂ m := by
  have hb : p₁.board = p₂.board := congrArg PositionKey.board hkey
  have hc : p₁.sideToMove = p₂.sideToMove := congrArg PositionKey.sideToMove hkey
  have hcr : effectiveCastling p₁ = effectiveCastling p₂ := congrArg PositionKey.castling hkey
  simp only [applyMove, hb, hc, hcr]

private theorem isLegalMove_of_positionKey_eq {p₁ p₂ : Position} {m : Move}
    (hkey : positionKey p₁ = positionKey p₂) (hleg : IsLegalMove p₁ m) : IsLegalMove p₂ m := by
  have hb : p₁.board = p₂.board := congrArg PositionKey.board hkey
  have hc : p₁.sideToMove = p₂.sideToMove := congrArg PositionKey.sideToMove hkey
  have hcr : effectiveCastling p₁ = effectiveCastling p₂ := congrArg PositionKey.castling hkey
  have transfer : IsEnPassantMove p₁ m → IsEnPassantMove p₂ m := by
    intro he
    have h₁ : HasLegalEnPassant p₁ := ⟨m, hleg, he⟩
    have hep : effectiveEnPassant p₁ = effectiveEnPassant p₂ :=
      congrArg PositionKey.effectiveEnPassant hkey
    simp only [effectiveEnPassant, if_pos h₁] at hep
    split at hep
    · simpa only [IsEnPassantMove, hb, hc, hep] using he
    · exact absurd (hep.symm.trans he.2.2.2.2.1) (by simp)
  rcases p₁ with ⟨b₁, c₁, cr₁, ep₁⟩
  rcases p₂ with ⟨b₂, c₂, cr₂, ep₂⟩
  simp only at hb hc
  subst hb; subst hc
  rcases hleg with ⟨hpseudo, hnochk⟩
  refine ⟨?_, ?_⟩
  · rcases hpseudo with ⟨hne, htarget, hfrom⟩
    refine ⟨hne, htarget, ?_⟩
    cases hsq : b₁ m.fromSq with
    | none => simp [hsq] at hfrom
    | some piece =>
      simp only [hsq] at hfrom ⊢
      rcases hfrom with ⟨hcol, hkind⟩
      refine ⟨hcol, ?_⟩
      cases hk : piece.kind with
      | pawn =>
        simp only [hk] at hkind ⊢
        rcases hkind with ⟨hbp, hpr, hcases⟩
        refine ⟨hbp, hpr, ?_⟩
        rcases hcases with h1 | h2 | h3 | hep
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (transfer hep)))
      | king => simpa only [hk, IsCastleMove, hcr] using hkind
      | knight | bishop | rook | queen =>
        simpa [hk] using hkind
  · simpa [applyMove] using hnochk

/-- Sanity check for FIDE Art. 9.2.3: positions with the same `PositionKey` have the
    exact same set of legal moves. -/
theorem isLegalMove_iff_of_positionKey_eq {p₁ p₂ : Position}
    (hkey : positionKey p₁ = positionKey p₂) (m : Move) :
    IsLegalMove p₁ m ↔ IsLegalMove p₂ m := by
  exact ⟨isLegalMove_of_positionKey_eq hkey, isLegalMove_of_positionKey_eq hkey.symm⟩

end SolveChess
