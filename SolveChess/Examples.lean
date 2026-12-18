import SolveChess.Solution

/-!
# Kernel-Verified Sanity Checks of the Chess Formalization

This module verifies key properties of our 2023 FIDE Laws of Chess formalization
directly inside Lean's kernel:
- White has 20 legal opening moves, and Black has 20 legal replies after `1. e4`
- After `1. f3 e5 2. g4`, Black can force mate with `Qh4#`
- Castling works when unattacked and is forbidden when moving through check
- En passant capture works, and a horizontally pinned en passant capture is illegal
  with `effectiveEnPassant = none` (FIDE Art. 9.2.3.1)
- Threefold repetition enables both declared-move (Art. 9.2.1) and immediate (Art. 9.2.2) claims
- King vs. King is a provable dead position (FIDE Art. 5.2.2)
- Queenside castling, rook captures, all promotions, stalemate, and the 50/75-move rules
-/

namespace SolveChess.Examples

/-! ## Opening Move Counts -/

def move_e4 : Move := ⟨Square.e2, Square.e4, none⟩
def move_f3 : Move := ⟨Square.f2, Square.f3, none⟩
def move_e5 : Move := ⟨Square.e7, Square.e5, none⟩
def move_g4 : Move := ⟨Square.g2, Square.g4, none⟩
def move_Qh4 : Move := ⟨Square.d8, Square.h4, none⟩

theorem e4_is_legal : IsLegalMove initialPosition move_e4 := by
  decide

theorem initialPosition_has_20_legal_moves :
    (legalMoves initialPosition).length = 20 := by
  decide

theorem after_e4_black_has_20_legal_replies :
    (legalMoves (applyMove initialPosition move_e4)).length = 20 := by
  decide

/-! ## Fool's Mate and `Ongoing initialState` -/

def foolsPos1 : Position := applyMove initialPosition move_f3
def foolsPos2 : Position := applyMove foolsPos1 move_e5
def foolsPos3 : Position := applyMove foolsPos2 move_g4
def foolsPos4 : Position := applyMove foolsPos3 move_Qh4

theorem fools_step1 : IsLegalMove initialPosition move_f3 := by decide
theorem fools_step2 : IsLegalMove foolsPos1 move_e5 := by decide
theorem fools_step3 : IsLegalMove foolsPos2 move_g4 := by decide
theorem fools_step4 : IsLegalMove foolsPos3 move_Qh4 := by decide

theorem foolsMate_is_checkmate : IsCheckmate foolsPos4 := by decide

def foolsState4 : GameState :=
  stepState (stepState (stepState (stepState initialState move_f3) move_e5) move_g4) move_Qh4

theorem foolsMate_blackWins : AutomaticOutcome foolsState4 .blackWins :=
  AutomaticOutcome.checkmate foolsMate_is_checkmate

/-- Checkmate is legally reachable from the starting position (via Fool's Mate),
    so the starting position is not a dead position. -/
theorem initialPosition_not_dead : ¬ IsDeadPosition initialPosition := by
  intro hd
  apply hd
  refine ⟨foolsPos4, ?_, foolsMate_is_checkmate⟩
  exact LegalReachable.step move_f3 fools_step1
    (LegalReachable.step move_e5 fools_step2
      (LegalReachable.step move_g4 fools_step3
        (LegalReachable.step move_Qh4 fools_step4
          (LegalReachable.refl foolsPos4))))

/-- The standard starting state is ongoing (not automatically terminated). -/
theorem initialState_ongoing : Ongoing initialState := by
  rintro ⟨o, haut⟩
  cases haut with
  | checkmate hcm => exact absurd hcm (by decide)
  | stalemate hst => exact absurd hst (by decide)
  | deadPosition hd => exact initialPosition_not_dead hd
  | fivefoldRepetition _ hrep =>
    have : repetitionCount initialState = 1 := by decide
    omega
  | seventyFiveMoveRule _ hclk =>
    have : initialState.halfMoveClock = 0 := rfl
    omega

/-! ## A verified strategy after 1. f3 e5 2. g4 -/

-- A legal move to a position where mate remains possible rules out
-- stalemate, checkmate, and a dead position at its source.
private theorem ongoingBefore {s : GameState} {m : Move}
    (hm : IsLegalMove s.position m) (hlive : ¬ IsDeadPosition (stepState s m).position)
    (hrep : repetitionCount s < 5) (hclock : s.halfMoveClock < 150) : Ongoing s := by
  rintro ⟨_, h⟩
  cases h with
  | checkmate h => exact h.2 ⟨m, hm⟩
  | stalemate h => exact h.2 ⟨m, hm⟩
  | deadPosition h =>
    apply hlive
    rintro ⟨q, hpath, hmate⟩
    exact h ⟨q, .step m hm hpath, hmate⟩
  | fivefoldRepetition _ h => exact Nat.not_le_of_lt hrep h
  | seventyFiveMoveRule _ h => exact Nat.not_le_of_lt hclock h

def foolsState3 := stepState (stepState (stepState initialState move_f3) move_e5) move_g4

theorem foolsState3_ongoing : Ongoing foolsState3 :=
  ongoingBefore (m := move_Qh4) fools_step4
    (fun hd => not_checkmate_of_deadPosition hd foolsMate_is_checkmate)
    (Nat.lt_of_le_of_lt List.count_le_length (by decide)) (by decide)

theorem foolsOpening_legal : LegalLine initialState [move_f3, move_e5, move_g4] := by
  have h2 : Ongoing (stepState (stepState initialState move_f3) move_e5) :=
    ongoingBefore (m := move_g4) fools_step3 foolsState3_ongoing.not_deadPosition
      (Nat.lt_of_le_of_lt List.count_le_length (by decide)) (by decide)
  have h1 : Ongoing (stepState initialState move_f3) :=
    ongoingBefore (m := move_e5) fools_step2 h2.not_deadPosition
      (Nat.lt_of_le_of_lt List.count_le_length (by decide)) (by decide)
  exact ⟨⟨initialState_ongoing, fools_step1⟩, ⟨h1, fools_step2⟩, ⟨h2, fools_step3⟩, trivial⟩

theorem foolsState3_reachable : ReachableState foolsState3 :=
  (replay _ foolsOpening_legal).property

example : ¬ LegalLine initialState [⟨Square.e2, Square.e5, none⟩] := by
  intro h
  exact (by decide : ¬ IsLegalMove initialPosition ⟨Square.e2, Square.e5, none⟩) h.1.2

theorem no_move_after_mate (m : Move) : ¬ LegalLine foolsState4 [m] := by
  intro h
  exact h.1.1 ⟨_, foolsMate_blackWins⟩

/-- Only Black's first move is needed from this state. -/
def mateInOne : Strategy .black := fun _ => .move move_Qh4

theorem mateInOne_wins : ForcesWin .black mateInOne foolsState3 :=
  Guarantees.ownMove foolsState3_ongoing rfl rfl fools_step4
    (Guarantees.terminal foolsMate_blackWins rfl)

def foolsSolution : SolutionFrom foolsState3 :=
  .blackWins mateInOne mateInOne_wins

example : foolsSolution.outcome = .blackWins := rfl

-- Exercise the data as well as checking its proof.
#guard foolsSolution.outcome == .blackWins
#guard mateInOne foolsState3 == .move move_Qh4

-- Detect accidental dependencies on classical choice in the specification,
-- the termination argument, and the concrete strategy proof.
/-- info: 'SolveChess.WeakSolution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms WeakSolution

/-- info: 'SolveChess.stateMeasure_lt_of_ongoing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms stateMeasure_lt_of_ongoing

/-- info: 'SolveChess.Examples.foolsSolution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms foolsSolution

/-! ## En Passant and Horizontal Pin (FIDE Art. 9.2.3.1) -/

/-- Position with White king on a5, White pawn on d5, Black pawn on e5, Black king on e8,
    and `enPassant = some e6`. Unpinned en passant is legal. -/
def unpinnedEPPos : Position where
  board :=
    (((Board.empty.set Square.a5 (some ⟨.white, .king⟩)).set
      Square.d5 (some ⟨.white, .pawn⟩)).set
      Square.e5 (some ⟨.black, .pawn⟩)).set
      Square.e8 (some ⟨.black, .king⟩)
  sideToMove := .white
  castling := CastlingRights.none
  enPassant := some Square.e6

def move_dxe6 : Move := ⟨Square.d5, Square.e6, none⟩

theorem unpinnedEP_legal : IsLegalMove unpinnedEPPos move_dxe6 := by decide

theorem unpinnedEP_effective : effectiveEnPassant unpinnedEPPos = some Square.e6 := by decide

/-- Same position plus a Black rook on h5: capturing `d5xe6` en passant removes both pawns
    from rank 5 and exposes White's king on a5 to the rook on h5, so en passant is illegal
    and `effectiveEnPassant` is `none` (FIDE Art. 9.2.3.1). -/
def pinnedEPPos : Position :=
  { unpinnedEPPos with board := unpinnedEPPos.board.set Square.h5 (some ⟨.black, .rook⟩) }

theorem pinnedEP_illegal : ¬ IsLegalMove pinnedEPPos move_dxe6 := by decide

theorem pinnedEP_effective_none : effectiveEnPassant pinnedEPPos = none := by decide

theorem pinnedEP_key_eq_without_ep :
    positionKey pinnedEPPos = positionKey { pinnedEPPos with enPassant := none } := by
  decide

/-! ## Castling Through Check (FIDE Art. 3.8.2) -/

def castleClearPos : Position where
  board :=
    ((Board.empty.set Square.e1 (some ⟨.white, .king⟩)).set
      Square.h1 (some ⟨.white, .rook⟩)).set
      Square.e8 (some ⟨.black, .king⟩)
  sideToMove := .white
  castling := { CastlingRights.none with whiteKingSide := true }
  enPassant := none

def move_OO : Move := ⟨Square.e1, Square.g1, none⟩

theorem castle_legal_when_clear : IsLegalMove castleClearPos move_OO := by decide

def castleThroughCheckPos : Position :=
  { castleClearPos with board := castleClearPos.board.set Square.f8 (some ⟨.black, .rook⟩) }

theorem castle_illegal_through_check : ¬ IsLegalMove castleThroughCheckPos move_OO := by decide

/-! ## Threefold Repetition Claims (FIDE Art. 9.2.1 & 9.2.2) -/

def mNf3 : Move := ⟨Square.g1, Square.f3, none⟩
def mNf6 : Move := ⟨Square.g8, Square.f6, none⟩
def mNg1 : Move := ⟨Square.f3, Square.g1, none⟩
def mNg8 : Move := ⟨Square.f6, Square.g8, none⟩

private theorem position_ext {p₁ p₂ : Position}
    (hb : p₁.board = p₂.board) (hc : p₁.sideToMove = p₂.sideToMove)
    (hcr : p₁.castling = p₂.castling) (hep : p₁.enPassant = p₂.enPassant) :
    p₁ = p₂ := by
  cases p₁; cases p₂; simp_all

/-- One full knight cycle `1. Nf3 Nf6 2. Ng1 Ng8` returns to the exact starting position. -/
theorem knightCycle_returns_initial :
    applyMove (applyMove (applyMove (applyMove initialPosition mNf3) mNf6) mNg1) mNg8 =
    initialPosition := by
  refine position_ext ?_ (by decide) (by decide) (by decide)
  funext sq
  revert sq
  decide

/-- State after `1. Nf3 Nf6 2. Ng1 Ng8 3. Nf3 Nf6 4. Ng1` (Black to move). -/
def beforeThirdRep : GameState :=
  let s1 := stepState initialState mNf3
  let s2 := stepState s1 mNf6
  let s3 := stepState s2 mNg1
  let s4 := stepState s3 mNg8
  let s5 := stepState s4 mNf3
  let s6 := stepState s5 mNf6
  stepState s6 mNg1

private theorem stepState_position_eq (s : GameState) (m : Move) :
    (stepState s m).position = applyMove s.position m := rfl

private theorem beforeThirdRep_position :
    beforeThirdRep.position =
      applyMove (applyMove (applyMove initialPosition mNf3) mNf6) mNg1 := by
  unfold beforeThirdRep
  simp only [stepState_position_eq, initialState]
  rw [knightCycle_returns_initial]

private theorem thirdRep_position :
    (stepState beforeThirdRep mNg8).position = initialPosition := by
  rw [stepState_position_eq, beforeThirdRep_position, knightCycle_returns_initial]

private theorem thirdRep_count_ge_three :
    repetitionCount (stepState beforeThirdRep mNg8) ≥ 3 := by
  unfold repetitionCount
  rw [thirdRep_position]
  -- Unfold history of the 8-ply game and collapse the two cycle returns to `initialPosition`.
  change (positionKey (applyMove beforeThirdRep.position mNg8) ::
    positionKey (applyMove (stepState (stepState (stepState (stepState (stepState (stepState initialState mNf3) mNf6) mNg1) mNg8) mNf3) mNf6).position mNg1) ::
    positionKey (applyMove (stepState (stepState (stepState (stepState (stepState initialState mNf3) mNf6) mNg1) mNg8) mNf3).position mNf6) ::
    positionKey (applyMove (stepState (stepState (stepState (stepState initialState mNf3) mNf6) mNg1) mNg8).position mNf3) ::
    positionKey (applyMove (stepState (stepState (stepState initialState mNf3) mNf6) mNg1).position mNg8) ::
    positionKey (applyMove (stepState (stepState initialState mNf3) mNf6).position mNg1) ::
    positionKey (applyMove (stepState initialState mNf3).position mNf6) ::
    positionKey (applyMove initialState.position mNf3) ::
    [positionKey initialPosition]).count (positionKey initialPosition) ≥ 3
  have h8 : applyMove beforeThirdRep.position mNg8 = initialPosition := by
    rw [beforeThirdRep_position, knightCycle_returns_initial]
  have h4 : applyMove (stepState (stepState (stepState initialState mNf3) mNf6) mNg1).position mNg8 =
      initialPosition := by
    simpa [stepState_position_eq] using knightCycle_returns_initial
  rw [h8, h4]
  simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.count_nil]
  omega

theorem can_claim_draw_with_declared_move :
    IsLegalMove beforeThirdRep.position mNg8 ∧ CanClaimDrawAfter beforeThirdRep mNg8 := by
  refine ⟨?_, Or.inl thirdRep_count_ge_three⟩
  rw [beforeThirdRep_position]
  decide

theorem can_claim_draw_now_after_third_rep :
    CanClaimDrawNow (stepState beforeThirdRep mNg8) :=
  Or.inl thirdRep_count_ge_three

/-! ## Dead Position: King vs. King (FIDE Art. 5.2.2) -/

def kingVsKingPos : Position where
  board := (Board.empty.set Square.e1 (some ⟨.white, .king⟩)).set Square.e8 (some ⟨.black, .king⟩)
  sideToMove := .white
  castling := CastlingRights.none
  enPassant := none

private def OnlyNonAdjacentKings (b : Board) : Prop :=
  (∀ sq p, b sq = some p → p.kind = .king) ∧
  ¬ InCheck b .white ∧ ¬ InCheck b .black

private theorem kingAttacks_symm (b : Board) (c₁ c₂ : Color) (s₁ s₂ : Square) :
    PieceAttacks b ⟨c₁, .king⟩ s₁ s₂ → PieceAttacks b ⟨c₂, .king⟩ s₂ s₁ := by
  rintro ⟨hne, hdf, hdr⟩
  refine ⟨Ne.symm hne, ?_, ?_⟩ <;> simp only [Square.fileDiff, Square.rankDiff] at hdf hdr ⊢ <;> omega

private theorem onlyNonAdjacentKings_step {pos : Position} {m : Move}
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
      cases hs : pos.sideToMove <;> simp only [hs] at hcases
      · rcases hcases with ⟨_, _, _, _, hh1, _, _, _, _, _⟩ | ⟨_, _, _, _, ha1, _, _, _, _, _, _⟩
        · exact absurd (honly _ _ hh1) (by decide)
        · exact absurd (honly _ _ ha1) (by decide)
      · rcases hcases with ⟨_, _, _, _, hh8, _, _, _, _, _⟩ | ⟨_, _, _, _, ha8, _, _, _, _, _, _⟩
        · exact absurd (honly _ _ hh8) (by decide)
        · exact absurd (honly _ _ ha8) (by decide)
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
  | step m hleg _ ih => exact ih (onlyNonAdjacentKings_step hinv hleg)

/-- King vs. King is a dead position under FIDE Article 5.2.2:
    no series of legal moves can ever reach checkmate. -/
theorem kingVsKing_is_deadPosition : IsDeadPosition kingVsKingPos := by
  have hinit : OnlyNonAdjacentKings kingVsKingPos.board := by
    refine ⟨?_, by decide, by decide⟩
    intro sq p hsq
    unfold kingVsKingPos at hsq
    simp only [Board.set] at hsq
    split at hsq
    · injection hsq with hp; rw [← hp]
    · split at hsq
      · injection hsq with hp; rw [← hp]
      · simp [Board.empty] at hsq
  rintro ⟨q, hreach, ⟨hchk, _⟩⟩
  rcases onlyNonAdjacentKings_reachable hinit hreach with ⟨_, hnw, hnb⟩
  cases hs : q.sideToMove
  · rw [hs] at hchk; exact hnw hchk
  · rw [hs] at hchk; exact hnb hchk

/-! ## Queenside castling and promotion -/

open Square in
private def queenside : Position where
  board := ((Board.empty.set e1 (some ⟨.white, .king⟩)).set
    a1 (some ⟨.white, .rook⟩)).set e8 (some ⟨.black, .king⟩)
  sideToMove := .white
  castling := { CastlingRights.none with whiteQueenSide := true }
  enPassant := none

private def castleLong : Move := ⟨Square.e1, Square.c1, none⟩

-- The rook must pass through b1, but the king never does.
open Square in
example : ¬ IsLegalMove
    { queenside with board := queenside.board.set b1 (some ⟨.white, .knight⟩) }
    castleLong := by decide

open Square in
example : IsLegalMove
    { queenside with board := queenside.board.set b8 (some ⟨.black, .rook⟩) }
    castleLong := by decide

-- Rxa1+ forfeits both queenside rights and preserves White's kingside right.
open Square in
example :
    let p := { castleClearPos with
      board := (castleClearPos.board.set a1 (some ⟨.white, .rook⟩)).set a8 (some ⟨.black, .rook⟩)
      sideToMove := Color.black
      castling := { CastlingRights.all with blackKingSide := false } }
    let m : Move := ⟨a8, a1, none⟩
    IsLegalMove p m ∧ (applyMove p m).castling = castleClearPos.castling ∧
      resetsHalfMoveClock p m = true := by decide

open Square in
private def promotionPos : Position :=
  { kingVsKingPos with board := kingVsKingPos.board.set b7 (some ⟨.white, .pawn⟩) }

open Square in
example : ¬ IsLegalMove promotionPos ⟨b7, b8, none⟩ := by decide

open Square in
theorem promotion_choices (pk : PromotionPiece) :
    let m : Move := ⟨b7, b8, some pk⟩
    IsLegalMove promotionPos m ∧ resetsHalfMoveClock promotionPos m = true ∧
      (applyMove promotionPos m).board b8 = some ⟨.white, pk.toPieceKind⟩ := by
  cases pk <;> decide

/-! ## Draw boundaries in isolated positions -/

-- These synthetic clock values test the rules independently of reachability.
private def castleState (clock : Nat) : GameState :=
  ⟨queenside, clock, [positionKey queenside]⟩

theorem castle_declared_draw :
    IsLegalMove queenside castleLong ∧
    ¬ CanClaimDrawAfter (castleState 98) castleLong ∧
    ¬ CanClaimDrawNow (castleState 99) ∧
    CanClaimDrawAfter (castleState 99) castleLong ∧
    CanClaimDrawNow (stepState (castleState 99) castleLong) := by decide

theorem castle_automatic_draw :
    AutomaticOutcome (stepState (castleState 149) castleLong) .draw := by
  apply AutomaticOutcome.seventyFiveMoveRule <;> decide

open Square in
private def queenEnding (q : Square) (turn : Color) : Position where
  board := ((Board.empty.set c6 (some ⟨.white, .king⟩)).set
    q (some ⟨.white, .queen⟩)).set a8 (some ⟨.black, .king⟩)
  sideToMove := turn
  castling := CastlingRights.none
  enPassant := none

open Square in
theorem queen_stalemate : IsStalemate (queenEnding b6 .black) := by decide

open Square in
private def beforeLimit : GameState :=
  let p := queenEnding c7 .white
  ⟨p, 149, [positionKey p]⟩

private def mateAtLimit := stepState beforeLimit ⟨Square.c7, Square.b7, none⟩

open Square in
theorem checkmate_precedes_automatic_draw :
    IsLegalAction beforeLimit (.move ⟨c7, b7, none⟩) ∧
    mateAtLimit.halfMoveClock = 150 ∧
    AutomaticOutcome mateAtLimit .whiteWins ∧ ¬ AutomaticOutcome mateAtLimit .draw := by
  have hm : IsLegalMove beforeLimit.position ⟨c7, b7, none⟩ := by decide
  have hmate : IsCheckmate mateAtLimit.position := by decide
  have hong : Ongoing beforeLimit := ongoingBefore hm
    (fun hd => not_checkmate_of_deadPosition hd hmate) (by decide) (by decide)
  have hw : AutomaticOutcome mateAtLimit .whiteWins := .checkmate hmate
  exact ⟨⟨hong, hm⟩, by decide, hw, fun hd => by cases hw.unique hd⟩

end SolveChess.Examples
