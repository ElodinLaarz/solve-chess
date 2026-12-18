import SolveChess.Solution

/-!
# Kernel-Verified Sanity Checks of the Chess Formalization

This module verifies key properties of our 2023 FIDE Laws of Chess formalization
in Lean's kernel, with additional runtime checks for replay and strategies.
- White has 20 legal opening moves, and Black has 20 legal replies after `1. e4`
- After `1. f3 e5 2. g4`, Black can force mate with `Qh4#`
- Castling works when unattacked and is forbidden when moving through check
- En passant capture works, and a horizontally pinned en passant capture is illegal
  with `effectiveEnPassant = none` (FIDE Art. 9.2.3.1)
- Threefold repetition enables declared and immediate claims. Fivefold repetition ends play.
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

/-! ## A verified strategy after 1. f3 e5 2. g4 -/

-- Work backwards from mate to certify the moves before replaying them.
private theorem foolsPrefix_ongoing :
    Ongoing (stepState (stepState (stepState initialState move_f3) move_e5) move_g4) :=
  Ongoing.of_legalMove (m := move_Qh4) fools_step4
    (fun hd => not_checkmate_of_deadPosition hd foolsMate_is_checkmate)
    (Nat.lt_of_le_of_lt List.count_le_length (by decide)) (by decide)

theorem foolsOpening_legal : LegalLine initialState [move_f3, move_e5, move_g4] := by
  have h2 : Ongoing (stepState (stepState initialState move_f3) move_e5) :=
    .of_legalMove (m := move_g4) fools_step3 foolsPrefix_ongoing.not_deadPosition
      (Nat.lt_of_le_of_lt List.count_le_length (by decide)) (by decide)
  have h1 : Ongoing (stepState initialState move_f3) :=
    .of_legalMove (m := move_e5) fools_step2 h2.not_deadPosition
      (Nat.lt_of_le_of_lt List.count_le_length (by decide)) (by decide)
  have h0 : Ongoing initialState :=
    .of_legalMove (m := move_f3) fools_step1 h1.not_deadPosition (by decide) (by decide)
  exact ⟨⟨h0, fools_step1⟩, ⟨h1, fools_step2⟩, ⟨h2, fools_step3⟩, trivial⟩

theorem initialState_ongoing : Ongoing initialState := foolsOpening_legal.1.1

theorem initialPosition_not_dead : ¬ IsDeadPosition initialPosition :=
  initialState_ongoing.not_deadPosition

def foolsState3 : GameState := (replay _ foolsOpening_legal).val

theorem foolsState3_ongoing : Ongoing foolsState3 := foolsPrefix_ongoing

theorem foolsState3_reachable : ReachableState foolsState3 :=
  (replay _ foolsOpening_legal).property

def foolsState4 : GameState := stepState foolsState3 move_Qh4

theorem foolsMate_blackWins : AutomaticOutcome foolsState4 .blackWins :=
  AutomaticOutcome.checkmate foolsMate_is_checkmate

example : ¬ LegalLine initialState [move_f3, move_e5, move_e5] := by
  intro h
  exact (by decide : ¬ IsLegalMove foolsPos2 move_e5) h.2.2.1.2

example (m : Move) : ¬ LegalLine initialState [move_f3, move_e5, move_g4, move_Qh4, m] := by
  intro h
  exact h.2.2.2.2.1.1 ⟨_, foolsMate_blackWins⟩

#guard (replayFrom (replay _ foolsOpening_legal) [move_Qh4]
  ⟨⟨foolsState3_ongoing, fools_step4⟩, trivial⟩).val == foolsState4

theorem no_move_after_mate (m : Move) : ¬ LegalLine foolsState4 [m] := by
  intro h
  exact h.1.1 ⟨_, foolsMate_blackWins⟩

/-- Only Black's first move is needed from this state. -/
def mateInOne : Strategy .black := fun _ => .move move_Qh4

-- This constant strategy only needs to work in the two-state subgame.
example : IsLegalStrategy .black mateInOne foolsState3 := by
  apply IsLegalStrategy.of_local (fun s => s = foolsState3 ∨ s = foolsState4) (.inl rfl)
  · rintro _ (rfl | rfl) hong _
    · exact fools_step4
    · exact (hong ⟨_, foolsMate_blackWins⟩).elim
  · rintro _ m (rfl | rfl) hong _ follows
    · have h : move_Qh4 = m := Action.move.inj (follows rfl)
      exact .inr (by rw [← h]; rfl)
    · exact (hong ⟨_, foolsMate_blackWins⟩).elim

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

/-- info: 'SolveChess.StrongSolution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms StrongSolution

/-- info: 'SolveChess.UltraWeakSolution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms UltraWeakSolution

/-- info: 'SolveChess.LegalLine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LegalLine

/-- info: 'SolveChess.replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms replay

/-- info: 'SolveChess.nodup_legalMoves' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nodup_legalMoves

/-- info: 'SolveChess.WeakSolution.outcome_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms WeakSolution.outcome_unique

/-- info: 'SolveChess.Examples.foolsState3_reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms foolsState3_reachable

/-- info: 'SolveChess.Examples.mateInOne' does not depend on any axioms -/
#guard_msgs in
#print axioms mateInOne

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
  apply Board.ext
  decide

def knightCycle : List Move := [mNf3, mNf6, mNg1, mNg8]

-- Reuse the same four keys after every cycle. This avoids reducing longer
-- chains of board updates when checking the repetition counts in the kernel.
private def cycleStart (n : Nat) : GameState :=
  let p1 := applyMove initialPosition mNf3
  let p2 := applyMove p1 mNf6
  let p3 := applyMove p2 mNg1
  let keys := [positionKey initialPosition, positionKey p3, positionKey p2, positionKey p1]
  ⟨initialPosition, 4 * n, (List.replicate n keys).flatten ++ initialState.history⟩

private theorem cycle_step (n : Nat) :
    knightCycle.foldl stepState (cycleStart n) = cycleStart (n + 1) := by
  simp only [knightCycle, List.foldl_cons, List.foldl_nil, stepState, cycleStart,
    knightCycle_returns_initial, List.replicate_succ, List.flatten_cons, List.append_assoc]
  rw [Nat.mul_succ]
  rfl

private theorem knightCycle_legal (n : Fin 4) : LegalLine (cycleStart n) knightCycle := by
  let s0 := cycleStart n
  let s1 := stepState s0 mNf3
  let s2 := stepState s1 mNf6
  let s3 := stepState s2 mNg1
  have hr : ∀ i : Fin 4,
      let a := cycleStart i
      let b := stepState a mNf3
      let c := stepState b mNf6
      let d := stepState c mNg1
      repetitionCount a < 5 ∧ repetitionCount b < 5 ∧
      repetitionCount c < 5 ∧ repetitionCount d < 5 := by decide
  obtain ⟨r0, r1, r2, r3⟩ := hr n
  have h0 : IsLegalMove s0.position mNf3 := by change IsLegalMove initialPosition _; decide
  have h1 : IsLegalMove s1.position mNf6 := by change IsLegalMove (applyMove initialPosition mNf3) _; decide
  have h2 : IsLegalMove s2.position mNg1 := by
    change IsLegalMove (applyMove (applyMove initialPosition mNf3) mNf6) _
    decide
  have h3 : IsLegalMove s3.position mNg8 := by
    change IsLegalMove (applyMove (applyMove (applyMove initialPosition mNf3) mNf6) mNg1) _
    decide
  have live : ¬ IsDeadPosition (stepState s3 mNg8).position := by
    change ¬ IsDeadPosition (knightCycle.foldl stepState (cycleStart n)).position
    rw [cycle_step]
    exact initialPosition_not_dead
  have o3 : Ongoing s3 := .of_legalMove h3 live r3 (by change 4 * n.val + 1 + 1 + 1 < 150; omega)
  have o2 : Ongoing s2 := .of_legalMove h2 o3.not_deadPosition r2 (by change 4 * n.val + 1 + 1 < 150; omega)
  have o1 : Ongoing s1 := .of_legalMove h1 o2.not_deadPosition r1 (by change 4 * n.val + 1 < 150; omega)
  have o0 : Ongoing s0 := .of_legalMove h0 o1.not_deadPosition r0 (by change 4 * n.val < 150; omega)
  exact ⟨⟨o0, h0⟩, ⟨o1, h1⟩, ⟨o2, h2⟩, ⟨o3, h3⟩, trivial⟩

private theorem cycles_replayed (n : Nat) :
    (List.replicate n knightCycle).flatten.foldl stepState initialState = cycleStart n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append, List.foldl_append, ih]
    simpa using cycle_step n

theorem cycles_legal (n : Nat) (h : n ≤ 4) :
    LegalLine initialState (List.replicate n knightCycle).flatten := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ', List.flatten_append]
    apply (ih (by omega)).append
    rw [cycles_replayed]
    simpa using knightCycle_legal ⟨n, h⟩

theorem beforeThirdRep_legal :
    LegalLine initialState (knightCycle ++ [mNf3, mNf6, mNg1]) := by
  apply (knightCycle_legal 0).append
  rw [cycle_step]
  have h := knightCycle_legal 1
  exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩

/-- After seven plies Black can declare the move that completes the second cycle. -/
def beforeThirdRep : GameState := (replay _ beforeThirdRep_legal).val

private theorem thirdRep : stepState beforeThirdRep mNg8 = cycleStart 2 :=
  cycles_replayed 2

theorem can_claim_draw_with_declared_move :
    IsLegalMove beforeThirdRep.position mNg8 ∧ CanClaimDrawAfter beforeThirdRep mNg8 := by
  refine ⟨by decide, Or.inl ?_⟩
  rw [thirdRep]
  decide

theorem can_claim_draw_now_after_third_rep :
    CanClaimDrawNow (stepState beforeThirdRep mNg8) := by
  rw [thirdRep]
  decide

example : beforeThirdRep.halfMoveClock = 7 ∧ beforeThirdRep.history.length = 8 := by decide

#guard repetitionCount (replay _ (cycles_legal 4 (by decide))).val == 5

-- Exercise compiled replay and board lookup on a long opening. Both kings
-- castle and the line ends in a capture. A deferred board update per lookup
-- used to make this check impractical even at ten plies.
open Square in
#guard
  let moves : List Move :=
    [⟨e2, e4, none⟩, ⟨e7, e5, none⟩, ⟨g1, f3, none⟩, ⟨b8, c6, none⟩, ⟨f1, b5, none⟩, ⟨a7, a6, none⟩,
     ⟨b5, a4, none⟩, ⟨g8, f6, none⟩, ⟨e1, g1, none⟩, ⟨f8, e7, none⟩, ⟨f1, e1, none⟩, ⟨b7, b5, none⟩,
     ⟨a4, b3, none⟩, ⟨d7, d6, none⟩, ⟨c2, c3, none⟩, ⟨e8, g8, none⟩, ⟨h2, h3, none⟩, ⟨c6, a5, none⟩,
     ⟨b3, c2, none⟩, ⟨c7, c5, none⟩, ⟨d2, d4, none⟩, ⟨d8, c7, none⟩, ⟨b1, d2, none⟩, ⟨a5, c6, none⟩,
     ⟨d4, d5, none⟩, ⟨c6, d8, none⟩, ⟨a2, a4, none⟩, ⟨a8, b8, none⟩, ⟨a4, b5, none⟩, ⟨a6, b5, none⟩]
  let final := moves.foldlM (fun s m =>
    if IsLegalMove s.position m then some (stepState s m) else none) initialState
  final.any fun s => s.history.length == 31 && (legalMoves s.position).length == 34

theorem fivefold_boundary :
    let s := (replay _ (cycles_legal 3 (by decide))).val
    let t := (replay _ (cycles_legal 4 (by decide))).val
    Ongoing s ∧ repetitionCount s = 4 ∧ repetitionCount t = 5 ∧
      AutomaticOutcome t .draw := by
  simp only [replay_val, cycles_replayed]
  refine ⟨(knightCycle_legal 3).1.1, by decide, by decide, ?_⟩
  exact .fivefoldRepetition initialState_ongoing.not_checkmate (by decide)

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

open Square

def queenside : Position where
  board := ((Board.empty.set e1 (some ⟨.white, .king⟩)).set
    a1 (some ⟨.white, .rook⟩)).set e8 (some ⟨.black, .king⟩)
  sideToMove := .white
  castling := { CastlingRights.none with whiteQueenSide := true }
  enPassant := none

def castleLong : Move := ⟨e1, c1, none⟩

-- A stale flag cannot split two otherwise identical repetition keys.
-- A blocked path on the starting board still leaves the right intact.
example :
    positionKey { queenside with castling := CastlingRights.all } = positionKey queenside ∧
    positionKey initialPosition ≠ positionKey { initialPosition with castling := .none } := by
  decide

example :
    let p := { queenside with board := queenside.board.set e1 none }
    positionKey p = positionKey { p with castling := .none } := by decide

-- Returning a king to e1 cannot restore a stale queenside right.
example :
    let p := { queenside with
      board := (queenside.board.set e1 none).set e2 (some ⟨.white, .king⟩) }
    let m : Move := ⟨e2, e1, none⟩
    IsLegalMove p m ∧ (applyMove p m).castling = .none := by decide

-- The rook must pass through b1, but the king never does.
example : ¬ IsLegalMove
    { queenside with board := queenside.board.set b1 (some ⟨.white, .knight⟩) }
    castleLong := by decide

example : IsLegalMove
    { queenside with board := queenside.board.set b8 (some ⟨.black, .rook⟩) }
    castleLong := by decide

example :
    let attacked := fun sq => { queenside with
      board := queenside.board.set sq (some ⟨.black, .rook⟩) }
    ¬ IsLegalMove (attacked e7) castleLong ∧ ¬ IsLegalMove (attacked d8) castleLong ∧
    ¬ IsLegalMove (attacked c8) castleLong := by decide

example :
    let p := applyMove queenside castleLong
    p.board e1 = none ∧ p.board a1 = none ∧ p.board c1 = some ⟨.white, .king⟩ ∧
      p.board d1 = some ⟨.white, .rook⟩ ∧ p.castling = .none := by decide

example :
    let p := { queenside with
      board := queenside.board.set h8 (some ⟨.black, .rook⟩)
      sideToMove := Color.black
      castling := { queenside.castling with blackKingSide := true } }
    let m : Move := ⟨e8, g8, none⟩
    let q := applyMove p m
    IsLegalMove p m ∧ q.board e8 = none ∧ q.board h8 = none ∧
      q.board g8 = some ⟨.black, .king⟩ ∧ q.board f8 = some ⟨.black, .rook⟩ ∧
      q.castling = queenside.castling := by decide

-- Rxa1+ forfeits both queenside rights and preserves White's kingside right.
example :
    let p := { castleClearPos with
      board := (castleClearPos.board.set a1 (some ⟨.white, .rook⟩)).set a8 (some ⟨.black, .rook⟩)
      sideToMove := Color.black
      castling := { CastlingRights.all with blackKingSide := false } }
    let m : Move := ⟨a8, a1, none⟩
    IsLegalMove p m ∧ (applyMove p m).castling = castleClearPos.castling ∧
      resetsHalfMoveClock p m = true ∧
      (stepState ⟨p, 99, [positionKey p]⟩ m).halfMoveClock = 0 ∧
      (stepState ⟨p, 149, [positionKey p]⟩ m).halfMoveClock = 0 := by decide

def promotionPos : Position :=
  { kingVsKingPos with board := kingVsKingPos.board.set b7 (some ⟨.white, .pawn⟩) }

example : ¬ IsLegalMove promotionPos ⟨b7, b8, none⟩ := by decide

theorem promotion_choices (pk : PromotionPiece) :
    let m : Move := ⟨b7, b8, some pk⟩
    IsLegalMove promotionPos m ∧ resetsHalfMoveClock promotionPos m = true ∧
      (applyMove promotionPos m).board b8 = some ⟨.white, pk.toPieceKind⟩ := by
  cases pk <;> decide

example : (legalMoves promotionPos).length = 9 := by decide

example : ¬ IsLegalMove initialPosition ⟨e2, e4, some .queen⟩ := by decide

-- Capturing the rook by promotion removes the corresponding castling right.
example :
    let p := { promotionPos with
      board := promotionPos.board.set a8 (some ⟨.black, .rook⟩)
      castling := { CastlingRights.none with blackQueenSide := true } }
    let m : Move := ⟨b7, a8, some .knight⟩
    IsLegalMove p m ∧ (applyMove p m).board a8 = some ⟨.white, .knight⟩ ∧
      (applyMove p m).castling = .none := by decide

example :
    let p := { kingVsKingPos with
      board := kingVsKingPos.board.set b2 (some ⟨.black, .pawn⟩)
      sideToMove := Color.black }
    let m : Move := ⟨b2, b1, some .queen⟩
    IsLegalMove p m ∧ (applyMove p m).board b1 = some ⟨.black, .queen⟩ := by decide

/-! ## Clock resets and en passant -/

-- The board geometry fits a capture, but e5 cannot be the square passed
-- over on a double advance by Black.
example :
    let p := { kingVsKingPos with
      board := (kingVsKingPos.board.set d4 (some ⟨.white, .pawn⟩)).set e4 (some ⟨.black, .pawn⟩)
      enPassant := some e5 }
    ¬ IsLegalMove p ⟨d4, e5, none⟩ ∧ effectiveEnPassant p = none := by decide

example :
    (stepState { initialState with halfMoveClock := 99 } move_e4).halfMoveClock = 0 ∧
    (stepState { initialState with halfMoveClock := 149 } move_e4).halfMoveClock = 0 := by decide

example :
    let after := fun n => stepState ⟨unpinnedEPPos, n, [positionKey unpinnedEPPos]⟩ move_dxe6
    (after 99).halfMoveClock = 0 ∧ (after 149).halfMoveClock = 0 ∧
    (after 149).position.board d5 = none ∧ (after 149).position.board e5 = none ∧
    (after 149).position.board e6 = some ⟨.white, .pawn⟩ := by decide

/-! ## Draw boundaries in isolated positions -/

-- These synthetic clock values test the rules independently of reachability.
def castleState (clock : Nat) : GameState :=
  ⟨queenside, clock, [positionKey queenside]⟩

theorem castle_declared_draw :
    IsLegalMove queenside castleLong ∧
    ¬ CanClaimDrawAfter (castleState 98) castleLong ∧
    ¬ CanClaimDrawNow (castleState 99) ∧
    CanClaimDrawAfter (castleState 99) castleLong ∧
    CanClaimDrawNow (stepState (castleState 99) castleLong) := by decide

-- At 149 plies the position is still live. For the dead-position test alone
-- we can ignore the clock and exhibit a cooperative mating line.
theorem castle_before_automatic_draw : Ongoing (stepState (castleState 148) castleLong) := by
  apply Ongoing.of_legalMove (m := ⟨e8, f7, none⟩) (by decide) _ (by decide) (by decide)
  intro dead
  apply dead
  refine ⟨_, .step ⟨c1, d2, none⟩ (by decide) <|
    .step ⟨f7, g6, none⟩ (by decide) <|
    .step ⟨d2, e3, none⟩ (by decide) <|
    .step ⟨g6, h5, none⟩ (by decide) <|
    .step ⟨e3, f4, none⟩ (by decide) <|
    .step ⟨h5, h4, none⟩ (by decide) <|
    .step ⟨d1, h1, none⟩ (by decide) (.refl _), ?_⟩
  decide

theorem castle_automatic_draw :
    AutomaticOutcome (stepState (castleState 149) castleLong) .draw := by
  apply AutomaticOutcome.seventyFiveMoveRule <;> decide

def queenEnding (q : Square) (turn : Color) : Position where
  board := ((Board.empty.set c6 (some ⟨.white, .king⟩)).set
    q (some ⟨.white, .queen⟩)).set a8 (some ⟨.black, .king⟩)
  sideToMove := turn
  castling := CastlingRights.none
  enPassant := none

theorem queen_stalemate : IsStalemate (queenEnding b6 .black) := by decide

def beforeLimit : GameState :=
  let p := queenEnding c7 .white
  ⟨p, 149, [positionKey p]⟩

def mateAtLimit : GameState := stepState beforeLimit ⟨c7, b7, none⟩

theorem checkmate_precedes_automatic_draw :
    IsLegalAction beforeLimit (.move ⟨c7, b7, none⟩) ∧
    mateAtLimit.halfMoveClock = 150 ∧
    AutomaticOutcome mateAtLimit .whiteWins ∧ ¬ AutomaticOutcome mateAtLimit .draw := by
  have hm : IsLegalMove beforeLimit.position ⟨c7, b7, none⟩ := by decide
  have hmate : IsCheckmate mateAtLimit.position := by decide
  have hong : Ongoing beforeLimit := Ongoing.of_legalMove hm
    (fun hd => not_checkmate_of_deadPosition hd hmate) (by decide) (by decide)
  have hw : AutomaticOutcome mateAtLimit .whiteWins := .checkmate hmate
  exact ⟨⟨hong, hm⟩, by decide, hw, fun hd => by cases hw.unique hd⟩

-- A repeated checkmate cannot occur in a legal game. Use synthetic history
-- to isolate the precedence of checkmate over the fivefold condition.
example :
    let p := mateAtLimit.position
    let s : GameState := ⟨p, 0, List.replicate 5 (positionKey p)⟩
    repetitionCount s = 5 ∧ AutomaticOutcome s .whiteWins ∧ ¬ AutomaticOutcome s .draw := by
  intro p s
  have win : AutomaticOutcome s .whiteWins := .checkmate (by decide)
  exact ⟨by decide, win, fun hd => by cases win.unique hd⟩

/-! ## A draw by declaration or immediate claim -/

/-- Black has only Ka7. Declaring it completes 50 moves. Playing it instead
    lets White claim immediately, even though White could also mate. -/
def claimState : GameState :=
  let p := queenEnding b5 .black
  ⟨p, 99, [positionKey p]⟩

def move_Ka7 : Move := ⟨a8, a7, none⟩

theorem after_Ka7_ongoing : Ongoing (stepState claimState move_Ka7) := by
  apply Ongoing.of_legalMove (m := ⟨b5, b7, none⟩) (by decide) _ (by decide) (by decide)
  exact fun hd => not_checkmate_of_deadPosition hd (by decide)

theorem claimState_ongoing : Ongoing claimState :=
  .of_legalMove (m := move_Ka7) (by decide) after_Ka7_ongoing.not_deadPosition
    (by decide) (by decide)

def claimSolution : SolutionFrom claimState :=
  .draw (fun _ => .claimDrawNow) (by
    refine .oppTurn claimState_ongoing rfl (fun _ => .inr rfl) (fun _ _ _ => .inr rfl) ?_
    intro m hm
    have hmem := (mem_legalMoves_iff _ _).mpr hm
    rw [show legalMoves claimState.position = [move_Ka7] by decide, List.mem_singleton] at hmem
    subst m
    exact .ownDrawNow after_Ka7_ongoing rfl rfl (by decide) (.inr rfl))
    (fun _ => .claimDrawWithMove move_Ka7)
    (.ownDrawWithMove claimState_ongoing rfl rfl (by decide) (by decide) (.inr rfl))

#guard claimSolution.outcome == .draw

/-- info: 'SolveChess.Examples.claimSolution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms claimSolution

end SolveChess.Examples
