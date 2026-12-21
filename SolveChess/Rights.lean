import SolveChess.Contact.Keys
import SolveChess.Reflect.Bounds

/-! # How castling rights affect a defense against White

Give White either or both castling rights. The effective rights still
require the right king and rook. All old White moves and exactly the
same Black moves remain legal. After a common move, only a subset of
the additional rights can survive.
-/

namespace SolveChess.Rights

open Frozen

variable {p q : Position} {m : Move} {k a : Bool}

/-- Try to enable king-side and queen-side castling for White only. -/
def grant (p : Position) (k a : Bool) : Position :=
  { p with castling :=
    { p.castling with
      whiteKingSide := p.castling.whiteKingSide || k
      whiteQueenSide := p.castling.whiteQueenSide || a } }

@[simp] theorem unchanged (p : Position) : grant p false false = p := by
  simp [grant]

private theorem castle (h : IsCastleMove p m) : IsCastleMove (grant p k a) m := by
  simp only [IsCastleMove, grant, effectiveCastling, decide_eq_true_eq, Bool.or_eq_true] at h ⊢
  cases side : p.sideToMove <;> simp only [side] at h
  case black => exact h
  refine ⟨h.1, h.2.imp ?_ ?_⟩ <;> rintro ⟨⟨yes, valid⟩, rest⟩ <;>
    exact ⟨⟨.inl yes, valid⟩, rest⟩

private theorem castle_back (turn : p.sideToMove = .black)
    (h : IsCastleMove (grant p k a) m) : IsCastleMove p m := by
  simpa only [IsCastleMove, grant, turn, effectiveCastling] using h

private theorem transfer (board : p.board = q.board) (side : p.sideToMove = q.sideToMove)
    (ep : p.enPassant = q.enPassant) (castles : IsCastleMove p m → IsCastleMove q m)
    (leg : IsLegalMove p m) : IsLegalMove q m := by
  obtain ⟨⟨diff, target, source⟩, safe⟩ := leg
  refine ⟨⟨diff, by simpa only [board, side] using target, ?_⟩,
    by simpa only [applyMove, board, side] using safe⟩
  cases sq : p.board m.fromSq with
  | none => simp [sq] at source
  | some u =>
    simp only [sq] at source
    rw [← board, sq]
    obtain ⟨color, kind⟩ := source
    refine ⟨color.trans side, ?_⟩
    cases hk : u.kind <;> simp only [hk] at kind ⊢
    case pawn =>
      simpa only [IsPseudoLegalPawnMove, IsEnPassantMove, board, side, ep] using kind
    case king => exact kind.imp_right castles
    all_goals exact kind

theorem legal (leg : IsLegalMove p m) : IsLegalMove (grant p k a) m :=
  transfer (p := p) (q := grant p k a) rfl rfl rfl castle leg

theorem back (turn : p.sideToMove = .black)
    (leg : IsLegalMove (grant p k a) m) : IsLegalMove p m :=
  transfer (p := grant p k a) (q := p) rfl rfl rfl (castle_back turn) leg

theorem mate (h : Mate .white p) : Mate .white (grant p k a) := by
  have turn : p.sideToMove = .black := by
    have := congrArg Color.opponent h.2
    simpa using this
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  rintro ⟨d, leg⟩
  exact h.1.2 ⟨d, back turn leg⟩

theorem same_reset : resetsHalfMoveClock (grant p k a) m = resetsHalfMoveClock p m := by
  rw [reset_eq, reset_eq]
  rfl

private theorem hasEP : HasLegalEnPassant (grant p k a) ↔ HasLegalEnPassant p := by
  constructor
  · rintro ⟨d, valid, ep⟩
    have pawn : p.board d.fromSq = some ⟨p.sideToMove,.pawn⟩ := ep.1
    refine ⟨d, ?_, ep⟩
    simpa only [IsLegalMove, IsPseudoLegalMove, grant, pawn, IsPseudoLegalPawnMove,
      IsEnPassantMove, applyMove] using valid
  rintro ⟨d, valid, ep⟩
  exact ⟨d, legal valid, ep⟩

theorem effectiveEP : effectiveEnPassant (grant p k a) = effectiveEnPassant p := by
  simp only [effectiveEnPassant, hasEP]
  rfl

theorem congr (eq : positionKey p = positionKey q) :
    positionKey (grant p k a) = positionKey (grant q k a) := by
  have board : p.board = q.board := congrArg PositionKey.board eq
  have side : p.sideToMove = q.sideToMove := congrArg PositionKey.sideToMove eq
  have ep : effectiveEnPassant p = effectiveEnPassant q :=
    congrArg PositionKey.effectiveEnPassant eq
  have cr : effectiveCastling p = effectiveCastling q := congrArg PositionKey.castling eq
  have same : effectiveCastling (grant p k a) = effectiveCastling (grant q k a) := by
    simp only [effectiveCastling, grant, board, CastlingRights.mk.injEq,
      decide_eq_decide, Bool.or_eq_true] at cr ⊢
    grind
  simp only [positionKey, effectiveEP, same, ep]
  simp only [grant, side, board]

/-- A move can remove the benefit but cannot reverse it. -/
theorem successor (p : Position) (k a : Bool) (m : Move) :
    ∃ k' a', applyMove (grant p k a) m = grant (applyMove p m) k' a' := by
  let cr := (applyMove (grant p k a) m).castling
  refine ⟨cr.whiteKingSide, cr.whiteQueenSide, ?_⟩
  simp only [cr, applyMove, grant, updateCastlingRights, effectiveCastling,
    Position.mk.injEq, CastlingRights.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, rfl, rfl⟩ <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] <;> grind

open Bounds

/-- Take the best certified threshold among all grants, including no change. -/
def best (hi : Upper) (p : Position) : Nat :=
  min (min (hi p) (hi (grant p true false)))
    (min (hi (grant p false true)) (hi (grant p true true)))

theorem best_le (hi : Upper) (p : Position) (k a : Bool) :
    best hi p ≤ hi (grant p k a) := by
  cases k <;> cases a <;> simp only [best, unchanged] <;> omega

private theorem attained (hi : Upper) (p : Position) :
    ∃ k a, best hi p = hi (grant p k a) := by
  by_cases first : best hi p = hi p
  · exact ⟨false, false, by simpa using first⟩
  by_cases second : best hi p = hi (grant p true false)
  · exact ⟨true, false, second⟩
  by_cases third : best hi p = hi (grant p false true)
  · exact ⟨false, true, third⟩
  exact ⟨true, true, by unfold best at *; omega⟩

theorem respects {hi : Upper} (h : Respects hi) : Respects (best hi) := by
  have le (p q : Position) (eq : positionKey p = positionKey q) : best hi p ≤ best hi q := by
    obtain ⟨k, a, found⟩ := attained hi q
    rw [found, ← h (grant p k a) _ (congr eq)]
    exact best_le hi p k a
  exact fun p q eq => Nat.le_antisymm (le p q eq) (le q p eq.symm)

/-- This is a full-game defense. No comparisons of distinct repetition
    keys are used. All bounds must work with no history to help them. -/
theorem valid {hi : Upper} (ok : ∀ p, UpperOK noKeys .white hi p)
    (p : Position) : UpperOK noKeys .white (best hi) p := by
  obtain ⟨k, a, eq⟩ := attained hi p
  rcases ok (grant p k a) with large | late | none | bare | moves
  · exact .inl (eq.symm ▸ large)
  · exact .inr (.inl ⟨late.1, eq.symm ▸ late.2⟩)
  · exact .inr (.inr (.inl (fun ⟨d, leg⟩ => none ⟨d, legal leg⟩)))
  · exact .inr (.inr (.inr (.inl bare)))
  have stop (m : Move) (s : Stops noKeys .white hi (grant p k a) m) :
      Stops noKeys .white (best hi) p m := by
    obtain ⟨k', a', after⟩ := successor p k a m
    have old := s.1.resolve_left (by simp [noKeys])
    refine ⟨.inr ?_, fun mat => s.2 (after.symm ▸ mate mat)⟩
    rw [same_reset, after, ← eq] at old
    have le := best_le hi (applyMove p m) k' a'
    split at old <;> rename_i h
    · rw [if_pos h]; omega
    rw [if_neg h]
    omega
  refine .inr (.inr (.inr (.inr ?_)))
  simp only [show (grant p k a).sideToMove = p.sideToMove from rfl] at moves
  split at moves <;> rename_i side
  · rw [if_pos side]
    exact fun m leg => stop m (moves m (legal leg))
  rw [if_neg side]
  obtain ⟨m, leg, st⟩ := moves
  have turn : p.sideToMove = .black := by
    cases t : p.sideToMove
    · exact (side t).elim
    · rfl
  exact ⟨m, back turn leg, stop m st⟩

/-- A single full-game bound on the stronger key gives playable defenses
    in both orientations. The actual histories may differ and either
    clock can be later than the required one. -/
theorem play {hi : Upper} (ok : ∀ p, UpperOK noKeys .white hi p)
    (r : Respects hi) {s t : GameState}
    (flip : positionKey (Reflect.pos t.position) = positionKey s.position)
    (safe : ¬ Mate .white (grant s.position k a))
    (early : hi (grant s.position k a) ≤ min s.halfMoveClock t.halfMoveClock) :
    ForcesAtLeastDraw .black (Bounds.defend noKeys .white (best hi) (claimLimit s)) s ∧
    ForcesAtLeastDraw .white
      (Bounds.defend noKeys .black (best hi ∘ Reflect.pos) (claimLimit t)) t := by
  have low := Nat.le_trans (best_le hi s.position k a) early
  have nm : ¬ Mate .white s.position := fun h => safe (mate h)
  constructor
  · exact Bounds.defend_safe (valid ok) (by simp [noKeys])
      (Nat.le_trans low (Nat.min_le_left _ _)) nm
  refine Bounds.defend_safe (Reflect.upper (valid ok)) (by simp [noKeys]) ?_ ?_
  · rw [Function.comp_apply, respects r _ _ flip]
    exact Nat.le_trans low (Nat.min_le_right _ _)
  intro mat
  apply nm
  have board : (Reflect.pos t.position).board = s.position.board := congrArg PositionKey.board flip
  have side : (Reflect.pos t.position).sideToMove = s.position.sideToMove :=
    congrArg PositionKey.sideToMove flip
  simpa only [Mate, IsCheckmate, HasLegalMove, side, board,
    isLegalMove_iff_of_positionKey_eq flip] using (Reflect.mated (c := .black)).mpr mat

/-- At every clock, a win for White with a fresh history remains a win
    with extra rights and a fresh history. This includes immediate mate. -/
theorem wins_grant {n : Nat} (w : wins noKeys .white p n = true) :
    wins noKeys .white (grant p k a) n = true := by
  by_cases mat : Mate .white p
  · exact mate_wins (mate mat) _ _
  have small := ((wins_spec.mp w).resolve_left mat).1
  refine (cutoff_iff small).mpr (Nat.lt_of_not_ge fun le => ?_)
  have low := Nat.le_trans (best_le (cutoff .white) p k a) le
  exact Bool.false_ne_true
    ((upper_sound noKeys .white (valid (Reflect.valid_cutoff .white)) low mat).symm.trans w)

end SolveChess.Rights
