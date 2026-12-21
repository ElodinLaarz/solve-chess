import SolveChess.Shelter.Motion

/-! # Counting pieces at a change of policy

Each capture removes exactly one piece. Every other legal move
preserves the count, including promotions and both castles.
-/

namespace SolveChess.Contact

open Fast

/-- Erase pawn progress before using the board sum from the
    termination proof. Every occupied square then contributes one. -/
private def mark (a : Option Piece) : Option Piece := a.map fun _ => ⟨.white, .knight⟩

private def occupied (b : Board) : Board := ⟨fun s => mark (b s)⟩

def count (b : Board) : Nat := boardPotential (occupied b)

private theorem weight (s : Square) (a : Option Piece) :
    squareWeight s (mark a) = a.isSome.toNat := by
  cases a <;> rfl

theorem count_eq (b : Board) : count b = (Square.all.map fun s => (b s).isSome.toNat).sum := by
  simp [count, boardPotential, occupied, weight]

theorem count_set (b : Board) (s : Square) (x : Option Piece) :
    count (b.set s x) + (b s).isSome.toNat = count b + x.isSome.toNat := by
  have eq : occupied (b.set s x) = (occupied b).set s (mark x) := by
    apply Board.ext
    intro u
    by_cases e : u = s
    · simp [occupied, e]
    · rw [Board.set_ne _ _ e]
      simp [occupied, e]
  unfold count
  rw [eq, ← weight s (b s), ← weight s x]
  exact boardPotential_set (occupied b) s (mark x)

variable {p : Position} {m : Move}

theorem count_shuffle {b : Board} {s t : Square} {x y : Piece}
    (src : b s = some x) (empty : b t = none) :
    count ((b.set s none).set t (some y)) = count b := by
  have ne : t ≠ s := by rintro rfl; simp [empty] at src
  have a := count_set b s none
  have d := count_set (b.set s none) t (some y)
  simp [Board.set_ne _ _ ne, src, empty] at a d
  omega

theorem count_castle {b : Board} {c : Color} {ks kd rs rd : Square}
    (king : b ks = some ⟨c, .king⟩) (rook : b rs = some ⟨c, .rook⟩)
    (ke : b kd = none) (re : b rd = none)
    (diff : rs ≠ kd ∧ rs ≠ ks ∧ rd ≠ kd ∧ rd ≠ ks) :
    count ((((b.set ks none).set kd (some ⟨c, .king⟩)).set rs none).set rd
      (some ⟨c, .rook⟩)) = count b := by
  obtain ⟨a, d, e, f⟩ := diff
  rw [count_shuffle (x := ⟨c, .rook⟩) (by rw [Board.set_ne _ _ a, Board.set_ne _ _ d, rook])
    (by rw [Board.set_ne _ _ e, Board.set_ne _ _ f, re]), count_shuffle king ke]

private theorem castle_count (move : IsCastleMove p m) :
    count (applyMove p m).board + (isCapture p m).toNat = count p.board := by
  rcases move with ⟨_, opts⟩
  cases side : p.sideToMove <;>
    simp only [side, effectiveCastling, decide_eq_true_eq] at opts <;>
    rcases opts with
      ⟨⟨_, king, rook⟩, src, dst, re, ke, _⟩ |
      ⟨⟨_, king, rook⟩, src, dst, _, ke, re, _⟩
  all_goals
    simp +decide [applyMove, applyBoard, src, dst, king, ke, isCapture, IsEnPassantMove]
    exact count_castle king rook ke re (by decide)

private theorem enPassant (legal : IsLegalMove p m) (ep : IsEnPassantMove p m) :
    count (applyMove p m).board + (isCapture p m).toNat = count p.board := by
  have cap : isCapture p m = true := by simp [isCapture, ep]
  obtain ⟨fromSq, df, _, empty, _, pawn, _⟩ := ep
  let victim : Square := ⟨m.toSq.file, m.fromSq.rank⟩
  have away : victim ≠ m.fromSq := by
    intro e
    have same := congrArg Square.file e
    change m.toSq.file = m.fromSq.file at same
    simp [Square.fileDiff, same] at df
  have diff : m.toSq ≠ victim := by
    intro e
    change p.board victim = _ at pawn
    simp [e, pawn] at empty
  have a := count_set p.board m.fromSq none
  have d := count_set (p.board.set m.fromSq none) victim none
  have e := count_set ((p.board.set m.fromSq none).set victim none) m.toSq
    (some ⟨p.sideToMove, .pawn⟩)
  change p.board victim = _ at pawn
  simp [Board.set_ne _ _ away, Board.set_ne _ _ diff, Board.set_ne _ _ legal.1.1.symm,
    fromSq, empty, pawn] at a d e
  rw [cap]
  simp [applyMove, applyBoard, fromSq, df, empty]
  dsimp only [victim] at e d
  omega

theorem normal_board {k : PieceKind} (legal : IsLegalMove p m)
    (big : ¬ IsCastleMove p m) (ep : ¬ IsEnPassantMove p m)
    (src : p.board m.fromSq = some ⟨p.sideToMove, k⟩) :
    (applyMove p m).board = (p.board.set m.fromSq none).set m.toSq
      (some ⟨p.sideToMove, Shelter.arrival m k⟩) := by
  have king : ¬ (k = .king ∧ (m.fromSq.fileDiff m.toSq).natAbs = 2) := by
    rintro ⟨rfl, far⟩
    obtain ⟨_, mem, _⟩ := ((pseudo_king_iff src rfl rfl).mp legal.1).resolve_right big
    have near := (mem_kingSquares.mp mem).2.1
    omega
  have pawn : ¬ (k = .pawn ∧ (m.fromSq.fileDiff m.toSq).natAbs = 1 ∧ p.board m.toSq = none) := by
    rintro ⟨rfl, diag, empty⟩
    have spec := legal.1.2.2
    simp only [src] at spec
    have h : IsPseudoLegalPawnMove p m := spec.2
    rcases h.2.2 with ⟨df, _⟩ | ⟨df, _⟩ | ⟨_, _, hit⟩ | special
    · simp [df] at diag
    · simp [df] at diag
    · simp [empty] at hit
    · contradiction
  exact applyBoard_normal src king pawn

/-- The count falls at precisely the moves classified as captures. -/
theorem count_move (legal : IsLegalMove p m) :
    count (applyMove p m).board + (isCapture p m).toNat = count p.board := by
  by_cases big : IsCastleMove p m
  · exact castle_count big
  by_cases ep : IsEnPassantMove p m
  · exact enPassant legal ep
  obtain ⟨k, src⟩ := Shelter.source rfl legal
  let y : Piece := ⟨p.sideToMove, Shelter.arrival m k⟩
  have eq : (applyMove p m).board = (p.board.set m.fromSq none).set m.toSq (some y) :=
    normal_board legal big ep src
  have a := count_set p.board m.fromSq none
  have d := count_set (p.board.set m.fromSq none) m.toSq (some y)
  simp [Board.set_ne _ _ legal.1.1.symm, src] at a d
  simp only [eq, isCapture, decide_eq_false ep, Bool.or_false]
  omega

theorem below (legal : IsLegalMove p m) : count (applyMove p m).board ≤ count p.board := by
  have := count_move legal
  omega

theorem openingCount : count initialPosition.board = 32 := by decide +kernel

end SolveChess.Contact
