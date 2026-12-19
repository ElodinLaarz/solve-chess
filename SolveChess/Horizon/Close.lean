import SolveChess.Horizon.Counter
import SolveChess.Contact.Policy

/-! # Certifying mate along a line

The king can move, another piece can capture the checker, or a
piece can block its attack. To rule out blocks, mark every empty
square a non-king might reach as occupied and check the attack
on this more crowded board. Pinned pieces can cause refusals.
Positions with an en passant target require a separate check.
-/

namespace SolveChess.Horizon.Close

open Fast

variable {p : Position} {k q : Square} {x : Piece} {m : Move} {b : Board} {c : Color}

/-- Keep every occupied square as a blocker, but exclude the
    king and pawns as sources of moves to empty squares. -/
def sliders (b : Board) (c : Color) : Board :=
  ⟨fun s => (b s).map fun a =>
    if a.kind == .king || a.kind == .pawn then ⟨c.opponent, .pawn⟩ else a⟩

def push (b : Board) (c : Color) (t : Square) : Bool :=
  Square.all.any fun s =>
    s.file == t.file && b s == some ⟨c, .pawn⟩ &&
      (s.rankDiff t == pawnDir c ||
        (s.rank == pawnStartRank c && s.rankDiff t == 2 * pawnDir c))

def crowded (b : Board) (c : Color) : Board :=
  ⟨fun s => if (b s).isSome || fastIsAttacked (sliders b c) c s || push b c s
     then some ⟨c, .pawn⟩ else none⟩

def test (p : Position) (k q : Square) : Bool :=
  let c := p.sideToMove
  p.enPassant.isNone && p.board k == some ⟨c, .king⟩ &&
  (p.board q).any (fun x => x.color == c.opponent &&
    decide (PieceAttacks (crowded p.board c) x q k)) &&
  !fastIsAttacked (p.board.set k none) c q &&
  (kingSquares k).all (fun t => !okMove p ⟨k, t, none⟩) &&
  Square.all.all (fun s => s == k || p.board s != some ⟨c, .king⟩)

private theorem transfer {b' : Board} (att : PieceAttacks b x q k)
    (less : ∀ t, b t = none → b' t = none) : PieceAttacks b' x q k := by
  have clear (old : PathClear b q k) : PathClear b' q k := by
    intro i step
    have empty := old i step
    cases h : raySquare? q k i.val with
    | none => trivial
    | some t =>
      rw [h] at empty
      exact less t empty
  cases e : x.kind <;> simp only [PieceAttacks, e] at att ⊢ <;>
    first | exact att | exact ⟨att.1, att.2.1, clear att.2.2⟩

private theorem vacant {t : Square} (empty : crowded b c t = none) :
    b t = none ∧ ¬ IsAttacked (sliders b c) c t ∧ push b c t ≠ true := by
  cases h : b t with
  | none => simpa [crowded, h, ← Bool.not_eq_true, fastIsAttacked_iff] using empty
  | some => simp [crowded, h] at empty

/-- A non-king move to a vacant square was anticipated on the
    crowded board, including a pawn push or promotion. -/
theorem intercept {kind : PieceKind} (leg : IsLegalMove p m)
    (src : p.board m.fromSq = some ⟨p.sideToMove, kind⟩) (other : kind ≠ .king)
    (ep : p.enPassant = none) : crowded p.board p.sideToMove m.toSq ≠ none := by
  intro free
  obtain ⟨empty, no, stop⟩ := vacant free
  by_cases pawn : kind = .pawn
  · subst kind
    have h := leg.1.2.2
    simp only [src] at h
    have step : IsPseudoLegalPawnMove p m := h.2
    apply stop
    apply List.any_eq_true.mpr
    refine ⟨m.fromSq, Square.mem_all _, ?_⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    have same (df : m.fromSq.fileDiff m.toSq = 0) : m.fromSq.file = m.toSq.file := by
      unfold Square.fileDiff at df
      omega
    rcases step.2.2 with ⟨df, dr, _⟩ | ⟨df, dr, rank, _⟩ | ⟨_, _, cap⟩ | pass
    · exact ⟨⟨same df, src⟩, .inl dr⟩
    · exact ⟨⟨same df, src⟩, .inr ⟨rank, dr⟩⟩
    · simp [empty] at cap
    · have := pass.2.2.2.2.1
      simp [ep] at this
  have att := ((pseudo_iff_attacks src rfl other pawn).mp leg.1).2.2
  apply no
  refine ⟨m.fromSq, ?_⟩
  have stays : sliders p.board p.sideToMove m.fromSq = some ⟨p.sideToMove, kind⟩ := by
    simp [sliders, src, pawn, other]
  rw [stays]
  exact ⟨rfl, transfer att (fun t h => by simp [sliders, h])⟩

private theorem noCastle
    (unique : ∀ s, p.board s = some ⟨p.sideToMove, .king⟩ → s = k)
    (hit : IsAttacked p.board p.sideToMove.opponent k) : ¬ IsCastleMove p m := by
  rintro ⟨_, a⟩
  cases side : p.sideToMove <;> simp only [side] at a <;>
    rcases a with ⟨cr, _, _, _, _, safe, _⟩ | ⟨cr, _, _, _, _, _, safe, _⟩ <;>
    simp only [effectiveCastling, decide_eq_true_eq] at cr <;>
    have eq := unique _ (by rw [side]; exact cr.2.1) <;>
    apply safe <;> rw [eq] <;> simpa only [side, Color.opponent] using hit

/-- The king must move or some piece must take the checker. -/
theorem forced (leg : IsLegalMove p m) (ep : p.enPassant = none)
    (king : p.board k = some ⟨p.sideToMove, .king⟩)
    (unique : ∀ s, p.board s = some ⟨p.sideToMove, .king⟩ → s = k)
    (piece : p.board q = some x) (color : x.color = p.sideToMove.opponent)
    (attack : PieceAttacks (crowded p.board p.sideToMove) x q k) :
    (m.fromSq = k ∧ m.toSq ∈ kingSquares k ∧ m.promotion = none) ∨
      (m.toSq = q ∧ IsAttacked (p.board.set k none) p.sideToMove q) := by
  have check : IsAttacked p.board p.sideToMove.opponent k :=
    ⟨q, by rw [piece]; exact ⟨color, transfer attack (fun _ a => (vacant a).1)⟩⟩
  have ordinary := noCastle (m := m) unique check
  obtain ⟨kind, src⟩ := Shelter.source rfl leg
  by_cases start : m.fromSq = k
  · have atKing : p.board m.fromSq = some ⟨p.sideToMove, .king⟩ := start.symm ▸ king
    obtain ⟨prom, near, _⟩ := ((pseudo_king_iff atKing rfl rfl).mp leg.1).resolve_right ordinary
    exact .inl ⟨start, start ▸ near, prom⟩
  by_cases take : m.toSq = q
  · have att := (Shelter.capture rfl leg src (by simp [take, piece])).1
    rw [take] at att
    refine .inr ⟨take, m.fromSq, ?_⟩
    rw [Board.set_ne _ _ start, src]
    refine ⟨rfl, transfer att ?_⟩
    intro t h
    by_cases eq : t = k <;> simp [eq, h]
  have stay : m.toSq ≠ k := by
    intro bad
    have ok := leg.1.2.1
    simp [bad, king] at ok
  have other : m.fromSq ≠ q := by
    intro bad
    rw [bad, piece] at src
    cases Option.some.inj src
    exact Color.self_ne_opponent _ color
  apply False.elim
  apply leg.2
  rw [Shelter.ordinary rfl ep leg src ordinary]
  refine ⟨k, by simp [stay.symm, Ne.symm start, king], q, ?_⟩
  rw [Board.set_ne _ _ (Ne.symm take), Board.set_ne _ _ other.symm, piece]
  have nonking : kind ≠ .king := by rintro rfl; exact start (unique _ src)
  refine ⟨color, transfer attack ?_⟩
  intro t empty
  have away : t ≠ m.toSq := by rintro rfl; exact intercept leg src nonking ep empty
  rw [Board.set_ne _ _ away]
  by_cases eq : t = m.fromSq
  · simp [eq]
  rw [Board.set_ne _ _ eq]
  exact (vacant empty).1

theorem mate (ok : test p k q = true) : IsCheckmate p := by
  simp only [test, Bool.and_eq_true, Option.isNone_iff_eq_none, Option.any_eq_true,
    beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true',
    ← Bool.not_eq_true, fastIsAttacked_iff] at ok
  obtain ⟨⟨⟨⟨⟨ep, king⟩, x, piece, color, attack⟩, guard⟩, still⟩, kings⟩ := ok
  refine ⟨⟨k, king, q, by rw [piece]; exact ⟨color, transfer attack (fun _ a => (vacant a).1)⟩⟩, ?_⟩
  rintro ⟨m, leg⟩
  have unique := fun s h => (kings s (Square.mem_all s)).resolve_right (fun no => no h)
  rcases forced leg ep king unique piece color attack with ⟨start, near, prom⟩ | ⟨_, hit⟩
  · apply still _ near
    have eq : (⟨k, m.toSq, none⟩ : Move) = m := by rw [← start, ← prom]
    rw [eq]
    simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      ← Bool.not_eq_true, fastInCheck_iff]
    exact leg
  exact guard hit

end SolveChess.Horizon.Close
