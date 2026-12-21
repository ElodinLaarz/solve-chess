import SolveChess.Horizon.Test
import SolveChess.Frozen

/-! # Why the last-move shortcut works

The king and pawn attacks and the first square of every sliding ray
all lie in the king's neighborhood. A knight can jump past those
pieces. Its source squares are checked separately.
-/

namespace SolveChess.Horizon

open Fast Frozen

variable {p : Position} {m : Move} {b : Board} {c : Color} {k : Square}

private theorem rays (c : Color) : ∀ d ∈ orthoDirs ++ diagDirs,
    ∀ s ∈ (ray (home c) d).take 1, s ∈ kingSquares (home c) := by
  cases c <;> decide +kernel

private theorem pawns (c : Color) :
    ∀ s ∈ pawnSources c (home c), s ∈ kingSquares (home c) := by
  cases c <;> decide +kernel

private theorem shield (h : ring b c (home c) = true) : ¬ IsAttacked b c (home c) := by
  simp only [ring, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true, bne_iff_ne] at h
  have near {s : Square} (mem : s ∈ kingSquares (home c)) (kind : PieceKind) :
      b s ≠ some ⟨c, kind⟩ := by
    obtain ⟨x, eq, diff⟩ := h.1 s mem
    intro e
    cases Option.some.inj (eq.symm.trans e)
    exact diff rfl
  have blocked {d : Nat × Nat} (mem : d ∈ orthoDirs ++ diagDirs) {x : Piece}
      (seen : firstPiece b (ray (home c) d) = some x) (col : x.color = c) : False := by
    have neighbors := rays c d mem
    cases e : ray (home c) d with
    | nil => simp [e, firstPiece] at seen
    | cons a rest =>
      rw [e] at neighbors seen
      obtain ⟨y, eq, diff⟩ := h.1 a (neighbors a (by simp))
      simp [firstPiece, eq] at seen
      exact diff (seen ▸ col)
  intro hit
  have found := fastIsAttacked_iff.mpr hit
  simp only [fastIsAttacked, Bool.or_eq_true, List.any_eq_true, isPiece_iff,
    Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at found
  rcases found with (((⟨s, hs, eq⟩ | ⟨s, hs, eq⟩) | ⟨s, hs, eq⟩) |
    ⟨d, hd, x, seen, col, _⟩) | ⟨d, hd, x, seen, col, _⟩
  · exact h.2 s hs eq
  · exact near hs .king eq
  · exact near (pawns c s hs) .pawn eq
  · exact blocked (List.mem_append_left _ hd) seen col
  · exact blocked (List.mem_append_right _ hd) seen col

private theorem intact {src dst : Square} {x y : Piece}
    (h : ring b c k = true) (piece : b src = some x) (color : x.color = c)
    (far : dst ∉ kingSquares k) (jump : dst ∈ knightSquares k → y.kind ≠ .knight) :
    ring ((b.set src none).set dst (some y)) c k = true := by
  simp only [ring, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true, bne_iff_ne] at h ⊢
  constructor
  · intro s mem
    have ns : s ≠ src := by
      rintro rfl
      obtain ⟨z, eq, diff⟩ := h.1 _ mem
      rw [Option.some.inj (eq.symm.trans piece)] at diff
      exact diff color
    have nd : s ≠ dst := fun e => far (e ▸ mem)
    rw [Board.set_ne _ _ nd, Board.set_ne _ _ ns]
    exact h.1 _ mem
  · intro s mem
    by_cases nd : s = dst
    · subst s
      rw [Board.set_same]
      intro eq
      exact jump mem (congrArg Piece.kind (Option.some.inj eq))
    rw [Board.set_ne _ _ nd]
    by_cases ns : s = src
    · simp [ns]
    rw [Board.set_ne _ _ ns]
    exact h.2 _ mem

private theorem quiet_safe (cov : covered p (home p.sideToMove) = true)
    (silent : quiet p (home p.sideToMove) m = true) (legal : IsLegalMove p m) :
    ¬ InCheck (applyMove p m).board p.sideToMove.opponent := by
  simp only [covered, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne] at cov
  cases src : p.board m.fromSq with
  | none => simp [quiet, src] at silent
  | some x =>
    have color : x.color = p.sideToMove := by
      have z := legal.1.2.2
      simp only [src] at z
      exact z.1
    simp only [quiet, src, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, ← Bool.not_eq_true, List.contains_iff_mem, bne_iff_ne,
      Option.isNone_iff_eq_none] at silent
    obtain ⟨⟨⟨castle, ep⟩, far⟩, jump⟩ := silent
    let y : Piece := ⟨x.color, match m.promotion with
      | some pk => pk.toPieceKind
      | none => x.kind⟩
    have safe := intact (y := y) cov.1 src color far (by
      intro danger
      obtain ⟨kind, prom⟩ := jump.resolve_left fun miss => miss danger
      simpa [y, prom] using kind)
    have update : (applyMove p m).board =
        (p.board.set m.fromSq none).set m.toSq (some y) :=
      applyBoard_normal src castle ep
    rw [update]
    rintro ⟨s, king, attack⟩
    have old : p.board s = some ⟨p.sideToMove.opponent, .king⟩ := by
      by_cases dst : s = m.toSq
      · rw [dst, Board.set_same] at king
        exact (Color.self_ne_opponent _
          (color.symm.trans (congrArg Piece.color (Option.some.inj king)))).elim
      rw [Board.set_ne _ _ dst] at king
      by_cases start : s = m.fromSq
      · simp [start] at king
      rwa [Board.set_ne _ _ start] at king
    have atHome := (cov.2 s (Square.mem_all _)).resolve_right fun ne => ne old
    rw [atHome, Color.opponent_opponent] at attack
    exact shield safe attack

theorem attacks_complete (legal : IsLegalMove p m) : m ∈ attacks p := by
  have piece := legal.1.2.2
  cases src : p.board m.fromSq with
  | none => simp [src] at piece
  | some x =>
    simp only [src] at piece
    refine List.mem_flatMap.mpr ⟨m.fromSq, Square.mem_all _, ?_⟩
    simp only [Sparse.pseudo, src, if_pos piece.1]
    exact (mem_pseudoMoves src piece.1).mpr ⟨rfl, legal.1⟩

theorem noMate_sound (h : noMate c p = true) : ¬ Mate c p := by
  rintro ⟨⟨check, stuck⟩, side⟩
  have empty : fastLegalMoves p = [] := by
    cases eq : fastLegalMoves p with
    | nil => rfl
    | cons m tail =>
      exact (stuck ⟨m, (mem_fastLegalMoves_iff p m).mp (by simp [eq])⟩).elim
  simp [noMate, ← side, fastInCheck_iff.mpr check, empty] at h

theorem last_sound (h : last p = true) (legal : IsLegalMove p m) :
    ¬ Mate p.sideToMove (applyMove p m) := by
  have good := List.all_eq_true.mp h m (attacks_complete legal)
  rcases (Bool.or_eq_true _ _).mp good with quick | slow
  · obtain ⟨cov, silent⟩ := (Bool.and_eq_true _ _).mp quick
    exact fun mate => quiet_safe cov silent legal mate.1.1
  · exact noMate_sound slow

end SolveChess.Horizon
