import SolveChess.BoundRules

/-! # A king and one minor piece cannot mate a lone king

A checking bishop or knight cannot attack either orthogonal neighbor
of the checked king along a given axis. Two perpendicular neighbors
cannot both be guarded by the other king without the kings touching.
This gives an escape even at the edge or in the corner.
-/

namespace SolveChess

private def Occupants (b : Board) (P : Square → Piece → Prop) : Prop :=
  ∀ s x, b s = some x → P s x

private instance (b : Board) (P : Square → Piece → Prop) [∀ s x, Decidable (P s x)] :
    Decidable (Occupants b P) :=
  decidable_of_iff (∀ s, (b s).all (fun x => decide (P s x)) = true)
    ⟨fun h s x eq => of_decide_eq_true (by have := h s; rwa [eq] at this),
     fun h s => by
       cases eq : b s with
       | none => rfl
       | some x => exact decide_eq_true (h s x eq)⟩

private def role (x : Piece) : Option Color :=
  if x.kind = .king then some x.color else none

/-- At most one king of each color and at most one additional piece,
    which must be a bishop or knight. -/
def MinorMaterial (b : Board) : Prop :=
  Occupants b fun s x =>
    (x.kind = .king ∨ x.kind = .bishop ∨ x.kind = .knight) ∧
    Occupants b fun t y => role x = role y → s = t

instance (b : Board) : Decidable (MinorMaterial b) := by
  unfold MinorMaterial
  infer_instance

namespace MinorMaterial

private theorem ordinary {p : Position} {m : Move} (h : MinorMaterial p.board)
    (legal : IsLegalMove p m) :
    ∃ x, p.board m.fromSq = some x ∧
      (applyMove p m).board = (p.board.set m.fromSq none).set m.toSq (some x) := by
  have spec := legal.1.2.2
  cases src : p.board m.fromSq with
  | none => simp [src] at spec
  | some x =>
    refine ⟨x, rfl, ?_⟩
    simp only [src] at spec
    have plain : m.promotion = none ∧
        ¬ (x.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2) := by
      rcases (h _ _ src).1 with king | bishop | knight
      · simp only [king] at spec
        rcases spec.2 with ⟨no, att⟩ | castle
        · simp only [PieceAttacks, king] at att
          exact ⟨no, fun far => by omega⟩
        · obtain ⟨-, ways⟩ := castle
          cases side : p.sideToMove <;>
            simp only [side, effectiveCastling, decide_eq_true_eq] at ways <;>
            rcases ways with ⟨⟨_, _, rook⟩, _⟩ | ⟨⟨_, _, rook⟩, _⟩ <;>
            have := (h _ _ rook).1 <;> simp at this
      · simp only [bishop] at spec ⊢
        exact ⟨spec.2.1, by simp⟩
      · simp only [knight] at spec ⊢
        exact ⟨spec.2.1, by simp⟩
    have np : x.kind ≠ .pawn := by
      rcases (h _ _ src).1 with e | e | e <;> simp [e]
    simp [applyMove, applyBoard, src, plain.1, plain.2, np]

private theorem source {b : Board} {m : Move} {x y : Piece} {s : Square}
    (src : b m.fromSq = some x)
    (eq : ((b.set m.fromSq none).set m.toSq (some x)) s = some y) :
    ∃ u, b u = some y ∧ (if u = m.fromSq then m.toSq else u) = s := by
  by_cases dst : s = m.toSq
  · rw [dst, Board.set_same] at eq
    cases eq
    exact ⟨m.fromSq, src, by simp [dst]⟩
  rw [Board.set_ne _ _ dst] at eq
  by_cases fromSq : s = m.fromSq
  · rw [fromSq, Board.set_same] at eq
    contradiction
  rw [Board.set_ne _ _ fromSq] at eq
  exact ⟨s, eq, if_neg fromSq⟩

theorem step {p : Position} {m : Move} (h : MinorMaterial p.board)
    (legal : IsLegalMove p m) : MinorMaterial (applyMove p m).board := by
  obtain ⟨piece, src, eq⟩ := ordinary h legal
  rw [eq]
  intro s x sx
  obtain ⟨u, hx, hu⟩ := source (m := m) src sx
  refine ⟨(h _ _ hx).1, ?_⟩
  intro t y ty same
  obtain ⟨v, hy, hv⟩ := source (m := m) src ty
  have uv := (h _ _ hx).2 _ _ hy same
  rw [uv] at hu
  exact hu.symm.trans hv

private def Orthogonal (s t : Square) : Prop :=
  (s.fileDiff t).natAbs + (s.rankDiff t).natAbs = 1

private theorem different {s t : Square} (adj : Orthogonal s t) : s ≠ t := by
  rintro rfl
  simp [Orthogonal, Square.fileDiff, Square.rankDiff] at adj

/-- A checking minor attacks only squares of one color. Orthogonal
    neighbors have opposite colors. The board may change in between. -/
private theorem cannot_cover {x : Piece} {u s t : Square} {b b' : Board}
    (minor : x.kind = .bishop ∨ x.kind = .knight)
    (check : PieceAttacks b x u s) (adj : Orthogonal s t) :
    ¬ PieceAttacks b' x u t := by
  intro covers
  rcases minor with kind | kind <;>
    simp only [PieceAttacks, kind, Orthogonal, Square.fileDiff, Square.rankDiff] at check covers adj <;> omega

private def Guards (b : Board) (c : Color) (t : Square) : Prop :=
  ∃ k, b k = some ⟨c, .king⟩ ∧ (k.fileDiff t).natAbs ≤ 1 ∧ (k.rankDiff t).natAbs ≤ 1

private theorem guarded {p : Position} {s u t : Square} {x : Piece}
    (h : MinorMaterial p.board) (stuck : ¬ HasLegalMove p)
    (king : p.board s = some ⟨p.sideToMove, .king⟩)
    (src : p.board u = some x) (color : x.color = p.sideToMove.opponent)
    (minor : x.kind = .bishop ∨ x.kind = .knight)
    (check : PieceAttacks p.board x u s) (adj : Orthogonal s t) :
    Guards p.board p.sideToMove.opponent t := by
  apply Classical.byContradiction
  intro clear
  have ne := different adj
  have diag := adj
  unfold Orthogonal at diag
  have nr : role x = none := by rcases minor with e | e <;> simp [role, e]
  let m : Move := ⟨s, t, none⟩
  have pseudo : IsPseudoLegalMove p m := by
    refine ⟨ne, ?_, ?_⟩
    · change match p.board t with
        | some y => y.color = p.sideToMove.opponent ∧ y.kind ≠ .king
        | none => True
      cases dest : p.board t with
      | none => trivial
      | some y =>
        by_cases isKing : y.kind = .king
        · by_cases same : y.color = p.sideToMove
          · exact (ne ((h _ _ king).2 _ _ dest (by simp [role, isKing, same]))).elim
          have other : y = ⟨p.sideToMove.opponent, .king⟩ := by
            cases y
            simp only [Piece.mk.injEq]
            exact ⟨Frozen.other same, isKing⟩
          exact (clear ⟨t, other ▸ dest, by simp [Square.fileDiff, Square.rankDiff]⟩).elim
        · have ut := (h _ _ src).2 _ _ dest (by rw [nr]; simp [role, isKing])
          rw [← ut, src] at dest
          cases dest
          exact ⟨color, isKing⟩
    · simp only [m, king, true_and]
      exact .inl ⟨ne, by omega, by omega⟩
  refine stuck ⟨m, pseudo, ?_⟩
  have board : (applyMove p m).board =
      (p.board.set s none).set t (some ⟨p.sideToMove, .king⟩) := by
    have df : (s.fileDiff t).natAbs ≠ 2 := by omega
    simp [m, applyMove, applyBoard, king, df]
  rintro ⟨v, kv, a, att⟩
  rw [board] at kv att
  obtain ⟨z, kz, to⟩ := source (m := m) king kv
  have zs := (h _ _ kz).2 _ _ king rfl
  simp only [m, zs, ↓reduceIte] at to
  subst v
  cases atA : ((p.board.set s none).set t (some ⟨p.sideToMove, .king⟩)) a with
  | none => simp [atA] at att
  | some y =>
    simp only [atA] at att
    obtain ⟨col, threat⟩ := att
    obtain ⟨w, old, ha⟩ := source (m := m) king atA
    have away : w ≠ s := by
      rintro rfl
      rw [king] at old
      cases old
      exact Color.self_ne_opponent _ col
    simp only [m, if_neg away] at ha
    subst a
    by_cases isKing : y.kind = .king
    · have eq : y = ⟨p.sideToMove.opponent, .king⟩ := by
        cases y
        simp only [Piece.mk.injEq]
        exact ⟨col, isKing⟩
      rw [eq] at old threat
      exact clear ⟨w, old, threat.2⟩
    · have same : role x = role y := by rw [nr]; simp [role, isKing]
      have eq := (h _ _ src).2 _ _ old same
      subst w
      rw [src] at old
      cases old
      exact cannot_cover minor check adj threat

private theorem neighbor (i : Fin 8) : ∃ j : Fin 8, ((j.val : Int) - i.val).natAbs = 1 := by
  revert i
  decide +kernel

/-- At least one of two perpendicular escape squares is unguarded.
    A king guarding both would itself be in check. -/
theorem no_mate {p : Position} (h : MinorMaterial p.board)
    (safe : ¬ InCheck p.board p.sideToMove.opponent) : ¬ IsCheckmate p := by
  rintro ⟨⟨s, king, u, att⟩, stuck⟩
  have far (k : Square) (occ : p.board k = some ⟨p.sideToMove.opponent, .king⟩)
      (df : (s.fileDiff k).natAbs ≤ 1) (dr : (s.rankDiff k).natAbs ≤ 1) : False := by
    have ne : s ≠ k := by
      rintro rfl
      rw [king] at occ
      exact Color.self_ne_opponent _ (congrArg Piece.color (Option.some.inj occ))
    apply safe
    refine ⟨k, occ, s, ?_⟩
    rw [king]
    exact ⟨(Color.opponent_opponent _).symm, ne, df, dr⟩
  cases src : p.board u with
  | none => simp [src] at att
  | some x =>
    simp only [src] at att
    obtain ⟨col, check⟩ := att
    rcases (h _ _ src).1 with kind | minor
    · have eq : x = ⟨p.sideToMove.opponent, .king⟩ := by
        cases x
        simp only [Piece.mk.injEq]
        exact ⟨col, kind⟩
      rw [eq] at src check
      simp only [PieceAttacks, Square.fileDiff, Square.rankDiff] at check
      apply far u src <;> simp only [Square.fileDiff, Square.rankDiff] <;> omega
    obtain ⟨f, hf⟩ := neighbor s.file
    obtain ⟨r, hr⟩ := neighbor s.rank
    have horizontal : Orthogonal s ⟨f, s.rank⟩ := by
      simp [Orthogonal, Square.fileDiff, Square.rankDiff, hf]
    have vertical : Orthogonal s ⟨s.file, r⟩ := by
      simp [Orthogonal, Square.fileDiff, Square.rankDiff, hr]
    obtain ⟨k, hk, _, dr⟩ := guarded h stuck king src col minor check horizontal
    obtain ⟨l, hl, df, _⟩ := guarded h stuck king src col minor check vertical
    have same := (h _ _ hk).2 _ _ hl rfl
    subst l
    simp only [Square.fileDiff, Square.rankDiff] at df dr
    apply far k hk <;> simp only [Square.fileDiff, Square.rankDiff] <;> omega

/-- Once this material remains and the last mover's king is safe,
    no series of legal moves can reach checkmate. -/
theorem dead {p : Position} (h : MinorMaterial p.board)
    (safe : ¬ InCheck p.board p.sideToMove.opponent) : IsDeadPosition p := by
  rintro ⟨q, path, mate⟩
  induction path with
  | refl => exact h.no_mate safe mate
  | step m legal _ ih =>
    apply ih (h.step legal) _ mate
    simp only [applyMove, Color.opponent_opponent]
    exact legal.2

end MinorMaterial

namespace Bounds

open Frozen

/-- Capturing the last remaining minor leaves two kings. The same
    upper bound applies on both sides of that capture. -/
def oneMinor : Upper := fun p => if MinorMaterial p.board then 0 else 150

theorem oneMinor_respects : Respects oneMinor := by
  intro p q eq
  simp only [oneMinor, show p.board = q.board from congrArg PositionKey.board eq]

theorem oneMinor_ok (b : Blocked) (c : Color) (p : Position) :
    UpperOK b c oneMinor p := by
  by_cases h : MinorMaterial p.board
  · by_cases moves : HasLegalMove p
    · have stop (m : Move) (legal : IsLegalMove p m) : Stops b c oneMinor p m := by
        have next := h.step legal
        refine ⟨.inr ?_, fun mate => next.no_mate ?_ mate.1⟩
        · have zero : oneMinor (applyMove p m) = 0 := if_pos next
          rw [zero]
          split
          · rfl
          · exact .inr (Nat.zero_le _)
        · simp only [applyMove, Color.opponent_opponent]
          exact legal.2
      refine .inr (.inr (.inr (.inr ?_)))
      split
      · exact stop
      · obtain ⟨m, legal⟩ := moves
        exact ⟨m, legal, stop m legal⟩
    · exact .inr (.inr (.inl moves))
  · exact .inl (Nat.le_of_eq (if_neg h).symm)

/-- The two material rules used as exits in the d-pawn duel. -/
def materialBound (c : Color) : Upper := fun p => min (loneKing c p) (oneMinor p)

theorem materialBound_respects (c : Color) : Respects (materialBound c) := by
  intro p q eq
  simp only [materialBound, loneKing_respects c p q eq, oneMinor_respects p q eq]

theorem materialBound_ok (b : Blocked) (c : Color) (p : Position) :
    UpperOK b c (materialBound c) p :=
  upperOK_min (loneKing_ok b c) (oneMinor_ok b c) p

end Bounds

end SolveChess
