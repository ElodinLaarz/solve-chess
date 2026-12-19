import SolveChess.Wall.Bishop

/-! # The pawn wall is invariant under every legal move

A legal en passant capture could open the wall. An irrelevant raw
target is harmless, so use the effective target in the repetition key.
-/

namespace SolveChess.Wall

variable {g : Wall} {b : Board} {s t : Square} {c : Color} {p : Position} {m : Move}

def Locked (g : Wall) (p : Position) : Prop :=
  g.Fits p.board ∧ effectiveEnPassant p = none

instance (g : Wall) (p : Position) : Decidable (g.Locked p) := by
  unfold Locked
  infer_instance

theorem Fits.safe (h : g.Fits b) (c : Color) : ¬ InCheck b c := by
  rintro ⟨t, king, s, strike⟩
  have a : g.rear c t := h.kind king
  have f : ¬ g.pawn c.opponent t := fun d => noPawn a d
  cases eq : b s with
  | none => simp [eq] at strike
  | some x =>
    rcases x with ⟨col, k⟩
    simp only [eq] at strike
    obtain ⟨rfl, hit⟩ := strike
    have src := h.kind eq
    cases k with
    | king =>
      have dist := apart (show g.rear c.opponent s from src) (Color.opponent_opponent c ▸ a)
      exact Nat.not_lt_of_ge hit.2.2 dist
    | bishop =>
      have there := bishop h src.1 src.2 hit.2.1 hit.2.2 f
      have dist := apart there.1 (Color.opponent_opponent c ▸ a)
      simp [Square.rankDiff] at dist
    | pawn =>
      exact misses src hit.2.1 hit.2.2
        (k := .king) (by simp only [Color.opponent_opponent]; exact h.kind king)
    | _ => exact src

private theorem noCastle (h : g.Fits p.board) : ¬ IsCastleMove p m := by
  rintro ⟨_, opts⟩
  cases side : p.sideToMove <;> simp only [side] at opts <;>
    rcases opts with ⟨rights, _⟩ | ⟨rights, _⟩ <;>
    simp only [effectiveCastling, decide_eq_true_eq] at rights <;>
    exact h.kind rights.2.2

private theorem noPawnMove (h : g.Fits p.board) (legal : IsLegalMove p m)
    (normal : ¬ IsEnPassantMove p m)
    (src : p.board m.fromSq = some ⟨p.sideToMove, .pawn⟩) : False := by
  have spec := legal.1.2.2
  simp only [src] at spec
  have step : IsPseudoLegalPawnMove p m := spec.2
  have atWall : g.pawn p.sideToMove m.fromSq := h.kind src
  rcases step.2.2 with ⟨df, dr, free⟩ | ⟨_, _, start, free, _⟩ | ⟨df, dr, target⟩ | ep
  · have clash := h.1 _ _ (forward atWall df dr)
    simp [free] at clash
  · have mid : m.fromSq.rankDiff ⟨m.fromSq.file, pawnDoubleMidRank p.sideToMove⟩ =
        pawnDir p.sideToMove := by
      simp only [Square.rankDiff, start]
      cases p.sideToMove <;> rfl
    have clash := h.1 _ _ (forward atWall (by simp [Square.fileDiff]) mid)
    simp [free] at clash
  · cases eq : p.board m.toSq with
    | none => simp [eq] at target
    | some x =>
      rcases x with ⟨col, k⟩
      simp only [eq] at target
      rw [target.1] at eq
      exact misses atWall df dr (h.kind eq)
  · exact normal ep

private theorem Fits.move {k : PieceKind} (h : g.Fits b)
    (src : b s = some ⟨c, k⟩) (free : b t = none) (moving : k ≠ .pawn)
    (dst : g.allowed c t k) : g.Fits ((b.set s none).set t (some ⟨c, k⟩)) := by
  constructor
  · intro u col req
    have must := h.1 u col req
    have ns : u ≠ s := by
      rintro rfl
      simp [must] at src
      exact moving src.2.symm
    have nt : u ≠ t := by rintro rfl; simp [must] at free
    rw [Board.set_ne _ _ nt, Board.set_ne _ _ ns, must]
  · intro u
    by_cases et : u = t
    · simp [et, dst]
    rw [Board.set_ne _ _ et]
    by_cases es : u = s
    · simp [es]
    rw [Board.set_ne _ _ es]
    exact h.2 u

private theorem empty (h : g.Fits p.board) (legal : IsLegalMove p m)
    (dst : g.rear p.sideToMove m.toSq) : p.board m.toSq = none := by
  have target := legal.1.2.1
  cases eq : p.board m.toSq with
  | none => rfl
  | some x =>
    rcases x with ⟨col, k⟩
    simp only [eq] at target
    rw [target.1] at eq
    have kind := h.kind eq
    exfalso
    have clash (there : g.rear p.sideToMove.opponent m.toSq) : False := by
      have dist := apart dst there
      simp [Square.rankDiff] at dist
    cases k with
    | king => exact clash kind
    | bishop => exact clash kind.1
    | pawn => exact noPawn dst kind
    | _ => exact kind

/-- Every move except an en passant capture leaves the pawns in place. All kings and bishops
    remain on their original side, and neither army can give check. -/
theorem Fits.step (h : g.Fits p.board) (legal : IsLegalMove p m)
    (normalMove : ¬ IsEnPassantMove p m) :
    g.Locked (applyMove p m) := by
  obtain ⟨k, src⟩ := Shelter.source rfl legal
  have allowed := h.kind src
  have spec := legal.1.2.2
  simp only [src] at spec
  have free : ¬ g.pawn p.sideToMove m.toSq := by
    intro own
    have target := legal.1.2.1
    simp [h.1 _ _ own] at target
  have normal : k ≠ .pawn ∧ m.promotion = none ∧
      PieceAttacks p.board ⟨p.sideToMove, k⟩ m.fromSq m.toSq := by
    cases k with
    | pawn => exact (noPawnMove h legal normalMove src).elim
    | king => exact ⟨by decide, spec.2.resolve_right (noCastle h)⟩
    | bishop => exact ⟨by decide, spec.2⟩
    | _ => exact False.elim allowed
  obtain ⟨moving, prom, hit⟩ := normal
  have update : (applyMove p m).board =
      (p.board.set m.fromSq none).set m.toSq (some ⟨p.sideToMove, k⟩) := by
    change applyBoard _ _ = _
    have ordinary : ¬ (k = .king ∧ (m.fromSq.fileDiff m.toSq).natAbs = 2) := by
      rintro ⟨rfl, two⟩
      simp [PieceAttacks, two] at hit
    rw [Fast.applyBoard_normal src ordinary (by simp [moving]), prom]
  have dst : g.rear p.sideToMove m.toSq ∧ g.allowed p.sideToMove m.toSq k := by
    cases k with
    | king =>
      suffices inside : g.rear p.sideToMove m.toSq from ⟨inside, inside⟩
      apply Classical.byContradiction
      intro left
      obtain ⟨u, must, ne, df, dr⟩ := guarded allowed hit.2.2 left free
      have ns : u ≠ m.fromSq := by rintro rfl; simp [h.1 _ _ must] at src
      apply legal.2
      rw [update]
      refine ⟨_, Board.set_same _ _ _, u, ?_⟩
      rw [Board.set_ne _ _ ne, Board.set_ne _ _ ns, h.1 _ _ must]
      exact ⟨rfl, ne, df, dr⟩
    | bishop =>
      have both := bishop h allowed.1 allowed.2 hit.2.1 hit.2.2 free
      exact ⟨both.1, both⟩
    | pawn => contradiction
    | _ => exact False.elim allowed
  constructor
  · rw [update]
    exact h.move src (empty h legal dst.1) moving dst.2
  · have no : (applyMove p m).enPassant = none := by simp [applyMove, src, moving]
    simp [effectiveEnPassant, no]

theorem Locked.step (h : g.Locked p) (legal : IsLegalMove p m) :
    g.Locked (applyMove p m) := by
  apply h.1.step legal
  intro ep
  have has : HasLegalEnPassant p := ⟨m, legal, ep⟩
  have empty := h.2
  simp [effectiveEnPassant, has, ep.2.2.2.2.1] at empty

theorem Locked.dead (h : g.Locked p) : IsDeadPosition p := by
  rintro ⟨q, path, mate⟩
  induction path with
  | refl => exact h.1.safe _ mate.1
  | step m legal _ ih => exact ih (h.step legal) mate

end SolveChess.Wall
