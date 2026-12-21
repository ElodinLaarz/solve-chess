import SolveChess.Horizon

/-! # Ruling out attacks on a partially specified board

A mask constrains the contents of individual squares. A ray can stop
as soon as one of its squares has to be occupied. First rule out every
attack except a knight's jump, then test the possible knight sources.
-/

namespace SolveChess.Shelter

open Fast Horizon

inductive Cell where
  | fixed (contents : Option Piece)
  | free
  | noKnight
  | landing
  deriving DecidableEq

/-- The color always denotes the attacker. A landing square is either
    empty or a legal capture target for a defending piece. -/
def Cell.accepts (c : Color) : Cell → Option Piece → Bool
  | .fixed a, b => a == b
  | .free, _ => true
  | .noKnight, b => b != some ⟨c, .knight⟩
  | .landing, none => true
  | .landing, some x => x.color == c && x.kind != .king

abbrev Mask := Square → Cell

def Fits (c : Color) (b : Board) (X : Mask) : Prop :=
  ∀ s, (X s).accepts c (b s) = true

def Located (c : Color) (b : Board) : Prop :=
  ∀ s, b s = some ⟨c.opponent, .king⟩ → s = home c

variable {c : Color} {X : Mask} {b : Board} {s t : Square} {a : Option Piece}

def put (X : Mask) (s : Square) (a : Option Piece) : Mask :=
  fun u => if u = s then .fixed a else X u

theorem Fits.put (h : Fits c b X) (s : Square) (a : Option Piece) :
    Fits c (b.set s a) (put X s a) := by
  intro u
  by_cases eq : u = s
  · simp [eq, Shelter.put, Cell.accepts]
  · simpa only [Shelter.put, if_neg eq, Board.set_ne _ _ eq] using h u

theorem Fits.set (h : Fits c b X) (allow : (X s).accepts c a = true) :
    Fits c (b.set s a) X := by
  intro u
  by_cases eq : u = s
  · simpa only [eq, Board.set_same] using allow
  · rw [Board.set_ne _ _ eq]
    exact h u

theorem Fits.fixed (h : Fits c b X) (eq : X s = .fixed a) : b s = a := by
  have ok := h s
  rw [eq] at ok
  simp only [Cell.accepts, beq_iff_eq] at ok
  exact ok.symm

theorem Located.set (h : Located c b) (s : Square) (ok : a ≠ some ⟨c.opponent, .king⟩) :
    Located c (b.set s a) := by
  intro u piece
  by_cases e : u = s
  · simp [e, ok] at piece
  rw [Board.set_ne _ _ e] at piece
  exact h u piece

def stops (c : Color) (X : Mask) (k : PieceKind) : List Square → Bool
  | [] => true
  | u :: us =>
    !(X u).accepts c (some ⟨c, k⟩) && !(X u).accepts c (some ⟨c, .queen⟩) &&
      (!(X u).accepts c none || stops c X k us)

def screened (c : Color) (X : Mask) (t : Square) : Bool :=
  (kingSquares t).all (fun u => !(X u).accepts c (some ⟨c, .king⟩)) &&
  (pawnSources c t).all (fun u => !(X u).accepts c (some ⟨c, .pawn⟩)) &&
  orthoDirs.all (fun d => stops c X .rook (ray t d)) &&
  diagDirs.all (fun d => stops c X .bishop (ray t d))

def secure (c : Color) (X : Mask) : Bool :=
  screened c X (home c) &&
    (knightSquares (home c)).all fun u => !(X u).accepts c (some ⟨c, .knight⟩)

private theorem stopped {k j : PieceKind} {us : List Square} (h : Fits c b X)
    (stop : stops c X k us = true) (kind : j = k ∨ j = .queen) :
    firstPiece b us ≠ some ⟨c, j⟩ := by
  induction us with
  | nil => simp [firstPiece]
  | cons u us ih =>
    have ok := h u
    simp only [stops, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at stop
    cases eq : b u with
    | none =>
      rw [eq] at ok
      simpa only [firstPiece, eq] using ih (stop.2.resolve_left (by simp [ok]))
    | some x =>
      simp only [firstPiece, eq, ne_eq, Option.some.injEq]
      rintro rfl
      rw [eq] at ok
      rcases kind with rfl | rfl
      · simp [ok] at stop
      · simp [ok] at stop

theorem Fits.onlyKnight {k : PieceKind} (h : Fits c b X) (block : screened c X t = true)
    (src : b s = some ⟨c, k⟩) (attack : PieceAttacks b ⟨c, k⟩ s t) : k = .knight := by
  simp only [screened, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at block
  have ok := h s
  rw [src] at ok
  have orth (geom : orthoLine t s = true) (path : PathClear b s t)
      (kind : k = .rook ∨ k = .queen) : False := by
    obtain ⟨d, hd, hit⟩ := (seen_iff orthoOK orthoCover).mpr ⟨s, src, geom, path⟩
    exact stopped h (block.1.2 _ hd) kind hit
  have diag (geom : diagLine t s = true) (path : PathClear b s t)
      (kind : k = .bishop ∨ k = .queen) : False := by
    obtain ⟨d, hd, hit⟩ := (seen_iff diagOK diagCover).mpr ⟨s, src, geom, path⟩
    exact stopped h (block.2 _ hd) kind hit
  cases k with
  | knight => rfl
  | king =>
    have no := block.1.1.1 s (mem_kingSquares'.mpr attack)
    simp [ok] at no
  | pawn =>
    have no := block.1.1.2 s (mem_pawnSources.mpr attack)
    simp [ok] at no
  | rook => exact (orth (orthoLine_iff'.mpr ⟨attack.1, attack.2.1⟩)
      attack.2.2 (.inl rfl)).elim
  | bishop => exact (diag (diagLine_iff'.mpr ⟨attack.1, attack.2.1⟩)
      attack.2.2 (.inl rfl)).elim
  | queen =>
    simp only [PieceAttacks] at attack
    rcases attack with ⟨ne, h₁ | h₂ | h₃, path⟩
    · exact (orth (orthoLine_iff'.mpr ⟨ne, .inl h₁⟩) path (.inr rfl)).elim
    · exact (orth (orthoLine_iff'.mpr ⟨ne, .inr h₂⟩) path (.inr rfl)).elim
    · exact (diag (diagLine_iff'.mpr ⟨ne, h₃⟩) path (.inr rfl)).elim

theorem Fits.safe (h : Fits c b X) (loc : Located c b) (guarded : secure c X = true) :
    ¬ InCheck b c.opponent := by
  rintro ⟨u, king, hit⟩
  rw [loc u king, Color.opponent_opponent] at hit
  obtain ⟨s, strike⟩ := hit
  simp only [secure, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at guarded
  cases eq : b s with
  | none => simp [eq] at strike
  | some x =>
    rcases x with ⟨col, k⟩
    simp only [eq] at strike
    obtain ⟨rfl, attack⟩ := strike
    obtain rfl := h.onlyKnight guarded.1 eq attack
    have no := guarded.2 s (mem_knightSquares'.mpr attack)
    have ok := h s
    simp [eq, no] at ok

end SolveChess.Shelter
