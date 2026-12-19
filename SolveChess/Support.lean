import SolveChess.FastMoves
import SolveChess.BoundTable

/-! # Local chess tests over a list of possibly occupied squares

It is enough to prove that every piece is on the list. The list may
include empty squares and repeats. This gives membership theorems for
legal moves, with no assertion about the order or number of copies.
-/

namespace SolveChess

def Supports (xs : List Square) (b : Board) : Prop :=
  ∀ s x, b s = some x → s ∈ xs

namespace Supports

variable {xs ys : List Square} {b : Board}

theorem empty (xs : List Square) : Supports xs Board.empty := by
  intro s x h
  contradiction

theorem mono (h : Supports xs b) (sub : ∀ s ∈ xs, s ∈ ys) : Supports ys b :=
  fun s x eq => sub s (h s x eq)

theorem erase (h : Supports xs b) (s : Square) : Supports xs (b.set s none) := by
  intro t x eq
  by_cases e : t = s
  · rw [e, Board.set_same] at eq
    contradiction
  · rw [Board.set_ne _ _ e] at eq
    exact h t x eq

theorem put (h : Supports xs b) {s : Square} (mem : s ∈ xs) (x : Piece) :
    Supports xs (b.set s (some x)) := by
  intro t y eq
  by_cases e : t = s
  · exact e.symm ▸ mem
  · rw [Board.set_ne _ _ e] at eq
    exact h t y eq

theorem outside (h : Supports xs b) {s : Square} (miss : s ∉ xs) : b s = none := by
  cases eq : b s with
  | none => rfl
  | some x => exact (miss (h s x eq)).elim

end Supports

namespace Sparse

open Square

/-- Captures can leave superfluous squares on the list. The only move
    that might put a second piece on a new square is castling. -/
def after (xs : List Square) (b : Board) (m : Move) : List Square :=
  let dest := m.toSq :: xs
  match b m.fromSq with
  | none => dest
  | some x =>
    if x.kind = .king ∧ (Square.fileDiff m.fromSq m.toSq).natAbs = 2 then
      f1 :: d1 :: f8 :: d8 :: dest
    else dest

variable {xs : List Square} {b : Board} {p : Position}

theorem after_support (h : Supports xs b) (m : Move) :
    Supports (after xs b m) (applyBoard b m) := by
  unfold after applyBoard
  cases src : b m.fromSq with
  | none => exact h.mono (fun _ hs => .tail _ hs)
  | some x =>
    dsimp only
    split
    · have wide : Supports (f1 :: d1 :: f8 :: d8 :: m.toSq :: xs) b :=
        h.mono (fun s hs => by simp [hs])
      have moved := (wide.erase m.fromSq).put (s := m.toSq) (by simp) x
      split
      · exact (moved.erase _).put (by simp) _
      split
      · exact (moved.erase _).put (by simp) _
      split
      · exact (moved.erase _).put (by simp) _
      split
      · exact (moved.erase _).put (by simp) _
      exact moved
    · have wide : Supports (m.toSq :: xs) b := h.mono (fun _ hs => .tail _ hs)
      split
      · exact ((wide.erase _).erase _).put (.head _) _
      · exact (wide.erase _).put (.head _) _

def checked (xs : List Square) (b : Board) (c : Color) : Bool :=
  xs.any fun k => b k == some ⟨c, .king⟩ &&
    xs.any fun s => match b s with
      | none => false
      | some x => x.color == c.opponent && decide (PieceAttacks b x s k)

theorem checked_iff (h : Supports xs b) (c : Color) :
    checked xs b c = true ↔ InCheck b c := by
  simp only [checked, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨k, _, king, s, _, src⟩
    refine ⟨k, king, s, ?_⟩
    cases eq : b s <;> simp [eq] at src ⊢ <;> exact src
  · rintro ⟨k, king, s, src⟩
    refine ⟨k, h _ _ king, king, s, ?_, ?_⟩
    · cases eq : b s with
      | none => simp [eq] at src
      | some x => exact h _ _ eq
    · cases eq : b s <;> simp [eq] at src ⊢ <;> exact src

def pseudo (p : Position) (s : Square) : List Move :=
  match p.board s with
  | none => []
  | some x => if x.color = p.sideToMove then Fast.pseudoMoves p s x else []

def moves (xs : List Square) (p : Position) : List Move :=
  (xs.flatMap (pseudo p)).filter fun m =>
    !checked (after xs p.board m) (applyBoard p.board m) p.sideToMove

theorem mem_moves (h : Supports xs p.board) (m : Move) :
    m ∈ moves xs p ↔ IsLegalMove p m := by
  have sources : m ∈ xs.flatMap (pseudo p) ↔ IsPseudoLegalMove p m := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨s, _, mem⟩
      unfold pseudo at mem
      split at mem
      · contradiction
      · rename_i x eq
        split at mem
        · exact ((Fast.mem_pseudoMoves eq ‹x.color = p.sideToMove›).mp mem).2
        · contradiction
    · intro legal
      have piece := legal.2.2
      cases src : p.board m.fromSq with
      | none => simp [src] at piece
      | some x =>
        simp only [src] at piece
        refine ⟨m.fromSq, h _ _ src, ?_⟩
        simp only [pseudo, src, if_pos piece.1]
        exact (Fast.mem_pseudoMoves src piece.1).mpr ⟨rfl, legal⟩
  rw [moves, List.mem_filter, sources, Bool.not_eq_true', ← Bool.not_eq_true,
    checked_iff (after_support h m)]
  rfl

end Sparse
end SolveChess
