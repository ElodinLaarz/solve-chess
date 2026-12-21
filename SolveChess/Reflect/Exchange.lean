import SolveChess.Reflect.AdvanceBook

/-! # A local material test at the remaining requests

A reply must avoid immediate mate and promotion. If an attack takes the
lead in material, a legal recapture on the destination must restore at
least equality. This is a tactical condition, independent of game value.
-/

namespace SolveChess.Reflect.Split.Develop.AdvanceBook.Exchange

open Frozen

def points : PieceKind → Nat
  | .pawn => 1
  | .knight | .bishop => 3
  | .rook => 5
  | .queen => 9
  | .king => 0

def material (c : Color) (p : Position) : Nat :=
  (Square.all.map fun sq => match p.board sq with
    | some piece => if piece.color = c then points piece.kind else 0
    | none => 0).sum

def level (c : Color) (p : Position) := material c.opponent p ≤ material c p

def CanHold (c : Color) (p : Position) : Prop :=
  p.sideToMove = c ∧ ∃ d, IsLegalMove p d ∧ level c (applyMove p d) ∧
    ∀ a, IsLegalMove (applyMove p d) a →
      let r := applyMove (applyMove p d) a
      a.promotion = none ∧ ¬ Mate c.opponent r ∧
        (level c r ∨ ∃ m, IsLegalMove r m ∧ m.toSq = a.toSq ∧ level c (applyMove r m))

def check (c : Color) (p : Position) : Bool :=
  decide (p.sideToMove = c) && (fastLegalMoves p).any fun d =>
    let q := applyMove p d
    decide (material c.opponent q ≤ material c q) && (fastLegalMoves q).all fun a =>
      let r := applyMove q a
      a.promotion.isNone && (!Replay.mateB c.opponent r &&
        (decide (material c.opponent r ≤ material c r) ||
          (fastLegalMoves r).any fun m => decide (m.toSq = a.toSq) &&
            decide (material c.opponent (applyMove r m) ≤ material c (applyMove r m))))

theorem check_iff {p : Position} {c : Color} : check c p = true ↔ CanHold c p := by
  simp only [check, CanHold, level, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, mem_fastLegalMoves_iff, Option.isNone_iff_eq_none, decide_eq_true_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, Replay.mateB_iff]

def test (xs : List Reply) : Bool :=
  xs.all fun x => x.pending.all fun a =>
    check .black (applyMove x.left.position a) &&
    check .white (applyMove x.right.position (move a))

theorem both {xs : List Reply} (pass : test xs = true) :
    ∀ x ∈ xs, ∀ a ∈ x.pending,
      CanHold .black (stepState x.left a).position ∧
      CanHold .white (stepState x.right (move a)).position := by
  simpa only [test, List.all_eq_true, Bool.and_eq_true, check_iff] using pass

end SolveChess.Reflect.Split.Develop.AdvanceBook.Exchange
