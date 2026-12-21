import SolveChess.Shelter.Mask

/-! # A two-sided king shelter

Before the knight moves we reserve its destination. After it moves,
a defender can recapture on each exposed square near the home king.
Each test below runs once per geometry, independently of the pieces
elsewhere on the board.
-/

namespace SolveChess.Shelter

open Fast Horizon Square

def depth (c : Color) (s : Square) : Nat :=
  if c = .white then 7 - s.rank.val else s.rank.val

def own (c : Color) (k : PieceKind) : Cell := .fixed (some ⟨c.opponent, k⟩)

def ready (c : Color) (s : Square) : Cell :=
  match depth c s, s.file.val with
  | 0, 2 | 0, 5 => own c .bishop
  | 0, 3 => own c .queen
  | 0, 4 => own c .king
  | 0, 6 => own c .knight
  | 0, 7 => own c .rook
  | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6 => own c .pawn
  | 2, 3 | 2, 5 => .noKnight
  | 2, 7 => .landing
  | _, _ => .free

def flank (c : Color) : Move :=
  if c = .white then ⟨g8, h6, none⟩ else ⟨g1, h3, none⟩

def shelter (c : Color) : Mask :=
  put (put (ready c) (flank c).fromSq none) (flank c).toSq (some ⟨c.opponent, .knight⟩)

inductive Answer where
  | ignore
  | jump
  | king
  | take (src : Square) (kind : PieceKind)

def answer (c : Color) (s : Square) : Answer :=
  let back := if c = .white then (7 : Fin 8) else 0
  let pawn := if c = .white then (6 : Fin 8) else 1
  match depth c s, s.file.val with
  | 0, 3 | 0, 5 => .jump
  | 0, 4 => .king
  | 1, 2 | 1, 4 => .take ⟨3, back⟩ .queen
  | 1, 3 => .take ⟨2, back⟩ .bishop
  | 1, 5 => .take (flank c).toSq .knight
  | 1, 6 => .take ⟨5, back⟩ .bishop
  | 2, 3 => .take ⟨2, pawn⟩ .pawn
  | 2, 5 => .take ⟨6, pawn⟩ .pawn
  | _, _ => .ignore

/-- Check the recapture even after removing its source as a blocker.
    All sliding recaptures here are adjacent. -/
def canTake (c : Color) (X : Mask) (s t : Square) (k : PieceKind) : Prop :=
  X s = own c k ∧ k ≠ .king ∧
  (k = .pawn → t.rank ≠ pawnPromoRank c.opponent) ∧
  (k ≠ .knight → between s t = []) ∧
  PieceAttacks Board.empty ⟨c.opponent, k⟩ s t ∧
  secure c (put (put X s none) t (some ⟨c.opponent, k⟩)) = true

instance (c : Color) (X : Mask) (s t : Square) (k : PieceKind) :
    Decidable (canTake c X s t k) := by unfold canTake; infer_instance

def relax (X : Mask) (t : Square) : Mask := fun s => if s = t then .free else X s

def verified (c : Color) (t : Square) : Bool :=
  let X := shelter c
  match answer c t with
  | .ignore => secure c (relax X t)
  | .king => decide (X t = own c .king)
  | .jump => decide (X t = own c .queen ∨ X t = own c .bishop) &&
      screened c X t && secure c (put X t (some ⟨c, .knight⟩))
  | .take s k => decide (canTake c X s t k)

set_option maxHeartbeats 1000000

theorem checked (c : Color) (t : Square) : verified c t = true := by
  have all : ∀ u ∈ Square.all, verified c u = true := by cases c <;> decide +kernel
  exact all t (Square.mem_all _)

theorem sheltered (c : Color) : secure c (shelter c) = true := by
  cases c <;> decide +kernel

def erasable (c : Color) : Cell → Bool
  | .fixed (some x) => x.color != c
  | _ => true

theorem eraseReady (c : Color) (s : Square) : erasable c (ready c s) = true := by
  have all : ∀ u ∈ Square.all, erasable c (ready c u) = true := by cases c <;> decide +kernel
  exact all s (Square.mem_all _)

theorem eraseShelter (c : Color) (s : Square) : erasable c (shelter c s) = true := by
  have all : ∀ u ∈ Square.all, erasable c (shelter c u) = true := by cases c <;> decide +kernel
  exact all s (Square.mem_all _)

theorem Fits.erase {c : Color} {b : Board} {X : Mask} {s : Square} {k : PieceKind}
    (h : Fits c b X) (can : erasable c (X s) = true) (src : b s = some ⟨c, k⟩) :
    Fits c (b.set s none) X := by
  apply h.set
  have ok := h s
  rw [src] at ok
  cases eq : X s with
  | fixed a =>
    rw [eq] at ok can
    simp only [Cell.accepts, beq_iff_eq] at ok
    simp [ok, erasable] at can
  | _ => rfl

end SolveChess.Shelter
