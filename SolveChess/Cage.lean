import SolveChess.Shelter.Motion

/-! # Certifying checks on partially specified boards

Each square has a list of allowed contents. An attack through a line
that is empty even with all possible blockers present works on every
matching board. To exclude an attack, remove all optional blockers.
-/

namespace SolveChess.Cage

abbrev Mask := Square → List (Option Piece)

variable {X : Mask} {b : Board} {s t : Square} {v : Option Piece} {c : Color}

def Fits (X : Mask) (b : Board) := ∀ s, b s ∈ X s

def Mask.put (X : Mask) (s : Square) (v : Option Piece) : Mask :=
  fun u => if u = s then [v] else X u

theorem Fits.put (h : Fits X b) (s : Square) (v : Option Piece) :
    Fits (X.put s v) (b.set s v) := by
  intro u
  by_cases eq : u = s
  · simp [eq, Mask.put]
  simpa [Mask.put, eq] using h u

theorem Fits.only (h : Fits X b) (single : X s = [v]) : b s = v := by
  simpa [single] using h s

def filled : Board := ⟨fun _ => some ⟨.white, .pawn⟩⟩

def Mask.dense (X : Mask) : Board :=
  ⟨fun s => if X s = [none] then none else filled s⟩

def Mask.sparse (X : Mask) : Board :=
  ⟨fun s => if none ∈ X s then none else filled s⟩

theorem attack {a b : Board} {p : Piece} (clear : ∀ u, a u = none → b u = none)
    (h : PieceAttacks a p s t) : PieceAttacks b p s t := by
  have ray (h : PathClear a s t) : PathClear b s t := by
    intro k pos
    have old := h k pos
    cases eq : raySquare? s t k.val <;> simp only [eq] at old ⊢
    exact clear _ old
  rcases p with ⟨color, kind⟩
  cases kind <;> simp only [PieceAttacks] at h ⊢ <;>
    first | exact h | exact ⟨h.1, h.2.1, ray h.2.2⟩

theorem anywhere {p : Piece} (h : PieceAttacks filled p s t) :
    PieceAttacks b p s t := attack (by simp [filled]) h

/-- No allowed piece of this color can attack the square, even if
    every optional blocker disappears. -/
def Mask.safe (X : Mask) (c : Color) (t : Square) : Bool :=
  Square.all.all fun s => (X s).all fun
    | none => true
    | some p => !(p.color == c && decide (PieceAttacks X.sparse p s t))

theorem Fits.safe (fit : Fits X b) (ok : X.safe c t = true) : ¬IsAttacked b c t := by
  rintro ⟨s, hits⟩
  have can := List.all_eq_true.mp (List.all_eq_true.mp ok s (Square.mem_all s)) _ (fit s)
  cases eq : b s with
  | none => simp [eq] at hits
  | some p =>
    rw [eq] at can
    simp only [eq] at hits
    have h : PieceAttacks X.sparse p s t := attack (by
      intro u empty
      have allowed := fit u
      rw [empty] at allowed
      simp [Mask.sparse, allowed]) hits.2
    simp [hits.1, h] at can

/-- A fixed piece attacks despite every possible blocker. -/
def Mask.guarded (X : Mask) (c : Color) (t : Square) : Bool :=
  Square.all.any fun s =>
    match X s with
    | [some p] => p.color == c && decide (PieceAttacks X.dense p s t)
    | _ => false

theorem Fits.guarded (fit : Fits X b) (ok : X.guarded c t = true) : IsAttacked b c t := by
  obtain ⟨s, _, h⟩ := List.any_eq_true.mp ok
  refine ⟨s, ?_⟩
  split at h
  · rename_i p eq
    rw [fit.only eq]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨h.1, attack ?_ h.2⟩
    intro u empty
    by_cases yes : X u = [none]
    · exact fit.only yes
    simp [Mask.dense, yes, filled] at empty
  contradiction

def Mask.outOfCheck (X : Mask) (c : Color) : Bool :=
  Square.all.all fun s => !((X s).contains (some ⟨c,.king⟩)) || X.safe c.opponent s

theorem Fits.outOfCheck (fit : Fits X b) (ok : X.outOfCheck c = true) : ¬InCheck b c := by
  rintro ⟨s, king, check⟩
  have allow := fit s
  rw [king] at allow
  have step := List.all_eq_true.mp ok s (Square.mem_all s)
  simp only [List.contains_iff_mem.mpr allow, Bool.not_true, Bool.false_or] at step
  exact fit.safe step check

end SolveChess.Cage
