import SolveChess.Shelter.Play

/-! # Keeping the king shelter in place without a time limit

One knight guards the pawn beside the king. The other can go out
and back. On a non-capturing attack the destination is either allowed
by the mask or a square where a defender can take the intruder.
-/

namespace SolveChess.Contact

open Shelter Horizon Square Fast

/-- The second knight is either at home or on the edge. -/
def wing (c : Color) (out : Bool) : Square :=
  if c = .white then (if out then a6 else b8) else (if out then a3 else b1)

def shape (c : Color) (out : Bool) : Mask :=
  put (put (shelter c) (wing c out) (some ⟨c.opponent, .knight⟩)) (wing c (!out)) none

/-- Only these extra replies can be needed when an attack lands
    on an empty square forbidden by the mask. -/
def guardFrom (c : Color) (out : Bool) (t : Square) : Square × PieceKind :=
  match t.file.val with
  | 3 => (if c = .white then c7 else c2, .pawn)
  | 5 => (if c = .white then g7 else g2, .pawn)
  | 6 => (if c = .white then h8 else h1, .rook)
  | _ => (wing c out, .knight)

variable {p : Position} {c : Color} {b : Board} {out : Bool} {m : Move}

private theorem blocked (c : Color) (out : Bool) (t : Square)
    (empty : (shape c out t).accepts c none = true) (restricted : shape c out t ≠ .free) :
    canTake c (shape c out) (guardFrom c out t).1 t (guardFrom c out t).2 := by
  have all : ∀ u ∈ Square.all, (shape c out u).accepts c none = true →
      shape c out u ≠ .free →
      canTake c (shape c out) (guardFrom c out u).1 u (guardFrom c out u).2 := by
    cases c <;> cases out <;> decide +kernel
  exact all _ (Square.mem_all _) empty restricted

theorem weaker (fit : Fits c b (shape c out)) : Fits c b (shelter c) := by
  intro u
  have all : ∀ s ∈ Square.all, shelter c s = .free ∨ shape c out s = shelter c s := by
    cases c <;> cases out <;> decide +kernel
  rcases all u (Square.mem_all _) with e | e
  · rw [e]
    rfl
  · rw [← e]
    exact fit _

private theorem erase (c : Color) (out : Bool) (s : Square) :
    erasable c (shape c out s) = true := by
  have all : ∀ u ∈ Square.all, erasable c (shape c out u) = true := by
    cases c <;> cases out <;> decide +kernel
  exact all _ (Square.mem_all _)

private theorem far (c : Color) (out : Bool) (s : Square)
    (back : s.rank = pawnPromoRank c.opponent) : shape c out s = .free := by
  have all : ∀ u ∈ Square.all, u.rank = pawnPromoRank c.opponent → shape c out u = .free := by
    cases c <;> cases out <;> decide +kernel
  exact all _ (Square.mem_all _) back

/-- The attacking side moves next. The other 48 squares can contain
    any pieces except another defending king. -/
def Guarded (c : Color) (p : Position) : Prop :=
  p.sideToMove = c ∧ p.enPassant = none ∧ Located c p.board ∧
    ∃ out : Bool, Fits c p.board (shape c out)

def patrol (c : Color) (out : Bool) : Move := ⟨wing c out, wing c (!out), none⟩

private theorem swap (fit : Fits c b (shape c out)) :
    Fits c ((b.set (wing c out) none).set (wing c (!out)) (some ⟨c.opponent, .knight⟩))
      (shape c (!out)) := by
  have ne : wing c out ≠ wing c (!out) := by cases c <;> cases out <;> decide +kernel
  intro u
  by_cases e : u = wing c out
  · simp [shape, put, e, ne, Cell.accepts]
  by_cases f : u = wing c (!out)
  · simp [shape, put, f, ne.symm, Cell.accepts]
  have ok := fit u
  simp [shape, put, e, f] at ok ⊢
  exact ok

theorem patrol_safe (turn : p.sideToMove = c.opponent) (loc : Located c p.board)
    (fit : Fits c p.board (shape c out)) :
    IsLegalMove p (patrol c out) ∧ Guarded c (applyMove p (patrol c out)) := by
  have ne : wing c out ≠ wing c (!out) := by cases c <;> cases out <;> decide +kernel
  have src : p.board (wing c out) = some ⟨c.opponent, .knight⟩ :=
    fit.fixed (by simp only [shape, put, if_neg ne, if_true])
  have empty : p.board (wing c (!out)) = none := fit.fixed (by simp [shape, put])
  have hit : PieceAttacks p.board ⟨c.opponent, .knight⟩ (wing c out) (wing c (!out)) := by
    simp only [PieceAttacks]
    cases c <;> cases out <;> decide +kernel
  have update : (applyMove p (patrol c out)).board =
      (p.board.set (wing c out) none).set (wing c (!out)) (some ⟨c.opponent, .knight⟩) := by
    simp [patrol, applyMove, applyBoard, src]
  have guard : Fits c (applyMove p (patrol c out)).board (shape c (!out)) := update ▸ swap fit
  have king : Located c (applyMove p (patrol c out)).board := by
    rw [update]
    exact (loc.set _ (by simp)).set _ (by simp)
  refine ⟨⟨?_, ?_⟩, by simp [applyMove, turn], by simp [patrol, applyMove, src],
    king, !out, guard⟩
  · refine ⟨ne, by simp [patrol, empty], ?_⟩
    simp only [patrol, src, turn]
    exact ⟨trivial, trivial, hit⟩
  · rw [turn]
    exact (weaker guard).safe king (sheltered c)

theorem Guarded.notMate (h : Guarded c p) (legal : IsLegalMove p m) :
    ¬ Frozen.Mate c (applyMove p m) := by
  obtain ⟨side, ep, loc, _, fit⟩ := h
  exact noMateInOne (weaker fit) loc side ep legal

/-- One of the defender's legal moves either captures a piece or
    restores the guard. An attacking capture ends this obligation. -/
def CanReply (c : Color) (p : Position) : Prop :=
  ∃ d, IsLegalMove p d ∧ (isCapture p d = true ∨ Guarded c (applyMove p d))

theorem Guarded.quiet (h : Guarded c p) (legal : IsLegalMove p m)
    (no : isCapture p m = false) : CanReply c (applyMove p m) := by
  obtain ⟨side, ep, loc, out, fit⟩ := h
  have turn : (applyMove p m).sideToMove = c.opponent := by simp [applyMove, side]
  have next (king : Located c (applyMove p m).board)
      (ok : Fits c (applyMove p m).board (shape c out)) : CanReply c (applyMove p m) :=
    let move := patrol_safe turn king ok
    ⟨_, move.1, .inr move.2⟩
  by_cases special : IsCastleMove p m
  · obtain ⟨ok, king⟩ := castle fit loc side special (far c out)
    exact next king ok
  have empty : p.board m.toSq = none := by
    simp [isCapture] at no
    exact no.1
  obtain ⟨k, src⟩ := source side legal
  have update := ordinary side ep legal src special
  have rest := fit.erase (erase c out _) src
  have king := loc.set m.fromSq (a := none) (by simp)
  by_cases allow : (shape c out m.toSq).accepts c (some ⟨c, arrival m k⟩) = true
  · apply next
    · rw [update]
      exact king.set _ (by simp)
    · rw [update]
      exact rest.set allow
  · have restrict : shape c out m.toSq ≠ .free := by intro e; simp [e, Cell.accepts] at allow
    have ok := blocked c out m.toSq (by rw [← empty]; exact fit _) restrict
    have take := ok.legal rest king turn update (side ▸ legal.2)
    exact ⟨_, take, .inl (by simp [isCapture, update])⟩

end SolveChess.Contact
