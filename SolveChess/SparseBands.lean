import SolveChess.Bands
import SolveChess.Support

/-! # Sparse verification of defenses

The fast check only proposes evidence for the reference `Bands.cell`.
Each successful lookup implies a full key match, and a rule exit must
prove a zero upper bound for the resulting position.
-/

namespace SolveChess.Bands

open Bounds Frozen

def Band.squares (g : Band) (w b : Square) : List Square :=
  w :: b :: g.pieces.map Prod.fst

private theorem written {xs : List Square} (pieces : List (Square × Piece))
    (mem : ∀ pair ∈ pieces, pair.1 ∈ xs) {board : Board} (h : Supports xs board) :
    Supports xs (pieces.foldl (fun b x => b.set x.1 (some x.2)) board) := by
  induction pieces generalizing board with
  | nil => exact h
  | cons x rest ih =>
    exact ih (fun y hy => mem y (.tail _ hy)) (h.put (mem x (.head _)) _)

theorem Band.support (g : Band) (w b : Square) :
    Supports (g.squares w b) (g.position w b).board := by
  unfold position
  apply Supports.put _ (.tail _ (.head _))
  apply Supports.put _ (.head _)
  exact written _ (fun x hx => .tail _ (.tail _ (List.mem_map_of_mem hx))) (Supports.empty _)

namespace Local

variable {xs ys : List Square} {p : Position} {k l : PositionKey} {gs : Region}

/-- Include squares from both sides so that an extra piece also fails. -/
def same (xs ys : List Square) (k l : PositionKey) : Bool :=
  k.sideToMove == l.sideToMove && k.castling == l.castling &&
    k.effectiveEnPassant == l.effectiveEnPassant &&
    (xs ++ ys).all fun s => k.board s == l.board s

theorem same_sound (hk : Supports xs k.board) (hl : Supports ys l.board)
    (h : same xs ys k l = true) : k = l := by
  simp only [same, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  apply sameKey_iff.mp
  simp only [sameKey, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h.1, ?_⟩
  intro s
  by_cases mem : s ∈ xs ++ ys
  · exact h.2 s mem
  simp at mem
  rw [hk.outside mem.1, hl.outside mem.2]

def uniqueKing (xs : List Square) (board : Board) (c : Color) (s : Square) : Bool :=
  board s == some ⟨c, .king⟩ &&
    xs.all fun a => a == s || board a != some ⟨c, .king⟩

theorem uniqueKing_iff {board : Board} {c : Color} {s : Square}
    (cover : Supports xs board) (yes : uniqueKing xs board c s = true) (t : Square) :
    board t = some ⟨c, .king⟩ ↔ t = s := by
  simp only [uniqueKing, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at yes
  exact ⟨fun eq => (yes.2 t (cover t _ eq)).resolve_right (fun no => no eq),
    fun eq => eq.symm ▸ yes.1⟩

def lookup (xs : List Square) (p : Position) (gs : Region) (w b : Square) : Bool :=
  uniqueKing xs p.board .white w && uniqueKing xs p.board .black b &&
    gs.any fun g => g.turn == p.sideToMove &&
      g.pieces.all (fun x => p.board x.1 == some x.2) &&
      g.marked w b &&
      same (g.squares w b) xs (positionKey (g.position w b)) (positionKey p)

theorem lookup_sound {w b : Square} (cover : Supports xs p.board)
    (h : lookup xs p gs w b = true) : hit gs (positionKey p) = true := by
  simp only [lookup, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨white, black⟩, g, mem, ⟨⟨turn, pieces⟩, marked⟩, eq⟩ := h
  exact hit_of (uniqueKing_iff cover white) (uniqueKing_iff cover black) mem
    (beq_iff_eq.mp turn) pieces marked (same_sound (g.support w b) cover eq)

/-- Look for rule exits over the supplied support. Only a candidate for
    the single-minor rule has to run its full reference test. -/
def exit (xs : List Square) (c : Color) (board : Board) : Bool :=
  (xs.all fun s => (board s).all fun x => x.color != c || x.kind == .king) ||
  ((xs.all fun s => (board s).all fun x =>
    x.kind == .king || x.kind == .knight || x.kind == .bishop) && decide (MinorMaterial board))

theorem exit_sound {c : Color} (cover : Supports xs p.board)
    (h : exit xs c p.board = true) : materialBound c p = 0 := by
  rcases (Bool.or_eq_true _ _).mp h with lone | minor
  · have only : OnlyKing c p.board := by
      intro s x eq col
      have kind := List.all_eq_true.mp lone s (cover _ _ eq)
      simpa [eq, col] using kind
    simp [materialBound, loneKing_eq_zero only]
  · have light := of_decide_eq_true ((Bool.and_eq_true _ _).mp minor).2
    simp [materialBound, oneMinor, light]

def notMate (xs : List Square) (c : Color) (p : Position) : Bool :=
  p.sideToMove.opponent != c || !Sparse.checked xs p.board p.sideToMove ||
    !(Sparse.moves xs p).isEmpty

theorem notMate_sound {c : Color} (cover : Supports xs p.board)
    (good : notMate xs c p = true) : ¬ Mate c p := by
  rintro ⟨⟨check, stuck⟩, side⟩
  have empty : Sparse.moves xs p = [] := by
    cases eq : Sparse.moves xs p with
    | nil => rfl
    | cons m _ => exact (stuck ⟨m, (Sparse.mem_moves cover m).mp (by simp [eq])⟩).elim
  simp [notMate, side, (Sparse.checked_iff cover _).mpr check, empty] at good

def shifted (m : Move) (s : Square) : Square :=
  if m.fromSq = s then m.toSq else s

def stopped (c : Color) (gs : Region) (xs : List Square) (p : Position)
    (w b : Square) (m : Move) : Bool :=
  let q := applyMove p m
  let ys := Sparse.after xs p.board m
  (lookup ys q gs (shifted m w) (shifted m b) || exit ys c q.board) && notMate ys c q

theorem stopped_sound {c : Color} {w b : Square} {m : Move}
    (cover : Supports xs p.board) (h : stopped c gs xs p w b m = true) :
    Stops noKeys c (upper c gs) p m := by
  have next : Supports (Sparse.after xs p.board m) (applyMove p m).board :=
    Sparse.after_support cover m
  obtain ⟨found, nm⟩ := (Bool.and_eq_true _ _).mp h
  have zero : upper c gs (applyMove p m) = 0 := by
    unfold upper
    rcases (Bool.or_eq_true _ _).mp found with row | rule
    · exact if_pos (lookup_sound next row)
    · rw [exit_sound next rule, ite_self]
  refine ⟨.inr ?_, notMate_sound next nm⟩
  rw [zero]
  split
  · rfl
  · exact .inr (Nat.zero_le _)

def test (c : Color) (gs : Region) (g : Band) (w b : Square) : Bool :=
  let p := g.position w b
  let xs := g.squares w b
  let ms := Sparse.moves xs p
  let good := stopped c gs xs p w b
  lookup xs p gs w b &&
    (ms.isEmpty || if p.sideToMove = c then ms.all good else ms.any good)

theorem test_sound {c : Color} {g : Band} {w b : Square} (h : test c gs g w b = true) :
    cell c gs g w b = true := by
  have cover := g.support w b
  unfold test at h
  dsimp only at h
  obtain ⟨here, rest⟩ := (Bool.and_eq_true _ _).mp h
  unfold cell
  exact (Bool.and_eq_true _ _).mpr ⟨lookup_sound cover here, decide_eq_true (by
    rcases (Bool.or_eq_true _ _).mp rest with empty | pass
    · refine .inr (.inr (.inl ?_))
      rintro ⟨m, legal⟩
      have mem := (Sparse.mem_moves cover m).mpr legal
      rw [List.isEmpty_iff.mp empty] at mem
      contradiction
    refine .inr (.inr (.inr (.inr ?_)))
    split at pass <;> rename_i side
    · rw [if_pos side]
      exact fun m hm => stopped_sound cover
        (List.all_eq_true.mp pass m ((Sparse.mem_moves cover m).mpr hm))
    · rw [if_neg side]
      obtain ⟨m, mem, good⟩ := List.any_eq_true.mp pass
      exact ⟨m, (Sparse.mem_moves cover m).mp mem, stopped_sound cover good⟩)⟩

/-- Order by the attacking king, which spreads the work more evenly
    when only a few defending king squares are viable. -/
def row (c : Color) (gs : Region) (g : Band) (a d : Square) : Bool :=
  let ok := fun w b => !g.marked w b || test c gs g w b
  match c with
  | .white => ok a d
  | .black => ok d a

def chunk (c : Color) (gs : Region) (g : Band) (xs : List Square) : Bool :=
  xs.all fun a => Square.all.all (row c gs g a)

theorem splitAt (n : Nat) {c : Color} {g : Band} {xs : List Square}
    (front : chunk c gs g (xs.take n) = true)
    (rest : chunk c gs g (xs.drop n) = true) : chunk c gs g xs = true := by
  unfold chunk at *
  rw [← List.take_append_drop n xs, List.all_append, front, rest]
  rfl

theorem pass {c : Color} {g : Band} (h : chunk c gs g Square.all = true) :
    checkBand c gs g = true := by
  refine List.all_eq_true.mpr fun w hw => List.all_eq_true.mpr fun b hb => ?_
  have good : (!g.marked w b || test c gs g w b) = true := by
    cases c
    · exact List.all_eq_true.mp (List.all_eq_true.mp h w hw) b hb
    · exact List.all_eq_true.mp (List.all_eq_true.mp h b hb) w hw
  exact (Bool.or_eq_true _ _).mpr (((Bool.or_eq_true _ _).mp good).imp_right test_sound)

end Local
end SolveChess.Bands
