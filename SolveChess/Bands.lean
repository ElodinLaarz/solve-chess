import SolveChess.MaterialDraw
import SolveChess.TableIndex

/-! # Compact defenses for positions with two kings

A band fixes the non-king pieces and the turn. Its bit at
`64 * whiteKing + blackKing` marks one proposed zero upper bound.
The fast membership test always compares the reconstructed key.
-/

namespace SolveChess.Bands

open Bounds Frozen

structure Band where
  turn : Color
  pieces : List (Square × Piece)
  mask : Nat

abbrev Region := List Band

def Band.marked (g : Band) (w b : Square) : Bool :=
  g.mask.testBit (64 * squareIndex w + squareIndex b)

def Band.position (g : Band) (w b : Square) : Position :=
  let base := g.pieces.foldl (fun board x => board.set x.1 (some x.2)) Board.empty
  ⟨(base.set w (some ⟨.white, .king⟩)).set b (some ⟨.black, .king⟩), g.turn, .none, none⟩

private def locate (k : PositionKey) (c : Color) : Square :=
  (Square.all.find? fun s => k.board s == some ⟨c, .king⟩).getD Square.a1

def hit (gs : Region) (k : PositionKey) : Bool :=
  let w := locate k .white
  let b := locate k .black
  gs.any fun g => g.turn == k.sideToMove &&
    g.pieces.all (fun x => k.board x.1 == some x.2) &&
    g.marked w b && sameKey (positionKey (g.position w b)) k

def upper (c : Color) (gs : Region) : Upper :=
  fun p => if hit gs (positionKey p) then 0 else materialBound c p

theorem respects (c : Color) (gs : Region) : Respects (upper c gs) := by
  intro p q eq
  simp only [upper, eq, materialBound_respects c p q eq]

def cell (c : Color) (gs : Region) (g : Band) (w b : Square) : Bool :=
  let p := g.position w b
  hit gs (positionKey p) && decide (UpperOK noKeys c (upper c gs) p)

def checkBand (c : Color) (gs : Region) (g : Band) : Bool :=
  Square.all.all fun w => Square.all.all fun b =>
    !g.marked w b || cell c gs g w b

def check (c : Color) (gs : Region) : Bool := gs.all (checkBand c gs)

theorem ok {c : Color} {gs : Region} (pass : check c gs = true) (p : Position) :
    UpperOK noKeys c (upper c gs) p := by
  by_cases yes : hit gs (positionKey p) = true
  · obtain ⟨g, mem, h⟩ := List.any_eq_true.mp yes
    obtain ⟨marked, eq⟩ := (Bool.and_eq_true _ _).mp h
    have bit := ((Bool.and_eq_true _ _).mp marked).2
    have good := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp pass g mem) _ (Square.mem_all (locate (positionKey p) .white)))
      _ (Square.mem_all (locate (positionKey p) .black))
    rw [bit, Bool.not_true, Bool.false_or] at good
    apply (upperOK_congr (respects c gs) (sameKey_iff.mp eq)).mp
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp good).2
  · refine upperOK_mono (show upper c gs p = materialBound c p from if_neg yes) ?_
      (materialBound_ok noKeys c p)
    intro q
    unfold upper
    split <;> omega

def accepts (c : Color) (gs : Region) (p : Position) : Bool :=
  hit gs (positionKey p) && decide (¬ Mate c p) && check c gs

/-- Correct at every clock and after every history. -/
def draw (s : GameState) (w b : Region)
    (hw : accepts .white w s.position = true) (hb : accepts .black b s.position = true) :
    SolutionFrom s := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hw hb
  exact Bounds.draw (white := upper .white w) (black := upper .black b)
    (ok hw.2) (ok hb.2)
    (by rw [upper, if_pos hw.1.1]; exact Nat.zero_le _)
    (by rw [upper, if_pos hb.1.1]; exact Nat.zero_le _) hw.1.2 hb.1.2

end SolveChess.Bands
