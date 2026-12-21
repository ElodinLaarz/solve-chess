import SolveChess.Corner
import SolveChess.Exact
import SolveChess.LoneKing

/-! Kernel replay of the extracted 251-row defense against the a-pawn. -/

namespace SolveChess.PawnDefense

open Bounds Square

/-- Group by side to move, black king and pawn. As in `Corner.board`,
    a pawn on the black king's square represents a captured pawn. -/
structure Group where
  turn : Color
  black : Square
  pawn : Square
  white : List Square

def groups : List Group :=
  [⟨.black, a8, a4, [e1]⟩,
   ⟨.white, a7, a4, [e1]⟩,
   ⟨.black, a7, a5, [a3, a4, b3, b4, b5, c3, c4, c5, e1]⟩,
   ⟨.white, a6, a5, [a3, a4, b3, b4, c3, c4, c5, e1]⟩,
   ⟨.black, a6, a5, [a2, a3, a4, b2, b3, b4, c2, c3, c4, c5, c6, d1, d2, d3, d4, d5, d6, e2, f1, f2]⟩,
   ⟨.white, a5, a5, [a2, a3, b2, b3, c2, c3, c4, c5, c6, d1, d2, d3, d4, d5, d6, e2, f1, f2]⟩,
   ⟨.black, a7, a4, [d1, d2, e2, f1, f2]⟩,
   ⟨.white, a6, a4, [a3, b3, d1, d2, e2, f1, f2]⟩,
   ⟨.black, a6, a4, [a2, a3, b2, b3, b4, c1, c2, c3, c4, d1, d2, d3, e1, e2, e3, f1, f2, f3, g1, g2, g3]⟩,
   ⟨.white, a5, a4, [a2, a3, b2, b3, c1, c2, c3, c4, d1, d2, d3, e1, e2, e3, f1, f2, f3, g1, g2, g3]⟩,
   ⟨.black, a5, a4, [a1, a2, a3, b1, b2, b3, c1, c2, c3, c4, c5, d1, d2, d3, d4, d5, e1, e2, e3, e4, f1, f2, f3, f4, g1, g2, g3, g4, h1, h2, h3, h4]⟩,
   ⟨.white, a4, a4, [a1, a2, b1, b2, c1, c2, c3, c4, c5, d1, d2, d3, d4, d5, e1, e2, e3, e4, f1, f2, f3, f4, g1, g2, g3, g4, h1, h2, h3, h4]⟩,
   ⟨.white, b6, a4, [b4]⟩,
   ⟨.black, b6, a4, [a3, b3, c3, c4]⟩,
   ⟨.black, b6, a5, [b4]⟩,
   ⟨.white, a7, a5, [a4, b4]⟩,
   ⟨.black, a7, a6, [a3, a4, a5, b3, b4, b5, c3, c4, c5, c6, c7, d3, d4, d5, d6, d7]⟩,
   ⟨.white, a6, a6, [a3, a4, b3, b4, c3, c4, c5, c6, c7, d3, d4, d5, d6, d7]⟩,
   ⟨.white, b7, a5, [b5]⟩,
   ⟨.black, b7, a5, [a4, b4, c4, c5]⟩,
   ⟨.black, b7, a6, [b5]⟩,
   ⟨.white, a7, a6, [a4, a5, b4, b5, c4, c5, c6]⟩,
   ⟨.white, a8, a6, [a5, b5]⟩,
   ⟨.black, a8, a7, [a5, a6, b5, c5, c6, c7]⟩,
   ⟨.white, a7, a7, [a5, b5, c5, c6, c7]⟩,
   ⟨.black, a8, a6, [a4, a5, b4, b5, b6, c4, c5, c6]⟩,
   ⟨.white, b8, a6, [b6]⟩,
   ⟨.black, b8, a6, [a5, b5, c5, c6]⟩,
   ⟨.black, b8, a7, [b6]⟩,
   ⟨.white, a8, a7, [b6]⟩]

def entries : List Entry :=
  groups.flatMap fun g =>
    g.white.map fun w => ⟨Corner.position w g.black g.pawn g.turn, 0⟩

def slot (key : PositionKey) : List Group → Nat → Option Nat
  | [], _ => none
  | g :: gs, base =>
    if key.sideToMove = g.turn ∧ key.board g.black = some ⟨.black, .king⟩ ∧
        (if g.black = g.pawn then ∀ s ∈ [a4, a5, a6, a7], key.board s ≠ some ⟨.white, .pawn⟩
         else key.board g.pawn = some ⟨.white, .pawn⟩) then
      (g.white.findIdx? (fun w => key.board w == some ⟨.white, .king⟩)).map (base + ·)
    else slot key gs (base + g.white.length)

def table : Table := ⟨entries.toArray, fun k => slot k groups 0⟩

def root := Corner.position e1 a8 a4 .black

theorem size : table.entries.size = 251 := by decide +kernel

theorem covers : table.upper root = 0 := by decide +kernel

private def rowOK (e : Entry) : Bool :=
  table.shows e && decide (UpperOK noKeys .white table.upper e.position)

private theorem splitRows (xs : List Entry)
    (front : (xs.take 8).all rowOK = true) (rest : (xs.drop 8).all rowOK = true) :
    xs.all rowOK = true := by
  rw [← List.take_append_drop 8 xs, List.all_append, front, rest]
  rfl

-- A separate kernel reduction per block bounds the large temporary
-- expressions produced by evaluating legal moves and comparing keys.
set_option maxHeartbeats 4000000 in
set_option Elab.async false in
theorem checked : table.checkUpper noKeys .white = true := by
  change entries.toArray.toList.all rowOK = true
  rw [List.toList_toArray]
  iterate 31
    apply splitRows
    · as_aux_lemma => decide +kernel
  decide +kernel

theorem lone : OnlyKing .black root.board := by decide +kernel

/-- The submitted defense plus the lone-king rule work at every clock,
    even with earlier repetitions. -/
def solution {s : GameState} (here : s.position = root) : SolutionFrom s :=
  Bounds.draw (white := table.upper) (black := loneKing .black)
    (Table.upper_ok checked) (loneKing_ok _ .black)
    (by rw [here, covers]; exact Nat.zero_le _)
    (by rw [here, loneKing_eq_zero lone]; exact Nat.zero_le _)
    (by rw [here]; decide) (by rw [here]; decide)

theorem draw {s : GameState} (here : s.position = root) : HasValue s .draw :=
  (solution here).hasValue

/-- info: 'SolveChess.PawnDefense.table' depends on axioms: [propext] -/
#guard_msgs in #print axioms table

/-- info: 'SolveChess.PawnDefense.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms draw

end SolveChess.PawnDefense
