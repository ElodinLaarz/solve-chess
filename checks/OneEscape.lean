import SolveChess.Reflect.OneEscape

/-! Three ways to arrive at the same checking tactic. -/

namespace SolveChess.Reflect.Split.Develop.Converge.KingWalk

open Square

def walk (pawn : Move) : Line :=
  ⟨⟨e2,e4,none⟩, [⟨e1,e2,none⟩, ⟨b8,c6,none⟩, pawn, ⟨f8,b4,none⟩, ⟨e2,f3,none⟩,
    ⟨c6,d4,none⟩, ⟨f3,g4,none⟩], ⟨d7,d5,none⟩, ⟨g4,g3,none⟩, ⟨g7,g6,none⟩⟩

def lines := [walk ⟨d2,d4,none⟩, walk ⟨d2,d3,none⟩, walk ⟨h2,h4,none⟩]

set_option maxRecDepth 36000
set_option maxHeartbeats 150000000
set_option Elab.async false

def passes (x : Line) : Bool :=
  testReset x && x.direct.last.halfMoveClock == 1 &&
    (fastLegalMoves x.direct.choice.position).contains ⟨g4,h5,none⟩ &&
    (fastLegalMoves x.other.choice.position).contains ⟨g5,h4,none⟩

theorem checked : lines.all passes = true := by decide +kernel

/-- Both choices are real and reachable. Each has two legal replies, with
    immediate mate after the king goes to the h-file. -/
theorem three {x : Line} (mem : x ∈ lines) :
    Result .white x.direct.last.position 1 x.direct ∧
    Result .black (pos x.direct.last.position) 1 x.other ∧
    Exact .white x.direct x.escape ∧ Exact .black x.other x.escape := by
  have ok := List.all_eq_true.mp checked x mem
  simp only [passes, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨test,clock⟩,_⟩,_⟩ := ok
  have pairOK := test
  simp only [testReset, Bool.and_eq_true, clock] at pairOK
  obtain ⟨direct, other, _⟩ := shared pairOK.1.1.1
  exact ⟨direct, other, one_escape test⟩

/-- info: 'SolveChess.Reflect.Split.Develop.Converge.KingWalk.three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms three

end SolveChess.Reflect.Split.Develop.Converge.KingWalk
