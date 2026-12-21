import FollowUpData

/-! The three king walks with the same queen move after the escape. -/

namespace SolveChess.Reflect.Split.Develop.FollowUp.KingWalk

open Square

set_option maxRecDepth 36000
set_option maxHeartbeats 120000000

/-- A second visit is legal. Before the third, the intended return
    itself is enough to claim. After it, the immediate claim works. -/
theorem intended :
    let lap : List Move := [⟨g1,f3,none⟩, ⟨g8,f6,none⟩, ⟨f3,g1,none⟩, ⟨f6,g8,none⟩]
    let ms := lap ++ lap
    Queen.legalFast initialState ms = true ∧
    Compel.early (endOf lap) = true ∧
    Perpetual.copies (endOf ms.dropLast) = 2 ∧
    Compel.early (endOf ms.dropLast) = false ∧
    Perpetual.copies (endOf ms) = 3 ∧
    Compel.early (endOf ms) = false := by decide +kernel

def blackMove (s : GameState) : Move :=
  if s.history.length = 10 then ⟨d7,d5,none⟩ else ⟨d8,f6,none⟩

def whiteMove (s : GameState) : Move :=
  if s.history.length = 11 then ⟨d2,d4,none⟩ else ⟨d1,f3,none⟩

/-- A single player for each color, covering all three walks. -/
theorem two_moves : Joint rows ↔ Remaining rows := by
  apply joint legal checked blackMove whiteMove
  intro x hx
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem mates {x : Case} (mem : x ∈ rows) {w : Win} (hw : w ∈ x.wins) :
    Won .black (stepState x.choice.reply.left w.attack) w.program.plan w.turns ∧
    Won .white (stepState x.choice.reply.right (move w.attack))
      w.program.other w.turns := by
  have pass := List.all_eq_true.mp checked x mem
  exact (win (x := x.choice) (w := w) (List.all_eq_true.mp pass w hw)).2.2

/-- info: 'SolveChess.Reflect.Split.Develop.FollowUp.KingWalk.two_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms two_moves
/-- info: 'SolveChess.Reflect.Split.Develop.FollowUp.KingWalk.mates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mates

end SolveChess.Reflect.Split.Develop.FollowUp.KingWalk
