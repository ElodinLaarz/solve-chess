import SolveChess.Reflect.Converge

/-! # A value-preserving queen block in fifteen opening pairs -/

namespace SolveChess.Reflect.Split.Develop.Converge.QueenBlock

open Square

private def beginLine : List Move :=
  [⟨d1,d3,none⟩, ⟨f8,b4,none⟩, ⟨e1,d1,none⟩, ⟨d8,h4,none⟩]

private def takeKnight : List Move := [⟨b1,d2,none⟩, ⟨b4,d2,none⟩]

/-- The queen takes the pawn before the rook moves. The bishop checks last. -/
def bishopCheck (early : Bool) (q : Square) : Line :=
  let attack : List Move := [⟨d3,q,none⟩, ⟨h4,d4,none⟩]
  let order := if early then attack ++ takeKnight else takeKnight ++ attack
  ⟨⟨d2,d4,none⟩, beginLine ++ order ++ [⟨a1,b1,none⟩],
    ⟨d2,b4,none⟩, ⟨q,d3,none⟩, ⟨d4,d2,none⟩⟩

/-- The final check is the queen capture, resetting the clock. -/
def queenCheck (q : Square) : Line :=
  ⟨⟨d2,d4,none⟩, beginLine ++ takeKnight ++ [⟨a1,b1,none⟩, ⟨d2,b4,none⟩, ⟨d3,q,none⟩],
    ⟨h4,d4,none⟩, ⟨q,d3,none⟩, ⟨d4,d2,none⟩⟩

def lines : List Line :=
  [f3,g3].map (bishopCheck true) ++ [b5,f5,a6,g6].map (bishopCheck false) ++
    [f3,g3,h3,b3,a3,f5,g6,b5,a6].map queenCheck

def target := (queenCheck f3).direct.last

set_option maxRecDepth 36000
set_option maxHeartbeats 150000000
set_option Elab.async false

theorem checked : lines.all (pair target.position 1) = true := by
  decide +kernel

open Bounds Frozen OpeningCertificate

theorem exactRoute {r : Line} (mem : r ∈ lines) :
    Result .white target.position 1 r.direct ∧ Result .black (pos target.position) 1 r.other ∧
    (Frozen.test r.direct.before .white = true ∨ Frozen.test r.other.before .black = true →
      wins noKeys .white target.position 1 = true) :=
  shared (List.all_eq_true.mp checked r mem)

theorem earliest : once target = true ∧ target.halfMoveClock = 1 := by decide +kernel

/-- Even a defense depending on the actual history of the early arrival
    rules out an attacking win in all 30 starts. The efficient player
    construction in ConvergePlay uses a position bound instead. -/
theorem sufficient {f : Strategy .black} (safe : ForcesAtLeastDraw .black f target)
    {r : Line} (mem : r ∈ lines) :
    (¬ ∃ w, ForcesWin .white w r.direct.before) ∧ (¬ ∃ b, ForcesWin .black b r.other.before) := by
  have no : ¬ (Frozen.test r.direct.before .white = true ∨
      Frozen.test r.other.before .black = true) := by
    intro either
    have atTarget : Frozen.test target .white = true := by
      rw [once_test earliest.1, earliest.2]
      exact (exactRoute mem).2.2 either
    obtain ⟨_, _, w, d⟩ := guarantees_vs_guarantees (attack_wins atTarget) safe
    rcases d with d | d <;> cases w <;> contradiction
  simpa only [Frozen.test_iff, not_or] using no

end SolveChess.Reflect.Split.Develop.Converge.QueenBlock
