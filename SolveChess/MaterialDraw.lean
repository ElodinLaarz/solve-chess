import SolveChess.Exact
import SolveChess.Minor

/-! # Defenses that stop at proved material rules -/

namespace SolveChess.Bounds.Table

open Frozen

/-- Check a defense at the target and every row it submits. A zero
    upper bound covers all clocks. The mate test matters even at zero. -/
def holds (c : Color) (p : Position) (t : Table) : Bool :=
  (t.upperWith (materialBound c) p == 0) && decide (¬ Mate c p) &&
    t.checkUpperWith noKeys c (materialBound c)

def defense (c : Color) (t : Table) (s : GameState) : Strategy c.opponent :=
  defend noKeys c (t.upperWith (materialBound c)) (claimLimit s)

theorem safe {c : Color} {t : Table} {s : GameState} (ok : t.holds c s.position = true) :
    ForcesAtLeastDraw c.opponent (t.defense c s) s := by
  simp only [holds, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  exact Bounds.defend_safe
    (upper_ok_with (materialBound_ok noKeys c) (materialBound_respects c) ok.2)
    (fun _ h => by contradiction) (by rw [ok.1.1]; exact Nat.zero_le _) ok.1.2

/-- Neither table may rely on the moves selected by the other. -/
def materialDraw (s : GameState) (againstWhite againstBlack : Table)
    (w : againstWhite.holds .white s.position = true)
    (b : againstBlack.holds .black s.position = true) : SolutionFrom s :=
  .draw (againstBlack.defense .black s) (safe b)
    (againstWhite.defense .white s) (safe w)

end SolveChess.Bounds.Table
