import SolveChess.Forward
import SolveChess.Minor

/-! # Continuing a forward proof from previously checked defenses

A pair of upper bounds can serve as a stopping test for the search.
Each new table is checked against its own side's bound. The combined
bounds supply moves on both sides of the cut, even on later visits.
-/

namespace SolveChess.Forward

open Bounds Frozen

structure Defenses where
  bound : Color → Upper
  respects : ∀ c, Respects (bound c)
  valid : ∀ c p, UpperOK noKeys c (bound c) p

namespace Defenses

def material : Defenses :=
  ⟨materialBound, materialBound_respects, materialBound_ok noKeys⟩

def accepts (base : Defenses) (w b : Table) : Bool :=
  w.checkUpperWith noKeys .white (base.bound .white) &&
  b.checkUpperWith noKeys .black (base.bound .black)

def extendBound (base : Color → Upper) (w b : Table) : Color → Upper
  | .white => w.upperWith (base .white)
  | .black => b.upperWith (base .black)

/-- Each table may refer both to itself and to previously proved bounds.
    There is no obligation to duplicate earlier entries in the new proof. -/
def extend (base : Defenses) (w b : Table) (h : base.accepts w b = true) : Defenses where
  bound := extendBound base.bound w b
  respects := by
    intro c
    cases c <;> exact Table.upperWith_respects (base.respects _)
  valid := by
    obtain ⟨hw, hb⟩ := (Bool.and_eq_true _ _).mp h
    intro c
    cases c
    · exact Table.upper_ok_with (base.valid _) (base.respects _) hw
    · exact Table.upper_ok_with (base.valid _) (base.respects _) hb

def covers (base : Defenses) (s : GameState) : Bool :=
  decide (base.bound .white s.position ≤ s.halfMoveClock) &&
  decide (base.bound .black s.position ≤ s.halfMoveClock) &&
  decide (¬ IsCheckmate s.position)

def solveAt (base : Defenses) (s : GameState) (h : base.covers s = true) : SolutionFrom s := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Bounds.draw (base.valid .white) (base.valid .black)
    h.1.1 h.1.2 (fun mate => h.2 mate.1) (fun mate => h.2 mate.1)

theorem draw (base : Defenses) (s : GameState) (h : base.covers s = true) :
    HasValue s .draw := (base.solveAt s h).hasValue

def attempt (base : Defenses) (s : GameState) (depth budget : Nat) : Option Defenses := do
  let rows := fun c => (searchWith c (base.bound c) s depth budget).rows
  let w := table s.position (← rows .white)
  let b := table s.position (← rows .black)
  if ok : base.accepts w b then return base.extend w b ok
  none

def solve? (base : Defenses) (s : GameState) (depth budget : Nat) :
    Option (SolutionFrom s) := do
  let next ← base.attempt s depth budget
  if ok : next.covers s then return next.solveAt s ok
  none

end Defenses
end SolveChess.Forward
