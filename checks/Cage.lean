import SolveChess.CagePair
import SolveChess.Perpetual.Search

namespace SolveChess.Cage.Example

open Square Reflect.Split

set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option Elab.async false

def first : Move := ⟨e2,e4,none⟩
def tail : List Move :=
  [⟨d1,h5,none⟩, ⟨f8,c5,none⟩, ⟨f2,f4,none⟩, ⟨g8,e7,none⟩,
   ⟨e1,e2,none⟩, ⟨e7,g6,none⟩, ⟨a2,a3,none⟩, ⟨g6,h4,none⟩,
   ⟨a3,a4,none⟩, ⟨h4,f3,none⟩, ⟨a4,a5,none⟩, ⟨d8,h4,none⟩, ⟨a5,a6,none⟩]
def direct := directLine 4 first tail
def other := splitLine 4 first tail

def checkMove : Move := ⟨h4,f2,none⟩
def lose : Move := ⟨e2,d1,none⟩
def run : Move := ⟨e2,d3,none⟩
def mate : Move := ⟨f2,e1,none⟩

def family := Cage.Queen.plan true

theorem opening :
    ReachableState (endOf direct) ∧ ReachableState (endOf other) ∧
    ForcesAtLeastDraw .black (black family) (endOf direct) ∧
    ForcesAtLeastDraw .white (white family) (endOf other) :=
  defended (path := [checkMove, lose, mate]) Cage.Queen.fork (by decide +kernel)

def checked := endOf (direct ++ [checkMove])
def cycle : List Move := [checkMove, run, ⟨f2,d4,none⟩, ⟨d3,e2,none⟩, ⟨d4,f2,none⟩]
def again := endOf (direct ++ cycle)

-- The return and a subsequent cooperative mate work in each orientation.
example : paired family direct other (cycle ++ [lose, mate]) = true := by decide +kernel

theorem two_escapes :
    let ms := fastLegalMoves checked.position
    ms.length = 2 ∧ lose ∈ ms ∧ run ∈ ms := by decide +kernel

theorem second_visit :
    positionKey checked.position = positionKey again.position ∧
    checked.halfMoveClock = 1 ∧ again.halfMoveClock = 5 ∧
    repetitionCount checked = 1 ∧ repetitionCount again = 2 := by
  rw [← Bounds.sameKey_iff, Perpetual.copies_eq, Perpetual.copies_eq again]
  decide +kernel

-- The second king escape is genuine and must have an answer.
example : ({family with arcs := family.arcs.take 3} : Plan).check = false := by decide +kernel

-- Allowing one extra knight invalidates the entire proposed rule.
def unsafeKnight : Plan :=
  let g := Cage.Queen.plan false
  {g with base := fun s =>
    if s = h3 then some ⟨.white,.knight⟩ :: g.base s else g.base s}

example : unsafeKnight.check = false := by decide +kernel

-- A legal position witnessing the capture that the pattern excludes.
def loose := endOf [first, jump 4, ⟨f2,f3,none⟩, ⟨f8,c5,none⟩, ⟨e1,e2,none⟩,
  ⟨d8,h4,none⟩, ⟨g1,h3,none⟩]

example : (Cage.Queen.plan false).inside loose.position.board = false ∧
    IsLegalMove loose.position checkMove ∧
    IsLegalMove (applyMove loose.position checkMove) ⟨h3,f2,none⟩ := by decide +kernel

-- Permit a real return without allowing a fivefold repetition.
example : early again = true := by decide +kernel
example : early {checked with history := List.replicate 5 (positionKey checked.position)} =
    false := by decide +kernel

/-- info: 'SolveChess.Cage.Example.opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms opening

/-- info: 'SolveChess.Cage.Example.second_visit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms second_visit

/-- info: 'SolveChess.Cage.Queen.single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cage.Queen.single

/-- info: 'SolveChess.Cage.Queen.fork' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cage.Queen.fork

/-- info: 'SolveChess.Cage.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cage.valid

/-- info: 'SolveChess.Cage.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cage.both

/-- info: 'SolveChess.Cage.Plan.cached_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Plan.cached_eq

end SolveChess.Cage.Example
