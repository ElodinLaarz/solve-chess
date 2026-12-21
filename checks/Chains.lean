import SolveChess.Reflect.Rejoin
import SolveChess.Perpetual.Search

/-! A checking reply returns to an earlier turn or forces mate. -/

namespace SolveChess.Reflect.Split.Develop.Chains

open Square Bounds Horizon OpeningCertificate

set_option maxHeartbeats 150000000
set_option maxRecDepth 36000
set_option Elab.async false

def first : Move := ⟨c2,c4,none⟩
def opening : List Move :=
  [⟨c4,c5,none⟩, ⟨f8,c5,none⟩, ⟨g1,f3,none⟩, ⟨c5,f2,none⟩,
   ⟨e1,f2,none⟩, ⟨d8,f6,none⟩, ⟨a2,a3,none⟩, ⟨b8,c6,none⟩]

def start : GameState := endOf (directLine 4 first opening)
def walk : Move := ⟨f2,g3,none⟩
def root := stepState start walk
def check := stepState root ⟨f6,f4,none⟩
def back := stepState check ⟨g3,f2,none⟩
def again := stepState back ⟨f4,f6,none⟩
def side := stepState check ⟨g3,h3,none⟩
def pawn := stepState side ⟨d7,d5,none⟩
def block := stepState pawn ⟨g2,g4,none⟩
def finish := stepState block ⟨f4,g4,none⟩

def entry (s : GameState) : Entry := ⟨s.position, s.halfMoveClock⟩

def rows := Table.ofList ([root,check,back,again,side,pawn,block,finish].map entry)
def requests := Table.ofList (((fastLegalMoves start.position).filter (· != walk)).map
    fun a => entry (stepState start a))
def blank : OpeningReplay.Defense :=
  ⟨fun _ => 150, fun _ _ _ => rfl, fun _ => .inl (Nat.le_refl _)⟩

theorem arrival :
    Reuse.pair (entry root) first (opening ++ [walk]) = true ∧
    sameKey (positionKey start.position) (positionKey again.position) = true ∧
    start.halfMoveClock = 1 ∧ again.halfMoveClock = 5 ∧
    repetitionCount again = 2 ∧ requests.entries.size = 21 ∧
    Replay.mateB .black finish.position = true := by
  rw [Perpetual.copies_eq]
  decide +kernel

/-- Returning repeats a position but does not itself finish the game.
    The earlier clock on every other attack suffices at the later one. -/
def reduce : Responses.Reduction (Table.ofList [entry root]) requests :=
  Sixth.reduce (prior := blank) (rows := rows) (by decide +kernel) (by decide +kernel)

/-- info: 'SolveChess.Reflect.Split.Develop.Chains.reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reduce

end SolveChess.Reflect.Split.Develop.Chains
