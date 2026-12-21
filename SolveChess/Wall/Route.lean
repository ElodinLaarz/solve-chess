import SolveChess.Wall.Bound

/-! # A reachable automatic draw with twenty pieces

The moves are cooperative. At the last decision a capture instead
of the pawn push still permits a continuation to checkmate. This
witness rules out an earlier automatic draw by dead position.
-/

namespace SolveChess.Wall

open Square OpeningCertificate

def exchanges : List Move :=
  [⟨c2, c4, none⟩, ⟨c7, c5, none⟩, ⟨e2, e4, none⟩, ⟨e7, e5, none⟩,
   ⟨b1, c3, none⟩, ⟨b8, c6, none⟩, ⟨c3, d5, none⟩, ⟨c6, d4, none⟩,
   ⟨d5, c7, none⟩, ⟨e8, e7, none⟩, ⟨c7, a8, none⟩, ⟨d4, c2, none⟩,
   ⟨e1, e2, none⟩, ⟨c2, a1, none⟩, ⟨f2, f3, none⟩, ⟨f7, f5, none⟩,
   ⟨g1, h3, none⟩, ⟨g8, h6, none⟩, ⟨h3, g5, none⟩, ⟨h6, g4, none⟩,
   ⟨g5, f7, none⟩, ⟨g4, f2, none⟩, ⟨f7, h8, none⟩, ⟨f2, h1, none⟩,
   ⟨h8, f7, none⟩, ⟨h1, f2, none⟩, ⟨f7, d8, none⟩, ⟨e7, d8, none⟩,
   ⟨a8, b6, none⟩, ⟨f2, d1, none⟩, ⟨b6, c8, none⟩, ⟨a1, b3, none⟩,
   ⟨e2, d1, none⟩, ⟨b3, c1, none⟩, ⟨d1, c1, none⟩, ⟨d8, c8, none⟩,
   ⟨b2, b3, none⟩, ⟨h7, h5, none⟩, ⟨d2, d3, none⟩, ⟨a7, a5, none⟩,
   ⟨g2, g4, none⟩, ⟨b7, b5, none⟩, ⟨c1, d2, none⟩, ⟨g7, g5, none⟩,
   ⟨a2, a3, none⟩, ⟨d7, d5, none⟩, ⟨d2, d1, none⟩, ⟨d5, d4, none⟩,
   ⟨h2, h3, none⟩, ⟨f5, f4, none⟩, ⟨d1, e1, none⟩, ⟨h5, h4, none⟩,
   ⟨e1, f2, none⟩, ⟨b5, b4, none⟩]

def before : GameState := exchanges.foldl stepState initialState
def close : Move := ⟨a3, a4, none⟩
def reached : GameState := stepState before close

def capture : Move := ⟨a3, b4, none⟩
def continuation : List Move :=
  [⟨a5, a4, none⟩, ⟨b3, a4, none⟩, ⟨c8, d7, none⟩, ⟨a4, a5, none⟩,
   ⟨d7, e7, none⟩, ⟨b4, b5, none⟩, ⟨e7, f7, none⟩, ⟨a5, a6, none⟩,
   ⟨f7, g7, none⟩, ⟨b5, b6, none⟩, ⟨g7, h7, none⟩, ⟨a6, a7, none⟩,
   ⟨h7, h8, none⟩, ⟨b6, b7, none⟩, ⟨f8, g7, none⟩, ⟨b7, b8, some .queen⟩,
   ⟨h8, h7, none⟩, ⟨a7, a8, some .queen⟩, ⟨g7, h6, none⟩, ⟨b8, g8, none⟩]

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem ongoing : Ongoing before :=
  Ongoing.of_legalMove (m := capture) (by decide +kernel)
    (live_of_path (ms := continuation) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem line : LegalLine initialState exchanges :=
  legal_to_live (by decide +kernel) (by decide +kernel) ongoing.not_deadPosition

theorem reachable : ReachableState reached :=
  .step close (.replay .initial line) ongoing (by decide +kernel)

theorem locked : region.contains reached.position = true := by decide +kernel

theorem automatic : AutomaticOutcome reached .draw := .deadPosition (region.dead locked)

def solution : SolutionFrom reached := solve reached locked
theorem value : HasValue reached .draw := solution.hasValue

/-- info: 'SolveChess.Wall.reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reachable

/-- info: 'SolveChess.Wall.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value

end SolveChess.Wall
