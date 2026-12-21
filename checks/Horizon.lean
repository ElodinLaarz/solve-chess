import SolveChess.Horizon.Result
import SolveChess.Horizon.Extend

/-! Replay the critical defensive turns and test the cut checker. -/

namespace HorizonChecks

open SolveChess Horizon Square

def whiteThreat := (whiteMate.take 5).foldl stepState initialState
def blackThreat := (blackMate.take 6).foldl stepState initialState

set_option Elab.async false

-- Continuing the knight policy lets the fourth attacking move mate.
-- The proposed replacements only promise to survive one more attack.
example : test .white shuttle 2 whiteThreat.position = false := by decide +kernel
example : test .black shuttle 2 blackThreat.position = false := by decide +kernel

def pushBlack : Position → Move := fun _ => ⟨d7, d6, none⟩
def pushWhite : Position → Move := fun _ => ⟨d2, d3, none⟩

theorem blockWhite : Holds .white pushBlack 2 whiteThreat.position :=
  sound (by decide +kernel)

theorem blockBlack : Holds .black pushWhite 2 blackThreat.position :=
  sound (by decide +kernel)

-- The extension checker must reject a position with only losing replies.
def forced := ([⟨e2, e4, none⟩, ⟨f7, f6, none⟩, ⟨d2, d4, none⟩, ⟨h7, h6, none⟩,
  ⟨d1, h5, none⟩] : List Move).foldl stepState initialState

def ask (s : GameState) : Bounds.Table :=
  Bounds.Table.ofList [⟨s.position, s.halfMoveClock⟩]

example : extended .white (ask forced) = false := by decide +kernel
example : extended .black (ask whiteThreat) = false := by decide +kernel

-- Run the full extension theorem on one frontier, including its clock.
example {f : Strategy .black} : ¬ ForcesBy .black f blackThreat 3 :=
  excludes_extended (c := .black) (s := blackThreat) (d := shuttle) (n := 0)
    (requests := ask blackThreat) (sound (by decide +kernel)) (by decide +kernel)
    (by decide +kernel) (by decide)

#guard repair? .white whiteThreat.position == some (pushBlack whiteThreat.position)
#guard repair? .black blackThreat.position == some (pushWhite blackThreat.position)
#guard !lists .white shuttle (ask forced) 0 whiteThreat
#guard lists .white shuttle (ask whiteThreat) 0 whiteThreat

-- The short defense changes at the history length for the cut,
-- even though the halfmove clock resets on the new move.
def black := splice initialState 5 .white shuttle (policy .white pushBlack)
def white := splice initialState 6 .black shuttle (policy .black pushWhite)

#guard black whiteThreat == .move ⟨d7, d6, none⟩
#guard white blackThreat == .move ⟨d2, d3, none⟩
#guard white initialState == .move ⟨g1, f3, none⟩
#guard black (stepState initialState ⟨e2, e4, none⟩) == .move ⟨g8, f6, none⟩

end HorizonChecks

/-- info: 'SolveChess.Horizon.excludes_extended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.excludes_extended

/-- info: 'SolveChess.Horizon.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.close

/-- info: 'SolveChess.Horizon.repair?' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.repair?
