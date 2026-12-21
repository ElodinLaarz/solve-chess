import SolveChess.Fifth.FileCheck
import SolveChess.Horizon.Extra

/-! Check the soundness proof and execute the full finite test.
    The separate kernel replay lives in SolveChess.Fifth.Result. -/

/-- info: 'SolveChess.Fifth.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.excludes

/-- info: 'SolveChess.Fifth.survives_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.survives_sound

/-- info: 'SolveChess.Fifth.check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.check

/-- info: 'SolveChess.Shelter.window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Shelter.window

/-- info: 'SolveChess.Shelter.unthreatened' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Shelter.unthreatened

/-- info: 'SolveChess.Shelter.must_break' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Shelter.must_break

/-- info: 'SolveChess.Fifth.after_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.after_sound

/-- info: 'SolveChess.Fifth.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.play

/-- info: 'SolveChess.Fifth.guards' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.guards

/-- info: 'SolveChess.Fifth.continueWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.continueWith

/-- info: 'SolveChess.Horizon.Guards.after' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.Guards.after

/-- info: 'SolveChess.Horizon.Guards.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.Guards.finish

/-- info: 'SolveChess.Fifth.chooseThird' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.chooseThird

/-- info: 'SolveChess.Fifth.chooseFourth' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.chooseFourth

/-- info: 'SolveChess.Horizon.forced_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.forced_sequence

/-- info: 'SolveChess.Fifth.Diagonal.walk_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.Diagonal.walk_wins

/-- info: 'SolveChess.Fifth.Diagonal.step_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.Diagonal.step_wins

/-- info: 'SolveChess.Fifth.Diagonal.walkSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.Diagonal.walkSolution

/-- info: 'SolveChess.Fifth.Diagonal.stepSolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.Diagonal.stepSolution

/-- info: 'SolveChess.Fifth.Diagonal.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.Diagonal.reachable

/-- info: 'SolveChess.Fifth.Diagonal.must_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.Diagonal.must_block

/-- info: 'SolveChess.Fifth.Diagonal.delay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.Diagonal.delay

/-- info: 'SolveChess.Fifth.Diagonal.picked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.Diagonal.picked

/-- info: 'SolveChess.Horizon.restart_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.restart_safe

/-- info: 'SolveChess.Horizon.extend_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.extend_iff

/-- info: 'SolveChess.Fifth.can_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.can_extend

/-- info: 'SolveChess.Fifth.restart_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.restart_from

/-- info: 'SolveChess.Fifth.FileCheck.walk_wins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.FileCheck.walk_wins

/-- info: 'SolveChess.Fifth.FileCheck.path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.FileCheck.path

/-- info: 'SolveChess.Fifth.FileCheck.picked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.FileCheck.picked

/-- info: 'SolveChess.Fifth.FileCheck.safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.FileCheck.safe

/-- info: 'SolveChess.Horizon.Guards.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Horizon.Guards.two

namespace FifthChecks

open SolveChess Horizon Square

def first : GameState :=
  ([⟨e2, e4, none⟩, ⟨g8, f6, none⟩, ⟨g1, f3, none⟩, ⟨f6, g8, none⟩,
   ⟨b1, c3, none⟩] : List Move).foldl stepState initialState

def fork : GameState :=
  ([⟨e2, e4, none⟩, ⟨g8, f6, none⟩, ⟨f1, c4, none⟩, ⟨f6, g8, none⟩,
   ⟨d1, h5, none⟩] : List Move).foldl stepState initialState

def defend := Fifth.play .white 4 initialState (policy .white fun _ => ⟨e8, f7, none⟩)
def attack := stepState (stepState fork ⟨g8, h6, none⟩) ⟨h5, f7, none⟩
def lastCheck := stepState (stepState attack ⟨h6, f7, none⟩) ⟨c4, f7, none⟩

#guard defend first == .move ⟨b8, c6, none⟩
#guard defend fork == .move ⟨g8, h6, none⟩
#guard defend attack == .move ⟨h6, f7, none⟩
#guard defend lastCheck == .move ⟨e8, f7, none⟩
#guard Shelter.clear .white (applyMove first.position (Fifth.middle .white)).board
#guard !Shelter.clear .white (applyMove fork.position (Fifth.middle .white)).board
#guard !Fifth.afterThree .white fork.position (Fifth.middle .white)
#guard Fifth.afterThree .white fork.position (Shelter.flank .white)

example : IsLegalMove lastCheck.position ⟨e8, f7, none⟩ := by decide +kernel

def follows (c : Color) (f : Strategy c) : GameState → List Move → Bool
  | _, [] => true
  | s, m :: ms => (s.position.sideToMove != c || f s == .move m) &&
      follows c f (stepState s m) ms

def reachesBlock (c : Color) (n : Nat) : Bool :=
  let moves := Fifth.Diagonal.line c ++ [Fifth.Diagonal.block c]
  let g := Fifth.play c n initialState (policy c (Fifth.Diagonal.fifth c))
  follows c.opponent g initialState moves

#guard reachesBlock .white 4
#guard reachesBlock .black 5

def reachesHome (c : Color) (n : Nat) : Bool :=
  let moves := Fifth.FileCheck.line c ++ [Fifth.FileCheck.back c]
  let g := Fifth.play c n initialState (policy c (Fifth.FileCheck.fifth c))
  follows c.opponent g initialState moves

#guard reachesHome .white 4
#guard reachesHome .black 5

def repairable (c : Color) (p : Position) : Bool :=
  (fastLegalMoves p).all fun a => (repair? c (applyMove p a)).isSome

#guard [Color.white, .black].all fun c =>
  let block := Fifth.Diagonal.after c (Fifth.Diagonal.block c)
  let walk := Fifth.Diagonal.after c (Fifth.Diagonal.walk c)
  repairable c block.position && !repairable c walk.position &&
    repairable c (Fifth.FileCheck.returned c).position &&
    !repairable c (Fifth.FileCheck.walk c).position

end FifthChecks

open SolveChess in
#eval show IO Unit from do
  unless Fifth.check .white 4 initialPosition do
    throw (IO.userError "Failed against White")
  unless Fifth.check .black 5 initialPosition do
    throw (IO.userError "Failed against Black")

-- Audit the executable definitions separately from their proofs.

/-- info: 'SolveChess.Fifth.Diagonal.punish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.Diagonal.punish

/-- info: 'SolveChess.Fifth.FileCheck.punish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Fifth.FileCheck.punish
