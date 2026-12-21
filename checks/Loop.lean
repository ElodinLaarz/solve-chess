import LoopData

/-! # Four defenses from the fixed opening, in both move orders -/

namespace SolveChess.Loop

open Bounds Replay Reflect.Split OpeningCertificate Horizon

set_option maxRecDepth 36000
set_option maxHeartbeats 100000000
set_option Elab.async false

def parts := Case0.parts ++ Case1.parts ++ Case2.parts ++ Case3.parts

theorem tested : ∀ a ∈ parts, Part.check .white a = true := by
  intro a h
  simp only [parts, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact Case0.checked a h
  · exact Case1.checked a h
  · exact Case2.checked a h
  · exact Case3.checked a h

theorem joined : Part.links parts = true := by decide +kernel

-- A locally checked half still needs a provider at the right clock.
example : Part.links [Case3.replies] = false := by decide +kernel
example : Part.links [Case3.attacks] = false := by decide +kernel

private def late : Part := {Case3.attacks with rows :=
  match Case3.attacks.rows with
  | .leaf => .leaf
  | .node l k _ r => .node l k 1 r}

example : Part.links [Case3.replies, late] = false := by decide +kernel
example : Part.check .white {Case3.replies with needs := .leaf} = false := by decide +kernel

def sites := [root0, root1, root2, root3]

theorem coverage : ∀ x ∈ sites, Part.Site.check parts x = true := by
  intro x mem
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  all_goals as_aux_lemma => decide +kernel

def asBlack := Part.black parts
def asWhite := Part.white parts

theorem defended {x : Part.Site} (mem : x ∈ sites) :
    ReachableState (endOf x.direct) ∧ ReachableState (endOf x.other) ∧
    (ForcesAtLeastDraw .black asBlack (endOf x.direct) ∧
     ForcesAtLeastDraw .white asWhite (endOf x.other)) ∧
    ∀ n history,
      ForcesAtLeastDraw .black asBlack ⟨(endOf x.direct).position,n,history⟩ ∧
      ForcesAtLeastDraw .white asWhite ⟨(endOf x.other).position,n,history⟩ := by
  have good := coverage x mem
  obtain ⟨_, ra, rb, every⟩ := Part.both tested joined good
  exact ⟨ra, rb, Part.opening tested joined good, every⟩

/-- info: 'SolveChess.Loop.asBlack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asBlack

/-- info: 'SolveChess.Loop.asWhite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms asWhite

/-- info: 'SolveChess.Replay.Part.assemble' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Part.assemble

/-- info: 'SolveChess.Replay.Part.closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Part.closed

/-- info: 'SolveChess.Replay.Part.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Part.draw

/-- info: 'SolveChess.Loop.defended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms defended

open Square in
private def checkingLine : List Move :=
  let first : List Move := [⟨g5,c1,none⟩, ⟨a4,d1,none⟩, ⟨c5,b4,none⟩, ⟨b1,c3,none⟩,
    ⟨b4,c3,none⟩, ⟨b2,c3,none⟩, ⟨c1,c3,none⟩, ⟨d1,d2,none⟩, ⟨c3,a1,none⟩]
  let back : List Move := [⟨d2,d1,none⟩, ⟨a1,c3,none⟩, ⟨d1,d2,none⟩, ⟨c3,a1,none⟩]
  first ++ (List.replicate 4 back).flatten

-- Run the actual players on a line where neither opponent claims the draw.
private def play {c : Color} (player : Strategy c) (start : GameState) (ms : List Move) : Bool := Id.run do
  let mut s := start
  for m in ms do
    if repetitionCount s ≥ 5 || !okMove s.position m then return false
    if s.position.sideToMove == c && player s != .move m then return false
    s := stepState s m
  return repetitionCount s == 5 && s.halfMoveClock == 16

#guard play asBlack (Reflect.Split.endOf root3.direct) checkingLine
#guard play asWhite (Reflect.Split.endOf root3.other) (checkingLine.map Reflect.move)

end SolveChess.Loop
