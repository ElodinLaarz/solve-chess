import SolveChess.Reflect.Script

/-! A shared branch from the first group. Both routes to d4
    allow the same finish after the queen moves. -/

namespace SolveChess.Reflect.Split.Develop.Script.Example

open Square Horizon OpeningCertificate

set_option maxHeartbeats 100000000
set_option maxRecDepth 36000
set_option Elab.async false

def plan : Plan :=
  .play ⟨b8,c6,none⟩ [(⟨d4,d5,none⟩, .play ⟨c8,e6,none⟩ [])]

def first : Move := ⟨e2,e3,none⟩

def walk (viaC4 : Bool) : List Move :=
  [⟨e1,e2,none⟩, ⟨f8,b4,none⟩, if viaC4 then ⟨c2,c3,none⟩ else ⟨a2,a3,none⟩,
   ⟨b4,f8,none⟩, ⟨e2,d3,none⟩, ⟨e5,e4,none⟩, ⟨d3,if viaC4 then c4 else d4,none⟩,
   ⟨d8,h4,none⟩, if viaC4 then ⟨c4,d4,none⟩ else ⟨c2,c3,none⟩,
   ⟨d7,d5,none⟩, ⟨d1,e1,none⟩]

def test (c : Color) (p : Plan) (ms : List Move) : Bool :=
  Queen.legalFast initialState ms && once (endOf ms) &&
    (endOf ms).position.sideToMove == c && check c 2 (endOf ms) p

private theorem played {c : Color} {p : Plan} {ms : List Move} (ok : test c p ms = true) :
    ReachableState (endOf ms) ∧
    ForcesBy c (player c p (endOf ms).history.length) (endOf ms) 3 := by
  simp only [test, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨path,fresh⟩,turn⟩,pass⟩ := ok
  obtain ⟨live,win⟩ := sound pass turn
  exact ⟨.replay .initial (legal_to_live (Queen.fast_prefix path) fresh live.not_deadPosition), win⟩

def Wins (c : Color) (p : Plan) (ms : List Move) :=
  ReachableState (endOf ms) ∧
    ForcesBy c (player c p (endOf ms).history.length) (endOf ms) 3

theorem two (viaC4 : Bool) :
    Wins .black plan (directLine 4 first (walk viaC4)) ∧
    Wins .white (mirror 2 plan) (splitLine 4 first (walk viaC4)) := by
  cases viaC4 <;> constructor <;> apply played <;> decide +kernel

/-- info: 'SolveChess.Reflect.Split.Develop.Script.Example.two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms two
/-- info: 'SolveChess.Reflect.Split.Develop.Script.together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms together

end SolveChess.Reflect.Split.Develop.Script.Example
