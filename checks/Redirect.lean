import SolveChess.Reflect.Script

/-! One queen maneuver after six different pawn moves and their reflections.
    It starts with a non-resetting check. -/

namespace SolveChess.Reflect.Split.Develop.Script.Redirect

open Square Horizon OpeningCertificate

set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option Elab.async false

def plan : Plan :=
  .play ⟨d8,h4,none⟩ [(⟨g2,g3,none⟩, .play ⟨h4,g3,none⟩ [])]

inductive Route where
  | knight | bishop | queen

def first : Route → Move
  | .bishop => ⟨a2,a3,none⟩
  | _ => ⟨a2,a4,none⟩

def route : Route → List Move
  | .knight =>
    [⟨a1,a3,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨b4,f8,none⟩,
     ⟨b2,b4,none⟩, ⟨b8,c6,none⟩, ⟨h2,h3,none⟩, ⟨c6,b8,none⟩]
  | .bishop =>
    [⟨a1,a2,none⟩, ⟨b8,c6,none⟩, ⟨c2,c4,none⟩, ⟨d8,h4,none⟩,
     ⟨h2,h3,none⟩, ⟨h4,d8,none⟩, ⟨a3,a4,none⟩, ⟨f8,b4,none⟩]
  | .queen =>
    [⟨a1,a2,none⟩, ⟨f8,b4,none⟩, ⟨c2,c3,none⟩, ⟨b4,f8,none⟩,
     ⟨h2,h3,none⟩, ⟨d8,g5,none⟩, ⟨c3,c4,none⟩, ⟨g5,d8,none⟩]

def path (r : Route) (double : Bool) :=
  route r ++ [⟨f2,if double then f4 else f3,none⟩]

def test (c : Color) (p : Plan) (ms : List Move) : Bool :=
  let s := endOf ms
  Queen.legalFast initialState ms && once s && s.position.sideToMove == c &&
    s.halfMoveClock == 0 && !resetsHalfMoveClock s.position p.choice && check c 2 s p

def Wins (c : Color) (p : Plan) (ms : List Move) : Prop :=
  let s := endOf ms
  ReachableState s ∧ s.halfMoveClock = 0 ∧ resetsHalfMoveClock s.position p.choice = false ∧
    ∀ t, ReachableState t → t.halfMoveClock = 0 → positionKey s.position = positionKey t.position →
      Ongoing t ∧ ForcesBy c (player c p t.history.length) t 3

private theorem played {c : Color} {p : Plan} {ms : List Move} (ok : test c p ms = true) :
    Wins c p ms := by
  simp only [test, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨legal,fresh⟩,side⟩,zero⟩,quiet⟩,pass⟩ := ok
  have live := (sound pass side).1
  have reach : ReachableState (endOf ms) :=
    .replay .initial (legal_to_live (Queen.fast_prefix legal) fresh live.not_deadPosition)
  exact ⟨reach, zero, quiet, fun _ => atZero pass side reach zero⟩

theorem six (r : Route) (double : Bool) :
    Wins .black plan (directLine 4 (first r) (path r double)) ∧
    Wins .white (mirror 2 plan) (splitLine 4 (first r) (path r double)) := by
  cases r <;> cases double <;> constructor <;> apply played <;> decide +kernel

/-- info: 'SolveChess.Reflect.Split.Develop.Script.Redirect.six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms six

end SolveChess.Reflect.Split.Develop.Script.Redirect
