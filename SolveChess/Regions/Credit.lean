import SolveChess.Regions.Input
import SolveChess.BoundRules

/-! # What a scored defense must prove

A method earns credit for a target by supplying an upper bound against
Black that passes the local test everywhere, respects position keys and
is met at the target's clock. The conclusion names an executable strategy
for White from the exact history of the target. -/

namespace SolveChess.Regions

open Bounds Frozen Replay

/-- White's strategy from a bound against Black. It never searches. -/
def whitePlay (hi : Upper) (s : GameState) : Strategy .white :=
  defend noKeys .black hi (claimLimit s)

/-- The start needs its own test. A closed table that omits the target
    satisfies every local condition and proves nothing about it. -/
def startOK (hi : Upper) (p : Position) (clock : Nat) : Bool :=
  decide (hi p ≤ clock) && !mateB .black p

theorem white_holds {hi : Upper} (ok : ∀ p, UpperOK noKeys .black hi p) {s : GameState}
    (start : startOK hi s.position s.halfMoveClock = true) :
    ForcesAtLeastDraw .white (whitePlay hi s) s := by
  simp only [startOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at start
  exact defend_safe ok (fun _ h => by simp [noKeys] at h) start.1
    (fun mate => by simp [mateB_iff.mpr mate] at start)

/-- The bound of an explicit certificate, beside the lone-king rule. -/
def explicit (t : Tree) : Upper := t.upper (loneKing .black)

def explicitEntry (t : Tree) : Nat → Nat → Bool := Tree.upperEntry .black (loneKing .black) t

theorem explicit_ok {t : Tree} (h : t.all (explicitEntry t) = true) (p : Position) :
    UpperOK noKeys .black (explicit t) p :=
  Tree.upper_ok (loneKing_ok _ .black) (loneKing_respects .black) h p

/-- info: 'SolveChess.Regions.whitePlay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms whitePlay

/-- info: 'SolveChess.Regions.explicit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms explicit

end SolveChess.Regions
