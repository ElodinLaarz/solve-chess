import SolveChess.Contact.Deflect
import SolveChess.Contact.Limit

/-! Regressions for replacing losing exits and for the limits of this approach. -/

namespace TacticalChecks

open SolveChess Contact Contact.Counter Square

def original (c : Color) := play c (counter c) (fun _ => .claimDrawNow)
def revised (c : Color) := play c (parry c (counter c)) (fun _ => .claimDrawNow)

#guard original .black (reached blackPath) == .move whiteError
#guard original .white (reached whitePath) == .move blackError
#guard revised .black (reached blackPath) == .move whiteSave
#guard revised .white (reached whitePath) == .move blackSave
#guard mateNext .black (applyMove (reached blackPath).position whiteError)
#guard mateNext .white (applyMove (reached whitePath).position blackError)
#guard !mateNext .black (applyMove (reached blackPath).position whiteSave)
#guard !mateNext .white (applyMove (reached whitePath).position blackSave)

-- The two quiet pawn moves avoid immediate mate but leave the opening rule.
#guard (fastLegalMoves whiteCorner.position).length == 25
#guard [f3, f4].all fun dst =>
  let p := applyMove whiteCorner.position ⟨f2, dst, none⟩
  !mateNext .black p && !active .black p
#guard revised .black whiteCorner == .move ⟨f7, e5, none⟩
#guard original .white decision == .move ⟨f2, d2, none⟩
#guard revised .white decision == .move detour
#guard count target.position.board == 24
#guard count blackCorner.position.board == 23
#guard !mateNext .white target.position
#guard pair .white target.history.length removal strike target == .move removal
#guard (fastLegalMoves blackCorner.position).all fun d =>
  pair .white target.history.length removal strike (stepState blackCorner d) == .move strike
#guard !finishes .white blackCorner.position ⟨g6, h7, none⟩
#guard solution.outcome == .whiteWins

example : HasValue target .whiteWins := Counter.value

example (tail : Strategy .white) :
    ¬ ForcesAtLeastDraw .white (play .black (parry .black (counter .black)) tail) initialState :=
  white_limit (.step .base (mateNext_sound _)) tail

example (tail : Strategy .black) :
    ¬ ForcesAtLeastDraw .black (play .white (parry .white (counter .white)) tail) initialState :=
  black_limit (.step .base (mateNext_sound _)) tail

end TacticalChecks

/-- info: 'SolveChess.Contact.parry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.parry

/-- info: 'SolveChess.Contact.restrict_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.restrict_search

/-- info: 'SolveChess.Contact.known_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.known_sound

/-- info: 'SolveChess.Contact.forced_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.forced_error

/-- info: 'SolveChess.Contact.Counter.black_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.black_loses

/-- info: 'SolveChess.Contact.Counter.white_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.white_loses

/-- info: 'SolveChess.Contact.Counter.white_parried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.white_parried

/-- info: 'SolveChess.Contact.Counter.black_parried' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.black_parried

/-- info: 'SolveChess.Contact.Counter.black_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.black_limit

/-- info: 'SolveChess.Contact.Counter.white_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.white_limit

/-- info: 'SolveChess.Contact.Counter.solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.solution

/-- info: 'SolveChess.Contact.Counter.target_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.target_reachable

/-- info: 'SolveChess.Contact.Counter.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.value

/-- info: 'SolveChess.Contact.capture_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.capture_pair

/-- info: 'SolveChess.Contact.Revision.forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Revision.forced
