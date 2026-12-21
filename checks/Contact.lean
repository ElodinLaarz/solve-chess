import SolveChess.Contact.Choice
import SolveChess.Contact.Counter

/-! Exercises for the defensive policy, its exit test and its limits. -/

namespace ContactChecks

open SolveChess SolveChess.Contact Square

set_option Elab.async false

-- Pawn moves can reset the clock without switching to the continuation.
def first := stepState initialState ⟨b2, b4, none⟩
def stop : Strategy .black := fun _ => .claimDrawNow
def defense := play .white (counter .white) stop
#guard first.halfMoveClock == 0
#guard defense first == .move ⟨g8, h6, none⟩

-- Controlled clock inputs exercise both kinds of claim.
#guard defense { first with halfMoveClock := 99 } == .claimDrawWithMove ⟨g8, h6, none⟩
#guard defense { first with halfMoveClock := 100 } == .claimDrawNow

-- A legal, quiet departure from the fixed shape.
def develop := stepState (stepState first ⟨g8, h6, none⟩) ⟨b4, b5, none⟩
def knight : Move := ⟨b8, c6, none⟩
#guard !good .white develop.position knight
#guard defense develop == .move knight
#guard active .white (applyMove develop.position knight)

-- The first capture is still covered. After the recapture the policy
-- permanently selects the continuation, even on seeing a familiar key.
def fork := Counter.black.foldl stepState initialState
#guard count fork.position.board == 31
#guard fork.history.all (accepts .white)
#guard count Counter.blackExit.position.board == 30
#guard count Counter.whiteExit.position.board == 30
#guard defense Counter.blackExit == .claimDrawNow
#guard (trim .white Counter.blackExit).history.length == 1
#guard (trim .black Counter.whiteExit).history.length == 1
#guard (trim .white (stepState Counter.blackExit ⟨h6, g8, none⟩)).history.length == 2
def later := { first with history := positionKey first.position :: Counter.blackExit.history }
#guard defense later == .claimDrawNow
#guard (trim .white later).history.length == 2

example : SameGame Counter.blackExit (freshState Counter.blackExit.position) :=
  Counter.black_exit.same

example : SameGame Counter.whiteExit (freshState Counter.whiteExit.position) :=
  Counter.white_exit.same

-- No compliant move, or an unrestricted opponent, invalidates the test.
#guard !test .white (fun _ _ => false) (overload .white) initialState
#guard !test .black (fun _ _ => true) (overload .black) initialState

end ContactChecks

/-- info: 'SolveChess.Contact.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.play

/-- info: 'SolveChess.Contact.must_capture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.must_capture

/-- info: 'SolveChess.Contact.join_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.join_fresh

/-- info: 'SolveChess.Contact.exact_criterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.exact_criterion

/-- info: 'SolveChess.Contact.fromExits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.fromExits

/-- info: 'SolveChess.Contact.finish' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.finish

/-- info: 'SolveChess.Contact.must_depart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.must_depart

/-- info: 'SolveChess.Contact.no_rigid_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.no_rigid_tail

/-- info: 'SolveChess.Contact.losing_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.losing_exit

/-- info: 'SolveChess.Contact.Counter.black_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.black_exit

/-- info: 'SolveChess.Contact.Counter.white_exit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Contact.Counter.white_exit
