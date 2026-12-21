import SolveChess.Duel.Proof
import SolveChess.Horizon.Cuts

/-! # Crossing into a verified endgame by capture -/

namespace FrontierChecks

open SolveChess SolveChess.Bounds SolveChess.Forward SolveChess.Square

-- White's only legal move takes the queen and reaches a position
-- shared by both verified defenses, away from the two-pawn start.
def root : Position :=
  Bands.Band.position ⟨.white, [(d3, ⟨.white, .pawn⟩), (d4, ⟨.black, .pawn⟩),
    (b2, ⟨.black, .queen⟩)], 0⟩ a1 b4

open OpeningCertificate

def moves : List Move := Duel.exchanges.take 28 ++
  [⟨d2, d3, none⟩, ⟨g8, e7, none⟩, ⟨f6, e7, none⟩, ⟨e8, e7, none⟩,
   ⟨e1, d2, none⟩, ⟨a8, a1, none⟩, ⟨d2, c3, none⟩, ⟨e7, d6, none⟩,
   ⟨c3, b2, none⟩, ⟨d6, c5, none⟩, ⟨b2, a1, none⟩, ⟨d7, d5, none⟩,
   ⟨g1, h3, none⟩, ⟨d5, d4, none⟩, ⟨h3, f2, none⟩, ⟨f3, f2, none⟩,
   ⟨a1, b1, none⟩, ⟨c5, b4, none⟩, ⟨b1, a1, none⟩, ⟨f2, b2, none⟩]

def target : GameState := moves.foldl stepState initialState

def possibleMate : List Move :=
  [⟨a1, b2, none⟩, ⟨b4, c5, none⟩, ⟨b2, c2, none⟩, ⟨c5, d6, none⟩,
   ⟨c2, d2, none⟩, ⟨d6, e6, none⟩, ⟨d2, e2, none⟩, ⟨e6, f6, none⟩,
   ⟨e2, f3, none⟩, ⟨f6, g7, none⟩, ⟨f3, e4, none⟩, ⟨g7, h8, none⟩,
   ⟨e4, d4, none⟩, ⟨h8, g8, none⟩, ⟨d4, e5, none⟩, ⟨g8, h8, none⟩,
   ⟨e5, e6, none⟩, ⟨h8, g8, none⟩, ⟨e6, e7, none⟩, ⟨g8, h8, none⟩,
   ⟨d3, d4, none⟩, ⟨h8, g8, none⟩, ⟨d4, d5, none⟩, ⟨g8, h8, none⟩,
   ⟨d5, d6, none⟩, ⟨h8, g8, none⟩, ⟨d6, d7, none⟩, ⟨g8, h8, none⟩,
   ⟨d7, d8, some .queen⟩, ⟨h8, h7, none⟩, ⟨e7, f6, none⟩, ⟨h7, h6, none⟩,
   ⟨d8, h8, none⟩]

set_option Elab.async false
set_option maxRecDepth 4096

theorem reached : target.position = root := by
  apply (Position.mk.injEq target.position.board target.position.sideToMove
    target.position.castling target.position.enPassant root.board root.sideToMove
    root.castling root.enPassant).mpr
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem clock : target.halfMoveClock = 4 := by decide +kernel

theorem line : LegalLine initialState moves := by
  apply legal_to_live (by decide +kernel) (by decide +kernel)
  change ¬ IsDeadPosition target.position
  rw [reached]
  exact live_of_path (ms := possibleMate) (by decide +kernel)

theorem reachable : ReachableState target := .replay .initial line

def take : Move := ⟨a1, b2, none⟩

example : fastLegalMoves root = [take] := by decide +kernel

-- Either side needs one new row. A proof using just material gets
-- stuck one ply later with both pawns still on the board.
def row : Table := table root [⟨[], 0⟩]
def empty : Table := table root []

example : Defenses.material.accepts row row = false := by decide +kernel
example : Duel.defenses.covers target = false := by decide +kernel
example : Duel.defenses.covers (stepState target take) = true := by decide +kernel
example : Duel.defenses.covers initialState = false := by decide +kernel

def extended : Defenses :=
  Duel.defenses.extend row row (by decide +kernel)

def solution : SolutionFrom target :=
  extended.solveAt target (by decide +kernel)

theorem draw : HasValue target .draw := solution.hasValue

example {c : Color} {f : Strategy c} (win : ForcesWin c f initialState) :
    ¬ Permits c f initialState moves := must_deviate line draw win

def play (c : Color) : Strategy c.opponent :=
  defend noKeys c (row.upperWith (Duel.bound c)) (Frozen.claimLimit target)

example : ForcesAtLeastDraw .white (play .black) target ∧
    ForcesAtLeastDraw .black (play .white) target := by
  have covered : extended.covers target = true := by decide +kernel
  simp only [Defenses.covers, Bool.and_eq_true, decide_eq_true_eq] at covered
  exact ⟨defend_safe (extended.valid .black) (fun _ h => by contradiction) covered.1.2
      (fun mate => covered.2 mate.1),
    defend_safe (extended.valid .white) (fun _ h => by contradiction) covered.1.1
      (fun mate => covered.2 mate.1)⟩

-- Replacing either table with the empty one can pass the local
-- checks, but loses the required bound at the new target.
#guard !(Duel.defenses.extend row empty (by decide +kernel)).covers target
#guard !(Duel.defenses.extend empty row (by decide +kernel)).covers target

#guard (Defenses.material.solve? target 1 2).isNone
#guard (Duel.defenses.solve? target 0 2).isNone
#guard (Duel.defenses.solve? target 1 1).isNone
#guard (Duel.defenses.solve? target 1 2).map SolutionFrom.outcome == some .draw
#guard (Duel.defenses.solve? initialState 1 100).isNone

def replies : Bool := Id.run do
  let .draw w _ b _ := solution | return false
  unless w target == .move take do return false
  let t := stepState target take
  let .move m := b t | return false
  return decide (IsLegalMove t.position m) && Duel.bound .white (stepState t m).position == 0

#guard replies

/-- info: 'FrontierChecks.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms play

/-- info: 'FrontierChecks.reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reachable

/-- info: 'FrontierChecks.draw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms draw

/-- info: 'SolveChess.Forward.Defenses.solve?' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Defenses.solve?

-- The same capture can be checked by joining a one-ply policy to
-- the two published defenses without adding a row at the current key.
namespace Cut

open Horizon

def capture : Position → Move := fun _ => take
def child := stepState target take
def request : Table := Table.ofList [⟨child.position, 0⟩]

def player (c : Color) : Strategy c.opponent :=
  splice target 1 c capture (resume c (Duel.bound c))

/-- info: 'FrontierChecks.Cut.player' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms player

theorem black : ForcesAtLeastDraw .black (player .white) target :=
  Horizon.close (c := .white) (s := target) (d := capture) (n := 1) (requests := request)
    Duel.defenses
    (sound (by decide +kernel)) (by decide +kernel) (by decide +kernel)

theorem white : ForcesAtLeastDraw .white (player .black) target :=
  Horizon.close (c := .black) (s := target) (d := capture) (n := 1) (requests := request)
    Duel.defenses
    (sound (by decide +kernel)) (by decide +kernel) (by decide +kernel)

def joined : SolutionFrom target := .draw _ white _ black
example : HasValue target .draw := joined.hasValue

-- A missing record, an incorrect clock and a wrong key must all fail.
def late : Table := Table.ofList [⟨child.position, 1⟩]
#guard !lists .white capture empty 1 target
#guard !lists .white capture late 1 target
#guard !lists .white capture row 1 target
#guard !answers (Defenses.material.bound .black) request

private def played : Bool := Id.run do
  let .draw w _ b _ := joined | return false
  unless w target == .move take do return false
  let .move m := b child | return false
  return decide (IsLegalMove child.position m) && Duel.bound .white (stepState child m).position == 0

#guard played

end Cut

end FrontierChecks

-- Audit the executable definitions separately from their proofs.

/-- info: 'SolveChess.Duel.white' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Duel.white

/-- info: 'SolveChess.Duel.black' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Duel.black
