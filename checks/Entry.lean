import SolveChess.Entry.Rook
import SolveChess.Entry.Center
import SolveChess.Entry.Slow
import SolveChess.Entry.Result

/-! Check both routes from the initial state and the point of departure. -/

namespace EntryChecks

open SolveChess Entry Entry.Center OpeningCertificate Square

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem white_arrives : Before .white (center .white) (advance .white whiteStart) := by
  have live : Ongoing whiteStart :=
    .of_legalMove (m := ⟨a8, b8, none⟩) (by decide +kernel)
      (live_of_path (ms := [⟨h3, g5, none⟩, ⟨b8, a8, none⟩, ⟨d1, h5, none⟩,
             ⟨a8, b8, none⟩, ⟨h5, f7, none⟩, ⟨h6, f7, none⟩,
             ⟨c4, f7, none⟩]) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  have line : LegalLine initialState whiteLine :=
    legal_to_live (by decide +kernel) (by decide +kernel) live.not_deadPosition
  have ready : Before .white (center .white) whiteStart :=
    before_line .start line (by decide +kernel)
  have none : ¬ HasCapture whiteStart.position :=
    fun cap => (show available whiteStart.position ≠ true by decide +kernel) (available_iff.mpr cap)
  exact .step ready live (pressure_iff.mp white_press).1
    fun _ => ⟨none, by simp [choose, white_press]⟩

example (hi : Bounds.Upper) (ok : ∀ p, Bounds.UpperOK Bounds.noKeys .white hi p) :
    ¬ Entry.Covered .white Rook.fixed hi := Rook.white_attack.no_cover ok

theorem black_arrives : Before .black (center .black) (advance .black blackStart) := by
  have live : Ongoing blackStart :=
    .of_legalMove (m := ⟨a1, b1, none⟩) (by decide +kernel)
      (live_of_path (ms := [⟨g8, h6, none⟩, ⟨b1, a1, none⟩, ⟨h6, g4, none⟩,
             ⟨a1, b1, none⟩, ⟨d8, h4, none⟩, ⟨b1, a1, none⟩,
             ⟨h4, f2, none⟩, ⟨h3, f2, none⟩, ⟨c5, f2, none⟩]) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
  have line : LegalLine initialState blackLine :=
    legal_to_live (by decide +kernel) (by decide +kernel) live.not_deadPosition
  have ready : Before .black (center .black) blackStart :=
    before_line .start line (by decide +kernel)
  have none : ¬ HasCapture blackStart.position :=
    fun cap => (show available blackStart.position ≠ true by decide +kernel) (available_iff.mpr cap)
  exact .step ready live (pressure_iff.mp black_press).1
    fun _ => ⟨none, by simp [choose, black_press]⟩

example (hi : Bounds.Upper) (ok : ∀ p, Bounds.UpperOK Bounds.noKeys .black hi p) :
    ¬ Entry.Covered .black Rook.fixed hi := Rook.black_attack.no_cover ok

#guard (fastLegalMoves (advance .white whiteStart).position).length == 34
#guard (fastLegalMoves (advance .black blackStart).position).length == 33

-- A quiet suggestion that fails to force a capture falls back to the plan.
#guard !pressure initialPosition ⟨d2, d4, none⟩
#guard choose .black (center .black) initialPosition == ⟨g1, h3, none⟩
#guard play .white (center .white) (fun _ => 1) whiteStart == .move ⟨d7, d5, none⟩
#guard play .black (center .black) (fun _ => 1) blackStart == .move ⟨d2, d4, none⟩

-- A real offer with a single capture. The dummy zero bound tests
-- selection only and has no validity proof.
def lost := stepState Rook.whiteOffer ⟨h6, f7, none⟩
#guard size .white Rook.whiteOffer.position.board == 16
#guard size .black Rook.whiteOffer.position.board == 15
#guard size .white lost.position.board == 15
#guard size .black lost.position.board == 15
#guard play .white Rook.fixed (fun _ => 0) Rook.whiteOffer == .move ⟨h6, f7, none⟩
#guard play .white Rook.fixed (fun _ => 0) lost == Horizon.resume .white (fun _ => 0) lost

-- The same central pawn suggestion fails against a different attack.
example (hi : Bounds.Upper) (ok : ∀ p, Bounds.UpperOK Bounds.noKeys .white hi p) :
    ¬ Entry.Covered .white (center .white) hi := Slow.white_attack.no_cover ok

example (hi : Bounds.Upper) (ok : ∀ p, Bounds.UpperOK Bounds.noKeys .black hi p) :
    ¬ Entry.Covered .black (center .black) hi := Slow.black_attack.no_cover ok

-- Even perfect bounds cannot repair a failure before the first capture.
example (c : Color) (h : Contact.Hint) (base : Forward.Defenses) :
    ¬ Entry.Covered c h (base.bound c) := Entry.no_cover (base.valid c)

example (c : Color) (h : Contact.Hint) (hi : Bounds.Upper) :
    ¬ ForcesAtLeastDraw c.opponent (play c h hi) initialState :=
  fun safe => must_change safe (play_restricted c h hi)

end EntryChecks

/-- info: 'SolveChess.Entry.size' depends on axioms: [propext] -/
#guard_msgs in #print axioms SolveChess.Entry.size

/-- info: 'SolveChess.Entry.count_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.count_other

/-- info: 'SolveChess.Entry.challenge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.challenge

/-- info: 'SolveChess.Entry.opening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.opening

/-- info: 'SolveChess.Entry.choose' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.choose

/-- info: 'SolveChess.Entry.must_lose_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.must_lose_piece

/-- info: 'SolveChess.Entry.Offer.reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.Offer.reduced

/-- info: 'SolveChess.Entry.exclude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.exclude

/-- info: 'SolveChess.Entry.play' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.play

/-- info: 'SolveChess.Entry.defend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.defend

/-- info: 'SolveChess.Entry.Rook.white_attack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.Rook.white_attack

/-- info: 'SolveChess.Entry.Rook.black_attack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.Rook.black_attack

/-- info: 'SolveChess.Entry.Slow.white_attack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.Slow.white_attack

/-- info: 'SolveChess.Entry.Slow.black_attack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.Slow.black_attack

/-- info: 'SolveChess.Entry.Failed.no_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.Failed.no_cover

/-- info: 'SolveChess.Entry.Center.white_press' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.Center.white_press

/-- info: 'SolveChess.Entry.Center.black_press' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.Center.black_press

/-- info: 'SolveChess.Entry.answers_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.answers_sound

/-- info: 'SolveChess.Entry.must_depart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.must_depart

/-- info: 'SolveChess.Entry.denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.denied

/-- info: 'SolveChess.Entry.Delay.white_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.Delay.white_forced

/-- info: 'SolveChess.Entry.Delay.black_forced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.Delay.black_forced

/-- info: 'SolveChess.Entry.must_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.must_change

/-- info: 'SolveChess.Entry.play_restricted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.play_restricted

/-- info: 'SolveChess.Entry.no_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms SolveChess.Entry.no_cover
