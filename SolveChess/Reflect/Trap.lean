import SolveChess.Reflect.Match
import SolveChess.Contact.MateTwo
import SolveChess.Horizon.Sequence

/-! # Chasing material with the d-pawn can lose in both move orders -/

namespace SolveChess.Reflect.Split.Trap

open Horizon OpeningCertificate Square

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def orient (c : Color) (m : Move) := if c = .white then m else move m

def line (c : Color) : List Move :=
  (if c = .white then before 3 ⟨e2, e4, none⟩ else after 3 ⟨e2, e4, none⟩) ++
    [⟨d1, h5, none⟩, ⟨d5, e4, none⟩, ⟨g1, f3, none⟩,
   ⟨e4, f3, none⟩, ⟨f1, c4, none⟩, ⟨f3, g2, none⟩].map (orient c)

def target (c : Color) := endOf (line c)
def checkMove (c : Color) := orient c ⟨c4, f7, none⟩
def flight (c : Color) := orient c ⟨e8, d7, none⟩
def strike (c : Color) := orient c ⟨h5, d5, none⟩

def punish (c : Color) : Strategy c :=
  Contact.pair c (target c).history.length (checkMove c) (strike c)

theorem forced (c : Color) :
    ForcesBy c (punish c) (target c) 3 ∧ ¬ IsDeadPosition (target c).position := by
  have ok : Horizon.sequence c (target c) [checkMove c, flight c, strike c] = true := by
    cases c <;> decide +kernel
  refine forced_sequence ok ⟨fun _ => by simp [punish, Contact.pair], ?_, fun _ => ?_, trivial⟩
  · cases c <;> intro bad <;> cases bad
  · simp [punish, Contact.pair, stepState]
    intro bad
    omega

theorem path (c : Color) : LegalLine initialState (line c) :=
  legal_to_live (by cases c <;> decide +kernel) (by cases c <;> decide +kernel) (forced c).2

theorem reachable (c : Color) : ReachableState (target c) := .replay .initial (path c)

theorem must_deviate {c : Color} {g : Strategy c.opponent}
    (safe : ForcesAtLeastDraw c.opponent g initialState) :
    ¬ Permits c.opponent g initialState (line c) := by
  intro allows
  exact cannot_win (c := c) (restrict safe (path c) allows)
    (Frozen.test_iff.mpr ⟨_, (forced c).1.1⟩)

end SolveChess.Reflect.Split.Trap
