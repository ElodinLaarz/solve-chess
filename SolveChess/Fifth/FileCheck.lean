import SolveChess.Fifth.Diagonal

/-! # A file check can lead to the same forced mate -/

namespace SolveChess.Fifth.FileCheck

open Square Horizon OpeningCertificate

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

def line (c : Color) : List Move :=
  (Diagonal.line c).dropLast ++ [if c = .white then ⟨d1, f3, none⟩ else ⟨d8, f6, none⟩]

def decision (c : Color) := (line c).foldl stepState initialState
def walk (c : Color) := stepState (decision c) (Diagonal.walk c)
def back (c : Color) : Move := ⟨(Diagonal.walk c).fromSq, home c, none⟩
def returned (c : Color) := stepState (decision c) (back c)
def checkMove (c : Color) : Move := if c = .white then ⟨f3, f5, none⟩ else ⟨f6, f4, none⟩

def punish (c : Color) : Strategy c :=
  Contact.pair c (walk c).history.length (checkMove c) (Diagonal.strike c)

theorem walk_wins (c : Color) : ForcesBy c (punish c) (walk c) 3 := by
  have ok : Horizon.sequence c (walk c) [checkMove c, Diagonal.retreat c, Diagonal.strike c] =
      true := by cases c <;> decide +kernel
  refine (forced_sequence ok ?_).1
  refine ⟨fun _ => by simp [punish, Contact.pair], ?_, fun _ => ?_, trivial⟩
  · cases c <;> intro wrong <;> cases wrong
  · simp [punish, Contact.pair, stepState]
    intro bad
    omega

def solution (c : Color) : SolutionFrom (walk c) := Diagonal.solution (walk_wins c).1

theorem path (c : Color) : LegalLine initialState (line c ++ [Diagonal.walk c]) := by
  apply legal_to_live
  · cases c <;> decide +kernel
  · cases c <;> decide +kernel
  · apply live_of_path (ms := [checkMove c, Diagonal.retreat c, Diagonal.strike c])
    cases c <;> decide +kernel

theorem picked (c : Color) : chooseFourth c (decision c).position = back c := by
  cases c <;> decide +kernel

def fifth (c : Color) (p : Position) : Move :=
  let (u, v, w) := if c = .white then (f8, f7, h5) else (f1, f2, h4)
  let queen := some (⟨c, .queen⟩ : Piece)
  if p.board u == queen then ⟨home c, u, none⟩
  else if p.board v == queen then ⟨home c, v, none⟩
  else if p.board w == queen then Diagonal.block c
  else Shelter.flank c

theorem safe (c : Color) : Holds c (fifth c) 3 (returned c).position := by
  apply Horizon.sound
  rw [Horizon.test, if_pos (by cases c <;> rfl), if_neg (by decide)]
  cases c
  all_goals
    iterate 11
      apply Fifth.next 3
      · as_aux_lemma => decide +kernel
    decide +kernel

end SolveChess.Fifth.FileCheck
