import SolveChess.Fifth.Join
import SolveChess.Horizon.Minimum

/-! # When the defender can return to a previous position -/

namespace SolveChess.Fifth

open Horizon OpeningCertificate Square

/-- The nominal tail is never consulted on a retained prefix. -/
def book (c : Color) : Strategy c.opponent :=
  play c (if c = .white then 4 else 5) initialState (restart c)

def depth (c : Color) := if c = .white then 8 else 9

def filtered (c : Color) := avoid c (book c) (depth c)

namespace Return

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 120000000

def line : Color → List Move
  | .white => [⟨b1, a3, none⟩, ⟨g8, f6, none⟩, ⟨g1, f3, none⟩, ⟨f6, g8, none⟩,
   ⟨a3, b1, none⟩, ⟨b8, c6, none⟩, ⟨f3, g1, none⟩]
  | .black => [⟨a2, a3, none⟩, ⟨b8, a6, none⟩, ⟨g1, f3, none⟩, ⟨a6, b4, none⟩,
   ⟨f3, g1, none⟩, ⟨b4, c6, none⟩, ⟨b1, c3, none⟩, ⟨c6, b8, none⟩]

def back (c : Color) : Move := if c = .white then ⟨c6, b8, none⟩ else ⟨c3, b1, none⟩
def here (c : Color) := (line c).foldl stepState initialState
def after (c : Color) := stepState (here c) (back c)

theorem offers (c : Color) : returnMove (here c) = some (back c) := by
  cases c <;> decide +kernel

theorem once (c : Color) : again (here c) = false := by cases c <;> decide +kernel

theorem takes (c : Color) : filtered c (here c) = .move (back c) := by
  have side : (here c).position.sideToMove = c.opponent := by cases c <;> rfl
  have short : (here c).history.length ≤ depth c + 1 := by cases c <;> decide +kernel
  simp [filtered, avoid, once, side, offers, Nat.not_lt.mpr short]

theorem twice (c : Color) : repetitionCount (after c) = 2 ∧
    ¬ CanClaimDrawAfter (here c) (back c) := by
  have raw := List.find?_some (offers c)
  let x := positionKey (applyMove (here c).position (back c))
  have mem : x ∈ (here c).history := returns_iff.mp raw
  have pos := List.count_pos_iff.mpr mem
  have lt : (here c).history.count x < 2 := by
    apply Nat.lt_of_not_ge
    intro two
    have yes : again (here c) = true := List.any_eq_true.mpr ⟨x, mem, decide_eq_true two⟩
    simp [once] at yes
  have count : repetitionCount (after c) = 2 := by
    change (x :: (here c).history).count x = 2
    rw [List.count_cons_self]
    omega
  have time : (after c).halfMoveClock = 8 := by cases c <;> decide +kernel
  exact ⟨count, show ¬ (repetitionCount (after c) ≥ 3 ∨ (after c).halfMoveClock ≥ 100) by omega⟩

theorem excluded (c : Color) {g : Strategy c.opponent} {i : Nat} :
    ¬ Kept c g i (here c) := by
  intro seen
  have side : (here c).position.sideToMove = c.opponent := by cases c <;> rfl
  have none := seen.no_offer side
  rw [offers] at none
  contradiction

theorem live (c : Color) : Ongoing (here c) := by
  have legal : IsLegalMove (here c).position (back c) := by cases c <;> decide +kernel
  apply Ongoing.of_legalMove legal
  · cases c
    · apply live_of_path (ms := [⟨f2, f3, none⟩, ⟨e7, e5, none⟩, ⟨g2, g4, none⟩, ⟨d8, h4, none⟩])
      decide +kernel
    · apply live_of_path (ms := [⟨e7, e5, none⟩, ⟨f2, f3, none⟩, ⟨b8, c6, none⟩, ⟨g2, g4, none⟩,
   ⟨d8, h4, none⟩])
      decide +kernel
  all_goals cases c <;> decide +kernel

theorem legal (c : Color) : LegalLine initialState (line c) :=
  legal_to_live (by cases c <;> decide +kernel) (by cases c <;> decide +kernel)
    (live c).not_deadPosition

theorem played (c : Color) :
    Permits c.opponent (filtered c) initialState (line c ++ [back c]) := by
  have initial : Permits c.opponent (filtered c) initialState (line c) := by
    cases c
    · refine ⟨(fun h => by cases h), fun _ => ?_, (fun h => by cases h), fun _ => ?_,
        (fun h => by cases h), fun _ => ?_, (fun h => by cases h), trivial⟩
      all_goals as_aux_lemma => decide +kernel
    · refine ⟨fun _ => ?_, (fun h => by cases h), fun _ => ?_, (fun h => by cases h),
        fun _ => ?_, (fun h => by cases h), fun _ => ?_, (fun h => by cases h), trivial⟩
      all_goals as_aux_lemma => decide +kernel
  exact permitted_append initial ⟨fun _ => takes c, trivial⟩

theorem reachable (c : Color) : ReachableState (after c) :=
  .step _ (.replay .initial (legal c)) (live c)
    ((mem_fastLegalMoves_iff _ _).mp (List.mem_of_find?_eq_some (offers c)))

end Return

end SolveChess.Fifth
