import SolveChess.Perpetual

/-! # A forced draw with every piece still on the board

The white knight alternates checks on c7 and a6. The king has to
move between a8 and b8. If White makes any other move in the first
lap, the black knight on g4 delivers immediate smothered mate.
-/

namespace SolveChess.Perpetual.Knights

open Square OpeningCertificate Horizon

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

def route : List Move :=
  [⟨e2, e3, none⟩, ⟨b8, c6, none⟩, ⟨g1, f3, none⟩, ⟨c6, e5, none⟩,
   ⟨f1, e2, none⟩, ⟨e5, g4, none⟩, ⟨f3, e5, none⟩, ⟨c7, c5, none⟩,
   ⟨e5, c6, none⟩, ⟨b7, b6, none⟩, ⟨c6, b4, none⟩, ⟨c8, b7, none⟩,
   ⟨b1, c3, none⟩, ⟨b7, c6, none⟩, ⟨c3, b5, none⟩, ⟨e7, e5, none⟩,
   ⟨e1, g1, none⟩, ⟨d8, e7, none⟩, ⟨g1, h1, none⟩, ⟨e8, c8, none⟩,
   ⟨f1, g1, none⟩, ⟨c8, b8, none⟩, ⟨e2, f1, none⟩, ⟨b8, a8, none⟩,
   ⟨c2, c3, none⟩, ⟨g8, f6, none⟩, ⟨d1, c2, none⟩, ⟨f6, h5, none⟩,
   ⟨c2, b1, none⟩, ⟨h5, f4, none⟩, ⟨b5, d6, none⟩, ⟨h7, h5, none⟩,
   ⟨b4, a6, none⟩, ⟨h5, h4, none⟩, ⟨e3, e4, none⟩, ⟨h4, h3, none⟩]

def first := route.foldl stepState initialState
def outMove : Move := ⟨a6, c7, none⟩
def right : Move := ⟨a8, b8, none⟩
def back : Move := ⟨c7, a6, none⟩
def left : Move := ⟨b8, a8, none⟩
def finish : Move := ⟨g4, f2, none⟩
def second := stepState first outMove
def third := stepState second right
def fourth := stepState third back

def move (p : Position) : Move :=
  if p.sideToMove = .white then
    if (p.board a6).isSome then outMove else back
  else if okMove p finish then finish
  else if (p.board a8).isSome then right else left

inductive Inside : Position → Prop where
  | one : Inside first.position
  | two : Inside second.position
  | three : Inside third.position
  | four : Inside fourth.position

theorem live : Ongoing first :=
  .of_legalMove (m := ⟨a2, a3, none⟩) (by decide +kernel)
    (live_of_path (ms := [finish]) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem line : LegalLine initialState route :=
  legal_to_live (by decide +kernel) (by decide +kernel) live.not_deadPosition

theorem reachable : ReachableState first := .replay .initial line

theorem full : (Square.all.filter fun sq => (first.position.board sq).isSome).length = 32 ∧
    first.halfMoveClock = 0 ∧ repetitionCount first = 1 := by decide +kernel

theorem board : (stepState fourth left).position = first.position := by
  apply (show ∀ p q : Position, (∀ s, p.board s = q.board s) →
    p.sideToMove = q.sideToMove → p.castling = q.castling → p.enPassant = q.enPassant → p = q by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h rfl rfl rfl
    exact congrArg (fun b => Position.mk b _ _ _) (Board.ext h))
  all_goals decide +kernel

theorem check1 : test move first.position = true := by decide +kernel
theorem check2 : test move second.position = true := by decide +kernel
theorem check3 : test move third.position = true := by decide +kernel
theorem check4 : test move fourth.position = true := by decide +kernel

theorem closed : Closed Inside move where
  checked := by
    intro p hp
    cases hp
    · exact check1
    · exact check2
    · exact check3
    · exact check4
  stays := by
    intro p hp
    cases hp
    · rw [show move first.position = outMove by decide +kernel]
      exact .two
    · rw [show move second.position = right by decide +kernel]
      exact .three
    · rw [show move third.position = back by decide +kernel]
      exact .four
    · rw [show move fourth.position = left by decide +kernel]
      change Inside (stepState fourth left).position
      rw [board]
      exact .one

def solution : SolutionFrom first := closed.solution .one

theorem draw : HasValue first .draw := solution.hasValue

theorem must_deviate {c : Color} {f : Strategy c} (win : ForcesWin c f initialState) :
    ¬ Permits c f initialState route :=
  OpeningCertificate.must_deviate line draw win

end SolveChess.Perpetual.Knights
