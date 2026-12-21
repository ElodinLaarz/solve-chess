import SolveChess.Contact.Escape

/-! # When every move available to the opening policy fails

A capture would allow mate on the next turn. A quiet reply either
allows mate or fails the policy's safety test. Draw claims need to
be checked separately on the actual history.
-/

namespace SolveChess.Contact

open Horizon Frozen

variable {c : Color} {p : Position} {s : GameState} {h g : Hint} {d a : Move}

/-- At this turn the opening rule forces the defender to play a
    capture allowing mate, unless a claim is available. -/
structure Trapped (c : Color) (p : Position) : Prop where
  turn : p.sideToMove = c.opponent
  all : ∀ d, IsLegalMove p d → ¬ Active c (applyMove p d) ∧
    (isCapture p d = true → mateNext c (applyMove p d) = true)

/-- Two proposed witnesses. The first mates. The second is a quiet
    move leaving no capture or restoration. -/
def refuted (c : Color) (kill disrupt : Move) (p : Position) (d : Move) : Bool :=
  let q := applyMove p d
  (okMove q kill && !noMate c (applyMove q kill)) ||
    (!isCapture p d && okMove q disrupt && !isCapture q disrupt &&
      !canReply c (applyMove q disrupt))

theorem trapped (kill disrupt : Move) (side : p.sideToMove = c.opponent)
    (all : (fastLegalMoves p).all (refuted c kill disrupt p) = true) : Trapped c p := by
  refine ⟨side, fun m legal => ?_⟩
  have ok := List.all_eq_true.mp all m ((mem_fastLegalMoves_iff _ _).mpr legal)
  simp only [refuted, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, noMate_iff, Classical.not_not, canReply_iff] at ok
  rcases ok with ⟨hit, mate⟩ | ⟨⟨⟨quiet, move⟩, still⟩, stuck⟩
  · have win := mateNext_iff.mpr ⟨_, legal_ok hit, mate⟩
    exact ⟨(mateNext_sound c _ win).1, fun _ => win⟩
  · refine ⟨fun onBoard => ?_, fun cap => (quiet cap).elim⟩
    rw [Active, if_pos (by simp [applyMove, side])] at onBoard
    exact stuck ((onBoard _ (legal_ok move)).2 (Bool.eq_false_iff.mpr still))

/-- Change any number of captures that would enter certified losing
    exits. Such changes cannot alter a prefix that stays inside. -/
inductive Revision (c : Color) (h : Hint) : Hint → Prop where
  | base : Revision c h h
  | step {g : Hint} {bad : Reject} : Revision c h g → Sound c bad →
      Revision c h (repair c bad g)

theorem Revision.inside (edits : Revision c h g) (before : Inside c h s) : Inside c g s := by
  induction edits with
  | base => exact before
  | step _ sound ih => exact ih.repair sound

theorem Trapped.loses (trap : Trapped c s.position) (before : Inside c h s)
    (live : Ongoing s) (now : ¬ CanClaimDrawNow s)
    (edits : Revision c h g) (tail : Strategy c.opponent) :
    ¬ ForcesAtLeastDraw c.opponent (play c g tail) initialState := by
  have inside := edits.inside before
  let m := prefer c g s.position
  have legal : IsLegalMove s.position m := inside.active.preferred trap.turn g
  obtain ⟨outside, penalty⟩ := trap.all m legal
  have cap : isCapture s.position m = true := by
    cases eq : isCapture s.position m with
    | true => rfl
    | false => exact (outside ((inside.active.keep g legal (fun _ => rfl)).2 eq)).elim
  obtain ⟨hit, strike, mate⟩ := mateNext_iff.mp (penalty cap)
  obtain ⟨_, zero, once⟩ := after_capture inside.reachable legal cap
  have after : Ongoing (stepState s m) := .of_legalMove (m := hit) strike
    (fun dead => not_checkmate_of_deadPosition dead mate.1) (by omega) (by omega)
  have later : ¬ CanClaimDrawAfter s m := by
    change ¬ (repetitionCount (stepState s m) ≥ 3 ∨ (stepState s m).halfMoveClock ≥ 100)
    omega
  have move : Follows c g s m :=
    ⟨live, legal, fun _ => by simp [act, now, show prefer c g s.position = m from rfl, later]⟩
  have bad : Ambush c g s m hit :=
    ⟨inside, trap.turn, move, .leave inside move outside after, strike, mate⟩
  exact bad.no_tail tail

end SolveChess.Contact
