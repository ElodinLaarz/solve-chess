import SolveChess.Contact.Repair

/-! # Preserving successful defenses

A sound test flags only winning exits for the attacker. Repair can
therefore change a decision only if that decision already rules out
a successful continuation. In particular the set of strategies we
must search can be restricted to the repaired ones.
-/

namespace SolveChess.Contact

open Bounds

variable {s t : GameState} {c : Color} {bad : Reject} {h : Hint} {d : Move}

private theorem live_loss (inside : Inside c h s) (leg : IsLegalMove s.position d)
    (side : s.position.sideToMove = c.opponent) (cap : isCapture s.position d = true)
    (win : Frozen.wins noKeys c (applyMove s.position d) 0 = true) :
    Ongoing (stepState s d) := by
  have moves : HasLegalMove (stepState s d).position := by
    rcases Frozen.wins_spec.mp win with mate | yes
    · have impossible := mate.2
      simp [applyMove, side] at impossible
    · exact yes.2.2.1
  obtain ⟨_, zero, first⟩ := after_capture inside.reachable leg cap
  rintro ⟨_, outcome⟩
  cases outcome with
  | checkmate mate => exact mate.2 moves
  | stalemate stale => exact stale.2 moves
  | deadPosition dead => exact Frozen.not_dead win dead
  | fivefoldRepetition _ reps => omega
  | seventyFiveMoveRule _ clock => omega

/-- A proposed change is evidence against the original preference
    whenever its move would actually be played. -/
theorem unchanged (sound : Sound c bad) (clear : Clear c h)
    (inside : Inside c h s) (live : Ongoing s) (side : s.position.sideToMove = c.opponent) :
    act c (repair c bad h) s = act c h s := by
  let d := prefer c h s.position
  have legal : IsLegalMove s.position d := inside.active.preferred side h
  by_cases now : CanClaimDrawNow s
  · simp [act, now]
  have safe : (isCapture s.position d && bad (applyMove s.position d)) ≠ true := by
    intro hit
    obtain ⟨cap, reject⟩ := (Bool.and_eq_true _ _).mp hit
    obtain ⟨outside, win⟩ := sound _ reject
    obtain ⟨_, zero, first⟩ := after_capture inside.reachable legal cap
    have later : ¬ CanClaimDrawAfter s d := by
      change ¬ (repetitionCount (stepState s d) ≥ 3 ∨ (stepState s d).halfMoveClock ≥ 100)
      omega
    have move : Follows c h s d :=
      ⟨live, legal, fun _ => by simp [act, now, show prefer c h s.position = d from rfl, later]⟩
    have out : Exit c h (stepState s d) := .leave inside move outside
      (live_loss inside legal side cap win)
    exact Bool.false_ne_true ((clear _ out).symm.trans win)
  have choice : repair c bad h s.position = d := if_neg safe
  have same : prefer c (repair c bad h) s.position = d := by
    apply prefer_hint choice legal
    cases cap : isCapture s.position d with
    | true => exact .inl rfl
    | false => exact .inr ((inside.active.keep h legal (fun _ => rfl)).2 cap)
  unfold act
  rw [same]

/-- All previously covered lines still reach the same states. -/
theorem Follows.repair (move : Follows c h s d) (inside : Inside c h s)
    (clear : bad (applyMove s.position d) = false) :
    Follows c (Contact.repair c bad h) s d := by
  refine ⟨move.live, move.legal, fun side => ?_⟩
  have proposed : Contact.repair c bad h s.position = d := by
    simp [Contact.repair, move.played side, clear]
  have old := move.choice side
  unfold act at old ⊢
  have same : prefer c (Contact.repair c bad h) s.position = d := by
    apply prefer_hint proposed move.legal
    cases cap : isCapture s.position d with
    | true => exact .inl rfl
    | false => exact .inr ((inside.advance move).2 cap)
  rw [move.played side] at old
  rwa [same]

theorem Inside.repair (inside : Inside c h s) (sound : Sound c bad) :
    Inside c (Contact.repair c bad h) s := by
  induction inside with
  | start => exact .start
  | next before move active ih =>
    have keep := Bool.eq_false_iff.mpr (fun hit => (sound _ hit).1 active)
    exact .next ih (move.repair before keep) active

/-- A repair never removes an unflagged exit. -/
theorem Exit.repair (exit : Exit c h t) (sound : Sound c bad) (keep : bad t.position = false) :
    Exit c (Contact.repair c bad h) t := by
  cases exit with
  | leave inside move outside live =>
    exact .leave (inside.repair sound) (move.repair inside keep) outside live

private theorem original (sound : Sound c bad) (clear : Clear c h)
    (inside : Inside c h s) (move : Follows c (repair c bad h) s d) : Follows c h s d :=
  ⟨move.live, move.legal, fun turn =>
    (unchanged sound clear inside move.live turn).symm.trans (move.choice turn)⟩

theorem Clear.repair (clear : Clear c h) (sound : Sound c bad) :
    Clear c (Contact.repair c bad h) := by
  intro t out
  apply clear
  cases out with
  | @leave s _ inside move outside live =>
    have previous : Inside c h s := by
      clear move outside live
      induction inside with
      | start => exact .start
      | next _ step good ih => exact .next ih (original sound clear ih step) good
    exact .leave previous (original sound clear previous move) outside live

theorem restrict_search (c : Color) (sound : Sound c bad) :
    (∃ h, Clear c h) ↔ ∃ h, Clear c (repair c bad h) := by
  constructor
  · rintro ⟨h, clear⟩
    exact ⟨h, clear.repair sound⟩
  · rintro ⟨h, clear⟩
    exact ⟨_, clear⟩

end SolveChess.Contact
