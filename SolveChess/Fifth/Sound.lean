import SolveChess.Fifth.Test

/-! # Soundness of the fifth-turn test

Keep the proposed winning strategy fixed. It has to break any
restored shelter on the fourth attack. A separate test handles
every legal fourth move when the shelter is already disrupted.
-/

namespace SolveChess.Fifth

open Shelter Horizon OpeningCertificate

variable {c : Color} {s : GameState} {p : Position} {n k : Nat}
    {d m : Move} {f : Strategy c}

private theorem checked (leg : IsLegalMove p m) : okMove p m = true := by
  simp only [okMove, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, Fast.fastInCheck_iff]
  exact leg

theorem survives_sound (turn : s.position.sideToMove = c.opponent)
    (ok : survives s.position d = true) : ¬ ForcesBy c f s 3 := by
  have bound : Holds c (fun _ => d) 2 s.position := by
    apply Horizon.sound
    rw [Horizon.test, if_neg (by simp [turn]), Horizon.test,
      if_pos (by simp [applyMove, turn]), if_pos rfl]
    exact ok
  exact bound.excludes_next (by simp [turnAfter, turn]) (by decide)

/-- The actual third attack must reach one of the checked nodes. -/
theorem listed {ms : List Move} (ok : check c n s.position = true)
    (len : ms.length = n+1) (line : LegalLine s ms)
    (kept : Permits c.opponent (policy c start) s ms) :
    ∃ d, afterThree c (ms.foldl stepState s).position d = true := by
  induction n generalizing s ms with
  | zero =>
    obtain ⟨m, rfl⟩ := List.length_eq_one_iff.mp len
    have leg := line.1.2
    rw [check] at ok
    have good := List.all_eq_true.mp ok m (attacks_complete leg)
    simp only [third, checked leg, Bool.not_true, Bool.or_false] at good
    exact ⟨_, good⟩
  | succ n ih =>
    cases ms with
    | nil => simp at len
    | cons m rest =>
      obtain ⟨⟨_, leg⟩, path⟩ := line
      obtain ⟨move, more⟩ := kept
      refine ih (ms := rest) (s := stepState s m) ?_ (Nat.succ.inj len) path more
      rw [check] at ok
      split at ok
      · have good := List.all_eq_true.mp ok m (attacks_complete leg)
        simpa only [checked leg, Bool.not_true, Bool.or_false] using good
      · rename_i side
        have eq : start s.position = m := Action.move.inj (move (opponent side))
        rw [eq] at ok
        exact ok

private theorem attack (side : s.position.sideToMove = c) (win : ForcesBy c f s k)
    (limit : k ≤ 4) :
    ∃ m, IsLegalMove s.position m ∧ ForcesBy c f (stepState s m) 3 := by
  obtain ⟨live, m, pick, leg⟩ := winningMove win.1 side
  have tail := win.restrictTo (ms := [m]) ⟨⟨live, leg⟩, trivial⟩ ⟨fun _ => pick, trivial⟩
  refine ⟨m, leg, tail.1, fun ms path allowed go => ?_⟩
  have lt := tail.2 ms path allowed go
  simp only [List.length_singleton] at lt
  omega

theorem after_sound (turn : s.position.sideToMove = c.opponent) (live : Ongoing s)
    (need : Presses c f s) (ok : afterThree c s.position d = true)
    (win : ForcesBy c f s k) (limit : k ≤ 5) : False := by
  unfold afterThree at ok
  dsimp only at ok
  obtain ⟨valid, all⟩ := (Bool.and_eq_true _ _).mp ok
  have leg := Contact.legal_ok valid
  let t := stepState s d
  have side : t.position.sideToMove = c := by simp [t, stepState, applyMove, turn]
  have result : ∀ a, IsLegalMove t.position a →
      (if t.position.enPassant.isNone && matchesBoard c t.position.board then
        preserves c t.position a || survives (applyMove t.position a) (typical c a.toSq)
       else (options c).any (survives (applyMove t.position a))) = true := by
    intro a legal
    have tried := List.all_eq_true.mp all a (attacks_complete legal)
    exact ((Bool.or_eq_true _ _).mp tried).resolve_right fun bad =>
      Bool.false_ne_true (((Bool.not_eq_true' _).mp bad).symm.trans (checked legal))
  by_cases fit : (t.position.enPassant.isNone && matchesBoard c t.position.board) = true
  · obtain ⟨ep, readyNow⟩ := (Bool.and_eq_true _ _).mp fit
    obtain ⟨m, breach⟩ := need d leg (Option.isNone_iff_eq_none.mp ep) readyNow
    have yes := result m breach.legal
    rw [if_pos fit] at yes
    have good := ((Bool.or_eq_true _ _).mp yes).resolve_left
      (fun hit => Bool.false_ne_true (breach.hits.symm.trans hit))
    exact survives_sound (s := stepState t m) (by simp [stepState, applyMove, side])
      good breach.urgent
  · have tail := win.restrictTo (ms := [d]) ⟨⟨live, leg⟩, trivial⟩
      ⟨fun bad => by simp [turn] at bad, trivial⟩
    change ForcesBy c f t (k-1) at tail
    obtain ⟨m, legal, urgent⟩ := attack side tail (by omega)
    have yes := result m legal
    rw [if_neg fit] at yes
    obtain ⟨_, _, good⟩ := List.any_eq_true.mp yes
    exact survives_sound (s := stepState t m) (by simp [stepState, applyMove, side]) good urgent

theorem excludes (early : route c n s.position = true) (ok : check c n s.position = true)
    (limit : k ≤ n + 6) : ¬ ForcesBy c f s k := by
  intro win
  obtain ⟨ms, len, line, ours, kept, live, side, need⟩ := window early win limit
  obtain ⟨_, good⟩ := listed ok len line kept
  exact after_sound side live need good (win.restrictTo line ours) (by omega)

end SolveChess.Fifth
