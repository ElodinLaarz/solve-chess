import SolveChess.Reflect.Play

/-! # Where an actual winning strategy must leave the opening

Keep the strategy and the real history. A return to an earlier
table row uses up game time, even if the table label decreases.
The termination measure rules out following those returns forever.
-/

namespace SolveChess.Reflect.Split.Develop

open Bounds Horizon Frozen OpeningCertificate

variable {b : Book} {c : Color} {g : Strategy c} {p : Position} {s : GameState}
    {m : Move} {i : Nat}

def Here (b : Book) (p : Position) (i : Nat) : Prop :=
  (b.home.find? p).isSome = true ∧ b.turn.lower p ≤ i

def Out (b : Book) (p : Position) : Prop :=
  ∃ e ∈ b.exits.entries, positionKey e.position = positionKey p

private theorem step (ok : check b = true) (h : Here b p i) (leg : IsLegalMove p m) :
    ∃ d, IsLegalMove (applyMove p m) d ∧
      let q := applyMove (applyMove p m) d
      IsCheckmate q ∨ Here b q (i+1) ∨ (b.rounds ≤ i+1 ∧ Out b q) := by
  obtain ⟨someRow, time⟩ := h
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp someRow
  obtain ⟨e, mem, eq, _⟩ := Table.find?_mem found
  rw [← b.turn.lower_respects _ _ eq] at time
  rw [← applyMove_eq_of_positionKey_eq eq]
  obtain ⟨d, legal, target⟩ := reply ((rows ok mem).2 m
    ((isLegalMove_iff_of_positionKey_eq eq _).mpr leg))
  refine ⟨d, legal, ?_⟩
  rcases target with mate | ⟨back, turn⟩ | ⟨later, out⟩
  · exact .inl mate
  · obtain ⟨_, yes, _⟩ := Replies.listed_iff.mp back
    exact .inr (.inl ⟨by rw [yes]; rfl, by omega⟩)
  obtain ⟨_, yes, _⟩ := Replies.listed_iff.mp out
  obtain ⟨x, hx, same, _⟩ := Table.find?_mem yes
  exact .inr (.inr ⟨by omega, x, hx, same⟩)

private theorem step_view (ok : check b = true) (h : Here b (view c p) i) (leg : IsLegalMove p m) :
    ∃ d, IsLegalMove (applyMove p m) d ∧
      let q := applyMove (applyMove p m) d
      IsCheckmate q ∨ Here b (view c q) (i+1) ∨ (b.rounds ≤ i+1 ∧ Out b (view c q)) := by
  cases c with
  | white => exact step ok h leg
  | black =>
    change Here b (pos p) i at h
    obtain ⟨d, can, target⟩ := step ok h (legal.mpr leg)
    rw [apply_move] at can target
    refine ⟨move d, legal.mp (by simpa), ?_⟩
    simp only [view, reduceCtorEq, ↓reduceIte]
    rw [← mate, ← apply_move, move_move]
    exact target

theorem liveWin (win : ForcesWin c g s) (no : ¬ Mate c s.position) : Ongoing s := by
  have h : Holds c (fun _ => ⟨Square.a1,Square.a2,none⟩) 0 s.position := no
  obtain ⟨ms, len, _, _, _, alive, _⟩ := h.continuation win
  rw [List.length_eq_zero_iff.mp len] at alive
  exact alive

theorem playPair (win : ForcesWin c g s) (side : s.position.sideToMove = c)
    (chosen : g s = .move m) (leg : IsLegalMove s.position m)
    {d : Move} (legal : IsLegalMove (applyMove s.position m) d) :
    LegalLine s [m,d] ∧ Permits c g s [m,d] ∧ ForcesWin c g (stepState (stepState s m) d) := by
  have live := (Shelter.winningMove win side).1
  have tail := restrict win (ms := [m]) ⟨⟨live, leg⟩, trivial⟩ ⟨fun _ => chosen, trivial⟩
  have still := liveWin tail (fun mate => mate.1.2 ⟨_, legal⟩)
  have line : LegalLine s [m,d] := ⟨⟨live, leg⟩, ⟨still, legal⟩, trivial⟩
  have allowed : Permits c g s [m,d] :=
    ⟨fun _ => chosen, fun bad => by simp [stepState, applyMove, side] at bad, trivial⟩
  exact ⟨line, allowed, restrict win line allowed⟩

private theorem leave {s : GameState} {i : Nat} (ok : check b = true) (win : ForcesWin c g s)
    (side : s.position.sideToMove = c) (here : Here b (view c s.position) i) :
    ∃ ms : List Move, LegalLine s ms ∧ Permits c g s ms ∧
      2*b.rounds ≤ 2*i + ms.length ∧
      let t := ms.foldl stepState s
      t.position.sideToMove = c ∧ ForcesWin c g t ∧ Out b (view c t.position) := by
  obtain ⟨live, a, act, leg⟩ := Shelter.winningMove win side
  obtain ⟨d, legal, result⟩ := step_view ok here leg
  obtain ⟨path, plays, after⟩ := playPair win side act leg legal
  let t := stepState (stepState s a) d
  have turn : t.position.sideToMove = c := by simp [t, stepState, applyMove, side]
  rcases result with mate | inside | ⟨late, out⟩
  · exact (mate.2 ((Shelter.winningMove after turn).1.hasLegalMove)).elim
  · have smaller : stateMeasure t < stateMeasure s :=
      Nat.lt_trans (stateMeasure_lt_of_ongoing path.2.1.1 legal)
        (stateMeasure_lt_of_ongoing live leg)
    obtain ⟨ms, line, follows, elapsed, last⟩ := leave ok after turn inside
    exact ⟨a :: d :: ms, ⟨path.1, path.2.1, line⟩, ⟨plays.1, plays.2.1, follows⟩,
      by simp; omega, last⟩
  exact ⟨[a,d], path, plays, by simp; omega, turn, after, out⟩
termination_by stateMeasure s
decreasing_by exact smaller

private theorem arrive (ok : check b = true) (leg : IsLegalMove initialPosition m)
    (eq : positionKey p = positionKey (direct b.file m)) : Here b p 0 := by
  obtain ⟨h, time⟩ := starts ok leg
  obtain ⟨_, found, _⟩ := Replies.listed_iff.mp h
  unfold Here
  rw [b.home.find?_congr eq, found, b.turn.lower_respects _ _ eq]
  exact ⟨rfl, time⟩

private theorem root (ok : check b = true) (win : ForcesWin c g initialState) :
    ∃ ms, LegalLine initialState ms ∧ Permits c g initialState ms ∧
      ms.length = openingPlies c ∧ (endOf ms).position.sideToMove = c ∧
      ForcesWin c g (endOf ms) ∧ Here b (view c (endOf ms).position) 0 := by
  cases c with
  | white =>
    obtain ⟨_ | ⟨m, _ | ⟨d, _ | rest⟩⟩, len, line, ours, theirs, _, won⟩ :=
      (black_holds b.file).continuation win <;> try simp at len
    have pick : jump b.file = d := Action.move.inj (theirs.2.1 rfl)
    subst d
    exact ⟨_, line, ours, rfl, rfl, won, arrive ok line.1.2 rfl⟩
  | black =>
    obtain ⟨_ | ⟨u, _ | ⟨a, _ | ⟨v, _ | rest⟩⟩⟩, len, line, ours, theirs, _, won⟩ :=
      (white_holds b.file).continuation win <;> try simp at len
    have firstMove : white b.file initialPosition = u := Action.move.inj (theirs.1 rfl)
    rw [(first b.file).2] at firstMove
    subst u
    have chosen := after_single (f := b.file) (a := a) line.2.1.2
    have last : white b.file (applyMove (single b.file) a) = v :=
      Action.move.inj (theirs.2.2.1 rfl)
    rw [chosen.2.1] at last
    subst v
    exact ⟨_, line, ours, rfl, rfl, won, arrive ok chosen.1 chosen.2.2.2⟩

/-- No deadline assumption. The same strategy is still winning on a
    legal line from the opening when an exit is reached. -/
theorem reachExit (ok : check b = true) (win : ForcesWin c g initialState) :
    ∃ ms, LegalLine initialState ms ∧ Permits c g initialState ms ∧
      openingPlies c + 2*b.rounds ≤ ms.length ∧
      (endOf ms).position.sideToMove = c ∧ ForcesWin c g (endOf ms) ∧
      Out b (view c (endOf ms).position) := by
  obtain ⟨ms, path, kept, len, side, wins, here⟩ := root ok win
  obtain ⟨tail, line, follows, time, last⟩ := leave ok wins side here
  refine ⟨ms ++ tail, path.append line, permitted_append kept follows, ?_, ?_⟩
  · rw [List.length_append]; omega
  · simp only [endOf, List.foldl_append]
    exact last

end SolveChess.Reflect.Split.Develop
